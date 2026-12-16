// Based on Thomson-15-Points, Certificates/Reference/reduction/cells12/simd.cpp.
// Same factor layout and exact leaf test. No result depends on SIMD arithmetic.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <numeric>
#include <random>
using namespace std;
constexpr int grid = 32, history = 10;
constexpr double stopping = -.00400;
namespace {
constexpr int K = 6, N = 18, r[] = {0, 9, 12, 16, 19, 21, 25}, L = r[K] * N,
              M = grid;
using arr = array<double, L>;

#ifdef __AVX512F__
constexpr int LANES = 8;
#elif defined(__AVX2__)
constexpr int LANES = 4;
#else
constexpr int LANES = 2;
#endif
typedef double vec __attribute__((vector_size(LANES * 8)));
inline vec splat(double x) {
  vec t;
  for (int i = 0; i < LANES; i++)
    t[i] = x;
  return t;
}
inline vec hi(vec a, vec b) { return a > b ? a : b; }
inline double sum(vec a) {
  double s = 0;
  for (int j = 0; j < LANES; j++)
    s += a[j];
  return s;
}
// One lane per pair. Pad the last pack with dummy pairs and mask them
// from the value. Their gradients are never copied to the real matrix.
struct alignas(64) Pack {
  vec z[M][K + 1];
  void init(const double *grid, int off) {
    vec l{}, r{};
    for (int j = 0; j < LANES; j++) {
      int k = off + j;
      if (k < 153) {
        l[j] = grid[2 * k];
        r[j] = grid[2 * k + 1];
      }
    }
    for (int i = 0; i < M; i++) {
      vec s = l + (r - l) * (double(i) / (M - 1));
      for (int j = 0; j < LANES; j++)
        z[i][0][j] = off + j < 153 ? -1. / sqrt(2. - 2. * s[j]) : 0.;
      z[i][1] = 2. * s;
      z[i][2] = 3. * s * s - 1.;
      for (int k = 2; k < K; k++)
        z[i][k + 1] = ((2. * k + 1.) * s * z[i][k] - double(k) * z[i][k - 1]) /
                      double(k + 1);
    }
  }
  inline double get(const vec *a, vec *gradient, double mu, double &bound,
                    int off) const {
    vec y[M], m = splat(-1.e30);
    for (int i = 0; i < M; i++) {
      vec t = z[i][0];
      for (int j = 0; j < K; j++)
        t += z[i][j + 1] * a[j];
      m = hi(m, t);
      y[i] = t;
    }
    vec shift = m - mu;
    // Stop simplex threshold updates when all active sets stabilize.
    vec old = splat(-1.);
    for (int iter = 0; iter < 8; iter++) {
      vec c{}, tot{};
      for (int p = 0; p < M; p++) {
        auto u = y[p] - shift;
        tot += hi(u, vec{});
        c += (u > 0. ? splat(1.) : vec{});
      }
      if (iter) {
        int done = 1;
        for (int j = 0; j < LANES; j++)
          done &= c[j] == old[j];
        if (done)
          break;
      }
      shift += (tot - mu) / hi(c, splat(1.));
      old = c;
    }
    vec u{}, v[K]{};
    for (int i = 0; i < M; i++) {
      vec s = hi(y[i] - shift, vec{}) / mu;
      for (int k = 0; k < K; k++)
        v[k] += z[i][k + 1] * s;
      u += s * (y[i] - .5 * mu * s);
    }
    for (int k = 0; k < K; k++)
      gradient[k] = v[k];
    if (off + LANES > 153)
      for (int j = 153 - off; j < LANES; j++) {
        m[j] = 0.;
        u[j] = 0.;
      }
    bound += sum(m);
    return sum(u);
  }
};
constexpr int groups = (153 + LANES - 1) / LANES;
struct Model {
  Pack pairs[groups];
  double scale[L], mu;
  arr best{};
  double record = 0;
  double eval(const arr &x, arr &g) {
    arr F;
    double value = 120.084467448;
    for (int k = 0; k < L; k++) {
      F[k] = scale[k] * x[k];
      g[k] = 2 * F[k];
      value += F[k] * F[k];
    }
    double bound = value;
    // Q holds column dot products. The padded final dimension allows
    // contiguous SIMD updates across all graph labels. B is the
    // derivative with respect to the off-diagonal Gram entries.
    alignas(64) double Q[K][24][24] = {}, B[K][24][24] = {};
    for (int l = 0; l < K; l++) {
      for (int k = r[l]; k < r[l + 1]; k++) {
        for (int i = 0; i < N; ++i) {
          double v = F[k * N + i];
          for (int j = 0; j < N; ++j)
            Q[l][i][j] += v * F[k * N + j];
        }
      }
    }
    vec av[groups][K]{}, gv[groups][K];
    for (int i = 0, p = 0; i < N; i++)
      for (int j = i + 1; j < N; j++, p++)
        for (int l = 0; l < K; ++l)
          av[p / LANES][l][p % LANES] = Q[l][i][j];
    for (int p = 0; p < groups; p++)
      value += pairs[p].get(av[p], gv[p], mu, bound, p * LANES);
    for (int i = 0, p = 0; i < N; i++)
      for (int j = i + 1; j < N; j++, p++)
        for (int l = 0; l < K; ++l)
          B[l][i][j] = B[l][j][i] = gv[p / LANES][l][p % LANES];
    for (int l = 0; l < K; l++) {
      for (int k = r[l]; k < r[l + 1]; k++) {
        alignas(64) double accum[24] = {};
        for (int i = 0; i < N; ++i) {
          double v = F[k * N + i];
          for (int j = 0; j < 24; ++j)
            accum[j] += v * B[l][i][j];
        }
        for (int j = 0; j < N; ++j)
          g[k * N + j] += accum[j];
      }
    }
    if (bound < record) {
      record = bound;
      best = F;
    }
    for (int k = 0; k < L; k++)
      g[k] *= scale[k];
    return value;
  }
};
double dot(const arr &a, const arr &b) {
  return inner_product(a.begin(), a.end(), b.begin(), 0.);
}
struct Step {
  arr s, y;
  double rho, a;
};
int lbfgs(Model &m, arr &x, int maxit) {
  constexpr int h = history;
  Step pairs[h];
  double rate = .01;
  arr g, u, y, w;
  double v = m.eval(x, g);
  int begin = 0, end = 0, n = 1;
  for (int it = 0; it < maxit; ++it) {
    if (m.record < stopping)
      break;
    u = g;
    for (int t = end; t > begin; --t) {
      auto &p = pairs[(t - 1) % h];
      p.a = dot(p.s, u) * p.rho;
      for (int i = 0; i < L; ++i)
        u[i] -= p.a * p.y[i];
    }
    for (double &s : u)
      s *= rate;
    for (int t = begin; t < end; ++t) {
      auto &p = pairs[t % h];
      double a = p.a - dot(p.y, u) * p.rho;
      for (int i = 0; i < L; ++i)
        u[i] += p.s[i] * a;
    }
    double dn = dot(u, g), step = 1.;
    double q = 0;
    for (int j = 0; j < 20; ++j) {
      for (int i = 0; i < L; ++i)
        y[i] = x[i] - step * u[i];
      q = m.eval(y, w);
      ++n;
      if (q <= v - .0001 * step * dn)
        break;
      step *= max(.05, .5 * step * dn / (q - v + step * dn));
    }
    Step &p = pairs[end % h];
    if (end - begin >= h)
      begin++;
    for (int i = 0; i < L; ++i) {
      p.s[i] = y[i] - x[i];
      p.y[i] = w[i] - g[i];
    }
    double a = dot(p.s, p.y);
    if (a > 1.e-16) {
      p.rho = 1. / a;
      end++;
      rate = a / dot(p.y, p.y);
    }
    x = y;
    g = w;
    v = q;
  }
  return n;
}
} // namespace
extern "C" double minimize(double *grids, double *out, int a, int b, int c,
                           double q, int seed) {
  Model m;
  arr x;
  m.record = 1e9;
  mt19937 rng(seed);
  normal_distribution<double> z;
  double avg[] = {.55, .44, .329, .207, .098, .049};
  double width[] = {.062, .035, .038, .025, .009, .006};
  for (int p = 0; p < groups; p++)
    m.pairs[p].init(grids, p * LANES);
  for (int l = 0; l < K; l++)
    for (int k = r[l]; k < r[l + 1]; k++)
      for (int i = k * N; i < (k + 1) * N; i++) {
        double s = k == r[l] ? q / avg[l] : 1.;
        m.scale[i] = s;
        x[i] = (k == r[l] ? avg[l] : z(rng) * width[l]) / s;
      }
  if (seed == 0)
    for (int i = 0; i < L; ++i)
      x[i] = out[i] / m.scale[i];
  m.mu = .0013;
  lbfgs(m, x, a);
  m.mu = .00020;
  lbfgs(m, x, b);
  m.mu = .000032;
  lbfgs(m, x, c);
  copy(m.best.begin(), m.best.end(), out);
  return -m.record;
}

