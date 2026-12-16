"""Generate certified piecewise-linear supports from a stationary three-point inequality."""
import json
import math
import os
import sys
from pathlib import Path
from fractions import Fraction as R

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ.get("STUDY_ROOT", HERE.parent))
sys.path.insert(0, str(ROOT / 'counts'))
from verify import Face, Q, X, Y, Z, eval_cheb, test_box

N = 17
GRID = 1 << 10
UNIT = 1 << 38
A, B = R(33, 100), R(367, 500)
TARGET = Q(106050404829, 10**9)


class Shares(Face):
    def __init__(self, path):
        super().__init__(path)
        assert self.n == N and self.C == 680 and not any(self.linear) and not self.factors
        assert self.box == [(Q(-1), Q(33, 100)), (Q(33, 100), Q(367, 500))]
        data = json.loads(path.read_text())
        self.unit = 2 ** data['scale']
        self.share = data['shares']
        assert len(self.share) == 2 and all(len(row) == 3 for row in self.share)
        assert all(len(v) == 10 and all(type(x) is int for x in v) for row in self.share for v in row)

    def verify(self, executable):
        loss = Q(0)
        # This small allowance only affects subdivision time. Deduct it explicitly.
        slack = Q(1, 10**7)
        for j in range(4):
            p, det = self.polynomial(j)
            for i, t in enumerate((X, Y, Z)):
                e = int(i >= 3-j)
                p += eval_cheb(2*t-1, [Q(v, self.unit) for v in self.share[e][j-e]])
            eps, count = test_box([j], p+slack, det, executable)
            loss = max(loss, eps+slack)
            print("  edges", j, "subdivisions", count, "loss", eps+slack, flush=True)
        return self.C * (self.c-loss) - self.n * sum(self.Z) - TARGET

    def pair(self, e, c, d, inv_eta):
        """Return coefficients of p_v(t)/eta - t^2, evaluated at t = u / GRID."""
        counts = [15-d+2*e+c, d-2*e-2*c, c]
        assert min(counts) >= 0
        # Accumulate Chebyshev polynomials on the relevant product interval.
        a, b = [(-1, A), (A, B)][e]
        x, y = -(a+b)/(b-a), 2/(GRID*(b-a))
        ch = [[R(1)], [x, y]]
        for k in range(2, 10):
            row = [R(0)]*(k+1)
            for i, z in enumerate(ch[-1]):
                row[i] += 2*x*z
                row[i+1] += 2*y*z
            for i, z in enumerate(ch[-2]):
                row[i] -= z
            ch.append(row)
        p = [R(0)]*10
        p[2] = -R(1, GRID**2)
        for k, basis in enumerate(ch):
            coeff = -sum(m * h[k] for m, h in zip(counts, self.share[e]))
            for i, z in enumerate(basis):
                p[i] += R(coeff*inv_eta, self.unit)*z
        return p


def lower_support(p, left, right):
    """Prove by integer Bernstein coefficients a linear minorant on each grid cell."""
    D = len(p)-1
    den = math.lcm(*(x.denominator for x in p))
    coeff = [int(x*den)*UNIT for x in p]
    den *= math.factorial(D)
    trans = [[math.comb(k,j)*math.factorial(j)*math.factorial(D-j)
              for j in range(k+1)] for k in range(D+1)]
    values = {}
    for u in range(left, right):
        # q((u+s)/GRID) as a polynomial in s, before dividing by the common denominator
        power = [sum(math.comb(i,j)*coeff[i]*u**(i-j) for i in range(j,D+1))
                 for j in range(D+1)]
        bern = [sum(x*y for x,y in zip(row,power))//den for row in trans]
        adjust = min(v - ((D-k)*bern[0]+k*bern[D]+D-1)//D for k,v in enumerate(bern))
        for i,v in ((u,bern[0]+adjust), (u+1,bern[D]+adjust)):
            values[i] = min(v,values.get(i,v))
    hull = []
    for t,q in values.items():
        while len(hull) >= 2:
            x,y = hull[-2]
            u,v = hull[-1]
            if (v-y)*(t-u) < (q-v)*(u-x):
                break
            hull.pop()
        hull.append((t,q))
    assert len(hull) >= 2 and hull[0][0] == left and hull[-1][0] == right
    return hull


def domain(e, c):
    low, high = [(-1, A), (A, B)][e]
    if c == 0:
        if e: low = R(55,100)
        else: high = -R(14,100)
    if c:
        low = max(low, 2*c*A*A/(1+(c-1)*B)-1)
    return math.floor(low*GRID), math.ceil(high*GRID)


def write(executable, path, outfile, inv_eta):
    assert type(inv_eta) is int and inv_eta in (50,100,150,200,250,350,500)
    witness = Shares(path)
    base = witness.verify(executable)
    q = base * inv_eta * UNIT
    base_int = int(q.numerator) // int(q.denominator)
    print("verified base", base, "floor in normalized units", base_int, flush=True)
    total = 0
    with outfile.open('w') as f:
        print(inv_eta, base_int, file=f)
        for v in range(70):
            e, z = divmod(v,35)
            d, c = divmod(z,7)
            d += 8
            if c > 6-4*e or 2*(e+c) > d:
                print(v,0,file=f)
                continue
            hull = lower_support(witness.pair(e,c,d,inv_eta), *domain(e,c))
            print(v,len(hull),file=f)
            for u,y in hull: print(u,y,file=f)
            total += len(hull)
    print("PASS. Lower support vertices", total, flush=True)


if __name__ == '__main__':
    write(*(Path(p).resolve() for p in sys.argv[1:4]), int(sys.argv[4]))
