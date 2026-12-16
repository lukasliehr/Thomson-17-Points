# The Thomson problem for 17 points

This repository gives a computer-assisted proof that the Coulomb energy of 17 points on the unit sphere has a **unique minimizer up to orthogonal transformations and relabelling**. The minimizer consists of two poles and three regular pentagons. Its symmetry group is $D_{5h}$ of order 20. Its convex hull has 45 edges and 30 triangular faces.

[Analytic arguments (PDF)](AnalyticArguments/analytic_arguments.pdf) · [LaTeX source](AnalyticArguments/analytic_arguments.tex) · [Certificates and verification](Certificates/README.md)

## The configuration

For a configuration $Y=(y_0,\ldots,y_{16})$ of distinct points of $S^2$ put

```math
E(Y)=\sum_{0\le i\lt j\le16}\frac{1}{\lVert y_i-y_j\rVert}.
```

Write $R(h,\phi)$ for the five points at height $h$ with longitudes $\phi+2\pi j/5$ for $j=0,\ldots,4$. In Cartesian coordinates these are

```math
\left(\sqrt{1-h^2}\cos\theta_j,\ \sqrt{1-h^2}\sin\theta_j,\ h\right),
\qquad \theta_j=\phi+\frac{2\pi j}{5}.
```

Let $e_3=(0,0,1)$ and put

```math
X(h)=\lbrace e_3,-e_3\rbrace \cup R(h,0)\cup R(0,\pi/5)\cup R(-h,0).
```

The two outer pentagons are aligned. The equatorial pentagon is rotated by $36^\circ$ relative to them.

## Theorem

The function $h\mapsto E(X(h))$ has a unique critical point $h_*$ in $(0,1)$. For every configuration $Y$ of 17 distinct points on the unit sphere,

```math
E(Y)\ge E(X(h_*)).
```

Equality holds precisely when an orthogonal transformation and a permutation of the points take $Y$ to $X(h_*)$.

Let $H$ and $E_0$ be the terminating decimals below. Each row gives one number.

```text
H  =   0.60955759905548077721143918615883496112699926270501562746609554350976018193881775604959487283830663489325383
E₀ = 106.0504048286187047697239593622804909821270227426255477361700844476932388188128570602309283063754906917
```

The [integer enclosure](Certificates/Reference/day/rings.py) proves

```math
H<h_*<H+3\cdot10^{-107},\qquad
E_0<E(X(h_*))<E_0+10^{-100}.
```

## How the proof works

1. **Local comparison.** Strict convexity in $h^2$ identifies the critical height. A uniform estimate on the quadratic and cubic terms in the energy proves uniqueness near the reference configuration.
2. **Contact graphs.** For an arbitrary minimizer, join points with inner product at least $0.33$. The equilibrium identities and two counting inequalities force a 3-connected planar graph with only triangular and quadrilateral faces. A construction starting from the octahedron checks coverage independently of the original graph generator.
3. **Energy bounds.** Three shared inequalities, the rank-three restriction on the Gram matrix and labelled comparisons reduce 10,883,461 graph records to 33. All 33 contain the same 40 edges. Any additional edges are diagonals of five quadrilaterals.
4. **The final cases.** A single stationary inequality handles all 33 graphs when the largest diagonal product is at most $0.40$. Above this cutoff, 105 choices of a marked diagonal reduce to 79 patterns. After 28 direct comparisons, the remaining patterns share 21 subdivision trees. The check covers all branches, including ties.

The argument starts with an unrestricted minimizer. Its symmetry is a consequence of the proof.

## Repository layout

| Directory | Contents |
| --- | --- |
| [AnalyticArguments](AnalyticArguments/) | The mathematical proof, the precise statements checked by computer and a guide to the sections |
| [Certificates](Certificates/) | The exact data, compact tree records, checksums and a table matching certificates to statements in the proof |
| [Certificates/Reference](Certificates/Reference/) | Python, C and C++ source for replaying the finite checks |
| [Certificates/Validation](Certificates/Validation/) | Verification results, timings and the tested environment |

## Verifying the result

On a Linux machine with the [required dependencies](Certificates/README.md#requirements), run from the repository root

```sh
bash Certificates/verify.sh 18
```

The argument is the number of workers. A [clean replay](Certificates/Validation/README.md) of this repository on an AMD EPYC 9355P using 18 workers took **1 hour 21 minutes 38 seconds**. The checker rebuilds the graph lists and regenerates the proposed factors and subdivisions. Integer, rational and interval tests certify the bounds. Changes in the processor or compiler can affect numerical reconstruction. The [verification guide](Certificates/README.md) explains how to interpret the result.

The proof builds on the methods used for [15 points](https://github.com/lukasliehr/Thomson-15-Points) and [16 points](https://github.com/lukasliehr/Thomson-16-Points). See the [source notes](Certificates/Reference/README.md#provenance) for the computational ingredients.
