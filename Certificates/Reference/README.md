# Reference verification programs

The [top-level driver](../verify.sh) stages this source tree together with the certificate data. Run it from the repository root. Several programs expect their inputs next to the source files in the staged tree, or libraries in a fresh build directory.

## Order of verification

The [complete driver](day/verify_all.sh) runs the following passes.

1. [Ring arithmetic](day/rings.py) brackets the unique critical height by integer arithmetic, bounds the energy and checks all 136 products against the normalized integer reference. [Supporting planes](day/hull.py) give the additional description of the convex hull.
2. [The base reduction](day/base.sh) checks the structure, anchored bounds, local comparison, graph labellings, angle tables and force certificate. The [graph driver](bulk/replay.sh) regenerates the 29,713,089-row input stream, checks its coverage by the independent construction, applies the graph inequalities, and checks all 237 upper-band trees.
3. [The diagonal comparisons](day/check.sh) check the isolated equatorial case, the marked cover and the interval implications. The driver rebuilds the harmonic libraries in scratch, [cross-checks the coefficient tables](day/work/audit.py), and evaluates the [direct](day/work/verify_pilot.py) and [grouped](day/work/verify.py) trees.

The following table explains how the source paths correspond to the data folders. The names in the second column are the original paths expected by the tested programs.

| Certificate folder | Staged path |
| --- | --- |
| [Candidate](../Candidate/) | candidate |
| [Structure](../Structure/) | structure |
| [Anchored](../Anchored/) | anchored |
| [Graphs](../Graphs/) | bulk |
| [Diagonals](../Diagonals/) | remaining |
| [SecondDiagonal](../SecondDiagonal/) | more |
| [Angles](../Angles/) | day/anchored |
| [Stationarity](../Stationarity/) | day/force |
| [Trees](../Trees/) | day/work, with the comparison ledger at day/RESULTS.md |

## Arithmetic

The local comparison uses Arb ball arithmetic. The labelled polynomial verifier expands the data into 17 singleton classes, including every pair and triple. It rebuilds the positive semidefinite forms, checks the interval inclusions, and deducts rational error bounds. The stationarity comparison separately verifies the polynomial approximations to the projected forces.

In the harmonic comparisons the floating-point optimization and the acceptance routine are separate. The [integer routine](bulk/screen/minimum16.cpp) is [specialized to 17 labels](bulk/screen/prepare.py) at build time. It checks signed factors, trace deductions and all Bernstein row minima. The [alternative calculation](day/work/audit.py) uses the explicit expansion of the Legendre polynomials and polarization of the chord monomials. Both methods agree on 75,584 coefficient entries.

The files selecting search heuristics supply no mathematical exclusions. In particular, a graph identifier must have a verified correspondence of all adjacencies. Every split must lie strictly inside the range being split, and both children are covered. The grouped replay reads no search database or saved numerical frontier. Its queue and packing tools are included for inspecting the original generation procedure. They are outside the acceptance path.

## Provenance

* The [15-point reference proof](https://github.com/lukasliehr/Thomson-15-Points/tree/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve) and [16-point reference proof](https://github.com/lukasliehr/Thomson-16-Points/tree/094168ed9815742b62607a49b38f8a9c9fc9f3be/Certificates/Reference/smaller) are the sources for the equilibrium, labelled comparison and subdivision methods. The rational checker [check16.py](candidate/check16.py) is unchanged from the earlier repositories.
* The reference configuration, the interval method, initial separation and crossing data, several structural estimates and the original graph filter come from earlier work on the Thomson problem for 17 to 32 points. Work on 18 points supplied the independent map construction, the rank restriction and the packing procedure. This repository verifies the required assertions at 17 points from its own inputs.
* The [plantri 5.8 source archive](bulk/maps/plantri58.tar.gz) is included with its original licence files. See [Brinkmann and McKay's plantri page](https://users.cecs.anu.edu.au/~bdm/plantri/). The second graph traversal checks the required coverage starting from the octahedron.
* For the general three-point method see Henry Cohn and Jeechul Woo, [Three-point bounds for energy minimization](https://arxiv.org/abs/1103.0485).
