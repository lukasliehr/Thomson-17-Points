# Certificates

The [analytic arguments](../AnalyticArguments/analytic_arguments.pdf) identify the finite statements required to prove Theorem 1.1. This directory contains their data and the [reference programs](Reference/). The checker expands each compressed inequality or regenerates its factors, tests the hypotheses and proves the required bound. The graph and subdivision checks also have to establish coverage.

## Verification

Run the following command at the root of a fresh checkout. The optional argument selects the number of workers, with 18 as the default.

```sh
bash Certificates/verify.sh 18
```

The full run must exit with status zero and end with

```text
PASS Thomson 17 finite checks. The analytic arguments are in the accompanying proof.
```

Intermediate messages about remaining comparisons describe the obligations at that stage of the proof. Only the complete run establishes all the finite assertions. A full verification includes compilation and fresh graph generation. It works offline once the dependencies are installed.

For a quick integrity check without compiling or evaluating the mathematical inequalities, use

```sh
bash Certificates/verify.sh --check-inputs
```

The [driver](verify.sh) verifies the [distribution manifest](MANIFEST.sha256) and copies the programs and data to a new temporary directory. It checks the [staged paths and hashes](Reference/inputs.sha256) there before running the [complete verification](Reference/day/verify_all.sh). Set **TMPDIR** to an absolute path on a writable filesystem that permits program execution. Set **KEEP_REPLAY=1** to keep the temporary files, generated graphs and compiled programs for inspection. Otherwise the driver removes the temporary directory on exit. The checkout stays clean.

## Requirements

The tested machine was a little-endian Linux system with an AMD EPYC 9355P. Allow at least 2 GB of free scratch space. The local interval test uses Arb at 420 bits. The programs use the following tools and libraries.

| Component | Tested version or feature |
| --- | --- |
| Python | CPython 3.12.16 with assertions enabled and both python and python3 available |
| Python packages | NumPy 2.5.5, python-flint 0.8.0, gmpy2 2.3.2 |
| C and C++ | GCC and G++ 15.3.0 with C++20, OpenMP and signed 128-bit integers |
| Linear algebra | LAPACK and BLAS, with development libraries for linking |
| Shell tools | Bash, GNU core utilities including sha256sum, sed, tar and gzip |

For Linux x86-64, the [explicit package list](Validation/conda-linux-64.txt) pins the Python packages, compilers, BLAS, LAPACK and their dependencies by package URL and SHA-256. With micromamba installed, the corresponding commands from the repository root are

```sh
micromamba create -y -n thomson17 -f Certificates/Validation/conda-linux-64.txt
micromamba run -n thomson17 bash Certificates/verify.sh 18
```

The first command requires access to conda-forge unless the packages are already cached. The shell tools must be available on the host.

The [validation notes](Validation/README.md) give the recorded time and scope. Provide the above environment on **PATH**. The two original component scripts also recognize the earlier environment at **$HOME/N16/env/py/bin** if present. No external repository or installed proof assistant is required.

## Certificate index

The numbers refer to the statements in the [paper](../AnalyticArguments/analytic_arguments.pdf). Paths in the middle column lead to the data. The right column links to the programs that perform the corresponding checks.

| Statement | Data and conclusion | Verification |
| --- | --- | --- |
| 2.2, 3.1 | [Candidate](Candidate/) gives the normalized integer reference, the critical height and energy enclosures, and the local matrix and cubic estimates | [Ring arithmetic](Reference/day/rings.py), [trial bound](Reference/candidate/upper.py), [local estimates](Reference/candidate/local.py), [frame bound](Reference/remaining/distance.py) |
| 5.1 | [Separation](Structure/separation/) gives the product cap $0.734$ and the initial forbidden interval for a pair without a common neighbour | [Two marked points](Reference/structure/separation/check.py) |
| 5.2 | [Crossing](Structure/cross/) excludes crossings of short contact arcs | [Crossing comparison](Reference/structure/cross/verify.py) |
| 6.1, 6.2 | [Degrees and counts](Structure/) give degrees four through six, connectivity, only triangles and quadrilaterals, and at most eight degree-four vertices | [Degree test](Reference/structure/check_degree.py), [count tests](Reference/structure/verify33.py) |
| Section 7, 8.1 | [Anchored](Anchored/) extends the forbidden band to $[-0.23,0.56]$ with no common contact and bounds a nonedge with one common contact by $0.25$ | [Angle estimates](Reference/structure/one_common.py), [no common contact](Reference/anchored/no_common/replay.py), [one common contact](Reference/anchored/one_common/replay.py) |
| 10.1 | [Graphs/special](Graphs/special/) contains three common inequalities for the graph census | [Tables](Reference/bulk/special/tables.py), [octahedral splits](Reference/bulk/maps/tri.cpp), [reverse deletions](Reference/bulk/maps/erase.cpp) |
| 11.1 | [Graphs/screen](Graphs/screen/) reduces the catalogue to 33 graph records by a rank-three bound and labelled energy comparisons | [Rank](Reference/bulk/screen/spectral.cpp), [single boxes](Reference/bulk/screen/price.py), [trees](Reference/bulk/screen/route.py) |
| 12.1 | [Diagonals](Diagonals/) identifies 40 compulsory edges and reduces the 105 possible marked additions to 79 patterns | [Relabellings](Reference/remaining/cover.py) |
| 13.1 | [Angles](Angles/) bounds the products of opposite neighbours of a degree-six root | [Angular bounds](Reference/day/anchored/star.cpp), [incidences](Reference/day/anchored/star.py), [table checks](Reference/day/work/check_tables.py) |
| 14.1 | [The coordinate box](Candidate/i180.xz) implies Euclidean Gram distance below $0.009$ for a minimizer in the box | [Local certificate](Reference/candidate/verify.py) |
| 14.3 | [Stationarity](Stationarity/) excludes the complement of the coordinate box when every diagonal product is at most $0.40$ | [Force projections and error terms](Reference/day/force/verify.py) |
| 15.1 | [Marked domains](Diagonals/boxes.json) for the three upper bands and [SecondDiagonal](SecondDiagonal/) for an isolated equatorial maximum | [Upper range](Reference/remaining/upper.py), [equatorial bound](Reference/more/check.py) |
| 15.2 | [Direct marked cases](Trees/pilot.json) exclude 28 patterns using 488,945 energy leaves | [Direct replay](Reference/day/work/verify_pilot.py) |
| 15.3 | [Grouped records](Trees/complete/) cover the 51 remaining marked patterns in 21 complete graph trees | [Domain construction](Reference/day/work/domains.py), [grouped replay](Reference/day/work/verify.py), [finite ledger](Trees/README.md) |
| Section 16 | Three supporting-plane tests and the symmetries describe all 30 triangular faces of the convex hull | [Hull calculation](Reference/day/hull.py) |

## What a successful run means

Every exclusion needs a strict inequality against the relevant rational ceiling or a verified geometric contradiction. Each subdivision covers both closed subranges at its cut. For a grouped graph the verifier starts at the full box and transfers every pending subtree exactly once. Numerical factors are proposals. Checksums and logs alone cannot certify the minimum.

Numerical reconstruction uses native compiler optimizations. A different processor, compiler or math library can produce a different sequence of factors. If a checked inequality, a digest or a required subtree fails, the replay is incomplete on that host. The [reference notes](Reference/README.md) explain the acceptance rules and dependencies.
