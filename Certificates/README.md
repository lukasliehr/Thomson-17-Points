# Certificates

The computational part of the proof consists of the statements that
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf) calls
certificates. Each of them is established by exact data on which the Lean kernel evaluates a
checker. The checkers and the theorems that derive a mathematical statement from an accepted check
are in [LeanCode](../LeanCode). This folder holds the data: 11,750 Lean modules, stored
compressed.

The modules of this folder are modules of the Lake library `T17`. The file
`Certificates/<folder>/<Name>.lean.xz` is the module `T17.<Name>`, and Lean needs it as
`LeanCode/T17/<Name>.lean`; the program [unpack.py](unpack.py) writes these files. The folders
only sort the packed files, and the name of a module is unique.

| Folder | Statement | Modules | Main theorems |
| --- | --- | ---: | --- |
| [Separation](Separation) | The inner products of a minimizer are at most $0.734$ (Section 6, Certificate 6.1). Polynomial inequalities for the three parts of the certificate | 3 | `T17.C03`, `T17.C03_cap` |
| [Crossing](Crossing) | Two contacts do not cross, and two points in contact have at most two common neighbours (Section 6, Certificate 6.3) | 5 | `T17.C04` |
| [Bern](Bern) | Polynomial inequalities of degree 24 for three statements: every point of a minimizer has four, five or six neighbours (files `BernLow…`, `BernHigh…`; Section 7), the two counting inequalities (files `BernV…`, `BernH…`; Section 7), and the twelve kinds of triples in the rank bound (files `BernRankTriple…`; Section 10) | 28 | `T17.C05`, `T17.C06` |
| [Labels](Labels), [Marked](Marked), [Ordinary](Ordinary) | The intervals for the inner products of a minimizer: a pair without a common neighbour has an inner product below $-0.23$ or above $0.56$, and a pair that is not in contact and has exactly one common neighbour has an inner product below $0.25$ (Section 8, Certificate 8.4) | 39, 259, 132 | `T17.C08` |
| [Maps](Maps) | The enumeration of the contact graphs (Section 9). The files at the top of the folder and the folders `Layer13` to `Layer16` contain the triangulations that arise from the octahedron by vertex splits, up to 17 vertices; the folder `Walk` contains the walk that removes edges again, in 76 chapters. The contact graph of every minimizer is isomorphic to one of 1,050,193 graphs | 3,579 | `T17.Maps.Layers.all_generated`, `T17.fullReverse`, `T17.Maps.Walk.orderedBy` |
| [Rank](Rank) | The bound that uses the rank of the Gram matrix (Section 10): 723,767 graphs of the catalogue are excluded, and the others belong to a list of 361,472 graphs. The folders `D1` to `D6` and `Filtered3` to `Filtered6` are named by the number of quadrilateral faces of the graphs | 1,200 | `T17.Rank.Filtered.D0.pass` to `D6.pass` |
| [Screen](Screen), [Screen5](Screen5) | The energy bound on the box of a graph (Section 11, Certificate 11.2): it excludes all but 2,238 of the 361,472 graphs. `Screen` contains the lists of the graphs, and the folders `S1` to `S6` of `Screen5` the bounds, by the number of quadrilateral faces | 7, 3,112 | `T17.Screen5.singleBoxes1` to `singleBoxes6` |
| [Screen6](Screen6) | Subdivision trees for 2,205 of the 2,238 graphs (Section 11, Certificate 11.3). The other 33 graphs remain | 428 | `T17.treesDone1` to `treesDone4`, `T17.verifiedScreen` |
| [Packed](Packed), [Speed](Speed) | Tables that the packed energy tests of Sections 11 and 15 share | 1, 2 | `T17.Packed.leaf_sound` |
| [Inner](Inner) | Near the candidate the energy minus $1/2500$ of a quadratic penalty is at least $106.050404796892983531$ (Section 14, Certificate 14.1) | 24 | `T17.C13` |
| [Exterior](Exterior) | Far from the candidate a configuration in equilibrium with one of the 33 graphs and small diagonals has energy at least $106.050406066385725208$ (Section 14, Certificate 14.3) | 27 | `T17.C14_with_domains` |
| [Trees](Trees) | Subdivision trees for a marked largest diagonal (Section 15): the folder `Upper` contains the 237 trees for the bands above $0.65$ (Certificate 15.1) and the folder `Direct` the 28 cases that are excluded directly (Certificate 15.3) | 790 | `T17.CertifiedTrees.selected_all`, `T17.CertifiedTrees.all_pilots` |
| [Isolated](Isolated) | A largest diagonal on the equator with an inner product between $0.38$ and $0.44$ has another diagonal with an inner product above $0.35$ (Section 15, Certificate 15.2) | 25 | `T17.Isolated.mark_bound` |
| [Groups](Groups) | The 21 trees that treat all marks of a graph together (Section 15, Certificate 15.4), one folder for each graph; the number of the folder is the index of the graph in the list of the 33 | 2,089 | `T17.GroupRuns.all`, `T17.allLarge` |

The sections and the numbers of the certificates are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). Two points
are *in contact*, or neighbours, if their inner product is at least $0.33$; a *minimizer* is a
global minimizer of the energy; the *candidate* is the configuration of the theorem; and the
*diagonals* are ten pairs of points that are in contact in some of the 33 graphs and not in
others. The certificates for the candidate itself (its height, its energy, and the local
constants of Sections 3 and 4), for the 33 graphs and for the angle estimate of Section 13 have
their data in the modules of [LeanCode/T17](../LeanCode/T17).

The folders `Maps`, `Screen5`, `Groups` and `Rank` contain 85 % of the modules, and `Rank`,
`Groups` and `Screen5` three quarters of the 2.5 GB.

## Data modules

A data module contains natural numbers, most of them in hexadecimal notation (`hex% "…"`),
definitions that arrange them, and theorems that the Lean kernel proves by evaluating a checker on
the data: theorems of the form `check data = true := by decide +kernel`. Some modules of the
folders only join the statements of other modules of their family. All of them were written by
programs. The header of a module names its program; the programs are not part of this repository,
and nothing in the verification depends on them: Lean checks the modules as they are.

The unpacked modules have 10.1 GB. No packed file is larger than 4 MB.

## Unpacking

Lean needs the data modules as `.lean` files in `LeanCode/T17`. From the root of the repository:

```sh
python3 Certificates/unpack.py
```

This writes `LeanCode/T17/<Name>.lean` for every `<Name>.lean.xz` below this folder and then
compares all 14,755 modules of the three libraries with [MANIFEST.sha256](MANIFEST.sha256), which
lists the SHA-256 of every module, a data module in its unpacked form. The program needs Python 3
only.

```sh
python3 Certificates/unpack.py --check    # only compare the modules with the manifest
python3 Certificates/unpack.py --clean    # remove the unpacked modules again
```

On Linux the comparison can also be made from the root of the repository by
`sha256sum --quiet -c Certificates/MANIFEST.sha256`. The file
[LeanCode/T17/.gitignore](../LeanCode/T17/.gitignore) keeps the unpacked modules out of the
repository.
