# LeanCode

The Lean code of the verification: the checkers with their soundness theorems, the enumeration of
the contact graphs, and the analytic part of the proof. The folder is the source directory of
three Lake libraries; the module `T17.Rigidity` is the file `T17/Rigidity.lean`.

| Path | Contents |
| --- | --- |
| [T17](T17) | The proof of the theorem for 17 points. The folder holds 2,943 modules with 410,207 lines: definitions, soundness theorems, the analytic arguments, and the certificates with little data. All modules lie in this one folder, and the name of a module begins with the name of its topic; the table below lists the topics. The 11,750 data modules of the certificates are modules of the same library. They are stored in [Certificates](../Certificates), and [Certificates/unpack.py](../Certificates/unpack.py) writes them into this folder. |
| [CAP](CAP) | Checkers and soundness theorems that are not specific to seventeen points, from the library Lean4CAP: packed arithmetic (`Core`), enumeration of plane graphs (`Enum`), interval arithmetic (`Interval`), positive semidefinite matrices (`PSD`), the three-point bound (`Schema`), the sign of a polynomial on a box by subdivision of Bernstein coefficients (`Subdivision`), the sign of a polynomial on an interval (`UniPos`), and weighted sums of squares (`Wsos`). 61 files with 15,338 lines. |
| [CAPNumeral](CAPNumeral) | The notation `hex% "…"` for large natural numbers. It is an elaborator that Lake compiles to native code; it only produces `Nat` literals, and the kernel checks every statement about them. |

The proof ends in [Showcase_WithProofs.lean](../Showcase_WithProofs.lean), which derives the
theorem `Thomson17.thomson_17_points` from `T17.allCertificates` of
[T17/CapSummary.lean](T17/CapSummary.lean) and from the theorems of this library on the critical
height, the symmetry group and the faces.

A checker is a function with values in `Bool` that computes with natural numbers and integers. A
certificate is accepted by a theorem `check data = true := by decide +kernel`, which the Lean
kernel proves by evaluating the checker; the soundness theorem of the checker turns this into a
mathematical statement. The elaborator `hex%` only writes number literals, which the kernel checks
like every other term. No file uses `native_decide`, `sorry` or an additional axiom.

## The modules of T17

The sections are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). The
second column gives the number of the modules that are stored in this folder.

| Modules | Number | Topic |
| --- | ---: | --- |
| `Basic`, `Ring…`, `Height…`, `Bracket…` | 12 | Section 3. Configurations, energy and congruence (`Basic`); the configuration $X(h)$, its energy as a function of $h$, convexity in $h^2$ and the uniqueness of the critical point (`T17.critical_unique`); the enclosure of the critical height and of the energy with balls of 448 binary places (`T17.C01_critical`); the table of reference inner products (`T17.C01_reference`). |
| `Minimizer`, `Stationary` | 2 | Section 3. Existence of a minimizer (`T17.exists_minimizer`) and the equations of equilibrium (`T17.stationary_of_minimizes`). |
| `Align`, `Frame`, `Procrustes`, `Motion`, `Chord`, `Local…`, `Factor…`, `Gap`, `Rigidity` | 18 | Section 4. Alignment by an orthogonal map (`T17.alignment`), the estimate for the inverse distance (`T17.Local.chord`), the quadratic form and its positivity (`T17.Factor.localBounds`), and uniqueness near the candidate (`T17.rigidity`, `T17.gram_near`). `Rigidity` also contains the conclusion of Section 14 (`T17.small_max`). |
| `Separation…`, `Crossing…`, `Bern…` | 115 | Sections 5 and 6. The positive kernels and the accounting lemma, the checker for polynomial inequalities, the bound $0.734$ for the inner products (`T17.C03`), and the constraints on two contacts that would cross (`T17.C04`). |
| `Draw…` | 15 | Section 6. The contact graph as a map on the sphere: the cyclic order of the neighbours, faces, and Euler's formula (`T17.contact_ordered`, `T17.Drawing.euler`). |
| `Valence…`, `Count…`, `Curve…`, `Degrees` | 59 | Section 7. Four, five or six neighbours (`T17.C05`) and the two counting inequalities (`T17.C06`, `T17.Counts.reduce`); polynomial approximations of the Coulomb kernel for these bounds (`Curve…`). |
| `Angle…`, `Marked…`, `Ordinary…` | 386 | Sections 8 and 13. Angles at a point, common neighbours, connectivity (`T17.Drawing.three_connected`), the intervals for the inner products (`T17.C08`, with further modules among `Labels…`), and the angle estimate at a vertex of degree six (`T17.Angle.Star.simultaneous`). |
| `Map…`, `Contract…`, `Last…`, `Finite…` | 689 | Section 9. Completion of the contact map to a triangulation, contraction to the octahedron, the layers of triangulations (`T17.Maps.Layers.all_generated`), the reverse walk and its 76 chapters (`T17.fullReverse`). |
| `Rank…`, `Matrix…` | 205 | Section 10. The bounds that depend on the statistics of a graph (`T17.Rank.histograms`) and the rank bound (`T17.Rank.Direct.direct_bound`). |
| `Packed…`, `Screen…`, `Screen5…`, `Screen6…`, `Speed…`, `Trees`, `Min17…` | 186 | Section 11. The packed energy test on a box (`T17.Packed.leaf_sound`), the box of a graph (`T17.Screen5.domain_of_contacts`), subdivision trees (`T17.Trees.accepts_sound`), and the screening of the catalogue (`T17.verifiedScreen`). |
| `Labels…`, `Links…` | 145 | Sections 12 and 13. The 33 graphs, the forty common edges and the ten diagonals, marks and patterns (`T17.Labels.counts`, `T17.Labels.A16`, `T17.Labels.A19`), and the vertices of degree six of the 33 graphs (`T17.Links.counts`). |
| `Inner…`, `Exterior…` | 59 | Section 14. The bound with a penalty (`T17.C13`) and the bound from the equilibrium (`T17.C14_with_domains`). |
| `Tree…`, `Isolated…`, `Group…`, `All…` | 1,039 | Section 15. The trees for a marked diagonal, the isolated maximum (`T17.Isolated.mark_bound`), and the trees for all marks of a graph with the rules for the maximum and for relabellings (`T17.GroupRuns.all`, `T17.allLarge`). |
| `Global`, `Reduction`, `Cap…` | 5 | Section 16. The assembly of the proof (`T17.minimizer_congruent`, `T17.global_comparison`, `T17.Obligations`, `T17.CapInputs.finish`, `T17.allCertificates`). |
| `Symmetry…`, `Faces…` | 8 | Section 17. The symmetry group (`T17.symmetry`) and the faces (`T17.exposed_faces`). |

A family of modules often spans two sections, because the same checker serves several
certificates; the table gives the section in which the family is first used.

## The labels of the points

The statement of [Showcase.lean](../Showcase.lean) lists the points ring by ring: the poles are 0
and 1, the upper pentagon is 2 to 6, the lower pentagon 7 to 11, and the pentagon on the equator
12 to 16. The certificates number the points differently. The permutation `T17.Labels.order` of
[T17/Labels.lean](T17/Labels.lean) takes a label of the statement to the label of the
certificates, and Table 1 of [AnalyticArguments](../AnalyticArguments) gives both labels of every
point.

## Names in the comments

The comments of the files use the following names.

| Name | Meaning |
| --- | --- |
| `C01` to `C17`, `A01` to `A21` | The numbers of the certificates and of the analytic steps in the reference proof, an earlier computer-assisted proof of the theorem that does not use Lean. The theorems `T17.C01_critical`, `T17.C03`, `T17.C04`, `T17.C05`, `T17.C06`, `T17.C08`, `T17.C13`, `T17.C14_with_domains` and `T17.Labels.A16`, `T17.Labels.A19` are named after them; Table 5 of [AnalyticArguments](../AnalyticArguments) gives the certificates of the note with their theorems. `Section …` and `§…` in a comment refer to the sections of the reference proof, whose order is nearly that of the note. |
| the candidate | The configuration $X(h)$ of the theorem at the critical height. |
| the reference | The table `T17.referenceTable` of 136 rational inner products near those of the candidate. |
| contact, link, fan, star | Two points are in contact if their inner product is at least $0.33$. The link of a point is the cycle of its neighbours, a fan is a point with its neighbours in their cyclic order, and a star is a point of degree six with two opposite neighbours. |
| key, catalogue, family | A key is a natural number that encodes a graph on the seventeen points, the catalogue is the list of the 1,050,193 graphs of the enumeration, and a family is the part of the catalogue with a given number of quadrilateral faces. |
| price, slot, leaf | The price of a box is the lower bound for the energy on it; a slot is a field of bits in a packed number; a leaf is a box of a subdivision tree on which the test succeeds. |
| mark, pattern, group | A mark is a diagonal at which the largest diagonal inner product is attained, a pattern is the set of the diagonals of a graph after the relabelling that moves the mark to a fixed place, and a group is one of the 21 graphs whose marks are treated in one tree. |
| generated modules | The data modules of [Certificates](../Certificates). |
| `tools/…`, `scratch/…` and other programs and files | The programs that computed the certificates and wrote the data modules, and their inputs. They are not part of this repository, and nothing in the verification depends on them. |
