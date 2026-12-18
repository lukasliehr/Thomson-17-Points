# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the strategy, the statements that Lean takes from the certificates, and the arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof starts from an arbitrary global minimizer and uses two facts about it: its energy does
not exceed the energy of the candidate, and it is in equilibrium. Step by step it derives that the
minimizer lies in a small neighbourhood of the candidate, where a quadratic estimate gives
uniqueness.

* Section 1 states the theorem, which is the statement of [Showcase.lean](../Showcase.lean), and
  gives the two numberings of the points: the labels of the statement and the labels of the
  certificates.
* Section 2 describes the whole proof in eight steps, explains what a certificate is, and names
  the reference proof, an earlier computer-assisted proof that does not use Lean.
* Section 3 treats the candidate: the energy of two poles and three pentagons as a function of
  the height $h$ of the upper pentagon, its convexity in $h^2$, the critical height with 107
  decimal places and the energy with 100, and the equations of equilibrium. It also proves that
  a minimizer exists and is in equilibrium.
* Section 4 proves uniqueness near the candidate: a minimizer whose 136 inner products differ
  from those of the candidate by less than $0.009$ in the Euclidean norm is congruent to it. The
  proof aligns the two configurations by an orthogonal map and uses a quadratic form of size 51.
* Section 5 contains the lower bounds for the energy that the certificates use: positive kernels
  of Legendre polynomials, three-point terms, the equations of equilibrium as additional
  identities, and the polynomial inequalities by which a bound is checked.
* Sections 6 to 8 describe the contact graph of a minimizer, in which two points are joined if
  their inner product is at least $0.33$: the inner products are at most $0.734$, contacts do not
  cross, every point has four, five or six neighbours, the faces are triangles and at most six
  quadrilaterals, the graph is 3-connected, and each inner product lies in an interval that
  depends on the common neighbours of the pair.
* Section 9 enumerates all graphs with these properties: the contact map is completed to a
  triangulation, every such triangulation arises from the octahedron by vertex splits, and a walk
  that removes edges again reaches every possible contact graph. The result is a catalogue of
  1,050,193 graphs.
* Sections 10 and 11 exclude all graphs of the catalogue except 33 by bounds for the energy: a
  bound from the rank of the Gram matrix, a bound on the box of intervals of a graph, and bounds
  on the boxes of a subdivision.
* Sections 12 and 13 describe the 33 graphs. They have forty edges in common and differ in ten
  diagonals of five quadrilaterals; an estimate for the angles at a vertex with six neighbours is
  proved for later use.
* Section 14 treats the case in which the ten diagonals are small: a bound with a quadratic
  penalty near the candidate and a bound from the equations of equilibrium far from it show that
  the minimizer lies in the neighbourhood of Section 4.
* Section 15 excludes a large diagonal by subdivision trees, in which the largest diagonal is
  marked.
* Section 16 assembles the proof of the theorem and describes the same steps in Lean.
* Section 17 determines the symmetry group and the faces of the convex hull of the candidate.
* Section 18 describes the Lean files, lists the certificates with their theorems and data
  (Table 5), and compares the sizes of the computations with the reference proof (Table 6).

The note states the finite parts of the proof as certificates: for each it says what is asserted,
on which data the computation runs, and which Lean theorem contains it. To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
