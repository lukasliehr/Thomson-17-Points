# The Thomson problem for 17 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Thomson problem for
$N=17$ points on the sphere $S^2$. The main theorem says that the Coulomb energy has a minimizer,
that the minimizer is unique up to orthogonal transformations and relabelling of the points, that
it consists of the two poles and of the corners of three regular pentagons, that its symmetry
group is the group $D_{5h}$ of a prism over a regular pentagon, that its convex hull is a
polyhedron with 45 edges and 30 triangular faces, and where it lies: the minimizer is determined
by one number, the height of the upper pentagon, which is given up to $3\cdot10^{-107}$, and the
minimal energy is given up to $10^{-100}$.

Two parts of the theorem describe the shape of the minimizer. The first is its symmetry group
$D_{5h}$, which consists of twenty orthogonal transformations. Ten of them are rotations: the identity, the rotations by $2\pi/5$, $4\pi/5$, $6\pi/5$ and $8\pi/5$
about the axis through the poles, and the rotations by $\pi$ about five axes that are
perpendicular to it. The other ten are the reflection in the plane of the equator, the reflections
in five planes through the poles, and the four rotations by $2\pi/5$, $4\pi/5$, $6\pi/5$ and
$8\pi/5$ about the axis through the poles, each followed by the reflection in the plane of the
equator. These twenty map the minimizer onto itself, and no other orthogonal transformation does.
In particular the minimizer is its own mirror image. The points are three orbits of the group: the two poles, the ten corners of the upper and of the lower
pentagon, and the five corners of the pentagon on the equator, which lie on the five twofold axes,
one on each. The second part is the polyhedron: the points are the vertices of a convex polyhedron
with 45 edges and 30 faces, all of which are triangles, and the theorem lists the edges and the
faces. The faces are the five triangles at each pole, ten triangles with two corners in the upper or in the lower
pentagon and one on the equator, and ten triangles with one such corner and two on the equator. The
five points on the equator have six neighbours and the other twelve points have five.

![The minimizer for 17 points on the unit sphere, rotating about its fivefold axis.](Visualization/thomson-17-minimizer.svg)

## Preliminaries

For a configuration $Y=(y_0,\ldots,y_{16})$ of distinct points on $S^2$ let

```math
E(Y)=\sum_{0\le i\lt j\le 16}\frac{1}{\lVert y_i-y_j\rVert}.
```

For $-1\lt z\lt 1$ and an angle $\varphi$ let $R(z,\varphi)$ be the regular pentagon at the height
$z$ with the five corners

```math
\left(\sqrt{1-z^2}\,\cos\theta_j,\ \ \sqrt{1-z^2}\,\sin\theta_j,\ \ z\right),\qquad
\theta_j=\varphi+\frac{2\pi j}{5},\quad j=0,\ldots,4 .
```

For a number $h$ let $X(h)=(x_0,\ldots,x_{16})$ be the configuration of the following seventeen
points, in this order: the north pole $(0,0,1)$, the south pole $(0,0,-1)$, the five corners of
$R(h,0)$, the five corners of $R(-h,0)$, and the five corners of $R(0,\pi/5)$. So the poles are
$x_0$ and $x_1$, the upper pentagon is $x_2,\ldots,x_6$, the lower pentagon is $x_7,\ldots,x_{11}$,
and the pentagon on the equator is $x_{12},\ldots,x_{16}$. The upper and the lower pentagon are
aligned, and the pentagon on the equator is turned by $36^\circ$ against them.

The symmetries of a prism over a regular pentagon are the following twenty maps: for
$k=0,\ldots,4$ and signs $\sigma,\tau\in\lbrace 1,-1\rbrace$ let

```math
S_{k,\sigma,\tau}(p_1,p_2,p_3)=\bigl(c_k\,p_1-s_k\,p_2,\ \ \sigma\,(s_k\,p_1+c_k\,p_2),\ \ \tau\,p_3\bigr),
\qquad c_k=\cos\frac{2\pi k}{5},\quad s_k=\sin\frac{2\pi k}{5}.
```

The map $S_{k,\sigma,\tau}$ rotates a point by the angle $2\pi k/5$ about the axis through the
poles and then multiplies its second coordinate by $\sigma$ and its third coordinate by $\tau$.
Let

```math
\begin{aligned}
h_0&=0.60955759905548077721143918615883496112699926270501\\
&\qquad\,\,56274660955435097601819388177560495948728383066348\\
&\qquad\,\,9325383,\\
E_0&=106.05040482861870476972395936228049098212702274262554\\
&\qquad\,\,\,\,\,\,\,77361700844476932388188128570602309283063754906917.
\end{aligned}
```

The lines of digits of $h_0$ are one number with 107 decimal places, and those of $E_0$ are one
number with 100 decimal places.

## Formalized theorem

**Theorem.** There exists a real number $h$ with $h_0\lt h\lt h_0+3\cdot10^{-107}$ such that the
configuration $X=X(h)$ has the following properties:

1. The number $h$ is the only critical height: it is the only number $t$ with $0\lt t\lt 1$ at
   which the derivative of the function $t\mapsto E(X(t))$ vanishes.
2. $X$ consists of 17 distinct points of $S^2$. Every configuration $Y$ of 17 distinct points on
   $S^2$ satisfies $E(Y)\ge E(X)$, with equality if and only if $Y$ arises from $X$ by an
   orthogonal transformation and a relabelling of the points.
3. The symmetry group of $X$ is the group $D_{5h}$ of a prism over a regular pentagon: the twenty
   maps $S_{k,\sigma,\tau}$ map the set $\lbrace x_0,\ldots,x_{16}\rbrace$ onto itself, and they
   are the only orthogonal transformations of $\mathbb{R}^3$ with this property.
4. The convex hull of $X$ is a polyhedron with 17 vertices, 45 edges and 30 triangular faces. Its
   faces are the triangles with the corners $x_i,x_j,x_k$ for the 30 triples $(i,j,k)$ below, and
   its edges are the 45 sides of these triangles. Precisely: if a plane has all points of $X$ on
   one side and contains at least one of them, then the points of $X$ in the plane are a single
   point, or the two end points of an edge, or the three corners of a face; and every point, every
   edge and every face arises from such a plane.
5. The minimal energy satisfies $E_0\lt E(X)\lt E_0+10^{-100}$.

The 30 triples of the faces are

```math
\begin{gathered}
(0,2,3),\ (0,2,6),\ (0,3,4),\ (0,4,5),\ (0,5,6),\ (1,7,8),\ (1,7,11),\ (1,8,9),\\
(1,9,10),\ (1,10,11),\ (2,3,12),\ (2,6,16),\ (2,12,16),\ (3,4,13),\ (3,12,13),\\
(4,5,14),\ (4,13,14),\ (5,6,15),\ (5,14,15),\ (6,15,16),\ (7,8,12),\ (7,11,16),\\
(7,12,16),\ (8,9,13),\ (8,12,13),\ (9,10,14),\ (9,13,14),\ (10,11,15),\ (10,14,15),\ (11,15,16).
\end{gathered}
```

The first property determines $h$, and the bounds for $h$ say that the first 106 decimal places of
$h_0$ are those of $h$. By the second property every minimizer arises from $X$ by an orthogonal
transformation $U$ and a relabelling. So its symmetry group consists of the twenty transformations
$USU^{-1}$, where $S$ runs through the symmetry group of $X$, and its convex hull is a polyhedron
with the same edges and faces after the relabelling. By the fifth property the digits of $E_0$ are
the first 100 decimal places of the minimal energy.

`thomson_17_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and imports
only Mathlib.

```lean
theorem thomson_17_points :
    ∃ h : ℝ,
      h₀ < h ∧ h < h₀ + 3 / 10 ^ 107 ∧
      (∀ t, IsCriticalHeight t ↔ t = h) ∧
      IsUniqueMinimizer (X h) ∧
      HasSymmetryGroupD5h (X h) ∧
      IsPolyhedron (X h) ∧
      E₀ < E (X h) ∧ E (X h) < E₀ + 1 / 10 ^ 100
```

The configuration and the first property are the following definitions of the same file. Here
`pentagon z φ j` is the corner $j$ of the pentagon $R(z,\varphi)$, `!₂[x, y, z]` is the vector
with the coordinates $(x,y,z)$, and `HasDerivAt f 0 h` says that the function `f` has the
derivative $0$ at `h`.

```lean
def pentagon (z φ : ℝ) (j : ℕ) : Point :=
  !₂[√(1 - z ^ 2) * cos (φ + 2 * π * j / 5), √(1 - z ^ 2) * sin (φ + 2 * π * j / 5), z]

def X (h : ℝ) : Fin 17 → Point :=
  ![!₂[0, 0, 1], !₂[0, 0, -1],
    pentagon h 0 0, pentagon h 0 1, pentagon h 0 2, pentagon h 0 3, pentagon h 0 4,
    pentagon (-h) 0 0, pentagon (-h) 0 1, pentagon (-h) 0 2, pentagon (-h) 0 3, pentagon (-h) 0 4,
    pentagon 0 (π / 5) 0, pentagon 0 (π / 5) 1, pentagon 0 (π / 5) 2, pentagon 0 (π / 5) 3,
    pentagon 0 (π / 5) 4]

def IsCriticalHeight (h : ℝ) : Prop :=
  0 < h ∧ h < 1 ∧ HasDerivAt (fun t => E (X t)) 0 h
```

The third and the fourth property are the following definitions. In the first two `signs` is the
list of the two signs $1$ and $-1$, `symmetry k s t` is the map $S_{k,\sigma,\tau}$ for the signs
`signs s` and `signs t`, and `IsSymmetry f Z` says that `f` maps the set of the points of `Z` onto
itself. In the other two `edges` and `triangles` are the lists of the 45 pairs and of the 30
triples, and `inner ℝ u p` is the inner product. Lean numbers the points from 0 to 16, as above,
and the coordinates from 0 to 2.

```lean
def symmetry (k : Fin 5) (s t : Fin 2) (p : Point) : Point :=
  !₂[cos (2 * π * k / 5) * p 0 - sin (2 * π * k / 5) * p 1,
    signs s * (sin (2 * π * k / 5) * p 0 + cos (2 * π * k / 5) * p 1),
    signs t * p 2]

def HasSymmetryGroupD5h (Z : Fin 17 → Point) : Prop :=
  (∀ k s t, IsSymmetry (symmetry k s t) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ∃ k s t, ⇑U = symmetry k s t

def IsFace (Z : Fin 17 → Point) (S : Set (Fin 17)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

def IsPolyhedron (Z : Fin 17 → Point) : Prop :=
  ∀ S : Set (Fin 17), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})
```

<table><tr><td>

**Dependencies:** The proof of `thomson_17_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms. The proof takes the
  statements of the certificates from `T17.allCertificates`. The lemmas before it translate the
  definitions of the statement into those of the library `T17`: `X_eq` and `E_eq` for the
  configuration and the energy, `hasSymmetryGroupD5h` for the symmetry group and `isPolyhedron`
  for the polyhedron.
- [LeanCode/T17/Global.lean](LeanCode/T17/Global.lean): the last step of the proof. The structure
  `T17.Exclusions` consists of three statements about an arbitrary global minimizer: its contact
  graph is one of 33 graphs, the certificates for a large diagonal hold, and an energy bound holds
  far from the candidate. `T17.minimizer_congruent` derives from them that every minimizer is
  congruent to $X(h)$, and `T17.global_comparison` derives the second property of the theorem.
- [LeanCode/T17/Reduction.lean](LeanCode/T17/Reduction.lean) and
  [LeanCode/T17/CapSummary.lean](LeanCode/T17/CapSummary.lean): the analytic reduction.
  `T17.Obligations` splits the statement on the contact graph into the degrees, the drawing of the
  graph on the sphere and the enumeration; `T17.CapInputs` names the two largest computations;
  `T17.CapInputs.finish` derives the obligations from them and from the other certificates, and
  `T17.allCertificates` proves `T17.CapInputs`.
- [LeanCode/T17/BracketComplete.lean](LeanCode/T17/BracketComplete.lean) and
  [LeanCode/T17/HeightUnique.lean](LeanCode/T17/HeightUnique.lean): the critical height with its
  107 decimal places and the 100 decimal places of the energy (`T17.C01_critical`), and the
  uniqueness of the critical height (`T17.critical_unique`).
- [LeanCode/T17/Minimizer.lean](LeanCode/T17/Minimizer.lean) and
  [LeanCode/T17/Stationary.lean](LeanCode/T17/Stationary.lean): existence of a minimizer
  (`T17.exists_minimizer`) and the equations of equilibrium at a minimizer
  (`T17.stationary_of_minimizes`).
- [LeanCode/T17/Rigidity.lean](LeanCode/T17/Rigidity.lean) and
  [LeanCode/T17/Gap.lean](LeanCode/T17/Gap.lean): uniqueness near the candidate. A minimizer whose
  136 inner products are close to those of the candidate is congruent to it (`T17.rigidity`,
  `T17.gram_near`), and `T17.small_max` concludes the case in which the ten diagonals are small.
- [LeanCode/T17/Symmetry.lean](LeanCode/T17/Symmetry.lean): the symmetry group. The twenty maps
  are the transformations `T17.Pentagon.ρ u`; they map the configuration onto itself
  (`T17.Pentagon.in_stabilizer`), and no further orthogonal transformation does
  (`T17.Pentagon.range_ρ`).
- [LeanCode/T17/FacesSupport.lean](LeanCode/T17/FacesSupport.lean) and
  [LeanCode/T17/FacesWitness.lean](LeanCode/T17/FacesWitness.lean): the polyhedron. Every face
  lies in one of the 30 triangles (`T17.Pentagon.covered`), and the triangles and their sides are
  faces (`T17.Pentagon.expose_triangle`, `T17.Pentagon.expose_edge`). These modules and the
  module of the symmetry group use no certificate.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the strategy, the statements that Lean takes from the certificates, and the arguments that lead from them to the theorem, with the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code of the verification: checkers and their soundness theorems (`CAP`), the reader of hexadecimal numerals (`CAPNumeral`), and the proof for 17 points (`T17`): 2,943 modules with definitions, soundness theorems, analytic arguments and small certificates. |
| [Certificates](Certificates) | The data of the certificates: 11,750 further modules of the library `T17`, stored compressed (2.5 GB), the list of the SHA-256 of all modules, and the program that unpacks them into `LeanCode/T17`. |
| [Visualization](Visualization) | The animation above, an SVG file of 125 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To unpack the certificates and to compile both showcase
files with everything that they import, run

```sh
python3 Certificates/unpack.py
lake exe cache get
lake build
```

`Showcase.lean` produces one expected `sorry` warning. `Certificates/unpack.py` writes the 11,750
data modules into `LeanCode/T17` and compares all 14,755 modules of the three libraries with the
SHA-256 values of [Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256); it needs Python 3
only. The unpacked modules need 10.1 GB of disk space.

`lake build` compiles 14,755 modules of this repository on top of Mathlib. The last module,
`Showcase_WithProofs`, loads the proofs of all certificates and needs about 17 GB of memory. The
environment variable `LEAN_NUM_THREADS` sets the number of modules that are compiled at a time.
The proof was compiled in stages while it was developed, and every module of the three libraries
is byte for byte the module of that verified build, as the manifest records; the two showcase
files were compiled on top of that build. The time of one uninterrupted build of this repository
has not been measured.

## The reference proof

An earlier computer-assisted proof of the theorem, with programs in Python and C++ that verify its
own certificates, preceded the formalization. The Lean proof follows its mathematical strategy and
does not use any of its programs or results;
[AnalyticArguments](AnalyticArguments) describes the differences and compares the sizes of the
computations.
