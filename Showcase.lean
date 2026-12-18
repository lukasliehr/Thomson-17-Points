import Mathlib

/-!
# The Thomson problem for 17 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 17`: the minimizer consists of the two poles and of the
corners of three regular pentagons, one above the equator, one below it and one on it; it is
unique up to orthogonal transformations and relabelling of the points, its symmetry group is the
group `D₅ₕ` of a prism over a regular pentagon, which has twenty elements, and its convex hull is
a polyhedron with 45 edges and 30 triangular faces.

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase_WithProofs.lean`.
-/

noncomputable section

namespace Thomson17

open Real

/-! ## Configurations and Coulomb energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Seventeen distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 17 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The Coulomb energy, summed over the 136 unordered pairs of points.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 17 → Point) : ℝ :=
  ∑ i : Fin 17, ∑ j : Fin 17 with i < j, 1 / ‖Y i - Y j‖

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of
the orthogonal transformations, and `Equiv.Perm (Fin 17)` is the type of the permutations of the
labels `0, …, 16`. -/
def Congruent (Y Z : Fin 17 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 17)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration that attains the global minimum of the energy, and equality occurs
exactly at its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 17 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-! ## Two poles and three pentagons -/

/-- The corner `j` of a regular pentagon on the sphere: the point at the height `z` with the
longitude `φ + 2πj/5`. The five corners `j = 0, …, 4` lie on the circle of the radius `√(1 - z²)`
at the height `z`, and `φ` is the longitude of the corner `0`. Here `!₂[x, y, z]` is the Euclidean
vector with coordinates `(x, y, z)`. -/
def pentagon (z φ : ℝ) (j : ℕ) : Point :=
  !₂[√(1 - z ^ 2) * cos (φ + 2 * π * j / 5), √(1 - z ^ 2) * sin (φ + 2 * π * j / 5), z]

/-- `X(h)` consists of the north pole, of the south pole, of the five corners of a regular
pentagon at the height `h`, of the five corners of the pentagon below it at the height `-h`, and
of the five corners of a regular pentagon on the equator, which is turned by `π/5`, that is, by
36 degrees, against the other two. Here `![x₀, …, x₁₆]` is the family with the entries
`x₀, …, x₁₆`. -/
def X (h : ℝ) : Fin 17 → Point :=
  ![!₂[0, 0, 1], !₂[0, 0, -1],
    pentagon h 0 0, pentagon h 0 1, pentagon h 0 2, pentagon h 0 3, pentagon h 0 4,
    pentagon (-h) 0 0, pentagon (-h) 0 1, pentagon (-h) 0 2, pentagon (-h) 0 3, pentagon (-h) 0 4,
    pentagon 0 (π / 5) 0, pentagon 0 (π / 5) 1, pentagon 0 (π / 5) 2, pentagon 0 (π / 5) 3,
    pentagon 0 (π / 5) 4]

/-- `h` is a critical height: it lies strictly between `0` and `1`, and the energy `E(X(t))`, as a
function of the height `t`, has the derivative `0` at `t = h`. -/
def IsCriticalHeight (h : ℝ) : Prop :=
  0 < h ∧ h < 1 ∧ HasDerivAt (fun t => E (X t)) 0 h

/-! ## The symmetry group -/

/-- The two signs. -/
def signs : Fin 2 → ℝ :=
  ![1, -1]

/-- The twenty symmetries of a prism over a regular pentagon whose axis is the third coordinate
axis: the map `symmetry k s t` rotates a point by the angle `2πk/5` about this axis and then
multiplies its second coordinate by `signs s` and its third coordinate by `signs t`. For
`s = 0` and `t = 0` these are the five rotations about the axis, the identity among them. The maps
with `s = 1` and `t = 0` are the reflections in the five planes through the axis and a corner of
the upper pentagon, the maps with `s = 1` and `t = 1` are the rotations by `π` about five axes in
the plane of the equator, and the maps with `s = 0` and `t = 1` are the five rotations about the
axis, each followed by the reflection in the plane of the equator. -/
def symmetry (k : Fin 5) (s t : Fin 2) (p : Point) : Point :=
  !₂[cos (2 * π * k / 5) * p 0 - sin (2 * π * k / 5) * p 1,
    signs s * (sin (2 * π * k / 5) * p 0 + cos (2 * π * k / 5) * p 1),
    signs t * p 2]

/-- The map `f` of `ℝ³` is a symmetry of the configuration `Z`: it maps the set of the points of
`Z` onto itself. Here `Set.range Z` is the set `{Z 0, …, Z 16}` of the points of `Z`, and
`f '' S` is the image of the set `S` under `f`. -/
def IsSymmetry (f : Point → Point) (Z : Fin 17 → Point) : Prop :=
  f '' Set.range Z = Set.range Z

/-- The symmetry group of `Z` is the group `D₅ₕ` of a prism over a regular pentagon: the twenty
maps `symmetry k s t` are symmetries of `Z`, and every orthogonal transformation that is a
symmetry of `Z` is one of them. Here `⇑U` is the orthogonal transformation `U` as a map of
`ℝ³`. -/
def HasSymmetryGroupD5h (Z : Fin 17 → Point) : Prop :=
  (∀ k s t, IsSymmetry (symmetry k s t) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ∃ k s t, ⇑U = symmetry k s t

/-! ## The polyhedron -/

/-- The 45 edges of the polyhedron, as pairs of labels. -/
def edges : List (Fin 17 × Fin 17) :=
  [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 3),
   (2, 6), (2, 12), (2, 16), (3, 4), (3, 12), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14),
   (5, 15), (6, 15), (6, 16), (7, 8), (7, 11), (7, 12), (7, 16), (8, 9), (8, 12), (8, 13),
   (9, 10), (9, 13), (9, 14), (10, 11), (10, 14), (10, 15), (11, 15), (11, 16), (12, 13),
   (12, 16), (13, 14), (14, 15), (15, 16)]

/-- The 30 triangular faces of the polyhedron, as triples of labels. -/
def triangles : List (Fin 17 × Fin 17 × Fin 17) :=
  [(0, 2, 3), (0, 2, 6), (0, 3, 4), (0, 4, 5), (0, 5, 6), (1, 7, 8), (1, 7, 11), (1, 8, 9),
   (1, 9, 10), (1, 10, 11), (2, 3, 12), (2, 6, 16), (2, 12, 16), (3, 4, 13), (3, 12, 13),
   (4, 5, 14), (4, 13, 14), (5, 6, 15), (5, 14, 15), (6, 15, 16), (7, 8, 12), (7, 11, 16),
   (7, 12, 16), (8, 9, 13), (8, 12, 13), (9, 10, 14), (9, 13, 14), (10, 11, 15), (10, 14, 15),
   (11, 15, 16)]

/-- The points of `Z` with a label in `S` form a face of the convex hull of `Z`: there is a plane
`⟨u, p⟩ = c` with all points of `Z` on one side, `⟨u, Z i⟩ ≤ c`, that contains the points with a
label in `S` and no other point of `Z`, and `S` is not empty. Here `inner ℝ u p` is the inner
product `⟨u, p⟩` of `ℝ³`. -/
def IsFace (Z : Fin 17 → Point) (S : Set (Fin 17)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

/-- The convex hull of `Z` is a polyhedron with the 17 vertices `Z 0, …, Z 16`, the 45 edges of the
list `edges` and the 30 triangular faces of the list `triangles`: the faces of `Z` are its single
points, the pairs of `edges` and the triples of `triangles`, and no other sets. -/
def IsPolyhedron (Z : Fin 17 → Point) : Prop :=
  ∀ S : Set (Fin 17), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})

/-! ## The main theorem -/

/-- A decimal number with 107 decimal places, which approximates the height `h` of the theorem
from below. -/
def h₀ : ℝ :=
  0.60955759905548077721143918615883496112699926270501562746609554350976018193881775604959487283830663489325383

/-- A decimal number with 100 decimal places, which approximates the minimal energy from below. -/
def E₀ : ℝ :=
  106.0504048286187047697239593622804909821270227426255477361700844476932388188128570602309283063754906917

/-- **The Thomson problem for 17 points.** There is a real number `h` with the following
properties.

* `h` lies strictly between `h₀` and `h₀ + 3 · 10⁻¹⁰⁷`, so that the first 106 decimal places of
  `h₀` are those of `h`.
* `h` is the only critical height: it is the only number `t` between `0` and `1` at which the
  derivative of the function `E(X(t))` vanishes. This determines `h`.
* `X(h)` is a configuration of 17 distinct points on the unit sphere, every such configuration `Y`
  satisfies `E(X(h)) ≤ E(Y)`, and equality holds exactly when `Y` arises from `X(h)` by an
  orthogonal transformation and a relabelling of the points.
* The symmetry group of `X(h)` is the group `D₅ₕ` of a prism over a regular pentagon: the twenty
  maps `symmetry k s t` map the set of the points of `X(h)` onto itself, and they are the only
  orthogonal transformations with this property.
* The convex hull of `X(h)` is a polyhedron with 17 vertices, 45 edges and 30 triangular faces: a
  plane that has all points of `X(h)` on one side and contains one of them contains exactly one of
  them, or the two points of one of the 45 edges, or the three points of one of the 30 triangles,
  and each of these sets occurs.
* The minimal energy `E(X(h))` lies strictly between `E₀` and `E₀ + 10⁻¹⁰⁰`, so that the digits of
  `E₀` are its first 100 decimal places.

Every minimizer arises from `X(h)` by an orthogonal transformation and a relabelling of the
points, so that its symmetry group and its convex hull arise from those of `X(h)` by the same
orthogonal transformation. -/
theorem thomson_17_points :
    ∃ h : ℝ,
      h₀ < h ∧ h < h₀ + 3 / 10 ^ 107 ∧
      (∀ t, IsCriticalHeight t ↔ t = h) ∧
      IsUniqueMinimizer (X h) ∧
      HasSymmetryGroupD5h (X h) ∧
      IsPolyhedron (X h) ∧
      E₀ < E (X h) ∧ E (X h) < E₀ + 1 / 10 ^ 100 := by
  sorry

end Thomson17
