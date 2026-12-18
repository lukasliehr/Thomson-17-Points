import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

open scoped BigOperators Classical RealInnerProductSpace

noncomputable section

namespace T17

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Config := Fin 17 → V

def admissible := fun Y : Config =>
      Function.Injective Y ∧ ∀ i, ‖Y i‖ = 1
def energy := fun Y : Config =>
      ∑ i : Fin 17, ∑ j : Fin 17, if i < j then (‖Y i - Y j‖)⁻¹ else (0 : ℝ)
def ring := fun (z φ : ℝ) (j : ℕ) =>
  let a := φ + 2 * Real.pi * (j : ℝ) / 5
  let r := Real.sqrt (1 - z ^ 2)
  (!₂[r * Real.cos a, r * Real.sin a, z] : EuclideanSpace ℝ (Fin 3))
def X := fun (h : ℝ) (i : Fin 17) =>
      if i.val = 0 then (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))
      else if i.val = 1 then !₂[0, 0, -1]
      else if i.val < 7 then ring h 0 (i.val - 2)
      else if i.val < 12 then ring (-h) 0 (i.val - 7)
      else ring 0 (Real.pi / 5) (i.val - 12)
def F := fun h : ℝ => energy (X h)
def critical := fun h : ℝ => h ∈ Set.Ioo (0 : ℝ) 1 ∧ HasDerivAt F 0 h
def H : ℝ :=
      60955759905548077721143918615883496112699926270501562746609554350976018193881775604959487283830663489325383 / 10^107
def E₀ : ℝ :=
      1060504048286187047697239593622804909821270227426255477361700844476932388188128570602309283063754906917 / 10^100

def U : ℝ := 106050404829 / 10^9

def congruent (Y Z : Config) : Prop :=
  ∃ (g : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 17)), ∀ i, Y i = g (Z (σ i))

def minimizes (Y : Config) : Prop := admissible Y ∧ ∀ Z, admissible Z → energy Y ≤ energy Z

def stabilizer (h : ℝ) := {g : V ≃ₗᵢ[ℝ] V | Set.range (g ∘ X h) = Set.range (X h)}

def faces (h : ℝ) := (Finset.univ : Finset (Fin 17)).powerset.filter fun S =>
  S.Nonempty ∧ ∃ (v : V) (b : ℝ), v ≠ 0 ∧
    (∀ i, ⟪v, X h i⟫ ≤ b) ∧ (∀ i, i ∈ S ↔ ⟪v, X h i⟫ = b)

end T17
