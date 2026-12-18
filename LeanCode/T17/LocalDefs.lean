import T17.Frame

/-! Section 3.2. The quadratic form with the coefficient 1.4765 exactly. -/
noncomputable section
namespace T17
open scoped RealInnerProductSpace

def localTerm (P d : Config) (i j : Fin 17) : ℝ :=
  (‖P i - P j‖⁻¹)^3 *
    (⟪d i,d j⟫ - ⟪P i,P j⟫ / 2 * (‖d i‖^2 + ‖d j‖^2)) +
  1.4765 * (‖P i - P j‖⁻¹)^5 * (⟪P i,d j⟫ + ⟪P j,d i⟫)^2

def localQuad (P d : Config) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else localTerm P d i j) / 2

structure LocalBounds (P : Config) : Prop where
  frame : frameLower P 5.64
  pairs : ∀ i j, i ≠ j → 0.716 ≤ ‖P i - P j‖^2 ∧ (‖P i - P j‖⁻¹)^5 ≤ 2.3
  quadratic : ∀ d : Config, gauge P d →
    0.0115 * mass d ≤ localQuad P d + 600 * ∑ i, ⟪P i,d i⟫^2

end T17

