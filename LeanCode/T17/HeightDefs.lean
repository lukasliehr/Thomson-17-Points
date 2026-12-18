import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Scalar expressions for the pentagonal family, in the numbering of `Showcase.lean`. -/
noncomputable section
namespace T17

def c₁ : ℝ := (Real.sqrt 5 - 1) / 4
def c₂ : ℝ := -(1 + Real.sqrt 5) / 4
def coul (t : ℝ) : ℝ := (Real.sqrt (2 - 2 * t))⁻¹

/-- The three arguments are the squared height, height and outer radius, respectively. -/
def ringEnergy (z h r : ℝ) : ℝ :=
  1/2 + 10*coul 0 + 5*(coul c₁ + coul c₂) + 10*(coul h + coul (-h)) +
  10*(coul (c₁ + (1-c₁)*z) + coul (c₂ + (1-c₂)*z)) + 5*coul (1-2*z) +
  10*(coul (c₁ - (1+c₁)*z) + coul (c₂ - (1+c₂)*z)) +
  20*(coul (-c₁*r) + coul (-c₂*r)) + 10*coul (-r)

def heightZ (h : ℝ) (i : Fin 17) : ℝ :=
  if i.val = 0 then 1 else if i.val = 1 then -1 else
  if i.val < 7 then h else if i.val < 12 then -h else 0

def heightR (h : ℝ) (i : Fin 17) : ℝ :=
  if i.val < 2 then 0 else if i.val < 12 then Real.sqrt (1 - h^2) else 1

def angleK (i : Fin 17) : ℕ :=
  if i.val < 2 then 0 else if i.val < 7 then 2 * (i.val - 2) else
  if i.val < 12 then 2 * (i.val - 7) else 2 * (i.val - 12) + 1

def pcos : ℕ → ℝ
  | 0 => 1
  | 1 => -c₂
  | 2 => c₁
  | 3 => -c₁
  | 4 => c₂
  | 5 => -1
  | 6 => c₂
  | 7 => -c₁
  | 8 => c₁
  | _ => -c₂

theorem coul_hasDerivAt {t : ℝ} (ht : t < 1) : HasDerivAt coul (coul t ^ 3) t := by
  have hp : 0 < 2 - 2 * t := by linarith
  convert! ((((hasDerivAt_id' t).const_mul 2).const_sub 2).sqrt hp.ne').inv
      (Real.sqrt_pos.mpr hp).ne' using 1
  unfold coul
  ring

end T17

