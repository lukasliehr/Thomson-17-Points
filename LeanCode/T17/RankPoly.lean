import CAP.UniPos.PolySound
import CAP.Enum.ListSound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 10, one-dimensional inequalities
The ten Chebyshev coefficients have denominator 2^49. The conversion to
the power basis is proved once for arbitrary coefficients. The sign proof
then uses the packed polynomial checker and a covering by dyadic cuts.
-/
namespace T17.Rank.Poly
noncomputable section

open CAP.UniPos CAP.Enum Finset

def cheb (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => 2*x*cheb x (n+1) - cheb x n

def power (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1 * v 0 + -1 * v 2 + 1 * v 4 + -1 * v 6 + 1 * v 8
  | 1 => 1 * v 1 + -3 * v 3 + 5 * v 5 + -7 * v 7 + 9 * v 9
  | 2 => 2 * v 2 + -8 * v 4 + 18 * v 6 + -32 * v 8
  | 3 => 4 * v 3 + -20 * v 5 + 56 * v 7 + -120 * v 9
  | 4 => 8 * v 4 + -48 * v 6 + 160 * v 8
  | 5 => 16 * v 5 + -112 * v 7 + 432 * v 9
  | 6 => 32 * v 6 + -256 * v 8
  | 7 => 64 * v 7 + -576 * v 9
  | 8 => 128 * v 8
  | 9 => 256 * v 9
  | _ => 0

def value (v : ℕ → ℤ) (x : ℝ) : ℝ := ∑ i ∈ range 10, (v i : ℝ) * cheb x i

def eval (v : ℕ → ℤ) (x : ℝ) : ℝ := ∑ i ∈ range 10, (v i : ℝ) * x^i

set_option maxHeartbeats 1000000 in
theorem change (v : ℕ → ℤ) (x : ℝ) : eval (power v) x = value v x := by
  simp [eval, value, Finset.sum_range_succ, power, cheb]
  ring

def params : PParams := ⟨9, 128, 128, 800, 60, 1152921504606846976, 0⟩

structure Test where
  poly : ℕ
  lo : ℕ
  cuts : List ℕ

def lower (t : Test) := ((t.lo : ℝ) - params.off) / 2^params.s
def upper (t : Test) := ((lastCut t.lo t.cuts : ℝ) - params.off) / 2^params.s

def ok (v : ℕ → ℤ) (t : Test) :=
  allBelow (fun k => coefZG params t.poly k == v k) 10 &&
  checkPoly params t.poly t.lo t.cuts

theorem ok_sound {v : ℕ → ℤ} {t : Test} (h : ok v t = true)
    {x : ℝ} (hl : lower t ≤ x) (hu : x ≤ upper t) : 0 ≤ eval v x :=
  let ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
  have he : pEvalG params t.poly x = eval v x :=
    sum_congr rfl fun i hi => by rw [eq_of_beq ((allBelow_iff _ _).mp ha i (mem_range.mp hi))]
  he ▸ (checkPoly_sound params t.poly t.lo t.cuts hb x hl hu).1


def residual (v : ℕ → ℤ) (b : ℤ) (k : ℕ) : ℤ :=
  power v k - if k = 0 then b else 0

theorem eval_residual (v : ℕ → ℤ) (b : ℤ) (x : ℝ) :
    eval (residual v b) x = value v x - b := by
  rw [← change]
  simp [eval, residual, apply_ite (fun t : ℤ => (t : ℝ)), sub_mul, sum_sub_distrib]

/-- The linear map x ↦ (offset + slope*x) / 1000 converts the
normalized Chebyshev argument to a Gram entry. -/
def offset (v : ℕ) : ℤ := if v < 35 then -335 else 532
def slope (v : ℕ) : ℤ := if v < 35 then 665 else 202
def denom (v : ℕ) : ℤ := 266 + 734 * (v % 7 : ℕ)
def left (v : ℕ) : ℤ := if v < 35 then 217800 * (v % 7 : ℕ) - 1000 * denom v else
   (if v % 7 = 0 then 550 else 330) * denom v
def right (v : ℕ) : ℤ := if v < 35 then (if v % 7 = 0 then -140 else 330) else 734

def arg (v : ℕ) (t : ℝ) : ℝ := (1000*t - offset v) / slope v
def domain (v : ℕ) (t : ℝ) : Prop :=
  (left v : ℝ) ≤ 1000*t*denom v ∧ 1000*t ≤ right v

def covers (v : ℕ) (a : Test) : Bool :=
  decide (((a.lo : ℤ) - 2^60) * slope v * denom v ≤
           (left v - offset v * denom v) * 2^60) &&
  decide ((right v - offset v) * 2^60 ≤
           ((lastCut a.lo a.cuts : ℤ) - 2^60) * slope v)

theorem slope_pos (v : ℕ) : (0 : ℝ) < slope v := by
  simp [slope]
  split <;> norm_num

theorem covers_sound {v : ℕ} {a : Test} (h : covers v a = true)
    {t : ℝ} (hd : domain v t) : lower a ≤ arg v t ∧ arg v t ≤ upper a :=
  let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have hD : (0 : ℝ) < denom v := by unfold denom; positivity
  have hS := slope_pos v
  have hP : (0 : ℝ) < 2^60 := by norm_num
  have hl : ((a.lo : ℝ) - 2^60) * slope v * denom v ≤
      ((left v : ℝ) - offset v * denom v) * 2^60 :=
    by exact_mod_cast (of_decide_eq_true h1)
  have hu : ((right v : ℝ) - offset v) * 2^60 ≤
      ((lastCut a.lo a.cuts : ℝ) - 2^60) * slope v :=
    by exact_mod_cast (of_decide_eq_true h2)
  have he : (params.off : ℝ) = 2^60 := by norm_num [params]
  by
    rw [lower, upper, arg, he, show params.s = 60 from rfl, div_le_div_iff₀ hP hS,
        div_le_div_iff₀ hS hP]
    exact ⟨le_of_mul_le_mul_right (by linarith only [hl, mul_le_mul_of_nonneg_right hd.1 hP.le]) hD,
      by linarith only [hu, hd.2]⟩

end
end T17.Rank.Poly

