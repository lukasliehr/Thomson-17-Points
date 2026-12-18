import T17.Bracket
import T17.Height
import T17.LabelsRef
import T17.LabelsKernel

/-!
# C01, the normalized reference Gram matrix
All 17² ordered pairs are checked, including repeated labels.
The permutation takes the numbering of `X` to the row numbers of the source.
-/
noncomputable section
namespace T17
open scoped RealInnerProductSpace
open CAP.Interval Radical

/-- Five-bit digits, least significant first.
Forward order: 4 5 15 14 1 8 16 13 12 0 11 10 6 7 2 3 9.
Inverse order: 9 4 14 15 0 1 12 13 5 16 11 10 8 7 3 2 6. -/
def referenceCode : Labels.Code := ⟨10996295899994555885763748, 7332922407306686666094729⟩
theorem referenceCode_valid : referenceCode.valid = true := by decide +kernel
def referenceIndex : Equiv.Perm (Fin 17) := referenceCode.perm referenceCode_valid

namespace Radical

/-- Normalizing after dividing each dot product by this constant avoids
very large radicands, without changing the final normalized Gram matrix. -/
def denom : ℕ := 10^224

def scaled (z : ℤ) : Ball :=
  fsub B (ratB p B z.toNat denom) (ratB p B (-z).toNat denom)

theorem scaled_mem (z : ℤ) : Contains (scaled z) ((z : ℝ) / denom) := by
  convert! fsub_sound (ratB_sound p B z.toNat denom)
    (ratB_sound p B (-z).toNat denom) using 1
  simpa only [Int.cast_sub, Int.cast_natCast, sub_div] using
    congrArg (fun t : ℤ => (t : ℝ) / denom) (Int.toNat_sub_toNat_neg z).symm

def refBall (i j : Fin 17) : Ball :=
  quot (scaled (referenceDot i j))
    (root (fmul p B (scaled (referenceDot i i)) (scaled (referenceDot j j))))

theorem cancel_scale (u v w d : ℝ) (hd : 0 < d) :
    u / d / Real.sqrt (v / d * (w / d)) = u / Real.sqrt (v * w) := by
  rw [div_mul_div_comm, Real.sqrt_div' _ (mul_nonneg hd.le hd.le), Real.sqrt_mul_self hd.le,
      div_div_div_cancel_right₀ hd.ne']

theorem ref_mem (i j : Fin 17) : Contains (refBall i j) (referenceGram i j) := by
  simpa only [referenceGram, cancel_scale _ _ _ (denom : ℝ) (by norm_num [denom])] using!
    quot_sound (scaled_mem (referenceDot i j)) (root_sound (fmul_sound
      (scaled_mem (referenceDot i i)) (scaled_mem (referenceDot j j))))

def z (i : Fin 17) : Expr :=
  if i.val = 0 then 1 else if i.val = 1 then -1 else
  if i.val < 7 then .var else if i.val < 12 then -.var else 0

def r (i : Fin 17) : Expr :=
  if i.val < 2 then 0 else if i.val < 12 then radius else 1

def cosTable : ℕ → Expr
  | 0 => 1
  | 1 => -secondCos
  | 2 => firstCos
  | 3 => -firstCos
  | 4 => secondCos
  | 5 => -1
  | 6 => secondCos
  | 7 => -firstCos
  | 8 => firstCos
  | _ => -secondCos

theorem eval_z (i : Fin 17) (h : ℝ) : (z i).eval h = heightZ h i := by
  simp [z, heightZ, apply_ite (fun t : Expr => t.eval h), eval_nat 0, eval_nat 1]

theorem eval_r (i : Fin 17) (h : ℝ) : (r i).eval h = heightR h i := by
  simp [r, radius, heightR, sq, apply_ite (fun t : Expr => t.eval h), eval_nat 0, eval_nat 1]

theorem eval_cosTable (n : ℕ) (h : ℝ) : (cosTable n).eval h = pcos n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _+9 =>
    simp [cosTable, pcos, firstCos, secondCos, c₁, c₂, eval_nat 1, eval_nat 4, eval_nat 5]

def gramExpr (i j : Fin 17) : Expr :=
  z i * z j + r i * r j * cosTable ((angleK i + 10 - angleK j) % 10)

theorem gramExpr_eq {h : ℝ} (hh : h ∈ Set.Icc H (H + 3 / 10^107)) (i j : Fin 17) :
    (gramExpr i j).eval h = ⟪X h i, X h j⟫ := by
  simp only [inner_X (C01_domain hh), gramExpr, eval_add, eval_mul, eval_cosTable, eval_z, eval_r]

def eps : Ball := ratB p B 1 (10^103)

def gramCheck (i j : Fin 17) : Bool :=
  let t := ((gramExpr i j).jet broad).value
  let v := refBall (referenceCode.fn i) (referenceCode.fn j)
  let e := fsub B t v
  posB B (fadd B eps e) && posB B (fsub B eps e)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem reference_certificate : Labels.allPairs gramCheck = true := by decide +kernel

theorem eps_mem : Contains eps (1 / 10^103) :=
  (show ((1 : ℕ) : ℝ) / ((10^103 : ℕ) : ℝ) = 1 / 10^103 by norm_num) ▸
    ratB_sound p B 1 (10^103)
end Radical

/-- Uniform entrywise error between the pentagonal configuration and the
normalized reference Gram matrix in Section 2, after reordering its rows. -/
theorem C01_reference {h : ℝ} (hh : h ∈ Set.Icc H (H + 3 / 10^107)) (i j : Fin 17) :
    |⟪X h i, X h j⟫ - referenceGram (referenceIndex i) (referenceIndex j)| < 1 / 10^103 :=
  have hv := ((gramExpr i j).sound (broad_mem hh)).1
  have ht := gramExpr_eq hh i j ▸ hv
  have he := fsub_sound ht (ref_mem (referenceIndex i) (referenceIndex j))
  have hf := Bool.and_eq_true_iff.mp (Labels.allPairs_sound reference_certificate i j)
  abs_lt.mpr ⟨neg_lt_iff_pos_add.mpr ((posB_sound (fadd_sound eps_mem he) hf.1).trans_eq (add_comm _ _)),
    sub_pos.mp (posB_sound (fsub_sound eps_mem he) hf.2)⟩

end T17
