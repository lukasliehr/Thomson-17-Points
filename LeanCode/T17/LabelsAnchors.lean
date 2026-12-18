import T17.LabelsAnchorsData
import T17.Basic
import CAP.PSD.Sound
import CAP.Enum.ListSound
import Mathlib.Tactic.NormNum

/-! C08. Kernel validation of the eleven endpoint certificates' scalar
budgets, Legendre coefficients and all 143 full positive matrix blocks. -/
namespace T17.Anchors
open CAP.Enum
noncomputable section

def dimensions : List Nat := [14,14,13,12,11,10,9,8,7,6,5,4,3]

def accepted (w : Witness) : Bool :=
  (w.force.length == 12) && ((w.leg.length == 12) &&
  ((w.blocks.map (fun b => b.par.n) == dimensions) &&
  (decide (106050404829 * 2^52 < 680 * w.bound * 10^9) &&
  (((w.endpoint == 25) || (w.charge == 0 && w.normal == 0 && w.mult == 0)) &&
    allList (fun b => CAP.PSD.check b.par b.rows b.cols) w.blocks))))

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem checked : allList accepted witnesses = true := by decide +kernel

theorem inventory :
    witnesses.map Witness.endpoint = [-23,-22,-21,-20,-19,-18,-17,-14,55,56,25] ∧
    (witnesses.flatMap Witness.blocks).length = 143 := by
  decide +kernel

def bound (w : Witness) : ℝ := (w.bound : ℝ) / 2^52
def weight (w : Witness) (k : Nat) : ℝ := ((w.leg.getD k 0 : Nat) : ℝ) / 2^52

def Block.matrix (b : Block) : Matrix (Fin b.par.n) (Fin b.par.n) ℝ :=
  ((1:ℝ)/2^53) • ((CAP.PSD.gram b.par b.rows).map (Int.cast : ℤ → ℝ))

theorem specification {w : Witness} (hw : w ∈ witnesses) :
    w.force.length = 12 ∧ w.leg.length = 12 ∧
    (w.blocks.map fun b => b.par.n) = dimensions ∧
    106050404829 * 2^52 < 680 * w.bound * 10^9 ∧
    (w.endpoint = 25 ∨ (w.charge = 0 ∧ w.normal = 0) ∧ w.mult = 0) ∧
    (∀ b ∈ w.blocks, CAP.PSD.check b.par b.rows b.cols = true) := by
  simpa only [accepted,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true,
    allList_iff] using (allList_iff _ _).mp checked w hw

theorem positive {w : Witness} (hw : w ∈ witnesses) {b : Block}
    (hb : b ∈ w.blocks) : b.matrix.PosDef :=
  (CAP.PSD.check_sound b.par b.rows b.cols ((specification hw).2.2.2.2.2 b hb)).smul
    (by norm_num : (0:ℝ) < 1/2^53)

theorem positive_budget {w : Witness} (hw : w ∈ witnesses) :
    U < 680 * bound w :=
  have h1 : (106050404829:ℝ) * 2^52 < 680 * (w.bound:ℝ) * 10^9 := by
    exact_mod_cast (specification hw).2.2.2.1
  have h2 := (div_lt_div_iff₀ (by norm_num : (0:ℝ)<10^9) (by norm_num : (0:ℝ)<2^52)).mpr h1
  by simpa only [U,bound,mul_div_assoc] using h2

theorem weight_nonneg (w : Witness) (k : Nat) : 0 ≤ weight w k :=
  div_nonneg (Nat.cast_nonneg _) (by norm_num)

end
end T17.Anchors

