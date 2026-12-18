import T17.MarkedRational
import T17.OrdinaryFitData

/-! C08. The signed opening and normal corrections in Gram coordinates.
All charges are in energy units, before applying positive chord factors. -/
noncomputable section
namespace T17.Anchors.MarkCode
open Real T17.Anchors.Local T17.Anchors.PlainProof T17.Labels.Many

def opVal (w : Witness) : ℝ := (w.opening : ℝ)/2^52
def normalVal (w : Witness) : ℝ := (w.normal : ℝ)/2^52 * base w

def tiny (n : Fin 11) : Prop :=
  let w := endpointWitness n
  w.opening.natAbs ≤ 2^52 ∧ w.normal.natAbs ≤ 2^51 ∧ w.endpoint.natAbs ≤ 56

instance (n : Fin 11) : Decidable (tiny n) :=
  inferInstanceAs (Decidable ((endpointWitness n).opening.natAbs ≤ 2^52 ∧
    (endpointWitness n).normal.natAbs ≤ 2^51 ∧ (endpointWitness n).endpoint.natAbs ≤ 56))

theorem all_tiny : ∀ n : Fin 11, tiny n := by decide +kernel

theorem coeff_op (n : Fin 11) : |opVal (endpointWitness n)| ≤ 1 :=
  have ha : |((endpointWitness n).opening:ℝ)| ≤ 2^52 := by
    simpa [show (2:ℝ)^52 = 4503599627370496 by norm_num] using
      (Nat.cast_le (α := ℝ)).mpr (all_tiny n).1
  by rw [opVal,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^52)]
     exact (div_le_one (by norm_num : (0:ℝ) < 2^52)).mpr ha

theorem coeff_normal (n : Fin 11) : |normalVal (endpointWitness n)| ≤ 1 := by
  have hu : Nat.sqrt (10^34 / (10000 - (endpointWitness n).endpoint.natAbs^2)) ≤ 2*10^15 :=
    (show ∀ k : Fin 57, Nat.sqrt (10^34 / (10000-k.val^2)) ≤ 2*10^15 by decide +kernel)
      ⟨_, Nat.lt_succ_of_le (all_tiny n).2.2⟩
  exact
    have hbase : |base (endpointWitness n)| ≤ 2 := by
      simpa only [base,abs_of_nonneg (by positivity : 0 ≤
        (↑(Nat.sqrt (10^34 / (10000 - (endpointWitness n).endpoint.natAbs^2))) : ℝ) / 10^15)] using
        ((div_le_iff₀ (by norm_num : (0:ℝ) < 10^15)).mpr (by exact_mod_cast hu) :
          (↑(Nat.sqrt (10^34 / (10000 - (endpointWitness n).endpoint.natAbs^2))) : ℝ) / 10^15 ≤ 2)
    have hnorm : |((endpointWitness n).normal:ℝ)| ≤ 2^51 := by
      simpa [show (2:ℝ)^51 = 2251799813685248 by norm_num] using
        (Nat.cast_le (α := ℝ)).mpr (all_tiny n).2.1
    have h : |((endpointWitness n).normal:ℝ)/2^52| ≤ 1/2 :=
      (abs_div _ _).le.trans (by rw [abs_of_pos (by norm_num : (0:ℝ)<2^52)]; linarith only [hnorm])
    (abs_mul _ _).le.trans
      ((mul_le_mul h hbase (abs_nonneg _) (by norm_num)).trans (by norm_num))

abbrev eps : ℝ := 1 / 10^10
def slope (i : Band) (t : ℝ) := reading (slopeData i) t

def openingAt (t r s x y z : ℝ) :=
  (s-t*r)*x + (r-t*s)*y + (1+t)*(2-2*t)*z/15

theorem add_three {t r s x y z x' y' z' : ℝ} (ht : |t| ≤ 1)
    (hr : |r| ≤ 1) (hs : |s| ≤ 1)
    (hx : |x-x'| ≤ eps) (hy : |y-y'| ≤ eps) (hz : |z-z'| ≤ eps) :
    |openingAt t r s x y z - openingAt t r s x' y' z'| ≤ 5 * eps :=
  have hm {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
      |a-b*c| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add ha
      ((abs_mul _ _).le.trans (mul_le_mul hb hc (abs_nonneg _) zero_le_one))).trans (by norm_num))
  have hh : |(1+t)*(2-2*t)/15| ≤ 1 :=
    have ht2 : t^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) ht 2
    abs_le.mpr ⟨by linarith only [ht2],by linarith only [sq_nonneg t]⟩
  have aux {a b m : ℝ} (ha : |a| ≤ m) (hb : |b| ≤ eps) : |a*b| ≤ m*eps :=
    (abs_mul _ _).le.trans (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
  have h₁ := abs_le.mp (aux (hm hs ht hr) hx)
  have h₂ := abs_le.mp (aux (hm hr ht hs) hy)
  have h₃ := abs_le.mp (aux hh hz)
  by
    unfold openingAt
    rw [show (1+t)*(2-2*t)*z/15 = (1+t)*(2-2*t)/15*z by ring,
      show (1+t)*(2-2*t)*z'/15 = (1+t)*(2-2*t)/15*z' by ring]
    exact abs_le.mpr
      ⟨le_trans (le_of_eq (by ring)) ((add_le_add (add_le_add h₁.1 h₂.1) h₃.1).trans_eq (by ring)),
       (le_of_eq (by ring)).trans ((add_le_add (add_le_add h₁.2 h₂.2) h₃.2).trans_eq (by ring))⟩

end T17.Anchors.MarkCode
