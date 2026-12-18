import T17.ValenceAnalytic

/-! Trace accounted for once and evenly across the 16 other labels. -/
noncomputable section
namespace T17.Valence.Data

open Finset T17.Inner Rank

variable (D : Data) (Y : Config)

def Z (i j : I) := D.zval (D.classes i) (D.classes j) (gram Y i j)
def T (i : I) := D.trace (D.classes i)

theorem Z_symm (i j : I) : D.Z Y i j = D.Z Y j i := by
  simp only [Z, zval, gram, real_inner_comm (Y i) (Y j), mul_comm]

theorem Z_diag (ha : admissible Y) (i : I) : D.Z Y i i = D.T i := by
  simp [Z, T, zval, trace, gram, ha.2, Zonal.Formula.one (Zonal.leg_ok _), sq]

theorem Z_pos (ha : admissible Y) : 0 ≤ ∑ i, ∑ j, D.Z Y i j := by
  simp only [Z,zval]
  rw [Packed.rotate_sum]
  refine sum_nonneg fun m _ => ?_
  rw [Packed.rotate_sum]
  exact sum_nonneg fun r _ => Zonal.Formula.psd (Zonal.leg_ok m) ha
    (fun i => D.zcol (D.classes i) m r)

theorem trace_distrib :
    2 * pairs (fun i j => (D.T i + D.T j) / 32) = ∑ i, D.T i := by
  have h := Packed.split_sum (fun i j => (D.T i + D.T j) / 32)
    (fun i j => by rw [add_comm])
  simp only [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at h
  simp only [← mul_sum, Nat.cast_ofNat] at h
  change 2 * Packed.pairs (fun i j => (D.T i + D.T j)/32) = _
  linarith only [h]

theorem zone_pos (ha : admissible Y) : 0 ≤ 0 + pairs (D.zpair Y) := by
  have h := D.Z_pos Y ha
  rw [Packed.split_sum _ (D.Z_symm Y)] at h
  change 0 ≤ 0 + pairs (fun i j => D.Z Y i j + (D.T i + D.T j)/32)
  rw [pairs_add]
  have ht := D.trace_distrib
  simp only [D.Z_diag Y ha, Packed.pairs] at h
  simp only [pairs] at ht ⊢
  linarith only [h,ht]

end T17.Valence.Data

