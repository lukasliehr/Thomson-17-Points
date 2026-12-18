import T17.RankDirectBound
import T17.RankScreen

/-! Curve query and aggregation for one signed-factor rank ticket. -/
noncomputable section
namespace T17.Rank.Direct
open CAP Finset Fast
open T17.Packed (pairs split_sum)

def charged (r : Ticket) (i j : Label) :=
  ((price r i j : ℝ) - Bin.offset) / 2^38

variable {r : Ticket} {Y : Config}

private theorem hint_eq (r : Ticket) (i j : Label) :
    price r i j = Jump.value (value r.factor i j) (slot 144
      (Jump.select (pairType r.graph i j)) (slot 9 r.hint (17*i.val+j.val))) :=
  have hf (x y : ℕ) (f : ℕ → ℕ → ℕ) : (frcN x fun t => frcN y (f t)) = f x y := rfl
  have h1 : Labels.vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have h2 : Labels.vertex j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  by
    rw [price,h1,h2,typeOf_eq]
    exact hf _ _ (fun t s => Jump.value s (slot 144 (Jump.select t)
      (slot 9 r.hint (17*i.val+j.val))))

theorem supports_ticket (hf : valid r.factor = true)
    (hd : Shares.legal Y (pairType r.graph)) :
    supports Y (Z r.factor)
      (fun i j => h3.price (pairType r.graph i j) (G Y i j)) (charged r) :=
  fun i j hij =>
    let ⟨hv,hh,ht⟩ := hd i j hij
    have h1 := Jump.lower (s := value r.factor i j) (Jump.all_valid hv)
      (slot 9 r.hint (17*i.val+j.val))
    have h2 := Bin.eval_eq (value_lt hf i j) (Bin.select_valid hv)
    have h3' := Curve.query_sound (slopes r.factor i j) hv hh ht
    have hk : (price r i j:ℤ) - Bin.offset ≤
        (Curve.tree (pairType r.graph i j)).query (slopes r.factor i j) := by
      rw [slopes_eq hf i j] at h2
      rw [hint_eq]
      exact (sub_le_sub (Int.ofNat_le.mpr h1) le_rfl).trans_eq h2
    by
      rw [z_digit, charged]
      have hl : (price r i j : ℝ) - Bin.offset ≤
          ((Curve.tree (pairType r.graph i j)).query (slopes r.factor i j) : ℝ) := by
        simpa only [Int.cast_sub, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr hk
      exact (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 2^38)).trans
        (by simpa only [Curve.supports, supportUnit, div_eq_mul_inv, one_mul, mul_comm]
          using h3')

private theorem const_pairs (z : ℝ) : pairs (fun _ _ => z) = 136*z :=
  have h := split_sum (fun _ _ => z) (fun _ _ => rfl)
  by norm_num [T17.Packed.Label] at h; linarith only [h]

theorem price_nat (r : Ticket) :
    (prices r : ℝ) = pairs (fun i j => (price r i j:ℝ)) := by
  simp only [prices, addUp_eq, pairs, Nat.cast_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rw [if_pos h, Nat.blt_eq.mpr (show i.val < j.val from h)]
  · rw [if_neg h,show Nat.blt i.val j.val = false from
       Bool.eq_false_iff.mpr (fun e => h (Nat.blt_eq.mp e))]
    exact Nat.cast_zero

theorem charge_total (r : Ticket) :
    pairs (charged r) = ((prices r:ℝ) - 136*Bin.offset) / 2^38 := by
  rw [price_nat, ←const_pairs]
  simp only [charged, pairs, ←sum_sub_distrib, sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    if h : i < j then by simp [h] else by simp [h]

theorem diagonal_total {x : ℕ} (hx : valid x = true) :
    Matrix.trace (Z x) = ((diagonal x:ℝ)-17*Bin.biasZ) / 2^24 :=
  have h (i : Label) :
      Z x i i = ((value x i i:ℝ) - Bin.biasZ) / 2^24 := by
    rw [z_digit,← slopes_eq hx i i,Int.cast_sub, Int.cast_natCast,Int.cast_natCast,unit]
    ring
  by
    simp only [Matrix.trace, Matrix.diag_apply, h, diagonal, addUp_eq, Nat.cast_sum, ← sum_div,
       sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Label, Fintype.card_fin, Nat.cast_ofNat]

end T17.Rank.Direct

