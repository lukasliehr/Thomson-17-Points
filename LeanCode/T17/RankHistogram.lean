import T17.RankShared

/-!
# Applying a certified table to a real histogram
The input comparison uses the rounded base and its absolute pair-loss
allowance. Its strictness follows from strictly downward rounding of the base.
-/
noncomputable section
namespace T17.Rank.Shares

open Finset
open T17.Packed (pairs split_sum)

def histogram (s : Shares) (Y : Config) (v : Label → Label → ℕ) : Prop :=
  ((s.base : ℝ) + 136 * loss)/2^49 +
    pairs (fun i j => s.price (v i j) (G Y i j)) < energy Y - U

private theorem constant_pairs (x : ℝ) : pairs (fun _ _ => x) = 136*x :=
  have h := split_sum (fun _ _ => x) (fun _ _ => rfl)
  by
    norm_num [Packed.Label] at h
    linarith only [h]

private theorem rounded (s : Shares) (v : Label → Label → ℕ) :
    pairs (fun i j => ((s.entry (v i j) : ℝ) - loss) / 2^49) =
      (((s.tableSum v : ℤ) : ℝ) - s.base - 136 * loss)/2^49 :=
  let a := fun i j => s.entry (v i j)
  calc
    _ = (((pairs a : ℤ) : ℝ) - pairs (fun _ _ => (loss : ℝ))) / 2^49 := by
      simp only [pairs, a, Int.cast_sum, apply_ite (fun t : ℤ => (t : ℝ)), Int.cast_zero,
        sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        if h : i < j then by simp [h] else by simp [h]
    _ = _ := by rw [constant_pairs, tableSum, Int.cast_add, add_sub_cancel_left]

theorem exclusion {s : Shares} {Y : Config} {v : Label → Label → ℕ} (hs : s.good = true)
    (h : s.histogram Y v) (hd : legal Y v) (h0 : 0 ≤ s.tableSum v) : U < energy Y :=
  have hp := pairs_mono (m := fun i j => ((s.entry (v i j) : ℝ) - loss) / 2^49)
    (p := fun i j => s.price (v i j) (G Y i j))
    (fun i j hij => let ⟨hv,hv',ht⟩ := hd i j hij; bound hs hv hv' ht)
  have hz : 0 ≤ (s.tableSum v : ℝ) := by exact_mod_cast h0
  by
    unfold histogram at h
    linarith only [h,hp,hz,rounded s v]

theorem h3_exclusion {Y : Config} {v : Label → Label → ℕ} (h : h3.histogram Y v)
    (hd : legal Y v) (h0 : 0 ≤ h3.tableSum v) : U < energy Y :=
  exclusion h3_good h hd h0

theorem h5_exclusion {Y : Config} {v : Label → Label → ℕ} (h : h5.histogram Y v)
    (hd : legal Y v) (h0 : 0 ≤ h5.tableSum v) : U < energy Y :=
  exclusion h5_good h hd h0

theorem h6_exclusion {Y : Config} {v : Label → Label → ℕ} (h : h6.histogram Y v)
    (hd : legal Y v) (h0 : 0 ≤ h6.tableSum v) : U < energy Y :=
  exclusion h6_good h hd h0

end T17.Rank.Shares

