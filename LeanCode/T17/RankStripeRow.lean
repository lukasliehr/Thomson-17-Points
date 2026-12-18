import T17.RankStripeBounds

/-! Combining the middle digits with the signed offset correction. -/
noncomputable section
namespace T17.Rank.Fast.Stripe
open CAP CAP.PSD Finset

def coeff (b : ℕ) := grasp (Nat.mul (ones width 17) b)
def strip (x b totals : ℕ) :=
  let p := grasp (Nat.mul (revP width x 17) b)
  let s := ones stride 17
  let c := Nat.mul (Nat.add pad (Nat.mul 17 (Nat.mul bias bias))) s
  let n := Nat.mul bias (Nat.add totals (Nat.mul (terms x) s))
  Nat.sub (Nat.add p c) n

theorem one_ok : colOk width 17 65 (ones width 17) = true := by decide +kernel

theorem coeff_eq {b : ℕ} (hb : usable b = true) (hb' : b < 2^(width*289)) :
    coeff b = packSum stride 17 (fun j => terms (row b (Labels.vertex j))) :=
  have hr : revP width (ones width 17) 17 = ones width 17 := by decide +kernel
  have ht := all_rows hb hb' _ one_ok
  by
    rw [hr] at ht
    refine ht.trans (packSum_congr _ _ fun j _ => ?_)
    let y := row b (Labels.vertex j)
    have hp := colOk_sound width 17 65 _ (by decide) (by decide) one_ok
    have hq := colOk_sound width 17 65 y (by decide) (by decide) (Labels.allV_sound hb _)
    have hz := dotP_eq width 17 65 5 _ _ (by decide) (by decide) (by decide) hp.1 hp.2 hq.2
    have hu := dotP_eq width 17 65 5 _ _ (by decide) (by decide) (by decide) hq.1 hq.2 hp.2
    rw [hr] at hu
    exact hz.trans ((sum_congr rfl fun i _ => Nat.mul_comm _ _).trans hu.symm)


theorem strip_eq {b x : ℕ} (hb : usable b = true) (hb' : b < 2^(width*289))
    (hx : colOk width 17 65 x = true) :
    strip x b (coeff b) = packSum stride 17 (fun j => biased x (row b (Labels.vertex j))) := by
  simp only [strip, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, all_rows hb hb' x hx,
    coeff_eq hb hb', ones_eq stride 17 stride_pos]
  rw [← packSum_const, ← packSum_const, ← packSum_add, ← packSum_add, ← packSum_mul]
  exact packSum_sub stride 17 _ _ (fun j _ => bias_charge hx (Labels.allV_sound hb _))

end T17.Rank.Fast.Stripe

