import T17.RankDirectRow

/-! Exact, simultaneous signed Gram columns for all 17 vertices.
The 32-bit signed offset is subtracted before extracting a digit. -/
noncomputable section
namespace T17.Rank.Direct.Row
open CAP CAP.PSD Finset Fast
set_option exponentiation.threshold 10240

def spread (x k : ℕ) :=
  let y := flip (u x k)
  let full := Nat.mul 3221225472 (ones stride 17)
  let neg := Nat.mul 8192 (Nat.add (grasp (Nat.mul x (ones w 16)))
      (Nat.mul (dotP w 16 y (ones w 16)) (ones stride 17)))
  Nat.sub (Nat.add (grasp (Nat.mul x (revP w y 16))) full) neg

theorem one_ok : Good 16 (ones w 16) := by
  have hm := colOk_sound w 16 14 (ones w 16) (by decide) (by decide) (by decide +kernel)
  exact ⟨hm.1, fun k hk => (hm.2 k hk).le.trans_eq (by decide)⟩

theorem sums {x : ℕ} (hv : valid x = true) (hx : x < 2^(w*272)) :
    grasp (x * ones w 16) = packSum stride 17 (fun i => dotP w 16 (u x i) (ones w 16)) := by
  have hr : revP w (ones w 16) 16 = ones w 16 := by decide +kernel
  simpa only [hr] using all_rows hv hx one_ok

theorem charge {x y : ℕ} (hx : Good 16 x) (hy : Good 16 y) :
    8192 * (dotP w 16 x (ones w 16) + dotP w 16 y (ones w 16)) ≤
      dotP w 16 x (revP w y 16) + 3221225472 := by
  have he := (abs_lt.mp (product_bound hx hy (by decide))).1
  rw [product_eq hx hy (by decide) (by decide)] at he
  unfold c Bin.biasZ at he
  omega

theorem spread_eq {x : ℕ} (hv : valid x = true) (hx : x < 2^(w*272))
    {k : ℕ} (hk : k < 17) :
    spread x k = packSum stride 17 (fun i => value x i k) := by
  have hy := good_flip (row_ok hv hk)
  simp only [spread,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,sums hv hx,all_rows hv hx hy,
    ones_eq stride 17 stride_pos]
  rw [← packSum_const,← packSum_const,← packSum_add,← packSum_add,← packSum_mul,
    packSum_sub _ _ _ _ (fun j hj => charge (row_ok hv hj) hy)]
  rfl

theorem digit_eq {x : ℕ} (hv : valid x = true) (hx : x < 2^(w*272))
    {i j : ℕ} (hi : i < 17) (hj : j < 17) :
    slot stride (spread x j) i = value x i j := by
  have ht (k : ℕ) (hk : k < 17) : value x k j < 2^stride :=
    lt_trans (code_lt (row_ok hv hk) (good_flip (row_ok hv hj)) (by decide) (by decide))
      (by decide)
  rw [spread_eq hv hx hj,slot_packSum _ _ _ ht _ hi]

end T17.Rank.Direct.Row
