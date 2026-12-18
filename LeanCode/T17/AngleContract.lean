import T17.AngleTables
import T17.LinksGridReal

/-! Forward and reverse contraction of closed chord cells. -/
namespace T17.Angle

private abbrev den : ℝ := 2048000000000000000000

private theorem grid_num (s i : Nat) : grid s i = (gnum s i : ℝ) / den := by
  norm_num [grid, gnum, Links.D, micro, den]
  ring

private theorem den_pos : 0 < den := by norm_num [den]

private theorem upper_num (s i : Nat) : upper s i = (unum s i : ℝ) / den := by
  rw [upper, grid_num, unum, Int.cast_min, ← min_div_div_right den_pos.le]
  refine congrArg (min _) ?_
  rw [Int.cast_mul, micro, Int.cast_ofNat, den]
  ring

private theorem den_cap {x : Int} {c : Nat} (h : x ≤ (c : Int)*micro) :
    (x : ℝ) / den ≤ (c : ℝ)/1000000 := by
  have hc : (x : ℝ) ≤ (c : ℝ) * 2048000000000000 := by exact_mod_cast h
  exact show (x : ℝ)/2048000000000000000000 ≤ (c : ℝ)/1000000 by linarith only [hc]

private theorem clear_affine {x y z : Int} {e : Bound}
    (h : (e.k : Int)*x + (e.l : Int)*y + 1000 * e.bias * micro < 1000*z) :
    (e.k : ℝ)/1000*((x : ℝ)/den) + (e.l : ℝ)/1000*((y : ℝ)/den) +
      (e.bias : ℝ)/1000000 < (z : ℝ)/den := by
  have hc : (e.k : ℝ)*x + (e.l : ℝ)*y + 1000 * (e.bias : ℝ) * 2048000000000000 <
      1000*(z : ℝ) := by exact_mod_cast h
  unfold den
  linarith only [hc]

theorem clear_star {x y z : Int} {w : Nat} {p q t : ℝ}
    (h : clears x y z (law w))
    (hx : min p q ≤ (x : ℝ)/den) (hy : max p q ≤ (y : ℝ)/den)
    (hs : admissibleStar p q t) : t < (z : ℝ)/den := by
  have ht := hs w (hx.trans (den_cap h.1)) (hy.trans (den_cap h.2.1))
  exact ht.trans_lt ((add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
    (mul_le_mul_of_nonneg_left hy (by positivity))) _).trans_lt (clear_affine (e := law w) h.2.2))

private theorem clear_grid {a b i j x w : Nat} {p q t : ℝ}
    (hp : p ≤ upper a i) (hq : q ≤ upper b j)
    (h : clears (min (unum a i) (unum b j)) (max (unum a i) (unum b j))
      (gnum 2 x) (law w)) (hs : admissibleStar p q t) : t < grid 2 x := by
  rw [grid_num]
  refine clear_star h ?_ ?_ hs
  · simpa only [upper_num, Int.cast_min, min_div_div_right den_pos.le] using min_le_min hp hq
  · simpa only [upper_num, Int.cast_max, max_div_div_right den_pos.le] using max_le_max hp hq

/-- A successful forward cut never discards a feasible boundary point. -/
theorem X_forward {A B i j k : Nat} {p q t : ℝ}
    (ha : A < 2) (hb : B < 2) (hi : i < 32) (hj : j < 32)
    (hp : p ≤ upper A i) (hq : q ≤ upper B j) (ht : grid 2 (k+1) ≤ t)
    (hs : admissibleStar p q t) : X A B i j ≤ k := by
  have h := safe_of_lt ha hb hi hj
  exact h.2.1.elim (fun hx => hx.le.trans (Nat.zero_le _)) fun hw =>
    le_of_not_gt fun hlt => (clear_grid hp hq hw hs).not_ge
      ((Links.grid_antitone (s := 2) (by decide) hlt h.1).trans ht)

/-- Monotonicity of the cut in the first spoke index. -/
theorem X_mono {A B i j r : Nat} (ha : A < 2) (hb : B < 2)
    (hi : i < 32) (hj : j < 32) (hr : r ≤ i) : X A B r j ≤ X A B i j := by
  induction i, hr using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    exact (ih (by omega)).trans ((safe_of_lt ha hb (by omega : i < 32) hj).2.2.1.resolve_left
      (by omega))

theorem Y_reverse {A B i j k : Nat} (ha : A < 2) (hb : B < 2)
    (hi : i < 32) (hj : j < 32) (hk : k < 32) (hx : X A B i j ≤ k) : i < Y A B j k := by
  have hy := (safe_of_lt ha hb hk hj).2.2.2.2.1
  exact hy.elim (fun h => hi.trans_eq h.symm) fun h =>
    lt_of_not_ge fun hle => h.not_ge ((X_mono ha hb hi hj hle).trans hx)

/-- Simultaneous forward and two inverse cuts for any admissible star.
The right-hand inverse uses the transposed table, verified entry by entry. -/
theorem contract {A B i j k : Nat} {p q t : ℝ}
    (ha : A < 2) (hb : B < 2) (hi : i < 32) (hj : j < 32) (hk : k < 32)
    (hp : p ≤ upper A i) (hq : q ≤ upper B j) (ht : grid 2 (k+1) ≤ t)
    (hs : admissibleStar p q t) :
    X A B i j ≤ k ∧ i < Y A B j k ∧ j < Y B A i k := by
  have hx := X_forward ha hb hi hj hp hq ht hs
  exact ⟨hx, Y_reverse ha hb hi hj hk hx, Y_reverse hb ha hj hi hk
    ((safe_of_lt ha hb hi hj).2.2.2.2.2.ge.trans hx)⟩

end T17.Angle

#print axioms T17.Angle.contract
