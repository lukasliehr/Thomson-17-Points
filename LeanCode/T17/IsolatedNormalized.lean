import T17.IsolatedCode

/-! Exact affine box maps on the isolated marked domain. -/
namespace T17.Isolated.Normalized
noncomputable section
open CAP.Wsos T17.Inner.K T17.Isolated.Check

variable {P : Params}

def coord (w : Exterior.Box) (x : ℝ) : ℝ :=
  ((w.lo : ℝ) + w.hi + ((w.hi:ℝ) - w.lo) * x) / 2890000

def axis (w : Exterior.Box) (x : E P) : E P :=
  divide (integer (w.lo + w.hi) + integer (w.hi - w.lo) * x) 2890000

theorem val_axis (w : Exterior.Box) (a : E P) (x y z : ℝ) :
    (axis w a).val x y z = coord w (a.val x y z) := by
  simp only [axis, val_divide _ _ (by decide : 0 < 2890000), val_mul, val_add,
    val_integer, Int.cast_add, Int.cast_sub, Nat.cast_ofNat, coord]

theorem coord_normalized (i j : I) (t : ℝ) :
    coord (cell i j) (Raw.normalized i j t) = t :=
  have hw : 0 < ((cell i j).hi:ℝ) - (cell i j).lo := by
    exact_mod_cast (show 0 < (cell i j).hi - (cell i j).lo from widths i j)
  have he : (cell i j).lower < (cell i j).upper :=
    div_lt_div_of_pos_right (sub_pos.mp hw) (by norm_num)
  have hm : Raw.normalized i j t * ((cell i j).upper - (cell i j).lower) =
      2*t - (cell i j).lower - (cell i j).upper := div_mul_cancel₀ _ (sub_pos.mpr he).ne'
  by
    simp only [coord, Exterior.Box.lower, Exterior.Box.upper] at hm ⊢
    linarith only [hm]

theorem normalized_le {i j : I} {t : ℝ}
    (h : t ∈ Set.Icc (cell i j).lower (cell i j).upper) :
    |Raw.normalized i j t| ≤ 1 :=
  have hw : 0 < ((cell i j).hi:ℝ) - (cell i j).lo := by
    exact_mod_cast (show 0 < (cell i j).hi - (cell i j).lo from widths i j)
  have he : (cell i j).lower < (cell i j).upper :=
    div_lt_div_of_pos_right (sub_pos.mp hw) (by norm_num)
  abs_le.mpr ⟨(le_div_iff₀ (sub_pos.mpr he)).mpr (by linarith only [h.1]),
    (div_le_iff₀ (sub_pos.mpr he)).mpr (by linarith only [h.2])⟩

end
end T17.Isolated.Normalized

