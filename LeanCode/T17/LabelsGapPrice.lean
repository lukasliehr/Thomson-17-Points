import T17.LabelsGapReduction

/-! Each C03 gap entry requires a polynomial sign on two closed chord
boxes. The Taylor floor is the same for both interpolation terms. -/
namespace T17.Labels.Gap
open T17.Separation Real
noncomputable section

abbrev xMin : ℝ := 7293833011 / 10^10
abbrev xFree : ℝ := 11575836902 / 10^10

def PriceTest (w z : AnchorWitness) (l h f : ℝ) : Prop :=
  ∀ x ∈ Set.Icc xMin 2, ∀ y ∈ Set.Icc xMin 2, ∀ t ∈ Set.Icc l h,
    (xFree ≤ x ∨ xFree ≤ y) → checkSide x y t ≤ 0 →
    0 ≤ (h-t)*price w l f x y t + (t-l)*price z l f x y t

theorem signed_factor {c t : ℝ} (hc : -(1:ℝ)/2 ≤ c) (hl : -1 < t) (hu : t < 1) :
    0 ≤ 1 + c*(1+t) := by
  nlinarith only [hc,hl,hu]

theorem blend_pos {l h t a b p q d : ℝ} (hw : l < h)
    (ht : t ∈ Set.Icc l h) (hd : 0 < d)
    (ha : a < d*p) (hb : b < d*q) (hc : 0 ≤ (h-t)*a + (t-l)*b) :
    0 < (h-t)*p + (t-l)*q :=
  have h1 : (h-t)*a + (t-l)*b < (h-t)*(d*p) + (t-l)*(d*q) :=
    if hh : t < h then
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha (sub_pos.mpr hh))
        (mul_le_mul_of_nonneg_left hb.le (sub_nonneg.mpr ht.1))
    else
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr ht.2))
        (mul_lt_mul_of_pos_left hb (sub_pos.mpr (hw.trans_le (le_of_not_gt hh))))
  have he : (h-t)*(d*p) + (t-l)*(d*q) = d*((h-t)*p + (t-l)*q) := by ring
  pos_of_mul_pos_right ((hc.trans_lt h1).trans_eq he) hd.le

theorem price_cell {w z : AnchorWitness} {l h f : ℝ}
    (hl : -1 < l) (hw : l < h) (hh : h < 1)
    (hc : -(1:ℝ)/2 ≤ w.c) (hc' : -(1:ℝ)/2 ≤ z.c)
    (hf : (2-2*l)*f^2 ≤ 1) (hp : PriceTest w z l h f) : Cell w z l h :=
  fun t ht r hr s hs hfree hsum hsub =>
    have hc1 := chord_mem hr (by norm_num [top]) (by norm_num [xMin,top] : xMin^2 ≤ 2-2*top)
    have hc2 := chord_mem hs (by norm_num [top]) (by norm_num [xMin,top] : xMin^2 ≤ 2-2*top)
    have xfree {r : ℝ} (h : r ≤ contact) : xFree ≤ √(2-2*r) :=
      Real.le_sqrt_of_sq_le
        (le_trans (by norm_num [xFree,contact] : xFree^2 ≤ 2-2*contact)
          (by linarith only [h]))
    have ht1 := hl.trans_le ht.1
    have ht2 := ht.2.trans_lt hh
    have hh0 : top < 1 := by norm_num [top]
    have hd : checkSide (√(2-2*r)) (√(2-2*s)) t ≤ 0 := by
      simpa only [checkSide,hc1.2,hc2.2] using
        neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hsum) (sub_nonneg.mpr hsub))
    have htest := hp _ hc1.1 _ hc2.1 t ht (hfree.imp xfree xfree) hd
    have hx : 0 < (√(2-2*r))^3 * (√(2-2*s))^3 :=
      mul_pos (pow_pos ((by norm_num [xMin] : 0 < xMin).trans_le hc1.1.1) _)
        (pow_pos ((by norm_num [xMin] : 0 < xMin).trans_le hc2.1.1) _)
    blend_pos hw ht hx
      (price_le w l f r s t ht.1 ht2 (hr.2.trans_lt hh0) (hs.2.trans_lt hh0) hf
        (signed_factor hc ht1 ht2))
      (price_le z l f r s t ht.1 ht2 (hr.2.trans_lt hh0) (hs.2.trans_lt hh0) hf
        (signed_factor hc' ht1 ht2)) htest

end
end T17.Labels.Gap

