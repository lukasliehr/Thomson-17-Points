import T17.MarkedBound

/-! Multiplying by the positive cubed chord lengths recovers the original
expressions. The signed coordinate is left unscaled until the final step. -/
noncomputable section
namespace T17.Anchors.MarkCode
open Real T17.Anchors.Local T17.Anchors.PlainProof T17.Labels.Many T17.Separation

theorem exact_main (w : Witness) (d : ℝ) {t r s : ℝ} (ht : t < 1) (hr : r < 1) (hs : s < 1) :
    Local.P w d (d*(coul r)^3) (d*(coul s)^3) (d*(coul t)^3) t r s =
      d*exactP w t r s := by
  rw [Local.P,poly_scale w d ht hr hs,exactP,opVal,openingAt]
  ring

theorem exact_one (w : Witness) (d : ℝ) {t r s : ℝ} (ht : t < 1) (hr : r < 1)
    (hs : s < 1) (h : Bool) :
    P₁ w d (d*(coul r)^3) (d*(coul s)^3) (d*(coul t)^3) t r s h =
      d*(exactP w t r s + pay w h t r s) := by
  rw [P₁,exact_main w d ht hr hs,pay]
  ring

theorem exact_odd (w : Witness) (d t r s : ℝ) :
    R₁ w d (d*(coul r)^3) (d*(coul s)^3) t r s = d*exactQ w t r s := by
  rw [R₁,Local.R,exactQ,normalVal]
  ring

theorem chord_raw {x : ℝ} (hx : x ∈ Set.Icc Labels.Gap.xMin 2) :
    0 < x ∧ pairT x < 1 ∧ chord (pairT x) = x ∧
    -1 ≤ pairT x ∧ pairT x ≤ (top:ℝ)/10^10 :=
  have hp := lt_of_lt_of_le (show 0 < Labels.Gap.xMin by norm_num [Labels.Gap.xMin]) hx.1
  have h₂ := pow_le_pow_left₀ hp.le hx.2 2
  have h₁ := pow_le_pow_left₀ (show 0 ≤ Labels.Gap.xMin by norm_num [Labels.Gap.xMin]) hx.1 2
  ⟨hp,show 1-x^2/2 < 1 by linarith only [sq_pos_of_pos hp],
    show √(2-2*(1-x^2/2)) = x by rw [show 2-2*(1-x^2/2) = x^2 by ring,Real.sqrt_sq hp.le],
    show -1 ≤ 1-x^2/2 by linarith only [h₂],
    show 1-x^2/2 ≤ (top:ℝ)/10^10 by
      norm_num [top,Labels.Gap.xMin] at h₁ ⊢
      linarith only [h₁]⟩

variable {x y z : ℝ}

theorem remap (h : Box z x y) :
    (y*z)^3 = (x*y*z)^3 * (coul (pairT x))^3 ∧
    (x*z)^3 = (x*y*z)^3 * (coul (pairT y))^3 ∧
    (x*y)^3 = (x*y*z)^3 * (coul (pairT z))^3 :=
  have hx := chord_raw h.2.1
  have hy := chord_raw h.2.2.1
  have hz := chord_raw h.1
  by
    simpa only [show ∀ t, coul t = (chord t)⁻¹ from fun _ => rfl,hx.2.2.1,hy.2.2.1,hz.2.2.1] using
      clear_three (chord_pos hx.2.1) (chord_pos hy.2.1) (chord_pos hz.2.1)

theorem transfer_zero (w : Witness) (h : Box z x y) :
    numerator w x y z = (x*y*z)^3 * exactP w (pairT z) (pairT x) (pairT y) :=
  let ⟨a,b,c⟩ := remap h
  by
    simpa only [numerator,a,b,c] using exact_main w ((x*y*z)^3)
      (chord_raw h.1).2.1 (chord_raw h.2.1).2.1 (chord_raw h.2.2.1).2.1

end T17.Anchors.MarkCode
