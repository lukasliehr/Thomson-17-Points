import T17.AngleKernel
import T17.AngleGap

/-! Sign-safe transfer of the integer inequalities to real cosines. -/
namespace T17.Angle.Star
open Real
noncomputable section

def scale : ℝ := 100000000
def val (x : Int) : ℝ := (x : ℝ) / scale
theorem scale_pos : 0 < scale := by norm_num [scale]
theorem cast_S : (S : ℝ) = scale := by norm_num [S, scale]

theorem Radical.sound {n z d : Int} (h : Radical n z d) (hd : 0 ≤ (d : ℝ)) :
    (n : ℝ) ≤ (z : ℝ) * √(d : ℝ) := by
  rcases h with ⟨hz, hn | hn⟩ | ⟨hz,hn,hsq⟩
  · exact le_trans (Int.cast_nonpos.mpr hn)
      (mul_nonneg (Int.cast_nonneg hz) (Real.sqrt_nonneg _))
  · exact le_of_sq_le_sq (by simpa only [mul_pow, Real.sq_sqrt hd, Int.cast_pow,
      Int.cast_mul] using (Int.cast_le (R := ℝ)).mpr hn)
      (mul_nonneg (Int.cast_nonneg hz) (Real.sqrt_nonneg _))
  · exact neg_le_neg_iff.mp (le_of_sq_le_sq (by
      simpa only [neg_sq, mul_pow, Real.sq_sqrt hd, Int.cast_pow, Int.cast_mul]
        using (Int.cast_le (R := ℝ)).mpr hsq)
      (neg_nonneg.mpr (Int.cast_nonpos.mpr hn)))

theorem C.mem {z : Int} (hz : C z) : val z ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨(le_div_iff₀ scale_pos).mpr (by simpa only [neg_mul, one_mul, Int.cast_neg, cast_S]
    using (Int.cast_le (R := ℝ)).mpr hz.1),
   (div_le_iff₀ scale_pos).mpr (by simpa only [one_mul, cast_S]
    using (Int.cast_le (R := ℝ)).mpr hz.2)⟩

theorem C.nonneg {z : Int} (hz : C z) : 0 ≤ ((S^2-z^2 : Int) : ℝ) := by
  have h := mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hz.1)
  exact Int.cast_nonneg (by linarith only [h])

theorem C.sin {z : Int} (hz : C z) :
    √((S^2-z^2 : Int) : ℝ) = √(1-(val z)^2) * scale := by
  rw [Real.sqrt_eq_iff_eq_sq hz.nonneg (mul_nonneg (Real.sqrt_nonneg _) scale_pos.le)]
  rw [mul_pow, Real.sq_sqrt (by nlinarith [hz.mem.1,hz.mem.2]),
    Int.cast_sub, Int.cast_pow, Int.cast_pow, cast_S, val, scale]
  ring

theorem Plus.sound {x y z : Int} (hx : C x) (hy : C y) (h : Plus x y z) :
    val x * val y - √(1-(val x)^2)*√(1-(val y)^2) ≤ val z := by
  have r := Radical.sound h.2 (by simpa only [Int.cast_mul] using mul_nonneg hx.nonneg hy.nonneg)
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_one, one_mul,
    Int.cast_mul, Real.sqrt_mul hx.nonneg, hx.sin, hy.sin, cast_S] at r
  unfold val scale at r ⊢
  linarith only [r]

theorem Plus.angle {x y z : Int} {α β : ℝ} (h : Plus x y z)
    (hx : C x) (hy : C y) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hπ : α+β ≤ π)
    (h₁ : cos α ≤ val x) (h₂ : cos β ≤ val y) : cos (α+β) ≤ val z :=
  (cos_add_le hα hβ hπ hx.mem hy.mem h₁ h₂).trans (Plus.sound hx hy h)

def rad (p : ℝ) : ℝ := √(1000000-p^2)
def pair (p q θ : ℝ) : ℝ := p*q+rad p*rad q*cos θ

def range (p : ℝ) : Prop := 330 ≤ p ∧ p ≤ 734

theorem range.rad_pos {p : ℝ} (hp : range p) : 0 < 1000000-p^2 := by
  nlinarith [hp.1,hp.2]

theorem radical_V (p q : Int) :
    ((V p q : Int) : ℝ) = (1000000-(p : ℝ)^2)*(1000000-(q : ℝ)^2) := by
  norm_num [V,J]

theorem le_scaled {n z p q : Int} (hp : range p) (hq : range q)
    (h : Radical (n*S) z (V p q)) : (n : ℝ) ≤ val z * (rad p * rad q) := by
  have r := Radical.sound h (by simpa only [radical_V] using (mul_pos hp.rad_pos hq.rad_pos).le)
  rw [val, div_mul_eq_mul_div, le_div_iff₀ scale_pos]
  simpa only [Int.cast_mul, cast_S, radical_V, Real.sqrt_mul hp.rad_pos.le, rad] using r

theorem Corner.sound {p q c z : Int} (hp : range p) (hq : range q) (h : Corner p q c z) :
    1000*(c : ℝ)-(p : ℝ)*q ≤ val z * (rad p * rad q) := by
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using le_scaled hp hq h

theorem Final.sound {P Q : Cell} {w t : Int} (hp : range P.hi) (hq : range Q.hi)
    (h : Final P Q w t) :
    (P.hi : ℝ)*Q.hi + val w * (rad P.hi * rad Q.hi) ≤ t := by
  have hh := le_scaled hp hq h.2.2.2
  rw [Int.cast_sub, Int.cast_mul, val, Int.cast_neg, neg_div, neg_mul] at hh
  exact show (P.hi : ℝ)*Q.hi + ((w : ℝ)/scale) * (rad P.hi * rad Q.hi) ≤ t by
    linarith only [hh]

end
end T17.Angle.Star
