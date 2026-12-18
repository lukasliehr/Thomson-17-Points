import T17.AngleRadical

namespace T17.Angle.Star
open Real
noncomputable section

theorem range.sq {p : ℝ} (hp : range p) : rad p ^ 2 = 1000000-p^2 :=
  Real.sq_sqrt hp.rad_pos.le

theorem rad_secant {l p h : ℝ} (hl : range l) (hp : range p) (hh : range h)
    (hlp : l ≤ p) (hph : p ≤ h) :
    (h-p)*rad l + (p-l)*rad h ≤ (h-l)*rad p := by
  have hdot : 0 ≤ 1000000 - l*h - rad l*rad h := by
    linarith only [sq_nonneg (l-h), sq_nonneg (rad l-rad h), hl.sq, hh.sq]
  refine le_of_sq_le_sq ?_ (mul_nonneg (sub_nonneg.mpr (hlp.trans hph)) (Real.sqrt_nonneg _))
  rw [add_sq, mul_pow, mul_pow, mul_pow, hl.sq, hh.sq, hp.sq]
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hlp) (sub_nonneg.mpr hph)) hdot]

theorem rad_nonneg (p : ℝ) : 0 ≤ rad p := Real.sqrt_nonneg _

theorem rad_anti {x y : ℝ} (hx : range x) (hxy : x ≤ y) : rad y ≤ rad x :=
  Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ (by linarith only [hx.1]) hxy 2) _)

theorem secant {l p h A B D : ℝ} (hl : range l) (hp : range p) (hh : range h)
    (hlp : l ≤ p) (hph : p ≤ h) (hD : 0 ≤ D)
    (h₁ : A-l*B ≤ D*rad l) (h₂ : A-h*B ≤ D*rad h) : A-p*B ≤ D*rad p := by
  rcases (hlp.trans hph).eq_or_lt with he|hlt
  · simpa only [le_antisymm hlp (hph.trans_eq he.symm)] using h₁
  · exact le_of_mul_le_mul_left (by
      linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hph),
        mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hlp),
        mul_le_mul_of_nonneg_left (rad_secant hl hp hh hlp hph) hD]) (sub_pos.mpr hlt)

structure Inside (c : Cell) (x : ℝ) : Prop where
  low : (c.lo : ℝ) ≤ x
  high : x ≤ c.hi
  strict : 330 < c.lo → (c.lo : ℝ) < x

theorem Inside.split {c : Cell} {x : ℝ} (h : Inside c x) (m : Int) :
    Inside ⟨c.lo,m⟩ x ∨ Inside ⟨m,c.hi⟩ x :=
  (le_or_gt x (m : ℝ)).imp (fun hl => ⟨h.low,hl,h.strict⟩) (fun hr => ⟨hr.le,h.high,fun _ => hr⟩)

theorem Inside.left {c : Cell} {x : ℝ} (h : Inside c x) (hx : range x)
    (hl : 330 ≤ c.lo) : range c.lo :=
  ⟨by exact_mod_cast hl, h.low.trans hx.2⟩

theorem Inside.right {c : Cell} {x : ℝ} (h : Inside c x) (hx : range x)
    (hu : c.hi ≤ 734) : range c.hi :=
  ⟨hx.1.trans h.high, by exact_mod_cast hu⟩

theorem Inside.base_mem {x : ℝ} (h : range x) : Inside base x :=
  ⟨by norm_num [base, h.1], by norm_num [base, h.2], fun h => False.elim ((lt_irrefl 330) h)⟩

def Test (p q : ℝ) (c z : Int) : Prop :=
  1000*(c : ℝ)-p*q ≤ val z * (rad p * rad q)

theorem Test.swap {p q : ℝ} {c z : Int} (h : Test p q c z) : Test q p c z := by
  simpa only [Test, mul_comm p q, mul_comm (rad p) (rad q)] using h

theorem Test.between {l p h q : ℝ} {c z : Int} (hl : range l) (hp : range p) (hh : range h)
    (hlp : l ≤ p) (hph : p ≤ h) (hz : 0 ≤ val z)
    (h₁ : Test l q c z) (h₂ : Test h q c z) : Test p q c z := by
  simp only [Test, mul_comm _ (rad q), ← mul_assoc] at h₁ h₂ ⊢
  exact secant hl hp hh hlp hph (mul_nonneg (rad_nonneg _) hz) h₁ h₂

theorem range.nonneg {x : ℝ} (h : range x) : 0 ≤ x := by linarith only [h.1]

theorem Test.extend {l b p q : ℝ} {c z : Int} (hl : range l) (hb : range b)
    (hp : range p) (hlp : l ≤ p) (hbq : b ≤ q) (hz : val z ≤ 0)
    (h : Test l b c z) : Test p q c z :=
  (sub_le_sub_left (mul_le_mul hlp hbq hb.nonneg hp.nonneg) _).trans
    ((show 1000*(c : ℝ)-l*b ≤ val z * (rad l * rad b) from h).trans
      (mul_le_mul_of_nonpos_left
        (mul_le_mul (rad_anti hl hlp) (rad_anti hb hbq) (rad_nonneg _) (rad_nonneg _)) hz))

theorem Ang.sound {P Q : Cell} {c z : Int} {p q θ : ℝ}
    (h : Ang P Q c z) (hp : range p) (hq : range q)
    (ip : Inside P p) (iq : Inside Q q) (hθ : pair p q θ ≤ 1000*(c : ℝ)) :
    cos θ ≤ val z := by
  obtain ⟨h₁,h₂,h₃,h₄,_,hll,hrest⟩ := h
  refine le_of_mul_le_mul_left ((le_sub_iff_add_le'.mpr hθ).trans ?_)
    (mul_pos (Real.sqrt_pos.mpr hp.rad_pos) (Real.sqrt_pos.mpr hq.rad_pos))
  rw [mul_comm _ (val z)]
  by_cases hz : z ≤ 0
  · exact Test.extend (ip.left hp h₁) (iq.left hq h₃) hp ip.low iq.low
      (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hz) scale_pos.le)
      (hll.sound (ip.left hp h₁) (iq.left hq h₃))
  · exact
      let z₀ : 0 ≤ val z := div_nonneg (Int.cast_nonneg (le_of_not_ge hz)) scale_pos.le
      let hs := hrest.resolve_left hz
      let pl := ip.left hp h₁
      let ph := ip.right hp h₂
      let ql := iq.left hq h₃
      let qh := iq.right hq h₄
      Test.between pl hp ph ip.low ip.high z₀
        (Test.swap (Test.between ql hq qh iq.low iq.high z₀
          (Test.swap (hll.sound pl ql)) (Test.swap (hs.1.sound pl qh))))
        (Test.swap (Test.between ql hq qh iq.low iq.high z₀
          (Test.swap (hs.2.1.sound ph ql)) (Test.swap (hs.2.2.sound ph qh))))

theorem Ang.member {P Q : Cell} {c z : Int} (h : Ang P Q c z) : C z := h.2.2.2.2.1

theorem Final.angle {P Q : Cell} {z t : Int} {p q θ : ℝ} (h : Final P Q z t)
    (hp : range p) (hq : range q) (ip : Inside P p) (iq : Inside Q q)
    (hθ : cos θ ≤ val z) : pair p q θ ≤ t := by
  have hpq := mul_le_mul ip.high iq.high hq.nonneg (ip.right hp h.1).nonneg
  exact (add_le_add hpq ((mul_comm (rad p * rad q) (cos θ)).le.trans
    ((mul_le_mul_of_nonneg_right hθ (mul_nonneg (rad_nonneg _) (rad_nonneg _))).trans
      (mul_le_mul_of_nonpos_left
        (mul_le_mul (rad_anti hp ip.high) (rad_anti hq iq.high) (rad_nonneg _) (rad_nonneg _))
        (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr h.2.2.1) scale_pos.le))))).trans
          (h.sound (ip.right hp h.1) (iq.right hq h.2.1))

end
end T17.Angle.Star
