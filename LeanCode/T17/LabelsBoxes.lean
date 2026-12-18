import T17.LabelsRadical

/-! Pure C08 sign tests in chord coordinates. No transcendental
function of the three variables is present in the tests. -/
namespace T17.Anchors.Local
open Real T17.Labels T17.Labels.Many Separation
noncomputable section

def Box (x y z : ℝ) : Prop :=
  x ∈ Set.Icc Gap.xMin 2 ∧ y ∈ Set.Icc Gap.xMin 2 ∧ z ∈ Set.Icc Gap.xMin 2 ∧
    0 ≤ Δ (pairT x) (pairT y) (pairT z)

def Mixed (f : Witness → ℝ → ℝ → ℝ → ℝ)
    {p : ℤ × ℤ} (hp : p ∈ bands) (x y z : ℝ) :=
  (atHundred p.2 - pairT z) * f (data (endpoints_mem p hp).1) x y z +
  (pairT z - atHundred p.1) * f (data (endpoints_mem p hp).2) x y z

structure BoxTests : Prop where
  ordinary : ∀ w ∈ witnesses, ∀ x y z, Box x y z → 0 ≤ plain w x y z
  zero : ∀ p, ∀ hp : p ∈ bands, ∀ x y z, Box z x y →
    atHundred p.1 ≤ pairT z → pairT z ≤ atHundred p.2 →
    (pairT x ≤ 33/100 ∨ pairT y ≤ 33/100) →
    Both (Mixed numerator hp x y z) (Mixed oddPart hp x y z)
      (Δ (pairT z) (pairT x) (pairT y)) false
  one : ∀ x y z, ∀ h : Bool, Box z x y →
    25/100 ≤ pairT z → pairT z ≤ 295/1000 →
    (if h then 33/100 ≤ pairT x ∧ 33/100 ≤ pairT y else
      pairT x ≤ 33/100 ∨ pairT y ≤ 33/100) →
    Both (numeratorOne x y z h) (oddPartOne x y z)
      (Δ (pairT z) (pairT x) (pairT y)) h

theorem mem_chord {r : ℝ} (hr : r ∈ Set.Icc (-1:ℝ) 0.734) :
    chord r ∈ Set.Icc Gap.xMin 2 ∧ pairT (chord r) = r :=
  chord_mem hr (by norm_num) (by norm_num [Gap.xMin])

theorem lower_one {r : ℝ} (hr : r ∈ Set.Icc (-1:ℝ) 0.734) : r < 1 :=
  hr.2.trans_lt (by norm_num)

theorem get_box {r s t : ℝ} (h : region r s t) :
    Box (chord r) (chord s) (chord t) :=
  have hx := mem_chord h.1
  have hy := mem_chord h.2.1
  have hz := mem_chord h.2.2.1
  ⟨hx.1,hy.1,hz.1,by simpa only [hx.2,hy.2,hz.2,Δ] using h.2.2.2⟩

theorem scale_pos {r s t : ℝ} (hr : r < 1) (hs : s < 1) (ht : t < 1) :
    0 < (chord r * chord s * chord t)^3 :=
  pow_pos (mul_pos (mul_pos (chord_pos hr) (chord_pos hs)) (chord_pos ht)) _

theorem BoxTests.plain_sound (h : BoxTests) : Test :=
  fun w hw _ _ _ hg =>
    have hr := lower_one hg.1
    have hs := lower_one hg.2.1
    have ht := lower_one hg.2.2.1
    nonneg_of_mul_nonneg_right
      ((h.ordinary w hw _ _ _ (get_box hg)).trans_eq (plain_eq w hr hs ht))
      (scale_pos hr hs ht)

theorem BoxTests.one_sound (h : BoxTests) : TestOne :=
  fun t r s u mark hl hh hg hp hd =>
    have ht := lower_one hg.1
    have hr := lower_one hg.2.1
    have hs := lower_one hg.2.2.1
    have h₀ := radius_pos ((by norm_num : (-1:ℝ) < 25/100).trans_le hl) ht
    have hx := (mem_chord hg.2.1).2
    have hy := (mem_chord hg.2.2.1).2
    have hz := (mem_chord hg.1).2
    have hcond : (if mark then 33/100 ≤ r ∧ 33/100 ≤ s else r ≤ 33/100 ∨ s ≤ 33/100) ∧
        (mark = true → 0 ≤ u) := by
      cases mark <;> simp_all only [Bool.false_eq_true,if_false,if_true, false_implies,
        true_implies, and_true]
    have hsign : Both (numeratorOne (chord r) (chord s) (chord t) mark)
        (oddPartOne (chord r) (chord s) (chord t)) (Δ t r s) mark := by
      simpa only [hx,hy,hz] using h.one _ _ _ mark (get_box hg)
        (hz.symm ▸ hl) (hz.symm ▸ hh) (by simpa only [hx,hy] using hcond.1)
    have hv := both_sound hsign hd (fun hmark => mul_nonneg (sqrt_nonneg _) (hcond.2 hmark))
    nonneg_of_mul_nonneg_right (hv.trans_eq (reduce_one h₀ ht hr hs hd mark))
      (scale_pos hr hs ht)

theorem dist_sign {a b p q u v z d F G : ℝ}
    (h₁ : p + z*u = d*F) (h₂ : q + z*v = d*G) :
    a*p+b*q + z*(a*u+b*v) = d*(a*F+b*G) := by
  linear_combination a * h₁ + b * h₂

theorem BoxTests.zero_sound (h : BoxTests) : TestZero :=
  fun p hp t r s u hl hh hg hf hd =>
    have ht := lower_one hg.1
    have hr := lower_one hg.2.1
    have hs := lower_one hg.2.2.1
    have h₀ := band_pos hp hl hh
    have hx := (mem_chord hg.2.1).2
    have hy := (mem_chord hg.2.2.1).2
    have hz := (mem_chord hg.1).2
    have hsign : Both (Mixed numerator hp (chord r) (chord s) (chord t))
        (Mixed oddPart hp (chord r) (chord s) (chord t)) (Δ t r s) false := by
      simpa only [hx,hy,hz] using h.zero p hp _ _ _ (get_box hg)
        (hz.symm ▸ hl) (hz.symm ▸ hh) (by simpa only [hx,hy] using hf)
    have hv := both_sound hsign hd (by simp)
    have he := dist_sign (a := atHundred p.2 - t) (b := t - atHundred p.1)
      (reduce_zero (data (endpoints_mem p hp).1) h₀ ht hr hs hd)
      (reduce_zero (data (endpoints_mem p hp).2) h₀ ht hr hs hd)
    nonneg_of_mul_nonneg_right ((show (0:ℝ) ≤ _ from
      by simpa only [Mixed,hz] using hv).trans_eq he) (scale_pos hr hs ht)

theorem BoxTests.upper (h : BoxTests) {Y : Config} {s : Nat} {A : Drawing.Atlas}
    (ha : admissible Y) (hs : stationary Y) (hy : realizes Y s) (hu : energy Y ≤ U)
    (hp : Gap.Prices) (hA : A.Regular) (hr : reads A s) (ho : angularOrder A Y) :
    Pilot.Upper Y s :=
  Local.upper ha hs hy hu hp h.plain_sound h.zero_sound h.one_sound hA hr ho

end
end T17.Anchors.Local

