import T17.ExteriorTripleKernel

/-! # C14 soundness of a complete trivariate check -/
namespace T17.Exterior.TripleBox
noncomputable section
open T17.Inner.K T17.Exterior.Normalized T17.Exterior.Check

private theorem val_one (x y z : ℝ) : one.val x y z = 1 := by simp [one]

private theorem side_nonnegative {a : F} (lo hi : Block) {x y z : ℝ} (h : |a.val x y z| ≤ 1) :
    0 ≤ (sides a lo hi).val x y z :=
  have hl : 0 ≤ 1 + a.val x y z := by linarith only [(abs_le.mp h).1]
  have hh := sub_nonneg.mpr (abs_le.mp h).2
  by simpa only [sides, val_add, val_sub, val_mul, val_one] using
    add_nonneg (mul_nonneg hl (sq_nonneg 4 (by decide) lo x y z))
      (mul_nonneg hh (sq_nonneg 4 (by decide) hi x y z))

private theorem weighted_nonnegative (w : Witness) (a b c : F) {x y z : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hg : 0 ≤ 1 + 2*a.val x y z*b.val x y z*c.val x y z -
      (a.val x y z)^2 - (b.val x y z)^2 - (c.val x y z)^2) :
    0 ≤ (weighted w a b c).val x y z :=
  have hd : 0 ≤ (detP a b c).val x y z := by
    simpa only [detP, val_mul, val_sub, val_add, val_one, val_nat, Nat.cast_ofNat, pow_two] using hg
  have hl := side_nonnegative (a := (X0:F)) w.lo0 w.hi0 (x:=x) (y:=y) (z:=z)
    (by simpa only [val_X0] using hx)
  have hm := side_nonnegative (a := X1) w.lo1 w.hi1 (x:=x) (y:=y) (z:=z)
    (by simpa only [val_X1] using hy)
  have hn := side_nonnegative (a := X2) w.lo2 w.hi2 (x:=x) (y:=y) (z:=z)
    (by simpa only [val_X2] using hz)
  have hs := sq_nonneg 5 le_rfl w.one x y z
  have ht := mul_nonneg hd (sq_nonneg 3 (by decide) w.det x y z)
  by simpa only [weighted, val_add, val_mul] using
    add_nonneg (add_nonneg (add_nonneg (add_nonneg hs hl) hm) hn) ht

theorem norm_comm (i j : I) (u : ℝ) : Raw.normalized i j u = Raw.normalized j i u := by
  rw [Raw.normalized, Raw.normalized, cell, cell, orbit_comm i j]

private theorem val_single (i j k : I) (a : F) (x y z u : ℝ)
    (he : a.val x y z = Raw.normalized i j u) :
    (singleShare i j k a).val x y z = Raw.aim.share i j k u := by
  simp only [singleShare, val_sum, val_mul, val_fixed, val_cheb, he, Raw.aim, Raw.cert, Raw.share]

private theorem val_roots {i j k : I} (hij : i < j) (hjk : j < k) (a b c : F)
    {x y z : ℝ} (hx : (X0 : F).val x y z = Raw.normalized i j (a.val x y z))
    (hy : X1.val x y z = Raw.normalized i k (b.val x y z))
    (hz : X2.val x y z = Raw.normalized j k (c.val x y z)) :
    (roots i j k a b c).val x y z =
      Raw.aim.M i j k (a.val x y z) (b.val x y z) (c.val x y z) :=
  have hik := hij.trans hjk
  have h₁ := Dot.val_twoRoots hij.ne hik.ne X0 X1 a b c x y z hx hy
  have h₂ := Dot.val_twoRoots hij.ne' hjk.ne X0 X2 a c b x y z (hx.trans (norm_comm _ _ _)) hz
  have h₃ := Dot.val_twoRoots hik.ne' hjk.ne' X1 X2 b c a x y z
    (hy.trans (norm_comm _ _ _)) (hz.trans (norm_comm _ _ _))
  by
    rw [roots, val_add, val_add, h₁, h₂, h₃, Certificate.M]
    simp only [add_assoc]

private theorem val_extra (i j k : I) (a b c : F)
    {x y z : ℝ} (hx : (X0 : F).val x y z = Raw.normalized i j (a.val x y z))
    (hy : X1.val x y z = Raw.normalized i k (b.val x y z))
    (hz : X2.val x y z = Raw.normalized j k (c.val x y z)) :
    (extra i j k a b c).val x y z =
      tripleAt i j k (a.val x y z) (b.val x y z) (c.val x y z) :=
  have hx' := hx.trans (norm_comm _ _ _)
  have hy' := hy.trans (norm_comm _ _ _)
  have hz' := hz.trans (norm_comm _ _ _)
  by simp only [extra, tripleAt, val_add,
    val_mixedP i j k X0 b c x y z _ hx, val_mixedP j i k X0 c b x y z _ hx',
    val_mixedP i k j X1 a c x y z _ hy, val_mixedP k i j X1 c a x y z _ hy',
    val_mixedP j k i X2 a b x y z _ hz, val_mixedP k j i X2 b a x y z _ hz']

private theorem val_base (i j k : I) (x y z : ℝ) :
    (base i j k).val x y z = Raw.aim.c i j k := by
  simp only [base, val_divide _ _ (by decide : 0 < 2^84), val_dif,
    Nat.cast_pow, Nat.cast_ofNat, Raw.aim, Raw.cert]

private theorem normalized_eval (w : Witness) {i j k : I} (hij : i < j) (hjk : j < k)
    (x y z u v t : ℝ)
    (hx : x = Raw.normalized i j u) (hy : y = Raw.normalized i k v) (hz : z = Raw.normalized j k t)
    (h₁ : |x| ≤ 1) (h₂ : |y| ≤ 1) (h₃ : |z| ≤ 1)
    (hg : 0 ≤ 1 + 2*u*v*t - u^2 - v^2 - t^2) :
    (residual w i j k).val x y z ≤
      Raw.aim.share i j k u + Raw.aim.share i k j v + Raw.aim.share j k i t +
      tripleAt i j k u v t - Raw.aim.M i j k u v t - Raw.aim.c i j k :=
  let a : F := axis (orbit i j) X0
  let b : F := axis (orbit i k) X1
  let c : F := axis (orbit j k) X2
  have ha : a.val x y z = u := by
    simpa only [a, val_axis, val_X0, hx] using coord_normalized i j u
  have hb : b.val x y z = v := by
    simpa only [b, val_axis, val_X1, hy] using coord_normalized i k v
  have hc : c.val x y z = t := by
    simpa only [c, val_axis, val_X2, hz] using coord_normalized j k t
  have h₀ : (X0 : F).val x y z = Raw.normalized i j (a.val x y z) := by rw [val_X0, ha, hx]
  have h₁' : X1.val x y z = Raw.normalized i k (b.val x y z) := by rw [val_X1, hb, hy]
  have h₂' : X2.val x y z = Raw.normalized j k (c.val x y z) := by rw [val_X2, hc, hz]
  have hn := weighted_nonnegative w a b c h₁ h₂ h₃ (by simpa only [ha, hb, hc] using hg)
  have hs : (shared i j k).val x y z =
      Raw.aim.share i j k u + Raw.aim.share i k j v + Raw.aim.share j k i t := by
    rw [shared, val_add, val_add, val_single i j k X0 x y z u ((val_X0 x y z).trans hx),
      val_single i k j X1 x y z v ((val_X1 x y z).trans hy),
      val_single j k i X2 x y z t ((val_X2 x y z).trans hz)]
  by
    change (shared i j k + extra i j k a b c - roots i j k a b c -
      base i j k - weighted w a b c).val x y z ≤ _
    rw [val_sub, val_sub, val_sub, val_add, hs, val_extra _ _ _ _ _ _ h₀ h₁' h₂',
      val_roots hij hjk _ _ _ h₀ h₁' h₂', val_base, ha, hb, hc]
    exact sub_le_self _ hn

theorem sound (i j k : I) (hij : i < j) (hjk : j < k) (w : Witness)
    (h : test w i j k = true) : Raw.aim.TripleValid i j k :=
  fun u hu v hv t ht hg =>
    have h₁ := normalized_le hu
    have h₂ := normalized_le hv
    have h₃ := normalized_le ht
    have he := check_nonneg (u := residual w i j k) (p := w.p) (n := w.n) h h₁ h₂ h₃
    have hj := normalized_eval w hij hjk _ _ _ u v t rfl rfl rfl h₁ h₂ h₃ hg
    by linarith only [he, hj]

end
end T17.Exterior.TripleBox

