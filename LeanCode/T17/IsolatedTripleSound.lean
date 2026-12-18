import T17.IsolatedTripleKernel

/-! # C15 soundness of a complete trivariate check -/
namespace T17.Isolated.TripleBox
noncomputable section
open T17.Inner.K T17.Isolated.Normalized T17.Isolated.Check

open T17.Inner.TripleBox (X1 X2 val_X1 val_X2 bonus bonus_nonneg discriminant)
open T17.Exterior (Certificate)

theorem norm_comm (i j : I) (u : ℝ) : Raw.normalized i j u = Raw.normalized j i u := by
  rw [Raw.normalized, Raw.normalized, cell_comm i j]

private theorem val_single (i j k : I) (a : F) (x y z u : ℝ)
    (he : a.val x y z = Raw.normalized i j u) :
    (singleShare i j k a).val x y z = Raw.narrow.share i j k u := by
  simp only [singleShare, val_sum, val_mul, val_fixed, val_cheb, he, Raw.narrow, Raw.cert, Raw.share]

private theorem val_roots {i j k : I} (hij : i < j) (hjk : j < k) (a b c : F)
    {x y z : ℝ} (hx : (X0 : F).val x y z = Raw.normalized i j (a.val x y z))
    (hy : X1.val x y z = Raw.normalized i k (b.val x y z))
    (hz : X2.val x y z = Raw.normalized j k (c.val x y z)) :
    (roots i j k a b c).val x y z =
      Raw.narrow.M i j k (a.val x y z) (b.val x y z) (c.val x y z) :=
  have hik := hij.trans hjk
  have h₁ := Dot.val_twoRoots hij.ne hik.ne X0 X1 a b c x y z hx hy
  have h₂ := Dot.val_twoRoots hij.ne' hjk.ne X0 X2 a c b x y z (hx.trans (norm_comm _ _ _)) hz
  have h₃ := Dot.val_twoRoots hik.ne' hjk.ne' X1 X2 b c a x y z
    (hy.trans (norm_comm _ _ _)) (hz.trans (norm_comm _ _ _))
  by
    rw [roots, val_add, val_add, h₁, h₂, h₃, Certificate.M]
    simp only [add_assoc]

private theorem val_base (i j k : I) (x y z : ℝ) :
    (base i j k).val x y z = Raw.narrow.c i j k := by
  simp only [base, val_divide _ _ (by decide : 0 < 2^80), val_dif,
    Nat.cast_pow, Nat.cast_ofNat, Raw.narrow, Raw.cert]

private theorem normalized_eval (w : Witness) {i j k : I} (hij : i < j) (hjk : j < k)
    (x y z u v t : ℝ)
    (hx : x = Raw.normalized i j u) (hy : y = Raw.normalized i k v) (hz : z = Raw.normalized j k t)
    (h₁ : |x| ≤ 1) (h₂ : |y| ≤ 1) (h₃ : |z| ≤ 1)
    (hg : 0 ≤ 1 + 2*u*v*t - u^2 - v^2 - t^2) :
    (residual w i j k).val x y z ≤
      Raw.narrow.share i j k u + Raw.narrow.share i k j v + Raw.narrow.share j k i t - Raw.narrow.M i j k u v t - Raw.narrow.c i j k :=
  let a : F := axis (cell i j) X0
  let b : F := axis (cell i k) X1
  let c : F := axis (cell j k) X2
  have ha : a.val x y z = u := by
    simpa only [a, val_axis, val_X0, hx] using coord_normalized i j u
  have hb : b.val x y z = v := by
    simpa only [b, val_axis, val_X1, hy] using coord_normalized i k v
  have hc : c.val x y z = t := by
    simpa only [c, val_axis, val_X2, hz] using coord_normalized j k t
  have h₀ : (X0 : F).val x y z = Raw.normalized i j (a.val x y z) := by rw [val_X0, ha, hx]
  have h₁' : X1.val x y z = Raw.normalized i k (b.val x y z) := by rw [val_X1, hb, hy]
  have h₂' : X2.val x y z = Raw.normalized j k (c.val x y z) := by rw [val_X2, hc, hz]
  have hn := bonus_nonneg w a b c x y z h₁ h₂ h₃ (by
    simpa only [discriminant, val_add, val_sub, val_mul, val_nat, Nat.cast_one, Nat.cast_ofNat,
      ha, hb, hc, pow_two] using hg)
  have hs : (shared i j k).val x y z =
      Raw.narrow.share i j k u + Raw.narrow.share i k j v + Raw.narrow.share j k i t := by
    rw [shared, val_add, val_add, val_single i j k X0 x y z u ((val_X0 x y z).trans hx),
      val_single i k j X1 x y z v ((val_X1 x y z).trans hy),
      val_single j k i X2 x y z t ((val_X2 x y z).trans hz)]
  by
    change (shared i j k - roots i j k a b c -
      base i j k - bonus w a b c).val x y z ≤ _
    rw [val_sub, val_sub, val_sub, hs,
      val_roots hij hjk _ _ _ h₀ h₁' h₂', val_base, ha, hb, hc]
    exact sub_le_self _ hn

theorem sound (i j k : I) (hij : i < j) (hjk : j < k) (w : Witness)
    (h : test w i j k = true) : TripleValid Raw.narrow i j k :=
  fun u hu v hv t ht hg =>
    have h₁ := normalized_le hu
    have h₂ := normalized_le hv
    have h₃ := normalized_le ht
    have he := check_nonneg (u := residual w i j k) (p := w.p) (n := w.n) h h₁ h₂ h₃
    have hj := normalized_eval w hij hjk _ _ _ u v t rfl rfl rfl h₁ h₂ h₃ hg
    by linarith only [he, hj]

end
end T17.Isolated.TripleBox

