import T17.InnerTripleKernel

noncomputable section
namespace T17.Inner.TripleBox
open K

theorem bonus_nonneg (w : Witness) (u v t : F) (x y z : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hd : 0 ≤ (discriminant u v t).val x y z) :
    0 ≤ (bonus w u v t).val x y z := by
  simp only [bonus, val_add, val_mul, val_sub, val_X0, val_X1, val_X2, val_nat, Nat.cast_one]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (sq_nonneg _ _ _ _ _ _)
    (mul_nonneg (by linarith [abs_le.mp hx]) (sq_nonneg _ _ _ _ _ _)))
    (mul_nonneg (by linarith [abs_le.mp hx]) (sq_nonneg _ _ _ _ _ _)))
    (mul_nonneg (by linarith [abs_le.mp hy]) (sq_nonneg _ _ _ _ _ _)))
    (mul_nonneg (by linarith [abs_le.mp hy]) (sq_nonneg _ _ _ _ _ _)))
    (mul_nonneg (by linarith [abs_le.mp hz]) (sq_nonneg _ _ _ _ _ _)))
    (mul_nonneg (by linarith [abs_le.mp hz]) (sq_nonneg _ _ _ _ _ _)))
    (mul_nonneg hd (sq_nonneg _ _ _ _ _ _))

theorem m_reduce (i j k : I) (a b c : ℝ) :
    Raw.i180.M i j k a b c =
    2 * (Raw.i180.S i j k a b c + Raw.i180.S j i k a c b + Raw.i180.S k i j b c a) := by
  rw [Certificate.M, S_comm i k j, S_comm j k i, S_comm k j i]
  ring

theorem triple_eval (w : Witness) (i j k : I) (hij : i < j) (hjk : j < k)
    (x y z a b c : ℝ)
    (hx : x = Raw.normalized i j a) (hy : y = Raw.normalized i k b)
    (hz : z = Raw.normalized j k c) :
    (slack w i j k).val x y z =
      Raw.i180.share i j k a + Raw.i180.share i k j b + Raw.i180.share j k i c -
      Raw.i180.M i j k a b c - Raw.i180.c i j k -
      (bonus w (aff i j X0) (aff i k X1) (aff j k X2)).val x y z := by
  have hu := aff_val hij.ne X0 x y z a ((val_X0 x y z).trans hx)
  have hv := aff_val (hij.trans hjk).ne X1 x y z b ((val_X1 x y z).trans hy)
  have ht := aff_val hjk.ne X2 x y z c ((val_X2 x y z).trans hz)
  simp only [slack, val_add, val_sub, val_mul, val_nat, val_dif,
    val_divide _ _ (by decide : 0 < 2^80), Nat.cast_pow, Nat.cast_ofNat,
    sPoly_val i j k X0 x y z a ((val_X0 x y z).trans hx),
    sPoly_val i k j X1 x y z b ((val_X1 x y z).trans hy),
    sPoly_val j k i X2 x y z c ((val_X2 x y z).trans hz),
    root_val i j k hij.ne (hij.trans hjk).ne (aff i j X0) (aff i k X1) (aff j k X2)
      X0 X1 x y z (by rw [val_X0, hu, hx]) (by rw [val_X1, hv, hy]),
    root_val j i k hij.ne' hjk.ne (aff i j X0) (aff j k X2) (aff i k X1)
      X0 X2 x y z (by rw [val_X0, hu, hx, normalized_comm i j]) (by rw [val_X2, ht, hz]),
    root_val k i j (hij.trans hjk).ne' hjk.ne' (aff i k X1) (aff j k X2) (aff i j X0)
      X1 X2 x y z (by rw [val_X1, hv, hy, normalized_comm i k])
      (by rw [val_X2, ht, hz, normalized_comm j k]), hu, hv, ht, m_reduce]
  rfl

theorem bonus_eval (w : Witness) (i j k : I) (hij : i < j) (hjk : j < k)
    (x y z a b c : ℝ)
    (hx : x = Raw.normalized i j a) (hy : y = Raw.normalized i k b)
    (hz : z = Raw.normalized j k c)
    (h₁ : |x| ≤ 1) (h₂ : |y| ≤ 1) (h₃ : |z| ≤ 1)
    (hd : 0 ≤ 1 + 2*a*b*c - a^2 - b^2 - c^2) :
    0 ≤ (bonus w (aff i j X0) (aff i k X1) (aff j k X2)).val x y z := by
  apply bonus_nonneg _ _ _ _ _ _ _ h₁ h₂ h₃
  simp only [discriminant, val_sub, val_add, val_mul, val_nat, Nat.cast_one, Nat.cast_ofNat,
    aff_val hij.ne X0 x y z a ((val_X0 x y z).trans hx),
    aff_val (hij.trans hjk).ne X1 x y z b ((val_X1 x y z).trans hy),
    aff_val hjk.ne X2 x y z c ((val_X2 x y z).trans hz)]
  simpa only [pow_two] using hd

theorem sound (i j k : I) (hij : i < j) (hjk : j < k) (w : Witness)
    (h : test w i j k = true) : Raw.i180.TripleValid i j k := by
  intro a ha b hb c hc hd
  have h1 := normalized_abs hij.ne ha
  have h2 := normalized_abs (hij.trans hjk).ne hb
  have h3 := normalized_abs hjk.ne hc
  have he := check_nonneg (u:=slack w i j k) (p:=w.p) (n:=w.n) h h1 h2 h3
  rw [triple_eval w i j k hij hjk _ _ _ a b c rfl rfl rfl] at he
  linarith only [he, bonus_eval w i j k hij hjk _ _ _ a b c rfl rfl rfl h1 h2 h3 hd]

end T17.Inner.TripleBox

