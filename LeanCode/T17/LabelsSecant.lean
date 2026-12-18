import T17.LabelsPrices

/-! Equivalent polynomial and direct square-root comparisons for C08.
This allows sign-sensitive secants and tangents to be used on each
Bernstein subbox, including one-sided common-contact boxes. -/
namespace T17.Anchors.Local
open Real
noncomputable section

variable {p q l u D : ℝ}

theorem sign_of_nonneg (hd : 0 ≤ D) (h : 0 ≤ p+q*√D) : Sign p q D :=
  have hsq : (q*√D)^2 = q^2*D := by rw [mul_pow,sq_sqrt hd]
  if hq : 0 ≤ q then
    if hp : 0 ≤ p then .inl ⟨hp,.inl hq⟩
    else
      have he : -p ≤ q*√D := by linarith only [h]
      have hl := pow_le_pow_left₀ (neg_nonneg.mpr (le_of_not_ge hp)) he 2
      .inr ⟨hq,((neg_sq p).symm.le.trans hl).trans_eq hsq⟩
  else
    have he : -(q*√D) ≤ p := by linarith only [h]
    have hn := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hq) (sqrt_nonneg _))
    have hl := pow_le_pow_left₀ hn he 2
    .inl ⟨hn.trans he,.inr (hsq.ge.trans ((neg_sq _).ge.trans hl))⟩

theorem sign_iff (hd : 0 ≤ D) : Sign p q D ↔ 0 ≤ p + q*√D :=
  ⟨sign_sound hd,sign_of_nonneg hd⟩

def lower (l u p q D : ℝ) :=
  p + q * (if 0 ≤ q then (D+l*u)/(l+u) else (D+(l+u)^2/4)/(l+u))

theorem on_box {h : Bool} (hl : 0 ≤ l) (hl' : l < u)
    (hlD : l^2 ≤ D) (hDu : D ≤ u^2)
    (h₁ : 0 ≤ lower l u p q D) (h₂ : h = false → 0 ≤ lower l u p (-q) D) :
    Both p q D h :=
  have hd := (sq_nonneg _).trans hlD
  ⟨sign_of_nonneg hd (signed_radical hl hl' hlD hDu h₁),
    fun he => sign_of_nonneg hd (signed_radical hl hl' hlD hDu (h₂ he))⟩

end
end T17.Anchors.Local

