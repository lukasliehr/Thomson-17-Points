import T17.LabelsTests3

/-! C08. Clear the radial denominator in the affine gain. The real part
of the m-th projected power is polynomial, the imaginary part is the
signed volume times a polynomial. -/
namespace T17.Anchors.Local
open T17.Inner Squares Separation Real
noncomputable section

def wave (x D : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | m+1 => let p := wave x D m
           (x*p.1 - D*p.2, p.1 + x*p.2)

theorem wave_succ {x y z D : ℝ} (hz : y^2 = D) {v : ℂ} (hr : z*v.re = x)
    (hi : z*v.im = y) (m : ℕ)
    (ha : z^m*(v^m).re = (wave x D m).1)
    (hb : z^m*(v^m).im = y*(wave x D m).2) :
    z^(m+1)*(v^(m+1)).re = (wave x D (m+1)).1 ∧
      z^(m+1)*(v^(m+1)).im = y*(wave x D (m+1)).2 := by
  rw [pow_succ, pow_succ, Complex.mul_re, Complex.mul_im, wave]
  exact ⟨show _ = x * (wave x D m).1 - D * (wave x D m).2 from by
    linarith only [congrArg₂ (· * ·) ha hr, congrArg₂ (· * ·) hb hi,
      congrArg (fun t => t * (wave x D m).2) hz],
    show _ = y * ((wave x D m).1 + x * (wave x D m).2) from by
      linarith only [congrArg₂ (· * ·) ha hi,congrArg₂ (· * ·) hb hr]⟩

theorem wave_eq {x y z D : ℝ} (hz : y^2 = D) {v : ℂ} (hr : z*v.re = x)
    (hi : z*v.im = y) :
    ∀ m : ℕ, z^m*(v^m).re = (wave x D m).1 ∧ z^m*(v^m).im = y*(wave x D m).2
  | 0 => by simp [wave]
  | m+1 => wave_succ hz hr hi m (wave_eq hz hr hi m).1 (wave_eq hz hr hi m).2

def marker (w : Witness) (b : Block) (m : ℕ) (l : Fin b.par.n) :=
  if l.val + mode w b = 13 + m then base w ^ mode w b else 0

theorem tail_eq (w : Witness) (b : Block) (m : ℕ) (t : ℝ) :
    tail w b m t = (√(1-t^2) ^ mode w b) • marker w b m :=
  funext fun l => by
    simp only [tail,marker,mul_pow,Pi.smul_apply,smul_eq_mul, mul_ite, zero_mul,mul_comm]

theorem J_mul (b : Block) (x y : Vec b) (r s : ℝ) :
    J b (r • x) (s • y) = (s*r)*J b x y := by
  rw [J,pairing_smul,pairing_smul,J]
  ring

theorem split_signal (w : Witness) (b : Block) {t r s z D : ℝ}
    (ht : 0 < 1-t^2) (hd : (√(1-t^2)*z)^2 = D) :
    let p := wave (s-t*r) D (mode w b)
    signal w b t r s z =
      p.1 * J b (basisAt w b r) (marker w b 0) +
      (√(1-t^2)*z) * (p.2 * J b (basisAt w b r) (marker w b 1)) :=
  let u := axis t r s z
  have hr : √(1-t^2)*u.re = s-t*r := mul_div_cancel₀ _ (sqrt_pos.mpr ht).ne'
  have h := wave_eq hd hr (rfl : √(1-t^2)*u.im = _) (mode w b)
  have hr' : (fun l => basisAt w b r l * (u^mode w b).re) =
      (u^mode w b).re • basisAt w b r := funext fun _ => mul_comm _ _
  have hi' : (fun l => basisAt w b r l * (u^mode w b).im) =
      (u^mode w b).im • basisAt w b r := funext fun _ => mul_comm _ _
  by
    simp only [signal,← show u = axis t r s z from rfl,hr',hi',tail_eq,J_mul,h.1,h.2,mul_assoc]

end
end T17.Anchors.Local

