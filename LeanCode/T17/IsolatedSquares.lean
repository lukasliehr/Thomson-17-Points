import T17.InnerSquares
import T17.IsolatedCode

/-! The eight-degree square and Chebyshev layout from C13 is unchanged.
The new denominator accounts for the rational endpoints of narrow.xz. -/
noncomputable section
namespace T17.Isolated.TripleBox
open CAP.Wsos
open T17.Inner.K
open T17.Inner.TripleBox (pack good modulus mask ch ch_bound ch_eval residue)

abbrev F := T17.Inner.TripleBox.F
abbrev Block := T17.Inner.TripleBox.Block

def denominator : ℕ := 2890000^8 * 2^88

def check (u : F) (p n : ℕ) : Bool :=
  let k := denominator / u.den
  Nat.beq (k * u.den) denominator &&
  Nat.ble u.degree pack.D &&
  Nat.blt (k * u.mass + (chebSum pack p * 3^8 + chebSum pack n * 3^8)) (2^447) &&
  Nat.ble (chebSum pack p + chebSum pack n) (2 * CAP.slot pack.wN p 0) &&
  Nat.beq (Nat.land (k * u.pos + chebVal pack modulus mask n) mask)
    (Nat.land (k * u.neg + chebVal pack modulus mask p) mask)

set_option exponentiation.threshold 512 in
theorem matches_zero {u : F} {p n : ℕ} (h : check u p n = true) :
    MvPolynomial.C ((denominator / u.den : ℕ) : ℤ) * u.F = ch p - ch n := by
  simp only [check, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  have hk := Nat.eq_of_beq_eq_true h.2
  have hB := ((u.bound.mono le_rfl h.1.1.1.2).smul (denominator / u.den)).sub
    ((ch_bound p).sub (ch_bound n))
  refine sub_eq_zero.mp (kron_zero pack good.layout good.first good.order good.slots good.width
    hB h.1.1.2 ?_)
  rw [map_sub, map_sub, map_mul, ← u.exact_eval]
  simpa only [ev, MvPolynomial.eval_C] using residue _ _ _ p n hk

theorem check_nonneg {u : F} {p n : ℕ} (h : check u p n = true)
    {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    0 ≤ u.val x y z := by
  have he := congrArg (CAP.ThreePoint.evR x y z) (matches_zero h)
  rw [map_mul, map_sub, ch_eval, ch_eval, CAP.ThreePoint.evR_C, Int.cast_natCast] at he
  simp only [check, Bool.and_eq_true, Nat.ble_eq] at h
  have hsum := h.1.2
  have hn : 0 ≤ chOutV pack.wN x y z (pack.D+1) 0 p - chOutV pack.wN x y z (pack.D+1) 0 n := by
    rw [chebSum_eq, chebSum_eq] at hsum
    have h' : (dsT pack.wN (tet (pack.D+1)) p : ℝ) + dsT pack.wN (tet (pack.D+1)) n ≤
        2 * CAP.slot pack.wN p 0 := by exact_mod_cast hsum
    linarith only [h', chOutV_lower hx hy hz pack.wN pack.D p,
      chOutV_upper hx hy hz pack.wN (pack.D+1) n]
  have hk : 0 < denominator / u.den := Nat.pos_of_ne_zero fun heq => by
    have hv := Nat.eq_of_beq_eq_true h.1.1.1.1
    exact (by decide : (0:ℕ) ≠ denominator) (by simpa only [heq, zero_mul] using hv)
  exact div_nonneg (nonneg_of_mul_nonneg_right (he.symm ▸ hn) (Nat.cast_pos.mpr hk))
    (Nat.cast_nonneg _)

end T17.Isolated.TripleBox


