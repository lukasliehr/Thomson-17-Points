import T17.ExteriorCode
import CAP.Wsos.Weights

/-! Integer sums of squares on a normalized triple box.
Allowed column slots are masked inside the Lean checker. -/
noncomputable section
namespace T17.Exterior.TripleBox

open T17.Inner.K CAP.Wsos

def pack : Params := ⟨448, 56, 66, 661, 10, 5, 0, 0, 0, 0, 0, 48, 384, 0, 0⟩

abbrev F := E pack

theorem good : Good pack :=
  ⟨layoutInj_10, by decide, by decide, by decide, by decide⟩

def X1 : F where
  pos := 1 <<< (pack.W*pack.k1)
  neg := 0
  den := 1
  mass := 1
  degree := 1
  F := MvPolynomial.X 1
  dpos := Nat.one_pos
  exact_eval := by simp only [ev_X1, Nat.one_shiftLeft, Nat.cast_zero, sub_zero, Nat.cast_pow, Nat.cast_ofNat]
  bound := Bd.X 1

def X2 : F where
  pos := 1 <<< (pack.W*pack.k2)
  neg := 0
  den := 1
  mass := 1
  degree := 1
  F := MvPolynomial.X 2
  dpos := Nat.one_pos
  exact_eval := by simp only [ev_X2, Nat.one_shiftLeft, Nat.cast_zero, sub_zero, Nat.cast_pow, Nat.cast_ofNat]
  bound := Bd.X 2

@[simp] theorem val_X1 (x y z : ℝ) : X1.val x y z = y := by simp [E.val, X1]
@[simp] theorem val_X2 (x y z : ℝ) : X2.val x y z = z := by simp [E.val, X2]

def mon (d : ℕ) : ℕ :=
  nth (monoGo pack.W (Nat.mul pack.W pack.k1) (Nat.mul pack.W pack.k2)
    (Nat.succ pack.d) 1 1 1) d

structure Block where
  rank : ℕ
  col : ℕ → ℕ

/-- All column slots are masked by the checker, so no shape or sign
hypothesis on the proposed block remains. -/
theorem sq_spec (d : ℕ) (hd : d ≤ 5) (b : Block) :
    ∃ f : Poly,
      Bd f (b.rank * ((nmon d * 2^47) * (nmon d * 2^47))) (d+d) ∧
      ((sqSum (CAP.mask 48 * mon d) (2^47 * mon d) b.col b.rank : ℕ) : ℤ) = ev pack f ∧
      ∀ ρ : Poly →+* ℝ, 0 ≤ ρ f := by
  have hm : mon d = monoN pack d := nth_monos pack (by change d < 5+1; omega)
  rw [hm]
  exact sqSum_exists pack good.layout good.first good.order good.slots (by decide)
    (by decide) (by change d ≤ 10; omega) b.col b.rank

def squares (d : ℕ) (hd : d ≤ 5) (b : Block) : F where
  pos := sqSum (CAP.mask 48 * mon d) (2^47 * mon d) b.col b.rank
  neg := 0
  den := 2^84
  mass := b.rank * ((nmon d * 2^47) * (nmon d * 2^47))
  degree := d+d
  F := (sq_spec d hd b).choose
  dpos := by decide
  exact_eval := by
    rw [Nat.cast_zero, sub_zero]
    exact (sq_spec d hd b).choose_spec.2.1
  bound := (sq_spec d hd b).choose_spec.1

theorem sq_nonneg (d : ℕ) (hd : d ≤ 5) (b : Block) (x y z : ℝ) :
    0 ≤ (squares d hd b).val x y z :=
  div_nonneg ((sq_spec d hd b).choose_spec.2.2 (CAP.ThreePoint.evR x y z).toRingHom)
    (Nat.cast_nonneg _)

def denominator : ℕ := 2890000^10 * 2^120 * 10^9
def modulus : ℕ := Nat.shiftLeft 1 (Nat.mul pack.W pack.slots)
def mask : ℕ := Nat.sub modulus 1

def ch (n : ℕ) : Poly :=
  chOutV pack.wN (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (pack.D+1) 0 n

def check (u : F) (p n : ℕ) : Bool :=
  let k := denominator / u.den
  Nat.beq (k * u.den) denominator &&
  Nat.ble u.degree pack.D &&
  Nat.blt (k * u.mass + (chebSum pack p * 3^10 + chebSum pack n * 3^10)) (2^447) &&
  Nat.ble (chebSum pack p + chebSum pack n) (2 * CAP.slot pack.wN p 0) &&
  Nat.beq (Nat.land (k * u.pos + chebVal pack modulus mask n) mask)
    (Nat.land (k * u.neg + chebVal pack modulus mask p) mask)

theorem ch_bound (n : ℕ) : Bd (ch n) (chebSum pack n * 3^10) pack.D := by
  rw [chebSum_eq]
  exact chOutV_bd _ _ _ _ _ (by decide)

theorem ch_eval (n : ℕ) (x y z : ℝ) :
    CAP.ThreePoint.evR x y z (ch n) = chOutV pack.wN x y z (pack.D+1) 0 n := by
  unfold ch
  have h := map_chOutV (CAP.ThreePoint.evR x y z).toRingHom pack.wN
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (pack.D+1) 0 n
  exact h.trans (by
    simp only [show ∀ t, (CAP.ThreePoint.evR x y z).toRingHom t = CAP.ThreePoint.evR x y z t from
      fun _ => rfl, CAP.ThreePoint.evR_X0, CAP.ThreePoint.evR_X1, CAP.ThreePoint.evR_X2])

theorem residue (k a b p n : ℕ)
    (hk : Nat.land (k*a + chebVal pack modulus mask n) mask =
      Nat.land (k*b + chebVal pack modulus mask p) mask) :
    (k : ℤ) * ((a:ℤ) - b) - (ev pack (ch p) - ev pack (ch n)) ≡ 0 [ZMOD (2:ℤ)^Mb pack] := by
  have hM : CAP.Wsos.Mod pack modulus mask := mod_of pack
  have ha := ((Rep.natCast (P:=pack) (k*a)).add (chebVal_rep hM n)).land hM
  have hb := ((Rep.natCast (P:=pack) (k*b)).add (chebVal_rep hM p)).land hM
  have ho : ev pack (MvPolynomial.C ((k*a : ℕ):ℤ) + ch n) ≡
      ev pack (MvPolynomial.C ((k*b : ℕ):ℤ) + ch p) [ZMOD (2:ℤ)^Mb pack] :=
    (Int.ModEq.symm ha).trans (show Rep pack (Nat.land (k*a + chebVal pack modulus mask n) mask)
      (MvPolynomial.C ((k*b : ℕ):ℤ) + ch p) from by rw [hk]; exact hb)
  simp only [map_add, show ∀ c, ev pack (MvPolynomial.C c) = c from fun _ =>
    MvPolynomial.eval_C _, Nat.cast_mul] at ho
  convert! ho.sub (Int.ModEq.refl ((k:ℤ)*b + ev pack (ch p))) using 1 <;> ring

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

end T17.Exterior.TripleBox


