import T17.ExteriorInstance
import T17.InnerCode

/-! Packing the polynomial calculations over the chord variable.
The arithmetic uses the bounded-coefficient polynomial ring developed
for the interior comparison. -/
noncomputable section
namespace T17.Exterior.Check
open CAP.Wsos
open T17.Inner.K
open T17.Exterior.Raw

variable {P : Params}

def integer : ℤ → E P
  | .ofNat n => nat n
  | .negSucc n => minus (nat n.succ)

@[simp] theorem val_integer (n : ℤ) (x y z : ℝ) :
    (integer n : E P).val x y z = (n : ℝ) := by
  cases n <;> simp [integer, val_minus]

def fixed (n : ℕ) : E P := divide (dif n (2^44)) (2^42)

@[simp] theorem val_fixed (n : ℕ) (x y z : ℝ) :
    (fixed n : E P).val x y z = (signed n:ℝ) / 2^42 := by
  simp only [fixed, val_divide _ _ (by decide : 0 < 2^42),
    val_dif, signed, Nat.cast_pow, Nat.cast_ofNat, Int.cast_sub, Int.cast_natCast, Int.cast_pow,
    Int.cast_ofNat]

def normalizeP (i j : I) (t : E P) :=
  let x := cell i j
  divide (nat 2890000 * t - integer x.lo - integer x.hi) (x.hi - x.lo).toNat

theorem widths : ∀ q : Fin 14, 0 < (box q).hi - (box q).lo := by decide +kernel

theorem val_normalizeP (i j : I) (t : E P) (x y z : ℝ) :
    (normalizeP i j t).val x y z = normalized i j (t.val x y z) :=
  have h : 0 < (cell i j).hi - (cell i j).lo := widths _
  have hw : 0 < ((cell i j).hi - (cell i j).lo).toNat := by omega
  by
    simp only [normalizeP, val_divide _ _ hw, val_sub, val_mul, val_nat, val_integer,
      normalized, Box.lower, Box.upper, Nat.cast_ofNat]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h.le, Int.cast_sub,
      ← div_div_div_cancel_right₀ (by norm_num : (1445000:ℝ) ≠ 0)]
    exact congrArg₂ (· / ·) (by ring) (by ring)

def ampP (i j : I) (m : Fin 6) (r : Fin 81) (t : E P) :=
  if i = j then (if m = 0 then fixed (g i r) else nat 0) else
    sum 6 fun d => fixed (CAP.slot 45 (ampRow i j m) (81*d + r.val)) * cheb (normalizeP i j t) d

theorem val_ampP (i j : I) (m : Fin 6) (r : Fin 81) (t : E P) (x y z : ℝ) :
    (ampP i j m r t).val x y z = aim.amp i m r j (t.val x y z) := by
  by_cases e : i = j
  · simp [ampP, e, aim, cert, apply_ite (fun a : E P => a.val x y z)]
  · simp only [ampP, if_neg e, val_sum, val_mul, val_fixed, val_cheb, val_normalizeP,
      aim, cert, amplitude]

def shareP (i j k : I) (t : E P) :=
  sum 11 fun d => fixed (CAP.slot 45 (shareRow i j k) d) * cheb (normalizeP i j t) d

theorem val_shareP (i j : I) (k : I) (t : E P) (x y z : ℝ) :
    (shareP i j k t).val x y z = aim.share i j k (t.val x y z) := by
  simp only [shareP, val_sum, val_mul, val_fixed, val_cheb, val_normalizeP]
  rfl

def polyS (i j k : I) (u v t : E P) : E P :=
  sigma 6 fun m =>
    (sigma 81 (fun r => ampP i j m r u * ampP i k m r v)) * circ u v t m

theorem val_polyS (i j k : I) (u v t : E P) (x y z : ℝ) :
    (polyS i j k u v t).val x y z =
      aim.S i j k (u.val x y z) (v.val x y z) (t.val x y z) := by
  simp only [polyS, val_sigma, val_mul, val_ampP, val_circ, Finset.sum_mul]
  rfl

private theorem fit_den (q : Fin 14) (b : Bool) (m : Mode) :
    0 < (fit q b m).den :=
  have h := fits_verified q b m
  by
    simp only [Witness.check, Fit.good, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1

def radialP (i j : I) (b : Bool) (m : Mode) (u : E P) :=
  let a := fit (orbit i j) b m
  divide (sum 11 fun n => integer (a.coeff n) * power (nat 2 - nat 2 * u) n) a.den

theorem val_radialP (i j : I) (b : Bool) (m : Mode) (u : E P) (x y z : ℝ) :
    (radialP i j b m u).val x y z = radial i j b m (u.val x y z) := by
  simp only [radialP, val_divide _ _ (fit_den _ _ _), val_sum, val_integer, val_mul,
    val_power, val_sub, val_nat, Nat.cast_ofNat, radial]
  rw [← Fin.sum_univ_eq_sum_range]

def multP (i j : I) (b : Bool) (s : E P) :=
  divide (integer (wt i j b)) (2^52) *
    (if b then s - divide (integer (cell i j).cen) (10^9) else nat 1)

theorem val_multP (i j : I) (b : Bool) (s : E P) (x y z : ℝ) :
    (multP i j b s).val x y z = multiplier i j b (s.val x y z) := by
  simp only [multP, multiplier, Box.center, val_mul, apply_ite (fun a : E P => a.val x y z),
    val_divide _ _ (by decide : 0 < 2^52), val_divide _ _ (by decide : 0 < 10^9),
    val_integer, val_sub, val_nat, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

def diagP (i j : I) (u : E P) :=
  multP i j false u * radialP i j false .d u +
  multP i j true u * radialP i j true .d u

def extraP (i j : I) (u : E P) :=
  let x := cell i j
  let q := divide (integer x.old) (2^40)
  let t := divide (integer x.cen) (10^9)
  let b := divide (nat x.charge) (2^52)
  (diagP i j u + diagP j i u) - (divide (power (u-q) 2) 10000 + b * power (u-t) 2)

theorem val_extraP (i j : I) (u : E P) (x y z : ℝ) :
    (extraP i j u).val x y z = pairAt i j (u.val x y z) := by
  simp only [extraP, diagP, pairAt, diagonalAt, val_sub, val_add, val_mul,
    val_divide _ _ (by decide : 0 < 2^40), val_divide _ _ (by decide : 0 < 10^9),
    val_divide _ _ (by decide : 0 < 2^52), val_divide _ _ (by decide : 0 < 10000),
    val_nat, val_integer, val_power, val_multP, val_radialP, Nat.cast_pow, Nat.cast_ofNat,
    Box.base, Box.center, Box.penalty]

def mixP (i k j : I) (u s v : E P) :=
  multP i j false s * ((v-s) * radialP i k false .p u +
    divide s 2 * radialP i k false .f u) +
  multP i j true s * ((v-s) * radialP i k true .p u +
    divide s 2 * radialP i k true .f u)

theorem val_mixP (i k j : I) (u s v : E P) (x y z : ℝ) :
    (mixP i k j u s v).val x y z = mixAt i k j (u.val x y z) (s.val x y z) (v.val x y z) := by
  simp only [mixP, mixAt, val_add, val_mul, val_divide _ _ (by decide : 0 < 2),
    val_sub, val_multP, val_radialP, Nat.cast_ofNat]


end T17.Exterior.Check
