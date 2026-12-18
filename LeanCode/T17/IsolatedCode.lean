import T17.IsolatedInstance
import T17.InnerCode

/-! Packing the polynomial calculations over the chord variable.
The arithmetic uses the bounded-coefficient polynomial ring developed
for the interior comparison. -/
noncomputable section
namespace T17.Isolated.Check
open CAP.Wsos
open T17.Inner.K
open T17.Isolated.Raw

variable {P : Params}

def integer : ℤ → E P
  | .ofNat n => nat n
  | .negSucc n => minus (nat n.succ)

@[simp] theorem val_integer (n : ℤ) (x y z : ℝ) :
    (integer n : E P).val x y z = (n : ℝ) := by
  cases n <;> simp [integer, val_minus]

def fixed (n : ℕ) : E P := divide (dif n (2^44)) (2^40)

@[simp] theorem val_fixed (n : ℕ) (x y z : ℝ) :
    (fixed n : E P).val x y z = (signed n:ℝ) / 2^40 := by
  simp only [fixed, val_divide _ _ (by decide : 0 < 2^40),
    val_dif, signed, Nat.cast_pow, Nat.cast_ofNat, Int.cast_sub, Int.cast_natCast, Int.cast_pow,
    Int.cast_ofNat]

def normalizeP (i j : I) (t : E P) :=
  let x := cell i j
  divide (nat 2890000 * t - integer x.lo - integer x.hi) (x.hi - x.lo).toNat

theorem val_normalizeP (i j : I) (t : E P) (x y z : ℝ) :
    (normalizeP i j t).val x y z = normalized i j (t.val x y z) :=
  have h : 0 < (cell i j).hi - (cell i j).lo := widths i j
  have hw : 0 < ((cell i j).hi - (cell i j).lo).toNat := by omega
  by
    simp only [normalizeP, val_divide _ _ hw, val_sub, val_mul, val_nat, val_integer,
      normalized, Exterior.Box.lower, Exterior.Box.upper, Nat.cast_ofNat]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h.le, Int.cast_sub,
      ← div_div_div_cancel_right₀ (by norm_num : (1445000:ℝ) ≠ 0)]
    exact congrArg₂ (· / ·) (by ring) (by ring)

def ampP (i j : I) (m : Fin 5) (r : Fin 65) (t : E P) :=
  if i = j then (if m = 0 then fixed (g i r) else nat 0) else
    sum 5 fun d => fixed (CAP.slot 45 (ampRow i j m) (65*d + r.val)) * cheb (normalizeP i j t) d

theorem val_ampP (i j : I) (m : Fin 5) (r : Fin 65) (t : E P) (x y z : ℝ) :
    (ampP i j m r t).val x y z = narrow.amp i m r j (t.val x y z) := by
  by_cases e : i = j
  · simp [ampP, e, narrow, cert, apply_ite (fun a : E P => a.val x y z)]
  · simp only [ampP, if_neg e, val_sum, val_mul, val_fixed, val_cheb, val_normalizeP,
      narrow, cert, amplitude]

def shareP (i j k : I) (t : E P) :=
  sum 9 fun d => fixed (CAP.slot 45 (shareRow i j k) d) * cheb (normalizeP i j t) d

theorem val_shareP (i j : I) (k : I) (t : E P) (x y z : ℝ) :
    (shareP i j k t).val x y z = narrow.share i j k (t.val x y z) := by
  simp only [shareP, val_sum, val_mul, val_fixed, val_cheb, val_normalizeP]
  rfl

def polyS (i j k : I) (u v t : E P) : E P :=
  sigma 5 fun m =>
    (sigma 65 (fun r => ampP i j m r u * ampP i k m r v)) * circ u v t m

theorem val_polyS (i j k : I) (u v t : E P) (x y z : ℝ) :
    (polyS i j k u v t).val x y z =
      narrow.S i j k (u.val x y z) (v.val x y z) (t.val x y z) := by
  simp only [polyS, val_sigma, val_mul, val_ampP, val_circ, Finset.sum_mul]
  rfl

end T17.Isolated.Check


