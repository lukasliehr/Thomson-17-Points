import T17.InnerInstance
import T17.InnerPack

/-! Common rational polynomial expressions for all the i180 checks.
The index sets are finite. All comparisons in the checker reduce to
natural number operations. -/

noncomputable section
namespace T17.Inner.K

open CAP.Wsos
open CAP.ThreePoint (evR QZ evR_X0 evR_X1 evR_X2)
open Raw

variable {P : Params}

def sigma (n : ℕ) [NeZero n] (f : Fin n → E P) : E P :=
  sum n (fun i => f (Fin.ofNat n i))

@[simp] theorem val_sigma (n : ℕ) [NeZero n] (f : Fin n → E P) (x y z : ℝ) :
    (sigma n f).val x y z = ∑ i, (f i).val x y z := by
  simp [sigma, Fin.ofNat, Nat.mod_eq_of_lt]

def dif (u v : ℕ) : E P := nat (u-v) - nat (v-u)

@[simp] theorem val_dif (u v : ℕ) (x y z : ℝ) : (dif u v : E P).val x y z =
    (u : ℝ) - v := by
  simp only [dif, val_sub, val_nat]
  exact CAP.Interval.cast_parts v u

def scaled (n : ℕ) : E P := divide (dif n (2^44)) (2^40)

@[simp] theorem val_scaled (n : ℕ) (x y z : ℝ) :
    (scaled n : E P).val x y z = (signed n:ℝ) / 2^40 := by
  simp only [scaled, val_divide _ _ (by decide : 0 < 2^40),
    val_dif, signed, Nat.cast_pow, Nat.cast_ofNat, Int.cast_sub, Int.cast_natCast, Int.cast_pow,
    Int.cast_ofNat]

def widthCheck (i j : I) : Bool :=
  (i == j || Nat.blt (atPair lower i j) (atPair upper i j)) &&
  Nat.beq (atPair lower i j) (atPair lower j i) && Nat.beq (atPair upper i j) (atPair upper j i)

theorem width_ok : Labels.allPairs widthCheck = true := by decide +kernel

theorem bounds (i j : I) :
    (i ≠ j → atPair lower i j < atPair upper i j) ∧ lo i j = lo j i ∧ hi i j = hi j i := by
  have h := Labels.allPairs_sound width_ok i j
  simp only [widthCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] at h
  exact ⟨fun hn => h.1.1.resolve_left hn,
    by rw [lo, lo, Nat.eq_of_beq_eq_true h.1.2],
    by rw [hi, hi, Nat.eq_of_beq_eq_true h.2]⟩

def normalize (i j : I) (t : E P) :=
  let l := atPair lower i j
  let u := atPair upper i j
  divide (nat (2*10^9) * (t + nat 1) - nat l - nat u) (u-l)

theorem val_normalize {i j : I} (hn : i ≠ j) (t : E P) (x y z : ℝ) :
    (normalize i j t).val x y z = normalized i j (t.val x y z) := by
  have hw := (bounds i j).1 hn
  simp only [normalize, val_divide _ _ (Nat.sub_pos_of_lt hw), val_sub, val_mul, val_nat,
    val_add, Nat.cast_sub hw.le, normalized, lo, hi, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [← div_div_div_cancel_right₀ (by norm_num : (10:ℝ)^9 ≠ 0)]
  exact congrArg₂ (· / ·) (by ring) (by ring)

def cheb (x : E P) : ℕ → E P
  | 0 => nat 1
  | 1 => x
  | n+2 => nat 2 * x * cheb x (n+1) - cheb x n

@[simp] theorem val_cheb (a : E P) (x y z : ℝ) : ∀ n, (cheb a n).val x y z = tV (a.val x y z) n
  | 0 => by simp [cheb, tV]
  | 1 => by simp [cheb, tV]
  | n+2 => by
    rw [cheb, tV]
    simp only [val_sub, val_mul, val_nat, Nat.cast_ofNat, val_cheb a x y z (n+1), val_cheb a x y z n]

def circ (u v t : E P) : ℕ → E P
  | 0 => nat 1
  | 1 => t - u*v
  | n+2 => nat 2 * (t-u*v) * circ u v t (n+1) -
      (nat 1-u*u) * (nat 1-v*v) * circ u v t n

@[simp] theorem val_circ (u v t : E P) (x y z : ℝ) :
    ∀ m, (circ u v t m).val x y z = Q m (u.val x y z) (v.val x y z) (t.val x y z)
  | 0 => by simp [circ, Q, QZ]
  | 1 => by simp [circ, Q, QZ]
  | n+2 => by
    rw [circ]
    simp only [val_sub, val_mul, val_nat, Nat.cast_ofNat, Nat.cast_one, val_circ u v t x y z (n+1),
      val_circ u v t x y z n]
    simp only [Q, QZ, map_sub, map_mul, map_one, map_ofNat, map_pow, evR_X0, evR_X1, evR_X2, pow_two]

def legPair (u : E P) : ℕ → E P × E P
  | 0 => (nat 0, nat 1)
  | n+1 => ((legPair u n).2, nat (2*n+1)*u*(legPair u n).2 - nat (n*n)*(legPair u n).1)

theorem val_legPair (u : E P) (x y z : ℝ) (m : ℕ) :
    ((legPair u m).1.val x y z, (legPair u m).2.val x y z) = qPair (u.val x y z) 1 m := by
  induction m with
  | zero => simp [legPair,qPair]
  | succ m ih =>
    rw [legPair, qPair, ← ih]
    simp only [val_sub, val_mul, val_nat, mul_one]

def leg (t : E P) (m : ℕ) := divide (legPair t m).2 (m.factorial)

@[simp] theorem val_leg (t : E P) (x y z : ℝ) (m : ℕ) :
    (leg t m).val x y z = Packed.leg m (t.val x y z) := by
  rw [leg, val_divide _ _ (Nat.factorial_pos _)]
  exact congrArg (fun w : ℝ × ℝ => w.2 / (m.factorial : ℝ)) (val_legPair t x y z m)

def amp (i j : I) (m : Fin 5) (r : Fin 64) (t : E P) :=
  if i = j then (if m = 0 then scaled (g i r) else nat 0) else
    sum 5 fun d => scaled (CAP.slot 45 (ampRow i j m) (64*d + r.val)) * cheb (normalize i j t) d

theorem val_amp (i j : I) (m : Fin 5) (r : Fin 64) (t : E P) (x y z : ℝ) :
    (amp i j m r t).val x y z = i180.amp i m r j (t.val x y z) := by
  by_cases e : i = j
  · simp [amp, e, i180, cert, apply_ite (fun a : E P => a.val x y z)]
  · simp only [amp, if_neg e, val_sum, val_mul, val_scaled, val_cheb, val_normalize e,
      i180, cert, amplitude]

def sh (i j k : I) (t : E P) :=
  sum 9 fun d => scaled (CAP.slot 45 (shareRow i j k) d) * cheb (normalize i j t) d

theorem val_sh {i j : I} (e : i ≠ j) (k : I) (t : E P) (x y z : ℝ) :
    (sh i j k t).val x y z = i180.share i j k (t.val x y z) := by
  simp only [sh, val_sum, val_mul, val_scaled, val_cheb, val_normalize e]
  rfl

def S (i j k : I) (u v t : E P) : E P :=
  sigma 5 fun m =>
    (sigma 64 (fun r => amp i j m r u * amp i k m r v)) * circ u v t m

theorem val_S (i j k : I) (u v t : E P) (x y z : ℝ) :
    (S i j k u v t).val x y z =
      i180.S i j k (u.val x y z) (v.val x y z) (t.val x y z) := by
  simp only [S, val_sigma, val_mul, val_amp, val_circ, Finset.sum_mul]
  rfl

end T17.Inner.K

