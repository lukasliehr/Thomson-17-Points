import T17.IsolatedThree
import T17.IsolatedRaw

/-! Exact aggregation of all 680 constants, 136 corrections,
17 rooted constants and 10 traces at scale 2^80. -/
noncomputable section
namespace T17.Isolated.Raw
open Finset CAP.Interval CAP.ThreePoint
open T17.Inner (pairs triples)
open T17.Exterior (Certificate)

def signed (n : ℕ) : ℤ := (n:ℤ) - 2^44

def Z : Packed.Factors 10 where
  rank := fun _ => 17
  row := fun k r i => signed (z k i r)

abbrev Amplitude := I → Fin 5 → Fin 65 → I → ℝ → ℝ
abbrev Share := I → I → I → ℝ → ℝ

def cert (A : Amplitude) (P : Share) : Certificate where
  count := 5
  rank := 65
  amp := fun i m r j u => if i = j then
    if m = 0 then (signed (g i r) : ℝ) / 2^40 else 0
    else A i m r j u
  z := Z
  zscale := 1 / 2^80
  zscale_pos := by positivity
  share := P
  c := fun i j k => ((c i j k : ℝ) - 2^91) / 2^80
  eps := fun i j => (eps i j : ℝ) / 2^80

theorem sq_signed (n : ℕ) : (sq n : ℝ) = ((signed n : ℝ))^2 := by
  rw [sq, Nat.cast_pow, Nat.cast_add, ← abs_cast_sub, sq_abs]
  norm_num [signed]

variable (A : Amplitude) (P : Share)

theorem sumZ_eq : (Packed.traceZ Z : ℝ) = (sumZ:ℝ) := by
  rw [← z_ok]
  simp only [Packed.traceZ, Packed.gram, Z, netZ, addUp_sum, Nat.cast_sum, sq_signed,
    Int.cast_sum, Int.cast_pow, ← pow_two]
  rfl

theorem constG_eq : (cert A P).C0 = (sumG:ℝ) / 2^80 := by
  rw [← g_ok]
  simp only [Certificate.C0, Certificate.S, cert, if_true, netG, addUp_sum, Nat.cast_sum, sq_signed]
  have hq : T17.Inner.Q 0 1 1 1 = 1 := by simp [T17.Inner.Q, QZ]
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  change (∑ m : Fin 5, ∑ r : Fin 65,
      ((if m = 0 then (signed (g i r) : ℝ) / 2^40 else 0) *
       (if m = 0 then (signed (g i r) : ℝ) / 2^40 else 0)) * T17.Inner.Q m 1 1 1) = _
  rw [sum_eq_single_of_mem (0 : Fin 5) (mem_univ _) (fun m _ hm => by simp [hm]), sum_div]
  exact sum_congr rfl fun _ _ => by
    simp only [if_true, Fin.val_zero, hq, mul_one, ← pow_two, div_pow, ← pow_mul]

theorem sumE_eq : pairs (cert A P).eps = (sumE:ℝ) / 2^80 := by
  rw [← e_ok]
  simp only [pairs, cert, netE, addUp_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
    Fin.lt_def, sum_div, ite_div, zero_div]

theorem sumC_eq : triples (cert A P).c = (sumC:ℝ) / 2^80 := by
  have h := congrArg (Nat.cast : ℕ → ℝ) c_ok
  have h' : (sumC:ℝ) = netC - (biasC:ℝ) := by
    rw [h, Nat.cast_add, add_sub_cancel_right]
  simp only [h', triples, cert, netC, biasC, addUp_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
    Nat.cast_pow, Nat.cast_ofNat, Fin.lt_def, ← sum_sub_distrib, sum_div]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    split <;> simp

theorem numeric :
    target ≤ triples (cert A P).c - (cert A P).C0 - (cert A P).Z0 - pairs (cert A P).eps := by
  rw [sumC_eq, constG_eq, sumE_eq]
  change target ≤ (sumC:ℝ) / 2^80 - (sumG:ℝ) / 2^80 -
    1 / 2^80 * (Packed.traceZ Z:ℝ) - (sumE:ℝ) / 2^80
  rw [sumZ_eq]
  norm_num [target, sumC, sumG, sumZ, sumE]

end T17.Isolated.Raw



