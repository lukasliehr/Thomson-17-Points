import T17.ValenceTrace
import T17.ValenceSort
import T17.ValenceData

/-! The oriented pair shares sum correctly for each fixed pair. The
exceptions at the pole use the padded class sizes 3,13 or 7,9. -/
noncomputable section
namespace T17.Valence.Data
open Finset T17.Inner

def useCount (d : ℕ) (j : I) : ℕ :=
  Raw.addUp 17 fun k =>
    if 0 ≠ k ∧ j.val ≠ k then
      if kind d (Labels.vertex k) = 0 then 1 else 0
    else 0

def balanced (d : ℕ) := Labels.allV fun j => j == 0 ||
  Nat.beq (useCount d j + if kind d j = 0 then 1 else 0) d

theorem low_balance : balanced 3 = true := by decide +kernel
theorem high_balance : balanced 7 = true := by decide +kernel

variable (D : Data) (Y : Config)
theorem picked {j : I} (hb : balanced D.d = true) (hj : j ≠ 0) :
    (∑ k : I, if (0:I) ≠ k ∧ j ≠ k then (if D.classes k = 0 then (1:ℝ) else 0) else 0) +
      (if D.classes j = 0 then 1 else 0) = D.d := by
  have h := Labels.allV_sound hb j
  simp only [Bool.or_eq_true, beq_iff_eq, hj, false_or] at h
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.eq_of_beq_eq_true h)
  simpa only [useCount, Raw.addUp_sum, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_ite,
    Nat.cast_sum, Labels.vertex, Nat.mod_eq_of_lt (Fin.isLt _), classes, ne_eq,
    ← Fin.val_inj, Fin.val_zero] using! he

theorem fifteen {i j : I} (hne : i ≠ j) (z : ℝ) :
    (∑ k : I, if i ≠ k ∧ j ≠ k then z else 0) = 15*z := by
  have h := Rank.incidence 0 hne (fun _ => z)
  exact h.trans (by ring)

theorem balanced_coeff (hb : balanced D.d = true) {j : I} (hj : j ≠ 0) :
    (∑ k : I, if 0 ≠ k ∧ j ≠ k then D.coeff (D.classes j) (D.classes k) else 0) = 0 := by
  have h := D.picked hb hj
  simp only [coeff]
  have he (k : I) : (if 0 ≠ k ∧ j ≠ k then (if D.classes k = 0 then (15:ℝ) else 0) -
      (D.d - (if D.classes j = 0 then (1:ℝ) else 0)) else 0) =
      15 * (if 0 ≠ k ∧ j ≠ k then if D.classes k = 0 then (1:ℝ) else 0 else 0) -
      (if 0 ≠ k ∧ j ≠ k then D.d - (if D.classes j = 0 then (1:ℝ) else 0) else 0) :=
    by split_ifs <;> simp
  simp only [he, sum_sub_distrib, ← mul_sum, fifteen hj.symm]
  linarith only [h]

theorem split_sum (p : I → Prop) [DecidablePred p] (a : ℝ) (f : I → ℝ) :
    (∑ k, if p k then a - f k else 0) = (∑ k, if p k then a else 0) - (∑ k, if p k then f k else 0) := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by split <;> simp

theorem from_pole (hb : balanced D.d = true) {j : I} (hj : j ≠ 0) :
    shareSum (D.distributed Y) 0 j = D.base Y 0 j - D.zpair Y 0 j := by
  have hp := D.balanced_coeff hb hj
  have h0 : D.classes 0 = 2 := kind_zero D.d
  simp only [shareSum, distributed, share, h0, if_true, base, zpair]
  have ht (p : Prop) [Decidable p] (x : ℝ) :
      (if p then x/15 else 0) = (if p then x else 0) / 15 := by split <;> simp
  have hm (p : Prop) [Decidable p] (x y : ℝ) :
      (if p then x*y else 0) = (if p then x else 0)*y := by split <;> simp
  simp only [ht, ← sum_div, split_sum, hm, ← sum_mul, fifteen hj.symm, hp]
  ring

theorem among (a b : ℝ) {i j : I} (h : i ≠ j) (h₁ : i ≠ 0) (h₂ : j ≠ 0) :
    (∑ k : I, if i ≠ k ∧ j ≠ k then if k = 0 then a else b else 0) = a + 14*b := by
  have he (k : I) : (if i ≠ k ∧ j ≠ k then if k = 0 then a else b else 0) =
      (if i ≠ k ∧ j ≠ k then b else 0) + if k=0 then a-b else 0 := by
    by_cases e : k = 0 <;> simp [e,h₁,h₂]
  simp only [he, sum_add_distrib, fifteen h, sum_ite_eq', mem_univ, if_true]
  ring

theorem others {i j : I} (h : i < j) (hi : i ≠ 0) :
    shareSum (D.distributed Y) i j = D.base Y i j - D.zpair Y i j := by
  have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
  have hk (k : I) : D.classes k = 2 ↔ k = 0 :=
    if h : k = 0 then by simp [h,classes,kind_zero] else iff_of_false (kind_ne D.d h) h
  simp only [shareSum, distributed, share, hk, if_neg hi, among _ _ h.ne hi hj, base, zpair]
  ring

def income : ℕ :=
  Raw.addUp 17 fun i => Raw.addUp 17 fun j => Raw.addUp 17 fun k =>
    if i < j ∧ j < k then
      D.c (cas (D.classes (Labels.vertex i)) (D.classes (Labels.vertex j)) (D.classes (Labels.vertex k)))
    else 0

theorem income_eq : triples D.bound = (D.income:ℝ)/2^48 := by
  simp only [triples, income, Raw.addUp_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
    Fin.lt_def, sum_div, ite_div, zero_div, bound, constant, Labels.vertex]
  simp only [Nat.mod_eq_of_lt (Fin.isLt _)]

end T17.Valence.Data

