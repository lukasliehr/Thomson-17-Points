import T17.Basic
import T17.PackedRatio
import CAP.Wsos.RootedSum

/-! A06 for the degrees used in the labelled comparisons, and the A14 trace deduction. -/
namespace T17.Packed

open scoped BigOperators RealInnerProductSpace
open Finset CAP.Wsos

noncomputable section

abbrev Label := Fin 17

/-- Normalization of Lean4CAP's factorial-scaled zonal kernel. -/
def leg (k : ℕ) (t : ℝ) := qV t 1 k / k.factorial

theorem leg_one (k : ℕ) : leg k 1 = 1 :=
  let h : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
  let hq : qV (1 : ℝ) 1 k = k.factorial := by simpa using (qV_sq (1 : ℝ) k)
  by rw [leg, hq, div_self h]

theorem inner_xyz (x y : V) : ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem unit_xyz {x : V} (hx : ‖x‖ = 1) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  simpa only [inner_xyz, ← sq, hx, one_pow] using (real_inner_self_eq_norm_sq x)

variable {Y : Config}

theorem zonal_nonneg (hy : admissible Y) {k : ℕ} (hk : k ≤ 8) (a : Label → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * leg k ⟪Y i, Y j⟫ :=
  let hq : 0 ≤ ∑ i, ∑ j, a i * a j * qV ⟪Y i,Y j⟫ 1 k :=
    by simpa only [inner_xyz, unit_xyz (hy.2 _), one_mul] using
      qV_quad_nonneg k hk a (fun i => Y i 0) (fun i => Y i 1) (fun i => Y i 2)
  by simpa only [leg, mul_div_assoc, sum_div] using
    div_nonneg hq (Nat.cast_nonneg (α := ℝ) k.factorial)

def pairs {R : Type} [AddCommMonoid R] (f : Label → Label → R) : R :=
  ∑ i, ∑ j, if i < j then f i j else 0

theorem split_term (f : Label → Label → ℝ) (hs : ∀ i j, f i j = f j i) (i j : Label) :
    f i j = (if i = j then f i j else 0) + (if i < j then f i j else 0)
      + (if j < i then f j i else 0) :=
  (lt_trichotomy i j).elim
    (fun hij => by simp [hij, hij.ne, not_lt.mpr hij.le])
    (Or.rec (fun hij => by simp [hij]) fun hji =>
      by simp [hji, hji.ne', not_lt.mpr hji.le, hs i j])

theorem split_sum (f : Label → Label → ℝ) (hs : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = (∑ i, f i i) + 2 * pairs f :=
  calc
    _ = ∑ i, ∑ j, ((if i = j then f i j else 0) + (if i < j then f i j else 0)
      + (if j < i then f j i else 0)) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => split_term f hs i j
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, pairs, two_mul]
      rw [add_assoc, sum_comm (f := fun i j : Label => if j < i then f j i else 0)]

/-- Integer factors are the numerators of the factors in the paper,
whose common denominator is 2^15. The checker needs no rank restriction. -/
structure Factors (L : ℕ) where
  rank : Fin L → ℕ
  row : ∀ k, Fin (rank k) → Label → ℤ

variable {L : ℕ}

def gram (F : Factors L) (k : Fin L) (i j : Label) : ℤ :=
  ∑ r, F.row k r i * F.row k r j

def traceZ (F : Factors L) : ℤ := ∑ i, ∑ k, gram F k i i

def charge (F : Factors L) (Y : Config) (i j : Label) : ℝ :=
  ∑ k, (gram F k i j : ℝ) * leg (k.val + 1) ⟪Y i,Y j⟫

theorem charge_symm (F : Factors L) (Y : Config) (i j : Label) :
    charge F Y i j = charge F Y j i :=
  sum_congr rfl fun k _ => by simp [gram, mul_comm, real_inner_comm (Y i) (Y j)]

theorem charge_diag (F : Factors L) (hy : admissible Y) :
    ∑ i, charge F Y i i = (traceZ F : ℝ) := by
  simp [charge, traceZ, hy.2, leg_one]

theorem rotate_sum {α : Type} [Fintype α] (f : Label → Label → α → ℝ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k :=
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem gram_nonneg (F : Factors L) (hy : admissible Y) (hL : L ≤ 8) (k : Fin L) :
    0 ≤ ∑ i, ∑ j, (gram F k i j : ℝ) * leg (k.val + 1) ⟪Y i,Y j⟫ := by
  simp only [gram, Int.cast_sum, Int.cast_mul, sum_mul]
  rw [rotate_sum]
  exact sum_nonneg fun r _ => zonal_nonneg hy (k := k.val + 1) (by omega) (fun i => F.row k r i)

theorem charge_nonneg (F : Factors L) (hy : admissible Y) (hL : L ≤ 8) :
    0 ≤ ∑ i, ∑ j, charge F Y i j := by
  unfold charge
  rw [rotate_sum]
  exact sum_nonneg fun k _ => gram_nonneg F hy hL k

theorem trace_bound (F : Factors L) (hy : admissible Y) (hL : L ≤ 8) :
    0 ≤ (traceZ F : ℝ) + 2 * pairs (charge F Y) :=
  by simpa only [split_sum _ (charge_symm F Y), charge_diag F hy] using charge_nonneg F hy hL

def multipliers (F : Factors L) (i j : Label) : Option (Fin L) → ℤ
  | none => 2^30
  | some k => gram F k i j

def ratios (L : ℕ) (r : ℝ) : Option (Fin L) → ℝ
  | none => r⁻¹
  | some k => -2 * leg (k.val + 1) (1 - r ^ 2 / 2)

theorem chord_inner (hy : admissible Y) (i j : Label) :
    1 - ‖Y i - Y j‖ ^ 2 / 2 = ⟪Y i, Y j⟫ := by
  simp only [norm_sub_sq_real, hy.2]
  ring

theorem pair_value (F : Factors L) (hy : admissible Y) (i j : Label) :
    2^26 * (∑ k, (multipliers F i j k : ℝ) * ratios L ‖Y i - Y j‖ k) =
    2^56 * ‖Y i - Y j‖⁻¹ - 2^27 * charge F Y i j := by
  simp only [Fintype.sum_option, multipliers, ratios, chord_inner hy, charge,
    Int.cast_pow, Int.cast_ofNat]
  simp only [mul_left_comm _ (-2 : ℝ), ← mul_sum]
  ring

theorem pairs_le {N : Label → Label → ℤ} {f : Label → Label → ℝ}
    (hq : ∀ i j : Label, i < j → (N i j : ℝ) ≤ f i j) :
    ((pairs N : ℤ) : ℝ) ≤ pairs f := by
  simp only [pairs, Int.cast_sum, apply_ite (fun z : ℤ => (z : ℝ)), Int.cast_zero]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    if hij : i < j then by simpa [hij] using hq i j hij else by simp [hij]

theorem pairs_total (Y : Config) (F : Factors L) :
    pairs (fun i j => 2^56 * ‖Y i - Y j‖⁻¹ - 2^27 * charge F Y i j) =
      2^56 * energy Y - 2^27 * pairs (charge F Y) := by
  simp only [pairs, energy, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    if hij : i < j then by simp [hij] else by simp [hij]

def numerator (F : Factors L) (N : Label → Label → ℤ) : ℤ :=
  pairs N - 2^26 * traceZ F

theorem numerator_le (F : Factors L) (hy : admissible Y) (hL : L ≤ 8)
    {N : Label → Label → ℤ}
    (hq : ∀ i j : Label, i < j → (N i j : ℝ) ≤
       2^26 * ∑ k, (multipliers F i j k : ℝ) * ratios L ‖Y i - Y j‖ k) :
    (numerator F N : ℝ) ≤ 2^56 * energy Y :=
  let hs := pairs_le (fun i j hij => (hq i j hij).trans_eq (pair_value F hy i j))
  let hr := hs.trans_eq (pairs_total Y F)
  by
    simp only [numerator, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    linarith only [hr, trace_bound F hy hL]

theorem strict_cut {n : ℤ} (hn : 106050404829 * 2^56 < n * 10^9)
    (he : (n : ℝ) ≤ 2^56 * energy Y) : U < energy Y :=
  let hr : (106050404829 : ℝ) * 2^56 < (n : ℝ) * 10^9 := by exact_mod_cast hn
  by
    unfold U
    linarith only [hr, he]

/-- One exact energy leaf. The ratio data witness polynomial interpolation
on the actual chord for each pair. -/
theorem energy_leaf {F : Factors L} (hy : admissible Y) (hL : L ≤ 8)
    {N : Label → Label → ℤ}
    (hq : ∀ i j : Label, i < j → (N i j : ℝ) ≤
       2^26 * ∑ k, (multipliers F i j k : ℝ) * ratios L ‖Y i - Y j‖ k)
    (hn : 106050404829 * 2^56 < numerator F N * 10^9) :
    U < energy Y :=
  strict_cut hn (numerator_le F hy hL hq)

end
end T17.Packed
