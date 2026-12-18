import T17.RankSmall
import T17.RankUnsigned

/-! The full strict rank comparison in unsigned arithmetic. -/
noncomputable section
namespace T17.Rank.Fast.Bin
open CAP Finset

def debt (z : ℕ) (t : ℕ) :=
  Nat.add (Nat.mul 3 t) (addUp (fun i =>
    Nat.sub (Nat.mul (slot 64 z i) (slot 64 z i)) t) 17)

def diagonalN (Z : ℕ) :=
  addUp (fun i => slot 32 Z (Nat.mul 18 i)) 17

def positive (g Z : ℕ) :=
  Nat.shiftLeft (Nat.add (Nat.add 107881513663 (rows g Z)) (Nat.shiftLeft (diagonalN Z) 14)) 11

def negative (z t : ℕ) :=
  Nat.add (debt z t)
    (Nat.shiftLeft (Nat.add (Nat.mul 136 offset)
      (Nat.add (Nat.shiftLeft (Nat.mul 17 biasZ) 14) (Nat.shiftLeft 17 37))) 11)

theorem debt_eq (r : Packed) (ht : 0 ≤ r.threshold) :
    (debt r.z r.threshold.toNat : ℤ) = cost r := by
  simp only [debt, cost, Rank.total_eq, addUp_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Int.toNat_of_nonneg ht]
  refine congrArg (fun x => 3*r.threshold+x) (sum_congr rfl fun i _ => ?_)
  rw [sq, ← Nat.cast_mul]
  omega

theorem diagonal_eq {r : Packed} {Z : ℕ} (hZ : ∀ i j, raw r.Z i j = value Z i j) :
    Rank.total (fun i => raw r.Z i i) = (diagonalN Z:ℤ) - 17 * (biasZ:ℤ) := by
  simp only [Rank.total_eq, hZ, value, digit, diagonalN, addUp_eq, Nat.cast_sum,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Label, Fintype.card_fin, Nat.cast_ofNat]
  simp only [Nat.add_eq, Nat.mul_eq, show ∀ n : ℕ, 17*n+n = 18*n from fun n => by omega]

private theorem shift (a b : ℕ) : Nat.shiftLeft a b = a * 2^b := Nat.shiftLeft_eq a b

private theorem pos_aux (a b : ℕ) :
    ((Nat.shiftLeft (Nat.add (Nat.add 107881513663 a) (Nat.shiftLeft b 14)) 11 : ℕ) : ℤ) =
      (107881513663 + (a:ℤ) + 2^14*(b:ℤ))*2^11 := by
  simp only [shift, Nat.add_eq, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_pow]
  ring

theorem positive_eq (g Z : ℕ) :
    (positive g Z : ℤ) = (107881513663 + (rows g Z:ℤ) + 2^14*(diagonalN Z:ℤ))*2^11 :=
  pos_aux (rows g Z) (diagonalN Z)

private theorem neg_aux (a u v : ℕ) :
    ((Nat.add a (Nat.shiftLeft (Nat.add (Nat.mul 136 u)
      (Nat.add (Nat.shiftLeft (Nat.mul 17 v) 14) (Nat.shiftLeft 17 37))) 11) : ℕ) : ℤ) =
      (a:ℤ) + (136 * (u:ℤ) + 2^14*(17*(v:ℤ)) + 17*2^37)*2^11 := by
  simp only [shift, Nat.add_eq, Nat.mul_eq, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_pow]
  ring

theorem negative_eq (r : Packed) (ht : 0 ≤ r.threshold) :
    (negative r.z r.threshold.toNat : ℤ) =
      cost r + (136 * (offset:ℤ) + 2^14*(17*(biasZ:ℤ)) + 17*2^37)*2^11 :=
  (neg_aux (debt r.z r.threshold.toNat) offset biasZ).trans (by rw [debt_eq r ht])

theorem compare {r : Packed} {Z : ℕ} (hZ : ∀ i j, raw r.Z i j = value Z i j)
    (ht : 0 ≤ r.threshold)
    (h : Nat.blt (negative r.z r.threshold.toNat) (positive r.graph Z) = true) :
    0 < netPacked r Z :=
  have h₁ : (negative r.z r.threshold.toNat : ℤ) < positive r.graph Z :=
    by exact_mod_cast Nat.blt_eq.mp h
  by
    rw [negative_eq r ht, positive_eq] at h₁
    rw [netPacked, income, diagonal_eq hZ]
    linarith only [h₁]

end T17.Rank.Fast.Bin

