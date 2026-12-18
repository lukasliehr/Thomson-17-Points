import T17.RankUnsigned
import T17.RankQuery

/-!
# Integer acceptance without signed absolute values in the matrix loops
-/
noncomputable section
namespace T17.Rank.Fast
open CAP CAP.PSD Finset Labels Matrix
open scoped Matrix

def low (r : Packed) : Bool :=
  allV fun i =>
    let x := row r.B i
    Nat.ble (Nat.add (absolute r.B r.B i) (Nat.add r.h.toNat (dotN' x x))) (dotP' x x)

def high (r : Packed) : Bool :=
  allV fun i =>
    let x := row r.Y i
    let y := row r.B i
    Nat.ble (Nat.add (absolute r.Y r.B i) (dotP' x y))
      (Nat.add (Nat.mul r.h.toNat (slot 64 r.z i.val)) (dotN' x y))

def candidate (r : Packed) : Witness :=
  { r.witness with z := fun i => (slot 64 r.z i.val : ℤ) }

private theorem lower_aux (M : Raw) (h : ℤ) (i : Label)
    (hm : (∑ j, if j = i then 0 else |M i j|) + h ≤ M i i) :
    (∑ j, if j = i then 0 else |(M-h • (1 : Raw)) i j|) ≤ (M-h • (1 : Raw)) i i :=
  have hh : (∑ j, if j = i then 0 else |(M-h • (1 : Raw)) i j|) =
      ∑ j, if j = i then 0 else |M i j| := sum_congr rfl fun j _ =>
    if hj : j = i then by simp [hj]
    else by simp only [if_neg hj, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne (Ne.symm hj), smul_zero, sub_zero]
  by rw [hh,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,
    smul_eq_mul,mul_one]; exact le_sub_iff_add_le.mpr hm

private theorem upper_aux (M : Raw) (h : ℤ) (z : Label → ℤ) (i : Label)
    (hm : (∑ j, if j = i then 0 else |M i j|) + M i i ≤ h*z i) :
    (∑ j, if j = i then 0 else |(h • diagonal z-M) i j|) ≤ (h • diagonal z-M) i i :=
  have hh : (∑ j, if j = i then 0 else |(h • diagonal z-M) i j|) =
      ∑ j, if j = i then 0 else |M i j| := sum_congr rfl fun j _ =>
    if hj : j = i then by simp [hj]
    else by simp only [if_neg hj, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.diagonal_apply_ne _ (Ne.symm hj), smul_zero, zero_sub, abs_neg]
  by rw [hh,Matrix.sub_apply,Matrix.smul_apply,Matrix.diagonal_apply_eq,
    smul_eq_mul]; exact le_sub_iff_add_le.mpr hm


private theorem lo_int (a b c : ℕ) (d : ℤ) (hd : 0 < d)
    (h : Nat.ble (Nat.add a (Nat.add d.toNat c)) b = true) :
    (a : ℤ)+d ≤ (b:ℤ)-c := by
  have ht : a + (d.toNat+c) ≤ b := Nat.le_of_ble_eq_true h
  omega

private theorem hi_int (a b c k : ℕ) (d : ℤ) (hd : 0 < d)
    (h : Nat.ble (Nat.add a b) (Nat.add (Nat.mul d.toNat k) c) = true) :
    (a : ℤ) + ((b:ℤ)-c) ≤ d*k := by
  have ht : a + b ≤ d.toNat*k+c := Nat.le_of_ble_eq_true h
  have he : ((a+b:ℕ):ℤ) ≤ ((d.toNat*k+c:ℕ):ℤ) := by exact_mod_cast ht
  simp only [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hd.le] at he
  omega


theorem low_claim (M : Raw) (C X Y : Label → ℕ) (r : ℤ) (hp : 0 < r)
    (hl : ∀ i, Nat.ble (Nat.add (C i) (Nat.add r.toNat (Y i))) (X i) = true)
    (ha : ∀ i, (C i : ℤ) = ∑ j, if j = i then 0 else |M i j|)
    (hb : ∀ i, (X i : ℤ) - Y i = M i i) :
    dominant (M - r • (1 : Raw)) :=
  fun i => lower_aux M r i (by rw [← ha, ← hb]; exact lo_int _ _ _ r hp (hl i))

theorem high_claim (M : Raw) (C X Y Z : Label → ℕ) (r : ℤ) (hp : 0 < r)
    (hh : ∀ i, Nat.ble (Nat.add (C i) (X i)) (Nat.add (Nat.mul r.toNat (Z i)) (Y i)) = true)
    (ha : ∀ i, (C i : ℤ) = ∑ j, if j = i then 0 else |M i j|)
    (hb : ∀ i, (X i : ℤ) - Y i = M i i) :
    dominant (r • diagonal (fun i => (Z i:ℤ)) - M) :=
  fun i => upper_aux M r _ i (by rw [← ha, ← hb]; exact hi_int _ _ _ _ r hp (hh i))

end T17.Rank.Fast

