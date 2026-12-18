import T17.RankBinTrees
import T17.RankUnsigned

/-!
# Aggregate all 136 upper-triangular supports and the diagonal
A single natural sum handles both the off-diagonal query revenues and the
17 entries of the trace. The row index is first in the 32-bit matrix.
-/
noncomputable section
namespace T17.Rank.Fast.Bin
open CAP Labels Finset Matrix
open T17.Packed (pairs split_sum)

def digit (z : ℕ) (i j : Label) : ℕ :=
  slot 32 z (Nat.add (Nat.mul 17 i.val) j.val)

def value (z : ℕ) (i j : Label) : ℤ := (digit z i j:ℤ) - biasZ

def price (g z : ℕ) (i j : Label) : ℕ :=
  eval (digit z i j) (select (typeOf g i j))

def contribution (g z : ℕ) (i j : Label) :=
  Bool.rec (motive := fun _ => ℕ) 0 (price g z i j) (Nat.blt i.val j.val)

def rows (g z : ℕ) :=
  addUp (fun i => addUp (fun j => contribution g z (vertex i) (vertex j)) 17) 17

def income (g z : ℕ) := (rows g z : ℤ) - 136*(offset:ℤ)

theorem price_eq {g z : ℕ} {i j : Label} (hv : pairType g i j < 70) :
    (price g z i j:ℤ)-offset =
      (Curve.tree (pairType g i j)).query (value z i j) :=
  have h : digit z i j < 2^32 := slot_lt 32 _ _
  by
    rw [price,typeOf_eq]
    exact eval_eq h (select_valid hv)

theorem rows_eq (g z : ℕ) : (rows g z : ℤ) = pairs (fun i j => (price g z i j:ℤ)) := by
  simp only [rows,addUp_eq,Nat.cast_sum,pairs]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [contribution,vertex,Nat.mod_eq_of_lt (Fin.isLt _)]
  by_cases e : i < j
  · rw [if_pos e, Nat.blt_eq.mpr (show i.val < j.val from e)]
  · rw [if_neg e, show Nat.blt i.val j.val = false from
      Bool.eq_false_iff.mpr (fun h => e (Nat.blt_eq.mp h))]
    rfl

private theorem constant (w : ℤ) : pairs (fun _ _ => w) = 136*w :=
  have ht := split_sum (fun _ _ => (w:ℝ)) (fun _ _ => rfl)
  have hr : pairs (fun _ _ => (w:ℝ)) = 136*w := by
    norm_num [T17.Packed.Label] at ht
    linarith only [ht]
  by
    apply Int.cast_injective (α := ℝ)
    simp only [pairs, Int.cast_sum, apply_ite (fun z : ℤ => (z : ℝ)),
      Int.cast_zero, Int.cast_mul, Int.cast_ofNat]
    exact hr

theorem income_eq {g z : ℕ} {Z : Raw} (hZ : ∀ i j, Z i j = value z i j)
    (hv : ∀ i j, i < j → pairType g i j < 70) :
    income g z = pairs (fun i j => (Curve.tree (pairType g i j)).query (Z i j)) := by
  rw [income, rows_eq, ← constant]
  simp only [pairs, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    if h : i < j then by simpa only [if_pos h, hZ] using! price_eq (z := z) (hv i j h)
    else by simp [h]

end T17.Rank.Fast.Bin

