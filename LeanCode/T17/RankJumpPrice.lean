import T17.RankStripe
import T17.RankJumpData

/-! Check only the selected price intervals, with no search at verification
time. Each selected number is a lower bound even for malformed proposals. -/
noncomputable section
namespace T17.Rank.Fast.Jump
open CAP Labels Finset

def item (g Z w i j : ℕ) :=
  frcN (typeOf g (vertex i) (vertex j)) fun t =>
  frcN (Nat.add (Nat.mul 17 i) j) fun n =>
  frcN (slot 144 (select t) (slot 9 w n)) fun m =>
    value (slot 32 Z n) m

def income (g Z w : ℕ) := addUp (fun j => addUp (fun i => item g Z w i j) j) 17

variable {g Z w : ℕ}

theorem force3 (x y : ℕ) (d : ℕ → ℕ → ℕ) (f : ℕ → ℕ → ℕ) :
    (frcN x fun t => frcN y fun n => frcN (d t n) (f n)) = f y (d x y) := rfl

theorem item_eq (g Z w i j : ℕ) :
    item g Z w i j = value (slot 32 Z (17*i+j))
      (slot 144 (select (typeOf g (vertex i) (vertex j))) (slot 9 w (17*i+j))) :=
  force3 (typeOf g (vertex i) (vertex j)) (17*i+j) (fun t n => slot 144 (select t) (slot 9 w n))
    (fun n => value (slot 32 Z n))

theorem item_le {i j : Label} (h : pairType g i j < 70) :
    item g Z w i.val j.val ≤ Bin.price g Z i j :=
  have hm : typeOf g i j < 70 := (typeOf_eq _ _ _).trans_lt h
  have h1 : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have h2 : vertex j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have ht := lower (s := Bin.digit Z i j) (all_valid hm) (slot 9 w (17*i.val+j.val))
  by
    rw [item_eq,h1,h2]
    exact ht

private theorem restrict (f : Label → ℕ) (j : Label) :
    (∑ k : Fin j.val, f (Fin.castLE j.isLt.le k)) =
      ∑ i : Label, if i < j then f i else 0 := by
  rw [← sum_filter]
  exact sum_bij (fun i _ => Fin.castLE j.isLt.le i)
    (fun i _ => mem_filter.mpr ⟨mem_univ _, i.isLt⟩)
    (fun i _ k _ h => Fin.ext (congrArg (fun a : Fin 17 => a.val) h))
    (fun i hi => ⟨⟨i.val, (mem_filter.mp hi).2⟩,mem_univ _,rfl⟩)
    (fun _ _ => rfl)

private theorem summation (f : ℕ → ℕ → ℕ) (p b : Label → Label → ℕ)
    (h : ∀ i j : Label, i < j → f i j ≤ p i j)
    (e : ∀ i j, b i j = if i < j then p i j else 0) :
    addUp (fun j => addUp (fun i => f i j) j) 17 ≤
    addUp (fun i => addUp (fun j => b (vertex i) (vertex j)) 17) 17 := by
  simp only [addUp_eq,vertex,Nat.mod_eq_of_lt (Fin.isLt _)]
  rw [sum_comm (f := b)]
  exact sum_le_sum fun j _ => by
    simp only [e, ← restrict (fun i => p i j) j]
    exact sum_le_sum fun i _ => h (Fin.castLE j.isLt.le i) j i.isLt

theorem income_le (h : ∀ i j : Label, i < j → pairType g i j < 70) :
    income g Z w ≤ Bin.rows g Z :=
  summation (item g Z w) (Bin.price g Z) (Bin.contribution g Z)
    (fun i j e => item_le (w := w) (Z := Z) (h i j e)) (fun i j => by
      unfold Bin.contribution
      by_cases e : i < j
      · rw [if_pos e, Nat.blt_eq.mpr (show i.val < j.val from e)]
      · rw [if_neg e, show Nat.blt i.val j.val = false from
          Bool.eq_false_iff.mpr (fun a => e (Nat.blt_eq.mp a))])

def positive (g Z w : ℕ) :=
  Nat.shiftLeft (Nat.add (Nat.add 107881513663 (income g Z w))
    (Nat.shiftLeft (Bin.diagonalN Z) 14)) 11

theorem positive_le (h : ∀ i j : Label, i < j → pairType g i j < 70) :
    positive g Z w ≤ Bin.positive g Z :=
  have hp := income_le (Z := Z) (w := w) h
  by
    change ((107881513663 + income g Z w + (Bin.diagonalN Z <<< 14)) <<< 11) ≤
      ((107881513663 + Bin.rows g Z + (Bin.diagonalN Z <<< 14)) <<< 11)
    simp only [Nat.shiftLeft_eq]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_left hp _) _)

end T17.Rank.Fast.Jump

