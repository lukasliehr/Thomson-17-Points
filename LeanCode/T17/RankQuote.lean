import T17.RankProductFast

/-!
# Two unsigned sums for the integer support terms
The input is biased. For each node, sums and products are taken on
nonnegative parts and compared with a single final subtraction.
-/
noncomputable section
namespace T17.Rank.Fast
open CAP CAP.PSD Curve Labels Finset

abbrev Tuple := ℕ × ℕ

def signed (v : Tuple) : ℤ := (v.1:ℤ) - v.2

def scoreN (p : Node) (s : ℕ) : Tuple :=
  let u := p.k.toNat
  let v := (-p.k).toNat
  (Nat.add p.q.toNat (Nat.mul 32 (Nat.add (Nat.mul s u) (Nat.mul bias v))),
   Nat.add (-p.q).toNat (Nat.mul 32 (Nat.add (Nat.mul s v) (Nat.mul bias u))))

theorem scoreN_eq (p : Node) (s : ℕ) : signed (scoreN p s) = score p ((s:ℤ)-bias) := by
  simp only [scoreN, signed, score, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination Int.toNat_sub_toNat_neg p.q +
    32 * ((s:ℤ)-bias) * Int.toNat_sub_toNat_neg p.k

def quoteN (s : ℕ) : Hull → Tuple :=
  Hull.rec (motive := fun _ => Tuple)
    (fun p => scoreN p s)
    (fun k _ _ l r => Bool.rec (motive := fun _ => Tuple)
      r l (Nat.ble (k + (bias:ℤ)).toNat s))

theorem quoteN_eq (s : ℕ) (t : Hull) :
    signed (quoteN s t) = fastQuery s t := by
  induction t with
  | tip a => exact scoreN_eq a s
  | fork k l r ih il =>
    have he : quoteN s (.fork k l r) =
        Bool.rec (motive := fun _ => Tuple) (quoteN s r) (quoteN s l)
          (Nat.ble (k + (bias:ℤ)).toNat s) := rfl
    have hf : fastQuery s (.fork k l r) =
        Bool.rec (motive := fun _ => ℤ) (fastQuery s r) (fastQuery s l)
          (Nat.ble (k + (bias:ℤ)).toNat s) := rfl
    rw [he,hf]
    cases Nat.ble (k + (bias:ℤ)).toNat s <;> assumption

def plusN (v w : Tuple) : Tuple := (Nat.add v.1 w.1, Nat.add v.2 w.2)

theorem plusN_eq (v w : Tuple) : signed (plusN v w) = signed v + signed w := by
  simp only [signed,plusN,Nat.add_eq,Nat.cast_add]
  ring

def sumN (f : ℕ → Tuple) : ℕ → Tuple :=
  Nat.rec (motive := fun _ => Tuple) (0,0) (fun i s => plusN s (f i))

theorem sumN_eq (f : ℕ → Tuple) (n : ℕ) :
    signed (sumN f n) = ∑ i : Fin n, signed (f i) := by
  induction n with
  | zero => simp [sumN,signed]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, show sumN f (n+1) = plusN (sumN f n) (f n) from rfl, plusN_eq,ih]
    rfl

def allN (f : Label → Tuple) := sumN (fun i => f (vertex i)) 17

theorem allN_eq (f : Label → Tuple) :
    signed (allN f) = ∑ i, signed (f i) := by
  simp [allN,sumN_eq,vertex,Nat.mod_eq_of_lt (Fin.isLt _)]

def termN (q Z : ℕ) (i j : Label) : Tuple :=
  Bool.rec (motive := fun _ => Tuple) (0,0)
    (quoteN (slot width (row Z i) j.val) (tree (typeOf q i j))) (Nat.blt i.val j.val)

theorem termN_eq (q Z : ℕ) (i j : Label) :
    signed (termN q Z i j) = if i < j then query q Z i j else 0 := by
  unfold termN
  by_cases h : i < j
  · rw [if_pos h, Nat.blt_eq.mpr (show i.val < j.val from h)]
    exact quoteN_eq _ _
  · rw [if_neg h, show Nat.blt i.val j.val = false from
      Bool.eq_false_iff.mpr (fun e => h (Nat.blt_eq.mp e))]
    rfl

end T17.Rank.Fast

