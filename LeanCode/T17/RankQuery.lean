import T17.RankMask

/-!
# Path-only evaluation of the shared integer support trees
Each branch compares biased natural numbers. A negative shifted cutoff
may be truncated to zero because the input is a nonnegative packed slot.
-/
noncomputable section
namespace T17.Rank.Fast
open CAP CAP.PSD Curve Labels

def fastQuery (s : ℕ) : Hull → ℤ :=
  Hull.rec (motive := fun _ => ℤ)
    (fun p => score p ((s : ℤ)-bias))
    (fun k _ _ l r => Bool.rec (motive := fun _ => ℤ)
      r l (Nat.ble (k + (bias:ℤ)).toNat s))

theorem fastQuery_eq (s : ℕ) (t : Hull) :
    fastQuery s t = t.query ((s : ℤ) - bias) := by
  induction t with
  | tip a => rfl
  | fork k l r ih il =>
    have he : fastQuery s (.fork k l r) =
        Bool.rec (motive := fun _ => ℤ) (fastQuery s r) (fastQuery s l)
          (Nat.ble (k + (bias:ℤ)).toNat s) := rfl
    rw [he,ih,il,Hull.query]
    split
    · rw [Nat.ble_eq.mpr (show (k+(bias:ℤ)).toNat ≤ s by omega)]
    · rw [show Nat.ble (k+(bias:ℤ)).toNat s = false by
        rw [Bool.eq_false_iff,Ne,Nat.ble_eq]
        omega]

def query (q Z : ℕ) (i j : Label) :=
  fastQuery (slot width (row Z i) j.val) (tree (typeOf q i j))

theorem query_eq (q Z : ℕ) (i j : Label) :
    query q Z i j = (tree (pairType q i j)).query (raw Z i j) := by
  rw [query,typeOf_eq,fastQuery_eq]
  rfl

def net (r : Packed) : ℤ :=
  let val := Rank.total fun i => Rank.total fun j => if i < j then query r.graph r.Z i j else 0
  let tr := Rank.total fun i => raw r.Z i i
  let cost := 3*r.threshold + Rank.total fun i => max 0 (r.witness.z i ^ 2 - r.threshold)
  (107881513663 + val + 2^14 * tr - 17 * 2^37) * 2^11 - cost

theorem net_eq (r : Packed) : net r = r.witness.net := by
  simp only [net, query_eq, Witness.net, Packed.witness, mul_zero, add_zero]

end T17.Rank.Fast

