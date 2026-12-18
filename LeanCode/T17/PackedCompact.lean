import T17.PackedFastBridge

/-!
Storage-only optimization. A leaf transports 357 shifted 16-bit entries,
136 nine-bit hints and the packed grid endpoints. The degree-five checker
works on the decoded natural, so even an incorrect expansion algorithm
would have to produce a full certificate accepted by that checker.
-/
namespace T17.Fast
open CAP T17.Trees
noncomputable section

/-- Separate each group of k consecutive entries by 24k zero bits.
In each pass the two halves of an existing group are moved apart. -/
def spread (k x : ℕ) :=
  frcN x fun r =>
    Nat.land (Nat.lor r (Nat.shiftLeft r (Nat.mul 24 k)))
      (Nat.mul (mask (Nat.mul 16 k)) (ones (Nat.mul 40 k) (Nat.div (Nat.add 356 k) k)))

def expand (x : ℕ) :=
  spread 1 (spread 2 (spread 4 (spread 8 (spread 16 (spread 32
    (spread 64 (spread 128 (spread 256 x))))))))

def unpackLeaf (n : ℕ) :=
  let denseRows := Nat.land (Nat.shiftRight n 1632) (mask 5712)
  Nat.add (Nat.land n (mask 1632)) (Nat.add (Nat.shiftLeft (expand denseRows) 1632)
    (Nat.shiftLeft (Nat.shiftRight n 7344) 15912))

def compactTest (slots : ℕ) : Op ℕ → Bool
  | .price n => frcN n (Fast.check slots)
  | _ => true

theorem compact_force (n : ℕ) (f : ℕ → Bool) : frcN n f = f n := rfl

theorem compact_eq (slots : ℕ) : compactTest slots = test slots := by
  funext op
  cases op with
  | price n => exact compact_force n (Fast.check slots)
  | _ => rfl

theorem compact (slots : ℕ) (ops : List (Op ℕ)) (h : ops.all (compactTest slots) = true) :
    ops.all (test slots) = true :=
  by simpa only [compact_eq] using h

end
end T17.Fast
