import T17.RankSwift

/-!
# Unsigned verification of the intermediate product
The exact dot product is a difference of two natural numbers. Moving
the two negative terms across equality avoids signed normalization in
the inner product check.
-/
noncomputable section
namespace T17.Rank.Fast
open CAP Labels

def packedProduct (f g : ℕ → ℕ → ℕ) (a b : Label → ℕ) (c : Label → Label → ℕ) (s : ℕ) : Bool :=
  allPairs fun i j => Nat.beq (Nat.add (f (a i) (b j)) s) (Nat.add (g (a i) (b j)) (c i j))

private theorem prod_eq (a b c d : ℕ) (h : Nat.beq (Nat.add a c) (Nat.add b d) = true) :
    (a:ℤ)-b = (d:ℤ)-c := by
  have e : a+c = b+d := Nat.eq_of_beq_eq_true h
  omega

theorem packedProduct_sound {p n : ℕ → ℕ → ℕ} {a b : Label → ℕ} {c : Label → Label → ℕ} {s : ℕ}
    {d : ℕ → ℕ → ℤ} (hc : ∀ i j, (p i j:ℤ) - n i j = d i j)
    (h : packedProduct p n a b c s = true) :
    (Matrix.of fun i j => d (a i) (b j)) = Matrix.of fun i j => ((c i j:ℤ) - s) :=
  Matrix.ext fun i j => (hc (a i) (b j)).symm.trans
    (prod_eq (p (a i) (b j)) (n (a i) (b j)) s (c i j) (allPairs_sound h i j))

def productOK (r : Packed) : Bool :=
  packedProduct dotP' dotN' (row r.B) (row r.Z)
    (fun i j => slot width (row r.Y i) j.val) bias

theorem productOK_sound {r : Packed} (h : productOK r = true) :
    product r.B r.Z = raw r.Y :=
  packedProduct_sound (a := row r.B) (b := row r.Z)
    (c := fun i j => slot width (row r.Y i) j.val) (s := bias) dotDiff h

end T17.Rank.Fast

