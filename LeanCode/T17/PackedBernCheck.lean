import T17.PackedBern
import T17.PackedColumns

namespace T17.Packed.Bern

noncomputable section

abbrev Key := Option (Fin 5)
abbrev Data := ℕ → Key → ℤ

def checkSegment (f : Data) (start : ℕ) (a b : ℤ) : Bool :=
  decide (0 < a ∧ a < b) &&
  decide (∀ i : Fin 12, 0 < denom a b i ∧ ∀ k : Key,
    f (i.val + start) k * denom a b i ≤ 2^26 * num a b k i ∧
    2^26 * num a b k i ≤ (f (i.val + start) k + 1) * denom a b i)

def endpoint (x y : ℤ) (s : ℕ) : ℤ := 32*x + (y-x)*s

def checkRows (f : Data) (x y : ℤ) : Bool :=
  decide (∀ s : Fin 32, checkSegment f (s.val*12)
    (endpoint x y s.val) (endpoint x y (s.val+1)) = true)

end
end T17.Packed.Bern
