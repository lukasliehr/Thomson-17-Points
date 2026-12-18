import CAP.Core.PackedLemmas

/-! Graph6 payloads are stored in 144-bit slots. Each successive
group of 96 graph records forms a separate checked block. -/
namespace T17.Screen5

def blockKeys (b : ℕ × ℕ) : List ℕ :=
  (List.range b.1).map (CAP.slot 144 b.2)

def keysOf (blocks : List (ℕ × ℕ)) : List ℕ :=
  blocks.flatMap blockKeys

def countKeys (blocks : List (ℕ × ℕ)) : ℕ := (blocks.map Prod.fst).sum

theorem keys_length (xs : List (ℕ × ℕ)) : (keysOf xs).length = countKeys xs := by
  simp [keysOf,blockKeys, countKeys, List.length_flatMap, Function.comp_def]

theorem keys_append (xs ys : List (ℕ × ℕ)) :
    keysOf (xs ++ ys) = keysOf xs ++ keysOf ys := List.flatMap_append

end T17.Screen5

