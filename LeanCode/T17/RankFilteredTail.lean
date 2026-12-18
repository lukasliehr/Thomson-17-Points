import T17.RankFiltered

/-! Reuse a proved tail every 80 input blocks. This reduces the number of
list constructors unfolded for a late graph from thousands to at most 80. -/
namespace T17.Rank.Filtered
open Fast T17.Screen5

theorem skip (a b : Input) {src : Input} {k : ℕ}
    (prev : src.drop k = a ++ b) (len : a.length = 80) :
    src.drop (k + 80) = b := by
  rw [← List.drop_drop,prev,← len,List.drop_left]

theorem segment {a b a' b' : Input} {x y i j : ℕ}
    (hx : a.drop x = a') (hy : b.drop y = b')
    (h : Slice a' (keysOf b') i j) : Slice a (keysOf b) (x+i) (x+j) := by
  intro q hq Y ha hu hh
  rw [Nat.add_sub_add_left,← List.drop_drop,hx] at hq
  have ho := h q hq Y ha hu hh
  rw [← hy] at ho
  obtain ⟨r,hr,em⟩ := List.mem_flatMap.mp ho
  exact List.mem_flatMap.mpr ⟨r,List.mem_of_mem_drop hr,em⟩

end T17.Rank.Filtered
