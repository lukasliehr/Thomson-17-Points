import T17.RankSlice

/-! Subsequence certificates for the filtered C10 input and output banks.
A witness has one word of seven-bit indices per 96-slot graph block.
Each graph is read from its original block after a local range check. -/
noncomputable section
namespace T17.Rank.Filtered
open CAP T17.Screen5 Fast

def pick (b ix : ℕ × ℕ) : List ℕ :=
  ((List.range ix.1).map (slot 7 ix.2)).filterMap fun j =>
    if j < b.1 then some (slot 144 b.2 j) else none

def select (src hints : Input) : List ℕ :=
  (src.zip hints).flatMap (fun u => pick u.1 u.2)

theorem pick_subset (b ix : ℕ × ℕ) : pick b ix ⊆ blockKeys b := by
  intro q h
  obtain ⟨k,_,he⟩ := List.mem_filterMap.mp h
  by_cases hk : k < b.1
  · rw [if_pos hk,Option.some.injEq] at he
    exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk,he⟩
  · rw [if_neg hk] at he
    contradiction

theorem select_subset (src hints : Input) (lo len : ℕ) :
    select ((src.drop lo).take len) hints ⊆ keysOf src := by
  intro q h
  obtain ⟨⟨a,b⟩,hab,hq⟩ := List.mem_flatMap.mp h
  have ha : a ∈ (src.drop lo).take len := (List.of_mem_zip hab).1
  exact List.mem_flatMap.mpr ⟨a,List.mem_of_mem_drop (List.mem_of_mem_take ha),
    pick_subset a b hq⟩

theorem prior {src : Input} {out : List ℕ} (h : Pass src out)
    (filtered : Input) (i j lo len : ℕ) (hints : Input)
    (he : keysOf ((filtered.drop i).take (j-i)) = select ((src.drop lo).take len) hints) :
    Slice filtered out i j := by
  intro q hq
  rw [he] at hq
  exact h q (select_subset src hints lo len hq)

theorem forward {a : Input} {b : List ℕ} (h : Pass a b)
    (filtered out : Input) (i j lo len : ℕ) (hints : Input)
    (hin : a = (filtered.drop i).take (j-i))
    (hout : b = select ((out.drop lo).take len) hints) :
    Slice filtered (keysOf out) i j := by
  intro q hq Y ha hu hh
  have hv := h q (hin.symm ▸ hq) Y ha hu hh
  rw [hout] at hv
  exact select_subset out hints lo len hv

end T17.Rank.Filtered
#print axioms T17.Rank.Filtered.prior
#print axioms T17.Rank.Filtered.forward
