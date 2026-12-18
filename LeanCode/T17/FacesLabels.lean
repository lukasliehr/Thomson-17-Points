import T17.Symmetry

/-! A20. The three orbits of triangles and their sides. -/

noncomputable section
open scoped RealInnerProductSpace
open DihedralGroup

namespace T17.Pentagon

abbrev Labels := Finset (Fin 17)
def p (u : Group5) := pole u.2
def a (u : Group5) := outer u.2 (perm u.1 0)
def d (u : Group5) := outer u.2 (perm u.1 1)
def m (u : Group5) := mid (perm u.1 (-2))
def n (u : Group5) := mid (perm u.1 2)
def TA (u : Group5) : Labels := {p u, a u, d u}
def TB (u : Group5) : Labels := {a u, d u, m u}
def TC (u : Group5) : Labels := {a u, n u, m u}


def triangles : Finset Labels := [{0,2,3}, {2,3,12}, {2,16,12}, {0,3,4}, {3,4,13}, {3,12,13}, {0,4,5}, {4,5,14}, {4,13,14}, {0,5,6}, {5,6,15}, {5,14,15}, {0,6,2}, {6,2,16}, {6,15,16}, {1,7,8}, {7,8,12}, {7,16,12}, {1,8,9}, {8,9,13}, {8,12,13}, {1,9,10}, {9,10,14}, {9,13,14}, {1,10,11}, {10,11,15}, {10,14,15}, {1,11,7}, {11,7,16}, {11,15,16}].toFinset
def edges : Finset Labels := [{2,3}, {0,3}, {0,2}, {3,12}, {2,12}, {12,16}, {2,16}, {3,4}, {0,4}, {4,13}, {3,13}, {12,13}, {4,5}, {0,5}, {5,14}, {4,14}, {13,14}, {5,6}, {0,6}, {6,15}, {5,15}, {14,15}, {2,6}, {6,16}, {15,16}, {7,8}, {1,8}, {1,7}, {8,12}, {7,12}, {7,16}, {8,9}, {1,9}, {9,13}, {8,13}, {9,10}, {1,10}, {10,14}, {9,14}, {10,11}, {1,11}, {11,15}, {10,15}, {7,11}, {11,16}].toFinset

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
theorem triangles_card : triangles.card = 30 := by decide
theorem edges_card : edges.card = 45 := by decide

theorem full_triangle : ∀ t ∈ triangles, t.card = 3 := by
  intro t he
  simp only [triangles, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem full_edge : ∀ e ∈ edges, e.card = 2 := by
  intro t he
  simp only [edges, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem mem_tri {s : Labels} :
    s ∈ triangles ↔ ∃ u, s = TA u ∨ s = TB u ∨ s = TC u := by
  constructor
  · intro he
    simp only [triangles, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨(r 0, 1), Or.inl rfl⟩
    · exact ⟨(r 0, 1), Or.inr (Or.inl rfl)⟩
    · exact ⟨(r 0, 1), Or.inr (Or.inr rfl)⟩
    · exact ⟨(r 1, 1), Or.inl rfl⟩
    · exact ⟨(r 1, 1), Or.inr (Or.inl rfl)⟩
    · exact ⟨(r 1, 1), Or.inr (Or.inr rfl)⟩
    · exact ⟨(r 2, 1), Or.inl rfl⟩
    · exact ⟨(r 2, 1), Or.inr (Or.inl rfl)⟩
    · exact ⟨(r 2, 1), Or.inr (Or.inr rfl)⟩
    · exact ⟨(r 3, 1), Or.inl rfl⟩
    · exact ⟨(r 3, 1), Or.inr (Or.inl rfl)⟩
    · exact ⟨(r 3, 1), Or.inr (Or.inr rfl)⟩
    · exact ⟨(r 4, 1), Or.inl rfl⟩
    · exact ⟨(r 4, 1), Or.inr (Or.inl rfl)⟩
    · exact ⟨(r 4, 1), Or.inr (Or.inr rfl)⟩
    · exact ⟨(r 0, flip), Or.inl rfl⟩
    · exact ⟨(r 0, flip), Or.inr (Or.inl rfl)⟩
    · exact ⟨(r 0, flip), Or.inr (Or.inr rfl)⟩
    · exact ⟨(r 1, flip), Or.inl rfl⟩
    · exact ⟨(r 1, flip), Or.inr (Or.inl rfl)⟩
    · exact ⟨(r 1, flip), Or.inr (Or.inr rfl)⟩
    · exact ⟨(r 2, flip), Or.inl rfl⟩
    · exact ⟨(r 2, flip), Or.inr (Or.inl rfl)⟩
    · exact ⟨(r 2, flip), Or.inr (Or.inr rfl)⟩
    · exact ⟨(r 3, flip), Or.inl rfl⟩
    · exact ⟨(r 3, flip), Or.inr (Or.inl rfl)⟩
    · exact ⟨(r 3, flip), Or.inr (Or.inr rfl)⟩
    · exact ⟨(r 4, flip), Or.inl rfl⟩
    · exact ⟨(r 4, flip), Or.inr (Or.inl rfl)⟩
    · exact ⟨(r 4, flip), Or.inr (Or.inr rfl)⟩
  · rintro ⟨⟨d,b⟩,hs⟩
    have e : TA (d,b) ∈ triangles ∧ TB (d,b) ∈ triangles ∧ TC (d,b) ∈ triangles := by
      cases d with
      | r k | sr k => rcases idx_cases k with rfl|rfl|rfl|rfl|rfl <;>
          rcases flip_cases b with rfl|rfl <;> decide
    rcases hs with rfl|rfl|rfl
    · exact e.1
    · exact e.2.1
    · exact e.2.2

theorem edge_inter {s : Labels} (he : s ∈ edges) :
    ∃ t ∈ triangles, ∃ t' ∈ triangles, t ∩ t' = s := by
  simp only [edges, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨{0,2,3}, by decide, {2,3,12}, by decide, by decide⟩
  · exact ⟨{0,2,3}, by decide, {0,3,4}, by decide, by decide⟩
  · exact ⟨{0,2,3}, by decide, {0,6,2}, by decide, by decide⟩
  · exact ⟨{2,3,12}, by decide, {3,12,13}, by decide, by decide⟩
  · exact ⟨{2,3,12}, by decide, {2,16,12}, by decide, by decide⟩
  · exact ⟨{2,16,12}, by decide, {7,16,12}, by decide, by decide⟩
  · exact ⟨{2,16,12}, by decide, {6,2,16}, by decide, by decide⟩
  · exact ⟨{0,3,4}, by decide, {3,4,13}, by decide, by decide⟩
  · exact ⟨{0,3,4}, by decide, {0,4,5}, by decide, by decide⟩
  · exact ⟨{3,4,13}, by decide, {4,13,14}, by decide, by decide⟩
  · exact ⟨{3,4,13}, by decide, {3,12,13}, by decide, by decide⟩
  · exact ⟨{3,12,13}, by decide, {8,12,13}, by decide, by decide⟩
  · exact ⟨{0,4,5}, by decide, {4,5,14}, by decide, by decide⟩
  · exact ⟨{0,4,5}, by decide, {0,5,6}, by decide, by decide⟩
  · exact ⟨{4,5,14}, by decide, {5,14,15}, by decide, by decide⟩
  · exact ⟨{4,5,14}, by decide, {4,13,14}, by decide, by decide⟩
  · exact ⟨{4,13,14}, by decide, {9,13,14}, by decide, by decide⟩
  · exact ⟨{0,5,6}, by decide, {5,6,15}, by decide, by decide⟩
  · exact ⟨{0,5,6}, by decide, {0,6,2}, by decide, by decide⟩
  · exact ⟨{5,6,15}, by decide, {6,15,16}, by decide, by decide⟩
  · exact ⟨{5,6,15}, by decide, {5,14,15}, by decide, by decide⟩
  · exact ⟨{5,14,15}, by decide, {10,14,15}, by decide, by decide⟩
  · exact ⟨{0,6,2}, by decide, {6,2,16}, by decide, by decide⟩
  · exact ⟨{6,2,16}, by decide, {6,15,16}, by decide, by decide⟩
  · exact ⟨{6,15,16}, by decide, {11,15,16}, by decide, by decide⟩
  · exact ⟨{1,7,8}, by decide, {7,8,12}, by decide, by decide⟩
  · exact ⟨{1,7,8}, by decide, {1,8,9}, by decide, by decide⟩
  · exact ⟨{1,7,8}, by decide, {1,11,7}, by decide, by decide⟩
  · exact ⟨{7,8,12}, by decide, {8,12,13}, by decide, by decide⟩
  · exact ⟨{7,8,12}, by decide, {7,16,12}, by decide, by decide⟩
  · exact ⟨{7,16,12}, by decide, {11,7,16}, by decide, by decide⟩
  · exact ⟨{1,8,9}, by decide, {8,9,13}, by decide, by decide⟩
  · exact ⟨{1,8,9}, by decide, {1,9,10}, by decide, by decide⟩
  · exact ⟨{8,9,13}, by decide, {9,13,14}, by decide, by decide⟩
  · exact ⟨{8,9,13}, by decide, {8,12,13}, by decide, by decide⟩
  · exact ⟨{1,9,10}, by decide, {9,10,14}, by decide, by decide⟩
  · exact ⟨{1,9,10}, by decide, {1,10,11}, by decide, by decide⟩
  · exact ⟨{9,10,14}, by decide, {10,14,15}, by decide, by decide⟩
  · exact ⟨{9,10,14}, by decide, {9,13,14}, by decide, by decide⟩
  · exact ⟨{1,10,11}, by decide, {10,11,15}, by decide, by decide⟩
  · exact ⟨{1,10,11}, by decide, {1,11,7}, by decide, by decide⟩
  · exact ⟨{10,11,15}, by decide, {11,15,16}, by decide, by decide⟩
  · exact ⟨{10,11,15}, by decide, {10,14,15}, by decide, by decide⟩
  · exact ⟨{1,11,7}, by decide, {11,7,16}, by decide, by decide⟩
  · exact ⟨{11,7,16}, by decide, {11,15,16}, by decide, by decide⟩


theorem small_sides {s : Labels} {i j k : Fin 17}
    (hs : s ⊆ {i,j,k}) (hc : s.card = 2)
    (h : {i,j} ∈ edges ∧ {i,k} ∈ edges ∧ {j,k} ∈ edges) : s ∈ edges := by
  have sub (x y : Fin 17) (he : s ⊆ {x,y}) : s = {x,y} := Finset.eq_of_subset_of_card_le
    he (by rw [hc]; exact (Finset.card_insert_le _ _).trans (by simp))
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · have e : ({i,j} : Labels) = s :=
        Finset.eq_of_subset_of_card_le (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)) (by
          have hne : i ≠ j := by
            intro e
            have ht := full_edge _ h.1
            simp [e] at ht
          simp [hc,hne])
      exact e ▸ h.1
    · have he := sub i k (fun x hx => by
        have hh := hs hx
        simp at hh ⊢
        exact hh.imp_right (fun t => t.resolve_left (fun he => hj (he ▸ hx))))
      exact he.symm ▸ h.2.1
  · have he := sub j k (fun x hx => by
      have hh := hs hx
      simp at hh ⊢
      exact hh.resolve_left (fun he => hi (he ▸ hx)))
    exact he.symm ▸ h.2.2

theorem sides_in {t s : Labels} (ht : t ∈ triangles) (hs : s ⊆ t) (hc : s.card = 2) :
    s ∈ edges := by
  simp only [triangles, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact small_sides hs hc (by decide)

end T17.Pentagon

