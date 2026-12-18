import T17.MapOld

/-! The link of the merged vertex is obtained by joining two paths
    at their two common endpoints. -/
noncomputable section
open T17.Labels (Vertex)
open Finset
open scoped Classical
namespace T17.Maps.Layers.Contractible
variable {G : AdjTable} {u v a b i : Vertex}
variable (h : Contractible G u v a b)
include h

theorem neighbor_split (iu : i ≠ u) (iv : i ≠ v) :
    hood (merge G u v) u ∩ hood (merge G u v) i =
      ((hood G u ∩ hood G i).erase v) ∪ ((hood G v ∩ hood G i).erase u) := by
  ext j
  by_cases ju : j = u
  · simp [ju,h.loop,merge]
  by_cases jv : j = v
  · simp [jv,h.loop,merge]
  rw [mem_inter,hood_mem,hood_mem,h.merge_off iu iv ju jv,h.merged_neighbor]
  simp [ju,jv,or_and_right]

theorem adjacent_count (m : Mesh G) (e : merge G u v u i = true) :
    (hood (merge G u v) u ∩ hood (merge G u v) i).card = 2 := by
  obtain ⟨iu,iv,or⟩ := h.merged_neighbor.mp e
  rw [h.neighbor_split iu iv]
  by_cases both : G u i = true ∧ G v i = true
  · have left := card_erase_add_one (mem_inter.mpr
      ⟨hood_mem.mpr h.edge,hood_mem.mpr (m.rev both.2)⟩)
    have right := card_erase_add_one (mem_inter.mpr
      ⟨hood_mem.mpr (m.rev h.edge),hood_mem.mpr (m.rev both.1)⟩)
    rw [m.adj _ _ both.1] at left
    rw [m.adj _ _ both.2] at right
    have dis : Disjoint ((hood G u ∩ hood G i).erase v) ((hood G v ∩ hood G i).erase u) := by
      rw [disjoint_left]
      intro j hj hk
      simp only [mem_erase,mem_inter,hood_mem] at hj hk
      exact h.both_forbidden hj.2.2 both.1 both.2 hj.2.1 hk.2.1
    rw [card_union_of_disjoint dis]; omega
  rcases or with ui|vi
  · have sub : (hood G v ∩ hood G i).erase u ⊆ (hood G u ∩ hood G i).erase v := by
      intro j hj
      simp only [mem_erase,mem_inter,hood_mem] at hj ⊢
      have uj := (h.no_conflict hj.2.2 iv hj.1 ui hj.2.1).resolve_left (fun vi => both ⟨ui,vi⟩)
      exact ⟨(m.distinct hj.2.1).symm,uj,hj.2.2⟩
    have ne : v ∉ hood G u ∩ hood G i := fun t => both ⟨ui,m.rev (hood_mem.mp (mem_inter.mp t).2)⟩
    rw [union_eq_left.mpr sub,erase_eq_of_notMem ne,m.adj _ _ ui]
  · have sub : (hood G u ∩ hood G i).erase v ⊆ (hood G v ∩ hood G i).erase u := by
      intro j hj
      simp only [mem_erase,mem_inter,hood_mem] at hj ⊢
      have vj := (h.no_conflict (m.rev hj.2.2) hj.1 iu hj.2.1 vi).resolve_right (fun ui => both ⟨ui,vi⟩)
      exact ⟨(m.distinct hj.2.1).symm,vj,hj.2.2⟩
    have ne : u ∉ hood G v ∩ hood G i := fun t => both ⟨m.rev (hood_mem.mp (mem_inter.mp t).2),vi⟩
    rw [union_eq_right.mpr sub,erase_eq_of_notMem ne,m.adj _ _ vi]

theorem merge_adj (m : Mesh G) (i j) (ij : merge G u v i j = true) :
    (hood (merge G u v) i ∩ hood (merge G u v) j).card = 2 := by
  by_cases iu : i = u
  · subst i; exact h.adjacent_count m ij
  by_cases ju : j = u
  · subst j; rw [inter_comm];exact h.adjacent_count m ((h.merged_sym _ _).trans ij)
  have iv : i ≠ v := fun e => merged_deleted (mem_support.mpr ⟨j,e ▸ ij⟩)
  have jv : j ≠ v := fun e => merged_deleted (mem_support.mpr ⟨i,e ▸ (h.merged_sym _ _).trans ij⟩)
  exact h.old_count m iu iv ju jv ((h.merge_off iu iv ju jv).symm.trans ij)

end T17.Maps.Layers.Contractible

