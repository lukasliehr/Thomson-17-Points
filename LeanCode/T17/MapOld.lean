import T17.MapHoods

/-! Incidence is preserved by contraction away from the new vertex. -/
noncomputable section
open T17.Labels (Vertex)
open Finset
open scoped Classical
namespace T17.Maps.Layers.Contractible
variable {G : AdjTable} {u v a b i j : Vertex}
variable (h : Contractible G u v a b)
include h

theorem no_conflict (ij : G i j = true) (iv : i ≠ v) (ju : j ≠ u)
    (ui : G u i = true) (vj : G v j = true) :
    G v i = true ∨ G u j = true := by
  by_cases vi : G v i = true
  · exact Or.inl vi
  exact Or.inr (Bool.eq_true_of_not_eq_false
    (fun e => Bool.false_ne_true ((h.square i j iv ju ui (Bool.eq_false_iff.mpr vi) e vj).symm.trans ij)))

theorem both_forbidden (ij : G i j = true)
    (ui : G u i = true) (vi : G v i = true)
    (uj : G u j = true) (vj : G v j = true) : False := by
  have ji := (h.sym _ _).trans ij
  rcases (h.common _).mp ⟨ui,vi⟩ with rfl|rfl <;>
    rcases (h.common _).mp ⟨uj,vj⟩ with rfl|rfl <;>
    first | exact Bool.false_ne_true (h.nonedge.symm.trans ij)
          | exact Bool.false_ne_true (h.nonedge.symm.trans ji)
          | exact Bool.false_ne_true ((h.loop _).symm.trans ij)

theorem old_both (iu : i ≠ u) (iv : i ≠ v) (ju : j ≠ u) (jv : j ≠ v)
    (ij : G i j = true) :
    hood (merge G u v) i ∩ hood (merge G u v) j =
      (hood G i ∩ hood G j).image (fold u v) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨ix,jx⟩ := mem_inter.mp hx
    rw [hood_mem,h.merged_sym] at ix jx
    by_cases xu : x = u
    · subst x
      obtain ⟨_,_,ei⟩ := h.merged_neighbor.mp ix
      obtain ⟨_,_,ej⟩ := h.merged_neighbor.mp jx
      have both : G u i = true ∧ G u j = true ∨ G v i = true ∧ G v j = true := by
        rcases ei with ui|vi <;> rcases ej with uj|vj
        · exact Or.inl ⟨ui,uj⟩
        · exact (h.no_conflict ij iv ju ui vj).elim
            (fun vi => Or.inr ⟨vi,vj⟩) (fun uj => Or.inl ⟨ui,uj⟩)
        · exact (h.no_conflict ((h.sym _ _).trans ij) jv iu uj vi).elim
            (fun vj => Or.inr ⟨vi,vj⟩) (fun ui => Or.inl ⟨ui,uj⟩)
        · exact Or.inr ⟨vi,vj⟩
      rcases both with ⟨ui,uj⟩|⟨vi,vj⟩
      · exact mem_image.mpr ⟨u,mem_inter.mpr ⟨hood_mem.mpr ((h.sym _ _).trans ui),
          hood_mem.mpr ((h.sym _ _).trans uj)⟩,if_neg h.distinct⟩
      · exact mem_image.mpr ⟨v,mem_inter.mpr ⟨hood_mem.mpr ((h.sym _ _).trans vi),
          hood_mem.mpr ((h.sym _ _).trans vj)⟩,if_pos rfl⟩
    have xv : x ≠ v := fun e => merged_deleted (mem_support.mpr ⟨i,e ▸ ix⟩)
    rw [h.merge_off xu xv iu iv] at ix
    rw [h.merge_off xu xv ju jv] at jx
    exact mem_image.mpr ⟨x,mem_inter.mpr ⟨hood_mem.mpr ((h.sym _ _).trans ix),
      hood_mem.mpr ((h.sym _ _).trans jx)⟩,if_neg xv⟩
  · rw [h.merged_row iu iv,h.merged_row ju jv]
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hx).1,
      mem_image_of_mem _ (mem_inter.mp hx).2⟩

theorem old_count (m : Mesh G) (iu : i ≠ u) (iv : i ≠ v) (ju : j ≠ u) (jv : j ≠ v)
    (ij : G i j = true) :
    (hood (merge G u v) i ∩ hood (merge G u v) j).card = 2 := by
  have ne : ¬(u ∈ hood G i ∩ hood G j ∧ v ∈ hood G i ∩ hood G j) := by
    simp only [mem_inter,hood_mem]
    exact fun e => h.both_forbidden ij (m.rev e.1.1) (m.rev e.2.1) (m.rev e.1.2) (m.rev e.2.2)
  have ht := card_fold (hood G i ∩ hood G j) u v h.distinct
  rw [if_neg ne,add_zero,m.adj _ _ ij] at ht
  rw [h.old_both iu iv ju jv ij,ht]
end T17.Maps.Layers.Contractible

