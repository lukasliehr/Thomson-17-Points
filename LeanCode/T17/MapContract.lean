import T17.MapNeighborhood

/-! The graph quotient by an edge that lies on no induced square. -/
noncomputable section
open T17.Labels (Vertex)
open Finset
open scoped Classical
namespace T17.Maps.Layers

variable {G H : AdjTable} {S K : Finset Vertex} {f : Vertex → Vertex}

theorem Linked.map (hc : Linked G S)
    (edges : ∀ i j, i ∈ S → j ∈ S → G i j = true → f i = f j ∨ H (f i) (f j) = true) :
    Linked H (S.image f) := by
  intro P cl x hx px y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have h : ClosedOn G S (fun k => P (f k)) := by
    intro a b ha hb e t
    exact (edges _ _ ha hb e).elim (fun eq => by rw [← eq]; exact t)
      (fun h => cl _ _ (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) h t)
  exact hc _ h i hi px j hj

theorem Linked.union (hs : Linked G S) (hk : Linked G K) (h : (S ∩ K).Nonempty) :
    Linked G (S ∪ K) := by
  intro P cl x hx px y hy
  obtain ⟨z,hz⟩ := h
  obtain ⟨a,b⟩ := mem_inter.mp hz
  have c : ClosedOn G S P := fun _ _ ha hb =>
    cl _ _ (mem_union_left _ ha) (mem_union_left _ hb)
  have d : ClosedOn G K P := fun _ _ ha hb =>
    cl _ _ (mem_union_right _ ha) (mem_union_right _ hb)
  have pz : P z := (mem_union.mp hx).elim (fun h => hs _ c x h px _ a)
    (fun h => hk _ d x h px _ b)
  exact (mem_union.mp hy).elim (hs _ c z a pz y) (hk _ d z b pz y)

def fold (u v x : Vertex) := if x = v then u else x

namespace Contractible
variable {u v a b i j : Vertex} (h : Contractible G u v a b)
include h

theorem lift_edge (ij : G i j = true) :
    fold u v i = fold u v j ∨ merge G u v (fold u v i) (fold u v j) = true := by
  by_cases iv : i = v
  · subst i
    by_cases jv : j = v
    · simp [jv]
    by_cases ju : j = u
    · simp [fold,ju,h.distinct]
    exact Or.inr (by simp [fold,jv,h.merged_neighbor,ju,ij])
  by_cases jv : j = v
  · subst j
    by_cases iu : i = u
    · simp [fold,iu,h.distinct]
    rw [h.merged_sym]
    exact Or.inr (by simp [fold,iv,h.merged_neighbor,iu,(h.sym _ _).trans ij])
  by_cases e : i = j
  · exact Or.inl (by rw [e])
  right
  simp only [fold,if_neg iv,if_neg jv]
  unfold merge
  split_ifs <;> grind

theorem pull_edge (e : merge G u v i j = true) :
    ∃ x y, G x y = true ∧ fold u v x = i ∧ fold u v y = j := by
  unfold merge at e
  split at e
  · contradiction
  · rename_i hn
    obtain ⟨iv,jv,ij⟩ := (show i ≠ v ∧ j ≠ v ∧ i ≠ j by simpa only [not_or] using hn)
    split at e
    · rename_i eq; subst i
      rcases Bool.or_eq_true_iff.mp e with he|he
      · exact ⟨_,_,he,by simp [fold,iv],by simp [fold,jv]⟩
      · exact ⟨_,_,he,by simp [fold],by simp [fold,jv]⟩
    split at e
    · rename_i eq; subst j
      rcases Bool.or_eq_true_iff.mp e with he|he
      · exact ⟨_,_,he,by simp [fold,iv],by simp [fold,jv]⟩
      · exact ⟨_,_,he,by simp [fold,iv],by simp [fold]⟩
    · exact ⟨_,_,e,by simp [fold,iv],by simp [fold,jv]⟩

theorem subset_fold {x} (hx : x ∈ support G) : fold u v x ∈ support (merge G u v) := by
  by_cases xv : x = v
  · subst x;exact mem_support.mpr ⟨a,by rw [fold,if_pos rfl];exact h.mark_a⟩
  by_cases xu : x = u
  · subst x;exact mem_support.mpr ⟨a,by simp [fold,xv,h.mark_a]⟩
  obtain ⟨y,xy⟩ := mem_support.mp hx
  have ne : fold u v x ≠ fold u v y := by
    by_cases e : y = v
    · simp [fold,xv,e,xu]
    have neq : x ≠ y := fun t => by rw [t,h.loop] at xy; contradiction
    simp [fold,xv,e,neq]
  exact mem_support.mpr ⟨_,(h.lift_edge xy).resolve_left ne⟩

theorem image_support : support (merge G u v) = (support G).image (fold u v) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,xy⟩ := mem_support.mp hx
    obtain ⟨i,j,e,p,_⟩ := h.pull_edge xy
    exact mem_image.mpr ⟨i,mem_support.mpr ⟨j,e⟩,p⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact h.subset_fold hi

theorem merge_support : support (merge G u v) = (support G).erase v := by
  rw [h.image_support]
  ext x;rw [mem_image,mem_erase]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases iv : i = v
    · rw [fold,if_pos iv];exact ⟨h.distinct,mem_support.mpr ⟨_,h.edge⟩⟩
    · rw [fold,if_neg iv];exact ⟨iv,hi⟩
  · rintro ⟨xv,hx⟩
    exact ⟨x,hx,if_neg xv⟩

theorem merge_conn (hc : Linked G (support G)) :
    Linked (merge G u v) (support (merge G u v)) := by
  rw [h.image_support]
  exact hc.map (fun i j _ _ e => h.lift_edge e)

theorem merge_off {x y} (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v) :
    merge G u v x y = G x y := by
  by_cases e : x = y
  · simp [merge,e,h.loop]
  simp [merge,xv,yv,e,xu,yu]

end Contractible
end T17.Maps.Layers

