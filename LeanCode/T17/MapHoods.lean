import T17.MapContract

/-! How one admissible contraction changes the local adjacency data. -/
noncomputable section
open T17.Labels (Vertex)
open Finset
open scoped Classical
namespace T17.Maps.Layers.Contractible
variable {G : AdjTable} {u v a b i j : Vertex}
variable (h : Contractible G u v a b)
include h

theorem merged_row (iu : i ≠ u) (iv : i ≠ v) :
    hood (merge G u v) i = (hood G i).image (fold u v) := by
  ext j
  rw [hood_mem,mem_image]
  constructor
  · intro ij
    obtain ⟨x,y,e,hx,hy⟩ := h.pull_edge ij
    have eq : x = i := by
      by_cases t : x = v
      · rw [fold,if_pos t] at hx;exact False.elim (iu hx.symm)
      · rwa [fold,if_neg t] at hx
    exact ⟨y,hood_mem.mpr (eq ▸ e),hy⟩
  · rintro ⟨y,hy,rfl⟩
    have l := h.lift_edge (hood_mem.mp hy)
    rw [show fold u v i = i from if_neg iv] at l
    have ne : i ≠ fold u v y := by
      by_cases yv : y = v
      · rw [fold,if_pos yv];exact iu
      · rw [fold,if_neg yv]
        exact fun e => by
          have t := hood_mem.mp hy;rw [e,h.loop] at t; contradiction
    exact l.resolve_left ne

theorem merged_head :
    hood (merge G u v) u = (hood G u).erase v ∪ (hood G v).erase u := by
  ext i
  rw [hood_mem,h.merged_neighbor,mem_union,mem_erase,mem_erase,hood_mem,hood_mem]
  by_cases e : i = u
  · simp [e,h.loop]
  by_cases t : i = v
  · simp [t,h.loop]
  simp [e,t]

theorem intersection : (hood G u).erase v ∩ (hood G v).erase u = {a,b} := by
  ext i
  simp only [mem_inter,mem_erase,hood_mem,mem_insert,mem_singleton]
  exact ⟨fun e => (h.common i).mp ⟨e.1.2,e.2.2⟩,
    fun e => let ⟨iu,iv,ui,vi⟩ := h.marker e; ⟨⟨iv,ui⟩,⟨iu,vi⟩⟩⟩

theorem merge_link (m : Mesh G) (i : Vertex) :
    Linked (merge G u v) (hood (merge G u v) i) := by
  by_cases iv : i = v
  · subst i
    intro _ _ x hx
    have t := hood_mem.mp hx
    simp [merge] at t
  by_cases iu : i = u
  · subst i
    have hv := m.erase_linked (m.link u) (fun _ e => m.link_reg e) (hood_mem.mpr h.edge)
    have hu := m.erase_linked (m.link v) (fun _ e => m.link_reg e) (hood_mem.mpr (m.rev h.edge))
    rw [h.merged_head]
    have lift {S : Finset Vertex} (hs : Linked G S) (su : u ∉ S) (sv : v ∉ S) :
        Linked (merge G u v) S :=
      fun P c => hs P (fun x y hx hy e => c x y hx hy
        ((h.merge_off (fun eq => su (eq ▸ hx)) (fun eq => sv (eq ▸ hx))
          (fun eq => su (eq ▸ hy)) (fun eq => sv (eq ▸ hy))).trans e))
    exact Linked.union (lift hv (by simp [m.loop]) (notMem_erase _ _))
      (lift hu (notMem_erase _ _) (by simp [m.loop])) (by rw [h.intersection];simp)
  rw [h.merged_row iu iv]
  exact (m.link i).map (fun _ _ _ _ e => h.lift_edge e)

theorem head_size : (hood (merge G u v) u).card + 4 =
    (hood G u).card + (hood G v).card := by
  rw [h.merged_head]
  have eq := card_union_add_card_inter ((hood G u).erase v) ((hood G v).erase u)
  rw [h.intersection,card_pair h.ab] at eq
  have hu := card_erase_add_one (hood_mem.mpr h.edge)
  have hv := card_erase_add_one (hood_mem.mpr ((h.sym _ _).trans h.edge))
  omega

omit h in
theorem card_fold (S : Finset Vertex) (u v : Vertex) (ne : u ≠ v) :
    (S.image (fold u v)).card + (if u ∈ S ∧ v ∈ S then 1 else 0) = S.card := by
  by_cases hv : v ∈ S
  · have e : S.image (fold u v) = insert u (S.erase v) := by
      ext i; rw [mem_image,mem_insert,mem_erase]
      constructor
      · rintro ⟨j,hj,rfl⟩
        by_cases jv : j = v
        · exact Or.inl (if_pos jv)
        exact Or.inr (by rw [fold,if_neg jv];exact ⟨jv,hj⟩)
      · rintro (rfl|⟨iv,hi⟩)
        · exact ⟨v,hv,if_pos rfl⟩
        · exact ⟨i,hi,if_neg iv⟩
    rw [e]
    by_cases hu : u ∈ S
    · rw [insert_eq_of_mem (mem_erase.mpr ⟨ne,hu⟩),if_pos ⟨hu,hv⟩]
      exact card_erase_add_one hv
    rw [card_insert_of_notMem (by simp [hu]),if_neg (fun e => hu e.1),add_zero]
    exact card_erase_add_one hv
  · have e : S.image (fold u v) = S := by
      ext i
      simp only [mem_image]
      exact ⟨fun ⟨x,hx,eq⟩ => by
        have xv : x ≠ v := fun e => hv (e ▸ hx)
        rw [fold,if_neg xv] at eq;exact eq ▸ hx,
        fun hi => ⟨i,hi,if_neg (fun (e : i = v) => hv (e ▸ hi))⟩⟩
    simp [e,hv]

theorem row_size (iu : i ≠ u) (iv : i ≠ v) :
    (hood (merge G u v) i).card + (if i = a ∨ i = b then 1 else 0) = (hood G i).card := by
  rw [h.merged_row iu iv]
  simpa only [hood_mem,h.sym i u,h.sym i v,h.common] using card_fold (hood G i) u v h.distinct

end T17.Maps.Layers.Contractible

