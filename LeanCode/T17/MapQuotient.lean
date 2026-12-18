import T17.MapHead

noncomputable section
open T17.Labels (Vertex)
open Finset
open scoped Classical
namespace T17.Maps.Layers.Contractible
variable {G : AdjTable} {u v a b i : Vertex}
variable (h : Contractible G u v a b)
include h

theorem common_degree (m : Mesh G) (ui : G u i = true) (vi : G v i = true) :
    5 ≤ (hood G i).card := by
  have uv := h.distinct
  have left : ∃ x, x ≠ v ∧ G u x = true ∧ G i x = true := by
    have ht := card_erase_add_one (mem_inter.mpr ⟨hood_mem.mpr h.edge,hood_mem.mpr (m.rev vi)⟩)
    rw [m.adj _ _ ui] at ht
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((hood G u ∩ hood G i).erase v).card by omega)
    exact ⟨x,by simpa only [mem_erase,mem_inter,hood_mem] using hx⟩
  have right : ∃ y, y ≠ u ∧ G v y = true ∧ G i y = true := by
    have ht := card_erase_add_one (mem_inter.mpr ⟨hood_mem.mpr (m.rev h.edge),hood_mem.mpr (m.rev ui)⟩)
    rw [m.adj _ _ vi] at ht
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((hood G v ∩ hood G i).erase u).card by omega)
    exact ⟨y,by simpa only [mem_erase,mem_inter,hood_mem] using hy⟩
  obtain ⟨x,xv,ux,ix⟩ := left
  obtain ⟨y,yu,vy,iy⟩ := right
  have vx : G v x = false := Bool.eq_false_iff.mpr fun e => h.both_forbidden ix ui vi ux e
  have uy : G u y = false := Bool.eq_false_iff.mpr fun e => h.both_forbidden iy ui vi e vy
  have xy := h.square x y xv yu ux vx uy vy
  have xr : x ≠ y := fun e => Bool.false_ne_true (uy.symm.trans (e ▸ ux))
  have hx : (hood G x ∩ hood G i).card = 2 := m.adj _ _ (m.rev ix)
  have sub : ({u,v,x,y} : Finset Vertex) ⊆ hood G i := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rw [hood_mem]
    rcases hz with e|e|e|e
    · exact e.symm ▸ m.rev ui
    · exact e.symm ▸ m.rev vi
    · exact e.symm ▸ ix
    · exact e.symm ▸ iy
  have cs : ({u,v,x,y} : Finset Vertex).card = 4 := by
    simp [uv,m.distinct ux,yu.symm,xv.symm,m.distinct vy,xr]
  by_contra bad
  have eq : ({u,v,x,y} : Finset Vertex) = hood G i :=
    eq_of_subset_of_card_le sub (by omega)
  have one : hood G x ∩ hood G i ⊆ {u} := by
    intro z hz
    rw [← eq,mem_inter,hood_mem,mem_insert,mem_insert,mem_insert,mem_singleton] at hz
    rw [mem_singleton]
    have e := hz.1
    rcases hz.2 with p|p|p|p
    · exact p
    · rw [p,m.sym,vx] at e;contradiction
    · rw [p,m.loop] at e;contradiction
    · rw [p,xy] at e;contradiction
  have := card_le_card one
  rw [card_singleton] at this
  omega

theorem merge_mesh (m : Mesh G) : Mesh (merge G u v) := by
  refine ⟨h.merged_sym,fun i => by simp [merge],?_,h.merge_adj m,h.merge_link m⟩
  intro i hi
  rw [h.merge_support,mem_erase] at hi
  by_cases iu : i = u
  · subst i
    have := h.head_size
    have hu := m.min u (m.vertex h.edge)
    have hv := m.min v (m.vertex (m.rev h.edge))
    omega
  have he := h.row_size iu hi.1
  split at he
  · rename_i mark
    have hm := (h.common i).mpr mark
    have := h.common_degree m hm.1 hm.2
    omega
  · rw [add_zero] at he
    rw [he]; exact m.min i hi.2


theorem weight (hw : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    (∑ i ∈ support (merge G u v), (hood (merge G u v) i).card) + 12 =
      6 * (support (merge G u v)).card := by
  have vs := mem_support.mpr ⟨_,(h.sym _ _).trans h.edge⟩
  have us := mem_erase.mpr ⟨h.distinct,mem_support.mpr ⟨_,h.edge⟩⟩
  let S := ((support G).erase v).erase u
  let f := fun i => (hood G i).card
  let k := fun i => (hood (merge G u v) i).card
  have mem (i) (e : i = a ∨ i = b) : i ∈ S :=
    let ⟨iu,iv,ui,_⟩ := h.marker e
    mem_erase.mpr ⟨iu,mem_erase.mpr ⟨iv,mem_support.mpr ⟨_,(h.sym _ _).trans ui⟩⟩⟩
  have cnt (i) (hi : i ∈ S) : k i + ((if i = a then 1 else 0) + (if i = b then 1 else 0)) = f i := by
    have ht := h.row_size (mem_erase.mp hi).1 (mem_erase.mp (mem_erase.mp hi).2).1
    by_cases ia : i = a
    · simpa [f,k,ia,h.ab] using ht
    · simpa [f,k,ia] using ht
  have eq := sum_congr (s₁ := S) rfl cnt
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',
    if_pos (mem a (Or.inl rfl)),if_pos (mem b (Or.inr rfl))] at eq
  have e₁ : (∑ i ∈ S, f i) + f u = ∑ i ∈ (support G).erase v, f i := sum_erase_add _ f us
  have e₂ : (∑ i ∈ (support G).erase v, f i) + f v = ∑ i ∈ support G, f i := sum_erase_add _ f vs
  have e₃ : (∑ i ∈ S, k i) + k u = ∑ i ∈ (support G).erase v, k i := sum_erase_add _ k us
  have e₄ : k u + 4 = f u + f v := h.head_size
  have len := card_erase_add_one vs
  rw [h.merge_support]
  change (∑ i ∈ (support G).erase v, k i) + 12 = _
  change (∑ i ∈ support G, f i) + 12 = _ at hw
  change S.sum k + (1 + 1) = S.sum f at eq
  rw [← e₂,← e₁,← len] at hw
  rw [← e₃]
  change ((S.sum k + k u) + 12) = _
  change ((S.sum f + f u) + f v) + 12 = _ at hw
  omega

end T17.Maps.Layers.Contractible
#print axioms T17.Maps.Layers.Contractible.merge_mesh
#print axioms T17.Maps.Layers.Contractible.weight


