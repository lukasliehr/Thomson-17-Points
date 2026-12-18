import T17.MapNeighborhood

/-! Every component outside a square meets every corner.
     This follows from deletion of one point from each link. -/
noncomputable section
open T17.Labels (Vertex)
open Finset
open scoped Classical
namespace T17.Maps.Layers

variable {G : AdjTable} {S : Finset Vertex}
variable {i j k x y a b : Vertex}

namespace Mesh

def OutsideOn (G : AdjTable) (S : Finset Vertex) (P : Vertex → Prop) (i : Vertex) :=
  ∀ k, G i k = true → k ∉ S → P k

variable (m : Mesh G)
include m

theorem on_cycle (r : RingSet G S) {P : Vertex → Prop}
    (cl : ClosedOn G (support G \ S) P) (hi : i ∈ S) (hj : j ∈ S)
    (ij : G i j = true) (out : OutsideOn G S P i) : OutsideOn G S P j := by
  have t := r.2.1 j hj
  obtain ⟨k,ik,eq⟩ : ∃ k, i ≠ k ∧ hood G j ∩ S = {i,k} := by
    obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp t
    have h : i ∈ hood G j ∩ S := mem_inter.mpr ⟨hood_mem.mpr (m.rev ij),hi⟩
    rw [eq,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨_,ab,eq⟩
    · exact ⟨_,ab.symm,eq.trans (pair_comm _ _)⟩
  have jk : k ∈ hood G j := (mem_inter.mp (show k ∈ hood G j ∩ S by simp [eq])).1
  have conn := m.erase_linked (m.link j) (fun _ e => m.link_reg e) jk
  have inv (z) (hz : z ∈ (hood G j).erase k) (ne : z ≠ i) : z ∈ support G \ S :=
    mem_sdiff.mpr ⟨m.vertex (m.rev (hood_mem.mp (mem_erase.mp hz).2)),fun e => by
      have t := mem_inter.mpr ⟨(mem_erase.mp hz).2,e⟩
      rw [eq,mem_insert,mem_singleton] at t
      exact (mem_erase.mp hz).1 (t.resolve_left ne)⟩
  let Q (z : Vertex) := z = i ∨ P z
  have stable : ClosedOn G ((hood G j).erase k) Q := by
    intro z w hz hw zw q
    by_cases wi : w = i
    · exact Or.inl wi
    have a := inv _ hw wi
    refine Or.inr ?_
    by_cases zi : z = i
    · exact out w (zi ▸ zw) (mem_sdiff.mp a).2
    exact cl z w (inv _ hz zi) a zw (q.resolve_left zi)
  intro z jz hz
  have ki : k ∈ S := (mem_inter.mp (show k ∈ hood G j ∩ S by simp [eq])).2
  have zk : z ≠ k := fun z' => hz (z'.symm ▸ ki)
  exact (conn Q stable i (mem_erase.mpr ⟨ik,hood_mem.mpr (m.rev ij)⟩) (Or.inl rfl)
    z (mem_erase.mpr ⟨zk,hood_mem.mpr jz⟩)).resolve_left (fun e => hz (e.symm ▸ hi))

theorem reach_out (reg : RingSet G S) (ring : Linked G S) (conn : Linked G (support G))
    (hi : i ∈ S) {P : Vertex → Prop} (cl : ClosedOn G (support G \ S) P)
    (out : OutsideOn G S P i) : ∀ y ∈ support G \ S, P y := by
  have all (j) (hj : j ∈ S) : OutsideOn G S P j :=
    ring _ (fun _ _ a b e t => m.on_cycle reg cl a b e t) i hi out j hj
  have valid (z) (hz : z ∈ S) : z ∈ support G := by
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (hood G z ∩ S).card by rw [reg.2.1 z hz]; decide)
    exact m.vertex (hood_mem.mp (mem_inter.mp hw).1)
  let Q := fun i => i ∈ S ∨ P i
  have stable : ClosedOn G (support G) Q := by
    intro z w hz hw zw h
    by_cases ws : w ∈ S
    · exact Or.inl ws
    refine Or.inr ?_
    by_cases zs : z ∈ S
    · exact all z zs w zw ws
    exact cl _ _ (mem_sdiff.mpr ⟨hz,zs⟩) (mem_sdiff.mpr ⟨hw,ws⟩) zw (h.resolve_left zs)
  intro y hy
  exact (conn _ stable _ (valid _ hi) (Or.inl hi) y (mem_sdiff.mp hy).1).resolve_left
    (mem_sdiff.mp hy).2

end Mesh
end T17.Maps.Layers

