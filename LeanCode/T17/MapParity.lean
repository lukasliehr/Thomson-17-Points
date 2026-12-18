import T17.MapMesh

/-! Removing one point from a connected, 2-regular link leaves a
    connected path.  The parity count avoids constructing a new cycle. -/
noncomputable section
open T17.Labels (Vertex)
open Finset
open scoped Classical
namespace T17.Maps.Layers
variable {G : AdjTable} {S K : Finset Vertex} {u v : Vertex}

theorem Linked.cross (hc : Linked G S) (sub : K ⊆ S) (h : K.Nonempty)
    (out : (S \ K).Nonempty) : ∃ i ∈ K, ∃ j ∈ S \ K, G i j = true := by
  by_contra hn
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := out
  have t : ClosedOn G S (· ∈ K) := by
    intro i j _ hy hxy hi
    exact Classical.byContradiction fun hj => hn ⟨i,hi,j,mem_sdiff.mpr ⟨hy,hj⟩,hxy⟩
  exact (mem_sdiff.mp hy).2 (hc _ t _ (sub hx) hx _ (mem_sdiff.mp hy).1)

theorem hood_card (G : AdjTable) (x : Vertex) (S : Finset Vertex) :
    (hood G x ∩ S).card = ∑ i ∈ S, (G x i).toNat := by
  have eq (i) : (G x i).toNat = if G x i = true then 1 else 0 := by cases G x i <;> rfl
  simp_rw [eq]
  rw [sum_boole,Nat.cast_id]
  exact congrArg card (by ext j; simp [and_comm])

namespace Mesh
variable (m : Mesh G)
include m

theorem degree_even (S : Finset Vertex) : ∃ k, ∑ i ∈ S, (hood G i ∩ S).card = k + k := by
  let w := fun i j => if i < j then (G i j).toNat else 0
  have e (i j) : (G i j).toNat = w i j + w j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [w,h,not_lt.mpr h.le]
    · simp [h,w,m.loop]
    · simp [w,h,not_lt.mpr h.le,m.sym i j]
  refine ⟨∑ i ∈ S,∑ j ∈ S,w i j,?_⟩
  simp_rw [hood_card,e,sum_add_distrib]
  exact congrArg (_ + ·) sum_comm

theorem link_reg {i} (hi : i ∈ hood G u) :
    (hood G i ∩ hood G u).card = 2 :=
  m.adj _ _ ((m.sym _ _).trans (hood_mem.mp hi))

theorem touch (hc : Linked G S) (hv : v ∈ S) (sub : K ⊆ S.erase v)
    (hne : K.Nonempty) (closed : ClosedOn G (S.erase v) (· ∈ K)) :
    ∃ x ∈ K, G v x = true := by
  have ne : v ∉ K := fun z => notMem_erase _ _ (sub z)
  obtain ⟨i,hi,j,hj,e⟩ := hc.cross (sub.trans (erase_subset _ _)) hne
    ⟨v,mem_sdiff.mpr ⟨hv,ne⟩⟩
  have eq : j = v := Classical.byContradiction fun h => (mem_sdiff.mp hj).2
    (closed _ _ (sub hi) (mem_erase.mpr ⟨h,(mem_sdiff.mp hj).1⟩) e hi)
  exact ⟨i,hi,(m.sym v i).trans (eq ▸ e)⟩

theorem erase_linked (hc : Linked G S)
    (hd : ∀ i ∈ S, (hood G i ∩ S).card = 2) (hv : v ∈ S) :
    Linked G (S.erase v) := by
  intro P hp i hi pi j hj
  by_contra pj
  let X := (S.erase v).filter P
  let Y := (S.erase v).filter fun z => ¬P z
  have Xs : X ⊆ S.erase v := filter_subset _ _
  have Ys : Y ⊆ S.erase v := filter_subset _ _
  have cx : ClosedOn G (S.erase v) (· ∈ X) :=
    fun a b ha hb ab hx => mem_filter.mpr ⟨hb,hp _ _ ha hb ab (mem_filter.mp hx).2⟩
  have cy : ClosedOn G (S.erase v) (· ∈ Y) :=
    fun a b ha hb ab hy => mem_filter.mpr ⟨hb,fun h => (mem_filter.mp hy).2
      (hp _ _ hb ha ((m.sym _ _).trans ab) h)⟩
  obtain ⟨x,hx,ex⟩ := m.touch hc hv Xs ⟨i,mem_filter.mpr ⟨hi,pi⟩⟩ cx
  obtain ⟨y,hy,ey⟩ := m.touch hc hv Ys ⟨j,mem_filter.mpr ⟨hj,pj⟩⟩ cy
  have xy : x ≠ y := fun e => (mem_filter.mp hy).2 (e ▸ (mem_filter.mp hx).2)
  have eq : ({x,y} : Finset Vertex) = hood G v ∩ S := by
    apply eq_of_subset_of_card_le
    · intro z hz
      rcases mem_insert.mp hz with e|e
      · rw [e];exact mem_inter.mpr ⟨hood_mem.mpr ex,(mem_erase.mp (Xs hx)).2⟩
      · rw [mem_singleton.mp e];exact mem_inter.mpr ⟨hood_mem.mpr ey,(mem_erase.mp (Ys hy)).2⟩
    · simp [hd v hv,xy]
  have xv : v ∉ X := fun t => notMem_erase _ _ (Xs t)
  have cnt (z) (hz : z ∈ X) : (hood G z ∩ X).card + (if z = x then 1 else 0) = 2 := by
    have zz := (mem_erase.mp (Xs hz)).2
    have sub : hood G z ∩ X ⊆ hood G z ∩ S :=
      inter_subset_inter (Subset.refl _) (Xs.trans (erase_subset _ _))
    have out {k} (hk : k ∈ hood G z ∩ S) (kn : k ≠ v) : k ∈ hood G z ∩ X :=
      let ⟨kz,ks⟩ := mem_inter.mp hk
      mem_inter.mpr ⟨kz,cx z k (Xs hz) (mem_erase.mpr ⟨kn,ks⟩) (hood_mem.mp kz) hz⟩
    split_ifs with e
    · have vz : v ∈ hood G z := hood_mem.mpr ((m.sym _ _).trans (e.symm ▸ ex))
      have he : insert v (hood G z ∩ X) = hood G z ∩ S := Subset.antisymm
        (insert_subset (mem_inter.mpr ⟨vz,hv⟩) sub)
        (fun k hk => mem_insert.mpr (or_iff_not_imp_left.mpr (out hk)))
      rw [← card_insert_of_notMem (show v ∉ hood G z ∩ X from fun t => xv (mem_inter.mp t).2),
          he,hd _ zz]
    · have vz : v ∉ hood G z := by
        intro vz
        have hz' : z ∈ ({x,y} : Finset Vertex) := eq.symm ▸ mem_inter.mpr
          ⟨hood_mem.mpr ((m.sym _ _).trans (hood_mem.mp vz)),zz⟩
        have zy := mem_singleton.mp ((mem_insert.mp hz').resolve_left e)
        exact (mem_filter.mp hy).2 (zy ▸ (mem_filter.mp hz).2)
      have he : hood G z ∩ X = hood G z ∩ S := Subset.antisymm sub
        (fun k hk => out hk (fun e => vz (e ▸ (mem_inter.mp hk).1)))
      rw [he,hd _ zz,add_zero]
  obtain ⟨k,hk⟩ := m.degree_even X
  have hsum := sum_congr (s₁ := X) rfl cnt
  rw [sum_add_distrib,hk,sum_ite_eq',if_pos hx,sum_const,nsmul_eq_mul] at hsum
  omega

end Mesh
end T17.Maps.Layers

