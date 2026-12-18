import T17.ContractFold

/-! A pivot left off the lifted cycle must have a neighbor outside.
There are at least four neighbors, and the cycle uses at most two
external neighbors plus the other endpoint of the contracted edge. -/
namespace T17.Maps.Layers.Contractible
open T17.Labels (Vertex)
open Finset
open scoped Classical
variable {G : AdjTable} {u v a b i j : Vertex} {S T : Finset Vertex}
variable (h : Contractible G u v a b)
include h

theorem v_notin (hs : RingSet (merge G u v) S) : v ∉ S :=
  fun hv =>
    let ⟨w, hw⟩ := card_pos.mp ((by decide : 0 < 2).trans_eq (hs.2.1 v hv).symm)
    merged_deleted (H := G) (u := u) (v := v)
      (mem_support.mpr ⟨w,hood_mem.mp (mem_inter.mp hw).1⟩)

theorem outside_neighbor (m : Mesh G) (hs : RingSet (merge G u v) S)
    (he : i = u ∨ i = v) (hi : i ∈ support G) (hu : u ∈ S) :
    ∃ j ∈ core G u v S, G i j = true :=
  let K := hood (merge G u v) u ∩ S
  let t := (if i = u then v else u)
  have size : (insert t K).card < (hood G i).card :=
    (card_insert_le _ _).trans_lt (by
      have hh : K.card = 2 := hs.2.1 _ hu
      have := m.min i hi
      omega)
  let ⟨j,hj,hk⟩ := exists_mem_notMem_of_card_lt_card size
  have ij := hood_mem.mp hj
  have hv : j ≠ v ∧ j ≠ u := by
    have jt : j ≠ t := fun e => hk (mem_insert.mpr (Or.inl e))
    have ji : j ≠ i := (m.distinct ij).symm
    exact he.elim (fun e => ⟨by simpa only [t,if_pos e] using jt, e ▸ ji⟩)
      (fun e => ⟨e ▸ ji, by simpa only [t, if_neg (show i ≠ u from e ▸ h.distinct.symm)] using jt⟩)
  have jp : merge G u v u j = true :=
    h.merged_neighbor.mpr ⟨hv.2,hv.1,he.elim (fun e => Or.inl (e ▸ ij)) (fun e => Or.inr (e ▸ ij))⟩
  have joff : fold u v j ∉ S :=
    fun e => hk (mem_insert.mpr (Or.inr (mem_inter.mpr
      ⟨hood_mem.mpr jp, by simpa only [fold, if_neg hv.1] using e⟩)))
  ⟨j,mem_filter.mpr ⟨mem_support.mpr ⟨_,m.rev ij⟩, joff⟩,ij⟩

theorem transfer (m : Mesh G) (sep : Separates G) (hs : RingSet (merge G u v) S)
    (ht : RingSet G T) (image : ∀ i ∈ T, fold u v i ∈ S)
    (rest : ∀ i ∈ S, i ≠ u → i ∈ T) :
    ¬ Linked (merge G u v) (support (merge G u v) \ S) :=
  fun hc => sep T ht (h.extend_core hc image (fun i hi =>
    if hf : fold u v i ∈ S then
      have hu : fold u v i = u := Classical.byContradiction fun hne =>
        have hiv : i ≠ v := fun e => hne (by simp [fold,e])
        (mem_sdiff.mp hi).2 (by simpa only [fold, if_neg hiv] using rest _ hf hne)
      have he : i = u ∨ i = v :=
        if e : i = v then Or.inr e else Or.inl (by simpa only [fold,if_neg e] using hu)
      let ⟨j,hj,ij⟩ := h.outside_neighbor m hs he (mem_sdiff.mp hi).1 (hu ▸ hf)
      ⟨j,hj,Or.inr ij⟩
    else ⟨i,mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hf⟩, Or.inl rfl⟩))

end T17.Maps.Layers.Contractible

