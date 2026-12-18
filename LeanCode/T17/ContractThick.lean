import T17.ContractThin

/-! A cycle with exclusive neighbors on opposite sides of the merged
vertex expands to a cycle containing both endpoints of the contracted
edge. Its new vertex is adjacent in the cycle only to the retained endpoint
and its own exclusive neighbor. -/
namespace T17.Maps.Layers.Contractible
open T17.Labels (Vertex)
open Finset
open scoped Classical
variable {G : AdjTable} {u v a b i j x y : Vertex} {S : Finset Vertex}
variable (h : Contractible G u v a b)
include h

theorem thick_free (m : Mesh G) (hs : RingSet (merge G u v) S)
    (hn : hood G v ∩ insert v S = {u,y}) (hy : G u y = false) :
    TriFree G (insert v S) :=
  have nv := h.v_notin hs
  have off (i) (hi : i ∈ S) : i ≠ v := fun e => nv (e ▸ hi)
  have lift {i j} (hi : i ∈ S) (hj : j ∈ S) (ij : G i j = true) : merge G u v i j = true :=
    (h.lift_edge ij).elim (fun e => (m.distinct ij
      (by simpa only [fold,if_neg (off i hi),if_neg (off j hj)] using e)).elim)
      (fun e => by simpa only [fold,if_neg (off i hi),if_neg (off j hj)] using e)
  have via {i j} (hi : i ∈ insert v S) (hj : j ∈ insert v S)
      (vi : G v i = true) (ij : G i j = true) (jv : G j v = true) : False :=
    have hi' : i = u ∨ i = y := by
      simpa only [hn,mem_insert,mem_singleton] using
        (mem_inter.mpr ⟨hood_mem.mpr vi,hi⟩ : i ∈ hood G v ∩ insert v S)
    have hj' : j = u ∨ j = y := by
      simpa only [hn,mem_insert,mem_singleton] using
        (mem_inter.mpr ⟨hood_mem.mpr (m.rev jv),hj⟩ : j ∈ hood G v ∩ insert v S)
    by
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      all_goals first | exact m.distinct ij rfl | exact Bool.false_ne_true (hy.symm.trans ij) |
        exact Bool.false_ne_true (hy.symm.trans (m.rev ij))
  fun i hi j hj k hk ij jk => Bool.eq_false_iff.mpr fun ki =>
    (mem_insert.mp hi).elim (fun iv => via hj hk (iv ▸ ij) jk (iv ▸ ki)) fun iS =>
    (mem_insert.mp hj).elim (fun jv => via hk hi (jv ▸ jk) ki (jv ▸ ij)) fun jS =>
    (mem_insert.mp hk).elim (fun kv => via hi hj (kv ▸ ki) ij (kv ▸ jk)) fun kS =>
      Bool.false_ne_true ((hs.2.2 i iS j jS k kS (lift iS jS ij) (lift jS kS jk)).symm.trans
        (lift kS iS ki))

theorem other_count (m : Mesh G) (hs : RingSet (merge G u v) S)
    (hu : u ∈ S) (apart : ∀ i ∈ S, i ≠ u → G u i = true → G v i = true → False)
    (hi : i ∈ S) (iu : i ≠ u) : (hood G i ∩ insert v S).card = 2 :=
  have nv := h.v_notin hs
  have iv : i ≠ v := fun e => nv (e ▸ hi)
  have both : (G i u).toNat + (G i v).toNat = (merge G u v i u).toNat := by
    have bad : G i u = true → G i v = true → False := fun hu hv => apart i hi iu (m.rev hu) (m.rev hv)
    simp only [merge,iv,iu,h.distinct,or_self,if_false,if_true]
    cases hx : G i u <;> cases hy : G i v <;> first | rfl | exact (bad hx hy).elim
  have inside : ∑ j ∈ S.erase u, (G i j).toNat = ∑ j ∈ S.erase u, (merge G u v i j).toNat :=
    sum_congr rfl (fun j hj => congrArg Bool.toNat
      (h.merge_off iu iv (mem_erase.mp hj).1 (fun e => nv (e ▸ (mem_erase.mp hj).2))).symm)
  by
    rw [hood_card, sum_insert nv, ← hs.2.1 i hi, hood_card]
    rw [← add_sum_erase S (fun j => (G i j).toNat) hu,
        ← add_sum_erase S (fun j => (merge G u v i j).toNat) hu, inside, ← both]
    omega



theorem thick (m : Mesh G) (sep : Separates G) (hs : RingSet (merge G u v) S)
    (hu : u ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (yu : y ≠ u) (gx : merge G u v u x = true)
    (gy : merge G u v u y = true) (vx : G v x = false) (uy : G u y = false) :
    ¬Linked (merge G u v) (support (merge G u v) \ S) :=
  have nv := h.v_notin hs
  have ux := (h.merged_neighbor.mp gx).2.2.resolve_right (by simp [vx])
  have vy := (h.merged_neighbor.mp gy).2.2.resolve_left (by simp [uy])
  have xy : x ≠ y := fun e => Bool.false_ne_true (uy.symm.trans (e ▸ ux))
  have two : hood (merge G u v) u ∩ S = {x,y} :=
    pair_of_card (hs.2.1 u hu) (mem_inter.mpr ⟨hood_mem.mpr gx,hx⟩)
      (mem_inter.mpr ⟨hood_mem.mpr gy,hy⟩) xy
  have outer (i) (hi : i ∈ S) (n : i ≠ u) (he : G u i = true ∨ G v i = true) :
      i = x ∨ i = y :=
    have e : i ∈ hood (merge G u v) u ∩ S := mem_inter.mpr ⟨hood_mem.mpr
      (h.merged_neighbor.mpr ⟨n,fun e => nv (e ▸ hi),he⟩),hi⟩
    by simpa only [two,mem_insert,mem_singleton] using e
  have first (i) (hi : i ∈ S) (e : G u i = true) : i = x :=
    (outer _ hi (m.distinct e).symm (.inl e)).resolve_right
      (fun eq => Bool.false_ne_true (uy.symm.trans (eq ▸ e)))
  have second (i) (hi : i ∈ S) (n : i ≠ u) (e : G v i = true) : i = y :=
    (outer _ hi n (.inr e)).resolve_left (fun eq => Bool.false_ne_true (vx.symm.trans (eq ▸ e)))
  have third (i) (hi : i ∈ S) (n : i ≠ u) (ui : G u i = true) (vi : G v i = true) : False :=
    xy ((first i hi ui).symm.trans (second i hi n vi))
  have cu : hood G u ∩ insert v S = {v,x} :=
    ext fun i => by
      simp only [mem_inter, hood_mem, mem_insert, mem_singleton]
      exact ⟨fun h₁ => h₁.2.imp_right (fun hi => first i hi h₁.1),
        fun h₁ => h₁.elim (fun e => ⟨e.symm ▸ h.edge, Or.inl e⟩)
          (fun e => ⟨e.symm ▸ ux, Or.inr (e.symm ▸ hx)⟩)⟩
  have cv : hood G v ∩ insert v S = {u,y} :=
    ext fun i => by
      simp only [mem_inter, hood_mem, mem_insert, mem_singleton]
      exact ⟨fun h₁ => or_iff_not_imp_left.mpr fun e =>
        second i (h₁.2.resolve_left (m.distinct h₁.1).symm) e h₁.1,
        fun h₁ => h₁.elim (fun e => ⟨e.symm ▸ m.rev h.edge, Or.inr (e.symm ▸ hu)⟩)
          (fun e => ⟨e.symm ▸ vy, Or.inr (e.symm ▸ hy)⟩)⟩
  have ht : RingSet G (insert v S) :=
    ⟨insert_nonempty _ _, fun i hi =>
      if ei : i = u then by simp [ei,cu,(h.merged_neighbor.mp gx).2.1.symm]
      else (mem_insert.mp hi).elim (fun e => by simp [e,cv,yu.symm])
        (fun e => h.other_count m hs hu third e ei),
      h.thick_free m hs cv uy⟩
  h.transfer m sep hs ht (fun i hi =>
    (mem_insert.mp hi).elim (fun e => by simp [fold,e,hu])
      (fun hc => by simp [fold,show i ≠ v from fun e => nv (e ▸ hc),hc]))
    (fun _ hi _ => mem_insert_of_mem hi)


theorem merge_separates (m : Mesh G) (sep : Separates G) :
    Separates (merge G u v) :=
  fun S hs =>
    if hu : u ∈ S then
      if left : ∀ y ∈ S, y ≠ u → merge G u v u y = true → G u y = true then
        h.thin m sep hs (Equiv.refl _) (Or.inl rfl) (fun _ _ _ => rfl) (fun _ => left)
      else if right : ∀ x ∈ S, x ≠ u → merge G u v u x = true → G v x = true then
        h.thin m sep hs (Equiv.swap u v) (.inr (Equiv.swap_apply_left _ _))
          (fun i hi iu => Equiv.swap_apply_of_ne_of_ne iu (fun e => h.v_notin hs (e ▸ hi)))
          (by simpa only [Equiv.swap_apply_left] using fun _ : u ∈ S => right)
      else by
        push Not at left right
        exact
          let ⟨x,hx,_,gx,xv⟩ := right
          let ⟨y,hy,yu,gy,uy⟩ := left
          h.thick m sep hs hu hx hy yu gx gy (Bool.eq_false_iff.mpr xv) (Bool.eq_false_iff.mpr uy)
    else h.thin m sep hs (Equiv.refl _) (Or.inl rfl) (fun _ _ _ => rfl)
      (fun h₁ => (hu h₁).elim)

end T17.Maps.Layers.Contractible
#print axioms T17.Maps.Layers.Contractible.merge_separates

