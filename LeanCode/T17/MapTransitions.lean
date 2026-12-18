import T17.MapCorners

/-! Transitions between two colors in the cyclic order at a vertex. -/

noncomputable section
open T17.Counts
namespace T17.Drawing
variable {E F : Type} {Y : Config} {M : Map E F} {x y u v : Label}

def PairEdge (Y : Config) (u v i j : Label) :=
  (i ≠ u ∧ i ≠ v) ∧ (j ≠ u ∧ j ≠ v) ∧ Adj Y i j

abbrev AvoidPair (Y : Config) (u v : Label) := Relation.ReflTransGen (PairEdge Y u v)

def Stable (Y : Config) (u v : Label) (P : Label → Prop) : Prop :=
  ∀ i j, PairEdge Y u v i j → (P i ↔ P j)

theorem hit_neighbor (h : Contacts Y M) {P : Label → Prop} (stable : Stable Y u v P)
    (hx : x ≠ u ∧ x ≠ v) (path : Avoid Y v x u) :
    ∃ i, Adj Y u i ∧ i ≠ v ∧ (P i ↔ P x) := by
  have hit (z : Label) (p : Avoid Y v x z) :
      (∃ i, Adj Y u i ∧ i ≠ v ∧ (P i ↔ P x)) ∨
      (z ≠ u ∧ z ≠ v ∧ (P z ↔ P x)) := by
    induction p with
    | refl => exact Or.inr ⟨hx.1,hx.2,Iff.rfl⟩
    | @tail a b _ hab ih =>
      rcases ih with hit|⟨ha,ha',he⟩
      · exact Or.inl hit
      by_cases e : b = u
      · exact Or.inl ⟨a,e ▸ h.reverse hab.2.2,ha',he⟩
      · exact Or.inr ⟨e,hab.2.1,(stable a b ⟨⟨ha,ha'⟩,⟨e,hab.2.1⟩,hab.2.2⟩).symm.trans he⟩
  exact (hit u path).resolve_right (fun hh => hh.1 rfl)

theorem rotate_change (M : Map E F) (P : Dart E → Prop) (d e : Dart E)
    (hd : M.src d = u) (he : M.src e = u) (pd : P d) (pe : ¬ P e) :
    ∃ i, M.src i = u ∧ P i ∧ ¬ P (rotate M i) := by
  by_contra h
  obtain ⟨n,hn⟩ := M.src_cycle d e (hd.trans he.symm)
  have all (k : ℕ) : M.src ((rotate M)^[k] d) = u ∧ P ((rotate M)^[k] d) := by
    induction k with
    | zero => exact ⟨hd,pd⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(rotate_src _ _).trans ih.1, Classical.byContradiction fun bad => h ⟨_,ih.1,ih.2,bad⟩⟩
  exact pe (hn ▸ (all n).2)

variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

theorem corner_forces_quad (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) {P : Label → Prop} (stable : Stable Y u v P)
    (hc : Corner M x u y) (hx : x ≠ v) (hy : y ≠ v) (neq : ¬ (P x ↔ P y)) :
    Quad M x u y v := by
  have hx' := (mem_neighbors.mp (h.reverse (hc.adj h).1)).1
  have hy' := (mem_neighbors.mp (hc.adj h).2).1
  obtain ⟨d,rfl,rfl,rfl⟩ := hc
  rcases close_short h hd K hr d with he|he
  · have adj := (h.edges _ _).mpr ⟨M.step (M.step d),rfl,(M.step_src _).symm.trans (congrArg M.src he)⟩
    exact False.elim (neq (stable _ _ ⟨⟨hx',hx⟩,⟨hy',hy⟩,h.reverse adj⟩))
  · let z := M.src (M.step (M.step (M.step d)))
    have q : Quad M (M.src d) (M.src (M.step d)) (M.src (M.step (M.step d))) z :=
      ⟨d,rfl,rfl,rfl,rfl,he⟩
    have hz : z = v := by
      by_contra bad
      have hz' : z ≠ M.src (M.step d) := h.no_return hd (M.step d)
      have a := stable _ z ⟨⟨hx',hx⟩,⟨hz',bad⟩,h.reverse (q.turn.turn.corner.adj h).2⟩
      have b := stable _ z ⟨⟨hy',hy⟩,⟨hz',bad⟩,(q.turn.corner.adj h).2⟩
      exact neq (a.trans b.symm)
    exact hz ▸ q

theorem two_quads (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M)
    {P : Label → Prop} (stable : Stable Y u v P)
    {i j : Label} (ai : Adj Y u i) (aj : Adj Y u j)
    (iv : i ≠ v) (jv : j ≠ v) (pi : P i) (pj : ¬ P j) :
    ∃ x y z w, Quad M x u y v ∧ Quad M z u w v ∧ P x ∧ ¬ P y ∧ ¬ P z ∧ P w := by
  obtain ⟨d,hd',rfl⟩ := (h.edges _ _).mp ai
  obtain ⟨e,he',rfl⟩ := (h.edges _ _).mp aj
  let ink (k : Dart E) := if target M k = v then P (target M (rotate M k)) else P (target M k)
  have id' : ink d := by simpa [ink,target,iv] using pi
  have ie' : ¬ink e := by simpa [ink,target,jv] using pj
  obtain ⟨a,ha,pa,qa⟩ := rotate_change M ink d e hd' he' id' ie'
  obtain ⟨b,hb,pb,qb⟩ := rotate_change M (fun k => ¬ink k) e d he' hd' ie' (not_not.mpr id')
  have ch (k : Dart E) (hk : M.src k = u) (ne : ¬ (ink k ↔ ink (rotate M k)))
      (ht : target M (rotate M k) ≠ v) :
      Quad M (target M k) u (target M (rotate M k)) v := by
    have hs : target M k ≠ v := by
      intro hs
      exact ne (by simp [ink,hs,ht])
    exact corner_forces_quad h hd K hr stable (corner_iff.mpr ⟨k,hk,rfl,rfl⟩) hs ht
      (by simpa [ink,hs,ht] using ne)
  have na : ¬ (ink a ↔ ink (rotate M a)) := fun hp => qa (hp.mp pa)
  have nb : ¬ (ink b ↔ ink (rotate M b)) := fun hp => qb (fun t => pb (hp.mpr t))
  have huv : ¬ Adj Y u v := by
    by_cases fa : target M (rotate M a) = v
    · have fb : target M (rotate M b) ≠ v := by
        intro fb
        have hrot := h.simple (rotate M a) (rotate M b) (by rw [rotate_src,rotate_src,ha,hb])
          (fa.trans fb.symm)
        exact qa (hrot.symm ▸ not_not.mp qb)
      exact (ch b hb nb fb).no_diagonal h hd fac
    · exact (ch a ha na fa).no_diagonal h hd fac
  have clean (k : Dart E) (hk : M.src k = u) : target M k ≠ v :=
    fun t => huv ((h.edges _ _).mpr ⟨k,hk,t⟩)
  have ak := clean _ ((rotate_src M a).trans ha)
  have bk := clean _ ((rotate_src M b).trans hb)
  refine ⟨_,_,_,_,ch a ha na ak,ch b hb nb bk,?_,?_,?_,?_⟩
  · simpa [ink,clean a ha] using pa
  · simpa [ink,ak] using qa
  · simpa [ink,clean b hb] using pb
  · simpa [ink,bk] using qb

end T17.Drawing

