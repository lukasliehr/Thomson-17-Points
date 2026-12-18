import T17.MapTransitions

/-! A11.  Three-connectivity without a Jordan-curve argument.
The two transitions of a binary coloring are sufficient, even if a
component occurs in several blocks around a vertex. -/

noncomputable section
open T17.Counts Finset
namespace T17.Drawing

def FourConnected (Y : Config) : Prop :=
  ∀ u v, u ≠ v → ¬Adj Y u v → ∀ s : Finset Label, s.card = 4 →
    (∀ x ∈ s, Adj Y u x ∧ Adj Y v x) → ∀ a ∈ s, ∀ b ∈ s,
      Relation.ReflTransGen (fun i j => i ∈ s ∧ j ∈ s ∧ Adj Y i j) a b

variable {E F : Type} {Y : Config} {M : Map E F} {x y z w u v : Label}

theorem Quad.common (q : Quad M x u y v) (h : Contacts Y M) :
    (Adj Y u x ∧ Adj Y v x) ∧ (Adj Y u y ∧ Adj Y v y) :=
  ⟨⟨h.reverse (q.corner.adj h).1,(q.turn.turn.corner.adj h).2⟩,
   ⟨(q.corner.adj h).2,h.reverse (q.turn.corner.adj h).2⟩⟩

theorem avoid_stable (h : Contacts Y M) (u v x : Label) : Stable Y u v (AvoidPair Y u v x) :=
  fun _ _ e => ⟨fun p => p.tail e, fun p => p.tail ⟨e.2.1,e.1,h.reverse e.2.2⟩⟩

variable [Fintype E]

theorem four_obstruction (h : Contacts Y M) (hd : Degrees Y) (fac : Facial Y M)
    (hc : FourConnected Y) (huv : u ≠ v)
    {P : Label → Prop} (stable : Stable Y u v P)
    (q₁ : Quad M x u y v) (q₂ : Quad M z u w v)
    (px : P x) (py : ¬P y) (pz : ¬P z) (pw : P w) : False := by
  have xw : x ≠ w := by
    intro e
    subst w
    exact q₁.turn.turn.turn.corner.not_rev h hd q₂.turn.corner
  have yz : y ≠ z := by
    intro e
    subst z
    exact q₁.turn.corner.not_rev h hd q₂.turn.turn.turn.corner
  have xy : x ≠ y := fun e => py (e ▸ px)
  have xz : x ≠ z := fun e => pz (e ▸ px)
  have yw : y ≠ w := fun e => py (e.symm ▸ pw)
  have zw : z ≠ w := fun e => pz (e.symm ▸ pw)
  let s : Finset Label := {x,y,z,w}
  have hs : s.card = 4 := by simp [s,xy,xz,xw,yz,yw,zw]
  have adj (a) (ha : a ∈ s) : Adj Y u a ∧ Adj Y v a := by
    simp only [s,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact (q₁.common h).1
    · exact (q₁.common h).2
    · exact (q₂.common h).1
    · exact (q₂.common h).2
  have ne (a) (ha : a ∈ s) : a ≠ u ∧ a ≠ v :=
    ⟨(mem_neighbors.mp (adj a ha).1).1,(mem_neighbors.mp (adj a ha).2).1⟩
  have path := hc u v huv (q₁.no_diagonal h hd fac) s hs adj x (by simp [s]) y (by simp [s])
  apply py
  clear xy yz yw q₁ py
  induction path with
  | refl => exact px
  | tail _ e ih => exact (stable _ _ ⟨ne _ e.1,ne _ e.2.1,e.2.2⟩).mp ih

variable [Fintype F] [DecidableEq E] [DecidableEq F]

theorem three_connected (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (u v : Label) (huv : u ≠ v) {i j : Label}
    (hi : i ≠ u ∧ i ≠ v) (hj : j ≠ u ∧ j ≠ v) : AvoidPair Y u v i j := by
  by_contra bad
  have hs := avoid_stable h u v i
  obtain ⟨a,ua,av,pa⟩ := hit_neighbor h hs hi (no_cut_vertex h hd K hr v hi.2 huv)
  obtain ⟨b,ub,bv,pb⟩ := hit_neighbor h hs hj (no_cut_vertex h hd K hr v hj.2 huv)
  obtain ⟨x,y,z,w,q₁,q₂,px,py,pz,pw⟩ := two_quads h hd K hr fac hs ua ub av bv
    (pa.mpr Relation.ReflTransGen.refl) (fun t => bad (pb.mp t))
  exact four_obstruction h hd fac hc huv hs q₁ q₂ px py pz pw

end T17.Drawing
#print axioms T17.Drawing.three_connected

