import T17.MapWalkRoutes
/-! The original branch test still sees all edges. Only the proof at
a child branch can be reused, via a verified label equivalence. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset T17.Screen5
open scoped Classical
namespace T17.Maps.Walk
variable {C : Cell} {k : ℕ} {xs : List Pair} {ts : List Graph}

theorem routed_child {i j : Vertex} (b : includes C k xs = true)
    (hc : Routes ts k C xs) (hit : (C.keys (k+1)).testBit (place i j) = true)
    (good : C.good k i j = true) : Route ts k C (i,j) := by
  have eq : dashKeys C (k+1) = C.keys (k+1) := by
    simp only [dashKeys,minSum,high_eq];rfl
  unfold includes at b
  rw [eq] at b
  have hi := keyed_sound b hit
  rw [Cell.good] at good
  simp only [leanAdmit_eq,good,Bool.not_true,Bool.false_or,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq] at hi
  obtain ⟨⟨a,b⟩,m,x,y⟩ := hi
  simp only at x y
  subst a b
  exact hc _ m

theorem pivot (equiv : ∀ {q q' : Graph}, verdict ts q' → Iso q q' → verdict ts q)
    (here : CurrentBy ts C) (hi : includes C k xs = true) (routes : Routes ts k C xs) :
    LocalBy ts (k+1) C := by
  intro T p h A n hk hn path he hex
  cases n with
  | zero =>
    cases path with
    | start =>
      obtain ⟨q,r⟩ := hex
      exact ⟨q,r,here _ _ _ h r he⟩
  | succ n =>
    obtain ⟨B,x,u,y,v,rfl,s,hl,b⟩ := peel path
    have o : Origin B n := by simpa using Origin.lift b (.base he)
    have hk' := Nat.le_of_succ_le_succ hk
    obtain ⟨i,j,hij,heq⟩ := sorted_pair s p
    have hit : (C.keys (k+1)).testBit (place i j) = true := by
      rw [Cell.keys,h.sums]
      exact band_hit s hl o hn hk' h.grid h.head hij heq
    have hchild := On.stepEnds s hl o hn h heq
    have good : C.good k i j = true :=
      (counted_ok s hl o hn hk' (S := C.state.drop i j) hchild.grid.toTrueAt heq h.record).1
    obtain ⟨σ,⟨c,d⟩,⟨adj,marks,atEdge⟩,localProof⟩ := routed_child hi routes hit good
    have renamed := h.renameBy σ adj marks
    have link := endpoint_change (σ := σ) (a := c) (b := d) atEdge heq
    have hsmall := On.stepEnds s hl o hn renamed link
    obtain ⟨q',r',res⟩ := localProof B (σ.trans p) hsmall A n hk' (by omega) b he
      (read_exists (as_graph s.reg (σ.trans p)) b)
    obtain ⟨q,r⟩ := hex
    exact ⟨q,r,equiv res (relabel_pair σ r r')⟩

end T17.Maps.Walk
#print axioms T17.Maps.Walk.pivot
