import T17.MapWalkRoutes

/-! A reusable cell certificate for two partially deleted triangulations.
    Only marks used at the destination need to occur in the source.
    Their order and orientation may change. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
namespace T17.Maps.Walk

def fitsState (D : Cell) : Bool :=
  let T := start D.state.M
  Nat.beq D.state.deg T.deg && Nat.beq D.state.pop T.pop &&
  Nat.beq D.state.four T.four && Nat.beq D.state.ex T.ex &&
  Nat.beq D.sums (sumGrid D.state.M)

def acceptsHead (D : Cell) : Bool :=
  match D.marks.head? with
  | none => true
  | some z => Nat.beq (countWord (commonMask D.state.M z.1 z.2)) 2

def between (C D : Cell) (code : Code) : Bool :=
  code.valid &&
  (allPairs (fun i j =>
    (adjacent D.state.M i j == adjacent C.state.M (code.fn i) (code.fn j)) &&
    (!(Nat.blt i.val j.val && adjacent D.state.M i j) || D.mask.testBit (place i j))) &&
  (allList (fun e : Pair => C.marks.any fun z => joins (code.fn e.1,code.fn e.2) z.1 z.2) D.marks &&
  (fitsState D && acceptsHead D)))

variable {C D : Cell} {A : Atlas} {p : Equiv.Perm Vertex} {M : ℕ}

theorem At.degree_eq (h : At A p M) (i : Vertex) : valence M i = A.degree (p i) := by
  rw [valence,count_eq _ (slot_lt _ _ _)]
  have mem (j : Vertex) : ((slot 17 M i.val).testBit j.val).toNat =
      if p j ∈ A.nbr (p i) then 1 else 0 := by
    rw [Layers.slot_bit]
    change (M.testBit (addr i j)).toNat = _
    by_cases e : M.testBit (addr i j) = true <;>
      simp [e,Atlas.mem_nbr,← h.read i j]
  simp_rw [mem]
  rw [Equiv.sum_comp p (fun j => if j ∈ A.nbr (p i) then (1:ℕ) else 0),
    sum_boole,Nat.cast_id]
  exact congrArg card (by ext; simp)

theorem fitsState.sound (h : fitsState D = true) (a : At A p D.state.M) (ha : A.Regular) :
    TrueAt D.state A p ∧ D.sums = matrixDeg A p := by
  have r := as_graph ha p
  have t := init_ok r
  have e (i) : valence D.state.M i = Rank.degree (graph A p) i :=
    (a.degree_eq i).trans (r.degree i).symm
  simp only [fitsState,Bool.and_eq_true,Nat.beq_eq,start,sumGrid,e] at h
  obtain ⟨⟨⟨⟨hd,hp⟩,hf⟩,hx⟩,hs⟩ := h
  refine ⟨⟨a,hd.trans t.packed,hp.trans t.population,hf.trans t.count,hx.trans t.excess⟩,?_⟩
  simpa only [sumGrid,valence_eq,hs] using (grid_ok r)

theorem acceptsHead.sound (h : acceptsHead D = true) (a : At A p D.state.M)
    (ha : A.Regular) (r : Records A p D.marks) : known A p D.marks.head? := by
  unfold acceptsHead at h
  cases hz : D.marks.head? with
  | none => trivial
  | some z =>
    obtain ⟨u,v,q⟩ := r z (List.mem_of_mem_head? (by simp [hz]))
    rw [hz] at h
    have t := Nat.eq_of_beq_eq_true h
    rw [count_eq _ (common_small _ _ _)] at t
    have eq : (A.nbr (p z.1) ∩ A.nbr (p z.2)).card = 2 := by
      have mem (i : Vertex) : ((commonMask D.state.M z.1 z.2).testBit i.val).toNat =
          if p i ∈ A.nbr (p z.1) ∩ A.nbr (p z.2) then 1 else 0 := by
        by_cases e : (commonMask D.state.M z.1 z.2).testBit i.val = true <;>
          simp [e,Atlas.mem_nbr,← common_read a]
      simp_rw [mem] at t
      rw [Equiv.sum_comp p (fun j => if j ∈ A.nbr (p z.1) ∩ A.nbr (p z.2) then (1:ℕ) else 0),
        sum_boole,Nat.cast_id] at t
      exact (congrArg card (by ext; simp)).trans t
    exact ⟨u,v,allowed_of_card ha q eq⟩

theorem On.between (h : On C A p) (ha : A.Regular) {code : Code}
    (hc : between C D code = true) : ∃ σ : Equiv.Perm Vertex, On D A (σ.trans p) := by
  obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨he,rest⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨hm,last⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨state,hd⟩ := Bool.and_eq_true_iff.mp last
  let σ := code.perm hp
  have a : At A (σ.trans p) D.state.M := by
    refine ⟨fun i j => ?_⟩
    have e := eq_of_beq (Bool.and_eq_true_iff.mp (allPairs_sound he i j)).1
    rw [adjacent_eq,adjacent_eq] at e
    rw [e];exact h.grid.read _ _
  obtain ⟨t,s⟩ := fitsState.sound state a ha
  have r : Records A (σ.trans p) D.marks := by
    intro z hz
    obtain ⟨e,me,hit⟩ := List.any_eq_true.mp ((allList_iff _ _).mp hm z hz)
    obtain ⟨u,v,box⟩ := h.record e me
    change ∃ u v, A.Box (p (code.fn z.1)) u (p (code.fn z.2)) v
    simp only [joins,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hit
    rcases hit with ⟨f,g⟩|⟨f,g⟩
    · rw [f,g];exact ⟨u,v,box⟩
    · rw [f,g];exact ⟨v,u,box.rot.rot⟩
  refine ⟨σ,⟨t,?_⟩,s,r,acceptsHead.sound hd a ha r⟩
  intro i j ij e
  have m := (Bool.and_eq_true_iff.mp (allPairs_sound he i j)).2
  simpa only [Nat.blt_eq.mpr (show i.val < j.val from ij),adjacent_eq,
    (a.read _ _).mpr e,Bool.and_self,Bool.not_true,Bool.false_or] using m

end T17.Maps.Walk
#print axioms T17.Maps.Walk.On.between

