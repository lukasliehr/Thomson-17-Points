import T17.MapWalkBy
import T17.Screen6HullTypes

/-! Necessary pair domains for an entire reverse search branch. -/
noncomputable section
open CAP T17.Labels T17.Drawing Finset
open scoped Classical
namespace T17.Maps.Walk.Hull
variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v a b : Label}
variable {S : State} {i j : Vertex} {n : ℕ} {q : Graph}

theorem subgraph (h : T.Reverse A n) (ha : A.edge a b) : T.edge a b := by
  induction h with
  | start => exact ha
  | erase _ _ _ _ ih => exact ih (Or.inl ha)

theorem degree_grows (h : T.Reverse A n) (a : Label) : A.degree a ≤ T.degree a := by
  induction h with
  | start => exact le_rfl
  | erase s _ _ _ ih => exact le_trans (by rw [s.deg]; omega) ih

theorem common_grows (h : T.Reverse A n) (a b : Label) :
    (A.nbr a ∩ A.nbr b).card ≤ (T.nbr a ∩ T.nbr b).card :=
  card_le_card fun i hi =>
    mem_inter.mpr ⟨Atlas.mem_nbr.mpr (subgraph h (Atlas.mem_nbr.mp (mem_inter.mp hi).1)),
      Atlas.mem_nbr.mpr (subgraph h (Atlas.mem_nbr.mp (mem_inter.mp hi).2))⟩

theorem omitted (h : T.Reverse A n) (ht : T.edge a b) (ha : ¬A.edge a b) :
    5 ≤ T.degree a ∧ 5 ≤ T.degree b ∧ ∃ u v, A.Box a u b v := by
  induction h with
  | start => exact (ha ht).elim
  | @erase B x u y v n s _ _ path ih =>
    by_cases e : (B.split x u y v).edge a b
    · have hd : 5 ≤ T.degree x ∧ 5 ≤ T.degree y :=
        ⟨le_trans (by rw [s.deg]; have h₁ : 4 ≤ B.degree x := s.reg.degree _;simp; omega)
          (degree_grows path x),
         le_trans (by rw [s.deg]; have h₂ : 4 ≤ B.degree y := s.reg.degree _;simp;omega)
          (degree_grows path y)⟩
      rcases e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (ha e).elim
      · exact ⟨hd.1,hd.2,_,_,s.old⟩
      · exact ⟨hd.2,hd.1,_,_,s.old.rot.rot⟩
    · obtain ⟨da,db,r,t,box⟩ := ih e
      exact ⟨da,db,r,t,prev_box s box⟩

theorem two (h : T.Reverse A n) (ht : T.edge a b) (ha : ¬A.edge a b) :
    2 ≤ (A.nbr a ∩ A.nbr b).card := by
  obtain ⟨_,_,u,v,box⟩ := omitted h ht ha
  have reg : A.Regular := by
    cases h with
    | start => exact (ha ht).elim
    | erase s _ _ _ => exact s.reg
  have ne := (box.dist reg).2.2.2.2.1
  have inclusion : ({u,v} : Finset Label) ⊆ A.nbr a ∩ A.nbr b := by
    intro i hi
    rcases mem_insert.mp hi with t|t
    · exact t.symm ▸ mem_inter.mpr ⟨Atlas.mem_nbr.mpr box.a.edge,Atlas.mem_nbr.mpr (reg.rev box.b.edge)⟩
    · rw [mem_singleton] at t
      exact t.symm ▸ mem_inter.mpr ⟨Atlas.mem_nbr.mpr (reg.rev box.d.edge),Atlas.mem_nbr.mpr box.c.edge⟩
  simpa [ne] using card_le_card inclusion

theorem bounds (h : TrueAt S T p) (path : T.Reverse A n) (r : Reads A q p) (i j : Vertex) :
    let c := countWord (commonMask S.M i j)
    Rank.common q i j ≤ c ∧
    (edge q i j = true → adjacent S.M i j = true) ∧
    (adjacent S.M i j = true → edge q i j = false →
      5 ≤ S.degAt i ∧ 5 ≤ S.degAt j ∧ 2 ≤ Rank.common q i j) :=
  have e : adjacent S.M i j = true ↔ T.edge (p i) (p j) :=
    (adjacent_eq _ _ _).symm ▸ h.read i j
  ⟨(r.common i j).trans_le ((common_grows path _ _).trans_eq (count_common h.toAt _ _).symm),
    fun ht => e.mpr (subgraph path ((r _ _).mp ht)), fun ht he =>
      have hm : ¬A.edge (p i) (p j) := fun a => Bool.false_ne_true (he.symm.trans ((r _ _).mpr a))
      have ho := omitted path (e.mp ht) hm
      ⟨ho.1.trans_eq (h.degAt _).symm,ho.2.1.trans_eq (h.degAt _).symm,
        (two path (e.mp ht) hm).trans_eq (r.common _ _).symm⟩⟩

end T17.Maps.Walk.Hull
#print axioms T17.Maps.Walk.Hull.bounds
