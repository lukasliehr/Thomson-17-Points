import T17.MapWalkOnIso
import T17.MapWalkByRun

/-! Local symmetry of a reverse search cell. The same permutation has
to preserve the entire adjacency word and every past mark. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {i j a b : Vertex} {n k : ℕ} {C : Cell} {ts : List Graph} {xs : List Pair}

def certifiedMove (C : Cell) (i j a b : Vertex) (code : Code) :=
  code.valid &&
    (allPairs (fun x y => adjacent C.state.M (code.fn x) (code.fn y) == adjacent C.state.M x y) &&
    (allList (fun e : Pair => joins (code.fn e.1,code.fn e.2) e.1 e.2) C.marks &&
      joins (code.fn a,code.fn b) i j))

def Related (C : Cell) (σ : Equiv.Perm Vertex) (e r : Pair) :=
  (∀ a b, C.state.M.testBit (addr (σ a) (σ b)) = C.state.M.testBit (addr a b)) ∧
  (∀ v ∈ C.marks, Ends σ v v.1 v.2) ∧ Ends σ r e.1 e.2

def Route (ts : List Graph) (k : ℕ) (C : Cell) (e : Pair) :=
  ∃ (σ : Equiv.Perm Vertex) (r : Pair), Related C σ e r ∧ LocalBy ts k (C.down r.1 r.2)

def Routes (ts : List Graph) (k : ℕ) (C : Cell) (xs : List Pair) :=
  ∀ e ∈ xs, Route ts k C e

theorem Routes.nil : Routes ts k C [] := by simp [Routes]

theorem Routes.direct (child : LocalBy ts k (C.down i j)) (rest : Routes ts k C xs) :
    Routes ts k C ((i,j)::xs) :=
  fun e he => (List.mem_cons.mp he).elim
    (fun eq => eq.symm ▸ (show Route ts k C (i,j) from
      ⟨Equiv.refl _, (i,j),⟨fun _ _ => rfl,fun _ _ => Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩,child⟩))
    (rest e)

theorem related_of_move {code : Code} (m : certifiedMove C i j a b code = true) :
    ∃ σ, Related C σ (i,j) (a,b) := by
  obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp m
  obtain ⟨he,hr⟩ := Bool.and_eq_true_iff.mp hq
  obtain ⟨hm,ht⟩ := Bool.and_eq_true_iff.mp hr
  refine ⟨code.perm hp,?_,?_,?_⟩
  · intro r s
    exact (adjacent_eq C.state.M (code.fn r) (code.fn s)).symm.trans
      ((eq_of_beq (allPairs_sound he r s)).trans (adjacent_eq C.state.M r s))
  · intro e h
    have hx := (allList_iff _ _).mp hm e h
    simpa only [Ends,joins,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Code.perm] using! hx
  · simpa only [Ends,joins,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Code.perm] using! ht

theorem Routes.alias {code : Code} (m : certifiedMove C i j a b code = true)
    (child : LocalBy ts k (C.down a b)) (rest : Routes ts k C xs) :
    Routes ts k C ((i,j)::xs) :=
  let ⟨σ,hr⟩ := related_of_move m
  fun e he => (List.mem_cons.mp he).elim
    (fun eq => eq.symm ▸ (show Route ts k C (i,j) from ⟨σ,(a,b),hr,child⟩))
    (rest e)

theorem On.stepEnds (s : A.Cut x u y v) (hl : A.Least x y) (o : Origin A n)
    (hn : n+1 ≤ 6) (h : On C (A.split x u y v) p)
    (he : Ends p (i,j) x y) : On (C.down i j) A p := by
  have d : GridAt (C.state.drop i j) A p (unmark C.mask i j) := by
    rcases he with ⟨a,b⟩|⟨a,b⟩
    · exact GridAt.down s h.grid a b
    · exact GridAt.down_rev s h.grid b a
  have r := (counted_ok s hl o hn le_rfl d.toTrueAt he h.record).2
  refine ⟨d,?_,r,?_⟩
  · change C.sums - (cross i + cross j) = _
    rw [h.sums]
    rcases he with ⟨a,b⟩|⟨a,b⟩
    · exact delta A p s a b
    · rw [add_comm (cross i)]; exact delta A p s b a
  · change known A p (some (i,j))
    change (p i = x ∧ p j = y) ∨ (p i = y ∧ p j = x) at he
    rcases he with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨u,v,by rw [a,b];exact s.allow⟩
    · exact ⟨v,u,by rw [a,b];exact ⟨s.old.rot.rot,fun z yz xz => (s.allow.exact_two z xz yz).symm⟩⟩

theorem endpoint_change {σ : Equiv.Perm Vertex} (e : Ends σ (a,b) i j)
    (r : Ends p (i,j) x y) : Ends (σ.trans p) (a,b) x y := by
  simp only [Ends,Equiv.trans_apply] at *
  rcases e with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;> tauto

theorem relabel_pair {q q' : Graph} (σ : Equiv.Perm Vertex)
    (h : Reads A q p) (r : Reads A q' (σ.trans p)) : Iso q q' :=
  ⟨σ.symm, fun i j => Bool.eq_iff_iff.mpr ((h i j).trans (by
    simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using (r (σ.symm i) (σ.symm j)).symm))⟩

end T17.Maps.Walk
#print axioms T17.Maps.Walk.On.stepEnds
#print axioms T17.Maps.Walk.Routes.alias
