import T17.MapWalkLocal

/-! Each large root is recursively decomposed into independent groups of
leaf visits. The checked split at their parent links all successful children. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


variable {C : Cell} {xs : List Pair} {J : Journal}

def LocalList (k : ℕ) (C : Cell) (xs : List Pair) : Prop :=
  ∀ e ∈ xs, LocalDone k (C.down e.1 e.2)

theorem LocalList.cons (h : LocalDone k (C.down i j)) (t : LocalList k C xs) :
    LocalList k C ((i,j)::xs) := by
  intro e m
  rcases List.mem_cons.mp m with e|e
  · subst e;exact h
  · exact t _ e

theorem LocalList.nil : LocalList k C [] := by simp [LocalList]

theorem localWhole (h : confirm k C J = true) : LocalDone k C :=
  (confirm_ok h).localDone

theorem localJoin (h : splitOK k C J xs = true) (hc : LocalList k C xs) :
    LocalDone (k+1) C := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  refine .branch (feed_ok J) (fun e => by rw [e] at a;contradiction) ?_
  intro i j hit good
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

def Group (gs : List Graph) : Prop := ∀ g ∈ gs, Covered g

theorem Group.cons {g : Graph} {gs : List Graph} (h : LocalDone 6 (rootCell g))
    (hs : Group gs) : Group (g::gs) := by
  intro x hx
  rcases List.mem_cons.mp hx with a|a
  · exact a.symm ▸ h.covers
  · exact hs _ a

theorem Group.nil : Group [] := by simp [Group]

theorem Group.append {as bs : List Graph} (h : Group as) (t : Group bs) :
    Group (as ++ bs) := fun g hg => (List.mem_append.mp hg).elim (h g) (t g)

theorem Group.realize {gs : List Graph} (h : Group gs) :
    Reaches (fun g => g ∈ gs) allFront := from_replays h

theorem Group.change {as bs : List Graph} (h : Group as) (e : as = bs) : Group bs := e ▸ h

end T17.Maps.Walk
#print axioms T17.Maps.Walk.localJoin
