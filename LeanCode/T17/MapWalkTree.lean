import T17.MapWalkDash
import T17.MapWalkDispatch

/-! Split very large reverse traversals into separately checked subtrees.
A split checks its own terminal and verifies that every eligible child
receives a subtree. Each subtree is free to start its own cursor. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


inductive Solved : ℕ → Cell → Prop where
  | replay {f : Finish} {k C t} (hf : Handles f allFront)
      (h : roll f k C t ≠ 0) : Solved k C
  | split {f : Finish} {k C t} (hf : Handles f allFront)
      (here : accept f C.state t ≠ 0)
      (step : ∀ i j, (C.keys (k+1)).testBit (place i j) = true →
         C.good k i j = true → Solved k (C.down i j)) :
      Solved (k+1) C

variable {C : Cell}

theorem Solved.next (h : Solved (k+1) C)
    (hit : (C.keys (k+1)).testBit (place i j) = true) (g : C.good k i j = true) :
    Solved k (C.down i j) := by
  cases h with
  | replay hf hr =>
    obtain ⟨t,ht⟩ := roll_next hr hit g
    exact .replay hf ht
  | split hf here step => exact step i j hit g

theorem Solved.here (h : Solved k C) :
    ∃ f t, Handles f allFront ∧ accept f C.state t ≠ 0 := by
  cases h with
  | replay hf hr =>
    cases k with
    | zero => exact ⟨_,_,hf,hr⟩
    | succ k => rw [roll] at hr; exact ⟨_,_,hf,foldBits_init hr⟩
  | split hf here step => exact ⟨_,_,hf,here⟩

def Subtrees (k : ℕ) (A : Atlas) (p : Equiv.Perm Vertex) :=
  ∃ C, On C A p ∧ Solved k C

theorem Subtrees.descend (path : T.Reverse A n) (o : Origin A m) (hn : m+n ≤ 6)
    (hk : m ≤ k) (h : Subtrees (k+n) T p) : Subtrees k A p := by
  induction path generalizing k m with
  | start => exact h
  | @erase B x u y v n s hl _ _ ih =>
    rw [show k+(n+1) = k+1+n by omega] at h
    obtain ⟨C,hC,hf⟩ := ih (.add s hl o) (by omega) (by omega) h
    obtain ⟨i,j,hit,g,hd⟩ := On.down s hl o (by omega) hk hC
    exact ⟨_,hd,hf.next hit g⟩

theorem Solved.covers {g : Graph} (h : Solved 6 (rootCell g)) : Covered g := by
  intro T p r A n hk path he
  have a : Subtrees (6-n+n) T p := by
    rw [Nat.sub_add_cancel hk]; exact ⟨_,On.root r,h⟩
  obtain ⟨C,hC,hf⟩ := a.descend path (.base he) (by omega) (by omega)
  obtain ⟨f,t,h₀,ht⟩ := hf.here
  rw [accept,if_neg (fun e => (Nat.blt_eq.mp e).not_ge (top_le hC.grid.toTrueAt 6 he.1))] at ht
  obtain ⟨q,read⟩ := read_exists r path
  exact ⟨q,read,h₀ A p C.state q hC.grid.toTrueAt read he t ht⟩

def Listed (k : ℕ) (C : Cell) (xs : List Pair) :=
  ∀ z ∈ xs, Solved k (C.down z.1 z.2)

theorem Listed.nil : Listed k C [] := by simp [Listed]

theorem Listed.cons {xs : List Pair} (first : Solved k (C.down i j))
    (rest : Listed k C xs) : Listed k C ((i,j)::xs) := by
  intro z h
  rcases List.mem_cons.mp h with e | e
  · subst z; exact first
  · exact rest _ e

def includes (C : Cell) (k : ℕ) (xs : List Pair) :=
  keyed (fun i j => !leanAdmit (C.state.drop i j) (i,j) C.marks k ||
    xs.any (fun z => z.1 == i && z.2 == j)) 45 (dashKeys C (k+1))

theorem Solved.branch {f : Finish} (hf : Handles f allFront)
    (here : leafCheck f C.state 1 ≠ 0) {xs : List Pair}
    (inc : includes C k xs = true) (kids : Listed k C xs) : Solved (k+1) C := by
  rw [leafCheck,high_eq] at here
  refine .split hf here ?_
  intro i j hit g
  have eq : dashKeys C (k+1) = C.keys (k+1) := by
    simp only [dashKeys,minSum,high_eq];rfl
  unfold includes at inc
  rw [eq] at inc
  have h := keyed_sound inc hit
  rw [Cell.good] at g
  simp only [leanAdmit_eq,g,Bool.not_true,Bool.false_or,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨a,b⟩,m,x,y⟩ := h
  simp only at x y
  subst a b
  exact kids _ m

theorem Solved.whole {f : Finish} (hf : Handles f allFront)
    (h : dash f k C 1 ≠ 0) : Solved k C :=
  .replay (t := 1) hf (by rw [← dash_eq];exact h)

end T17.Maps.Walk
#print axioms T17.Maps.Walk.Solved.covers
