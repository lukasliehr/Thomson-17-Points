import T17.MapWalkSubmit

/-! A modular certificate boundary for a subtree. Node-specific checkers
may use invariants which hold only along the actual analytic path. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


def LocalDone (k : ℕ) (C : Cell) : Prop :=
  ∀ T p, On C T p → ∀ (A : Atlas) n, n ≤ k → n ≤ 6 → T.Reverse A n →
    A.Envelope 0 → (∃ q, Reads A q p) → ∃ q, Reads A q p ∧ Resolved allFront q

variable {C : Cell}

theorem Solved.localDone (s : Solved k C) : LocalDone k C := by
  intro T p h A n hk hn path he hex
  have a : Subtrees (k-n+n) T p := by
    rw [Nat.sub_add_cancel hk]; exact ⟨_,h,s⟩
  obtain ⟨D,hD,hf⟩ := a.descend path (.base he) (by omega) (by omega)
  obtain ⟨f,t,h₀,ht⟩ := hf.here
  rw [accept,if_neg (fun e => (Nat.blt_eq.mp e).not_ge (top_le hD.grid.toTrueAt 6 he.1))] at ht
  obtain ⟨q,read⟩ := hex
  exact ⟨q,read,h₀ A p D.state q hD.grid.toTrueAt read he t ht⟩

theorem LocalDone.covers {g : Graph} (h : LocalDone 6 (rootCell g)) : Covered g :=
  fun _ _ r _ _ hk path he => h _ _ (On.root r) _ _ hk hk path he (read_exists r path)

theorem peel (path : T.Reverse A (n+1)) :
    ∃ (B : Atlas) (x u y v : Label), T = B.split x u y v ∧ B.Cut x u y v ∧
      B.Least x y ∧ B.Reverse A n := by
  induction n generalizing A with
  | zero =>
    cases path with
    | erase s hl can e =>
      cases e with
      | start => exact ⟨_,_,_,_,_,rfl,s,hl,.start⟩
  | succ n ih =>
    cases path with
    | erase s hl can e =>
      obtain ⟨B,x,u,y,v,eq,h,t,b⟩ := ih e
      exact ⟨B,x,u,y,v,eq,h,t,.erase s hl can b⟩

theorem LocalDone.branch {f : Finish} (hf : Handles f allFront)
    (here : leafCheck f C.state 1 ≠ 0)
    (next : ∀ i j, (C.keys (k+1)).testBit (place i j) = true →
      C.good k i j = true → LocalDone k (C.down i j)) :
    LocalDone (k+1) C := by
  intro T p h A n hk hn path he hex
  cases n with
  | zero =>
    cases path with
    | start =>
      obtain ⟨q,r⟩ := hex
      rw [leafCheck,high_eq,if_neg (fun e => (Nat.blt_eq.mp e).not_ge
        (top_le h.grid.toTrueAt 6 he.1))] at here
      exact ⟨q,r,hf _ _ _ _ h.grid.toTrueAt r he _ here⟩
  | succ n =>
    obtain ⟨B,x,u,y,v,rfl,s,hl,b⟩ := peel path
    have o : Origin B n := by simpa using Origin.lift b (.base he)
    obtain ⟨i,j,hij,good,h'⟩ := On.down s hl o hn (Nat.le_of_succ_le_succ hk) h
    exact next i j hij good B p h' A n (by omega) (by omega) b he hex

end T17.Maps.Walk
#print axioms T17.Maps.Walk.LocalDone.branch
