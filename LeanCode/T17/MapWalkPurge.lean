import T17.MapWalkSideMask

/-! C09. Skip sides of past boxes and endpoints that reached degree four.
The mask only affects the search over future children. The terminal test
at the current graph is still compulsory. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk
namespace Prune
variable {A T : Atlas} {p : Equiv.Perm Vertex}
variable {i j : Vertex} {n k m w : ℕ} {C : Cell}

abbrev Gate := State → Pair → Marks → ℕ → Bool
def go (test : Gate) (f : Finish) : ℕ → Cell → ℕ → ℕ → ℕ
  | 0,C,_,t => leafCheck f C.state t
  | k+1,C,w,t =>
    foldBits (fun i j u =>
      if test (C.state.drop i j) (i,j) C.marks k then
        go test f k (stride C i j) (Nat.lor w (blocked (C.state.drop i j) i j)) u
      else u)
      45 (omitBits (dashKeys C (k+1)) w) (leafCheck f C.state t)

variable {test : Gate} {f : Finish} {t : ℕ}

theorem here (h : go test f k C w t ≠ 0) : leafCheck f C.state t ≠ 0 := by
  cases k with
  | zero => exact h
  | succ k => rw [go] at h; exact foldBits_init h

theorem child (ht : test = leanAdmit) (h : go test f (k+1) C w t ≠ 0)
    (hit : (omitBits (C.keys (k+1)) w).testBit (place i j) = true)
    (good : C.good k i j = true) :
    ∃ u, go test f k (C.down i j) (Nat.lor w (blocked (C.state.drop i j) i j)) u ≠ 0 := by
  have eq : dashKeys C (k+1) = C.keys (k+1) := by simp only [dashKeys,minSum,high_eq]; rfl
  rw [go,eq] at h
  obtain ⟨u,hu⟩ := foldBits_hit h hit
  have hs : stride C i j = C.down i j := by simp only [stride,shortcutAlt_eq]; rfl
  have hg : test (C.state.drop i j) (i,j) C.marks k = true := by
    rw [ht,leanAdmit_eq]; exact good
  exact ⟨u,by simpa only [hg,if_true,hs] using hu⟩

theorem verified (ht : test = leanAdmit) (hf : Handles f allFront)
    (run : go test f k C w t ≠ 0) (hc : On C T p) (hs : Safe w T p)
    (hk : n ≤ k) (hn : n ≤ 6) (path : T.Reverse A n) (he : A.Envelope 0)
    (hex : ∃ q, Reads A q p) :
    ∃ q, Reads A q p ∧ Resolved allFront q := by
  induction n generalizing k T w C t with
  | zero =>
    cases path with
    | start =>
      obtain ⟨q,r⟩ := hex
      have hu := here run
      rw [leafCheck,high_eq,if_neg (fun e => (Nat.blt_eq.mp e).not_ge
        (top_le hc.grid.toTrueAt 6 he.1))] at hu
      exact ⟨q,r,hf _ _ _ _ hc.grid.toTrueAt r he _ hu⟩
  | succ n ih =>
    obtain ⟨B,x,u,y,v,rfl,s,hl,b⟩ := peel path
    have o : Origin B n := by simpa using Origin.lift b (.base he)
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨i,j,hij,good,h',safe⟩ := masked_down s hl o hn (Nat.le_of_succ_le_succ hk) hc hs
      obtain ⟨u',run'⟩ := child ht run hij good
      exact ih run' h' safe (by omega) (by omega) b

def submit (test : Gate) (k : ℕ) (C : Cell) (J : Journal) :=
  !(Nat.beq (go test (feed J) k C 0 1) 0)

theorem submit_ok {J : Journal} (ht : test = leanAdmit)
    (h : submit test k C J = true) : LocalDone k C :=
  have run : go test (feed J) k C 0 1 ≠ 0 := fun e => by rw [submit,e] at h; contradiction
  fun _ _ hc _ _ hk hn path he hex =>
    verified ht (feed_ok J) run hc (fun _ _ _ => by simp) hk hn path he hex

end Prune

def purge (k : ℕ) (C : Cell) (J : Journal) := Prune.submit leanAdmit k C J
theorem purge_ok {k : ℕ} {C : Cell} {J : Journal} (h : purge k C J = true) : LocalDone k C :=
  Prune.submit_ok rfl h

end T17.Maps.Walk
#print axioms T17.Maps.Walk.purge_ok
