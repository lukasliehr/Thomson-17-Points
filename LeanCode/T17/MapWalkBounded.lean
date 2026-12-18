import T17.MapWalkRacer

/-! Stop recursion when the lower degree budget meets or exceeds its exclusive
upper bound. XOR comparison masks alone would enumerate the reversed interval.
The current terminal remains mandatory at every depth. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}

namespace Prune

variable {C : Cell} {t : ℕ} {f : Finish}

def canGrow (C : Cell) (k : ℕ) :=
  Nat.blt (minSum C.state k) (ceiling C.state C.marks.head?)

theorem canGrow_true (s : A.Cut x u y v) (hl : A.Least x y) (o : Origin A n)
    (hn : n+1 ≤ 6) (hk : n ≤ k) (h : On C (A.split x u y v) p) :
    canGrow C (k+1) = true := by
  have lo := bottom_le s o hn hk h.grid.toTrueAt
  have hi := (ceiling_gt s hl o hn h.grid.toTrueAt h.head).1
  rw [canGrow,minSum,high_eq]
  exact Nat.blt_eq.mpr (lt_of_le_of_lt lo hi)

def boundedRun (f : Finish) : ℕ → Cell → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Cell → ℕ → ℕ → ℕ)
    (fun C _ t => leafCheck f C.state t)
    (fun k rec C w t =>
      let a := leafCheck f C.state t
      pickN (canGrow C (k+1))
        (fastFold (fun i j u =>
          let d := C.state.drop i j
          pickN (cheapAdmit d (i,j) C.marks k)
            (rec (stride C i j) (Nat.lor w (blocked d i j)) u) u)
          45 (omitBits (dashKeys C (k+1)) w) a)
        a)

theorem bounded_step (f : Finish) (k : ℕ) (C : Cell) (w t : ℕ) :
    boundedRun f (k+1) C w t =
      if canGrow C (k+1) then
        foldBits (fun i j u =>
          if leanAdmit (C.state.drop i j) (i,j) C.marks k then
            boundedRun f k (stride C i j) (Nat.lor w (blocked (C.state.drop i j) i j)) u else u)
          45 (omitBits (dashKeys C (k+1)) w) (leafCheck f C.state t)
      else leafCheck f C.state t := by
  simp only [← pickN_eq,← cheap_exact,← fastFold_eq]
  rfl

theorem bounded_root (h : boundedRun f k C w t ≠ 0) : leafCheck f C.state t ≠ 0 := by
  cases k with
  | zero => exact h
  | succ k =>
    rw [bounded_step] at h
    split at h
    · exact foldBits_init h
    · exact h

theorem bounded_child (h : boundedRun f (k+1) C w t ≠ 0)
    (g : canGrow C (k+1) = true)
    (hit : (omitBits (C.keys (k+1)) w).testBit (place i j) = true)
    (good : C.good k i j = true) :
    ∃ u, boundedRun f k (C.down i j)
      (Nat.lor w (blocked (C.state.drop i j) i j)) u ≠ 0 := by
  have eq : dashKeys C (k+1) = C.keys (k+1) := by simp only [dashKeys,minSum,high_eq];rfl
  rw [bounded_step,if_pos g,eq] at h
  obtain ⟨u,hu⟩ := foldBits_hit h hit
  have hs : stride C i j = C.down i j := by simp only [stride,shortcutAlt_eq];rfl
  have hg : leanAdmit (C.state.drop i j) (i,j) C.marks k = true := by
    rw [leanAdmit_eq];exact good
  exact ⟨u,by simpa only [hg,if_true,hs] using hu⟩

theorem bounded_sound (hf : Handles f allFront)
    (run : boundedRun f k C w t ≠ 0) (hc : On C T p) (hs : Safe w T p)
    (hk : n ≤ k) (hn : n ≤ 6) (path : T.Reverse A n) (he : A.Envelope 0)
    (hex : ∃ q, Reads A q p) : ∃ q, Reads A q p ∧ Resolved allFront q := by
  induction n generalizing k T w C t with
  | zero =>
    cases path with
    | start =>
      obtain ⟨q,r⟩ := hex
      have hu := bounded_root run
      rw [leafCheck,high_eq,if_neg (fun e => (Nat.blt_eq.mp e).not_ge
        (top_le hc.grid.toTrueAt 6 he.1))] at hu
      exact ⟨q,r,hf _ _ _ _ hc.grid.toTrueAt r he _ hu⟩
  | succ n ih =>
    obtain ⟨B,x,u,y,v,rfl,s,hl,b⟩ := peel path
    have o : Origin B n := by simpa using Origin.lift b (.base he)
    cases k with
    | zero => omega
    | succ k =>
      have g := canGrow_true s hl o hn (Nat.le_of_succ_le_succ hk) hc
      obtain ⟨i,j,hij,good,h',safe⟩ := masked_down s hl o hn (Nat.le_of_succ_le_succ hk) hc hs
      obtain ⟨u',run'⟩ := bounded_child run g hij good
      exact ih run' h' safe (by omega) (by omega) b

end Prune

def bounded (k : ℕ) (C : Cell) (J : Journal) :=
  !(Nat.beq (Prune.boundedRun (feed J) k C (Prune.prior C) 1) 0)

theorem bounded_ok {k : ℕ} {C : Cell} {J : Journal}
    (h : bounded k C J = true) : LocalDone k C := by
  have run : Prune.boundedRun (feed J) k C (Prune.prior C) 1 ≠ 0 := fun e => by
    rw [bounded,e] at h;contradiction
  intro T p hc A n hk hn path he hex
  cases n with
  | zero =>
    cases path with
    | start =>
      obtain ⟨q,r⟩ := hex
      have hu := Prune.bounded_root run
      rw [leafCheck,high_eq,if_neg (fun e => (Nat.blt_eq.mp e).not_ge
        (top_le hc.grid.toTrueAt 6 he.1))] at hu
      exact ⟨q,r,feed_ok J _ _ _ _ hc.grid.toTrueAt r he _ hu⟩
  | succ n =>
    have hh : T.Sphere := by
      obtain ⟨B,x,u,y,v,hB,s,_⟩ := peel path
      exact hB.symm ▸ s.sphere_split
    exact Prune.bounded_sound (feed_ok J) run hc (Prune.prior_ok hh hc) hk hn path he hex

end T17.Maps.Walk
#print axioms T17.Maps.Walk.bounded_ok
