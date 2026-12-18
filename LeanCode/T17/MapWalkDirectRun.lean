import T17.MapWalkRacer
import T17.MapWalkDirect

/-! The verified two-neighbour lookup can be shared by the admissibility,
state update and blocking steps whenever a deletion is actually taken. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
namespace T17.Maps.Walk.Direct
open Prune

def pairOf (d : State) (i j : Vertex) :=
  endpointsH (sat (commonMask d.M i j))

def step (C : Cell) (d : State) (i j : Vertex) : Cell :=
  ⟨d,unmark C.mask i j,Nat.sub C.sums (Nat.add (cross i) (cross j)),
    (i,j)::pairOf d i j::C.marks⟩

def blocks (d : State) (i j : Vertex) :=
  let z := pairOf d i j
  Nat.lor (adjacentTo d i z) (adjacentTo d j z)

theorem accepted {S : State} {i j : Vertex} {L : Marks} {k : ℕ}
    (h : fastGate S (i,j) L k = true) :
    pairOf S i j = shortcutAlt S.M (i,j) := by
  simp only [fastGate,choose_and,choose_not,Bool.and_eq_true] at h
  rw [shortcutAlt_eq]
  exact (tag_ok (m := commonMask S.M i j) h.2.2.2.1).1

def branch (call : Cell → ℕ → ℕ → ℕ) (k : ℕ) (C : Cell) (w : ℕ)
    (i j : Vertex) (u : ℕ) :=
  let d := C.state.drop i j
  pickN (fastGate d (i,j) C.marks k)
    (call (step C d i j) (Nat.lor w (blocks d i j)) u) u

theorem branch_eq (call : Cell → ℕ → ℕ → ℕ) (k : ℕ) (C : Cell) (w : ℕ)
    (i j : Vertex) (u : ℕ) :
    branch call k C w i j u =
      let d := C.state.drop i j
      pickN (cheapAdmit d (i,j) C.marks k)
        (call (stride C i j) (Nat.lor w (blocked d i j)) u) u := by
  simp only [branch,pickN_eq,←fastGate_eq]
  split
  · simp only [step,blocks,accepted ‹_›];rfl
  · rfl

def fold (f : Vertex → Vertex → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun bits t => pickN (Nat.beq bits 0) t 0)
    (fun _ go bits t =>
      pickN (Nat.beq t 0) 0 <|
      pickN (Nat.beq bits 0) t <|
      frcN (fl11 bits) fun z =>
      frcN (Nat.div z 6) fun k =>
      go (Nat.xor bits (Nat.shiftLeft 1 z)) (f (vertex (Nat.div k 17)) (vertex k) t))



theorem fold_eq : fold = fastFold := rfl

def run (f : Finish) : ℕ → Cell → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Cell → ℕ → ℕ → ℕ)
    (fun C _ t => leafCheck f C.state t)
    (fun k rec C w t =>
      fold (branch rec k C w) 45 (omitBits (dashKeys C (k+1)) w) (leafCheck f C.state t))

theorem run_eq (f : Finish) (k : ℕ) : run f k = sprint f k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    exact
      have ex : run f (n+1) = fun C w t =>
          fold (branch (run f n) n C w) 45
            (omitBits (dashKeys C (n+1)) w) (leafCheck f C.state t) := rfl
      ex.trans (by
        rw [ih,fold_eq]
        have e (C : Cell) (w : ℕ) :
            branch (sprint f n) n C w = fun i j u =>
              let d := C.state.drop i j
              pickN (cheapAdmit d (i,j) C.marks n)
                (sprint f n (stride C i j) (Nat.lor w (blocked d i j)) u) u :=
          funext fun i => funext fun j => funext fun u => branch_eq _ _ _ _ i j u
        simp only [e]
        rfl)

def replay (k : ℕ) (C : Cell) (J : Journal) :=
  !(Nat.beq (run (feed J) k C (prior C) 1) 0)

theorem replay_eq (k : ℕ) (C : Cell) (J : Journal) :
    replay k C J = racer k C J := by rw [replay,run_eq,racer]

theorem replay_ok {k : ℕ} {C : Cell} {J : Journal} (h : replay k C J = true) :
    LocalDone k C := racer_ok ((replay_eq _ _ _).symm.trans h)

end T17.Maps.Walk.Direct
#print axioms T17.Maps.Walk.Direct.replay_ok
