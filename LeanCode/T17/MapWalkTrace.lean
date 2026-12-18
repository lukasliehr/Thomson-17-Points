import T17.MapWalkDirectLow
import CAPNumeral.Hex

/-! Full depth-first proposal replay for C09.
A proposed child bypasses its gate only if its whole subtree is checked.
Every unproposed child is still tested. The proof uses neither the shape
of the proposed tree nor an assumption about the cursor arithmetic. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels T17.Screen5 Finset
namespace T17.Maps.Walk
namespace Guided
open Prune

def tick (f : Finish) (S : State) (t : ℕ) :=
  pickN (high S) (Nat.add t 1) (f S t)

def hinted (hints : ℕ) (call : Cell → ℕ → ℕ → ℕ) (k : ℕ) (C : Cell) (w : ℕ)
    (i j : Vertex) (u : ℕ) :=
  let d := C.state.drop i j
  pickN (Nat.beq (slot 12 hints u) (Nat.add (Nat.mul k 512) (addr i j)))
    (call (Direct.step C d i j) (Nat.lor w (Direct.blocks d i j)) u)
    (pickN (Direct.easy C.state d (i,j) C.marks k) 0 u)

def travel (hints : ℕ) (f : Finish) : ℕ → Cell → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Cell → ℕ → ℕ → ℕ)
    (fun C _ t => tick f C.state t)
    (fun k rec C w t =>
      let a := tick f C.state t
      pickN (canGrow C (k+1))
        (Direct.fold (hinted hints rec k C w) 45 (omitBits (dashKeys C (k+1)) w) a) a)

variable {A T : Atlas} {p : Equiv.Perm Vertex} {i j : Vertex}
variable {n k w t tips : ℕ} {C : Cell} {f : Finish} {ts : List Graph}

theorem travel_step (tips : ℕ) (f : Finish) (k : ℕ) (C : Cell) (w t : ℕ) :
    travel tips f (k+1) C w t =
      if canGrow C (k+1) then
        foldBits (hinted tips (travel tips f k) k C w)
          45 (omitBits (dashKeys C (k+1)) w) (tick f C.state t)
      else tick f C.state t := by
  simp only [←pickN_eq,←fastFold_eq,←Direct.fold_eq]
  rfl

theorem tick_ok (h : travel tips f k C w t ≠ 0) : tick f C.state t ≠ 0 := by
  cases k with
  | zero => exact h
  | succ k =>
    rw [travel_step] at h
    split at h
    · exact foldBits_init h
    · exact h

theorem visit_child (h : travel tips f (k+1) C w t ≠ 0)
    (g : canGrow C (k+1) = true)
    (hit : (omitBits (C.keys (k+1)) w).testBit (place i j) = true)
    (good : C.good k i j = true) :
    ∃ u, travel tips f k (C.down i j)
      (Nat.lor w (blocked (C.state.drop i j) i j)) u ≠ 0 := by
  have eq : dashKeys C (k+1) = C.keys (k+1) := by simp only [dashKeys,minSum,high_eq];rfl
  rw [travel_step,if_pos g,eq] at h
  obtain ⟨u,hu⟩ := foldBits_hit h hit
  have hg : Direct.fastGate (C.state.drop i j) (i,j) C.marks k = true := by
    rw [Direct.fastGate_eq,cheapAdmit_eq,leanAdmit_eq]
    exact good
  have hs := Direct.accepted hg
  have he : Direct.step C (C.state.drop i j) i j = C.down i j := by
    simp only [Direct.step,hs,shortcutAlt_eq];rfl
  have hb : Direct.blocks (C.state.drop i j) i j = blocked (C.state.drop i j) i j := by
    simp only [Direct.blocks,hs,blocked]
  rw [hinted,pickN_eq] at hu
  split at hu
  · rw [he,hb] at hu
    exact ⟨u,hu⟩
  · rw [Direct.easy_eq,Direct.nextGate_eq,hg] at hu
    exact (hu rfl).elim

theorem current (hf : Handles f ts) (h : travel tips f k C w t ≠ 0) :
    CurrentBy ts C := by
  intro T p q hc r he
  have hu := tick_ok h
  rw [tick,pickN_eq,high_eq,if_neg (fun e => (Nat.blt_eq.mp e).not_ge
    (top_le hc.grid.toTrueAt 6 he.1))] at hu
  exact .inl (hf _ _ _ _ hc.grid.toTrueAt r he _ hu)

theorem walks (hf : Handles f ts)
    (run : travel tips f k C w t ≠ 0) (hc : On C T p) (hs : Safe w T p)
    (hk : n ≤ k) (hn : n ≤ 6) (path : T.Reverse A n) (he : A.Envelope 0)
    (hex : ∃ q, Reads A q p) : ∃ q, Reads A q p ∧ verdict ts q := by
  induction n generalizing k T w C t with
  | zero =>
    cases path with
    | start =>
      obtain ⟨q,r⟩ := hex
      exact ⟨q,r,current hf run _ _ _ hc r he⟩
  | succ n ih =>
    obtain ⟨B,x,u,y,v,rfl,s,hl,b⟩ := peel path
    have o : Origin B n := by simpa using Origin.lift b (.base he)
    cases k with
    | zero => omega
    | succ k =>
      have g := canGrow_true s hl o hn (Nat.le_of_succ_le_succ hk) hc
      obtain ⟨i,j,hij,good,h',safe⟩ := masked_down s hl o hn (Nat.le_of_succ_le_succ hk) hc hs
      obtain ⟨u',run'⟩ := visit_child run g hij good
      exact ih run' h' safe (by omega) (by omega) b

end Guided

def traceReplay (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) (tips : ℕ) :=
  !(Nat.beq (Guided.travel tips (rate P J) k C (Prune.prior C) 1) 0)

theorem traceReplay_ok {P : Catalog} {k : ℕ} {C : Cell} {J : Journal} {tips : ℕ}
    (h : traceReplay P k C J tips = true) : LocalBy (keysOf P.packets) k C := by
  have hf : Handles (rate P J) (keysOf P.packets) :=
    (rate_eq P J).symm ▸ Hybrid.read_ok P J
  have run : Guided.travel tips (rate P J) k C (Prune.prior C) 1 ≠ 0 := fun e => by
    rw [traceReplay,e] at h;contradiction
  intro T p hc A n hk hn path he hex
  cases n with
  | zero =>
    cases path with
    | start =>
      obtain ⟨q,r⟩ := hex
      exact ⟨q,r,Guided.current hf run _ _ _ hc r he⟩
  | succ n =>
    have hh : T.Sphere := by
      obtain ⟨B,x,u,y,v,hB,s,_⟩ := peel path
      exact hB.symm ▸ s.sphere_split
    exact Guided.walks hf run hc (Prune.prior_ok hh hc) hk hn path he hex

end T17.Maps.Walk
#print axioms T17.Maps.Walk.traceReplay_ok
