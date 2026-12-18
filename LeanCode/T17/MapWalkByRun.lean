import T17.MapWalkHybrid
import CAPNumeral.Hex

/-! Verified selective live catalog. Every surviving match is routed directly
to an entry in the chosen catalog. Price and cut proofs have no target premise. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels T17.Screen5 Finset
namespace T17.Maps.Walk
open Prune

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}
variable {C : Cell} {t : ℕ} {f : Finish} {P : Catalog} {J : Journal} {ts : List Graph}

theorem universal (hf : Handles f ts)
    (run : boundedRun f k C w t ≠ 0) (hc : On C T p) (hs : Safe w T p)
    (hk : n ≤ k) (hn : n ≤ 6) (path : T.Reverse A n) (he : A.Envelope 0)
    (hex : ∃ q, Reads A q p) : ∃ q, Reads A q p ∧ verdict ts q := by
  induction n generalizing k T w C t with
  | zero =>
    cases path with
    | start =>
      obtain ⟨q,r⟩ := hex
      have hu := bounded_root run
      rw [leafCheck,high_eq,if_neg (fun e => (Nat.blt_eq.mp e).not_ge
        (top_le hc.grid.toTrueAt 6 he.1))] at hu
      exact ⟨q,r,.inl (hf _ _ _ _ hc.grid.toTrueAt r he _ hu)⟩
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


def replayBy (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) :=
  !(Nat.beq (Hybrid.run (Hybrid.readJournal P J) k C (Prune.prior C) 1) 0)

theorem replayBy_ok (h : replayBy P k C J = true) : LocalBy (keysOf P.packets) k C := by
  rw [replayBy,Hybrid.run_eq] at h
  have run : Prune.boundedRun (Hybrid.readJournal P J) k C (Prune.prior C) 1 ≠ 0 := fun e => by
    rw [e] at h;contradiction
  intro T p hc A n hk hn path he hex
  cases n with
  | zero =>
    cases path with
    | start =>
      obtain ⟨q,r⟩ := hex
      have hu := Prune.bounded_root run
      rw [leafCheck,high_eq,if_neg (fun e => (Nat.blt_eq.mp e).not_ge
        (top_le hc.grid.toTrueAt 6 he.1))] at hu
      exact ⟨q,r,.inl (Hybrid.read_ok P J _ _ _ _ hc.grid.toTrueAt r he _ hu)⟩
  | succ n =>
    have hh : T.Sphere := by
      obtain ⟨B,x,u,y,v,hB,s,_⟩ := peel path
      exact hB.symm ▸ s.sphere_split
    exact universal (Hybrid.read_ok P J) run hc (Prune.prior_ok hh hc) hk hn path he hex

def joinBy (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) (xs : List Pair) :=
  !(Nat.beq (leafCheck (Hybrid.readJournal P J) C.state 1) 0) && includes C k xs

theorem joinBy_ok {xs : List Pair} (h : joinBy P k C J xs = true)
    (hxs : ListBy (keysOf P.packets) k C xs) : LocalBy (keysOf P.packets) (k+1) C := by
  obtain ⟨e,hi⟩ := Bool.and_eq_true_iff.mp h
  exact .join (CurrentBy.ofHandles (Hybrid.read_ok P J)
    (fun he => by rw [he] at e;contradiction)) hi hxs

theorem frontBy {k : ℕ} {C : Cell} {J : Journal} (h : replayBy fullIndex k C J = true) :
    LocalBy allFront k C := by
  have hp := replayBy_ok h
  rw [index_correct] at hp
  exact hp

theorem frontJoin {k : ℕ} {C : Cell} {J : Journal} {xs : List Pair}
    (h : joinBy fullIndex k C J xs = true) (hxs : ListBy allFront k C xs) :
    LocalBy allFront (k+1) C := by
  rw [← index_correct] at hxs ⊢
  exact joinBy_ok h hxs

end T17.Maps.Walk
#print axioms T17.Maps.Walk.replayBy_ok
#print axioms T17.Maps.Walk.joinBy_ok
