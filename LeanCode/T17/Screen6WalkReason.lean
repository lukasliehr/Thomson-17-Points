import T17.Screen6WalkTrace
import T17.MapWalkReason

/-! Version for the two-bit reason journal. The accepted witness, including
every reason, is interpreted identically to Reasons.travel. -/
noncomputable section
open CAP T17.Labels T17.Screen5
namespace T17.Maps.Walk
open Prune KeyProbe
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option Elab.async false

def keyedTick (P : Catalog) (J : Journal) (S : State) (t : ℕ) :=
  pickN (high S) (Nat.add t 65536)
    (frcN (Direct.scan J (Nat.shiftRight t 16)) fun w =>
      pickN (decideSide bind bind bind P S w (tag S.M)) (Nat.add t 65536) 0)

theorem keyed_tick_eq (P : Catalog) (J : Journal) :
    keyedTick P J = Reasons.tick P J :=
  let f := fun p q m : Binder => fun (S : State) (t : ℕ) =>
    pickN (high S) (Nat.add t 65536)
      (frcN (Direct.scan J (Nat.shiftRight t 16)) fun w =>
        pickN (decideSide p q m P S w (tag S.M)) (Nat.add t 65536) 0)
  let e := bind_free.trans force_free.symm
  let h₁ := congrArg (fun p => f p bind bind) e
  let h₂ := congrArg (fun p => f force p bind) e
  let h₃ := congrArg (fun p => f force force p) bind_free
  h₁.trans (h₂.trans h₃)

def keyedTravel (tips : ℕ) (tick : State → ℕ → ℕ) : ℕ → Cell → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Cell → ℕ → ℕ → ℕ)
    (fun C _ t => tick C.state t)
    (fun k rec C w t =>
      let a := tick C.state t
      pickN (canGrow C (k+1))
        (Direct.fold (Reasons.routed tips rec k C w) 45 (omitBits (dashKeys C (k+1)) w) a) a)

def keyedReason (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) (tips : ℕ) :=
  !(Nat.beq (keyedTravel tips (keyedTick P J) k C (prior C) 1) 0)

theorem keyedReason_ok {P : Catalog} {k : ℕ} {C : Cell} {J : Journal} {tips : ℕ}
    (h : keyedReason P k C J tips = true) : LocalBy (keysOf P.packets) k C :=
  reasonReplay_ok (P:=P) (k:=k) (C:=C) (J:=J) (tips:=tips)
    ((congrArg (fun f => !(Nat.beq (keyedTravel tips f k C (prior C) 1) 0))
      (keyed_tick_eq P J)).symm.trans h)

end T17.Maps.Walk
#print axioms T17.Maps.Walk.keyedReason_ok
