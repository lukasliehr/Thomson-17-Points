import T17.Screen6WalkNarrow
import T17.MapWalkTrace

/-! Tagging the packed row temporaries changes neither the journal cursor
nor the meaning of a successful hinted replay. -/
noncomputable section
open CAP T17.Labels T17.Screen5
namespace T17.Maps.Walk
open Prune KeyProbe
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
set_option Elab.async false

def keyedFinish (P : Catalog) (J : Journal) := KeyProbe.read bind bind bind byWord P J

theorem keyed_eq (P : Catalog) (J : Journal) : keyedFinish P J = rate P J :=
  let e := bind_free.trans force_free.symm
  let h₁ := congrArg (fun p => KeyProbe.read p bind bind byWord P J) e
  let h₂ := congrArg (fun p => KeyProbe.read force p bind byWord P J) e
  let h₃ := congrArg (fun p => KeyProbe.read force force p byWord P J) bind_free
  h₁.trans (h₂.trans (h₃.trans (read_eq byWord P J)))

def keyedTrace (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) (tips : ℕ) :=
  !(Nat.beq (Guided.travel tips (keyedFinish P J) k C (prior C) 1) 0)

theorem keyedTrace_ok {P : Catalog} {k : ℕ} {C : Cell} {J : Journal} {tips : ℕ}
    (h : keyedTrace P k C J tips = true) : LocalBy (keysOf P.packets) k C :=
  traceReplay_ok (P:=P) (k:=k) (C:=C) (J:=J) (tips:=tips)
    ((congrArg (fun f => !(Nat.beq (Guided.travel tips f k C (prior C) 1) 0))
      (keyed_eq P J)).symm.trans h)

theorem keyedReplay_ok {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : runAt id bind bind bind byWord P k C J = true) :
    LocalBy (keysOf P.packets) k C := WordRun h

end T17.Maps.Walk
#print axioms T17.Maps.Walk.keyedTrace_ok
#print axioms T17.Maps.Walk.keyedReplay_ok
