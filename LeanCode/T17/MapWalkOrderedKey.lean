import T17.MapWalkOrderedHint
import T17.MapWalkKeyed

/-! Preserve the verified terminal cache while consuming the full trial address. -/
noncomputable section
open CAP T17.Labels T17.Screen5
namespace T17.Maps.Walk
open Prune

def addressed (tips : ℕ) (tick : State → ℕ → ℕ) : ℕ → Cell → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Cell → ℕ → ℕ → ℕ)
    (fun C _ t => tick C.state t)
    (fun k rec C w t =>
      let a := tick C.state t
      pickN (canGrow C (k+1))
        (Hinted.consume tips (Hinted.routed tips rec k C w)
          45 (omitBits (dashKeys C (k+1)) w) a) a)

def orderedWord (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) (tips : ℕ) :=
  !(Nat.beq (addressed tips (keyedTick P J) k C (prior C) 1) 0)

theorem orderedWord_ok {P : Catalog} {k : ℕ} {C : Cell} {J : Journal} {tips : ℕ}
    (h : orderedWord P k C J tips = true) : LocalBy (keysOf P.packets) k C :=
  wordReplay_ok (P := P) (k := k) (C := C) (J := J) (tips := tips)
    ((congrArg (fun f => !(Nat.beq (addressed tips f k C (prior C) 1) 0))
      (keyed_tick_eq P J)).symm.trans h)

end T17.Maps.Walk
#print axioms T17.Maps.Walk.orderedWord_ok
