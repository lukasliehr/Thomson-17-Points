import T17.MapPriceManyFast

/-! A direct replay using the parallel price tables and guarded domain. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
namespace T17.Maps.Walk.Direct
set_option maxHeartbeats 250000
set_option Elab.async false

def bill (S : State) (k : ℕ) :=
  Price.checkDegree S.deg &&
  frcN (Price.Lit.expandFast S.M) fun z => frcN (Price.dots z) (Price.Lit.check k)

theorem bill_eq (S : State) (k : ℕ) : bill S k = priceMask S k := by
  exact congrArg₂ (fun x f => Price.checkDegree S.deg &&
    frcN x (fun z => frcN (Price.dots z) f)) (Price.Lit.expandFast_eq S.M)
      (funext (Price.Lit.check_eq k))

def evaluate (S : State) (w : ℕ) :=
  let k := Nat.land w 3
  choose (Nat.blt k 3) (bill S k)
    (choose (Nat.beq (Nat.land w 7) 7) (cutPass S.M (readCut (Nat.shiftRight w 3)))
      (fastImage fullIndex S.M (Nat.land (Nat.shiftRight w 3) 4194303) (Nat.shiftRight w 25)))

def take (J : Journal) : Finish :=
  fun S t => frcN (scan J (Nat.sub t 1)) fun w =>
    pickN (evaluate S w) (Nat.add t 1) 0

theorem take_eq (J : Journal) : take J = feed J := by
  have eq : evaluate = directNode :=
    funext fun S => funext fun w =>
      let k := Nat.land w 3
      let rest := choose (Nat.beq (Nat.land w 7) 7) (cutPass S.M (readCut (Nat.shiftRight w 3)))
        (fastImage fullIndex S.M (Nat.land (Nat.shiftRight w 3) 4194303) (Nat.shiftRight w 25))
      congrArg (fun b => choose (Nat.blt k 3) b rest) (bill_eq S k)
  exact (congrArg (fun (test : State → ℕ → Bool) (S : State) (t : ℕ) =>
      frcN (scan J (Nat.sub t 1)) fun w => pickN (test S w) (Nat.add t 1) 0) eq).trans
    (pricedOne_eq J)

def quick (k : ℕ) (C : Cell) (J : Journal) :=
  !(Nat.beq (run (take J) k C (Prune.prior C) 1) 0)

theorem quick_eq (k : ℕ) (C : Cell) (J : Journal) :
    quick k C J = racer k C J := by simp only [quick,take_eq,run_eq,racer]

theorem quick_ok {k : ℕ} {C : Cell} {J : Journal} (h : quick k C J = true) :
    LocalDone k C := racer_ok ((quick_eq _ _ _).symm.trans h)

end T17.Maps.Walk.Direct
#print axioms T17.Maps.Walk.Direct.quick_ok
