import T17.MapWalkDirectRun

/-! A direct journal reader. Every fetched word is interpreted by the
same terminal predicates as in the non-packed traversal. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
namespace T17.Maps.Walk.Direct

def scan : Journal → ℕ → ℕ :=
  Journal.rec (motive := fun _ => ℕ → ℕ)
   (fun p t => slot 2 p t)
   (fun codes data t =>
     let p := slot 10 codes t
     let k := Nat.land p 3
     pickN (Nat.blt k 3) k (Nat.add 3 (Nat.shiftLeft (slot 168 data (Nat.shiftRight p 2)) 2)))
   (fun k _ _ g h t => pickN (Nat.blt t k) (g t) (h (Nat.sub t k)))

def directNode (S : State) (w : ℕ) :=
  let k := Nat.land w 3
  choose (Nat.blt k 3) (priceMask S k)
    (choose (Nat.beq (Nat.land w 7) 7) (cutPass S.M (readCut (Nat.shiftRight w 3)))
      (fastImage fullIndex S.M (Nat.land (Nat.shiftRight w 3) 4194303) (Nat.shiftRight w 25)))

def pricedOne (J : Journal) : Finish :=
  fun S t => frcN (scan J (Nat.sub t 1)) fun w =>
    pickN (directNode S w) (Nat.add t 1) 0

theorem scan_eq (J : Journal) : scan J = J.lookup := by
  induction J with
  | small prices => rfl
  | batch codes data =>
    funext t
    simp only [scan,Journal.lookup,pickN_eq]
  | split k a b ha hb =>
    funext t
    rw [Journal.lookup,←ha,←hb]
    exact pickN_eq _ _ _

theorem directNode_eq (S : State) (w : ℕ) : directNode S w = solveNode S w := by
  simp only [directNode,choose_eq,solveNode]

theorem pricedOne_eq (J : Journal) : pricedOne J = feed J := by
  funext S t
  simp only [pricedOne,force_once,scan_eq,pickN_eq,directNode_eq,feed]

def check (k : ℕ) (C : Cell) (J : Journal) :=
  !(Nat.beq (run (pricedOne J) k C (Prune.prior C) 1) 0)

theorem check_eq (k : ℕ) (C : Cell) (J : Journal) :
    check k C J = racer k C J := by rw [check,pricedOne_eq,run_eq,racer]

theorem check_ok {k : ℕ} {C : Cell} {J : Journal} (h : check k C J = true) :
    LocalDone k C := racer_ok ((check_eq _ _ _).symm.trans h)

end T17.Maps.Walk.Direct
#print axioms T17.Maps.Walk.Direct.check_ok
