import T17.MapWalkHeat

/-! Force each packed quantity to a numeral before handing it to the
next operation. This preserves the original transparent replay function. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


theorem force_once {α : Type} (n : ℕ) (f : ℕ → α) : frcN n f = f n := rfl

def forcedState {α : Type} (S : State) (F : State → α) :=
  frcN S.M fun m => frcN S.deg fun d => frcN S.pop fun p =>
  frcN S.four fun c => frcN S.ex fun e => F ⟨m,d,p,c,e⟩

def forcedCell {α : Type} (C : Cell) (F : Cell → α) :=
  forcedState C.state fun s => frcN C.mask fun m => frcN C.sums fun w =>
    F ⟨s,m,w,C.marks⟩

theorem force_cell {α : Type} (C : Cell) (F : Cell → α) :
    forcedCell C F = F C := rfl

theorem force_state {α : Type} (S : State) (F : State → α) :
    forcedState S F = F S := rfl

def hot (S : State) (H best : ℕ) (e : Pair) :=
  !(Nat.beq (countWord (commonMask S.M e.1 e.2)) 2) ||
    Nat.ble best (weighted S H e)

theorem hot_eq (S : State) (best : ℕ) : hot S (heat S) best = admitted S best := by
  funext e
  rw [hot, weighted_eq]; rfl

def hotTest (S : State) (e : Pair) (L : Marks) (n : ℕ) : Bool :=
  let d := S.degAt e.1
  let r := S.degAt e.2
  let z := alternate S.M e
  Nat.ble 4 d && Nat.ble 4 r &&
    roomOK S n (Nat.add d r) &&
    (z.1 != z.2) && (Nat.beq (commonMask S.M e.1 e.2) (twoBits z.1 z.2)) &&
    (!adjacent S.M z.1 z.2) &&
    frcN (heat S) (fun H => frcN (weighted S H e)
      (fun q => allList (hot S H q) (z::L)))

theorem hotTest_eq (S : State) (e : Pair) (L : Marks) (n : ℕ) :
    hotTest S e L n = counted S e L n := by
  simp only [hotTest,force_once,weighted_eq,hot_eq]; rfl

def forcedFold (f : Vertex → Vertex → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun bits t => if Nat.beq bits 0 then t else 0)
    (fun _ go bits t => frcN t fun v => frcN bits fun b =>
      if Nat.beq v 0 then 0 else
      if Nat.beq b 0 then v else
      frcN (bl11 b) fun z => frcN (Nat.div z 6) fun k =>
        go (Nat.xor b (Nat.shiftLeft 1 z)) (f (vertex (Nat.div k 17)) (vertex k) v))

theorem forcedFold_eq (f : Vertex → Vertex → ℕ → ℕ) : forcedFold f = foldBits f := rfl

def quick (f : Finish) : ℕ → Cell → ℕ → ℕ
  | 0,C,t => accept f C.state t
  | k+1,C,t => forcedCell C fun D =>
    forcedFold (fun i j u =>
      forcedState (D.state.drop i j) fun s =>
        if hotTest s (i,j) D.marks k then quick f k
          ⟨s,unmark D.mask i j,Nat.sub D.sums (Nat.add (cross i) (cross j)),
            fresh s.M (i,j) ++ D.marks⟩ u else u)
      45 (D.keys (k+1)) (accept f D.state t)

theorem quick_eq (f : Finish) (k : ℕ) : quick f k = roll f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext C t
    rw [quick,roll,force_cell,forcedFold_eq]
    simp only [force_state,hotTest_eq,ih]
    rfl

end T17.Maps.Walk
