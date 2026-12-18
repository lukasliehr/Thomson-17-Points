import T17.MapWalkLane
import T17.MapWalkSecond

/-! Equivalent innermost loop for full-depth searches. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


def leafCheck (f : Finish) (S : State) (t : ℕ) :=
  if high S then t else f S t

def minSum (S : State) (k : ℕ) :=
  if high S then lowBound S k
  else if Nat.ble 8 S.four then 12 else if Nat.ble 7 S.four then 11 else 10

def dashKeys (C : Cell) (k : ℕ) :=
  let lo := Nat.add C.sums (Nat.mul (ones 6 289) (Nat.sub 32 (minSum C.state k)))
  let hi := Nat.add C.sums (Nat.mul (ones 6 289) (Nat.sub 32 (ceiling C.state C.marks.head?)))
  Nat.land C.mask (Nat.xor lo hi)

def leanAdmit (S : State) (e : Pair) (L : Marks) (n : ℕ) : Bool :=
  let d := S.degAt e.1
  let r := S.degAt e.2
  let z := shortcutAlt S.M e
  Nat.ble 4 d && Nat.ble 4 r &&
    roomOK S n (Nat.add d r) &&
    (z.1 != z.2) && (Nat.beq (commonMask S.M e.1 e.2) (twoBits z.1 z.2)) &&
    (!adjacent S.M z.1 z.2) &&
    frcN (heatWord S.deg) (fun H => frcN (weighted S H e)
      (fun q => allList (hot S H q) (z::L)))

def stride (C : Cell) (i j : Vertex) : Cell :=
  let d := C.state.drop i j
  ⟨d,unmark C.mask i j,Nat.sub C.sums (Nat.add (cross i) (cross j)),
    (i,j)::shortcutAlt d.M (i,j)::C.marks⟩

def dash (f : Finish) : ℕ → Cell → ℕ → ℕ
  | 0,C,t => leafCheck f C.state t
  | k+1,C,t =>
    foldBits (fun i j u =>
      if leanAdmit (C.state.drop i j) (i,j) C.marks k then dash f k (stride C i j) u else u)
      45 (dashKeys C (k+1)) (leafCheck f C.state t)

theorem leanAdmit_eq (S : State) (e : Pair) (L : Marks) (n : ℕ) :
    leanAdmit S e L n = counted S e L n := by
  simp only [leanAdmit,shortcutAlt_eq,heatWord_eq,force_once,weighted_eq,hot_eq];rfl

theorem dash_eq (f : Finish) (k : ℕ) : dash f k = roll f k := by
  induction k with
  | zero => funext C t; rw [dash,roll,leafCheck,high_eq];rfl
  | succ k ih =>
    funext C t
    rw [dash,roll]
    simp only [leanAdmit_eq,ih,dashKeys,minSum,high_eq,leafCheck,stride,shortcutAlt_eq]
    rfl

def trimTest (n w a b : ℕ) := allBelow (fun i =>
  !(Nat.beq (slot 1 a i) 1) || (Nat.beq (slot 1 b i) 1) ||
    !(Nat.beq (dash noTerminal 6 (rootCell (bigRow (atRow w i))) 1) 0)) n

theorem trimTest_eq (n w a b : ℕ) : trimTest n w a b = secondTest n w a b := by
  simp only [trimTest,dash_eq]; rfl

end T17.Maps.Walk
#print axioms T17.Maps.Walk.trimTest_eq
