import T17.MapWalkPair

/-! Direct recursors for the C09 priority test and a certified two-neighbour table. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
namespace T17.Maps.Walk.Direct

def choose (p yes no : Bool) := Bool.rec (motive := fun _ => Bool) no yes p

def cheapX (S : State) (best : ℕ) (e z : Pair) : Bool :=
  let other := priority S z.1 z.2
  choose (Nat.blt best other) true
   (choose (Nat.beq (countWord (commonMask S.M z.1 z.2)) 2)
    (choose (Nat.beq best other)
      (let H := heatWord S.deg
       Nat.ble (weighted S H e) (weighted S H z)) false) true)

def testsX (S : State) (e z : Pair) (L : Marks) : Bool :=
  let q := priority S e.1 e.2
  choose (low14 S.deg)
    (List.rec (motive := fun _ : Marks => Bool) true
      (fun x _ go => choose (cheapX S q e x) go false) (z::L))
    (allList (hot S (heatWord S.deg) (weighted S (heatWord S.deg) e)) (z::L))


def fastGate (S : State) (e : Pair) (L : Marks) (n : ℕ) : Bool :=
  let d := S.degAt e.1
  let r := S.degAt e.2
  let m := commonMask S.M e.1 e.2
  let u := sat m
  let z := endpointsH u
  choose (Nat.ble 4 d)
   (choose (Nat.ble 4 r)
    (choose (roomOK S n (Nat.add d r))
     (choose (Nat.beq (Nat.add m 1) (Nat.shiftRight u 9))
      (choose (adjacent S.M z.1 z.2) false (testsX S e z L))
      false) false) false) false

theorem choose_eq (p y n : Bool) : choose p y n = if p then y else n := by cases p <;> rfl
theorem choose_and (p y : Bool) : choose p y false = (p && y) := by cases p <;> rfl
theorem choose_not (p n : Bool) : choose p false n = (!p && n) := by cases p <;> rfl

theorem cheapX_eq (S : State) (q : ℕ) (e : Pair) :
    cheapX S q e = cheapCompare S q e := by
  funext z
  simp only [cheapX,cheapCompare,choose_and]
  simp only [choose_eq]

theorem testsX_eq (S : State) (e z : Pair) (L : Marks) :
    testsX S e z L = tests S e z L := by
  simp only [testsX,tests,choose_and,cheapX_eq,allList]
  simp only [choose_eq]

theorem fastGate_eq (S : State) (e : Pair) (L : Marks) (n : ℕ) :
    fastGate S e L n = cheapAdmit S e L n := by
  let m := commonMask S.M e.1 e.2
  have x : shortcutAlt S.M e = (first m,second m) := shortcutAlt_eq _ _
  apply Bool.eq_iff_iff.mpr
  simp only [fastGate,cheapAdmit,choose_and,choose_not,testsX_eq,
    Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,Nat.beq_eq]
  constructor
  · rintro ⟨a,b,c,d,k,l⟩
    have q := tag_ok (m := m) (Nat.beq_eq.mpr d)
    rw [x,← q.1]
    exact ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,q.2.1⟩,q.2.2⟩,k⟩,l⟩
  · rintro ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,u⟩,v⟩,k⟩,l⟩
    have y : valid m = true := (congrArg valid v).trans (fromPair _ _ u)
    have q := tag_ok y
    rw [x,←q.1] at k l
    exact ⟨a,b,c,Nat.beq_eq.mp y,k,l⟩

end T17.Maps.Walk.Direct
#print axioms T17.Maps.Walk.Direct.fastGate_eq
