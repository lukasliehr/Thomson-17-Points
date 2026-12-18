import T17.MapWalkDirectHeat
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
namespace T17.Maps.Walk.Direct

def penalty (M H : ℕ) (e : Pair) :=
  Nat.add (temperature M H e.1) (temperature M H e.2)

def coolX (S : State) (H best : ℕ) (e z : Pair) : Bool :=
  let other := priority S z.1 z.2
  choose (Nat.blt best other) true
   (choose (Nat.beq (countWord (commonMask S.M z.1 z.2)) 2)
    (choose (Nat.beq best other)
      (Nat.ble (penalty S.M H e) (penalty S.M H z)) false) true)

def testsY (S : State) (e z : Pair) (L : Marks) : Bool :=
  let q := priority S e.1 e.2
  choose (flat S.deg)
    (List.rec (motive := fun _ : Marks => Bool) true
      (fun x _ go => choose (coolX S (temp S.deg) q e x) go false) (z::L))
    (testsX S e z L)


theorem coolX_eq {S : State} (h : flat S.deg = true) (e : Pair) :
    coolX S (temp S.deg) (priority S e.1 e.2) e =
      cheapX S (priority S e.1 e.2) e := by
  funext z
  simp only [coolX,cheapX,choose_eq,temp_eq h]
  split
  · rfl
  split
  · split
    · rename_i he
      have eq := Nat.eq_of_beq_eq_true he
      rw [weighted,weighted,eq]
      apply Bool.eq_iff_iff.mpr
      simp only [Nat.ble_eq,Nat.add_eq,penalty,Nat.add_le_add_iff_left]
    · rfl
  · rfl

theorem testsY_eq (S : State) (e z : Pair) (L : Marks) :
    testsY S e z L = testsX S e z L := by
  rw [testsY,choose_eq]
  split
  · rename_i h
    rw [coolX_eq h,testsX,choose_eq,if_pos (flat_low14 h)]
  · rfl

def nextGate (S : State) (e : Pair) (L : Marks) (n : ℕ) : Bool :=
  let d := S.degAt e.1
  let r := S.degAt e.2
  let m := commonMask S.M e.1 e.2
  let u := sat m
  let z := endpointsH u
  choose (Nat.ble 4 d)
   (choose (Nat.ble 4 r)
    (choose (roomOK S n (Nat.add d r))
     (choose (Nat.beq (Nat.add m 1) (Nat.shiftRight u 9))
      (choose (adjacent S.M z.1 z.2) false (testsY S e z L))
      false) false) false) false


theorem nextGate_eq (S : State) (e : Pair) (L : Marks) (n : ℕ) :
    nextGate S e L n = fastGate S e L n := by
  simp only [nextGate,fastGate,testsY_eq]

def nextBranch (call : Cell → ℕ → ℕ → ℕ) (k : ℕ) (C : Cell) (w : ℕ)
    (i j : Vertex) (u : ℕ) :=
  let d := C.state.drop i j
  pickN (nextGate d (i,j) C.marks k)
    (call (step C d i j) (Nat.lor w (blocks d i j)) u) u

theorem nextBranch_eq : nextBranch = branch := by
  funext call k C w i j u
  simp only [nextBranch,nextGate_eq,branch]

end T17.Maps.Walk.Direct
#print axioms T17.Maps.Walk.Direct.nextBranch_eq
