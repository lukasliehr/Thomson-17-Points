import T17.MapWalkTurbo
/-! If a deletion starts at zero excess and all new degrees lie in
4 through 7, the only remaining count test is the number of degree-4
vertices. This identity holds even for cells with arbitrary data. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels T17.Screen5 Finset
namespace T17.Maps.Walk.Direct

def shortMarks (S : State) (e z : Pair) (L : Marks) :=
  let q := priority S e.1 e.2
  List.rec (motive := fun _ : Marks => Bool) true
    (fun x _ go => choose (coolX S (temp S.deg) q e x) go false) (z::L)

def lowGate (S : State) (e : Pair) (L : Marks) :=
  let m := commonMask S.M e.1 e.2
  let u := sat m
  let z := endpointsH u
  choose (Nat.beq (Nat.add m 1) (Nat.shiftRight u 9))
    (choose (adjacent S.M z.1 z.2) false (shortMarks S e z L))
    false

def easy (A S : State) (e : Pair) (L : Marks) (k : ℕ) :=
  choose (Nat.beq A.ex 0)
    (choose (flat S.deg)
      (choose (Nat.ble S.four 8) (lowGate S e L) false)
      (nextGate S e L k)) (nextGate S e L k)


theorem room_zero {S : State} (h : S.ex = 0) (n d : ℕ) :
    roomOK S n d = Nat.ble S.four 8 := by
  apply Bool.eq_iff_iff.mpr
  simp only [roomOK,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,h,Nat.add_eq,Nat.add_zero]
  omega

theorem lowGate_eq {S : State} (h : flat S.deg = true) (hz : S.ex = 0)
    (e : Pair) (L : Marks) (n : ℕ) :
    nextGate S e L n = choose (Nat.ble S.four 8) (lowGate S e L) false := by
  have a : Nat.ble 4 (S.degAt e.1) = true :=
    Nat.ble_eq.mpr (degree_range h e.1 e.1.isLt).1
  have b : Nat.ble 4 (S.degAt e.2) = true :=
    Nat.ble_eq.mpr (degree_range h e.2 e.2.isLt).1
  simp only [nextGate,a,b,room_zero hz,lowGate,testsY,h,shortMarks]
  rfl

theorem easy_eq (A : State) (i j : Vertex) (L : Marks) (k : ℕ) :
    easy A (A.drop i j) (i,j) L k = nextGate (A.drop i j) (i,j) L k := by
  rw [easy,choose_eq]
  split
  · rename_i hz
    rw [choose_eq]
    split
    · have hd : (A.drop i j).ex = 0 := by
        simp only [State.drop,Nat.sub_eq,Nat.eq_of_beq_eq_true hz,Nat.zero_sub]
      exact (lowGate_eq ‹_› hd (i,j) L k).symm
    · rfl
  · rfl

def narrowBranch (call : Cell → ℕ → ℕ → ℕ) (k : ℕ) (C : Cell) (w : ℕ)
    (i j : Vertex) (u : ℕ) :=
  let d := C.state.drop i j
  pickN (easy C.state d (i,j) C.marks k)
    (call (step C d i j) (Nat.lor w (blocks d i j)) u) u

theorem narrowBranch_eq : narrowBranch = nextBranch := by
  funext call k C w i j u
  simp only [narrowBranch,easy_eq,nextBranch]

end T17.Maps.Walk.Direct

namespace T17.Maps.Walk
open Prune

def narrowRun (f : Finish) : ℕ → Cell → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Cell → ℕ → ℕ → ℕ)
    (fun C _ t => leafCheck f C.state t)
    (fun k rec C w t =>
      let a := leafCheck f C.state t
      pickN (canGrow C (k+1))
        (Direct.fold (Direct.narrowBranch rec k C w) 45 (omitBits (dashKeys C (k+1)) w) a) a)

theorem narrowRun_eq (f : Finish) : narrowRun f = Hybrid.run f := by
  simp only [narrowRun,Direct.narrowBranch_eq,Direct.nextBranch_eq,Hybrid.run]

def narrowReplay (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) :=
  !(Nat.beq (narrowRun (rate P J) k C (prior C) 1) 0)

theorem narrowReplay_eq (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) :
    narrowReplay P k C J = budgetReplay P k C J := by
  simp only [narrowReplay,narrowRun_eq,budgetReplay]

theorem narrowReplay_ok {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : narrowReplay P k C J = true) :
    LocalBy (keysOf P.packets) k C := budgetReplay_ok ((narrowReplay_eq P k C J).symm.trans h)

end T17.Maps.Walk
#print axioms T17.Maps.Walk.narrowReplay_ok
