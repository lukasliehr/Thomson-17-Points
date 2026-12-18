import T17.MapCutoff
import T17.MapDecodeBank

/-! One slot per non-consecutive pair of positions. The low 18 bits
    give the target index plus one. If the index is zero, the degree
    restrictions must reject that candidate. The other 144 bits are
    the nine 16-bit switching masks. -/
noncomputable section
open CAP CAP.Enum T17.Labels
namespace T17.Maps.Layers

def checkLink (q : Graph) (n : ℕ) (i : Vertex) (R : Ring) : Bool :=
  let m := matrix q
  let row := Nat.shiftRight m (Nat.mul 17 i.val)
  let f := R.order.fwd
  let d := R.d
  Nat.ble 4 d && Nat.blt d n && Nat.beq (pref R 0) 0 &&
  allBelow (fun j =>
    let z := val f j
    Nat.blt z 17 &&
    Nat.beq (val R.order.rev z) j &&
    (Nat.beq (bit row z) 1 == Nat.blt j d) &&
    (!Nat.blt j d ||
     (Nat.beq (bit m (Nat.add (Nat.mul 17 z) (val f (Nat.mod (Nat.succ j) d)))) 1 &&
       Nat.beq (pref R (Nat.succ j)) (Nat.lor (pref R j) (Nat.shiftLeft 1 z))))) 17

def address (s r : Nat) :=
  Nat.add (Nat.div (Nat.mul (Nat.sub r 1) (Nat.sub r 2)) 2) s

def packedSplit (b : Bank) (q : Graph) (n : ℕ) (i : Vertex) (R : Ring) (s r : Nat) : Bool :=
  let word := slot 162 (Nat.shiftRight R.order.rev 85) (address s r)
  let idx := Nat.land 262143 word
  if Nat.beq idx 0 then !bounded q n i R s r
  else match b.lookup (Nat.sub idx 1) with
    | none => false
    | some target => compare q n i R s r target (Nat.shiftRight word 18)

def packing (b : Bank) (q : Graph) (n : ℕ) (i : Vertex) (R : Ring) :=
  checkLink q n i R && allBelow (fun r =>
    allBelow (fun s => !legal R s r || packedSplit b q n i R s r) (Nat.sub r 1)) R.d

def packedRow (b : Bank) (n : Nat) (r : Row) :=
  Decode.valid r.g && allBelow (fun j => match r.rings[j]? with
    | none => false
    | some R => packing b r.g n (vertex j) R) n

variable {q : Graph} {n : Nat} {i : Vertex} {R : Ring}

theorem links_ok (hn : n < 17) (hq : layout q = true) (h : checkLink q n i R = true) :
    cycles q n i R = true ∧ prefixOK R = true := by
  unfold checkLink at h
  dsimp only at h
  obtain ⟨u,c⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨v,pre⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp v
  have hd := (Nat.blt_eq.mp hi).trans hn
  have tests (j : Vertex) := (allBelow_iff _ _).mp c j.val j.isLt
  have ok (j : Vertex) : digit R.order.fwd j < 17 :=
    Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (tests j)).1).1).1
  have e (j : Vertex) : (R.order.fn j).val = digit R.order.fwd j := Nat.mod_eq_of_lt (ok j)
  have back (j : Vertex) : digit R.order.rev (R.order.fn j) = j.val := by
    change val R.order.rev (R.order.fn j).val = _
    rw [e]
    exact Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (tests j)).1).1).2
  have inv (j : Vertex) : applyCode R.order.rev (R.order.fn j) = j :=
    Fin.ext (by rw [applyCode,vertex,back]; exact Nat.mod_eq_of_lt j.isLt)
  have surj := (Finite.injective_iff_surjective (f:=R.order.fn)).mp (Function.LeftInverse.injective inv)
  have valid : R.order.valid = true := by
    unfold Code.valid allV
    refine (allBelow_iff _ _).mpr (fun j _ => ?_)
    obtain ⟨k,hk⟩ := surj (vertex j)
    rw [← hk]
    simp only [Bool.and_eq_true,Nat.blt_eq,beq_iff_eq,inv,back]
    exact ⟨⟨ok _,k.isLt⟩,trivial,trivial⟩
  have succ (j : ℕ) (hj : j < R.d) :
      edge q (R.order.fn (vertex j)) (R.order.fn (vertex ((j+1)%R.d))) = true ∧
      Nat.beq (pref R (Nat.succ j)) (Nat.lor (pref R j)
        (Nat.shiftLeft 1 (digit R.order.fwd (vertex j)))) = true := by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp c j (hj.trans hd))).2).resolve_left
        (by rw [Nat.blt_eq.mpr hj];decide))
    have eq (k : ℕ) (hk : k < 17) : (R.order.fn (vertex k)).val = val R.order.fwd k :=
      by rw [e]; change val _ (vertex k).val = _; rw [show (vertex k).val = k from Nat.mod_eq_of_lt hk]
    constructor
    · rw [← layout_bit hq,eq _ (hj.trans hd),eq _ ((Nat.mod_lt _ (by omega)).trans hd),← bit_iff]
      exact a
    · rw [show digit R.order.fwd (vertex j) = val R.order.fwd j from (e _).symm.trans (eq _ (hj.trans hd))]
      exact b
  have row (j : Vertex) : edge q i (R.order.fn j) = Nat.blt j.val R.d := by
    rw [← layout_bit hq,e,← Nat.testBit_shiftRight,← bit_iff]
    exact eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (tests j)).1).2
  refine ⟨?_,Bool.and_eq_true_iff.mpr ⟨pre,(allBelow_iff _ _).mpr fun j hj => (succ _ hj).2⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨valid,lo⟩,hi⟩,
     (allBelow_iff _ _).mpr (fun _ _ => beq_iff_eq.mpr (row _))⟩,
    (allBelow_iff _ _).mpr fun j hj => (succ _ hj).1⟩
end T17.Maps.Layers

