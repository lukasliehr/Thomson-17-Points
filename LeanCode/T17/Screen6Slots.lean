import T17.Screen6Guard
import T17.RankMask

/-! C10. Encode all seventeen neighborhoods once. An intersection and
a packed dot product give the size of each common-neighbor set. -/
noncomputable section
namespace T17.Screen6
open CAP Screen5 Labels

def neighborsWord (q : ℕ) :=
  Fast.addUp 17 fun i =>
    Nat.mul (Rank.Fast.nbr q (vertex i)) (Nat.pow 2 (Nat.mul 136 i))

theorem neighbors_eq (q : ℕ) :
    neighborsWord q = packSum 136 17 (fun i => Rank.Fast.nbr q (vertex i)) :=
  Fast.addUp_eq 17 _

theorem neighbors_lt (q : ℕ) (i : Fin 17) : Rank.Fast.nbr q i < 2^136 :=
  (Rank.Fast.encode_eq (Rank.Fast.bits q i) 17).trans_lt
    (packSum_lt 8 17 _ fun j _ => (Rank.Fast.small q i j).trans (by decide))

theorem neighbors_at (q : ℕ) (i : Fin 17) :
    slot 136 (neighborsWord q) i.val = Rank.Fast.nbr q i :=
  let hv : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  (congrArg (fun z => slot 136 z i.val) (neighbors_eq q)).trans
    ((slot_packSum 136 17 (fun k => Rank.Fast.nbr q (vertex k))
      (fun k _ => neighbors_lt q (vertex k)) i.val i.isLt).trans
       (congrArg (Rank.Fast.nbr q) hv))

def intersections (z : ℕ) (i j : Fin 17) :=
  Rank.Fast.count (Nat.land (slot 136 z i.val) (slot 136 z j.val))

theorem intersections_eq (q : ℕ) (i j : Fin 17) :
    intersections (neighborsWord q) i j = Rank.common q i j :=
  (congrArg₂ (fun x y => Rank.Fast.count (Nat.land x y))
    (neighbors_at q i) (neighbors_at q j)).trans (Rank.Fast.common_eq' q i j)

def pair (strong : Bool) (q slots : ℕ) (i j : Fin 17) (n : ℕ) :=
  if i.val < j.val then
    let k := slot 4 slots (Packed.index i j).val
    Nat.blt k 11 && Nat.beq k
      (if edge q i j then n else if strong && Nat.beq n 1 then 10 else 3+n)
  else true

def fastSlots (strong : Bool) (q slots : ℕ) :=
  frcN (neighborsWord q) fun z =>
    allPairs fun i j => pair strong q slots i j (intersections z i j)

theorem fastSlots_eq (strong : Bool) (q slots : ℕ) :
    fastSlots strong q slots = slotOK strong q slots :=
  (Fast.force (neighborsWord q)
    (fun z => allPairs fun i j => pair strong q slots i j (intersections z i j))).trans
    (congrArg allPairs (funext fun i => funext fun j =>
      congrArg (pair strong q slots i j) (intersections_eq q i j)))

theorem slots_sound {strong : Bool} {q slots : ℕ} (h : fastSlots strong q slots = true) :
    slotOK strong q slots = true :=
  (fastSlots_eq strong q slots).symm.trans h

def fastCheck (a : Instance) :=
  fastSlots a.strong a.graph a.slots &&
    (V34Batch.fast a.ops [V34Batch.initial] && a.ops.all (Fast.Guard.ok cols a.slots))

theorem fast_sound {a : Instance} (h : fastCheck a = true) : a.check = true :=
  let ⟨hs,hp⟩ := Bool.and_eq_true_iff.mp h
  checked (Bool.and_eq_true_iff.mpr ⟨slots_sound hs,hp⟩)

theorem fast_all {L : List Instance} (h : L.all fastCheck = true) :
    L.all Instance.check = true :=
  List.all_eq_true.mpr fun a ha => fast_sound (List.all_eq_true.mp h a ha)

end T17.Screen6
#print axioms T17.Screen6.fast_all
