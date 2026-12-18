import T17.Screen5Types
import T17.Screen5Domain
import CAP.Enum.ListSound

/-! C10. Both single boxes and subdivision trees use the same slot
correspondence and exact degree-five price checker. -/
noncomputable section
namespace T17.Screen5
open Trees Packed CAP

def slotOK (strong : Bool) (q slots : ℕ) : Bool :=
  Labels.allPairs fun i j =>
    if i.val < j.val then
      let k := slot 4 slots (index i j).val
      Nat.blt k 11 && Nat.beq k (select strong q i j)
    else true

theorem slot_sound {strong : Bool} {q slots : ℕ}
    (h : slotOK strong q slots = true) : Tests strong q slots :=
  fun i j hij => by
    have he := Labels.allPairs_sound (show Labels.allPairs _ = true from h) i j
    simpa only [if_pos (show i.val < j.val from hij), Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] using he

structure Instance where
  graph : ℕ
  strong : Bool
  slots : ℕ
  ops : List (Op ℕ)

namespace Instance
def check (a : Instance) : Bool :=
  slotOK a.strong a.graph a.slots && (Fast.Catalog.mk cols a.slots).accepted a.ops

theorem valid {a : Instance} (h : a.check = true) {Y : Config}
    (ha : admissible Y) (hd : InDomain a.strong a.graph Y) : U < energy Y :=
  let ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp h
  let hx := lookup (slot_sound hh)
  let t : Ticket := ⟨a.slots,fun i => (hx i).1⟩
  have he (p : Trees.Pair) : t.cell p =
      Fin.ofNat 11 (select a.strong a.graph (unpair p).1 (unpair p).2) :=
    congrArg (Fin.ofNat 11) (hx p).2
  have hz : domain t Y := fun p => by
    rw [he]
    exact hd _ _ (index_unpair p).1
  Fast.Catalog.ordinary_bound (table_sound t) ha
    (by simpa only [V34Batch.box_initial] using domain_root ha hz) (ops := a.ops) ht

end Instance

def Keys (xs : List Instance) := xs.map Instance.graph

def Pass (Y : Config) (q : ℕ) : Prop := ∀ strong, InDomain strong q Y

theorem exclude {L : List Instance} (ok : L.all Instance.check = true) {q : ℕ}
    (hq : q ∈ Keys L) {Y : Config} (ha : admissible Y) (hd : Pass Y q) : U < energy Y :=
  let ⟨a,he,eq⟩ := List.mem_map.mp hq
  Instance.valid (List.all_eq_true.mp ok a he) ha (eq.symm ▸ hd a.strong)

end T17.Screen5
#print axioms T17.Screen5.exclude

