import T17.Screen6HullDomain
import T17.Screen6HullTypes
import T17.PackedGuardBatch

/-! C10. A closed plan on any selected degree-five hull bounds the
energy of every admissible configuration in its product domain. -/
noncomputable section
namespace T17.PriceHull
open CAP Packed

variable {Y : Config}

theorem valid_plan {slots : ℕ} {ops : List (Trees.Op ℕ)}
    (hs : slotOK slots = true)
    (hc : (Fast.Catalog.mk cols slots).accepted ops = true)
    (ha : admissible Y) (hd : InDomain slots Y) : U < energy Y :=
  let t : Ticket := ⟨slots,slot_sound hs⟩
  have hz : domain t Y := fun p => by
    simpa only [Ticket.cell, t, gram, (Screen5.index_unpair p).2] using
      hd (unpair p).1 (unpair p).2 (Screen5.index_unpair p).1
  Fast.Catalog.ordinary_bound (table_sound t) ha
    (by simpa only [V34Batch.box_initial] using domain_root ha hz) (ops := ops) hc

namespace Instance
def check (a : Instance) : Bool :=
  slotOK a.slots &&
  (V34Batch.fast a.ops [V34Batch.initial] &&
   a.ops.all (Fast.Guard.ok cols a.slots))

theorem valid {a : Instance} (h : a.check = true)
    (ha : admissible Y) (hd : InDomain a.slots Y) : U < energy Y :=
  let ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hb,hp⟩ := Bool.and_eq_true_iff.mp hc
  valid_plan (ops := a.ops) hs (Fast.Guard.pass hb (Fast.Guard.all_good hp)) ha hd

end Instance

theorem exclude {L : List Instance} (ok : L.all Instance.check = true)
    {a : Instance} (hm : a ∈ L)
    (ha : admissible Y) (hd : InDomain a.slots Y) : U < energy Y :=
  Instance.valid (List.all_eq_true.mp ok a hm) ha hd

theorem single {slots n : ℕ} (h : Instance.check ⟨slots,[.price n]⟩ = true)
    (ha : admissible Y) (hd : InDomain slots Y) : U < energy Y :=
  Instance.valid h ha hd

end T17.PriceHull
#print axioms T17.PriceHull.Instance.valid
