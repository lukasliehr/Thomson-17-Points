import T17.PackedGuardBatch
import T17.Screen5Proof

/-! C10. The faster leaf tests imply the ordinary exact checker. -/
namespace T17.Screen6
open Screen5
noncomputable section

def affordable (a : Instance) : Bool :=
  slotOK a.strong a.graph a.slots &&
    (V34Batch.fast a.ops [V34Batch.initial] && a.ops.all (Fast.Guard.ok cols a.slots))

theorem checked {a : Instance} (h : affordable a = true) : a.check = true :=
  let ⟨hs,ho⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hb,hp⟩ := Bool.and_eq_true_iff.mp ho
  Bool.and_eq_true_iff.mpr ⟨hs,Fast.Guard.pass hb (Fast.Guard.all_good hp)⟩

theorem checked_all {L : List Instance} (h : L.all affordable = true) :
    L.all Instance.check = true :=
  List.all_eq_true.mpr fun a ha => checked (List.all_eq_true.mp h a ha)

end
end T17.Screen6
#print axioms T17.Screen6.checked_all
