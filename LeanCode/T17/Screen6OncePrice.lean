import T17.Screen6OnceSound
import T17.Screen6PriceRoot
import T17.Screen5Link

noncomputable section
namespace T17.Screen6.Once
open CAP Screen5
set_option maxRecDepth 13000
set_option maxHeartbeats 1000000

def check (a : Instance) : Bool :=
  !a.strong &&
  (slotsOK a.graph a.slots &&
  (V34Batch.fast a.ops [V34Batch.initial] &&
    a.ops.all (Speed.verify (PriceRoot.kernel a.slots) PriceRoot.mask PriceRoot.word)))

theorem sound {a : Instance} (h : check a = true) : a.check = true :=
  let ⟨hs,hv⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hg,ht⟩ := Bool.and_eq_true_iff.mp hv
  let ⟨hb,hp⟩ := Bool.and_eq_true_iff.mp ht
  have hs' : a.strong = false := (Bool.not_eq_true' _).mp hs
  have he : slotOK a.strong a.graph a.slots = true := hs'.symm ▸ slots_sound hg
  Bool.and_eq_true_iff.mpr ⟨he, Fast.Guard.pass hb (PriceRoot.verify hp)⟩

theorem all {L : List Instance} (h : L.all check = true) : L.all Instance.check = true :=
  List.all_eq_true.mpr fun a ha => sound (List.all_eq_true.mp h a ha)

theorem route {w : ℕ × ℕ} {r : List Instance} {rest : List ℕ}
    (he : blockKeys w = rest ++ Keys r) :
    ∀ q ∈ blockKeys w, q ∈ rest ∨ q ∈ Keys r ∨ q ∈ Keys Screen6.rows :=
  fun q hq =>
    have hh : q ∈ rest ++ Keys r := he ▸ hq
    (List.mem_append.mp hh).imp_right Or.inl

end T17.Screen6.Once
#print axioms T17.Screen6.Once.all
