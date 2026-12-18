import T17.Screen6PositiveAlt

noncomputable section
namespace T17.Screen6.Pos
open CAP Fast Speed Screen5
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000

def fee (s n : ℕ) :=
  Nat.beq (Nat.land (Catalog.window n) PriceRoot.mask) PriceRoot.word &&
    frcN (Catalog.hints n) fun h => frcN (Catalog.factors n) (passes s h)

theorem force2 (f : ℕ → ℕ → Bool) (h z : ℕ) :
    (frcN h fun v => frcN z (f v)) = f h z := rfl

theorem fee_sound {s n : ℕ} (h : fee s n = true) :
    Speed.checked (PriceRoot.kernel s) PriceRoot.mask PriceRoot.word n = true :=
  let ⟨hk,hp⟩ := Bool.and_eq_true_iff.mp h
  let hq := (force2 (passes s) (Catalog.hints n) (Catalog.factors n)).symm.trans hp
  (Speed.raw_eq (PriceRoot.kernel s) PriceRoot.mask PriceRoot.word n).trans
    (Bool.and_eq_true_iff.mpr ⟨hk, pass_eq _ _ _ hq⟩)

def ok (s : ℕ) : Trees.Op ℕ → Bool
  | .price n => fee s n
  | _ => true

theorem price_pass {s : ℕ} {ops : List (Trees.Op ℕ)} (h : ops.all (ok s) = true) :
    ops.all (Speed.verify (PriceRoot.kernel s) PriceRoot.mask PriceRoot.word) = true :=
  List.all_eq_true.mpr fun op ho =>
    match op with
    | .price _ => fee_sound (List.all_eq_true.mp h _ ho)
    | .split .. => rfl
    | .noAngle => rfl
    | .noMaximum => rfl

def check (a : Instance) : Bool :=
  !a.strong &&
  (Once.slotsOK a.graph a.slots &&
  (V34Batch.fast a.ops [V34Batch.initial] && a.ops.all (ok a.slots)))

theorem sound {a : Instance} (h : check a = true) : a.check = true :=
  let ⟨hs,hv⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hg,ht⟩ := Bool.and_eq_true_iff.mp hv
  let ⟨hb,hp⟩ := Bool.and_eq_true_iff.mp ht
  have hs' : a.strong = false := (Bool.not_eq_true' _).mp hs
  have he : slotOK a.strong a.graph a.slots = true := hs'.symm ▸ Once.slots_sound hg
  Bool.and_eq_true_iff.mpr ⟨he, Fast.Guard.pass hb (PriceRoot.verify (price_pass hp))⟩

theorem all {L : List Instance} (h : L.all check = true) : L.all Instance.check = true :=
  List.all_eq_true.mpr fun a ha => sound (List.all_eq_true.mp h a ha)

end T17.Screen6.Pos
#print axioms T17.Screen6.Pos.all
