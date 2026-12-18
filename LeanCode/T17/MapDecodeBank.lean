import T17.MapDecode
import T17.MapBank
noncomputable section
open T17.Labels CAP CAP.Enum
namespace T17.Maps.Layers

def Bank.compact : Bank → Bool
  | .leaf g => Decode.valid g
  | .branch _ lo hi => lo.compact && hi.compact

theorem Bank.compact_sound (b : Bank) (h : b.compact = true) : b.layouts = true := by
  induction b with
  | leaf g => exact Decode.sound h
  | branch k a b ha hb =>
    obtain ⟨e,f⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨ha e,hb f⟩

end T17.Maps.Layers
#print axioms T17.Maps.Layers.Bank.compact_sound

