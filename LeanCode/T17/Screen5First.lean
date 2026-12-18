import T17.ScreenChain
import T17.Screen5G0T0
import T17.Screen6G0T1
import T17.Screen6G0T2
import T17.Screen5G0T4
import T17.Screen5G0T5
import T17.Screen5G0T6
import T17.Screen5G0T7
import T17.Screen5G0T8
import T17.Screen5G0T9
import T17.Screen5G0T11
import T17.Screen5G0T12
import T17.Screen5G0T14

/-! The 17 graph keys surviving the rank and single-box steps at deficit zero
split into twelve concrete tree proofs and five C11 records. -/
namespace T17.Screen5
open Maps Labels

set_option maxHeartbeats 0
set_option maxRecDepth 16000
def zeroTrees : List Instance := [G0T0.inst, G0T1.inst, G0T2.inst, G0T4.inst, G0T5.inst, G0T6.inst, G0T7.inst, G0T8.inst, G0T9.inst, G0T11.inst, G0T12.inst, G0T14.inst]

theorem zeroAccepted : zeroTrees.all Instance.check = true := by
  simp only [zeroTrees, List.all_cons, List.all_nil, Bool.and_self,
    G0T0.accepted, G0T1.accepted, G0T2.accepted, G0T4.accepted, G0T5.accepted, G0T6.accepted, G0T7.accepted, G0T8.accepted, G0T9.accepted, G0T11.accepted, G0T12.accepted, G0T14.accepted]

theorem zeroCover : ∀ q ∈ D0.top, q ∈ targets.map Row.graph ∨ q ∈ Keys zeroTrees := by
  decide +kernel

theorem treesZero : TreesPass Keys0.finalRows :=
  fun q h _ ha hu hp =>
    have hm : q ∈ targets.map Row.graph :=
      (zeroCover q (top0_eq.symm ▸ h)).resolve_right fun hex =>
        hu.not_ge (exclude zeroAccepted hex ha hp).le
    ⟨q, hm, Maps.Iso.refl q⟩

end T17.Screen5
#print axioms T17.Screen5.treesZero

