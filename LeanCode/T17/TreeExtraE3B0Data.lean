import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E3B0
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,3,0,0x1312324231244333241311131331133443234313124223111143646444111134331114444313341343411614233342421321343303314334411321314433113431312316,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E3B0
