import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E3B1
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,3,1,0x1312324231244333241311131331133443234313124223111143949444111134331114444313341343411914233342421321343383314334411321314433113431312319,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E3B1
