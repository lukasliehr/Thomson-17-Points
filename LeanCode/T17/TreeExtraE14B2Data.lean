import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E14B2
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,14,2,0x13131343312443353413111212211334432243131244221111423414241111343311124443133412424115144333424213413433a3314334411321314433113431312311,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E14B2
