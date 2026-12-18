import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E9B2
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,9,2,0x13131343512443333413111212311334432342121244221111423454241111343311124443133413434111144333424213213433a3314334411221314433113431212311,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E9B2
