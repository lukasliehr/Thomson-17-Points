import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E15B2
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,15,2,0x13123242512443352413111313211334432242121244231111431454441111343311144443133412424115144333424213413433a3314334411221314433113431212311,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E15B2
