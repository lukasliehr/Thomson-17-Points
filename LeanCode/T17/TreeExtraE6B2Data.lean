import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E6B2
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,6,2,0x13123343112443332413111313311334432342121244231111431434421111343311142443133413434111142333424213213433a3314734411221314473113431212311,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E6B2
