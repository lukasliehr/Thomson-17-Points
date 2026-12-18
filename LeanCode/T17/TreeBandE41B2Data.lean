import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E41B2
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,41,2,0x13125343112443352413111212211334432242121244221111425434421111343311142443133412424115144333424213415433a3314324411241314433113421214315,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E41B2
