import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E23B2
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,23,2,0x13125242512443352413111212211334432242121244221111425454441111343311144443133412424115144333424213415433a3314224411241314423113421214315,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E23B2
