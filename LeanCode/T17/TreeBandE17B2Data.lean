import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E17B2
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,17,2,0x13135242513443313413111212211334433242121244221111425452441111343311144423133412424113144333424213413433a3314334411221314433113431212311,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E17B2
