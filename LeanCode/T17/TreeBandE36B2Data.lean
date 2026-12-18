import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E36B2
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,36,2,0x13131747112443353413111212211334432242121344321111423434221111343311122443133412424115124333434313411433a3314324411241314433113421214313,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E36B2
