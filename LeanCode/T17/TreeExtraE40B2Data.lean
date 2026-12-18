import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E40B2
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,40,2,0x13131343312443353413111212211334432243131244221111423414241111343311124443133412424115144333424213415433a3314224411341314423113421314315,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E40B2
