import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.V14B1
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨true,14,1,0x1313324251344339341311131321133443324212124423111143945244111134331114442313341242411314433342421341343393314334411221314433113431212318,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.V14B1
