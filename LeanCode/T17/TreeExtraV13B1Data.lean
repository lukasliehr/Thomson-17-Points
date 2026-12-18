import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.V13B1
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨true,13,1,0x1312324251244335241311131321133443224212124423111143945444111134331114444313341242411514433342421341343393314334411221314433113431212318,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.V13B1
