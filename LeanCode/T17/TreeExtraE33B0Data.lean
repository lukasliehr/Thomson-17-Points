import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E33B0
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,33,0,0x1312324251244335241311131321133443224212134433111143645444111134331114444313341242411512433343431341643303314224411241314423113421214313,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E33B0
