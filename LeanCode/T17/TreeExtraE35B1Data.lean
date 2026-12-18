import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E35B1
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,35,1,0x1312534391244335241311121221133443224212134432111142543442111134331114244313341242411512433343431341943383314324411241314433113421214313,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E35B1
