import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E37B1
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,37,1,0x1313934351244335341311121221133443224212134432111142345424111134331112444313341242411512433343431341943383314224411241314423113421214313,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E37B1
