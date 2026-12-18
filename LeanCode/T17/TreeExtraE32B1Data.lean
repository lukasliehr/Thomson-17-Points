import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E32B1
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,32,1,0x1313934331244335341311121221133443224313134432111142349424111134331112444313341242411512433343431341923383314224411341314423113421314313,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E32B1
