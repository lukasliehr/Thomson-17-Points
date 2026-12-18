import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E29B1
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,29,1,0x1313974791244333341311121231133443234212134432111142343422111134331112244313341343411912433343431321943383314324411241314433113421214313,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E29B1
