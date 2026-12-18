import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.V10B1
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨true,10,1,0x1313934351244333341311121231133443234212124422111142345424111134331112444313341343411914433342421321343393314334411221314433113431212318,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.V10B1
