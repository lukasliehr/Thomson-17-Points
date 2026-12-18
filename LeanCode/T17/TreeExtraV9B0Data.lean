import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.V9B0
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨true,9,0,0x1313674761244333341311121231133443234212124422111142343422111134331112244313341343411614433342421321343363314734411221314473113431212310,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.V9B0
