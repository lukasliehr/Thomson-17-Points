import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.V8B1
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨true,8,1,0x1312534391244333241311121231133443234212124422111142543442111134331114244313341343411914433342421321343393314734411221314473113431212318,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.V8B1
