import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E18B1
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,18,1,0x1313534391344339341311121221133443324212124422111142543242111134331114242313341242411314433342421341343383314734411221314473113431212319,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E18B1
