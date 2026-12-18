import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E38B1
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,38,1,0x1312524231244335241311121221133443224313124422111142549444111134331114444313341242411514433342421341543383314224411341314423113421314315,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E38B1
