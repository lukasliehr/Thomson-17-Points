import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E39B1
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,39,1,0x1312324231244335241311131321133443224313124223111143949444111134331114444313341242411514433342421341543383314224411341314423113421314315,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E39B1
