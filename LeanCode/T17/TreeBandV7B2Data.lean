import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.V7B2
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨true,7,2,0x131233431124433324131113133113344323421212442311114314344211113433111424431334134341111423334242132134331331473441122131447311343121231a,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.V7B2
