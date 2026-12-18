import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.V4B2
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨true,4,2,0x131232423124433324131113133113344323431312422311114314144411113433111444431334134341111423334242132134331331433441132131443311343131231a,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.V4B2
