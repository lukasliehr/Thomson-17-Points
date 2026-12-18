import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.V14B2
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨true,14,2,0x131332425134433134131113132113344332421212442311114314524411113433111444231334124241131443334242134134331331433441122131443311343121231a,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.V14B2
