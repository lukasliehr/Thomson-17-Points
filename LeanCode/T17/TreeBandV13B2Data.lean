import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.V13B2
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨true,13,2,0x131232425124433524131113132113344322421212442311114314544411113433111444431334124241151443334242134134331331433441122131443311343121231a,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.V13B2
