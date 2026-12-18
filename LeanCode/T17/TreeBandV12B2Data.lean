import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.V12B2
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨true,12,2,0x131352423134433134131112122113344332431312442211114254124411113433111444231334124241131443334242134134331331433441132131443311343131231a,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.V12B2
