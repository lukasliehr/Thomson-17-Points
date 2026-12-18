import T17.TreeUpperGuard
import T17.Screen6Steps

namespace T17.Upper.E19B0
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def root : Ticket := ⟨false,19,0,0x1317674761344336741311121221133443324212124422111142343222111134331112242313341242411314433342421341343303314734411221314473113431212316,0,0⟩
theorem validSlots : ValidSlots root := by unfold ValidSlots; decide +kernel
theorem correct : root.correct = true := by decide +kernel
end T17.Upper.E19B0
