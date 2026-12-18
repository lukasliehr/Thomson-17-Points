import T17.GroupRunG10SecondPhase0027Part000

/-! C17. A contiguous piece of the replacement forest for group 10. -/
namespace T17.GroupRun.G10.Full.Second.Phase0027
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0


theorem through47 : Speed.Ties.Piece data orbit part 0 47 s0 s47 :=
  Speed.Ties.Piece.append span0 span40

theorem checked : Speed.Ties.Piece data orbit part 0 part.n s0 s47 := through47
#print axioms checked


end
end T17.GroupRun.G10.Full.Second.Phase0027
