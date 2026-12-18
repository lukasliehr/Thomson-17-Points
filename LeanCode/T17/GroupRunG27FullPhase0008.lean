import T17.GroupRunG27FullPhase0008Part000

/-! C17. A contiguous piece of the replacement forest for group 27. -/
namespace T17.GroupRun.G27.Full.Phase0008
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0


theorem through80 : Speed.Orbit.Piece data orbit part 0 80 s0 s80 :=
  Speed.Orbit.Piece.append span0 span40

theorem through120 : Speed.Orbit.Piece data orbit part 0 120 s0 s120 :=
  Speed.Orbit.Piece.append through80 span80

theorem through142 : Speed.Orbit.Piece data orbit part 0 142 s0 s142 :=
  Speed.Orbit.Piece.append through120 span120

theorem checked : Speed.Orbit.Piece data orbit part 0 part.n s0 s142 := through142
#print axioms checked


end
end T17.GroupRun.G27.Full.Phase0008
