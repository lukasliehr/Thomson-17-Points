import T17.GroupRunG27FullPhase0005Part000

/-! C17. A contiguous piece of the replacement forest for group 27. -/
namespace T17.GroupRun.G27.Full.Phase0005
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0


theorem through80 : Speed.Orbit.Piece data orbit part 0 80 s0 s80 :=
  Speed.Orbit.Piece.append span0 span40

theorem through120 : Speed.Orbit.Piece data orbit part 0 120 s0 s120 :=
  Speed.Orbit.Piece.append through80 span80

theorem through160 : Speed.Orbit.Piece data orbit part 0 160 s0 s160 :=
  Speed.Orbit.Piece.append through120 span120

theorem through200 : Speed.Orbit.Piece data orbit part 0 200 s0 s200 :=
  Speed.Orbit.Piece.append through160 span160

theorem through240 : Speed.Orbit.Piece data orbit part 0 240 s0 s240 :=
  Speed.Orbit.Piece.append through200 span200

theorem through280 : Speed.Orbit.Piece data orbit part 0 280 s0 s280 :=
  Speed.Orbit.Piece.append through240 span240

theorem through320 : Speed.Orbit.Piece data orbit part 0 320 s0 s320 :=
  Speed.Orbit.Piece.append through280 span280

theorem through360 : Speed.Orbit.Piece data orbit part 0 360 s0 s360 :=
  Speed.Orbit.Piece.append through320 span320

theorem through384 : Speed.Orbit.Piece data orbit part 0 384 s0 s384 :=
  Speed.Orbit.Piece.append through360 span360

theorem checked : Speed.Orbit.Piece data orbit part 0 part.n s0 s384 := through384
#print axioms checked


end
end T17.GroupRun.G27.Full.Phase0005
