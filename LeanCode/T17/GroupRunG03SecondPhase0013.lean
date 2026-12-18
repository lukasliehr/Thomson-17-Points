import T17.GroupRunG03SecondPhase0013Part000

/-! C17. A contiguous piece of the replacement forest for group 3. -/
namespace T17.GroupRun.G03.Full.Second.Phase0013
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0


theorem through80 : Speed.Ties.Piece data orbit part 0 80 s0 s80 :=
  Speed.Ties.Piece.append span0 span40

theorem through120 : Speed.Ties.Piece data orbit part 0 120 s0 s120 :=
  Speed.Ties.Piece.append through80 span80

theorem through160 : Speed.Ties.Piece data orbit part 0 160 s0 s160 :=
  Speed.Ties.Piece.append through120 span120

theorem through200 : Speed.Ties.Piece data orbit part 0 200 s0 s200 :=
  Speed.Ties.Piece.append through160 span160

theorem through240 : Speed.Ties.Piece data orbit part 0 240 s0 s240 :=
  Speed.Ties.Piece.append through200 span200

theorem through280 : Speed.Ties.Piece data orbit part 0 280 s0 s280 :=
  Speed.Ties.Piece.append through240 span240

theorem through320 : Speed.Ties.Piece data orbit part 0 320 s0 s320 :=
  Speed.Ties.Piece.append through280 span280

theorem through322 : Speed.Ties.Piece data orbit part 0 322 s0 s322 :=
  Speed.Ties.Piece.append through320 span320

theorem checked : Speed.Ties.Piece data orbit part 0 part.n s0 s322 := through322
#print axioms checked


end
end T17.GroupRun.G03.Full.Second.Phase0013
