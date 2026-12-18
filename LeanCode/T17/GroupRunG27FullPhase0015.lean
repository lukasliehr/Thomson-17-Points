import T17.GroupRunG27FullPhase0015Part000

/-! C17. A contiguous piece of the replacement forest for group 27. -/
namespace T17.GroupRun.G27.Full.Phase0015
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

theorem through400 : Speed.Orbit.Piece data orbit part 0 400 s0 s400 :=
  Speed.Orbit.Piece.append through360 span360

theorem through440 : Speed.Orbit.Piece data orbit part 0 440 s0 s440 :=
  Speed.Orbit.Piece.append through400 span400

theorem through480 : Speed.Orbit.Piece data orbit part 0 480 s0 s480 :=
  Speed.Orbit.Piece.append through440 span440

theorem through520 : Speed.Orbit.Piece data orbit part 0 520 s0 s520 :=
  Speed.Orbit.Piece.append through480 span480

theorem through560 : Speed.Orbit.Piece data orbit part 0 560 s0 s560 :=
  Speed.Orbit.Piece.append through520 span520

theorem through600 : Speed.Orbit.Piece data orbit part 0 600 s0 s600 :=
  Speed.Orbit.Piece.append through560 span560

theorem through640 : Speed.Orbit.Piece data orbit part 0 640 s0 s640 :=
  Speed.Orbit.Piece.append through600 span600

theorem through680 : Speed.Orbit.Piece data orbit part 0 680 s0 s680 :=
  Speed.Orbit.Piece.append through640 span640

theorem through720 : Speed.Orbit.Piece data orbit part 0 720 s0 s720 :=
  Speed.Orbit.Piece.append through680 span680

theorem through760 : Speed.Orbit.Piece data orbit part 0 760 s0 s760 :=
  Speed.Orbit.Piece.append through720 span720

theorem through800 : Speed.Orbit.Piece data orbit part 0 800 s0 s800 :=
  Speed.Orbit.Piece.append through760 span760

theorem through840 : Speed.Orbit.Piece data orbit part 0 840 s0 s840 :=
  Speed.Orbit.Piece.append through800 span800

theorem through880 : Speed.Orbit.Piece data orbit part 0 880 s0 s880 :=
  Speed.Orbit.Piece.append through840 span840

theorem through920 : Speed.Orbit.Piece data orbit part 0 920 s0 s920 :=
  Speed.Orbit.Piece.append through880 span880

theorem through960 : Speed.Orbit.Piece data orbit part 0 960 s0 s960 :=
  Speed.Orbit.Piece.append through920 span920

theorem through1000 : Speed.Orbit.Piece data orbit part 0 1000 s0 s1000 :=
  Speed.Orbit.Piece.append through960 span960

theorem through1040 : Speed.Orbit.Piece data orbit part 0 1040 s0 s1040 :=
  Speed.Orbit.Piece.append through1000 span1000

theorem through1080 : Speed.Orbit.Piece data orbit part 0 1080 s0 s1080 :=
  Speed.Orbit.Piece.append through1040 span1040

theorem through1120 : Speed.Orbit.Piece data orbit part 0 1120 s0 s1120 :=
  Speed.Orbit.Piece.append through1080 span1080

theorem through1127 : Speed.Orbit.Piece data orbit part 0 1127 s0 s1127 :=
  Speed.Orbit.Piece.append through1120 span1120

theorem checked : Speed.Orbit.Piece data orbit part 0 part.n s0 s1127 := through1127
#print axioms checked


end
end T17.GroupRun.G27.Full.Phase0015
