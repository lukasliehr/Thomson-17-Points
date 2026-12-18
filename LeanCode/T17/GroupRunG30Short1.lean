import T17.GroupRunG30Short1Part0

/-! Shorter checked replacement of all descendants at G30 path r1. -/
namespace T17.GroupRun.G30.R1.Short
open Trees Grouped V34Batch
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

theorem through80 : Piece data true part 0 80 s0 rest80 :=
  Piece.append span0 span40

theorem through120 : Piece data true part 0 120 s0 rest120 :=
  Piece.append through80 span80

theorem through160 : Piece data true part 0 160 s0 rest160 :=
  Piece.append through120 span120

theorem through200 : Piece data true part 0 200 s0 rest200 :=
  Piece.append through160 span160

theorem through240 : Piece data true part 0 240 s0 rest240 :=
  Piece.append through200 span200

theorem through280 : Piece data true part 0 280 s0 rest280 :=
  Piece.append through240 span240

theorem through320 : Piece data true part 0 320 s0 rest320 :=
  Piece.append through280 span280

theorem through360 : Piece data true part 0 360 s0 rest360 :=
  Piece.append through320 span320

theorem through400 : Piece data true part 0 400 s0 rest400 :=
  Piece.append through360 span360

theorem through440 : Piece data true part 0 440 s0 rest440 :=
  Piece.append through400 span400

theorem through480 : Piece data true part 0 480 s0 rest480 :=
  Piece.append through440 span440

theorem through520 : Piece data true part 0 520 s0 rest520 :=
  Piece.append through480 span480

theorem through560 : Piece data true part 0 560 s0 rest560 :=
  Piece.append through520 span520

theorem through600 : Piece data true part 0 600 s0 rest600 :=
  Piece.append through560 span560

theorem through640 : Piece data true part 0 640 s0 rest640 :=
  Piece.append through600 span600

theorem through680 : Piece data true part 0 680 s0 rest680 :=
  Piece.append through640 span640

theorem through720 : Piece data true part 0 720 s0 rest720 :=
  Piece.append through680 span680

theorem through760 : Piece data true part 0 760 s0 rest760 :=
  Piece.append through720 span720

theorem through800 : Piece data true part 0 800 s0 rest800 :=
  Piece.append through760 span760

theorem through840 : Piece data true part 0 840 s0 rest840 :=
  Piece.append through800 span800

theorem through880 : Piece data true part 0 880 s0 rest880 :=
  Piece.append through840 span840

theorem through920 : Piece data true part 0 920 s0 rest920 :=
  Piece.append through880 span880

theorem through960 : Piece data true part 0 960 s0 rest960 :=
  Piece.append through920 span920

theorem through1000 : Piece data true part 0 1000 s0 rest1000 :=
  Piece.append through960 span960

theorem through1040 : Piece data true part 0 1040 s0 rest1040 :=
  Piece.append through1000 span1000

theorem through1080 : Piece data true part 0 1080 s0 rest1080 :=
  Piece.append through1040 span1040

theorem through1090 : Piece data true part 0 1090 s0 rest1090 :=
  Piece.append through1080 span1080

theorem verified : Proof data plan true s0 :=
  Piece.stop (f := part) through1090
theorem closed : Closed plan 6 := legal_sound plan 6 (by decide +kernel)
#print axioms verified

end
end T17.GroupRun.G30.R1.Short
