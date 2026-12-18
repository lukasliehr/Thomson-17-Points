import T17.MapWalkBlocks
/-! Original block 73, with 46 rows retained from 1024.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept73 : List ℕ := [0x40000000000138300000040000420000, 0x90081200000000000000000000000201, 0xa000000000000000010, 0x401000094000000000000008000000, 0x8000000000000000020000000000000, 0x20000200000000000000, 0x0, 0x21180000088a0c0001c3000008000000]
theorem veto73_0 : veto 128 (rows73.getD 0 0) 85070591730236090129630027123358040064 = true := by decide +kernel
theorem veto73_1 : veto 128 (rows73.getD 1 0) 191450734851269030049244091701526528513 = true := by decide +kernel
theorem veto73_2 : veto 128 (rows73.getD 2 0) 47223664828696452136976 = true := by decide +kernel
theorem veto73_3 : veto 128 (rows73.getD 3 0) 332631520362623735800176806929104896 = true := by decide +kernel
theorem veto73_4 : veto 128 (rows73.getD 4 0) 10633823966279326983239463681497497600 = true := by decide +kernel
theorem veto73_5 : veto 128 (rows73.getD 5 0) 151115871567016722694144 = true := by decide +kernel
theorem veto73_6 : veto 128 (rows73.getD 6 0) 0 = true := by decide +kernel
theorem veto73_7 : veto 128 (rows73.getD 7 0) 43989138988149828179112683927433641984 = true := by decide +kernel

theorem served73 : Served high73 kept73 := by
  intro i hi
  have he : i < 8 := hi
  interval_cases i
  · exact veto73_0
  · exact veto73_1
  · exact veto73_2
  · exact veto73_3
  · exact veto73_4
  · exact veto73_5
  · exact veto73_6
  · exact veto73_7

end T17.Maps.Walk
