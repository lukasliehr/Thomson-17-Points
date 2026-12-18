import T17.MapWalkBlocks
/-! Original block 64, with 163 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept64 : List ℕ := [0xae10201000000222f4497ce01b805801, 0x4030341000102000844300040a000000, 0xc0d0004048ff80035680000000c6a0e4, 0x306200041b08e00a6c01200716600dd8, 0x0, 0x0, 0x800001058280000000000000000000, 0xc000000460000800000040041, 0x1000000000000000000000000000000, 0x2400, 0x100000e100000, 0x60002012000000022010000000000, 0x800800000000, 0x0, 0x4000000000000000000000000000, 0xa00020001000000000000000000000]
theorem veto64_0 : veto 128 (rows64.getD 0 0) 231369398321069846298526886404737226753 = true := by decide +kernel
theorem veto64_1 : veto 128 (rows64.getD 1 0) 85320877932413771645476309584750575616 = true := by decide +kernel
theorem veto64_2 : veto 128 (rows64.getD 2 0) 256291778030473293972804501604860862692 = true := by decide +kernel
theorem veto64_3 : veto 128 (rows64.getD 3 0) 64311789215091849738111452180371213784 = true := by decide +kernel
theorem veto64_4 : veto 128 (rows64.getD 4 0) 0 = true := by decide +kernel
theorem veto64_5 : veto 128 (rows64.getD 5 0) 0 = true := by decide +kernel
theorem veto64_6 : veto 128 (rows64.getD 6 0) 664614078825810319282675574607183872 = true := by decide +kernel
theorem veto64_7 : veto 128 (rows64.getD 7 0) 950737951462444277019684634689 = true := by decide +kernel
theorem veto64_8 : veto 128 (rows64.getD 8 0) 1329227995784915872903807060280344576 = true := by decide +kernel
theorem veto64_9 : veto 128 (rows64.getD 9 0) 9216 = true := by decide +kernel
theorem veto64_10 : veto 128 (rows64.getD 10 0) 281475212640256 = true := by decide +kernel
theorem veto64_11 : veto 128 (rows64.getD 11 0) 31153939955704630358442616098390016 = true := by decide +kernel
theorem veto64_12 : veto 128 (rows64.getD 12 0) 140771848093696 = true := by decide +kernel
theorem veto64_13 : veto 128 (rows64.getD 13 0) 0 = true := by decide +kernel
theorem veto64_14 : veto 128 (rows64.getD 14 0) 1298074214633706907132624082305024 = true := by decide +kernel
theorem veto64_15 : veto 128 (rows64.getD 15 0) 830770032686115690137516472876924928 = true := by decide +kernel

theorem served64 : Served high64 kept64 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto64_0
  · exact veto64_1
  · exact veto64_2
  · exact veto64_3
  · exact veto64_4
  · exact veto64_5
  · exact veto64_6
  · exact veto64_7
  · exact veto64_8
  · exact veto64_9
  · exact veto64_10
  · exact veto64_11
  · exact veto64_12
  · exact veto64_13
  · exact veto64_14
  · exact veto64_15

end T17.Maps.Walk
