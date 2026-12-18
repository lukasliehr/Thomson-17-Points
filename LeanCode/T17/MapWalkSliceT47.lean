import T17.MapWalkDash
import T17.MapWalkSlice47

/-! Original block 47, with 228 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active47 : List ℕ := [0x80f88002010018000000024924688244, 0x600304814000000000011000, 0x400400100000100000000, 0x4000002000080001220000000000000, 0x220000000000, 0xc0, 0xa20000000000000000, 0x31800010200000640000000, 0x39000000000c004640000001200021a0, 0x304fd10021e00001f14203ce0642011, 0x68400000000200000000014000000000, 0xdde05b400d40100000600302b0000000, 0x10000010804000001000000000008006, 0x4550140030018001922100, 0x281d810003e98101e101910800400, 0x2000006880000000103de1681e40107]
theorem clip47_0 : secondTest 128 (rows47.getD 0 0) 171431469388581059853227284338752127556 171431469388581059772522743694159807044 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip47_1 : secondTest 128 (rows47.getD 1 0) 29714208994015591082833809680 29714208994015573490643570688 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip47_2 : secondTest 128 (rows47.getD 2 0) 4836884518632769118535680 4836883942136832443023360 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip47_3 : secondTest 128 (rows47.getD 3 0) 5649221675844022418267881430065348608 5316912141596592984359754634734075904 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip47_4 : secondTest 128 (rows47.getD 4 0) 600333348765696 37383395344384 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip47_5 : secondTest 128 (rows47.getD 5 0) 192 192 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip47_6 : secondTest 128 (rows47.getD 6 0) 83239009013389448406359477489500160 2988372539940947361792 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip47_7 : secondTest 128 (rows47.getD 7 0) 957469267725647794019500032 957469267725645594996244480 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip47_8 : secondTest 128 (rows47.getD 8 0) 161511591152357208962436658700111329696 75765995759754713161236149169003962784 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip47_9 : secondTest 128 (rows47.getD 9 0) 4013596352234595354696091027076554769 4013585892724448826542782690671992849 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip47_10 : secondTest 128 (rows47.getD 10 0) 143888930543724415686220737239828135936 138572018560579897601861116666964869120 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip47_11 : secondTest 128 (rows47.getD 11 0) 294924312338755296224370506645224039425 294924312338755294453481949669149900800 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip47_12 : secondTest 128 (rows47.getD 12 0) 21267669522466261787831452140537151494 21267649239900706705430741029748768774 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip47_13 : secondTest 128 (rows47.getD 13 0) 62307562386221416095764610936955136 83794039820432907038761216 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip47_14 : secondTest 128 (rows47.getD 14 0) 85126446322340746298067403159250144256 13018142791099550768612068764419072 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip47_15 : secondTest 128 (rows47.getD 15 0) 2658497073847975470510563130182246663 2658456509028768167169715235612524807 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim47 : trimmed high47 kept47 active47 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip47_0
  · exact clip47_1
  · exact clip47_2
  · exact clip47_3
  · exact clip47_4
  · exact clip47_5
  · exact clip47_6
  · exact clip47_7
  · exact clip47_8
  · exact clip47_9
  · exact clip47_10
  · exact clip47_11
  · exact clip47_12
  · exact clip47_13
  · exact clip47_14
  · exact clip47_15

end T17.Maps.Walk
