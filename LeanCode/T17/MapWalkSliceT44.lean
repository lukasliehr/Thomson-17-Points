import T17.MapWalkDash
import T17.MapWalkSlice44

/-! Original block 44, with 276 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active44 : List ℕ := [0x40fd8220370207ee5265cf200080311, 0x2601f952f4100d2, 0x80ac23059201dd2294017e292003880, 0x10002000000e0403ef2fce0, 0x28802808, 0x4008210000000118400a000000000000, 0x1ac20000011, 0x60000000000000000000000, 0x918c000000f210080200208400000000, 0x2801500000080000000040000008, 0x11002000008000000000000000000000, 0x80800362ae99200002700b0000009440, 0x2900001032101d9a0000000000000000, 0xa000000000000001001002f61403a00, 0x1010000000000000000140000, 0x2302e81120000000000004801d064150]
theorem clip44_0 : secondTest 128 (rows44.getD 0 0) 8057656405294252652947969636372581137 5399180131313608329632302540876415761 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip44_1 : secondTest 128 (rows44.getD 1 0) 171171511443456210 171171511443456210 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip44_2 : secondTest 128 (rows44.getD 2 0) 10710454740915695468900205451068587168 10689685552862576694010251667151272064 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip44_3 : secondTest 128 (rows44.getD 3 0) 309494454554557383143783912 309494454554557374553849056 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip44_4 : secondTest 128 (rows44.getD 4 0) 1267650600228229401497382692936 679487496 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip44_5 : secondTest 128 (rows44.getD 5 0) 85112799424619821342290418580892680192 85112799424619820161698727494737199104 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip44_6 : secondTest 128 (rows44.getD 6 0) 39199332995417767953 1838782873617 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip44_7 : secondTest 128 (rows44.getD 7 0) 164796439775432028723500464209920 1856910058928070412348686336 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip44_8 : secondTest 128 (rows44.getD 8 0) 198792358655800315576166748086119432194 193464980949300313192974862930403131392 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip44_9 : secondTest 128 (rows44.getD 9 0) 811717322445234541377820236513432 811400371109514362853572328030216 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip44_10 : secondTest 128 (rows44.getD 10 0) 22929994233732207841193311401628663808 22597524965605629197728958871169400832 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip44_11 : secondTest 128 (rows44.getD 11 0) 172259709269134488091828943741325319249 170805866123985935496273747785669448768 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip44_12 : secondTest 128 (rows44.getD 12 0) 54508743845327545367080323215213461504 54498349110325884110893169042213830656 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip44_13 : secondTest 128 (rows44.getD 13 0) 13292969559775682886985687992493029900 13292279957849158730191273785882065408 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip44_14 : secondTest 128 (rows44.getD 14 0) 1495543873841330856580756108268535808 79537647524085682662270042112 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip44_15 : secondTest 128 (rows44.getD 15 0) 46564360182011398686732560207343731536 46538071321999455451205450102498279760 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim44 : trimmed high44 kept44 active44 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip44_0
  · exact clip44_1
  · exact clip44_2
  · exact clip44_3
  · exact clip44_4
  · exact clip44_5
  · exact clip44_6
  · exact clip44_7
  · exact clip44_8
  · exact clip44_9
  · exact clip44_10
  · exact clip44_11
  · exact clip44_12
  · exact clip44_13
  · exact clip44_14
  · exact clip44_15

end T17.Maps.Walk
