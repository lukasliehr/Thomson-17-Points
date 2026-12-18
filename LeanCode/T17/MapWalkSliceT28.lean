import T17.MapWalkDash
import T17.MapWalkSlice28

/-! Original block 28, with 349 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active28 : List ℕ := [0x2000000e60d400502800000, 0x28000000000000000000000000, 0x19b8940c83e007600581480000000000, 0xcf175bef2bc0eb900d6002c00000d080, 0x900403032101b34dc0000000a0000011, 0x6412018d8fcf7f000010b0350340001, 0x41e629100003e1c63c7fff80, 0x200e1d18002f1bf8000301a27cf0000, 0xe4860079f47850400016000001dbf7fc, 0x81fe007800000000094f0801000019, 0x160000000000a84c, 0x40000000000000000000000, 0x200000000000000000800, 0x18000000000000000000000000000, 0xfc0fc124005203400, 0x180140000000000000000000000000]
theorem clip28_0 : secondTest 128 (rows28.getD 0 0) 5725487160519213753395908800 618970036219666331131183104 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip28_1 : secondTest 128 (rows28.getD 1 0) 170141186629595732597408712636994945024 3169126500570573503741758013440 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip28_2 : secondTest 128 (rows28.getD 2 0) 77056850428106332339513979335813890048 34189085304765966222678952656039313408 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip28_3 : secondTest 128 (rows28.getD 3 0) 275271482623376783339993976747323347072 275271482603569741530831768031898685568 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip28_4 : secondTest 128 (rows28.getD 4 0) 191429661681166255003819741070625865745 191429661675590384494225410585259933713 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip28_5 : secondTest 128 (rows28.getD 5 0) 210356498313808403834196975355641987073 8313518276252058508768554653251272705 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip28_6 : secondTest 128 (rows28.getD 6 0) 60010365493776089360336158592 20394772489073589678564704128 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip28_7 : secondTest 128 (rows28.getD 7 0) 50515284545110466646621671246458191872 2663036132034259584544871946677846016 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip28_8 : secondTest 128 (rows28.getD 8 0) 303759760480426685415012917792925810686 303759760480271942614954340079210592252 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip28_9 : secondTest 128 (rows28.getD 9 0) 685342657955083215561964622343831609 674958063928521466932145045855272985 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip28_10 : secondTest 128 (rows28.getD 10 0) 2161727821272098892 1585267068834457676 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip28_11 : secondTest 128 (rows28.getD 11 0) 1237940039285380274899124224 1237940039285380274899124224 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip28_12 : secondTest 128 (rows28.getD 12 0) 2419032230849975760717824 2417851639229258349414400 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip28_13 : secondTest 128 (rows28.getD 13 0) 28557632721943913158173563142799360 7788445287802241442795744493830144 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip28_14 : secondTest 128 (rows28.getD 14 0) 618970311402782563295050752 290607170921229726720 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip28_15 : secondTest 128 (rows28.getD 15 0) 255336415668320763583067443334114967552 124640477616840427672761845965389824 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim28 : trimmed high28 kept28 active28 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip28_0
  · exact clip28_1
  · exact clip28_2
  · exact clip28_3
  · exact clip28_4
  · exact clip28_5
  · exact clip28_6
  · exact clip28_7
  · exact clip28_8
  · exact clip28_9
  · exact clip28_10
  · exact clip28_11
  · exact clip28_12
  · exact clip28_13
  · exact clip28_14
  · exact clip28_15

end T17.Maps.Walk
