import T17.MapWalkDash
import T17.MapWalkSlice38

/-! Original block 38, with 561 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active38 : List ℕ := [0xc0f7fdaf1a0020100fecf7c003800, 0x7f000183fdee18103799003f7e1a3c, 0xc7df800110f7ff78c070f0001dffdf84, 0xf00603f81400420077c00003b812073f, 0x4401f0000002077f3d60201fffd, 0x8000017ffe700040d403a2000003fdd4, 0x10001000000000000d, 0x62800000c0000000000, 0x860000000000006006194163c0f000, 0x8000003c018c000000e0794000000000, 0x13061c8000e1ce000002c020018e5c6, 0x240086308244cc80082dc05003c000, 0x12d5c00280020e000, 0xc11ee467f3927fe0384c912460040440, 0x3c207e5d049980000000000000006441, 0x9afa7794faf80246216083f9933fd880]
theorem clip38_0 : secondTest 128 (rows38.getD 0 0) 153487133429987111513623265521203200 62621928182950897353035209691379712 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip38_1 : secondTest 128 (rows38.getD 1 0) 223969725770323632027336112946993307196 659421821111604509159767410762193468 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip38_2 : secondTest 128 (rows38.getD 2 0) 265676890346556291147350704786623160268 265676849593560526462614110765305552772 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip38_3 : secondTest 128 (rows38.getD 3 0) 333670057405783928612122297517953201983 319045953271534144836495540159006246719 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip38_4 : secondTest 128 (rows38.getD 4 0) 90012786651511667535809003782141 86209834850826400605538210676733 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip38_5 : secondTest 128 (rows38.getD 5 0) 276658597929377169496729221505361378781 170141213883600068077215941166144683476 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip38_6 : secondTest 128 (rows38.getD 6 0) 295152408778980458589 295152408778980196365 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip38_7 : secondTest 128 (rows38.getD 7 0) 29072068673360392880128 29072068673360392880128 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip38_8 : secondTest 128 (rows38.getD 8 0) 170878489614381177261858161453189689344 695767779043666909142332154253996032 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip38_9 : secondTest 128 (rows38.getD 9 0) 170141188214637717213042827526886391808 170141188214637717212178136192272826368 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip38_10 : secondTest 128 (rows38.getD 10 0) 1580441484376914909598373164126959046 1580441484375705983778758532802340294 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip38_11 : secondTest 128 (rows38.getD 11 0) 255398789737872470739367137540288529408 186933318493796427305100807533477888 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip38_12 : secondTest 128 (rows38.getD 12 0) 26326917764368884737 21715231675074535424 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip38_13 : secondTest 128 (rows38.getD 13 0) 259526014208566135141530588514380710976 256701404717517144282295471097583502400 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip38_14 : secondTest 128 (rows38.getD 14 0) 79922396202379291329481349725440468049 79922396199820750947994438905821684801 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip38_15 : secondTest 128 (rows38.getD 15 0) 338932201534774632502365892441949591705 206001610975692714791232138357323585664 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim38 : trimmed high38 kept38 active38 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip38_0
  · exact clip38_1
  · exact clip38_2
  · exact clip38_3
  · exact clip38_4
  · exact clip38_5
  · exact clip38_6
  · exact clip38_7
  · exact clip38_8
  · exact clip38_9
  · exact clip38_10
  · exact clip38_11
  · exact clip38_12
  · exact clip38_13
  · exact clip38_14
  · exact clip38_15

end T17.Maps.Walk
