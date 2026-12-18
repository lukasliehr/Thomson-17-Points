import T17.MapWalkBlocks
/-! Original block 38, with 698 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept38 : List ℕ := [0x1d8f7ffbf9a0020100fedf7e007800, 0xa87f0009cffdee18983799973f7e1e3c, 0xc7df820370ffff78f078fa001dffdfcc, 0xfb0683f87c0042287fd00003b893373f, 0x4701f000000287fffde0601fffd, 0xd02281fffef40040d403e2000003fddd, 0x10001000000004005d, 0x62800000c0000000000, 0x808e0000000000006007196163e1f000, 0x8000003c018c00000ce0797000000000, 0x13061c8000f1ce000002c02803df5c6, 0xc0240487708344cea0083dc05007c400, 0x16d5c00388020e401, 0xc33ee467f3977fe03b4d9126e0048440, 0x3c207e5d0cdde0000000000000006451, 0xfefbf7b4faf91b6e216083f9937fd899]
theorem veto38_0 : veto 128 (rows38.getD 0 0) 153487133429987111513623265521203200 = true := by decide +kernel
theorem veto38_1 : veto 128 (rows38.getD 1 0) 223969725770323632027336112946993307196 = true := by decide +kernel
theorem veto38_2 : veto 128 (rows38.getD 2 0) 265676890346556291147350704786623160268 = true := by decide +kernel
theorem veto38_3 : veto 128 (rows38.getD 3 0) 333670057405783928612122297517953201983 = true := by decide +kernel
theorem veto38_4 : veto 128 (rows38.getD 4 0) 90012786651511667535809003782141 = true := by decide +kernel
theorem veto38_5 : veto 128 (rows38.getD 5 0) 276658597929377169496729221505361378781 = true := by decide +kernel
theorem veto38_6 : veto 128 (rows38.getD 6 0) 295152408778980458589 = true := by decide +kernel
theorem veto38_7 : veto 128 (rows38.getD 7 0) 29072068673360392880128 = true := by decide +kernel
theorem veto38_8 : veto 128 (rows38.getD 8 0) 170878489614381177261858161453189689344 = true := by decide +kernel
theorem veto38_9 : veto 128 (rows38.getD 9 0) 170141188214637717213042827526886391808 = true := by decide +kernel
theorem veto38_10 : veto 128 (rows38.getD 10 0) 1580441484376914909598373164126959046 = true := by decide +kernel
theorem veto38_11 : veto 128 (rows38.getD 11 0) 255398789737872470739367137540288529408 = true := by decide +kernel
theorem veto38_12 : veto 128 (rows38.getD 12 0) 26326917764368884737 = true := by decide +kernel
theorem veto38_13 : veto 128 (rows38.getD 13 0) 259526014208566135141530588514380710976 = true := by decide +kernel
theorem veto38_14 : veto 128 (rows38.getD 14 0) 79922396202379291329481349725440468049 = true := by decide +kernel
theorem veto38_15 : veto 128 (rows38.getD 15 0) 338932201534774632502365892441949591705 = true := by decide +kernel

theorem served38 : Served high38 kept38 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto38_0
  · exact veto38_1
  · exact veto38_2
  · exact veto38_3
  · exact veto38_4
  · exact veto38_5
  · exact veto38_6
  · exact veto38_7
  · exact veto38_8
  · exact veto38_9
  · exact veto38_10
  · exact veto38_11
  · exact veto38_12
  · exact veto38_13
  · exact veto38_14
  · exact veto38_15

end T17.Maps.Walk
