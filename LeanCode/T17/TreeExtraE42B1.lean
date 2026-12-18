import T17.TreeExtraE42B1Part000
import T17.TreeExtraE42B1Part001
namespace T17.Upper.E42B1
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def rest10 : List (Op ℕ) := []
theorem ok10 : Verified root.catalog.good rest10 [] := nil_verified _

def rest9 := ops9 ++ rest10
theorem ok9 : Verified root.catalog.good rest9 start9 :=
  prepend ops9 rest10 start9 endAt9 move9 price9 ok10

def rest8 := ops8 ++ rest9
theorem ok8 : Verified root.catalog.good rest8 start8 :=
  prepend ops8 rest9 start8 endAt8 move8 price8 ok9

def rest7 := ops7 ++ rest8
theorem ok7 : Verified root.catalog.good rest7 start7 :=
  prepend ops7 rest8 start7 endAt7 move7 price7 ok8

def rest6 := ops6 ++ rest7
theorem ok6 : Verified root.catalog.good rest6 start6 :=
  prepend ops6 rest7 start6 endAt6 move6 price6 ok7

def rest5 := ops5 ++ rest6
theorem ok5 : Verified root.catalog.good rest5 start5 :=
  prepend ops5 rest6 start5 endAt5 move5 price5 ok6

def rest4 := ops4 ++ rest5
theorem ok4 : Verified root.catalog.good rest4 start4 :=
  prepend ops4 rest5 start4 endAt4 move4 price4 ok5

def rest3 := ops3 ++ rest4
theorem ok3 : Verified root.catalog.good rest3 start3 :=
  prepend ops3 rest4 start3 endAt3 move3 price3 ok4

def rest2 := ops2 ++ rest3
theorem ok2 : Verified root.catalog.good rest2 start2 :=
  prepend ops2 rest3 start2 endAt2 move2 price2 ok3

def rest1 := ops1 ++ rest2
theorem ok1 : Verified root.catalog.good rest1 start1 :=
  prepend ops1 rest2 start1 endAt1 move1 price1 ok2

def rest0 := ops0 ++ rest1
theorem ok0 : Verified root.catalog.good rest0 start0 :=
  prepend ops0 rest1 start0 endAt0 move0 price0 ok1

def myCase : TreeCase := ⟨(false,42),1,0x1313974791244335341311121221133443224212124422111142343422111134331112244313341242411514433342421341543383314324411241314433113421214315,rest0⟩

theorem valid : test myCase = true :=
  (Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr
    ⟨decide_eq_true validSlots, correct⟩, ok0.1⟩, ok0.2⟩

end T17.Upper.E42B1
