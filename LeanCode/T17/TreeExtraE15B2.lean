import T17.TreeExtraE15B2Part000
namespace T17.Upper.E15B2
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def rest5 : List (Op ℕ) := []
theorem ok5 : Verified root.catalog.good rest5 [] := nil_verified _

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

def myCase : TreeCase := ⟨(false,15),2,0x13123242512443352413111313211334432242121244231111431454441111343311144443133412424115144333424213413433a3314334411221314433113431212311,rest0⟩

theorem valid : test myCase = true :=
  (Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr
    ⟨decide_eq_true validSlots, correct⟩, ok0.1⟩, ok0.2⟩

end T17.Upper.E15B2
