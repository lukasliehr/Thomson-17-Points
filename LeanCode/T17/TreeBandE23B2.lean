import T17.TreeBandE23B2Part000
namespace T17.Upper.E23B2
open T17.Trees T17.Screen6
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option Elab.async false

def rest2 : List (Op ℕ) := []
theorem ok2 : Verified root.catalog.good rest2 [] := nil_verified _

def rest1 := ops1 ++ rest2
theorem ok1 : Verified root.catalog.good rest1 start1 :=
  prepend ops1 rest2 start1 endAt1 move1 price1 ok2

def rest0 := ops0 ++ rest1
theorem ok0 : Verified root.catalog.good rest0 start0 :=
  prepend ops0 rest1 start0 endAt0 move0 price0 ok1

def myCase : TreeCase := ⟨(false,23),2,0x13125242512443352413111212211334432242121244221111425454441111343311144443133412424115144333424213415433a3314224411241314423113421214315,rest0⟩

theorem valid : test myCase = true :=
  (Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr
    ⟨decide_eq_true validSlots, correct⟩, ok0.1⟩, ok0.2⟩

end T17.Upper.E23B2
