import T17.ScreenKeys5
import T17.Screen5Link
import T17.Screen6Top5B0000
import T17.Screen6Top5B0001
import T17.Screen6Top5B0002
import T17.Screen6Top5B0003
import T17.Screen6Top5B0004
import T17.Screen6Top5B0005
import T17.Screen6Top5B0006
import T17.Screen6Top5B0007
import T17.Screen6Top5B0008
import T17.Screen6Top5B0009
import T17.Screen6Top5B0010
import T17.Screen6Top5B0011
import T17.Screen6Top5B0012

namespace T17.Screen6.Top5
open Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def remaining : List ℕ := [329832206345504595290404628690464248430836]
def jobs := Top5B0000.rows ++ Top5B0001.rows ++ Top5B0002.rows ++ Top5B0003.rows ++ Top5B0004.rows ++ Top5B0005.rows ++ Top5B0006.rows ++ Top5B0007.rows ++ Top5B0008.rows ++ Top5B0009.rows ++ Top5B0010.rows ++ Top5B0011.rows ++ Top5B0012.rows
theorem paid : jobs.all Instance.check = true := by
  simp only [jobs,List.all_append, Top5B0000.accepted, Top5B0001.accepted, Top5B0002.accepted, Top5B0003.accepted, Top5B0004.accepted, Top5B0005.accepted, Top5B0006.accepted, Top5B0007.accepted, Top5B0008.accepted, Top5B0009.accepted, Top5B0010.accepted, Top5B0011.accepted, Top5B0012.accepted, Bool.and_self]

theorem routing : ∀ q ∈ keysOf Keys5.finalRows, q ∈ remaining ∨ q ∈ Keys jobs :=
  by decide +kernel

theorem sound : Link Keys5.finalRows remaining :=
  fun {_} hq {_} ha hu hd =>
    (routing _ hq).resolve_right fun hm => hu.not_gt (Screen5.exclude paid hm ha hd)

end T17.Screen6.Top5
#print axioms T17.Screen6.Top5.sound
