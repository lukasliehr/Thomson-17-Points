import T17.ScreenKeys6
import T17.Screen5Link
import T17.Screen6Top6B0000

namespace T17.Screen6.Top6
open Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def remaining : List ℕ := []
def jobs := Top6B0000.rows
theorem paid : jobs.all Instance.check = true := Top6B0000.accepted

theorem routing : ∀ q ∈ keysOf Keys6.finalRows, q ∈ remaining ∨ q ∈ Keys jobs :=
  by decide +kernel

theorem sound : Link Keys6.finalRows remaining :=
  fun {_} hq {_} ha hu hd =>
    (routing _ hq).resolve_right fun hm => hu.not_gt (Screen5.exclude paid hm ha hd)

theorem exclude_all {q : ℕ} (hq : q ∈ keysOf Keys6.finalRows)
    {Y : Config} (ha : admissible Y) (hd : Pass Y q) : U < energy Y :=
  lt_of_not_ge fun hu => List.not_mem_nil (sound hq ha hu hd)

end T17.Screen6.Top6
#print axioms T17.Screen6.Top6.sound
#print axioms T17.Screen6.Top6.exclude_all
