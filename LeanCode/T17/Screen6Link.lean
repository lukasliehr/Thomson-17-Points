import T17.Screen5Link
import T17.Screen6Guard

/-! C10. Discharge ordinary graph groups without unfolding prior price proofs. -/
namespace T17.Screen6
open Screen5

def Closed (qs : List ℕ) : Prop :=
  ∀ {q : ℕ}, q ∈ qs → ∀ {Y : Config}, admissible Y → Pass Y q → U < energy Y

namespace Closed

theorem batch {L : List Instance} (h : L.all Instance.check = true) :
    Closed (Keys L) :=
  fun {_} hq {_} ha hd => Screen5.exclude h hq ha hd

theorem single {a : Instance} (h : a.check = true) :
    Closed [a.graph] :=
  fun {_} hq {_} ha hd =>
    Instance.valid h ha ((List.mem_singleton.mp hq) ▸ hd a.strong)

theorem append {a b : List ℕ} (ha : Closed a) (hb : Closed b) : Closed (a ++ b) :=
  fun {_} hq {_} h d =>
    (List.mem_append.mp hq).elim (fun v => ha v h d) (fun v => hb v h d)

theorem link {a : List (ℕ × ℕ)} {qs rest : List ℕ}
    (h : Closed qs) (r : ∀ q ∈ keysOf a, q ∈ rest ∨ q ∈ qs) : Link a rest :=
  fun {_} hq {_} ha hu hd =>
    (r _ hq).resolve_right fun hm => hu.not_gt (h hm ha hd)

end Closed

end T17.Screen6
#print axioms T17.Screen6.Closed.link
