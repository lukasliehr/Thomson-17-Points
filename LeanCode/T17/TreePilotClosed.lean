import T17.TreeCurrent

namespace T17.CertifiedTrees
open T17.Labels

set_option maxHeartbeats 5000000 in
theorem complete_pilots : ∀ p ∈ Labels.direct, p ∈ Current.checked := by decide +kernel

theorem all_pilots {Y : Config} {s : ℕ} {m : ℝ} {p : Job}
    (hp : p ∈ Labels.direct) (ha : admissible Y) (hu : energy Y ≤ U)
    (hc : capped Y) (he : Pilot.Upper Y s) (hi : (patterns p.1)[p.2]? = some s)
    (h : hasMark Y p.1 s m) (hl : pilotFloor p.1 ≤ m) (hh : m ≤ 65/100) : False :=
  Current.pilot (complete_pilots p hp) ha hu hc he hi h hl hh

end T17.CertifiedTrees
