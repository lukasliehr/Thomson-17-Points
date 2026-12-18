import T17.TreeE21

namespace T17.Pilot
open T17.Labels T17.PilotE21

theorem e21_direct {Y : Config} {s : ℕ} {m : ℝ}
    (ha : admissible Y) (hu : energy Y ≤ U) (hc : capped Y) (he : Upper Y s)
    (hi : (patterns false)[21]? = some s) (h : hasMark Y false s m)
    (hlo : pilotFloor false ≤ m) (hhi : m ≤ 65/100) : False :=
  let hfit : Fits false s job.cell := by simpa only [hi, Option.getD_some] using marked
  let hroot := Fast.pilot_root job ha hc he h hlo hhi hfit
  (Fast.Catalog.ordinary_bound cs (admissible_congruent (reorder Y) ha) hroot accepted).not_ge
    ((energy_congruent (reorder Y)).le.trans hu)

end T17.Pilot
