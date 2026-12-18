import T17.TreeV20

namespace T17.Pilot
open T17.Labels T17.PilotV20

theorem v20_direct {Y : Config} {s : ℕ} {m : ℝ}
    (ha : admissible Y) (hu : energy Y ≤ U) (hc : capped Y) (he : Upper Y s)
    (hi : (patterns true)[20]? = some s) (h : hasMark Y true s m)
    (hlo : pilotFloor true ≤ m) (hhi : m ≤ 65/100) : False :=
  let hfit : Fits true s job.cell := by simpa only [hi, Option.getD_some] using marked
  let hroot := Fast.pilot_root job ha hc he h hlo hhi hfit
  (Fast.Catalog.ordinary_bound cs (admissible_congruent (reorder Y) ha) hroot accepted).not_ge
    ((energy_congruent (reorder Y)).le.trans hu)

end T17.Pilot
