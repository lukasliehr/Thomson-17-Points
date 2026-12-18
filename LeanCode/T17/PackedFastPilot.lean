import T17.PackedFastEnergy
import T17.PackedPilot

/-! Shared C16 bridge, independent of the chosen pilot. -/
namespace T17.Fast
open T17.Packed T17.Packed.Bern T17.Trees T17.V34Batch T17.Labels
noncomputable section

variable {Y : Config} {m : ℝ} {s : ℕ} {v : Bool}

theorem grid_first (u : Fast.Job) (p : Trees.Pair) :
    u.grid p 0 = (a (u.cell p) : ℝ) / 10^9 := by
  norm_num [Fast.Job.grid, gridAt, endpoint, D]
  ring

theorem grid_last (u : Fast.Job) (p : Trees.Pair) :
    u.grid p 32 = (b (u.cell p) : ℝ) / 10^9 := by
  norm_num [Fast.Job.grid, gridAt, endpoint, D]
  ring

theorem pilot_root (u : Fast.Job) (ha : admissible Y) (hc : capped Y) (he : Pilot.Upper Y s)
    (h : hasMark Y v s m) (hlo : pilotFloor v ≤ m) (hhi : m ≤ 65/100)
    (fits : Pilot.Fits v s u.cell) :
    Contains u.grid (chords (Y ∘ order.symm)) full :=
  let hz := admissible_congruent (Pilot.reorder Y) ha
  fun p => by
    simp only [full, grid_first, grid_last, chords]
    exact rounded (u.cell p) _ _ (norm_nonneg _)
      (by linarith! only [chord_inner hz (unpair p).1 (unpair p).2])
      (Pilot.fits_mem ha hc he h hlo hhi (fits p))

theorem direct (u : Fast.Job) {ops : List (Op ℕ)}
    (hp : ops.all (test u.word) = true) (hm : fast ops [initial] = true)
    (ha : admissible Y) (hu : energy Y ≤ U) (hc : capped Y) (he : Pilot.Upper Y s)
    (h : hasMark Y v s m) (hlo : pilotFloor v ≤ m) (hhi : m ≤ 65/100)
    (fits : Pilot.Fits v s u.cell) : False :=
  (root_bound u (admissible_congruent (Pilot.reorder Y) ha)
    (pilot_root u ha hc he h hlo hhi fits) hp hm).not_ge
      ((energy_congruent (Pilot.reorder Y)).le.trans hu)

end
end T17.Fast
