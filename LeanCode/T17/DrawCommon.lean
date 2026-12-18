import T17.CrossingCommon
import T17.CrossingComplete
import T17.SeparationCap
import T17.Degrees

/-! Two incident short triangles at most, and no crossing of disjoint arcs. -/
namespace T17
open Counts

theorem A09_common {Y : Config} (hy : admissible Y) (hs : stationary Y)
    (hu : energy Y ≤ 106.05040484) {i j : Fin 17} (he : j ∈ neighbors Y i) :
    ((neighbors Y i) ∩ (neighbors Y j)).card ≤ 2 :=
  Crossing.common_pair C04 hy hs (C03_cap hy hs hu) hu
    (mem_neighbors.mp he).1.symm (mem_neighbors.mp he).2 _ fun _ hk =>
      let ⟨h₁,h₂⟩ := Finset.mem_inter.mp hk
      let ⟨hi,ai⟩ := mem_neighbors.mp h₁
      let ⟨hj,aj⟩ := mem_neighbors.mp h₂
      ⟨hi.symm,hj.symm,ai,aj⟩

end T17
