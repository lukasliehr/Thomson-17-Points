import T17.MapLayer6
import T17.MapLayer7
import T17.MapLayer8
import T17.MapLayer9
import T17.MapLayer10
open T17.Labels
noncomputable section
namespace T17.Maps.Layers
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem origin : input6.map Layers.Row.g = [168758786344852919223867344373192547368960] ∧
    allPairs (fun i j => edge 168758786344852919223867344373192547368960 i j == octahedral i j) = true := by decide +kernel
theorem links : output6 = input7.map Row.g ∧
  output7 = input8.map Row.g ∧
  output8 = input9.map Row.g ∧
  output9 = input10.map Row.g := by decide +kernel
end T17.Maps.Layers
