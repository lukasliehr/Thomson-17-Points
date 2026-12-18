import T17.MapMixed
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
namespace Group15

theorem byCons {b n} {a : Row} {s : List Row}
    (x : accepted b n a) (y : ∀ t ∈ s, accepted b n t) :
    ∀ t ∈ (a::s), accepted b n t :=
  fun t h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ x) (y t)

theorem byAppend {b n} {s t : List Row}
    (x : ∀ r ∈ s, accepted b n r) (y : ∀ r ∈ t, accepted b n r) :
    ∀ r ∈ s ++ t, accepted b n r :=
  fun r h => (List.mem_append.mp h).elim (x r) (y r)

theorem byEmpty {b n} : ∀ r ∈ ([] : List Row), accepted b n r :=
  fun _ h => nomatch h
end Group15
end T17.Maps.Layers
