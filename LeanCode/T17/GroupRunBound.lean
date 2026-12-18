import T17.GroupRunPiece

/-! C17. A checked interior subtree supplies a strict bound for every
candidate in any one of its actual pending boxes. -/
namespace T17.GroupRun
open Trees V34Batch Grouped
noncomputable section

variable {r : Labels.Row} {g : Labels.Group} {e : Labels.Event} {Y : Config}

theorem classifier (hr : r ∈ Labels.targets) (ha : admissible Y) (hc : Labels.capped Y)
    (he : Pilot.Upper Y r.additions) (hy : Labels.realizes Y r.additions)
    (hs : Labels.Survives Y r g e) (hu : Labels.value Y e.added < 65/100)
    (hw : Labels.starLaws Y r) (hl : energy Y ≤ U) :
    Sound (source r g).checker (Maximum.job r hr).grid (Packed.chords (Y ∘ Labels.order.symm)) :=
  let h := Maximum.reorder Y
  ⟨Maximum.trim_ok hr ha hs (Maximum.uses hr),
    Links.propagate_sound Links.consistent _
      (Maximum.valid hr ha hc he hy (Maximum.ceiling hs hu) hw),
    Fast.Catalog.priced_sound (Maximum.catalog_sound hr)
      (admissible_congruent h ha) ((energy_congruent h).le.trans hl)⟩

theorem pending {p : Forest} {en : Bool} {s : List ℕ} {m n : ℕ}
    (hr : r ∈ Labels.targets) (ha : admissible Y) (hc : Labels.capped Y)
    (he : Pilot.Upper Y r.additions) (hy : Labels.realizes Y r.additions)
    (hs : Labels.Survives Y r g e) (hu : Labels.value Y e.added < 65/100)
    (hw : Labels.starLaws Y r) (h : Proof (source r g) p en s)
    (hp : Closed p m) (hl : s.length = m) (hn : n ∈ s)
    (hb : Contains (Maximum.job r hr).grid (Packed.chords (Y ∘ Labels.order.symm)) (box n)) :
    U < energy Y :=
  lt_of_not_ge fun hbad =>
    Grouped.excluded (classifier hr ha hc he hy hs hu hw hbad) hp
      ((List.length_map ..).trans hl) h (box n) (List.mem_map_of_mem hn) hb

end
end T17.GroupRun
#print axioms T17.GroupRun.pending
