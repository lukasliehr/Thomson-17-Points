import T17.TreeMaximum
import T17.GroupPricing
import T17.PackedCoverage

/-! C17 pricing on the original certificate labelling.
The same proved contractions work with the real leaf specification and with
the natural-number checker used for the direct pilots. -/
namespace T17.Maximum

open T17.Labels T17.Trees T17.Grouped T17.Packed
noncomputable section

variable {Y : Config} {r : Row} {g : Group} {e : Event} {G : Grid}
    {p : Forest} {angles : Bool} {l : List Links.Incidence}

def pricing (hr : r ∈ targets) (ha : admissible Y) (hs : Survives Y r g e)
    {L : ℕ} {A : Table L} (hL : L ≤ 8) (hA : A.Sound G)
    (hG : Uses G r) (hb : Contains G (chords (Y ∘ order.symm)) full)
    (hg : Links.Consistent) (hl : ∀ a ∈ l, Links.Valid G (chords (Y ∘ order.symm)) a)
    (h : Replay ⟨trim r g, Links.propagate l, leaf A⟩ angles p false [full]) :
    Pricing (Y ∘ order.symm) p where
  degree := L
  allowed := hL
  table := A
  grid := G
  validTable := hA
  first := hb
  trim := trim r g
  angular := Links.propagate l
  trim_ok := trim_ok hr ha hs hG
  angular_ok := Links.propagate_sound hg l hl
  angles := angles
  runs := h

theorem strict (hr : r ∈ targets) (ha : admissible Y) (hs : Survives Y r g e)
    {L : ℕ} {A : Table L} (hL : L ≤ 8) (hA : A.Sound G)
    (hG : Uses G r) (hb : Contains G (chords (Y ∘ order.symm)) full)
    (hg : Links.Consistent) (hl : ∀ a ∈ l, Links.Valid G (chords (Y ∘ order.symm)) a)
    (h : Replay ⟨trim r g, Links.propagate l, leaf A⟩ angles p false [full])
    (hc : Closed p 1) : U < energy Y :=
  ((pricing hr ha hs hL hA hG hb hg hl h).strict (admissible_congruent (reorder Y) ha) hc).trans_eq
    (energy_congruent (reorder Y))

theorem compact_strict (hr : r ∈ targets) (ha : admissible Y) (hs : Survives Y r g e)
    {u : Fast.Catalog} (hA : u.table.Sound G)
    (hG : Uses G r) (hb : Contains G (chords (Y ∘ order.symm)) full)
    (hg : Links.Consistent) (hl : ∀ a ∈ l, Links.Valid G (chords (Y ∘ order.symm)) a)
    (h : Replay ⟨trim r g, Links.propagate l, u.priced⟩ angles p false [full])
    (hc : Closed p 1) : U < energy Y :=
  lt_of_not_ge fun hu =>
    let hz := admissible_congruent (reorder Y) ha
    let he := (energy_congruent (reorder Y)).le.trans hu
    reject (c := ⟨trim r g, Links.propagate l, u.priced⟩)
      (g := G) (x := chords (Y ∘ order.symm))
      ⟨trim_ok hr ha hs hG, Links.propagate_sound hg l hl, Fast.Catalog.priced_sound hA hz he⟩
      hc h hb

end
end T17.Maximum
