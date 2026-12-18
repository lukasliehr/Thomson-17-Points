import T17.TreeGroupRoot
import T17.Links
import T17.LinksExterior

/-! Verify all C17 angular coordinate assignments against the labelled
grid and the 345 incidences of Section 13. -/
namespace T17.Maximum

open T17.Packed T17.Labels T17.V34Batch CAP
noncomputable section

def spanID (s : ℕ) : Fin 10 := if s = 0 then 6 else if s = 1 then 5 else 1

def sameGrid (w : ℕ) (a : Links.Incidence) : Bool :=
  (slot 4 w a.leftCoord.val == (spanID a.leftSpan).val) &&
  (slot 4 w a.rightCoord.val == (spanID a.rightSpan).val) &&
  (slot 4 w a.oppCoord.val == (spanID 2).val)

def aligned (f : Links.Fan) (k : Fin 3) : Bool :=
  joins (unpair (f.inc k).leftCoord) f.center (f.left k) &&
  joins (unpair (f.inc k).rightCoord) f.center (f.right k) &&
  joins (unpair (f.inc k).oppCoord) (f.left k) (f.right k)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem grid_match : targets.all (fun r => (Links.rowLinks r).all (sameGrid (word r))) =
    true := by decide +kernel

theorem pair_match : Links.fans.all (fun f => decide (∀ k, aligned f k = true)) =
    true := by decide +kernel

theorem span_match : ∀ s : Fin 3,
    a (spanID s.val) = (Links.chordLo s : ℤ) ∧
    b (spanID s.val) = (Links.chordHi s : ℤ) ∧
    (bounds (spanID s.val)).h * 1000000 ≤ Links.hi s * (bounds (spanID s.val)).n := by
  decide +kernel

variable {r : Row} {Y : Config} {p : Trees.Pair} {s : ℕ} {i j : Vertex}

theorem on_grid (hr : r ∈ targets) (hs : s < 3)
    (hp : (job r hr).cell p = spanID s) : Links.uses (job r hr).grid p s := by
  intro k
  simp only [Fast.Job.grid, hp, Bern.gridAt, Bern.endpoint, Links.chord, Links.cut,
    (span_match ⟨s,hs⟩).1, (span_match ⟨s,hs⟩).2.1, Int.cast_add, Int.cast_mul,
    Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub (Nat.le_of_lt_succ k.isLt), Nat.cast_ofNat]
  exact congrArg₂ (· / ·) (by ring) (by norm_num [Bern.D, Links.D])

theorem gram_eq (ha : admissible Y) (p : Trees.Pair) :
    Links.gram (chords (Y ∘ order.symm)) p = ip Y (unpair p).1 (unpair p).2 :=
  (chord_inner (admissible_congruent (reorder Y) ha) (unpair p).1 (unpair p).2)

theorem gram_actual (ha : admissible Y) (hj : joins (unpair p) i j = true) :
    Links.gram (chords (Y ∘ order.symm)) p = ip Y i j :=
  (gram_eq ha p).trans (value_of_joins Y hj)

theorem gram_cap (hr : r ∈ targets) (ha : admissible Y) (hc : capped Y)
    (he : Pilot.Upper Y r.additions) (hy : realizes Y r.additions)
    (hu : Labels.below Y (65/100)) (hs : s < 3) (hp : (job r hr).cell p = spanID s) :
    Links.gram (chords (Y ∘ order.symm)) p ≤ (Links.hi s : ℝ)/1000000 :=
  let hb := (fits_mem ha hc he hy hu (each_root hr p)).2
  let hh := (span_match ⟨s,hs⟩).2.2
  let hn := (round_endpoints (spanID s)).2.1
  let hv : ((bounds (spanID s)).h:ℝ) * 1000000 ≤
      (Links.hi s : ℝ) * (bounds (spanID s)).n := by exact_mod_cast hh
  by
    rw [gram_eq ha]
    exact (hp ▸ hb : ip Y (unpair p).1 (unpair p).2 ≤
      (↑(bounds (spanID s)).h:ℝ)/(bounds (spanID s)).n).trans
      ((div_le_div_iff₀ (Int.cast_pos.mpr hn) (by norm_num : (0:ℝ)<1000000)).mpr hv)


theorem origin {z : Links.Incidence} (hz : z ∈ Links.rowLinks r) :
    ∃ f ∈ Links.fans, f.graph = r.graph ∧ ∃ k : Fin 3, z = f.inc k :=
  (List.mem_flatMap.mp hz).elim fun f ⟨hf,hm⟩ =>
    let hp : z = f.first ∨ z = f.second ∨ z = f.third := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using hm
    ⟨f,(List.mem_filter.mp hf).1,beq_iff_eq.mp (List.mem_filter.mp hf).2,
      hp.elim (fun h => ⟨0,h⟩) (fun h => h.elim (fun he => ⟨1,he⟩) (fun he => ⟨2,he⟩))⟩

theorem incidence_star (ha : admissible Y) (hw : starLaws Y r)
    {z : Links.Incidence} (hz : z ∈ Links.rowLinks r) :
    let x := chords (Y ∘ order.symm)
    Angle.admissibleStar (Links.gram x z.leftCoord)
      (Links.gram x z.rightCoord) (Links.gram x z.oppCoord) :=
  let ⟨f,hf,hg,k,hk⟩ := origin hz
  let h1 : ∀ k, aligned f k = true :=
    of_decide_eq_true (List.all_eq_true.mp pair_match f hf)
  let h2 := (Bool.and_eq_true ..).mp (h1 k)
  let h3 := (Bool.and_eq_true ..).mp h2.1
  by
    simp only [hk, gram_actual ha h3.1, gram_actual ha h3.2, gram_actual ha h2.2]
    exact hw f hf hg k

theorem valid (hr : r ∈ targets) (ha : admissible Y) (hc : capped Y)
    (he : Pilot.Upper Y r.additions) (hy : realizes Y r.additions)
    (hu : Labels.below Y (65/100)) (hw : starLaws Y r) :
    ∀ z ∈ Links.rowLinks r, Links.Valid (job r hr).grid (chords (Y ∘ order.symm)) z :=
  fun z hz =>
    let h0 := Links.checked_spans (Links.mem_incidences hz)
    let h1 := (Bool.and_eq_true ..).mp
      (List.all_eq_true.mp (List.all_eq_true.mp grid_match r hr) z hz)
    let h2 := (Bool.and_eq_true ..).mp h1.1
    let hL : (job r hr).cell z.leftCoord = spanID z.leftSpan := Fin.ext (beq_iff_eq.mp h2.1)
    let hR : (job r hr).cell z.rightCoord = spanID z.rightSpan := Fin.ext (beq_iff_eq.mp h2.2)
    let hO : (job r hr).cell z.oppCoord = spanID 2 := Fin.ext (beq_iff_eq.mp h1.2)
    let hls : z.leftSpan < 3 := h0.1.trans (by decide)
    let hrs : z.rightSpan < 3 := h0.2.1.trans (by decide)
    ⟨h0, on_grid hr hls hL, on_grid hr hrs hR, on_grid hr (by decide : 2 < 3) hO,
      gram_cap hr ha hc he hy hu hls hL, gram_cap hr ha hc he hy hu hrs hR,
      incidence_star ha hw hz⟩


variable {g : Group} {e : Event} {plan : Grouped.Forest} {angles : Bool}

/-- The direct, typed-witness interface required by Grouped.Pricing.
All arithmetic and traversal of the supplied replay is still mandatory. -/
def make_pricing (hr : r ∈ targets) (ha : admissible Y) (hc : capped Y)
    (he : Pilot.Upper Y r.additions) (hy : realizes Y r.additions)
    (hs : Survives Y r g e) (hu : value Y e.added < 65/100) (hw : starLaws Y r)
    (h : Grouped.Replay
      ⟨trim r g, Links.propagate (Links.rowLinks r), Packed.leaf (job r hr).table⟩
      angles plan false [Trees.full]) : Grouped.Pricing (Y ∘ order.symm) plan :=
  pricing hr ha hs (by decide : 5 ≤ 8) (job r hr).table_sound (uses hr)
    (first hr ha hc he hy (ceiling hs hu)) Links.consistent
    (valid hr ha hc he hy (ceiling hs hu) hw) h

/-- C17 with the compressed payload. No assumption about the table or
contraction algorithm remains in the input. The geometric star laws and
the exact successful replay are necessary. -/
theorem grouped_bound (hr : r ∈ targets) (ha : admissible Y) (hc : capped Y)
    (he : Pilot.Upper Y r.additions) (hy : realizes Y r.additions)
    (hs : Survives Y r g e) (hu : value Y e.added < 65/100) (hw : starLaws Y r)
    (h : Grouped.Replay
      ⟨trim r g, Links.propagate (Links.rowLinks r), (catalog r hr).priced⟩
      angles plan false [Trees.full]) (hp : Grouped.Closed plan 1) : U < energy Y :=
  from_run hr ha hc he hy hs hu Links.consistent
    (valid hr ha hc he hy (ceiling hs hu) hw) h hp

end
end T17.Maximum
