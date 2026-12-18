import T17.LabelsLarge

/-! Viable maxima in a grouped proof. All comparisons are weak at endpoints.
In particular uniqueness is tested only after eliminating impossible marks. -/
namespace T17.Labels
noncomputable section

structure Survives (Y : Config) (r : Row) (g : Group) (e : Event) : Prop where
  member : e ∈ r.events
  marked : active g e
  maximum : below Y (value Y e.added)
  large : 40 / 100 < value Y e.added
  other : second Y r e

structure Fits (Y : Config) (r : Row) (lo hi : Event → ℝ) : Prop where
  bounds : ∀ e ∈ r.events, lo e ≤ value Y e.added ∧ value Y e.added ≤ hi e

open scoped Classical in
def threshold (r : Row) (hi : Event → ℝ) (e : Event) : ℝ :=
  if e.vertical then 395 / 1000
  else if ∃ f ∈ r.events, f.added ≠ e.added ∧ 35 / 100 ≤ hi f then 38 / 100
  else 44 / 100

def viable (r : Row) (g : Group) (lo hi : Event → ℝ) (e : Event) : Prop :=
  e ∈ r.events ∧ active g e ∧ threshold r hi e ≤ hi e ∧ ∀ q ∈ r.events, lo q ≤ hi e

variable {Y : Config} {r : Row} {g : Group} {e : Event} {lo hi : Event → ℝ}

theorem Survives.threshold_le (h : Survives Y r g e) (hf : Fits Y r lo hi) :
    threshold r hi e ≤ value Y e.added :=
  if hv : e.vertical = true then
    have hh : (395:ℝ)/1000 ≤ value Y e.added :=
      (by norm_num : (395:ℝ)/1000 ≤ 40/100).trans h.large.le
    by simpa only [threshold, hv, if_true] using hh
  else
    have hv' := Bool.eq_false_iff.mpr hv
    if hex : ∃ f ∈ r.events, f.added ≠ e.added ∧ 35 / 100 ≤ hi f then
      have hh : (38:ℝ)/100 ≤ value Y e.added :=
        (by norm_num : (38:ℝ)/100 ≤ 40/100).trans h.large.le
      by simpa only [threshold, hv, Bool.false_eq_true, if_false, hex, if_true] using hh
    else
      have hh : (44:ℝ)/100 ≤ value Y e.added := le_of_not_gt fun hl =>
        (h.other hv' hl.le).elim fun f ⟨hm, hn, hg⟩ =>
          hex ⟨f, hm, hn, hg.le.trans (hf.bounds f hm).2⟩
      by simpa only [threshold, hv, Bool.false_eq_true, hex, if_false] using hh

theorem Survives.dominates (h : Survives Y r g e) (hr : r ∈ targets)
    (q : Event) (hq : q ∈ r.events) : value Y q.added ≤ value Y e.added :=
  h.maximum _ _ (added_diagonal hr (event_spec hr hq).2.2.1)

theorem Survives.viable (h : Survives Y r g e) (hr : r ∈ targets) (hf : Fits Y r lo hi) :
    viable r g lo hi e :=
  let hu := (hf.bounds e h.member).2
  ⟨h.member,h.marked,(h.threshold_le hf).trans hu,
   fun q hq => (hf.bounds q hq).1.trans ((h.dominates hr q hq).trans hu)⟩

theorem no_viable (hr : r ∈ targets) (hf : Fits Y r lo hi)
    (hempty : ∀ q, ¬ viable r g lo hi q) : ¬ ∃ p, Survives Y r g p :=
  fun ⟨p,h⟩ => hempty p (h.viable hr hf)

/-- The conclusion applies to every added pair, including a nonviable mark.
Take U to be the largest upper endpoint among the retained marks. -/
theorem cap_all {U : ℝ} (hr : r ∈ targets) (hf : Fits Y r lo hi)
    (hs : ∃ p, Survives Y r g p)
    (hub : ∀ q, viable r g lo hi q → hi q ≤ U) :
    ∀ f ∈ r.events, value Y f.added ≤ U :=
  hs.elim fun p h f hm =>
    (h.dominates hr f hm).trans ((hf.bounds p h.member).2.trans (hub p (h.viable hr hf)))

/-- The lower endpoint is raised only on the unique viable mark. -/
theorem unique_floor (hr : r ∈ targets) (hf : Fits Y r lo hi)
    (hs : ∃ p, Survives Y r g p) (huniq : ∀ q, viable r g lo hi q → q = e) :
    threshold r hi e ≤ value Y e.added ∧
    ∀ q ∈ r.events, lo q ≤ value Y e.added :=
  hs.elim fun _ h =>
    have hpe := huniq _ (h.viable hr hf)
    have he : Survives Y r g e := hpe ▸ h
    ⟨he.threshold_le hf, fun q hm => (hf.bounds q hm).1.trans (he.dominates hr q hm)⟩

end
end T17.Labels

