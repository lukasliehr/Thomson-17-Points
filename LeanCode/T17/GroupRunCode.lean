import T17.TreeGroupData

/-! C17 grouped replay. Packed implementations of the two contractions.
Only a marked coordinate may be changed by maximum propagation. -/
namespace T17.GroupRun
open Trees V34Batch CAP
noncomputable section

/-- Overwrite the marked coordinates with the values from a simultaneous update. -/
def replace (b : Box) (x : ℕ) : List Pair → ℕ
  | [] => x
  | i :: is =>
    let t := replace b x is
    lowerCode (upperCode t i (b i).1) i (b i).2

theorem replace_spec (b : Box) (x : ℕ) : ∀ (l : List Pair) (j : Pair),
    box (replace b x l) j = if j ∈ l then b j else box x j
  | [], j => by simp [replace]
  | i :: is, j => by
    by_cases h : j = i <;> simp [replace, box_lower, box_upper, below, above, h, replace_spec b x is j]

variable {r : Labels.Row} {g : Labels.Group} {b : Box} {x : ℕ}

theorem unmarked (hm : j ∉ r.events.map Maximum.coord)
    (a : List Labels.Event) (ha : ∀ e ∈ a, e ∈ r.events) :
    Maximum.updated r b a j = b j :=
  have hn : r.events.any (fun q => Maximum.coord q == j) = false :=
    Bool.eq_false_iff.mpr fun h =>
      (List.any_eq_true.mp h).elim fun e ⟨he,hq⟩ =>
        hm (List.mem_map.mpr ⟨e,he,beq_iff_eq.mp hq⟩)
  match a with
  | [] => by simp [Maximum.updated, Maximum.raised, hn, Maximum.upperEnd]
  | [p] =>
    have hp : Maximum.coord p ≠ j := fun h => hm (List.mem_map.mpr ⟨p,ha p (by simp),h⟩)
    by simp [Maximum.updated, Maximum.raised, hn, Maximum.upperEnd, hp]
  | _ :: _ :: _ => by simp [Maximum.updated, Maximum.raised, hn, Maximum.upperEnd]

def maximum (r : Labels.Row) (g : Labels.Group) (x : ℕ) : Option ℕ :=
  let a := Maximum.chosen r g (box x)
  if a.isEmpty then none else
    some (replace (Maximum.updated r (box x) a) x (r.events.map Maximum.coord))

theorem maximum_spec (r : Labels.Row) (g : Labels.Group) (x : ℕ) :
    (maximum r g x).map box = Maximum.trim r g (box x) :=
  let a := Maximum.chosen r g (box x)
  have hw : ∀ e ∈ a, e ∈ r.events := fun _ h => (List.mem_filter.mp h).1
  have he : box (replace (Maximum.updated r (box x) a) x (r.events.map Maximum.coord)) =
      Maximum.updated r (box x) a :=
    funext fun j => (replace_spec _ _ _ j).trans
      (if h : j ∈ r.events.map Maximum.coord then if_pos h
       else (if_neg h).trans (unmarked h a hw).symm)
  by simp only [maximum, Maximum.trim, apply_ite (Option.map box), Option.map_none, Option.map_some, he, a]

def contract (a : Links.Incidence) (x : ℕ) : ℕ :=
  let b := box x
  let i := (b a.leftCoord).1.val
  let j := (b a.rightCoord).1.val
  let k := (b a.oppCoord).2.val - 1
  let w := Links.clip (max (b a.oppCoord).1.val (Links.pivot a b))
  let u := Links.clip (min (b a.leftCoord).2.val (Angle.Y a.leftSpan a.rightSpan j k))
  let v := Links.clip (min (b a.rightCoord).2.val (Angle.Y a.rightSpan a.leftSpan i k))
  lowerCode (lowerCode (upperCode x a.oppCoord w) a.leftCoord u) a.rightCoord v

theorem contract_spec (a : Links.Incidence) (x : ℕ) :
    box (contract a x) = Links.updated a (box x) := by
  simp only [contract, box_lower, box_upper, Links.updated]

def angle (a : Links.Incidence) (x : ℕ) : Option ℕ :=
  if Links.proper a (box x) then
    if Links.pivot a (box x) < (box x a.oppCoord).2.val then some (contract a x) else none
  else some x

theorem angle_spec (a : Links.Incidence) (x : ℕ) :
    (angle a x).map box = Links.trim a (box x) := by
  simp only [angle, Links.trim, apply_ite (Option.map box), Option.map_some,
    contract_spec, Option.map_none]

def propagate : List Links.Incidence → ℕ → Option ℕ
  | [], t => some t
  | a :: as, t => (angle a t).bind (fun w => frcN w (propagate as))

theorem propagate_spec : ∀ (as : List Links.Incidence) (t : ℕ),
    (propagate as t).map box = Links.propagate as (box t)
  | [], _ => rfl
  | a :: as, t =>
    have hu (w : ℕ) : frcN w (propagate as) = propagate as w := rfl
    by simp only [propagate, hu, Option.map_bind, Function.comp_def, propagate_spec as, Links.propagate,
       ← angle_spec a t, Option.bind_map]

end
end T17.GroupRun
