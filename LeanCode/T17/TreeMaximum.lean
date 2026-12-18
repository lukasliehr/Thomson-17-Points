import T17.LabelsViable
import T17.LinksPropagation
import T17.PackedLeaf
import T17.Minimizer

/-!
C17. Maximum contraction on the shared chord grid of the added diagonals.
The real configuration fixes one surviving maximum. A second mark is removed
only when its lower endpoint or its comparison with another upper endpoint
makes that choice impossible. Comparisons at shared cuts remain weak.
-/
namespace T17.Maximum

open T17.Labels T17.Trees
noncomputable section

def coord (e : Event) : Trees.Pair :=
  Packed.index (min e.added.1 e.added.2) (max e.added.1 e.added.2)

def lo (b : Box) (e : Event) := (b (coord e)).1
def hi (b : Box) (e : Event) := (b (coord e)).2

def minimum (f : Event → Cut) : List Event → Cut
  | [] => 32
  | e :: es => min (f e) (minimum f es)

def stop (r : Row) (b : Box) := minimum (hi b) r.events

def another (r : Row) (b : Box) (e : Event) : Bool :=
  r.events.any fun q => (q.added != e.added) && decide (lo b q < 31)

def limit (r : Row) (b : Box) (e : Event) : Cut :=
  if e.vertical then 27 else if another r b e then 28 else 23

def keep (r : Row) (g : Group) (b : Box) (e : Event) : Bool :=
  g.active.any (refers e) && decide (lo b e < limit r b e ∧ lo b e ≤ stop r b)

def chosen (r : Row) (g : Group) (b : Box) := r.events.filter (keep r g b)

def pred (j : Cut) : Cut := ⟨j.val - 1, by omega⟩
def succ (j : Cut) : Cut := Links.clip (j.val + 1)

def raised (r : Row) (b : Box) (h : Cut) (i : Trees.Pair) : Cut :=
  if r.events.any (fun q => coord q == i) && decide ((b i).1 < h)
    then min h (pred (b i).2) else (b i).1

def upperEnd (r : Row) (b : Box) (xs : List Event) (i : Trees.Pair) (l : Cut) : Cut :=
  match xs with
  | [p] =>
    if coord p = i then
      min (b i).2 (max (min (limit r b p) (stop r b)) (succ l))
    else (b i).2
  | _ => (b i).2

def updated (r : Row) (b : Box) (xs : List Event) : Box := fun i =>
  let l := raised r b (minimum (lo b) xs) i
  (l, upperEnd r b xs i l)

def trim (r : Row) (g : Group) (b : Box) : Option Box :=
  let xs := chosen r g b
  if xs.isEmpty then none else some (updated r b xs)

variable {Y : Config} {r : Row} {g : Group} {e q : Event} {G : Grid} {x : Chords} {b : Box}

structure Compatible (Y : Config) (r : Row) (G : Grid) (x : Chords) : Prop where
  common : ∀ q ∈ r.events, Links.uses G (coord q) 1
  nonneg : ∀ q ∈ r.events, 0 ≤ x (coord q)
  value_eq : ∀ q ∈ r.events, value Y q.added = 1 - x (coord q)^2 / 2

theorem minimum_le (f : Event → Cut) :
    ∀ {xs : List Event}, e ∈ xs → minimum f xs ≤ f e
  | [], h => (List.not_mem_nil h).elim
  | _ :: _, h =>
    (List.mem_cons.mp h).elim
      (fun he => he.symm ▸ min_le_left _ _)
      (fun he => (min_le_right _ _).trans (minimum_le f he))

theorem lower_minimum {a : Cut} {f : Event → Cut} :
    ∀ xs : List Event, (∀ q ∈ xs, a ≤ f q) → a ≤ minimum f xs
  | [], _ => show a.val ≤ 32 from by omega
  | q :: qs, h => le_min (h q (List.mem_cons_self ..))
      (lower_minimum qs fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem monotone_chord {i j : Cut} (h : i ≤ j) :
    Links.chord 1 i.val ≤ Links.chord 1 j.val :=
  Links.chord_mono (by decide) h (Nat.le_of_lt_succ j.isLt)

theorem chord_order {i j : Cut} (h : Links.chord 1 i.val ≤ Links.chord 1 j.val) : i ≤ j :=
  let ht : Links.cut 1 i.val ≤ Links.cut 1 j.val := by
    exact_mod_cast (div_le_div_iff_of_pos_right Links.Dpos).mp h
  let hi : 836660026 * (32-i.val) + 1157583691*i.val ≤
      836660026 * (32-j.val) + 1157583691*j.val := ht
  show i.val ≤ j.val from by omega

theorem grid31 : Links.grid 1 (31 : Cut).val < 35 / 100 := by
  norm_num [Links.grid, Links.cut, Links.chordLo, Links.chordHi, Links.D]

theorem grid27 : Links.grid 1 (27 : Cut).val < 395 / 1000 := by
  norm_num [Links.grid, Links.cut, Links.chordLo, Links.chordHi, Links.D]

theorem grid28 : Links.grid 1 (28 : Cut).val < 38 / 100 := by
  norm_num [Links.grid, Links.cut, Links.chordLo, Links.chordHi, Links.D]

theorem grid23 : Links.grid 1 (23 : Cut).val < 44 / 100 := by
  norm_num [Links.grid, Links.cut, Links.chordLo, Links.chordHi, Links.D]

theorem left_le (hc : Compatible Y r G x) (hq : q ∈ r.events) (hb : Contains G x b) :
    Links.chord 1 (lo b q).val ≤ x (coord q) :=
  (hc.common q hq _).ge.trans (hb (coord q)).1

theorem right_le (hc : Compatible Y r G x) (hq : q ∈ r.events) (hb : Contains G x b) :
    x (coord q) ≤ Links.chord 1 (hi b q).val :=
  (hb (coord q)).2.trans_eq (hc.common q hq _)

theorem lower_lt (hc : Compatible Y r G x) (hq : q ∈ r.events) (hb : Contains G x b)
    {k : Cut} (hk : Links.grid 1 k.val < value Y q.added) : lo b q < k :=
  let hu : value Y q.added ≤ Links.grid 1 (lo b q).val :=
    (hc.value_eq q hq).trans_le ((Links.le_grid_iff (hc.nonneg q hq)).mpr (left_le hc hq hb))
  lt_of_not_ge fun ht => hk.not_ge (hu.trans
    (Links.grid_antitone (by decide) ht (Nat.le_of_lt_succ (lo b q).isLt)))

theorem limit_lt (hc : Compatible Y r G x) (hs : Survives Y r g e)
    (hb : Contains G x b) : Links.grid 1 (limit r b e).val < value Y e.added :=
  if hv : e.vertical = true then
    by simpa only [limit, hv, if_true] using
      grid27.trans ((by norm_num : (395:ℝ)/1000 < 40/100).trans hs.large)
  else if hn : another r b e = true then
    by simpa only [limit, hv, hn, Bool.false_eq_true, if_false, if_true] using
      grid28.trans ((by norm_num : (38:ℝ)/100 < 40/100).trans hs.large)
  else
    let h₄ : (44:ℝ)/100 < value Y e.added :=
      lt_of_not_ge fun hbad =>
        (hs.other (Bool.eq_false_iff.mpr hv) hbad).elim fun q ⟨hq,hd,hg⟩ =>
          hn (List.any_eq_true.mpr ⟨q,hq,(Bool.and_eq_true ..).mpr
            ⟨bne_iff_ne.mpr hd,decide_eq_true (lower_lt hc hq hb (grid31.trans hg))⟩⟩)
    by simpa only [limit, hv, hn, Bool.false_eq_true, if_false] using grid23.trans h₄

theorem dominates (hr : r ∈ targets) (hc : Compatible Y r G x)
    (hs : Survives Y r g e) (hq : q ∈ r.events) : x (coord e) ≤ x (coord q) :=
  let hd : 1 - x (coord q)^2 / 2 ≤ 1 - x (coord e)^2 / 2 :=
    (hc.value_eq q hq).ge.trans ((hs.dominates hr q hq).trans_eq (hc.value_eq e hs.member))
  (sq_le_sq₀ (hc.nonneg e hs.member) (hc.nonneg q hq)).mp (by linarith only [hd])

theorem selected (hr : r ∈ targets) (hc : Compatible Y r G x)
    (hs : Survives Y r g e) (hb : Contains G x b) : e ∈ chosen r g b :=
  let hstop : lo b e ≤ stop r b :=
    lower_minimum r.events fun q hq => chord_order
      ((left_le hc hs.member hb).trans ((dominates hr hc hs hq).trans (right_le hc hq hb)))
  let hactive : g.active.any (refers e) = true :=
    by simpa only [List.any_eq_true, refers, Bool.and_eq_true, beq_iff_eq, active]
      using hs.marked
  List.mem_filter.mpr ⟨hs.member, (Bool.and_eq_true ..).mpr
    ⟨hactive,decide_eq_true ⟨lower_lt hc hs.member hb (limit_lt hc hs hb),hstop⟩⟩⟩


theorem le_chord_min {u : ℝ} {i j : Cut} (hi : u ≤ Links.chord 1 i.val)
    (hj : u ≤ Links.chord 1 j.val) : u ≤ Links.chord 1 (min i j).val :=
  (le_total i j).elim
    (fun h => by simpa only [min_eq_left h] using hi)
    (fun h => by simpa only [min_eq_right h] using hj)

theorem le_chord_minimum {u : ℝ} {f : Event → Cut}
    (htop : u ≤ Links.chord 1 (32 : Cut).val) :
    ∀ xs : List Event, (∀ q ∈ xs, u ≤ Links.chord 1 (f q).val) →
      u ≤ Links.chord 1 (minimum f xs).val
  | [], _ => htop
  | q :: qs, h => le_chord_min (h q (List.mem_cons_self ..))
      (le_chord_minimum htop qs fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem le_stop (hr : r ∈ targets) (hc : Compatible Y r G x)
    (hs : Survives Y r g e) (hb : Contains G x b) :
    x (coord e) ≤ Links.chord 1 (stop r b).val :=
  le_chord_minimum
    ((right_le hc hs.member hb).trans
      (monotone_chord (show hi b e ≤ (32 : Cut) from
        (Nat.le_of_lt_succ (hi b e).isLt))))
    r.events fun _ hq => (dominates hr hc hs hq).trans (right_le hc hq hb)

theorem le_limit (hc : Compatible Y r G x) (hs : Survives Y r g e) (hb : Contains G x b) :
    x (coord e) ≤ Links.chord 1 (limit r b e).val :=
  (Links.grid_le_iff (hc.nonneg e hs.member)).mp
    ((limit_lt hc hs hb).le.trans_eq (hc.value_eq e hs.member))

theorem raised_le (hr : r ∈ targets) (hc : Compatible Y r G x)
    (hs : Survives Y r g e) (hb : Contains G x b) (xs : List Event)
    (he : e ∈ xs) (i : Trees.Pair) : G i (raised r b (minimum (lo b) xs) i) ≤ x i :=
  if h : (r.events.any (fun q => coord q == i) && decide ((b i).1 < minimum (lo b) xs)) = true then
    let ⟨q, hq, hi⟩ := List.any_eq_true.mp ((Bool.and_eq_true ..).mp h).1
    let hg : Links.uses G i 1 := (beq_iff_eq.mp hi) ▸ hc.common q hq
    let hh := (min_le_left (minimum (lo b) xs) (pred (b i).2)).trans (minimum_le _ he)
    let hx : x (coord e) ≤ x i := (dominates hr hc hs hq).trans_eq
      (congrArg x (beq_iff_eq.mp hi))
    by simpa only [raised, h, if_true] using
      (hg _).le.trans ((monotone_chord hh).trans ((left_le hc hs.member hb).trans hx))
  else by simpa only [raised, h, Bool.false_eq_true, if_false] using (hb i).1

theorem upper_le (hr : r ∈ targets) (hc : Compatible Y r G x)
    (hs : Survives Y r g e) (hb : Contains G x b) (xs : List Event) (he : e ∈ xs)
    (i : Trees.Pair) (l : Cut) : x i ≤ G i (upperEnd r b xs i l) :=
  match xs with
  | [] => (List.not_mem_nil he).elim
  | [q] =>
    let hq : q = e := (List.mem_singleton.mp he).symm
    if hi : coord e = i then
      let hcap := (le_chord_min (le_limit hc hs hb) (le_stop hr hc hs hb)).trans
        (monotone_chord (le_max_left _ (succ l)))
      let hu := le_chord_min (right_le hc hs.member hb) hcap
      by simpa only [upperEnd, hq, ← hi, if_true, Maximum.hi] using
        hu.trans_eq (hc.common e hs.member _).symm
    else by simpa only [upperEnd, hq, hi, if_false] using (hb i).2
  | _ :: _ :: _ => (hb i).2

theorem retains (hr : r ∈ targets) (hc : Compatible Y r G x)
    (hs : Survives Y r g e) : Packed.Retains G x (trim r g) :=
  fun b hb =>
    let he := selected hr hc hs hb
    let hn : ¬ (chosen r g b).isEmpty = true := fun hn =>
      List.not_mem_nil ((List.isEmpty_iff.mp hn) ▸ he)
    ⟨updated r b (chosen r g b), by simp only [trim, hn, Bool.false_eq_true, if_false],
      fun i => ⟨raised_le hr hc hs hb _ he i, upper_le hr hc hs hb _ he i _⟩⟩


theorem reorder (Y : Config) : congruent (Y ∘ order.symm) Y :=
  ⟨LinearIsometryEquiv.refl ℝ V, order.symm, fun _ => rfl⟩

theorem sep (hr : r ∈ targets) (he : e ∈ r.events) : e.added.1 ≠ e.added.2 :=
  fun h =>
    let hb := (event_spec hr he).2.2.1
    Bool.false_ne_true (by simpa only [h, no_loop] using hb)

theorem repack {e : Event} (hne : e.added.1 ≠ e.added.2) (hY : admissible Y) :
    value Y e.added = 1 - Packed.chords (Y ∘ order.symm) (coord e)^2 / 2 :=
  let ha := admissible_congruent (reorder Y) hY
  (lt_or_gt_of_ne hne).elim
    (fun hlt => by
      rw [coord, min_eq_left hlt.le, max_eq_right hlt.le, Packed.chords_index _ hlt,
        Packed.chord_inner ha]
      rfl)
    (fun hgt => by
      rw [coord, min_eq_right hgt.le, max_eq_left hgt.le, Packed.chords_index _ hgt,
        Packed.chord_inner ha, value, ip]
      exact real_inner_comm _ _)

def Uses (G : Grid) (r : Row) := ∀ p ∈ r.events, Links.uses G (coord p) 1

theorem compatible (hr : r ∈ targets) (ha : admissible Y) (hG : Uses G r) :
    Compatible Y r G (Packed.chords (Y ∘ order.symm)) :=
  ⟨hG, fun _ _ => norm_nonneg _, fun _ he => repack (sep hr he) ha⟩

theorem trim_ok (hr : r ∈ targets) (ha : admissible Y) (hs : Survives Y r g e)
    (hG : Uses G r) :
    Packed.Retains G (Packed.chords (Y ∘ order.symm)) (trim r g) :=
  retains hr (compatible hr ha hG) hs

end
end T17.Maximum
