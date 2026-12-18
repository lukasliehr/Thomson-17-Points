import T17.LinksCells
import T17.LinksSound
import T17.AngleTables

/-! Forward and both reverse angle restrictions on closed chord cells. -/
namespace T17.Links
noncomputable section

/-- The endpoint implication supplied by the angular tables. -/
def Consistent : Prop :=
  ∀ {A B i j k : Nat} {p q t : ℝ}, A < 2 → B < 2 → i < 32 → j < 32 → k < 32 →
    p ≤ Angle.upper A i → q ≤ Angle.upper B j → Angle.grid 2 (k+1) ≤ t →
    Angle.admissibleStar p q t →
    Angle.X A B i j ≤ k ∧ i < Angle.Y A B j k ∧ j < Angle.Y B A i k

/-- For each tightened coordinate apply the implication to the segment
actually containing the product, allowing equality at either boundary. -/
theorem tighten (h : Consistent) {A B i j k u v w : Nat} {p q t : ℝ}
    (ha : A < 2) (hb : B < 2)
    (hA : Held A p i u) (hB : Held B q j v) (hC : Held 2 t k w)
    (hp : p ≤ (hi A : ℝ)/1000000) (hq : q ≤ (hi B : ℝ)/1000000)
    (hs : Angle.admissibleStar p q t) :
    Held 2 t (max k (Angle.X A B i j)) w ∧
    Held A p i (min u (Angle.Y A B j (w-1))) ∧
    Held B q j (min v (Angle.Y B A i (w-1))) :=
  have hi' := hA.nonempty.trans_le hA.valid
  have hj' := hB.nonempty.trans_le hB.valid
  have hw := hC.nonempty
  have hw' := hC.valid
  have hk : w-1 < 32 := by omega
  have ht : Angle.grid 2 (w-1+1) ≤ t := (show w-1+1 = w by omega).symm ▸ hC.lower
  have hpa : p ≤ Angle.upper A i := le_min hA.upper hp
  have hqb : q ≤ Angle.upper B j := le_min hB.upper hq
  ⟨hC.raise (by decide) (fun l _ hl hc =>
      (h ha hb hi' hj' (hl.trans_le hw') hpa hqb hc.1 hs).1),
   hA.lowerEnd (by omega) (fun l _ hl hc =>
      (h ha hb (hl.trans_le hA.valid) hj' hk (le_min hc.2 hp) hqb ht hs).2.1),
   hB.lowerEnd (by omega) (fun l _ hl hc =>
      (h ha hb hi' (hl.trans_le hB.valid) hk hpa (le_min hc.2 hq) ht hs).2.2)⟩

def clip (k : Nat) : Trees.Cut := ⟨min k 32, Nat.lt_succ_of_le (min_le_right _ _)⟩

def gram (x : Trees.Chords) (a : Trees.Pair) : ℝ := 1 - (x a)^2 / 2

theorem endpoints {g : Trees.Grid} {x : Trees.Chords} {a : Trees.Pair} {s i j : Nat}
    (hg : uses g a s) (hx : 0 ≤ x a) (h : Held s (gram x a) i j) :
    g a (clip i) ≤ x a ∧ x a ≤ g a (clip j) :=
  have h1 := (le_grid_iff hx).mp h.upper
  have h2 := (grid_le_iff hx).mp h.lower
  have h3 : i ≤ 32 := h.nonempty.le.trans h.valid
  ⟨(hg (clip i)).le.trans (by simpa only [clip, min_eq_left h3] using h1),
   le_trans (by simpa only [clip, min_eq_left h.valid] using h2) (hg (clip j)).ge⟩

/-- A geometric obligation per incidence. Grid identities and the two radial
caps are separate from the actual angular inequality. -/
structure Valid (g : Trees.Grid) (x : Trees.Chords) (a : Incidence) : Prop where
  spans : a.leftSpan < 2 ∧ a.rightSpan < 2 ∧ a.oppSpan = 2
  left : uses g a.leftCoord a.leftSpan
  right : uses g a.rightCoord a.rightSpan
  opposite : uses g a.oppCoord 2
  capLeft : gram x a.leftCoord ≤ (hi a.leftSpan : ℝ)/1000000
  capRight : gram x a.rightCoord ≤ (hi a.rightSpan : ℝ)/1000000
  star : Angle.admissibleStar (gram x a.leftCoord) (gram x a.rightCoord) (gram x a.oppCoord)

def proper (a : Incidence) (b : Trees.Box) : Prop :=
  (b a.leftCoord).1 < (b a.leftCoord).2 ∧ (b a.rightCoord).1 < (b a.rightCoord).2 ∧
    (b a.oppCoord).1 < (b a.oppCoord).2

instance (a : Incidence) (b : Trees.Box) : Decidable (proper a b) :=
  inferInstanceAs (Decidable (_ < _ ∧ _ < _ ∧ _ < _))

def pivot (a : Incidence) (b : Trees.Box) : Nat :=
  Angle.X a.leftSpan a.rightSpan (b a.leftCoord).1.val (b a.rightCoord).1.val

def updated (a : Incidence) (b : Trees.Box) : Trees.Box :=
  let i := (b a.leftCoord).1.val
  let j := (b a.rightCoord).1.val
  let k := (b a.oppCoord).2.val - 1
  let w := clip (max (b a.oppCoord).1.val (pivot a b))
  let u := clip (min (b a.leftCoord).2.val (Angle.Y a.leftSpan a.rightSpan j k))
  let v := clip (min (b a.rightCoord).2.val (Angle.Y a.rightSpan a.leftSpan i k))
  Trees.below (Trees.below (Trees.above b a.oppCoord w) a.leftCoord u) a.rightCoord v

/-- Apply constraints only to nonempty cell ranges. Skipping a degenerate
range weakens the exclusion but preserves every feasible point. -/
def trim (a : Incidence) (b : Trees.Box) : Option Trees.Box :=
  if proper a b then
    if pivot a b < (b a.oppCoord).2.val then some (updated a b) else none
  else some b

theorem trim_sound (h : Consistent) {g : Trees.Grid} {x : Trees.Chords} {a : Incidence}
    (hv : Valid g x a) (b : Trees.Box) (hb : Trees.Contains g x b) :
    ∃ c, trim a b = some c ∧ Trees.Contains g x c :=
  if hp : proper a b then
    have hA := held_of_contains hv.left hb hp.1
    have hB := held_of_contains hv.right hb hp.2.1
    have hC := held_of_contains hv.opposite hb hp.2.2
    have ht := tighten h hv.spans.1 hv.spans.2.1 hA hB hC hv.capLeft hv.capRight hv.star
    have hn : ∀ {d : Trees.Pair} {s : Nat}, uses g d s → 0 ≤ x d :=
      fun {_ _} h0 => (chord_nonneg _ _).trans ((h0 _).ge.trans (hb _).1)
    have hx : pivot a b < (b a.oppCoord).2.val :=
      (le_max_right _ _).trans_lt ht.1.nonempty
    have h1 := (endpoints (x := x) hv.opposite (hn hv.opposite) ht.1).1
    have h2 := (endpoints (x := x) hv.left (hn hv.left) ht.2.1).2
    have h3 := (endpoints (x := x) hv.right (hn hv.right) ht.2.2).2
    ⟨updated a b, by simp only [trim, hp, hx, if_true],
      Trees.below_contains (Trees.below_contains (Trees.above_contains hb h1) h2) h3⟩
  else ⟨b, by simp only [trim, hp, if_false], hb⟩

def propagate : List Incidence → Trees.Box → Option Trees.Box
  | [], b => some b
  | a :: as, b => (trim a b).bind (propagate as)

theorem propagate_sound (h : Consistent) {g : Trees.Grid} {x : Trees.Chords} :
    ∀ (l : List Incidence), (∀ a ∈ l, Valid g x a) → ∀ b, Trees.Contains g x b →
      ∃ c, propagate l b = some c ∧ Trees.Contains g x c
  | [], _, b, hb => ⟨b, rfl, hb⟩
  | a :: as, hv, b, hb =>
    (trim_sound h (hv a (List.mem_cons_self ..)) b hb).elim fun c ⟨hc,hc'⟩ =>
      (propagate_sound h as (fun d hd => hv d (List.mem_cons_of_mem _ hd)) c hc').elim
        fun d ⟨hd,hd'⟩ => ⟨d, by simp only [propagate, hc, Option.bind_some, hd], hd'⟩

end
end T17.Links

