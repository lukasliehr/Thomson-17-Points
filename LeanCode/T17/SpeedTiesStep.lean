import T17.SpeedTies

/-! A failing probe is introduced only by a split at precisely its own
pair and cut. A maximum or angular contraction cannot create any fact. -/
noncomputable section
namespace T17.Speed.Ties
open Trees V34Batch Grouped CAP GroupRun Orbit

abbrev Entry := ℕ × List Test
abbrev State := List Entry

def empty (s : List ℕ) : State := s.map fun w => (w,[])

def decorate : List ℕ → List (List Test) → State
  | [], _ => []
  | w::s, l::t => (w,l) :: decorate s t
  | w::s, [] => (w,[]) :: empty s

def Away (G : Grid) (x : Chords) (e : Entry) : Prop :=
  Facts G x e.2 → ¬ Contains G x (box e.1)

def Clear (G : Grid) (x : Chords) (s : State) : Prop :=
  ∀ e ∈ s, Away G x e

variable {G : Grid} {x : Chords} {b : Box} {l : List Test}
  {d : Data} {o : Guide} {s t : State} {w k : ℕ} {op : Op ℕ}

theorem clear_empty {a : List ℕ} :
    Clear G x (empty a) ↔ Excluded G x (a.map box) := by
  simp [Clear,Away,empty,Excluded,Facts]

theorem clear_cons {e : Entry} : Clear G x (e :: s) ↔ Away G x e ∧ Clear G x s := by
  simp [Clear]

theorem clear_append : Clear G x (s ++ t) ↔ Clear G x s ∧ Clear G x t := by
  simp [Clear,or_imp,forall_and]

theorem Facts.cons {t : Test} (hf : Facts G x l) (h : ¬ passes G x t) :
    Facts G x (t::l) := by simpa [Facts,h] using hf

def tag (l : List Test) (i : Trees.Pair) (c : Cut) (high : Bool) :=
  (⟨i,c,high⟩ : Test) :: l

/-- With a nonzero hint, one side is treated as strict. The two outputs
always cover the real input, regardless of the hint and the traversal order. -/
def remember (l : List Test) (mode : ℕ) : Op ℕ → List ℕ → State
  | .split i c first, [a,b] =>
      if Nat.beq mode 0 then [(a,l),(b,l)]
      else
        let high := Nat.beq mode 2
        if first == high then [(a,l),(b,tag l i c high)]
        else [(a,tag l i c high),(b,l)]
  | _, u => u.map (fun v => (v,l))

theorem split_low {a b : ℕ} {i : Trees.Pair} {c : Cut}
    (hf : Facts G x l) (hc : Contains G x (box w))
    (ha : box a = below (box w) i c) (hb : box b = above (box w) i c)
    (ht : Away G x (a,l)) (hu : Away G x (b,tag l i c false)) : False := by
  by_cases h : x i ≤ G i c
  · exact ht hf (ha.symm ▸ below_contains hc h)
  · exact hu (hf.cons (by simpa [passes] using h)) (hb.symm ▸ above_contains hc (le_of_not_ge h))

theorem split_high {a b : ℕ} {i : Trees.Pair} {c : Cut}
    (hf : Facts G x l) (hc : Contains G x (box w))
    (ha : box a = below (box w) i c) (hb : box b = above (box w) i c)
    (ht : Away G x (a,tag l i c true)) (hu : Away G x (b,l)) : False := by
  by_cases h : G i c ≤ x i
  · exact hu hf (hb.symm ▸ above_contains hc h)
  · exact ht (hf.cons (by simpa [passes] using h)) (ha.symm ▸ below_contains hc (le_of_not_ge h))

theorem split_closed {a b : ℕ} {i : Trees.Pair} {c : Cut}
    (hf : Facts G x l) (hc : Contains G x (box w))
    (ha : box a = below (box w) i c) (hb : box b = above (box w) i c)
    (ht : Away G x (a,l)) (hu : Away G x (b,l)) : False :=
  (closed_split hc i c).elim (fun h => ht hf (ha.symm ▸ h)) (fun h => hu hf (hb.symm ▸ h))

theorem pushed {i : Trees.Pair} {c : Cut} {first : Bool} {m : ℕ}
    (hf : Facts G x l) (hc : Contains G x (box w))
    (ht : Clear G x (remember l m (.split i c first) (push w i c first []))) : False := by
  cases first <;> cases hm : Nat.beq m 0 <;> cases hn : Nat.beq m 2 <;>
    simp [push,remember,hm,hn,clear_cons] at ht
  · exact split_low hf hc (box_lower w i c) (box_upper w i c) ht.1 ht.2.1
  · exact split_high hf hc (box_lower w i c) (box_upper w i c) ht.1 ht.2.1
  · exact split_closed hf hc (box_lower w i c) (box_upper w i c) ht.1 ht.2.1
  · exact split_closed hf hc (box_lower w i c) (box_upper w i c) ht.1 ht.2.1
  · exact split_low hf hc (box_lower w i c) (box_upper w i c) ht.2.1 ht.1
  · exact split_high hf hc (box_lower w i c) (box_upper w i c) ht.2.1 ht.1
  · exact split_closed hf hc (box_lower w i c) (box_upper w i c) ht.2.1 ht.1
  · exact split_closed hf hc (box_lower w i c) (box_upper w i c) ht.2.1 ht.1

theorem core_sound {m : ℕ} {u : List ℕ}
    (hv : Loose.Valid d G x) (hp : d.prices.good op = true)
    (he : core w op = some u) (ht : Clear G x (remember l m op u))
    (hf : Facts G x l) (hc : Contains G x (box w)) : False := by
  cases op with
  | split i c first =>
    simp only [core, Option.ite_none_right_eq_some, Option.some.injEq] at he
    rw [← he.2] at ht
    exact pushed hf hc ht
  | price a =>
    have ha := core_spec hp he
    simp only [stepCore,Option.ite_none_right_eq_some,Option.some.injEq] at ha
    exact hv.sound.price _ a ha.1 hc
  | _ => contradiction

theorem remember_sound {m : ℕ} {u : List ℕ}
    (hv : Loose.Valid d G x) (hp : d.prices.good op = true)
    (he : Loose.one d k w op = some u) (ht : Clear G x (remember l m op u)) :
    Away G x (w,l) := by
  intro hf hc
  unfold Loose.one at he
  split at he
  · exact core_sound hv hp he ht hf hc
  obtain ⟨v,hv',hh⟩ := Loose.trim_sound hv.sound k w hc
  obtain ⟨z,hz,hz'⟩ := Loose.select_sound _ (Nat.shiftRight k 1) _ hv.angles hh
  rw [hv', Option.map_some, hz] at he
  exact core_sound hv hp (w:=z) he ht hf hz'

end T17.Speed.Ties
