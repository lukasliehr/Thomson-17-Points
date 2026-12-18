import T17.GroupRunBound
import T17.GroupRunAccel
import T17.GroupRunPacked
import T17.GroupShort

/-! C17. The contraction choices are arbitrary hints. A selected maximum or
angle test must preserve every point obeying the graph laws. A skipped
contraction leaves the entire current box in the calculation. Every successful
split pushes both closed halves. Every price covers its actual input box. -/
namespace T17.GroupRun.Loose
open Trees V34Batch Grouped CAP
noncomputable section

def select : List Links.Incidence → ℕ → ℕ → Option ℕ
  | [], _, w => some w
  | a :: as, k, w =>
    if Nat.beq k 0 then some w
    else if Nat.beq (Nat.land k 1) 0 then select as (Nat.shiftRight k 1) w
    else (angle a w).bind (fun y => frcN y (select as (Nat.shiftRight k 1)))

def trim (d : Data) (k w : ℕ) : Option ℕ :=
  if Nat.beq (Nat.land k 1) 0 then some w else maxTrim d w

def one (d : Data) (k w : ℕ) (op : Op ℕ) :=
  if Nat.beq k 0 then core w op
  else execute op ((trim d k w).map (select d.links (Nat.shiftRight k 1)))

def process (d : Data) : ℕ → List (Op ℕ) → List ℕ → Option (List ℕ)
  | _, [], s => some s
  | _, _ :: _, [] => none
  | k, op :: ops, w :: s =>
    frcN w fun y => (one d (Nat.land k 1048575) y op).bind fun t =>
      process d (Nat.shiftRight k 20) ops (t ++ s)

variable {d : Data} {g : Grid} {x : Chords} {a b c k w : ℕ}
  {s t u : List ℕ} {op : Op ℕ} {f : Fragment}

/-- A surviving chord vector is still in the box after any subset of the
specified angular contractions, in the listed order. -/
theorem select_sound : ∀ (l : List Links.Incidence) (k w : ℕ),
    (∀ q ∈ l, Links.Valid g x q) → Contains g x (box w) →
    ∃ y, select l k w = some y ∧ Contains g x (box y)
  | [], _, w, _, h => ⟨w,rfl,h⟩
  | a :: as, k, w, hv, h => by
    have hr : ∀ q ∈ as, Links.Valid g x q := fun q hq => hv q (List.mem_cons_of_mem _ hq)
    rw [select]
    split
    · exact ⟨w,rfl,h⟩
    split
    · exact select_sound as _ _ hr h
    obtain ⟨b,hb,hh⟩ := Links.trim_sound Links.consistent (hv a (List.mem_cons_self ..)) _ h
    obtain ⟨v,hv',rfl⟩ := Option.map_eq_some_iff.mp ((angle_spec a w).trans hb)
    rw [hv',Option.bind_some]
    exact select_sound as _ v hr hh

theorem trim_sound (hs : Sound d.checker g x) (k w : ℕ) (h : Contains g x (box w)) :
    ∃ y, trim d k w = some y ∧ Contains g x (box y) := by
  unfold trim
  split
  · exact ⟨w,rfl,h⟩
  obtain ⟨b,hb,hh⟩ := hs.trim _ h
  obtain ⟨v,hv',rfl⟩ := Option.map_eq_some_iff.mp
    ((maximum_spec d.row d.group w).trans hb)
  exact ⟨v,(maxTrim_eq d w).trans hv',hh⟩

structure Valid (d : Data) (g : Grid) (x : Chords) : Prop where
  sound : Sound d.checker g x
  angles : ∀ q ∈ d.links, Links.Valid g x q

theorem one_sound (hv : Valid d g x) (hp : d.prices.good op = true)
    (he : one d k w op = some t) (ht : Excluded g x (t.map box)) :
    ¬ Contains g x (box w) := by
  intro h
  unfold one at he
  split at he
  · exact stepCore_sound hv.sound op (core_spec hp he) ht h
  obtain ⟨v,hv',hh⟩ := trim_sound hv.sound k w h
  obtain ⟨z,hz,hz'⟩ := select_sound _ (Nat.shiftRight k 1) _ hv.angles hh
  rw [hv',Option.map_some,hz] at he
  exact stepCore_sound hv.sound op (core_spec (x:=z) hp he) ht hz'

theorem process_sound (hv : Valid d g x) :
    ∀ (ops : List (Op ℕ)) (k : ℕ) (s : List ℕ), ops.all d.prices.good = true →
      process d k ops s = some t → Excluded g x (t.map box) → Excluded g x (s.map box)
  | [], _, _, _, h, ht => (Option.some.inj h).symm ▸ ht
  | _ :: _, _, [], _, h, _ => by contradiction
  | op :: ops, k, w :: ws, hp, h, ht => by
    have ⟨hp₁,hp₂⟩ := Bool.and_eq_true_iff.mp ((List.all_cons ..).symm.trans hp)
    rw [process] at h
    obtain ⟨r,hr,hs⟩ := Option.bind_eq_some_iff.mp h
    have h₁ := process_sound hv ops (Nat.shiftRight k 20) (r ++ ws) hp₂ hs ht
    rw [List.map_append] at h₁
    exact excluded_cons.mpr ⟨one_sound hv hp₁ hr (excluded_append.mp h₁).1,
      (excluded_append.mp h₁).2⟩

/-- The interval of opcodes and both stack interfaces are explicit. -/
def Piece (d : Data) (f : Fragment) (a b : ℕ) (s t : List ℕ) : Prop :=
  ∃ ops : List (Op ℕ), a + ops.length = b ∧ flags f a ops = true ∧
    ∀ {g x}, Valid d g x → Excluded g x (t.map box) → Excluded g x (s.map box)

theorem piece {ops : List (Op ℕ)} (hf : layout f a b ops = true)
    (hp : ops.all d.prices.good = true) (hr : process d k ops s = some t) :
    Piece d f a b s t :=
  let ⟨hn,hf'⟩ := Bool.and_eq_true_iff.mp hf
  ⟨ops,Nat.eq_of_beq_eq_true hn,hf',fun hv => process_sound hv ops k s hp hr⟩

theorem of_exact {en : Bool} (h : GroupRun.Piece d en f a b s t) :
    Piece d f a b s t :=
  let ⟨ops,hn,hf,he⟩ := h
  ⟨ops,hn,hf,fun hv => run_sound hv.sound ops _ he⟩

theorem Piece.append (h : Piece d f a b s t) (h' : Piece d f b c t u) :
    Piece d f a c s u :=
  let ⟨v,hv,hf,hr⟩ := h
  let ⟨z,hz,hg,ht⟩ := h'
  ⟨v ++ z,by rw [List.length_append, ← Nat.add_assoc,hv,hz],
    flags_append _ _ _ hf (hv.symm ▸ hg),fun hs hu => hr hs (ht hs hu)⟩

/-- A linear sequence of phases closes only at an explicitly empty stack. -/
inductive Replay (d : Data) : Forest → List ℕ → Prop where
  | stop {f : Fragment} {s : List ℕ} : Piece d f 0 f.n s [] → Replay d (.stop f) s
  | next {p : Forest} {f : Fragment} {s t : List ℕ} : Piece d f 0 f.n s t → Replay d p t → Replay d (.next f p) s

theorem excluded {p : Forest} (h : Replay d p s) (hv : Valid d g x) :
    Excluded g x (s.map box) := by
  induction h with
  | stop h => exact h.choose_spec.2.2 hv (by simp [Excluded])
  | next h _ ih => exact h.choose_spec.2.2 hv ih

open Labels
inductive Covered (r : Row) (g : Group) : Prop where
  | fromExact : GroupRun.Covered r g → Covered r g
  | checked {p : Forest} : Closed p 1 → Replay (source r g) p [initial] → Covered r g

def Outstanding (ids : List ℕ) : Prop :=
  ∀ r ∈ targets, ∀ g ∈ groups, g.index ∉ ids → g.graph = r.graph → Covered r g

theorem fromExact {ids : List ℕ} (h : GroupRun.Outstanding ids) : Outstanding ids :=
  fun r hr g hg hn ha => .fromExact (h r hr g hg hn ha)

theorem take_group {row : Row} {group : Group} {ids : List ℕ}
    (ht : row ∈ targets) (hl : group ∈ groups) (ha : group.graph = row.graph)
    (hc : Covered row group) (more : Outstanding (group.index :: ids)) :
    Outstanding ids :=
  fun r hr g hg hn he =>
    if hi : g.index = group.index then
      have eg : g = group := key_unique Group.index hi index_unique hg hl
      have er : r = row := key_unique Row.graph
        (he.symm.trans ((congrArg Group.graph eg).trans ha)) counts.2.1 hr ht
      er.symm ▸ eg.symm ▸ hc
    else more r hr g hg (fun h => (List.mem_cons.mp h).elim hi hn) he

theorem Covered.strict {r : Row} {g : Group} {e : Event} {Y : Config}
    (h : Covered r g) (hr : r ∈ targets) (ha : admissible Y) (hc : capped Y)
    (he : Pilot.Upper Y r.additions) (hy : realizes Y r.additions)
    (hs : Labels.Survives Y r g e) (hu : value Y e.added < 65/100)
    (hw : starLaws Y r) : U < energy Y := by
  cases h with
  | fromExact h => exact h.strict hr ha hc he hy hs hu hw
  | checked _ h =>
    apply lt_of_not_ge
    intro hbad
    have hv : Valid (source r g) (Maximum.job r hr).grid (Packed.chords (Y ∘ order.symm)) :=
      ⟨classifier hr ha hc he hy hs hu hw hbad,
        Maximum.valid hr ha hc he hy (Maximum.ceiling hs hu) hw⟩
    have hx := (excluded_cons.mp (excluded h hv)).1
    rw [box_initial] at hx
    exact hx (Maximum.first hr ha hc he hy (Maximum.ceiling hs hu))

end
end T17.GroupRun.Loose

#print axioms T17.GroupRun.Loose.piece
#print axioms T17.GroupRun.Loose.Covered.strict
#print axioms T17.GroupRun.Loose.take_group
