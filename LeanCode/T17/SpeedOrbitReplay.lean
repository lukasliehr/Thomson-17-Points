import T17.SpeedOrbitScore

/-! C17. Check orbit skips at the incoming box before contractions. All other
steps use the selective-contraction checker, so existing complete phases can be
reused without changing any stack interfaces. -/
namespace T17.Speed.Orbit
open Trees V34Batch Grouped CAP GroupRun
noncomputable section

def one (d : Data) (o : Guide) (k w : ℕ) (op : Op ℕ) : Option (List ℕ) :=
  if Nat.blt k 524288 then Loose.one d k w op
  else (o.moves[k-524288]?).bind fun m =>
    if dominates (box w) o.probes m.targets then some [] else none

def process (d : Data) (o : Guide) : ℕ → List (Op ℕ) → List ℕ → Option (List ℕ)
  | _, [], s => some s
  | _, _ :: _, [] => none
  | k, op :: ops, w :: s =>
    frcN w fun y => (one d o (Nat.land k 1048575) y op).bind fun t =>
      process d o (Nat.shiftRight k 20) ops (t ++ s)

variable {d : Data} {o : Guide} {g : Grid} {x : Chords} {a b c k w : ℕ}
  {s t u : List ℕ} {op : Op ℕ} {f : Fragment}

def Valid (d : Data) (o : Guide) (g : Grid) (x : Chords) : Prop :=
  Loose.Valid d g x ∧ Canonical o g x

theorem one_sound (hv : Valid d o g x) (hp : d.prices.good op = true)
    (he : one d o k w op = some t) (ht : Excluded g x (t.map box)) :
    ¬ Contains g x (box w) := by
  unfold one at he
  split at he
  · exact Loose.one_sound hv.1 hp he ht
  obtain ⟨m,hm,hd⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hm
  split at hd
  · rename_i ht'
    exact fun hc => hv.2 _ (List.getElem_mem h) (box w) hc ht'
  · contradiction

theorem process_sound (hv : Valid d o g x) :
    ∀ (ops : List (Op ℕ)) (k : ℕ) (s : List ℕ), ops.all d.prices.good = true →
      process d o k ops s = some t → Excluded g x (t.map box) → Excluded g x (s.map box)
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
def Piece (d : Data) (o : Guide) (f : Fragment) (a b : ℕ) (s t : List ℕ) : Prop :=
  ∃ ops : List (Op ℕ), a + ops.length = b ∧ flags f a ops = true ∧
    ∀ {g x}, Valid d o g x → Excluded g x (t.map box) → Excluded g x (s.map box)

theorem piece {ops : List (Op ℕ)} (_ho : Ready d o) (hf : layout f a b ops = true)
    (hp : ops.all d.prices.good = true) (hr : process d o k ops s = some t) :
    Piece d o f a b s t :=
  let ⟨hn,hf'⟩ := Bool.and_eq_true_iff.mp hf
  ⟨ops,Nat.eq_of_beq_eq_true hn,hf',fun hv => process_sound hv ops k s hp hr⟩

theorem of_loose (h : Loose.Piece d f a b s t) :
    Piece d o f a b s t :=
  let ⟨ops,hn,hf,he⟩ := h
  ⟨ops,hn,hf,fun hv => he hv.1⟩

theorem Piece.append (h : Piece d o f a b s t) (h' : Piece d o f b c t u) :
    Piece d o f a c s u :=
  let ⟨v,hv,hf,hr⟩ := h
  let ⟨z,hz,hg,ht⟩ := h'
  ⟨v ++ z,by rw [List.length_append, ← Nat.add_assoc,hv,hz],
    flags_append _ _ _ hf (hv.symm ▸ hg),fun hs hu => hr hs (ht hs hu)⟩

/-- A linear sequence of phases closes only at an explicitly empty stack. -/
inductive Replay (d : Data) (o : Guide) : Forest → List ℕ → Prop where
  | stop {f : Fragment} {s : List ℕ} : Piece d o f 0 f.n s [] → Replay d o (.stop f) s
  | next {p : Forest} {f : Fragment} {s t : List ℕ} : Piece d o f 0 f.n s t → Replay d o p t → Replay d o (.next f p) s

theorem excluded {p : Forest} (h : Replay d o p s) (hv : Valid d o g x) :
    Excluded g x (s.map box) := by
  induction h with
  | stop h => exact h.choose_spec.2.2 hv (by simp [Excluded])
  | next h _ ih => exact h.choose_spec.2.2 hv ih

open Labels
inductive Covered (r : Row) (g : Group) : Prop where
  | ofLoose : Loose.Covered r g → Covered r g
  | checked {o : Guide} {p : Forest} : Ready (source r g) o → Closed p 1 → Replay (source r g) o p [initial] → Covered r g

def Outstanding (ids : List ℕ) : Prop :=
  ∀ r ∈ targets, ∀ g ∈ groups, g.index ∉ ids → g.graph = r.graph → Covered r g

theorem ofLoose {ids : List ℕ} (h : Loose.Outstanding ids) : Outstanding ids :=
  fun r hr g hg hn ha => .ofLoose (h r hr g hg hn ha)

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
  | ofLoose h => exact h.strict hr ha hc he hy hs hu hw
  | checked hready _ h =>
    apply lt_of_not_ge
    intro hbad
    obtain ⟨Z,hz,hmin⟩ := canonical hr hready (show Feasible r g Y from
      ⟨ha,hbad,hc,he,hy,e,hs,hu⟩)
    obtain ⟨e',hs',hu'⟩ := hz.max
    have hw' := (Angle.Azimuth.arcs hz.adm hz.cap hr hz.real).laws
    have hv : Valid (source r g) _ (Maximum.job r hr).grid (xx Z) :=
      ⟨⟨classifier hr hz.adm hz.cap hz.common hz.real hs' hu' hw' hz.bound,
        Maximum.valid hr hz.adm hz.cap hz.common hz.real (Maximum.ceiling hs' hu') hw'⟩, hmin⟩
    have hx := (excluded_cons.mp (excluded h hv)).1
    rw [box_initial] at hx
    exact hx (Maximum.first hr hz.adm hz.cap hz.common hz.real (Maximum.ceiling hs' hu'))

end
end T17.Speed.Orbit

#print axioms T17.Speed.Orbit.piece
#print axioms T17.Speed.Orbit.Covered.strict
#print axioms T17.Speed.Orbit.take_group

