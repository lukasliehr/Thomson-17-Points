import T17.SpeedTiesStep

/-! C17. Check orbit skips at the incoming box before contractions. All other
steps use the selective-contraction checker, so existing complete phases can be
reused without changing any stack interfaces. -/
namespace T17.Speed.Ties
open Trees V34Batch Grouped CAP GroupRun Orbit

deriving instance DecidableEq for Orbit.Test

noncomputable section

def one (d : Data) (o : Guide) (k mode w : ℕ) (l : List Test) (op : Op ℕ) : Option State :=
  if Nat.blt k 524288 then (Loose.one d k w op).map (remember l mode op)
  else (o.moves[k-524288]?).bind fun m =>
    if beats (box w) l o.probes m.targets then some [] else none

def process (d : Data) (o : Guide) : ℕ → List (Op ℕ) → State → Option State
  | _, [], s => some s
  | _, _ :: _, [] => none
  | k, op :: ops, (w,l) :: s =>
    frcN w fun y =>
      (one d o (Nat.land k 1048575) (Nat.land (Nat.shiftRight k 20) 3) y l op).bind fun t =>
        process d o (Nat.shiftRight k 22) ops (t ++ s)

variable {d : Data} {o : Guide} {g : Grid} {x : Chords} {a b c k w : ℕ}
  {s t u : State} {op : Op ℕ} {f : Fragment}

def Valid (d : Data) (o : Guide) (g : Grid) (x : Chords) : Prop :=
  Loose.Valid d g x ∧ Canonical o g x

theorem one_sound {mode : ℕ} {l : List Test} (hv : Valid d o g x) (hp : d.prices.good op = true)
    (he : one d o k mode w l op = some t) (ht : Clear g x t) :
    Away g x (w,l) := by
  unfold one at he
  split at he
  · obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp he
    exact remember_sound hv.1 hp ha ht
  obtain ⟨m,hm,hd⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hm
  split at hd
  · rename_i ht'
    exact fun hf hc => hv.2 _ (List.getElem_mem h) (box w) l hc hf ht'
  · contradiction

theorem process_sound (hv : Valid d o g x) :
    ∀ (ops : List (Op ℕ)) (k : ℕ) (s : State), ops.all d.prices.good = true →
      process d o k ops s = some t → Clear g x t → Clear g x s
  | [], _, _, _, h, ht => (Option.some.inj h).symm ▸ ht
  | _ :: _, _, [], _, h, _ => by contradiction
  | op :: ops, k, (w,l) :: ws, hp, h, ht => by
    have ⟨hp₁,hp₂⟩ := Bool.and_eq_true_iff.mp ((List.all_cons ..).symm.trans hp)
    rw [process] at h
    obtain ⟨r,hr,hs⟩ := Option.bind_eq_some_iff.mp h
    have h₁ := process_sound hv ops (Nat.shiftRight k 22) (r ++ ws) hp₂ hs ht
    exact clear_cons.mpr ⟨one_sound hv hp₁ hr (clear_append.mp h₁).1,
      (clear_append.mp h₁).2⟩

/-- The interval of opcodes and both stack interfaces are explicit. -/
def Piece (d : Data) (o : Guide) (f : Fragment) (a b : ℕ) (s t : State) : Prop :=
  ∃ ops : List (Op ℕ), a + ops.length = b ∧ flags f a ops = true ∧
    ∀ {g x}, Valid d o g x → Clear g x t → Clear g x s

theorem piece {ops : List (Op ℕ)} (_ho : Ready d o) (hf : layout f a b ops = true)
    (hp : ops.all d.prices.good = true) (hr : process d o k ops s = some t) :
    Piece d o f a b s t :=
  let ⟨hn,hf'⟩ := Bool.and_eq_true_iff.mp hf
  ⟨ops,Nat.eq_of_beq_eq_true hn,hf',fun hv => process_sound hv ops k s hp hr⟩

theorem of_orbit {v z : List ℕ} (h : Orbit.Piece d o f a b v z) :
    Piece d o f a b (empty v) (empty z) :=
  let ⟨ops,hn,hf,he⟩ := h
  ⟨ops,hn,hf,fun hv ht => clear_empty.mpr (he ⟨hv.1,hv.2.toOrbit⟩ (clear_empty.mp ht))⟩

theorem of_loose {v z : List ℕ} (h : Loose.Piece d f a b v z) :
    Piece d o f a b (empty v) (empty z) :=
  of_orbit (Orbit.of_loose h)

theorem Piece.append (h : Piece d o f a b s t) (h' : Piece d o f b c t u) :
    Piece d o f a c s u :=
  let ⟨v,hv,hf,hr⟩ := h
  let ⟨z,hz,hg,ht⟩ := h'
  ⟨v ++ z,by rw [List.length_append, ← Nat.add_assoc,hv,hz],
    flags_append _ _ _ hf (hv.symm ▸ hg),fun hs hu => hr hs (ht hs hu)⟩

/-- A linear sequence of phases closes only at an explicitly empty stack. -/
inductive Replay (d : Data) (o : Guide) : Forest → State → Prop where
  | stop {f : Fragment} {s : State} : Piece d o f 0 f.n s [] → Replay d o (.stop f) s
  | next {p : Forest} {f : Fragment} {s t : State} : Piece d o f 0 f.n s t → Replay d o p t → Replay d o (.next f p) s

theorem excluded {p : Forest} (h : Replay d o p s) (hv : Valid d o g x) :
    Clear g x s := by
  induction h with
  | stop h => exact h.choose_spec.2.2 hv (by simp [Clear])
  | next h _ ih => exact h.choose_spec.2.2 hv ih

open Labels
inductive Covered (r : Row) (g : Group) : Prop where
  | ofOrbit : Orbit.Covered r g → Covered r g
  | checked {o : Guide} {p : Forest} : Ready (source r g) o → Closed p 1 → Replay (source r g) o p (empty [initial]) → Covered r g

def Outstanding (ids : List ℕ) : Prop :=
  ∀ r ∈ targets, ∀ g ∈ groups, g.index ∉ ids → g.graph = r.graph → Covered r g

theorem ofOrbit {ids : List ℕ} (h : Orbit.Outstanding ids) : Outstanding ids :=
  fun r hr g hg hn ha => .ofOrbit (h r hr g hg hn ha)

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
  | ofOrbit h => exact h.strict hr ha hc he hy hs hu hw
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
    have hx := (excluded_cons.mp (clear_empty.mp (excluded h hv))).1
    rw [box_initial] at hx
    exact hx (Maximum.first hr hz.adm hz.cap hz.common hz.real (Maximum.ceiling hs' hu'))

end
end T17.Speed.Ties

#print axioms T17.Speed.Ties.piece
#print axioms T17.Speed.Ties.Covered.strict
#print axioms T17.Speed.Ties.take_group

