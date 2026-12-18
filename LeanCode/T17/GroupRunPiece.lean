import T17.GroupRunStack
import T17.TreeGroupLinks

/-! Each piece consumes exactly its own range of opcodes. Joins compare all
pending boxes in order and never need to evaluate the arithmetic a second time. -/
namespace T17.GroupRun
open Trees V34Batch Grouped
noncomputable section

def source (r : Labels.Row) (g : Labels.Group) : Data := ⟨r,g,Links.rowLinks r⟩

def kind (f : Fragment) (j : ℕ) : Op ℕ → Bool
  | .split .. => Nat.beq (splitAt f j) 1 && decide (j ∉ f.exceptions)
  | .price .. => Nat.beq (splitAt f j) 0 && decide (j ∉ f.exceptions)
  | .noMaximum => Nat.beq (splitAt f j) 0 && decide (j ∈ f.exceptions)
  | .noAngle => false

def flags (f : Fragment) : ℕ → List (Op ℕ) → Bool
  | _, [] => true
  | j, op :: ops => kind f j op && flags f (j+1) ops

variable {d : Data} {en : Bool} {f : Fragment} {s t u : List ℕ} {a b c : ℕ}

theorem kind_spec {op : Op ℕ} (h : kind f a op = true) :
    splitAt f a = branching op ∧ (a ∈ f.exceptions ↔ op = .noMaximum) ∧ op ≠ .noAngle := by
  cases op <;> simp_all [kind, branching, Nat.beq_eq]

theorem flags_get : ∀ (a : ℕ) (ops : List (Op ℕ)), flags f a ops = true →
    ∀ (j : ℕ) (hj : j < ops.length), kind f (a+j) ops[j] = true
  | _, [], _, j, hj => by contradiction
  | a, op :: ops, h, 0, _ => (Bool.and_eq_true_iff.mp h).1
  | a, op :: ops, h, j+1, hj =>
    have e := flags_get (a+1) ops (Bool.and_eq_true_iff.mp h).2 j (Nat.lt_of_succ_lt_succ hj)
    by simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using e

theorem flags_spec {ops : Fin f.n → Op ℕ} (h : flags f 0 (List.ofFn ops) = true) :
    Signature f ops :=
  fun i =>
    have h₁ := flags_get 0 (List.ofFn ops) h i.val (by simpa only [List.length_ofFn] using i.isLt)
    kind_spec (by simpa only [Nat.zero_add, List.getElem_ofFn] using h₁)

theorem flags_append : ∀ (v w : List (Op ℕ)) (j : ℕ), flags f j v = true →
    flags f (j+v.length) w = true → flags f j (v ++ w) = true
  | [], _, _, _, h => h
  | op :: ops, w, j, hv, hw =>
    (Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true_iff.mp hv).1,
      flags_append ops w (j+1) (Bool.and_eq_true_iff.mp hv).2
        (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ops.length] using hw)⟩

theorem run_append {c : Checker ℕ} {u : Stack} :
    ∀ (v w : List (Op ℕ)) (s t : Stack), run c en v s = some t →
      run c en w t = some u → run c en (v ++ w) s = some u
  | [], _, s, _, h, h' => (Option.some.inj h).symm ▸ h'
  | _ :: _, _, [], _, h, _ => by contradiction
  | op :: ops, w, b :: s, t, h, h' =>
    let ⟨v,hv,hs⟩ := Option.bind_eq_some_iff.mp h
    Option.bind_eq_some_iff.mpr ⟨v,hv,run_append ops w (v ++ s) t hs h'⟩

def Piece (d : Data) (en : Bool) (f : Fragment) (a b : ℕ) (s t : List ℕ) : Prop :=
  ∃ ops : List (Op ℕ), a + ops.length = b ∧ flags f a ops = true ∧
    run d.checker en ops (s.map box) = some (t.map box)

theorem piece {ops : List (Op ℕ)}
    (hn : a + ops.length = b) (hf : flags f a ops = true)
    (hp : ops.all d.prices.good = true) (hs : process d en ops s = some t) :
    Piece d en f a b s t :=
  ⟨ops,hn,hf,process_spec ops s hp hs⟩

theorem Piece.append (h : Piece d en f a b s t) (k : Piece d en f b c t u) :
    Piece d en f a c s u :=
  let ⟨v,hv,hf,hr⟩ := h
  let ⟨w,hw,hg,ht⟩ := k
  ⟨v ++ w, by rw [List.length_append, ← Nat.add_assoc, hv, hw],
    flags_append _ _ _ hf (hv.symm ▸ hg),run_append v w _ _ hr ht⟩

theorem asFn (ops : List (Op ℕ)) : ∀ n, ops.length = n →
    ∃ fn : Fin n → Op ℕ, List.ofFn fn = ops
  | _, rfl => ⟨fun i => ops[i.val],List.ofFn_getElem⟩

theorem Piece.full (h : Piece d en f 0 f.n s t) :
    ∃ fn : Fin f.n → Op ℕ, Signature f fn ∧
      run d.checker en (List.ofFn fn) (s.map box) = some (t.map box) :=
  let ⟨ops,hn,hf,hr⟩ := h
  let ⟨fn,he⟩ := asFn ops _ ((Nat.zero_add _).symm.trans hn)
  ⟨fn,flags_spec (he.symm ▸ hf),he.symm ▸ hr⟩

abbrev Proof (d : Data) (p : Forest) (en : Bool) (s : List ℕ) :=
  Replay d.checker true p en (s.map box)

variable {p q : Forest}

theorem Piece.stop (h : Piece d en f 0 f.n s t) : Proof d (.stop f) en s :=
  let ⟨_,hs,hr⟩ := h.full
  .stop hs hr

theorem Piece.next (h : Piece d en f 0 f.n s t) (hp : Proof d p true t) :
    Proof d (.next f p) en s :=
  let ⟨_,hs,hr⟩ := h.full
  .next hs hr hp

theorem Piece.fork (h : Piece d en f 0 f.n s t)
    (hl : Proof d p true (t.take (f.exitSize - cut f.exitSize)))
    (hr : Proof d q true (t.drop (f.exitSize - cut f.exitSize))) :
    Proof d (.fork f p q) en s :=
  let ⟨_,hs,hx⟩ := h.full
  .fork hs hx
    (by simpa only [Proof, List.map_take] using hl)
    (by simpa only [Proof, List.map_drop] using hr)

def follow : Forest → List Bool → Option Forest
  | q, [] => some q
  | .fork _ l _, false :: path => follow l path
  | .fork _ _ r, true :: path => follow r path
  | .next _ q, false :: path => follow q path
  | _, _ => none

theorem root (h : Proof d p false [initial]) :
    Replay d.checker true p false [Trees.full] :=
  by simpa only [Proof, List.map_cons, box_initial, List.map_nil] using h

theorem strict {r : Labels.Row} {g : Labels.Group} {e : Labels.Event} {Y : Config}
    (hr : r ∈ Labels.targets) (ha : admissible Y) (hc : Labels.capped Y)
    (he : Pilot.Upper Y r.additions) (hy : Labels.realizes Y r.additions)
    (hs : Labels.Survives Y r g e) (hu : Labels.value Y e.added < 65/100)
    (hw : Labels.starLaws Y r) (h : Proof (source r g) p false [initial])
    (hp : Closed p 1) : U < energy Y :=
  Maximum.grouped_bound hr ha hc he hy hs hu hw (root h) hp

end
end T17.GroupRun
#print axioms T17.GroupRun.strict
