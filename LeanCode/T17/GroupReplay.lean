import T17.GroupPlan
import Mathlib.Algebra.BigOperators.Fin

/-! C17. Recover the exact exit length from a formally checked shape. -/
namespace T17.Grouped
open Trees

variable {P : Type} {c : Checker P} {b : Box} {t : Stack} {en : Bool}

def branching : Op P → ℕ
  | .split .. => 1
  | _ => 0

def Signature (f : Fragment) (ops : Fin f.n → Op P) : Prop :=
  ∀ i, splitAt f i.val = branching (ops i) ∧
    (i.val ∈ f.exceptions ↔ ops i = .noMaximum) ∧ ops i ≠ .noAngle

theorem outputs {op : Op P} (h : stepCore c b op = some t) :
    t.length = 2 * branching op := by
  cases op <;> simp [stepCore] at h
  case price => simp [h.2,branching]
  case split => simp [← h.2, children, branching, apply_ite List.length]

theorem step_length {op : Op P} (h : step c en b op = some t) :
    t.length = 2 * branching op := by
  unfold step at h
  split at h
  · cases op <;> simp_all [branching]
  · split at h
    · cases op <;> simp_all [branching]
    · exact outputs h

theorem run_length : ∀ (ops : List (Op P)) (s : Stack),
    run c en ops s = some t →
      t.length + ops.length = s.length + 2*(ops.map branching).sum
  | [], s, h => by simp [(Option.some.inj h).symm]
  | _::_, [], h => by contradiction
  | op::ops, b::bs, h =>
    let ⟨u, hu, hr⟩ := Option.bind_eq_some_iff.mp h
    have h₁ := step_length hu
    have h₂ := run_length ops (u++bs) hr
    by
      simp only [List.length_append, List.length_cons, List.map_cons, List.sum_cons] at *
      omega

theorem exit_size {f : Fragment} {src : ℕ} {s : Stack} {ops : Fin f.n → Op P}
    (h : Balanced f src) (hs : s.length = src) (hm : Signature f ops)
    (hr : run c en (List.ofFn ops) s = some t) : t.length = f.exitSize :=
  have h₁ := run_length _ _ hr
  have h₂ := h.exits
  have e : ∑ i, (branching ∘ ops) i = ∑ i ∈ Finset.range f.n, splitAt f i :=
    (Finset.sum_congr rfl fun i _ => (hm i).1.symm).trans (Fin.sum_univ_eq_sum_range _ _)
  by
    rw [List.length_ofFn, List.map_ofFn, List.sum_ofFn, e, hs] at h₁
    exact Nat.add_right_cancel (h₁.trans h₂.symm)

/-- A replay must execute each certified opcode and pass the actual
pending boxes on. Stack lengths and terminal emptiness are derived. -/
inductive Replay (c : Checker P) (angles : Bool) : Forest → Bool → Stack → Prop where
  | stop {f : Fragment} {e s t} {ops : Fin f.n → Op P} :
      Signature f ops → run c e (List.ofFn ops) s = some t →
      Replay c angles (.stop f) e s
  | next {f : Fragment} {a e s t} {ops : Fin f.n → Op P} :
      Signature f ops → run c e (List.ofFn ops) s = some t →
      Replay c angles a angles t →
      Replay c angles (.next f a) e s
  | fork {f : Fragment} {a b e s t} {ops : Fin f.n → Op P} :
      Signature f ops → run c e (List.ofFn ops) s = some t →
      Replay c angles a angles (t.take (f.exitSize - cut f.exitSize)) →
      Replay c angles b angles (t.drop (f.exitSize - cut f.exitSize)) →
      Replay c angles (.fork f a b) e s

theorem excluded {p en a src} {s : Stack} {g : Grid} {x : Chords}
    (hc : Sound c g x) (h : Closed p src) (hs : s.length = src) (hr : Replay c a p en s) :
    Excluded g x s := by
  induction h generalizing s en with
  | stop hb he =>
    cases hr with
    | stop hm hrun =>
      exact run_sound hc _ _ hrun
        (by simp [Excluded, List.length_eq_zero_iff.mp ((exit_size hb hs hm hrun).trans he)])
  | next hb _ _ ih =>
    cases hr with
    | next hm hrun hr => exact run_sound hc _ _ hrun (ih (exit_size hb hs hm hrun) hr)
  | fork hb ht _ _ il ir =>
    cases hr with
    | fork hm hrun hl hr =>
      have ht' := exit_size hb hs hm hrun
      exact run_sound hc _ _ hrun
        (Trees.join (il (by rw [List.length_take, ht', min_eq_left (Nat.sub_le _ _)]) hl)
          (ir (by rw [List.length_drop, ht']; omega) hr))

theorem reject {p a} {g : Grid} {x : Chords} (hc : Sound c g x)
    (h : Closed p 1) (hr : Replay c a p false [full]) : ¬Contains g x full :=
  (excluded_cons.mp (excluded hc h rfl hr)).1


end T17.Grouped

#print axioms T17.Grouped.reject

