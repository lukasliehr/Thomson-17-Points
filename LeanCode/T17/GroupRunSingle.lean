import T17.GroupRunPacked

/-! C17. A graph with one optional edge and no angle incidences is simpler
after the first contraction. As long as its endpoint indices obey the
strict interval check and its high endpoint is at most 23, the maximum
step is the identity. Both conditions are checked at every operation. -/
namespace T17.GroupRun
open Trees V34Batch Grouped CAP
noncomputable section

structure Single (d : Data) (i : Pair) : Prop where
  unique : ∃ e, d.row.events = [e] ∧ d.group.active.any (Labels.refers e) = true ∧
    Maximum.coord e = i
  empty : d.links = []

def stable (i : Pair) (x : ℕ) :=
  let l := Nat.mod (first x i) 33
  let h := Nat.mod (last x i) 33
  Nat.blt l h && Nat.ble h 23

theorem stable_range {x : ℕ} {i : Pair} (h : stable i x = true) :
    (box x i).1 < (box x i).2 ∧ (box x i).2 ≤ (23 : Cut) :=
  let ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp h
  ⟨Nat.blt_eq.mp hl, Nat.ble_eq.mp hh⟩

variable {d : Data} {i : Pair} {x : ℕ}

theorem min_slot (a : Cut) : min a 32 = a :=
  min_eq_left (show a.val ≤ 32 from Nat.le_of_lt_succ a.isLt)

theorem Single.trim (h : Single d i) (hs : stable i x = true) :
    d.checker.trim (box x) = some (box x) :=
  let ⟨e,he,ha,hi⟩ := h.unique
  let b := box x
  let ⟨hl,hh⟩ := stable_range hs
  have hlim : (23 : Cut) ≤ Maximum.limit d.row b e :=
    by unfold Maximum.limit; split_ifs <;> decide
  have ho : Maximum.stop d.row b = (b i).2 :=
    by simp only [Maximum.stop,he,Maximum.minimum,Maximum.hi,hi,min_slot]
  have hg : Maximum.lo b e < Maximum.limit d.row b e ∧
      Maximum.lo b e ≤ Maximum.stop d.row b :=
    by simpa only [Maximum.lo,hi,ho] using And.intro (hl.trans_le (hh.trans hlim)) hl.le
  have hc : Maximum.chosen d.row d.group b = [e] :=
    by simp [Maximum.chosen,he,Maximum.keep,ha,hg.1,hg.2]
  have hu : Maximum.updated d.row b [e] = b :=
    funext fun j =>
      if hj : j = i then
        have hb : min (Maximum.limit d.row b e) (Maximum.stop d.row b) = (b i).2 :=
          by rw [ho,min_eq_right (hh.trans hlim)]
        have hm (t : Cut) : min (b i).2 (max (b i).2 t) = (b i).2 :=
          min_eq_left (le_max_left ..)
        by simp only [hj,Maximum.updated, Maximum.raised, Maximum.upperEnd, Maximum.minimum,
          Maximum.lo, min_slot, hi, hb, hm, lt_self_iff_false, decide_false, Bool.and_false,
          Bool.false_eq_true, if_false, if_true]
      else
        have hm : j ∉ d.row.events.map Maximum.coord := by simp [he,hi,hj]
        unmarked hm [e] (by simp [he])
  by simp only [Data.checker, Maximum.trim, show box x = b from rfl, hc, hu,
       List.isEmpty_cons, Bool.false_eq_true, if_false]

def straight (i : Pair) : List (Op ℕ) → List ℕ → Option (List ℕ)
  | [], s => some s
  | _ :: _, [] => none
  | op :: ops, x :: s =>
    frcN x fun t =>
      if stable i t then (core t op).bind fun u => straight i ops (u ++ s)
      else none

variable {s t : List ℕ} {en : Bool}

theorem Single.step (h : Single d i) {op : Op ℕ}
    (hc : d.prices.good op = true) (hs : stable i x = true)
    (he : core x op = some t) : Trees.step d.checker en (box x) op = some (t.map box) :=
  have ha : angular d.checker en (box x) = some (box x) :=
    by simp only [angular, Data.checker, h.empty, Links.propagate, ite_self]
  by simp only [Trees.step,h.trim hs,ha,core_spec hc he]

theorem straight_spec (hd : Single d i) : ∀ (ops : List (Op ℕ)) (s : List ℕ),
    ops.all d.prices.good = true → straight i ops s = some t →
    run d.checker en ops (s.map box) = some (t.map box)
  | [], s, _, h => congrArg (Option.map (List.map box)) h
  | _ :: _, [], _, h => by contradiction
  | op :: ops, x :: s, hc, h =>
    let ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp (List.all_cons .. |>.symm.trans hc)
    have he : ((if stable i x then (core x op).bind fun u => straight i ops (u ++ s)
        else none) = some t) := h
    let ⟨hs,hb⟩ := Option.ite_none_right_eq_some.mp he
    let ⟨u,hu,hr⟩ := Option.bind_eq_some_iff.mp hb
    have hx := hd.step (en := en) hp hs hu
    by simpa only [List.map_cons, run, hx, Option.bind_some, List.map_append]
      using straight_spec hd ops (u ++ s) ht hr

theorem single_piece {a b : ℕ} {f : Fragment} {ops : List (Op ℕ)}
    (hd : Single d i) (hf : layout f a b ops = true)
    (hp : ops.all d.prices.good = true) (hs : straight i ops s = some t) :
    Piece d en f a b s t :=
  let ⟨hn,hg⟩ := Bool.and_eq_true_iff.mp hf
  ⟨ops,Nat.eq_of_beq_eq_true hn,hg,straight_spec hd _ _ hp hs⟩

end
end T17.GroupRun
#print axioms T17.GroupRun.single_piece
