import T17.GroupRunCode

/-! C17 stack simulation. The packed execution can only succeed on the precise
boxes reached by the original two contractions. Price tests can be checked
independently of this equality. -/
namespace T17.GroupRun
open Trees V34Batch CAP
noncomputable section

structure Data where
  row : Labels.Row
  group : Labels.Group
  links : List Links.Incidence

def links (r : Labels.Row) : List Links.Incidence :=
  (Links.fans.filter fun f => f.graph == r.graph).flatMap fun f => [f.first,f.second,f.third]

def Data.prices (d : Data) : Fast.Catalog := ⟨V34Batch.colData, Maximum.word d.row⟩

def Data.checker (d : Data) : Checker ℕ :=
  ⟨Maximum.trim d.row d.group, Links.propagate d.links, d.prices.priced⟩

def prepare (d : Data) (en : Bool) (x : ℕ) : Option (Option ℕ) :=
  (maximum d.row d.group x).map fun y =>
    frcN y fun z => if en then propagate d.links z else some z

def core (x : ℕ) : Op ℕ → Option (List ℕ)
  | .price n => if n % 2^1632 == x then some [] else none
  | .split i k high =>
    if (box x i).1 < k ∧ k < (box x i).2 then some (push x i k high []) else none
  | _ => none

def execute (op : Op ℕ) : Option (Option ℕ) → Option (List ℕ)
  | none => match op with
    | .noMaximum => some []
    | _ => none
  | some none => match op with
    | .noAngle => some []
    | _ => none
  | some (some x) => frcN x (fun y => core y op)

def process (d : Data) (en : Bool) : List (Op ℕ) → List ℕ → Option (List ℕ)
  | [], s => some s
  | _ :: _, [] => none
  | op :: ops, x :: s =>
    (execute op (prepare d en x)).bind fun t => process d en ops (t ++ s)

variable {d : Data} {en : Bool} {x : ℕ} {op : Op ℕ} {s t : List ℕ}

theorem prepare_spec (d : Data) (en : Bool) (x : ℕ) :
    (prepare d en x).map (Option.map box) =
    (d.checker.trim (box x)).map (angular d.checker en) :=
  have eq (y : ℕ) : frcN y (fun z => if en then propagate d.links z else some z) =
      (if en then propagate d.links y else some y) := rfl
  by simp only [prepare, eq, Data.checker, ← maximum_spec, Option.map_map, Function.comp_def,
    apply_ite (Option.map box), propagate_spec, Option.map_some, angular]

theorem core_spec (hc : d.prices.good op = true) (h : core x op = some t) :
    stepCore d.checker (box x) op = some (t.map box) :=
  match op with
  | .price n =>
    let ⟨ha,hb⟩ : (n % 2^1632 == x) = true ∧ [] = t := by simpa only [core, Option.ite_none_right_eq_some,
      Option.some.injEq] using h
    have hx : d.checker.price (box x) n = true := (Bool.and_eq_true ..).mpr ⟨same_of_mask ha,hc⟩
    by simp only [stepCore, hx, if_true, ← hb, List.map_nil]
  | .split i k high =>
    let ⟨ha,hb⟩ : ((box x i).1 < k ∧ k < (box x i).2) ∧ push x i k high [] = t :=
      by simpa only [core, Option.ite_none_right_eq_some, Option.some.injEq] using h
    by simp only [stepCore, ha, and_self, if_true, ← hb, push_map, List.map_nil, List.append_nil]
  | .noMaximum => by contradiction
  | .noAngle => by contradiction

def finish (c : Checker ℕ) (op : Op ℕ) : Option (Option Box) → Option Stack
  | none => match op with
    | .noMaximum => some []
    | _ => none
  | some none => match op with
    | .noAngle => some []
    | _ => none
  | some (some b) => stepCore c b op

theorem finish_spec (c : Checker ℕ) (en : Bool) (b : Box) (op : Op ℕ) :
    step c en b op = finish c op ((c.trim b).map (angular c en)) :=
  by cases h : c.trim b with
     | none => cases op <;> simp only [step, h, Option.map_none, finish]
     | some t => cases he : angular c en t <;> cases op <;>
         simp only [step, h, he, Option.map_some, finish]

theorem execute_spec (hc : d.prices.good op = true) :
    ∀ q, execute op q = some t →
      finish d.checker op (q.map (Option.map box)) = some (t.map box)
  | none, h => by cases op <;> simp_all [execute, finish]
  | some none, h => by cases op <;> simp_all [execute, finish]
  | some (some _), h => core_spec hc h

theorem step_spec (hc : d.prices.good op = true) (h : execute op (prepare d en x) = some t) :
    step d.checker en (box x) op = some (t.map box) :=
  (finish_spec ..).trans ((congrArg (finish d.checker op) (prepare_spec ..).symm).trans
    (execute_spec hc _ h))

theorem process_spec : ∀ (ops : List (Op ℕ)) (s : List ℕ), ops.all d.prices.good = true →
    process d en ops s = some t → run d.checker en ops (s.map box) = some (t.map box)
  | [], s, _, h => congrArg (Option.map (List.map box)) h
  | _ :: _, [], _, h => by contradiction
  | op :: ops, x :: s, hc, h =>
    let ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (List.all_cons .. |>.symm.trans hc)
    let ⟨u,hu,hr⟩ := Option.bind_eq_some_iff.mp h
    have hs := step_spec (d := d) (en := en) (x := x) ha hu
    by simpa only [List.map_cons, run, hs, Option.bind_some, List.map_append]
      using process_spec ops (u ++ s) hb hr

end
end T17.GroupRun
