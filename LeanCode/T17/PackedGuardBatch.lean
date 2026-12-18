import T17.PackedGuard
import T17.PackedCoverage

/-! Split pricing into reusable finite sums and independent positive test shards. -/
namespace T17.Fast.Guard
open T17.Trees CAP
noncomputable section

def run (cols : ℕ → ℕ → ℕ) (slots n : ℕ) :=
  frcN (Fast.Catalog.factors n) fun f =>
    frcN (Fast.Catalog.window n) fun b =>
      frcN (Fast.Catalog.hints n) fun h => fast cols slots b h f

theorem unforce (a b c : ℕ) (p : ℕ → ℕ → ℕ → Bool) :
    (frcN a fun i => frcN b fun j => frcN c fun k => p j k i) = p b c a := rfl

theorem run_eq (cols : ℕ → ℕ → ℕ) (slots n : ℕ) :
    run cols slots n =
      fast cols slots (Fast.Catalog.window n) (Fast.Catalog.hints n) (Fast.Catalog.factors n) :=
  unforce (Fast.Catalog.factors n) (Fast.Catalog.window n) (Fast.Catalog.hints n)
    (fast cols slots)

theorem run_sound {u : Catalog} {n : ℕ} (h : run u.cols u.slots n = true) :
    u.fee n = true :=
  (Fast.force (Fast.Catalog.factors n)
    (rawCheck u.cols u.slots (Fast.Catalog.window n) (Fast.Catalog.hints n))).trans
      (fast_sound ((run_eq ..).symm.trans h))

def ok (cols : ℕ → ℕ → ℕ) (slots : ℕ) : Op ℕ → Bool
  | .price n => run cols slots n
  | _ => true

theorem good {u : Catalog} (op : Op ℕ) (h : ok u.cols u.slots op = true) :
    u.good op = true :=
  match op with
  | .price _ => run_sound h
  | .split .. => rfl
  | .noMaximum => rfl
  | .noAngle => rfl

theorem all_good {u : Catalog} {ops : List (Op ℕ)}
    (h : ops.all (ok u.cols u.slots) = true) :
    ops.all u.good = true :=
  List.all_eq_true.mpr fun op ho => good op (List.all_eq_true.mp h op ho)

theorem merge (u : Catalog) (a b : List (Op ℕ))
    (ha : a.all u.good = true) (hb : b.all u.good = true) :
    (a ++ b).all u.good = true :=
  (List.all_append ..).trans ((Bool.and_eq_true ..).mpr ⟨ha,hb⟩)

theorem pass {u : Catalog} {ops : List (Op ℕ)}
    (hb : V34Batch.fast ops [V34Batch.initial] = true)
    (hp : ops.all u.good = true) : u.accepted ops = true :=
  (Bool.and_eq_true ..).mpr ⟨hb,hp⟩

end
end T17.Fast.Guard

#print axioms T17.Fast.Guard.all_good

