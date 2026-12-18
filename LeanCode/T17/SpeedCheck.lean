import T17.SpeedLeaf
import T17.PackedGuardBatch

/-! Correctness of replacing the row loop by a generated expression. -/

noncomputable section
namespace T17.Speed
open T17.Fast CAP T17.Trees

abbrev Unrolled := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def inner (f : Unrolled) (m w x h r : ℕ) :=
  Nat.beq (Nat.land x m) w &&
  frcN (G r 0) fun a =>
  frcN (G r 1) fun b =>
  frcN (G r 2) fun c =>
  frcN (G r 3) fun d =>
  frcN (G r 4) fun e =>
    frcN (f x h a b c d e) fun s =>
      totalOK s (s5 (diag a) (diag b) (diag c) (diag d) (diag e))

def checked (f : Unrolled) (m w n : ℕ) :=
  frcN (Catalog.factors n) fun r =>
  frcN (Catalog.window n) fun x =>
  frcN (Catalog.hints n) fun h => inner f m w x h r

def Spec (f : Unrolled) (L : ℕ → Linear) (s m w : ℕ) :=
  ∀ x h a b c d e, f x h a b c d e = addUp 136 (fastPair L s m w x h a b c d e)

theorem raw_eq (f : Unrolled) (m w n : ℕ) :
    checked f m w n =
    let r := Catalog.factors n
    let x := Catalog.window n
    let h := Catalog.hints n
    Nat.beq (Nat.land x m) w &&
    totalOK (f x h (G r 0) (G r 1) (G r 2) (G r 3) (G r 4)) (traceAll r) := by
  exact (Guard.unforce (Catalog.factors n) (Catalog.window n) (Catalog.hints n)
    (inner f m w)).trans (congrArg (fun b : Bool => Nat.beq (Nat.land (Catalog.window n) m) w && b)
    (forced_check (G (Catalog.factors n) 0) (G (Catalog.factors n) 1) (G (Catalog.factors n) 2)
      (G (Catalog.factors n) 3) (G (Catalog.factors n) 4)
      (f (Catalog.window n) (Catalog.hints n))))

theorem addUp_ext {f g : ℕ → ℕ} (h : ∀ i, f i = g i) (n : ℕ) :
    addUp n f = addUp n g := congrArg (addUp n) (funext h)

theorem passed {f : Unrolled} {L : ℕ → Linear} {m w n : ℕ} {u : Catalog}
    (hL : ∀ j a b c d e, L j a b c d e = combine (u.cols j) a b c d e)
    (hf : Spec f L u.slots m w) (h : checked f m w n = true) : u.fee n = true := by
  have ht := Bool.and_eq_true_iff.mp ((raw_eq f m w n).symm.trans h)
  let r := Catalog.factors n
  let x := Catalog.window n
  let y := Catalog.hints n
  let eq := (hf x y (G r 0) (G r 1) (G r 2) (G r 3) (G r 4)).trans
    (addUp_ext (fun i => fastPair_eq (u:=u) hL x y _ _ _ _ _ i
      (Nat.eq_of_beq_eq_true ht.1)) _)
  exact Guard.run_sound ((Guard.run_eq u.cols u.slots n).trans
    ((Guard.checkWith_eq (Guard.pair u.cols u.slots x y) r).trans
      ((congrArg (fun q => totalOK q (traceAll r)) eq.symm).trans ht.2)))

def verify (f : Unrolled) (m w : ℕ) : Op ℕ → Bool
  | .price n => checked f m w n
  | _ => true

theorem all_good {f : Unrolled} {L : ℕ → Linear} {m w : ℕ} {u : Catalog}
    (hL : ∀ j a b c d e, L j a b c d e = combine (u.cols j) a b c d e)
    (hf : Spec f L u.slots m w) {ops : List (Op ℕ)}
    (h : ops.all (verify f m w) = true) : ops.all u.good = true := by
  rw [List.all_eq_true] at h ⊢
  exact fun op hop => match op with
  | .price n => passed hL hf (h (.price n) hop)
  | .split .. => rfl
  | .noMaximum => rfl
  | .noAngle => rfl

end T17.Speed

