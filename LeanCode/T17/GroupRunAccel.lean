import T17.GroupRunPiece

/-! C17. Evaluate pending words once and leave unchanged fields in place.
All comparisons and insertions are equivalent to GroupRunCode. -/
namespace T17.GroupRun
open Trees V34Batch Grouped CAP
noncomputable section

def put (x j : ℕ) (v : Cut) : ℕ :=
  let q := Nat.mul 6 j
  let u := Nat.land x (mask q)
  let rest := Nat.shiftRight x (Nat.add q 6)
  Nat.add u (Nat.shiftLeft (Nat.add v.val (Nat.mul rest 64)) q)

theorem put_eq (x j : ℕ) (v : Cut) : put x j v = setCut x j v := by
  change (x &&& mask (6*j)) + ((v.val + (x >>> (6*j+6))*64) <<< (6*j)) = _
  simp only [setCut, mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.mul_add, Nat.mul_one, show (2:ℕ)^6 = 64 by decide]

theorem same_cut (x j : ℕ) (v : Cut) (hv : slot 6 x j = v.val) :
    setCut x j v = x :=
  have he := Nat.mod_add_div (x / 2^(6*j)) 64
  have hh : v.val + (x / 2^(6*(j+1)))*2^6 = x / 2^(6*j) :=
    by rw [← hv, slot_eq, Nat.mul_add, Nat.mul_one, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.mul_comm (x / 2^(6*j) / 2^6)]; exact he
  by rw [setCut, hh, Nat.mul_comm (x / 2^(6*j)), Nat.mod_add_div]

def update (x j : ℕ) (v : Cut) :=
  if Nat.beq (slot 6 x j) v.val then x else put x j v

theorem update_eq (x j : ℕ) (v : Cut) : update x j v = setCut x j v :=
  if h : Nat.beq (slot 6 x j) v.val = true then
    (if_pos h).trans (same_cut x j v (Nat.eq_of_beq_eq_true h)).symm
  else (if_neg h).trans (put_eq x j v)

def setLo (x : ℕ) (i : Pair) (l : Cut) := update x (Nat.mul 2 i.val) l
def setHi (x : ℕ) (i : Pair) (h : Cut) := update x (Nat.add (Nat.mul 2 i.val) 1) h

theorem setLo_eq (x : ℕ) (i : Pair) (l : Cut) : setLo x i l = upperCode x i l :=
  update_eq x _ l
theorem setHi_eq (x : ℕ) (i : Pair) (h : Cut) : setHi x i h = lowerCode x i h :=
  update_eq x _ h

def refresh (b : Box) (x : ℕ) : List Pair → ℕ
  | [] => x
  | i :: is => frcN (refresh b x is) fun y =>
    frcN (setLo y i (b i).1) fun z => setHi z i (b i).2

theorem refresh_eq (b : Box) (x : ℕ) : ∀ l, refresh b x l = replace b x l
  | [] => rfl
  | i :: is => by simp only [refresh, Fast.force, setHi_eq, setLo_eq, refresh_eq b x is, replace]

def maxTrim (d : Data) (x : ℕ) :=
  let a := Maximum.chosen d.row d.group (box x)
  if a.isEmpty then none else
    some (refresh (Maximum.updated d.row (box x) a) x (d.row.events.map Maximum.coord))

theorem maxTrim_eq (d : Data) (x : ℕ) : maxTrim d x = maximum d.row d.group x := by
  simp only [maxTrim, maximum, refresh_eq]

def adjust (a : Links.Incidence) (x : ℕ) : ℕ :=
  let b := box x
  let i := (b a.leftCoord).1.val
  let j := (b a.rightCoord).1.val
  let k := (b a.oppCoord).2.val - 1
  let w := Links.clip (max (b a.oppCoord).1.val (Links.pivot a b))
  let u := Links.clip (min (b a.leftCoord).2.val (Angle.Y a.leftSpan a.rightSpan j k))
  let v := Links.clip (min (b a.rightCoord).2.val (Angle.Y a.rightSpan a.leftSpan i k))
  frcN (setLo x a.oppCoord w) fun y => frcN (setHi y a.leftCoord u) fun z =>
    setHi z a.rightCoord v

theorem adjust_eq (a : Links.Incidence) (x : ℕ) : adjust a x = contract a x := by
  simp only [adjust, contract, Fast.force, setLo_eq, setHi_eq]

def angles : List Links.Incidence → ℕ → Option ℕ
  | [], t => some t
  | a :: as, t =>
    if Links.proper a (box t) then
      if Links.pivot a (box t) < (box t a.oppCoord).2.val
      then frcN (adjust a t) (angles as) else none
    else angles as t

theorem angles_eq : ∀ l t, angles l t = propagate l t
  | [], _ => rfl
  | a :: as, t => by
    by_cases hp : Links.proper a (box t) <;>
      by_cases hq : Links.pivot a (box t) < (box t a.oppCoord).2.val <;>
      simp [angles, propagate, angle, hp, hq, Fast.force, adjust_eq, angles_eq as]

def ready (d : Data) (en : Bool) (x : ℕ) : Option (Option ℕ) :=
  (maxTrim d x).map fun y =>
    frcN y fun z => if en then angles d.links z else some z

theorem ready_eq (d : Data) (en : Bool) (x : ℕ) : ready d en x = prepare d en x := by
  simp only [ready, prepare, maxTrim_eq, angles_eq]

def quick (d : Data) (en : Bool) : List (Op ℕ) → List ℕ → Option (List ℕ)
  | [], s => some s
  | _ :: _, [] => none
  | op :: ops, x :: s =>
    frcN x fun z =>
      (execute op (ready d en z)).bind fun t => quick d en ops (t ++ s)

theorem quick_eq (d : Data) (en : Bool) : ∀ ops s,
    quick d en ops s = process d en ops s
  | [], _ => rfl
  | _ :: _, [] => rfl
  | op :: ops, x :: s => by simp only [quick, Fast.force, ready_eq, quick_eq d en ops, process]

theorem quick_piece {a b : ℕ} {f : Fragment} {s t : List ℕ}
    {d : Data} {en : Bool} {ops : List (Op ℕ)}
    (hn : a + ops.length = b) (hf : flags f a ops = true)
    (hp : ops.all d.prices.good = true) (hs : quick d en ops s = some t) :
    Piece d en f a b s t :=
  piece hn hf hp ((quick_eq ..).symm.trans hs)

end
end T17.GroupRun
#print axioms T17.GroupRun.quick_piece
