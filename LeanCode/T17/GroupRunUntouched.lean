import T17.GroupRunAccel
import T17.PackedGuardBatch

/-! C17. A tight angular constraint often has no effect. The fast path checks
the three table inequalities and canonical output fields together. On any miss,
the original one-incidence checker remains authoritative. -/
namespace T17.GroupRun
open Trees V34Batch Grouped CAP
noncomputable section

def first (x : ℕ) (i : Pair) := slot 6 x (Nat.mul 2 i.val)
def last (x : ℕ) (i : Pair) := slot 6 x (Nat.add (Nat.mul 2 i.val) 1)
def xy (table i j : ℕ) :=
  Nat.land 63 (Nat.shiftRight table (Nat.mul 6 (Nat.add (Nat.mul 32 i) j)))

def misses (w u v p q t : ℕ) :=
  Nat.add (Nat.add (Nat.sub p w) (Nat.add (Nat.sub u q) (Nat.sub v t)))
    (Nat.add (Nat.sub w 32) (Nat.add (Nat.sub u 32) (Nat.sub v 32)))

def unchanged (a : Links.Incidence) (x : ℕ) :=
  frcN (Nat.mod (first x a.leftCoord) 33) fun i =>
  frcN (Nat.mod (first x a.rightCoord) 33) fun j =>
  frcN (Nat.sub (Nat.mod (last x a.oppCoord) 33) 1) fun k =>
    let p := xy (Angle.rawX a.leftSpan a.rightSpan) i j
    let q := xy (Angle.rawY a.leftSpan a.rightSpan) j k
    let t := xy (Angle.rawY a.rightSpan a.leftSpan) i k
    Nat.beq (misses (first x a.oppCoord) (last x a.leftCoord) (last x a.rightCoord) p q t) 0

theorem misses_spec {w u v p q t : ℕ} (h : Nat.beq (misses w u v p q t) 0 = true) :
    p ≤ w ∧ u ≤ q ∧ v ≤ t ∧ w ≤ 32 ∧ u ≤ 32 ∧ v ≤ 32 := by
  simp only [misses,Nat.beq_eq,Nat.add_eq,Nat.sub_eq] at h
  omega

theorem unchanged_eq (a : Links.Incidence) (x : ℕ) :
    unchanged a x =
      Nat.beq (misses (first x a.oppCoord) (last x a.leftCoord) (last x a.rightCoord)
        (Links.pivot a (box x))
        (Angle.Y a.leftSpan a.rightSpan (box x a.rightCoord).1.val ((box x a.oppCoord).2.val-1))
        (Angle.Y a.rightSpan a.leftSpan (box x a.leftCoord).1.val ((box x a.oppCoord).2.val-1))) 0 :=
  rfl

theorem w_same {x : ℕ} {i : Pair} {p : ℕ} (hp : p ≤ first x i) (hw : first x i ≤ 32) :
    upperCode x i (Links.clip (max (box x i).1.val p)) = x :=
  have e : (box x i).1.val = first x i := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hw)
  same_cut x _ _ (by simp only [Links.clip,e,max_eq_left hp,min_eq_left hw]; rfl)

theorem u_same {x : ℕ} {i : Pair} {p : ℕ} (hp : last x i ≤ p) (hu : last x i ≤ 32) :
    lowerCode x i (Links.clip (min (box x i).2.val p)) = x :=
  have e : (box x i).2.val = last x i := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hu)
  same_cut x _ _ (by simp only [Links.clip,e,min_eq_left hp,min_eq_left hu]; rfl)

theorem unchanged_angle {a : Links.Incidence} {x : ℕ} (h : unchanged a x = true) :
    angle a x = some x :=
  let ⟨hp,hq,ht,hw,hu,hv⟩ := misses_spec ((unchanged_eq a x).symm.trans h)
  have hc : contract a x = x := by
    simp only [contract, w_same hp hw, u_same hq hu, u_same ht hv]
  if h₁ : Links.proper a (box x) then
    have he : (box x a.oppCoord).1.val = first x a.oppCoord :=
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hw)
    have h₂ : Links.pivot a (box x) < (box x a.oppCoord).2.val :=
      (hp.trans_eq he.symm).trans_lt h₁.2.2
    by simp only [angle,h₁,h₂,if_true,hc]
  else by simp only [angle,h₁,if_false]

def skip : List Links.Incidence → ℕ → Option ℕ
  | [], x => some x
  | a :: as, x =>
    if unchanged a x then skip as x
    else (angle a x).bind fun y => frcN y (skip as)

theorem skip_eq : ∀ l x, skip l x = propagate l x
  | [], _ => rfl
  | a :: as, x =>
    if h : unchanged a x = true then
      by simp only [skip, h, if_true, skip_eq as, propagate, unchanged_angle h, Option.bind_some, Fast.force]
    else by simp only [skip, h, Bool.false_eq_true, if_false, skip_eq as, propagate, Fast.force]

def inspect (d : Data) (en : Bool) (x : ℕ) : Option (Option ℕ) :=
  (maxTrim d x).map fun y =>
    frcN y fun z => if en then skip d.links z else some z

theorem inspect_eq (d : Data) (en : Bool) (x : ℕ) : inspect d en x = prepare d en x := by
  simp only [inspect, prepare, maxTrim_eq, skip_eq]

def scan (d : Data) (en : Bool) : List (Op ℕ) → List ℕ → Option (List ℕ)
  | [], s => some s
  | _ :: _, [] => none
  | op :: ops, x :: s =>
    frcN x fun z =>
      (execute op (inspect d en z)).bind fun t => scan d en ops (t ++ s)

theorem scan_eq (d : Data) (en : Bool) : ∀ ops s,
    scan d en ops s = process d en ops s
  | [], _ => rfl
  | _ :: _, [] => rfl
  | op :: ops, x :: s => by simp only [scan, Fast.force, inspect_eq, scan_eq d en ops, process]

theorem scan_piece {a b : ℕ} {f : Fragment} {s t : List ℕ}
    {d : Data} {en : Bool} {ops : List (Op ℕ)}
    (hn : a + ops.length = b) (hf : flags f a ops = true)
    (hp : ops.all d.prices.good = true) (hs : scan d en ops s = some t) :
    Piece d en f a b s t :=
  piece hn hf hp ((scan_eq ..).symm.trans hs)

end
end T17.GroupRun
#print axioms T17.GroupRun.scan_piece
