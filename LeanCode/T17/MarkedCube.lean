import T17.MarkedGrid
import T17.MarkedCode

/-! Two routes into the same geometric chart. A coefficientwise comparison
on the transformed polynomial suffices, and a precomputed shifted table
can supply the same transfer without repeating the symbolic expansion. -/
noncomputable section
namespace T17.Anchors.MarkCode
open T17.Anchors.PlainProof
open Rank.Fraction

def InCube (i : Case) (j k : Band) (e : Bool) : Prop :=
  ∀ x y z : ℝ, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → z ∈ Set.Icc (0:ℝ) 1 →
    0 ≤ Labels.Many.Δ (val x y z (axT i)) (val x y z (axR i j)) (val x y z (axS i k)) →
    0 ≤ test i j k e (val x y z (axT i)) (val x y z (axR i j)) (val x y z (axS i k))

theorem on_chart {i : Case} {j k : Band} {e : Bool} (h : InCube i j k e) :
    Passed i j k e :=
  fun t r s hg =>
    let ⟨x,y,z,hx,hy,hz,ht,hr,hs⟩ := realize hg
    have hd : 0 ≤ Labels.Many.Δ (val x y z (axT i)) (val x y z (axR i j)) (val x y z (axS i k)) :=
      by simpa only [ht,hr,hs] using hg.hd
    by simpa only [ht,hr,hs] using h _ _ _ hx hy hz hd

def guard (i : Case) (j k : Band) := -Rat.detF (axT i) (axR i j) (axS i k)

theorem guard_val (i : Case) (j k : Band) (x y z : ℝ) : val x y z (guard i j k) =
    -Labels.Many.Δ (val x y z (axT i)) (val x y z (axR i j)) (val x y z (axS i k)) := by
  rw [guard,neg_val,Rat.det_val]

def direct (i : Case) (j k : Band) (e : Bool) :=
  Rat.formula i j k e (axT i) (axR i j) (axS i k)

theorem direct_val (i : Case) (j k : Band) (e : Bool) (x y z : ℝ) : val x y z (direct i j k e) =
    test i j k e (val x y z (axT i)) (val x y z (axR i j)) (val x y z (axS i k)) :=
  Rat.formula_val _ _ _ _ _ _ _ _ _ _

def Certificate.directOK (c : Certificate) (i : Case) (j k : Band) (e : Bool) (bits : ℕ) :=
  passes c.box bits c.x (direct i j k e) && passes c.box 512 c.y (guard i j k)

theorem direct_sound {c : Certificate} {i : Case} {j k : Band} {e : Bool} {bits : ℕ}
    (h : c.directOK i j k e bits = true) (hs : Labels.Floor.Safe c.box c.x c.y) :
    InCube i j k e :=
  fun x y z hx hy hz hd =>
    let ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    have hX := lower_bound (f := direct i j k e) h₁ hx.1 hy.1 hz.1
    have hY := lower_bound (f := guard i j k) h₂ hx.1 hy.1 hz.1
    have hh := hY.trans ((congrArg ((2:ℝ)^74 * ·) (guard_val i j k x y z)).le.trans
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr hd)))
    (nonneg_of_mul_nonneg_right ((hs _ _ _ hx hy hz hh).trans hX) (by norm_num)).trans_eq
      (direct_val _ _ _ _ _ _ _)

end T17.Anchors.MarkCode
#print axioms T17.Anchors.MarkCode.direct_sound
