import T17.RankTables

/-!
# Section 10, exact supporting lines
A direct polynomial sign test verifies each proposed support. An optimizer
may use a precomputed convex hull to propose minima. Its hull vertices,
ordering, and binary search are immaterial to this proof.
-/
noncomputable section
namespace T17.Rank
open Finset
open Labels (allPairs allPairs_sound edge vertex)

namespace Poly

/-- Correction for -t² + 2 Z t - m at scale 10^6 * 2^49. -/
def adjust (v : ℕ) (Z m : ℤ) : ℕ → ℤ
  | 0 => -2^49 * (offset v)^2 + 2^26 * 1000 * Z * offset v - 2^11 * 10^6 * m
  | 1 => -2^50 * offset v * slope v + 2^26 * 1000 * Z * slope v
  | 2 => -2^49 * (slope v)^2
  | _ => 0

def affine (c : ℕ → ℤ) (v : ℕ) (Z m : ℤ) (k : ℕ) : ℤ :=
  100 * 10^6 * power c k + adjust v Z m k

theorem eval_affine (c : ℕ → ℤ) (v : ℕ) (Z m : ℤ) (x : ℝ) :
    eval (affine c v Z m) x =
      100 * 10^6 * value c x + eval (adjust v Z m) x := by
  simp only [← change, eval, affine, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_pow, add_mul, sum_add_distrib, mul_sum, mul_assoc]

private theorem eval_adjust (v : ℕ) (Z m : ℤ) (x : ℝ) :
    eval (adjust v Z m) x =
      -2^49 * (offset v + slope v * x)^2 + 2^26 * 1000 * Z * (offset v + slope v * x) -
        2^11 * 10^6 * m := by
  simp [eval, Finset.sum_range_succ, adjust]
  ring

theorem arg_eq (v : ℕ) (t : ℝ) : offset v + slope v * arg v t = 1000*t := by
  rw [arg, mul_div_cancel₀ _ (slope_pos v).ne', add_sub_cancel]

theorem affine_sound {s : Shares} {v : ℕ} {Z m : ℤ} {a : Test}
    (hc : covers v a = true) (ho : ok (affine (s.coeff v) v Z m) a = true)
    {t : ℝ} (ht : domain v t) :
    supportUnit * m ≤ 100 * s.price v t - t^2 + 2 * (unit * Z * t) :=
  have hd := covers_sound hc ht
  have hp := ok_sound ho hd.1 hd.2
  by
    rw [eval_affine, eval_adjust, arg_eq] at hp
    unfold supportUnit unit Shares.price
    linarith only [hp]

end Poly

def degree (q : ℕ) (i : Label) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun j n => Nat.add n (edge q i (vertex j)).toNat) 17

def common (q : ℕ) (i j : Label) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun k n => Nat.add n (edge q i (vertex k) && edge q j (vertex k)).toNat) 17

def pairType (q : ℕ) (i j : Label) : ℕ :=
  35*(edge q i j).toNat + 7*(degree q i + degree q j - 8) + common q i j

def line (l : List Poly.Test) (i j : Label) : Poly.Test :=
  l.getD (j.val*(j.val-1)/2 + i.val) ⟨0,0,[]⟩

def lineChecks (q : ℕ) (s : Shares) (w : Witness) (l : List Poly.Test) : Bool :=
  allPairs fun i j =>
    if i < j then
      let v := pairType q i j
      Poly.covers v (line l i j) &&
        Poly.ok (Poly.affine (s.coeff v) v (w.Z i j) (w.values i j)) (line l i j)
    else true

theorem lineChecks_sound {q : ℕ} {s : Shares} {w : Witness} {l : List Poly.Test}
    (hc : lineChecks q s w l = true) {Y : Config}
    (hd : ∀ i j, i < j → Poly.domain (pairType q i j) (G Y i j)) :
    supports Y w.realZ (fun i j => s.price (pairType q i j) (G Y i j)) w.support :=
  fun i j hij =>
    let h := allPairs_sound hc i j
    have he : Poly.covers (pairType q i j) (line l i j) = true ∧
        Poly.ok (Poly.affine (s.coeff (pairType q i j)) (pairType q i j) (w.Z i j) (w.values i j))
          (line l i j) = true := by
      simpa only [hij, if_true, Bool.and_eq_true] using! h
    Poly.affine_sound he.1 he.2 (hd i j hij)

end T17.Rank

