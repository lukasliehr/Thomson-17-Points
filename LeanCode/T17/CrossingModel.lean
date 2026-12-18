import T17.CrossingForce
import T17.RankLegendre

/-!
The five marked triple inequalities from section 5. The 13th zonal block in the
source is zero. We use the first twelve. The nine root blocks use at most eleven
columns each. Zero columns after the end of a row are allowed.
-/
open Finset T17.Inner CAP.Wsos
open scoped RealInnerProductSpace
noncomputable section
namespace T17.Crossing
open Edge Kind Site

def zentry (a : Site) (n r : ℕ) := scaled ((zone a n).getD r 0)
def zcoeff (a b : Site) (n : ℕ) := ∑ r : Fin 2, zentry a n r * zentry b n r
def leg (n : Fin 12) := Rank.Zonal.leg (Fin.ofNat 18 n.val)
def zonal (a b : Site) (t : ℝ) :=
  ∑ n : Fin 12, zcoeff a b n * (leg n).val t

theorem zonal_sym (a b : Site) (t : ℝ) : zonal a b t = zonal b a t := by
  simp [zonal,zcoeff,mul_comm]

theorem zonal_one (a b : Site) : zonal a b 1 = ∑ n : Fin 12, zcoeff a b n := by
  simp only [zonal, leg, Rank.Zonal.Formula.one (Rank.Zonal.leg_ok _), mul_one]

theorem zonal_pos {Y : Config} (hy : admissible Y) :
    0 ≤ ∑ i, ∑ j, zonal (vertex i) (vertex j) (gram Y i j) := by
  simp only [zonal,zcoeff,sum_mul]
  exact
    have h (n : Fin 12) (r : Fin 2) :
        0 ≤ ∑ i, ∑ j, zentry (vertex i) n r * zentry (vertex j) n r *
          (leg n).val (gram Y i j) :=
      Rank.Zonal.Formula.psd (Rank.Zonal.leg_ok (Fin.ofNat 18 n.val)) hy
        (fun i => zentry (vertex i) n r)
    (sum_nonneg (s := (univ : Finset (Fin 12))) fun n _ =>
      (sum_nonneg fun r _ => h n r).trans_eq (Packed.rotate_sum _).symm).trans_eq
        (Packed.rotate_sum _).symm

def trace : ℝ := 4 * zonal A A 1 + 13 * zonal B B 1
def zpair (Y : Config) (i j : Label) := 2 * zonal (vertex i) (vertex j) (gram Y i j)

theorem zone_trace {Y : Config} (hy : admissible Y) :
    0 ≤ trace + pairs (zpair Y) := by
  have hs (i j : Label) :
      zonal (vertex i) (vertex j) (gram Y i j) = zonal (vertex j) (vertex i) (gram Y j i) := by
    rw [zonal_sym, Separation.gram_symm]
  have ht (f : Site → ℝ) : (∑ i, f (vertex i)) = 4*f A + 13*f B := by
    simp [Fin.sum_univ_succ,vertex]
    ring
  exact
    have hz := (zonal_pos hy).trans_eq
      (Packed.split_sum (fun i j => zonal (vertex i) (vertex j) (gram Y i j)) hs)
    by simpa only [Separation.gram_one hy,ht (fun a => zonal a a 1),Packed.pairs,trace,
        pairs,zpair,mul_sum,mul_ite,mul_zero] using hz

def coeff (a : Site) (m d r : ℕ) :=
  scaled (((root a m).getD d []).getD r 0)

def amp (a : Site) (p : Edge) (m r : ℕ) (u : ℝ) :=
  (∑ i ∈ range (9-m), coeff a m i r * tV u i) +
    if m ≤ 5 ∧ marker a p ≠ 0 then
      coeff a m (9-m+marker a p-1) r * (if m = 0 then normal p u else 1)
    else 0

def kernel (a : Site) (p q : Edge) (u v t : ℝ) :=
  ∑ m : Fin 9, ∑ r : Fin 11, amp a p m r u * amp a q m r v * Q m u v t

def diagonal (p : Edge) (u : ℝ) :=
  kernel (ends p).1 p p u u 1 + kernel (ends p).2 p p u u 1

def roots (Y : Config) : Roots where
  count := 9
  rank := 11
  amp i m r j := if i = j then 0 else amp (vertex i) (edge i j) m r (gram Y i j)

theorem root_left (Y : Config) (i k : Label) : (roots Y).S Y i i k = 0 := by
  simp [Roots.S,roots]

theorem root_right (Y : Config) (i j : Label) : (roots Y).S Y i j i = 0 := by
  simp [Roots.S,roots]

theorem root_at (Y : Config) {i j k : Label} (h : i ≠ j) (h' : i ≠ k) :
    (roots Y).S Y i j k =
      kernel (vertex i) (edge i j) (edge i k) (gram Y i j) (gram Y i k) (gram Y j k) := by
  simp only [roots, Roots.S, if_neg h, if_neg h', kernel]
  rfl

theorem root_pair {Y : Config} (hy : admissible Y) {i j : Label} (h : i < j) :
    rootPair ((roots Y).S Y) i j = diagonal (edge i j) (gram Y i j) := by
  simp only [rootPair, root_left, root_right, add_zero, root_at Y h.ne h.ne,
    root_at Y h.ne' h.ne', Separation.gram_one hy, edge_symm j i,
    Separation.gram_symm Y j i, diagonal, ends_order h]

def spare (p : Edge) (t : Kind) (u : ℝ) := evalCheb (extra p t) (normal p u)
def allocated (p : Edge) (u : ℝ) :=
  minor p u - mu*shift p u - diagonal p u - 2*zonal (ends p).1 (ends p).2 u

def share (p : Edge) (t : Kind) (u : ℝ) :=
  if t = residualKind p then
    (allocated p u - weighted5 (multiplicity p) (fun k => spare p k u)) / multiplicity p t
  else spare p t u

theorem spare_residue (p : Edge) (u : ℝ) :
    spare p (residualKind p) u = 0 := by
  cases p <;> simp [spare, evalCheb, residualKind, extra]

theorem share_sum (p : Edge) (u : ℝ) :
    weighted5 (multiplicity p) (fun t => share p t u) = allocated p u := by
  have hz := spare_residue p u
  cases p <;> simp only [residualKind] at hz <;>
    simp [weighted5,multiplicity,share,residualKind,hz] <;> ring

def scores (t : Kind) := scaled (scaleC t) - 1 / (lossDen t : ℝ)

def terms (Y : Config) (i j k : Label) :=
  share (edge i j) (triangle i j k) (gram Y i j)

def lower (i j k : Label) := scores (triangle i j k)

def loss (a : Site) (p q : Edge) (u v t : ℝ) :=
  (t-u*v) * mult p a u * approx q v - stBound p a * scaled (er q)

def perRoot (a : Site) (p q : Edge) (u v t : ℝ) :=
  -2 * kernel a p q u v t + loss a p q u v t + loss a q p v u t

def slack (e : Kind) (u v t : ℝ) :=
  let (p,q,r) := tags e
  let (a,b,c) := sites e
  share p e u + share q e v + share r e t - scores e +
  perRoot a p q u v t + perRoot b q r v t u + perRoot c r p t u v

def SlackOK (e : Kind) : Prop :=
  ∀ Y : Config, admissible Y → ∀ i j k : Label,
    inBox (tags e).1 (gram Y i j) → inBox (tags e).2.1 (gram Y i k) →
    inBox (tags e).2.2 (gram Y j k) → 0 ≤ slack e (gram Y i j) (gram Y i k) (gram Y j k)

end T17.Crossing

