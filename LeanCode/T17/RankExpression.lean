import T17.RankProfile

/-! Polynomial syntax for the three-point kernels, with proofs that
the symbolic formulas agree with the real quantities on a Gram cube. -/
noncomputable section
namespace T17.Rank
open CAP.ThreePoint Finset
namespace Fraction

variable (x y z : ℝ)

def recQ (a b w : Fraction) : ℕ → Fraction × Fraction :=
  let t := w - a*b
  let u := (1-a*a)*(1-b*b)
  Nat.rec (motive := fun _ => Fraction × Fraction) (1, t)
    (fun _ p => (p.2, 2*t*p.2 - u*p.1))

theorem Qstep (m : ℕ) (a b w : ℝ) :
    Inner.Q (m+2) a b w =
      2*(w-a*b)*Inner.Q (m+1) a b w - (1-a*a)*(1-b*b)*Inner.Q m a b w := by
  simp only [Inner.Q, QZ, map_sub, map_mul, map_one, map_ofNat, evR_X0,
    evR_X1, evR_X2, sq]

theorem recQ_val (a b w : Fraction) (m : ℕ) :
    val x y z (recQ a b w m).1 = Inner.Q m (val x y z a) (val x y z b) (val x y z w) ∧
    val x y z (recQ a b w m).2 = Inner.Q (m+1) (val x y z a) (val x y z b) (val x y z w) := by
  induction m with
  | zero => simp [recQ, one_val, sub_val, mul_val, Inner.Q, QZ]
  | succ m ih =>
    exact ⟨ih.2, by
      rw [Qstep]
      simp only [show (recQ a b w (m+1)).2 = 2*(w-a*b)*(recQ a b w m).2 -
        (1-a*a)*(1-b*b)*(recQ a b w m).1 from rfl,
        sub_val, mul_val, one_val, two_val, ih.1, ih.2]⟩

def cheb (t : Fraction) : ℕ → Fraction × Fraction :=
  Nat.rec (motive := fun _ => Fraction × Fraction) (1,t)
    (fun _ p => (p.2, 2*t*p.2-p.1))

theorem cheb_val (t : Fraction) (m : ℕ) :
    val x y z (cheb t m).1 = Poly.cheb (val x y z t) m ∧
    val x y z (cheb t m).2 = Poly.cheb (val x y z t) (m+1) := by
  induction m with
  | zero => exact ⟨one_val x y z,rfl⟩
  | succ m ih =>
    exact ⟨ih.2, by
      rw [Poly.cheb]
      simp only [show (cheb t (m+1)).2 = 2*t*(cheb t m).2 - (cheb t m).1 from rfl,
        sub_val, mul_val, two_val, ih.1, ih.2]⟩

theorem total_range (f : ℕ → Fraction) (n : ℕ) :
    val x y z (total f n) = ∑ k ∈ range n, val x y z (f k) := by
  induction n with
  | zero => simp [total,zero_val]
  | succ n ih =>
    rw [Finset.sum_range_succ, show total f (n+1) = total f n + f n from rfl, add_val, ih]

def series10 (t : Fraction) (f : ℕ → ℤ) :=
  total (fun k => lit (f k) * (cheb t k).1) 10

theorem series10_val (t : Fraction) (f : ℕ → ℤ) :
    val x y z (series10 t f) = Poly.value f (val x y z t) := by
  simp only [series10, total_range, mul_val, lit_val, (cheb_val _ _ _ _ _).1, Poly.value]

def harmonic (k : Fin 18) (t : Fraction) : Fraction :=
  (horner t (Zonal.leg k).num).divBy (Zonal.leg k).denominator

theorem harmonic_val (k : Fin 18) (t : Fraction) :
    val x y z (harmonic k t) = (Zonal.leg k).val (val x y z t) :=
  have h : 0 < (Zonal.leg k).denominator :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Zonal.leg_ok k)).1
  by rw [harmonic, divBy_val _ _ _ _ h, horner_val, Zonal.Formula.val]

def zonal (p : Profile) (t : Fraction) : Fraction :=
  total (fun k =>
    let v := (lit (p.zonal k)).divBy (2^49)
    v * v * harmonic ⟨k%18, Nat.mod_lt _ (by decide)⟩ t) 18

theorem zonal_val (p : Profile) (t : Fraction) :
    val x y z (zonal p t) = Zonal.total p.scheme.z (val x y z t) := by
  rw [zonal, total_val, Zonal.total]
  exact sum_congr rfl fun k _ => by
    simp only [mul_val, divBy_val _ _ _ _ (by decide : 0 < 2^49), lit_val, harmonic_val,
      Nat.mod_eq_of_lt k.isLt, Profile.scheme, sq, Nat.cast_pow, Nat.cast_ofNat]

end Fraction
end T17.Rank

