import T17.IsolatedDot

/-! The coefficient dot products are computed before introducing the
three Kronecker variables. Truncation uses a verified zero-tail test. -/
namespace T17.Isolated.Dot
noncomputable section
open T17.Exterior (Certificate)
open CAP.Wsos
open T17.Inner.K
open Finset

private theorem rotate {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k :=
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

private theorem sum_components (a b : Fin 5 → Fin 65 → ℝ) (s t : Fin 5 → ℝ) :
    (∑ d, ∑ e, (∑ r, a d r * b e r) * (s d * t e)) =
      ∑ r, (∑ d, a d r * s d) * ∑ e, b e r * t e :=
  calc
    _ = ∑ d, ∑ e, ∑ r, a d r * b e r * (s d * t e) := by simp only [sum_mul]
    _ = ∑ r, ∑ d, ∑ e, a d r * b e r * (s d * t e) := rotate _
    _ = _ := by
      simp only [sum_mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem weight_zero (i j : I) (m d : Fin 5) (h : ¬ d.val + m.val ≤ 4) (r : Fin 65) :
    weight i j m d r = 0 := by
  simp [weight, high_zero i j m d h, Raw.signed]

variable {P : Params}

def entry (i j k : I) (m d e : Fin 5) (a b : E P) : E P :=
  if d.val + m.val ≤ 4 ∧ e.val + m.val ≤ 4 then
    scalar (index i j m) (index i k m) d e * (cheb a d * cheb b e)
  else nat 0

theorem val_entry (i j k : I) (m d e : Fin 5) (a b : E P) (x y z : ℝ) :
    (entry i j k m d e a b).val x y z =
      (∑ r, weight i j m d r * weight i k m e r) *
      (tV (a.val x y z) d * tV (b.val x y z) e) :=
  if h₁ : d.val + m.val ≤ 4 then
    if h₂ : e.val + m.val ≤ 4 then
      by simp only [entry, if_pos (And.intro h₁ h₂), val_mul, scalar_val, val_cheb]
    else by simp [entry, h₂, weight_zero i k m e h₂]
  else by simp [entry, h₁, weight_zero i j m d h₁]

def bil (i j k : I) (m : Fin 5) (a b : E P) :=
  sigma 5 fun d => sigma 5 fun e => entry i j k m d e a b

theorem val_bil {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (m : Fin 5)
    (a b : E P) (x y z u v : ℝ) (ha : a.val x y z = Raw.normalized i j u)
    (hb : b.val x y z = Raw.normalized i k v) :
    (bil i j k m a b).val x y z =
      ∑ r, Raw.narrow.amp i m r j u * Raw.narrow.amp i m r k v := by
  simp only [bil, val_sigma, val_entry, ha, hb, Raw.narrow, Raw.cert, if_neg hij, if_neg hik,
    Raw.amplitude]
  exact sum_components (weight i j m) (weight i k m)
    (fun d => tV (Raw.normalized i j u) d.val) (fun d => tV (Raw.normalized i k v) d.val)

def root (i j k : I) (a b u v t : E P) :=
  sigma 5 fun m =>
    bil i j k m a b * circ u v t m

theorem val_root {i j k : I} (hij : i ≠ j) (hik : i ≠ k)
    (a b u v t : E P) (x y z : ℝ)
    (ha : a.val x y z = Raw.normalized i j (u.val x y z))
    (hb : b.val x y z = Raw.normalized i k (v.val x y z)) :
    (root i j k a b u v t).val x y z =
      Raw.narrow.S i j k (u.val x y z) (v.val x y z) (t.val x y z) := by
  simp only [root, val_sigma, val_mul,
    val_bil hij hik _ _ _ _ _ _ _ _ ha hb, val_circ, Certificate.S, sum_mul]
  rfl

theorem Q_comm (u v t : ℝ) : ∀ m, T17.Inner.Q m u v t = T17.Inner.Q m v u t
  | 0 => by simp [T17.Inner.Q,CAP.ThreePoint.QZ]
  | 1 => by simp [T17.Inner.Q,CAP.ThreePoint.QZ,mul_comm]
  | m+2 => by
    have h := Q_comm u v t (m+1)
    have h' := Q_comm u v t m
    simp only [T17.Inner.Q, CAP.ThreePoint.QZ, map_sub, map_mul, map_one, map_ofNat, pow_two,
      CAP.ThreePoint.evR_X0, CAP.ThreePoint.evR_X1, CAP.ThreePoint.evR_X2] at h h' ⊢
    rw [h, h', mul_comm u v, mul_comm (1 - u*u) (1 - v*v)]

theorem S_comm (i j k : I) (u v t : ℝ) :
    Raw.narrow.S i j k u v t = Raw.narrow.S i k j v u t := by
  simp only [Certificate.S, Q_comm u v t, mul_comm]

def twoRoots (i j k : I) (a b u v t : E P) :=
  nat 2 * root i j k a b u v t

theorem val_twoRoots {i j k : I} (hij : i ≠ j) (hik : i ≠ k)
    (a b u v t : E P) (x y z : ℝ)
    (ha : a.val x y z = Raw.normalized i j (u.val x y z))
    (hb : b.val x y z = Raw.normalized i k (v.val x y z)) :
    (twoRoots i j k a b u v t).val x y z =
      Raw.narrow.S i j k (u.val x y z) (v.val x y z) (t.val x y z) +
      Raw.narrow.S i k j (v.val x y z) (u.val x y z) (t.val x y z) := by
  rw [twoRoots, val_mul, val_nat, Nat.cast_ofNat, val_root hij hik _ _ _ _ _ _ _ _ ha hb,
    S_comm i k j, two_mul]

end
end T17.Isolated.Dot

