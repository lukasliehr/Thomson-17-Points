import T17.RankCompactProof

/-!
# Natural-number row comparisons
Signed dot products are evaluated as differences of two unsigned numbers.
This avoids conversion of the full matrix product to integer constructors.
-/
noncomputable section
namespace T17.Rank.Fast
open CAP CAP.PSD Finset Labels

def dotP' (x y : ℕ) :=
  Nat.add (dotP width 17 x (revP width y 17)) (Nat.mul 17 (Nat.mul bias bias))
def dotN' (x y : ℕ) := Nat.mul bias (Nat.add (terms x) (terms y))
def mag (x y : ℕ) := Nat.add (Nat.sub x y) (Nat.sub y x)
def err (x y : ℕ) := mag (dotP' x y) (dotN' x y)

theorem mag_cast (x y : ℕ) : (mag x y : ℤ) = |(x : ℤ) - y| := by
  simp only [mag,Nat.add_eq,Nat.sub_eq]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

theorem err_cast (x y : ℕ) : (err x y : ℤ) = |dot x y| := mag_cast (dotP' x y) (dotN' x y)

def addUp (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => Nat.add s (f i))

theorem addUp_eq (f : ℕ → ℕ) (n : ℕ) : addUp f n = ∑ i : Fin n, f i :=
  Nat.rec (motive := fun n => addUp f n = ∑ i : Fin n, f i)
    (by simp [addUp])
    (fun k ih => by rw [Fin.sum_univ_castSucc]; exact congrArg (· + f k) ih) n

def absolute (A B : ℕ) (i : Label) : ℕ :=
  addUp (fun j => Bool.rec (motive := fun _ => ℕ)
    (err (row A i) (slot (Nat.mul 17 width) B j)) 0 (Nat.beq j i.val)) 17

private theorem absolute_term (f : ℕ → ℕ) (g : Label → ℤ)
    (he : ∀ k : Label, (f k.val : ℤ) = |g k|) (i j : Label) :
    (((Bool.rec (motive := fun _ => ℕ) (f j.val) 0 (Nat.beq j.val i.val)) : ℕ) : ℤ) =
      if j = i then 0 else |g j| :=
  if h : j = i then by simp [h, Nat.beq_refl]
  else by
    rw [if_neg h, show Nat.beq j.val i.val = false from Bool.eq_false_iff.mpr
      (fun he => h (Fin.ext (Nat.eq_of_beq_eq_true he)))]
    exact he j

private theorem abs_eq_aux (f : ℕ → ℕ) (g : Label → ℤ)
    (he : ∀ k : Label, (f k.val : ℤ) = |g k|) (i : Label) :
    (addUp (fun j => Bool.rec (motive := fun _ => ℕ)
      (f j) 0 (Nat.beq j i.val)) 17 : ℤ) = ∑ j, if j = i then 0 else |g j| := by
  rw [addUp_eq, Nat.cast_sum]
  exact sum_congr rfl fun j _ => absolute_term f g he i j

private theorem abs_generic (d m : ℕ → ℕ → ℕ) (g : ℕ → ℕ → ℤ)
    (h : ∀ x y, (d x y : ℤ) = |g x y|) (A B : ℕ) (i : Label) :
    (addUp (fun j => Bool.rec (motive := fun _ => ℕ)
      (d (m A i) (m B j)) 0 (Nat.beq j i.val)) 17 : ℤ) =
      ∑ j : Label, if j = i then 0 else |g (m A i) (m B j)| :=
  abs_eq_aux (fun k => d (m A i) (m B k)) (fun k => g (m A i) (m B k))
    (fun k => h (m A i) (m B k)) i

theorem absolute_eq_aux' (A B : ℕ) (i : Label) :
    (addUp (fun j => Bool.rec (motive := fun _ => ℕ)
      (err (slot (Nat.mul 17 width) A i.val) (slot (Nat.mul 17 width) B j)) 0
        (Nat.beq j i.val)) 17 : ℤ) =
      ∑ j : Label, if j = i then (0 : ℤ) else
        |dot (slot (Nat.mul 17 width) A i.val) (slot (Nat.mul 17 width) B j.val)| :=
  abs_generic err (fun t k => slot (Nat.mul 17 width) t k) dot err_cast A B i

theorem allPair_true {f : Label → Label → Bool} (h : ∀ i j, f i j = true) :
    allPairs f = true :=
  (CAP.Enum.allBelow_iff (fun i => allV (f (vertex i))) 17).mpr fun i _ =>
    (CAP.Enum.allBelow_iff (fun j => f (vertex i) (vertex j)) 17).mpr fun j _ =>
      h (vertex i) (vertex j)

def sym (A : ℕ) : Bool :=
  allPairs fun i j => Nat.ble j.val i.val ||
    Nat.beq (slot width (row A i) j.val) (slot width (row A j) i.val)

theorem sym_sound {A : ℕ} (hs : sym A = true) : symmetry (raw A) = true := by
  have h (i j : Label) (hij : i < j) : raw A i j = raw A j i := by
    have hv := allPairs_sound hs i j
    simp only [Nat.ble_eq, Bool.or_eq_true, Nat.beq_eq] at hv
    exact congrArg (fun k : ℕ => (k:ℤ)-bias) (hv.resolve_left (not_le.mpr hij))
  exact allPair_true (f := fun i j => raw A i j == raw A j i) fun i j => beq_iff_eq.mpr
    ((lt_trichotomy i j).elim (h i j) (fun g => g.elim (fun e => by rw [e]) (fun e => (h j i e).symm)))


end T17.Rank.Fast
