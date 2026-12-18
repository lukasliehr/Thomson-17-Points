import T17.RankRowClaim

/-!
# Matrix checks specialized to exact unsigned rows
The recurrences use general natural-number columns until the final
application. Delaying specialization avoids unfolding a packed dot
product inside dependent terms for the row index.
-/
noncomputable section
namespace T17.Rank.Fast
open CAP CAP.PSD Finset Labels Matrix

def charges (f : ℕ → ℕ → ℕ) (a b : Label → ℕ) (i : Label) :=
  addUp (fun j => Bool.rec (motive := fun _ => ℕ) (f (a i) (b (vertex j))) 0 (Nat.beq j i.val)) 17

theorem charges_eq {f : ℕ → ℕ → ℕ} {d : ℕ → ℕ → ℤ}
    (hc : ∀ i j, (f i j : ℤ) = |d i j|) (a b : Label → ℕ) (i : Label) :
    (charges f a b i : ℤ) = ∑ j, if j = i then 0 else |d (a i) (b j)| := by
  rw [charges, addUp_eq, Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = i
  · simp [e, Nat.beq_refl]
  · rw [if_neg e, show Nat.beq j.val i.val = false from Bool.eq_false_iff.mpr
      (fun hm => e (Fin.ext (Nat.eq_of_beq_eq_true hm)))]
    simpa only [vertex, Nat.mod_eq_of_lt j.isLt] using! hc (a i) (b j)

def testBot (p n f : ℕ → ℕ → ℕ) (a : Label → ℕ) (h : ℤ) :=
  allV fun i => Nat.ble (Nat.add (charges f a a i) (Nat.add h.toNat (n (a i) (a i)))) (p (a i) (a i))

def testTop (p n f : ℕ → ℕ → ℕ) (a b : Label → ℕ) (h : ℤ) (z : Label → ℕ) :=
  allV fun i => Nat.ble (Nat.add (charges f a b i) (p (a i) (b i)))
      (Nat.add (Nat.mul h.toNat (z i)) (n (a i) (b i)))

theorem testBot_le {p n f : ℕ → ℕ → ℕ} {d : ℕ → ℕ → ℤ}
    (he : ∀ i j, (f i j : ℤ) = |d i j|) (hc : ∀ i j, (p i j : ℤ) - n i j = d i j)
    (a : Label → ℕ) (h : ℤ) (hp : 0 < h) (hl : testBot p n f a h = true) :
    dominant ((Matrix.of fun i j => d (a i) (a j)) - h • (1 : Raw)) :=
  low_claim _ (charges f a a) (fun i => p (a i) (a i)) (fun i => n (a i) (a i)) h hp
    (allV_sound hl) (charges_eq he a a) (fun i => hc (a i) (a i))

theorem testTop_le {p n f : ℕ → ℕ → ℕ} {d : ℕ → ℕ → ℤ}
    (he : ∀ i j, (f i j : ℤ) = |d i j|) (hc : ∀ i j, (p i j : ℤ) - n i j = d i j)
    (a b : Label → ℕ) (h : ℤ) (z : Label → ℕ) (hp : 0 < h) (hh : testTop p n f a b h z = true) :
    dominant (h • diagonal (fun i => (z i:ℤ)) - (Matrix.of fun i j => d (a i) (b j))) :=
  high_claim _ (charges f a b) (fun i => p (a i) (b i)) (fun i => n (a i) (b i)) z h hp
    (allV_sound hh) (charges_eq he a b) (fun i => hc (a i) (b i))

def bot (r : Packed) := testBot dotP' dotN' err (row r.B) r.h
def topRow (r : Packed) :=
  testTop dotP' dotN' err (row r.Y) (row r.B) r.h (fun i => slot 64 r.z i.val)

theorem dotDiff (x y : ℕ) : (dotP' x y : ℤ) - dotN' x y = dot x y := rfl

theorem low_sound {r : Packed} (hp : 0 < r.h) (hl : bot r = true) :
    dominant (product r.B r.B - r.h • (1 : Raw)) :=
  testBot_le err_cast dotDiff (row r.B) r.h hp hl

theorem high_sound {r : Packed} (hp : 0 < r.h) (hh : topRow r = true) :
    dominant (r.h • diagonal (candidate r).z - product r.Y r.B) :=
  testTop_le err_cast dotDiff (row r.Y) (row r.B) r.h (fun i => slot 64 r.z i.val) hp hh

def cost (r : Packed) :=
  3*r.threshold + Rank.total fun i => max 0 ((slot 64 r.z i.val : ℤ)^2-r.threshold)
def netMargin (r : Packed) : ℤ :=
  let val := Rank.total fun i => Rank.total fun j => if i < j then query r.graph r.Z i j else 0
  let tr := Rank.total fun i => raw r.Z i i
  (107881513663 + val + 2^14 * tr - 17 * 2^37) * 2^11 - cost r

theorem netMargin_eq (r : Packed) : netMargin r = (candidate r).margin := by
  rw [← Witness.net_eq]
  simp only [netMargin,cost,query_eq,candidate,Witness.net,Packed.witness,mul_zero,add_zero]

def ok (r : Packed) : Bool :=
  usable r.B && (usable r.Z && (usable r.Y && (sym r.Z &&
  (decide (0 < r.h) && (decide (0 ≤ r.threshold) && (r.matchesRows &&
  (bot r && (topRow r && decide (0 < netMargin r)))))))))

end T17.Rank.Fast

