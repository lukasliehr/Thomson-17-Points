import T17.RankBinTrees

/-!
# Verified direct indexing of a piecewise affine support
A proposal names one leaf per pair. Store both endpoints of its admissible
integer price interval. A wrong index yields a conservative lower value.
Zero padding and empty intervals contribute zero after biasing.
-/
noncomputable section
namespace T17.Rank.Fast.Jump
open CAP Bin

def low (w : ℕ) := slot 32 w 0
def high (w : ℕ) := slot 32 w 1
def slope (w : ℕ) := slot 17 (Nat.shiftRight w 64) 0
def base (w : ℕ) := Nat.shiftRight w 81

def value (s w : ℕ) :=
  Bool.rec (motive := fun _ => ℕ) 0
    (Nat.sub (Nat.add (Nat.mul (slope w) s) (base w)) (Nat.shiftLeft s 15))
    (Nat.ble (low w) s && Nat.ble s (high w))

def leaf (a b l h w : ℕ) :=
  Nat.beq w 0 ||
    ((Nat.ble l (low w) && Nat.blt (high w) h) &&
      (Nat.beq (slope w) a && Nat.beq (base w) b))

def size : Tree → ℕ
  | .tip _ _ => 1
  | .fork _ l r => Nat.add (size l) (size r)

def body (data : ℕ) : Tree → ℕ → ℕ → ℕ → Bool
  | .tip a b, start, lo, hi => leaf a b lo hi (slot 144 data start)
  | .fork k l r, start, lo, hi =>
      body data l start (max lo k) hi && body data r (Nat.add start (size l)) lo (min hi k)

def check (data : ℕ) (t : Tree) : Bool :=
  Nat.blt data (Nat.shiftLeft 1 (Nat.mul 144 (size t))) &&
    body data t 0 0 (Nat.shiftLeft 1 32)

theorem zero (s : ℕ) : value s 0 = 0 := by
  change Bool.rec (motive := fun _ => ℕ) 0 (Nat.sub (Nat.add (Nat.mul 0 s) 0)
      (Nat.shiftLeft s 15)) _ = 0
  cases (Nat.ble (low 0) s && Nat.ble s (high 0)) <;> simp [Nat.mul_eq, Nat.add_eq, Nat.sub_eq]

theorem leaf_le {s w l h a b : ℕ} (hc : leaf a b l h w = true) (hv : 0 < value s w) :
    l ≤ s ∧ s < h ∧ value s w = eval s (.tip a b) := by
  simp only [leaf,Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hc
  obtain h1|⟨⟨hl,hh⟩,ha,hb⟩ := hc
  · rw [h1,zero] at hv
    exact False.elim ((lt_irrefl _) hv)
  · unfold value at hv ⊢
    cases he : (Nat.ble (low w) s && Nat.ble s (high w))
    · rw [he] at hv
      exact False.elim ((Nat.lt_irrefl _) hv)
    · have h₁ := Bool.and_eq_true_iff.mp he
      exact ⟨hl.trans (Nat.ble_eq.mp h₁.1), (Nat.ble_eq.mp h₁.2).trans_lt hh,
        by rw [ha,hb]; rfl⟩

theorem body_sound {s w : ℕ} : ∀ {t : Tree} {start l h j : ℕ},
    body w t start l h = true → start ≤ j → j < start + size t →
    0 < value s (slot 144 w j) →
    l ≤ s ∧ s < h ∧ value s (slot 144 w j) = eval s t
  | .tip a b, start, l, h, j, hc, hj, he, hp =>
    have h1 : j = start := by simp only [size] at he; omega
    leaf_le (w := slot 144 w j) (by subst j; exact hc) hp
  | .fork k a b, start, l, h, j, hc, hj, he, hp => by
    rw [body, Bool.and_eq_true] at hc
    rw [size,Nat.add_eq] at he
    rw [show eval s (.fork k a b) =
        Bool.rec (motive := fun _ => ℕ) (eval s b) (eval s a) (Nat.ble k s) from rfl]
    by_cases e : j < start + size a
    · obtain ⟨h1,h2,h3⟩ := body_sound hc.1 hj e hp
      rw [Nat.ble_eq.mpr (le_trans (le_max_right _ _) h1)]
      exact ⟨le_trans (le_max_left _ _) h1,h2,h3⟩
    · obtain ⟨h1,h2,h3⟩ := body_sound hc.2 (not_lt.mp e)
        (by simp only [Nat.add_eq]; omega) hp
      rw [show Nat.ble k s = false from Bool.eq_false_iff.mpr (fun he' =>
        (not_lt.mpr (Nat.ble_eq.mp he')) (lt_of_lt_of_le h2 (min_le_right _ _)))]
      exact ⟨h1,lt_of_lt_of_le h2 (min_le_left _ _),h3⟩

theorem lower {s data : ℕ} {t : Tree} (hc : check data t = true) (j : ℕ) :
    value s (slot 144 data j) ≤ eval s t := by
  obtain ⟨hx, hh⟩ := Bool.and_eq_true_iff.mp hc
  by_cases h : j < size t
  · by_cases hp : 0 < value s (slot 144 data j)
    · exact (body_sound hh (Nat.zero_le j) (by omega) hp).2.2.le
    · exact (not_lt.mp hp).trans (Nat.zero_le _)
  · have hr : data < 2^(144*j) :=
      (Nat.blt_eq.mp hx).trans_le ((Nat.one_shiftLeft (144 * size t)).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (not_lt.mp h))))
    rw [slot_eq, Nat.div_eq_of_lt hr, Nat.zero_mod, zero]
    exact Nat.zero_le _

end T17.Rank.Fast.Jump

