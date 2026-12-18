import T17.InnerCells
import T17.Gap
import T17.InnerAccount

/-! The exact boxes, dyadic centers and reference change of labels in C13. -/
noncomputable section
namespace T17.Inner

open CAP.Interval Radical

def atPair (w : ℕ) (i j : I) : ℕ :=
  CAP.slot 43 w (17 * i.val + j.val)

def centre (i j : I) : ℝ := (atPair centres i j : ℝ) / 2^40 - 1
def lo (i j : I) : ℝ := (atPair lower i j : ℝ) / 10^9 - 1
def hi (i j : I) : ℝ := (atPair upper i j : ℝ) / 10^9 - 1

def centreBall (i j : I) : Ball :=
  fsub B (ratB p B (atPair centres i j) (2^40)) (ratB p B 1 1)
def err : Ball := ratB p B 1 (10^9)

def centreCheck (i j : I) : Bool :=
  let diff := fsub B (centreBall i j) (refBall i j)
  posB B (fadd B err diff) && posB B (fsub B err diff) &&
  Nat.beq (atPair centres i j) (atPair centres j i) &&
  ((i != j) || Nat.beq (atPair centres i j) (2^41))

/-- Widen .179999 by 10^-9 before testing containment. The lower cut is
clipped at -1 by Cauchy-Schwarz and the upper cut at the separation cap. -/
def coverCheck (i j : I) : Bool :=
  let c := atPair centres i j
  let l := atPair lower i j
  let u := atPair upper i j
  (i == j) ||
  ((Nat.beq l 0 || Nat.ble ((l + 179999001)*2^40) (c * 10^9)) &&
   (Nat.ble 1734000000 u || Nat.ble (c * 10^9 + 179999001*2^40) (u * 2^40)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem centres_ok : Labels.allPairs centreCheck = true := by decide +kernel

theorem cover_ok : Labels.allPairs coverCheck = true := by decide +kernel

theorem centre_mem (i j : I) : Contains (centreBall i j) (centre i j) := by
  convert! fsub_sound (ratB_sound p B (atPair centres i j) (2^40)) (ratB_sound p B 1 1) using 1
  norm_num [centre]

theorem err_mem : Contains err (1 / 10^9) := by
  convert! ratB_sound p B 1 (10^9) using 1
  norm_num

theorem centre_near (i j : I) : |centre i j - referenceGram i j| ≤ 1/10^9 := by
  have h := Labels.allPairs_sound centres_ok i j
  simp only [centreCheck, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
  have he := fsub_sound (centre_mem i j) (ref_mem i j)
  exact (abs_lt.mpr
    ⟨neg_lt_iff_pos_add.mpr ((posB_sound (fadd_sound err_mem he) h.1.1.1).trans_eq (add_comm _ _)),
      sub_pos.mp (posB_sound (fsub_sound err_mem he) h.1.1.2)⟩).le

theorem centre_sym (i j : I) : centre i j = centre j i := by
  have h := Labels.allPairs_sound centres_ok i j
  simp only [centreCheck, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
  rw [centre, centre, Nat.eq_of_beq_eq_true h.1.2]

theorem centre_self (i : I) : centre i i = 1 := by
  have h := Labels.allPairs_sound centres_ok i i
  simp only [centreCheck, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
  norm_num [centre, Nat.eq_of_beq_eq_true (h.2.resolve_left (not_not.mpr rfl))]

theorem covered {i j : I} (hne : i ≠ j) {x : ℝ}
    (hmin : -1 ≤ x) (hmax : x ≤ 0.734) (hn : |x - referenceGram i j| ≤ 0.179999) :
    x ∈ Set.Icc (lo i j) (hi i j) := by
  have h := Labels.allPairs_sound cover_ok i j
  simp only [coverCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hne, false_or, Nat.ble_eq] at h
  have he := abs_le.mp (centre_near i j)
  rcases h with ⟨hl, hu⟩
  have hc := abs_le.mp hn
  unfold centre at he
  constructor
  · rcases hl with hl | hl
    · simpa only [lo, Nat.eq_of_beq_eq_true hl, Nat.cast_zero, zero_div, zero_sub] using hmin
    · have hl' : ((atPair lower i j:ℝ) + 179999001) * 2^40 ≤ (atPair centres i j : ℝ) * 10^9 := by
        exact_mod_cast hl
      unfold lo
      linarith only [hl', he.2, hc.1]
  · rcases hu with hu | hu
    · have hu' : (1734000000:ℝ) ≤ atPair upper i j := by exact_mod_cast hu
      unfold hi
      linarith only [hu', hmax]
    · have hu' : (atPair centres i j:ℝ) * 10^9 + 179999001 * 2^40 ≤ (atPair upper i j : ℝ) * 2^40 := by
        exact_mod_cast hu
      unfold hi
      linarith only [hu', he.1, hc.2]

end T17.Inner

