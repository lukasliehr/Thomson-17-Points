import T17.MarkedEven

/-! Both signs for an unmarked third point, and the oriented sign for the
unique common contact. -/
noncomputable section
namespace T17.Anchors.MarkCode
open Real T17.Anchors.Local T17.Anchors.PlainProof T17.Labels.Many T17.Separation

variable {i : Case} {j k : Band} {t r s x y z : ℝ}

theorem raw_marked (h : Bool) (g : Box z x y) (hl : 25/100 ≤ pairT z)
    (hh : pairT z ≤ 295/1000)
    (hx : if h then 33/100 ≤ pairT x ∧ 33/100 ≤ pairT y else pairT x ≤ 33/100) :
    ∃ i, small i = false ∧ unique i = h ∧ firstID i = 10 ∧
      Domain i (pairT z) (pairT x) (pairT y) :=
  have hr := (chord_raw g.2.1).2.2.2
  have hs := (chord_raw g.2.2.1).2.2.2
  have hl' : 250/1000 ≤ pairT z := (show (250:ℝ)/1000 ≤ 25/100 by norm_num).trans hl
  if e : h = true then
    have h₁ := (if_pos e).mp hx
    have t₀ : ((leftR 9 : ℤ):ℝ)/10^10 = 33/100 := by norm_num [leftR,unique]
    have t₁ : rightR 9 = top := rfl
    ⟨9,rfl,e.symm,rfl, by simpa only [show lowT 9 = 250 by decide,Int.cast_ofNat] using hl',
      by simpa only [show highT 9 = 295 by decide,Int.cast_ofNat] using hh,
      t₀.trans_le h₁.1,t₁.symm ▸ hr.2,t₀.trans_le h₁.2,hs.2,g.2.2.2⟩
  else
    have h₁ := (if_neg e).mp hx
    have t₀ : ((leftR 8 : ℤ):ℝ)/10^10 = -1 := by norm_num [leftR,unique]
    have t₁ : ((rightR 8 : ℤ):ℝ)/10^10 = 33/100 := by norm_num [rightR,unique]
    ⟨8,rfl,(Bool.eq_false_iff.mpr e).symm,rfl,
      by simpa only [show lowT 8 = 250 by decide,Int.cast_ofNat] using hl',
      by simpa only [show highT 8 = 295 by decide,Int.cast_ofNat] using hh,
      t₀.trans_le hr.1,h₁.trans_eq t₁.symm,t₀.trans_le hs.1,hs.2,g.2.2.2⟩

theorem at_sign (all : AllSigns) (h : Geom i j k t r s) (hi : small i = false)
    {v : ℝ} (he : v^2 = Δ t r s) (hz : unique i = true → 0 ≤ v) :
    let w := endpointWitness (firstID i)
    0 ≤ exactP w t r s + pay w (unique i) t r s + v * exactQ w t r s :=
  have h₁ := both_sound (comparison all h hi) he hz
  have hv : |v| ≤ 1 := by simpa using Real.abs_le_sqrt (he.le.trans h.det_cap)
  have h₂ := h.front.error hv
  by
    unfold markedValue at h₁
    linarith only [h₁,h₂]

theorem valid_marked (all : AllSigns) (g : Box z x y)
    (hi : small i = false) (ht : firstID i = 10)
    (h : Geom i j k (pairT z) (pairT x) (pairT y))
    {v : ℝ} (he : v^2 = Δ (pairT z) (pairT x) (pairT y))
    (hz : unique i = true → 0 ≤ v) :
    0 ≤ numeratorOne x y z (unique i) + v * oddPartOne x y z :=
  have hv := at_sign all h hi he hz
  have hc : 0 ≤ (x*y*z)^3 := pow_nonneg (mul_nonneg (mul_nonneg (chord_raw g.2.1).1.le
    (chord_raw g.2.2.1).1.le) (chord_raw g.1).1.le) _
  let ⟨a,b,c⟩ := remap g
  by
    rw [numeratorOne,oddPartOne,at25,← ht,a,b,c,
      exact_one _ _ (chord_raw g.1).2.1 (chord_raw g.2.1).2.1 (chord_raw g.2.2.1).2.1,
      exact_odd]
    exact (mul_nonneg hc hv).trans_eq (by ring)


theorem both_of_marked (all : AllSigns) (g : Box z x y)
    (hi : small i = false) (ht : firstID i = 10)
    (h : Geom i j k (pairT z) (pairT x) (pairT y)) :
    Both (numeratorOne x y z (unique i)) (oddPartOne x y z)
      (Δ (pairT z) (pairT x) (pairT y)) (unique i) :=
  have hd := h.hd
  have hi' := valid_marked all g hi ht h (sq_sqrt hd) (fun _ => sqrt_nonneg _)
  ⟨sign_of_nonneg hd (by simpa only [mul_comm _ (oddPartOne x y z)] using hi'),
   fun e =>
     have hh := valid_marked all g hi ht h ((neg_sq _).trans (sq_sqrt hd))
       (fun he => False.elim (Bool.false_ne_true (e.symm.trans he)))
     sign_of_nonneg hd (by simpa only [neg_mul,mul_neg,mul_comm _ (oddPartOne x y z)] using hh)⟩

theorem one_signed (all : AllSigns) :
    ∀ x y z, ∀ h : Bool, Box z x y →
    25/100 ≤ pairT z → pairT z ≤ 295/1000 →
    (if h then 33/100 ≤ pairT x ∧ 33/100 ≤ pairT y else pairT x ≤ 33/100) →
    Both (numeratorOne x y z h) (oddPartOne x y z)
      (Δ (pairT z) (pairT x) (pairT y)) h :=
  fun _ _ _ h g hl hh hx =>
    let ⟨_,hi,hu,hf,hd⟩ := raw_marked h g hl hh hx
    let ⟨_,_,hg⟩ := hd.cell
    hu ▸ both_of_marked all g hi hf hg

def PlainTests : Prop :=
  ∀ w ∈ witnesses, ∀ x y z, Box x y z → x ≤ y → y ≤ z → 0 ≤ plain w x y z

theorem complete (all : AllSigns) (plain : PlainTests) : Ordered :=
  ⟨plain,even_both (even_mark all),one_signed all⟩

end T17.Anchors.MarkCode

#print axioms T17.Anchors.MarkCode.complete
