import T17.MarkedBound

/-! The four possible signed polynomial targets on a Gram box. -/
noncomputable section
namespace T17.Anchors.MarkCode
open Real T17.Anchors.Local T17.Anchors.PlainProof T17.Labels.Many

def lowB (d : ℝ) :=
  (d+(45/100)^2)*(d+(36/100)^2) + 2*(45/100)*d*(2*(36/100))
def lowA (d : ℝ) :=
  (d+(45/100)^2)*(2*(36/100)) + 2*(45/100)*(d+(36/100)^2)

def markedValue (i : Case) (j k : Band) (t r s : ℝ) :=
  fitP (firstID i) (anchor i) j k t r s +
    pay (endpointWitness (firstID i)) (unique i) t r s

def blend (i : Case) (j k : Band) (t r s : ℝ) :=
  ((highT i:ℝ)/1000-t) * fitP (firstID i) (anchor i) j k t r s +
    (t-(lowT i:ℝ)/1000) * fitP (nextID i) (anchor i) j k t r s

def test (i : Case) (j k : Band) (extra : Bool) (t r s : ℝ) :=
  let p := markedValue i j k t r s
  let q := fitQ (firstID i) j k t r s
  let d := Δ t r s
  if small i then blend i j k t r s else
    if unique i then (if extra then p*lowB d + q*d*lowA d else p+q)
    else if extra then p*p-q*q*d else p

def Passed (i : Case) (j k : Band) (extra : Bool) :=
  ∀ t r s, Geom i j k t r s → 0 ≤ test i j k extra t r s

def AllSigns : Prop :=
  ∀ i j k, okR i j → okS i k → ∀ e, (e = true → small i = false) → Passed i j k e

theorem positive_unique {p q d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (h : 0 ≤ p+q) (hl : 0 ≤ p*lowB d + q*d*lowA d) : Local.Sign p q d :=
  let e := ((first d).extend hd (by norm_num : (0:ℝ) < 36/100)).extend hd
    (by norm_num : (0:ℝ) < 45/100)
  have he : e.b = lowB d := by simp [e,Enclosure.extend,first,lowB]
  have he' : e.a = lowA d := by simp [e,Enclosure.extend,first,lowA]
  sign_of_nonneg hd (if hq : 0 ≤ q then
    have hm := mul_le_mul_of_nonneg_left (e.lo hd) hq
    have hl' : 0 ≤ p*e.b + q*d*e.a := by simpa only [he,he'] using hl
    nonneg_of_mul_nonneg_left (by linarith only [hm,hl']) e.pos
  else
    have hm := mul_le_mul_of_nonpos_left (Real.sqrt_le_one.mpr hd') (le_of_not_ge hq)
    by linarith only [hm,h])

theorem positive_either {p q d : ℝ} (h : 0 ≤ p) (hl : 0 ≤ p*p-q*q*d) :
    Both p q d false :=
  ⟨Or.inl ⟨h, Or.inr (by simpa only [sq] using sub_nonneg.mp hl)⟩,
    fun _ => Or.inl ⟨h, Or.inr (by simpa only [sq,neg_mul_neg] using sub_nonneg.mp hl)⟩⟩

variable {i : Case} {j k : Band} {t r s : ℝ}

theorem comparison (ha : AllSigns) (h : Geom i j k t r s) (hi : small i = false) :
    Both (markedValue i j k t r s) (fitQ (firstID i) j k t r s) (Δ t r s) (unique i) :=
  have h₁ := ha _ _ _ h.hx h.hy false (by simp) _ _ _ h
  have h₂ := ha _ _ _ h.hx h.hy true (fun _ => hi) _ _ _ h
  by
    simp only [test,hi,Bool.false_eq_true,if_false,if_true] at h₁ h₂
    cases hu : unique i <;> simp only [hu, Bool.false_eq_true, if_false, if_true] at h₁ h₂
    · exact positive_either h₁ h₂
    · exact ⟨positive_unique h.hd h.det_cap h₁ h₂, fun h => by contradiction⟩

end T17.Anchors.MarkCode
