import T17.LabelsMarkedForm

/-! The remaining C08 tests now involve only the three scalar products
of a triple, and, in a marked term, one component whose square is fixed.
The configuration and the assignment of labels have disappeared. -/
namespace T17.Anchors.Local
open T17.Inner T17.Labels T17.Labels.Many Separation Real
open scoped RealInnerProductSpace
noncomputable section

/-- Every marked point in a zero-common band is a noncontact to at
least one of the anchors. The sign of its normal component is unrestricted. -/
def TestZero : Prop :=
  ∀ b, ∀ hb : b ∈ bands, ∀ t r s z : ℝ,
    atHundred b.1 ≤ t → t ≤ atHundred b.2 → region t r s →
    (r ≤ 33/100 ∨ s ≤ 33/100) → (√(1-t^2)*z)^2 = Δ t r s →
    0 ≤ (atHundred b.2 - t) * M₀ (data (endpoints_mem b hb).1) t r s z +
        (t - atHundred b.1) * M₀ (data (endpoints_mem b hb).2) t r s z

/-- Only the unique common contact may be forced to the positive side. -/
def TestOne : Prop :=
  ∀ t r s z : ℝ, ∀ h : Bool, 25/100 ≤ t → t ≤ 295/1000 → region t r s →
    (if h then 33/100 ≤ r ∧ 33/100 ≤ s ∧ 0 ≤ z else r ≤ 33/100 ∨ s ≤ 33/100) →
    (√(1-t^2)*z)^2 = Δ t r s → 0 ≤ M₁ (data oneAt) t r s z h

variable {Y : Config} {s : Nat}

theorem zero (h : TestZero) (ha : admissible Y) (hs : stationary Y)
    (hu : energy Y ≤ U) : ZeroMarkedCheck Y ha :=
  fun i j hij _ hb hl hh k hk hf =>
    have hik := Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hjk := Ne.symm (Finset.mem_erase.mp hk).1
    have ht := band_pos hb hl hh
    have hsq := projected_square (ha.2 i) (ha.2 j) (ha.2 k) (ε := 1) (one_pow _) ht
    have h0 := h _ hb _ _ _ _ hl hh (region_of_config ha hs hu hij hik hjk) hf hsq
    by simpa only [zero_eq ha _ hij hik hjk ht] using h0

theorem one (h : TestOne) (ha : admissible Y) (hs : stationary Y)
    (hu : energy Y ≤ U) : OneMarkedCheck Y ha :=
  fun i j c hij _ hl hh hp hq k hk hf =>
    have hik := Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hjk := Ne.symm (Finset.mem_erase.mp hk).1
    have ht : 0 < 1-gram Y i j ^ 2 := radius_pos
      ((by norm_num : (-1:ℝ) < 25/100).trans_le hl)
      (hh.trans_lt (by norm_num : (295:ℝ)/1000 < 1))
    let n := oriented (Y i) (Y j) (chooseSign (Y i) (Y j) (Y c))
    have hsq := projected_square (ha.2 i) (ha.2 j) (ha.2 k) (sign_sq (Y i) (Y j) (Y c)) ht
    have he : (if decide (k=c) then 33/100 ≤ gram Y i k ∧ 33/100 ≤ gram Y j k ∧ 0 ≤ ⟪n,Y k⟫
      else gram Y i k ≤ 33/100 ∨ gram Y j k ≤ 33/100) :=
      if e : k=c then by
        simpa only [e,decide_eq_true_eq,if_true] using
          (show 33/100 ≤ gram Y i c ∧ 33/100 ≤ gram Y j c ∧ 0 ≤ ⟪n,Y c⟫ from
            ⟨hp,hq,normal_positive _ _ _⟩)
      else by simpa [e] using hf.resolve_left e
    have h0 := h _ _ _ _ _ hl hh (region_of_config ha hs hu hij hik hjk) he hsq
    (h0.trans_eq (one_eq ha hij hik hjk ht c).symm)

theorem upper {A : Drawing.Atlas} (ha : admissible Y) (hs : stationary Y)
    (hy : realizes Y s) (hu : energy Y ≤ U) (hp : Gap.Prices)
    (h : Test) (hz : TestZero) (ho : TestOne)
    (hA : A.Regular) (hr : reads A s) (horder : angularOrder A Y) :
    Pilot.Upper Y s :=
  upper_of_tests ha hs hy hu hp (ordinary_check h ha hs hu) (zero hz ha hs hu)
    (one ho ha hs hu) hA hr horder

end
end T17.Anchors.Local

