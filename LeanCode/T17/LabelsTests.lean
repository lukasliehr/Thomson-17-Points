import T17.LabelsFeatures
import T17.LabelsGap

/-! Exact C08 inequalities left for the polynomial replay.
Their statements contain no accounts, bounds on the total energy,
global optimality assertions or topological assumptions. -/
namespace T17.Anchors
open T17.Inner Separation T17.Labels
open scoped RealInnerProductSpace
noncomputable section

structure Inputs (Y : Config) (i j : I) (p : ℤ) where
  w : Witness
  member : w ∈ witnesses
  atPosition : w.endpoint = p
  normal : V
  aux : I → I → ℂ
  ordinaryOK : Nonneg Y w (anchored member Y i j normal aux)

variable {Y : Config} {i j c : I} {p : ℤ} {s : Nat}

def Inputs.noCommonValue (a : Inputs Y i j p) :=
  marked Y a.w (anchored a.member Y i j a.normal a.aux) i j (usual a.w Y i j)

def Inputs.oneCommonValue (a : Inputs Y i j p) (c : I) :=
  marked Y a.w (anchored a.member Y i j a.normal a.aux) i j (extra a.w Y i j c a.normal)

def NoCommonTest (Y : Config) (s : Nat) : Prop :=
  ∀ i j, i ≠ j → Links.common s i j = [] → ∀ b ∈ bands,
    atHundred b.1 ≤ ip Y i j → ip Y i j ≤ atHundred b.2 →
    ∃ l : Inputs Y (order.symm i) (order.symm j) b.1,
    ∃ r : Inputs Y (order.symm i) (order.symm j) b.2,
    ∀ k ∈ others (order.symm i) (order.symm j),
      0 ≤ (atHundred b.2 - ip Y i j) * l.noCommonValue k +
        (ip Y i j - atHundred b.1) * r.noCommonValue k

def OneCommonTest (Y : Config) (s : Nat) : Prop :=
  ∀ i j c, i ≠ j → augmented s i j = false → Links.common s i j = [c] →
    25/100 ≤ ip Y i j → ip Y i j ≤ 295/1000 →
    ip Y i j + 1.172 < ip Y i c + ip Y j c →
    ∃ a : Inputs Y (order.symm i) (order.symm j) 25,
      ⟪a.normal, Y (order.symm i)⟫ = 0 ∧ ⟪a.normal, Y (order.symm j)⟫ = 0 ∧
      ∀ k ∈ others (order.symm i) (order.symm j), 0 ≤ a.oneCommonValue (order.symm c) k

def Inputs.noCommonAccount (a : Inputs Y i j p)
    (ha : admissible Y) (hs : stationary Y) (hij : i ≠ j) : Account Y i j a.w :=
  assemble ha hs hij a.ordinaryOK (d := usual a.w Y i j) (base_zero ha hs hij _).le

def Inputs.oneCommonAccount (a : Inputs Y i j p)
    (ha : admissible Y) (hs : stationary Y) (hij : i ≠ j) (hc : c ∈ others i j)
    (hi : ⟪a.normal, Y i⟫ = 0) (hj : ⟪a.normal, Y j⟫ = 0)
    (hg : gram Y i j + 1.172 < gram Y i c + gram Y j c) : Account Y i j a.w :=
  assemble ha hs hij a.ordinaryOK (d := extra a.w Y i j c a.normal)
    (one_nonpos ha hs hij hc hi hj _ _ _ (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hg)

theorem zero_checked (ha : admissible Y) (hs : stationary Y)
    (ht : NoCommonTest Y s) : zeroChecks Y s :=
  fun i j hij he b hb hl hu =>
    (ht i j hij he b hb hl hu).elim fun l ⟨r,hm⟩ =>
      have h := order.symm.injective.ne hij
      ⟨⟨l.w,r.w,l.member,r.member,l.atPosition,r.atPosition,
        l.noCommonAccount ha hs h,r.noCommonAccount ha hs h,hm⟩⟩

theorem one_checked (ha : admissible Y) (hs : stationary Y)
    (ht : OneCommonTest Y s) : oneChecks Y s :=
  fun i j c hij he hc hl hu hg =>
    (ht i j c hij he hc hl hu hg).elim fun a ⟨hi,hj,hm⟩ =>
      have h := order.symm.injective.ne hij
      have h0 : c ∈ Links.common s i j := hc.symm ▸ List.mem_cons_self ..
      have h1 := List.mem_filter.mp h0
      have h2 := List.mem_filter.mp h1.1
      have h3 : order.symm c ∈ others (order.symm i) (order.symm j) :=
        Finset.mem_erase.mpr ⟨order.symm.injective.ne (endpoints_ne h1.2).symm,
          Finset.mem_erase.mpr ⟨order.symm.injective.ne (endpoints_ne h2.2).symm,
            Finset.mem_univ _⟩⟩
      ⟨⟨a.w,a.member,a.atPosition,a.oneCommonAccount ha hs h h3 hi hj hg,hm⟩⟩

theorem upper {A : Drawing.Atlas} (had : admissible Y) (hs : stationary Y)
    (hy : realizes Y s) (hc : capped Y) (hu : energy Y ≤ U)
    (hp : Gap.Prices) (hz : NoCommonTest Y s) (ho : OneCommonTest Y s)
    (ha : A.Regular) (hr : reads A s) (horder : angularOrder A Y) :
    Pilot.Upper Y s :=
  Gap.upper had hs hy hc hu hp (zero_checked had hs hz) (one_checked had hs ho) ha hr horder

end
end T17.Anchors

