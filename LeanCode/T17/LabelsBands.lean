import T17.LinksExterior
import T17.LabelsAnchorSum

/-! From the C03 gap and C08 anchored comparisons to the zero- and
one-neighbour pair domains of Section 7. -/
namespace T17.Anchors
open Labels Separation
noncomputable section

def bands : List (ℤ × ℤ) :=
  [(-23,-22),(-22,-21),(-21,-20),(-20,-19),(-19,-18),(-18,-17),(-17,-14),(55,56)]

def atHundred (a : ℤ) : ℝ := (a:ℝ) / 100

def covers (l r : ℤ) : Prop := ∀ t : ℝ, atHundred l ≤ t → t ≤ atHundred r →
  ∃ p ∈ bands, atHundred p.1 ≤ t ∧ t ≤ atHundred p.2

theorem covers_join {l m r : ℤ} (a : covers l m) (b : covers m r) : covers l r :=
  fun t ht hu => (le_total t (atHundred m)).elim (a t ht) (fun h => b t h hu)

theorem single_band {l m : ℤ} (h : (l,m) ∈ bands) : covers l m :=
  fun _ ht hu => ⟨(l,m),h,ht,hu⟩

theorem covered_negative : covers (-23) (-14) :=
  covers_join (m := -22) (single_band (by decide +kernel))
  (covers_join (m := -21) (single_band (by decide +kernel))
  (covers_join (m := -20) (single_band (by decide +kernel))
  (covers_join (m := -19) (single_band (by decide +kernel))
  (covers_join (m := -18) (single_band (by decide +kernel))
  (covers_join (m := -17) (single_band (by decide +kernel)) (single_band (by decide +kernel)))))))

theorem covered_positive : covers 55 56 := single_band (by decide +kernel)

theorem width {p : ℤ × ℤ} (hp : p ∈ bands) : atHundred p.1 < atHundred p.2 :=
  have h : ∀ q ∈ bands, q.1 < q.2 := by decide +kernel
  div_lt_div_of_pos_right (by exact_mod_cast h p hp) (by norm_num)

/-- The two accounts are independent. Only the pointwise marked inequality
is interpolated. The shared variable is the actual anchor product. -/
structure Blend (Y : Config) (i j : Vertex) (p : ℤ × ℤ) where
  left : Witness
  right : Witness
  hl : left ∈ witnesses
  hu : right ∈ witnesses
  hlAt : left.endpoint = p.1
  huAt : right.endpoint = p.2
  a : Account Y (order.symm i) (order.symm j) left
  b : Account Y (order.symm i) (order.symm j) right
  marked : ∀ k ∈ others (order.symm i) (order.symm j),
    0 ≤ (atHundred p.2-ip Y i j)*a.marked k + (ip Y i j-atHundred p.1)*b.marked k

structure One (Y : Config) (i j : Vertex) where
  w : Witness
  hw : w ∈ witnesses
  at25 : w.endpoint = 25
  a : Account Y (order.symm i) (order.symm j) w
  marked : ∀ k ∈ others (order.symm i) (order.symm j), 0 ≤ a.marked k

def zeroChecks (Y : Config) (s : Nat) : Prop :=
  ∀ i j, i ≠ j → Links.common s i j = [] → ∀ p ∈ bands,
    atHundred p.1 ≤ ip Y i j → ip Y i j ≤ atHundred p.2 → Nonempty (Blend Y i j p)

def oneChecks (Y : Config) (s : Nat) : Prop :=
  ∀ i j c, i ≠ j → augmented s i j = false → Links.common s i j = [c] →
    25 / 100 ≤ ip Y i j → ip Y i j ≤ 295 / 1000 →
    ip Y i j + 1.172 < ip Y i c + ip Y j c → Nonempty (One Y i j)

def separationGap (Y : Config) (s : Nat) : Prop :=
  ∀ i j, i ≠ j → Links.common s i j = [] →
    ip Y i j < atHundred (-14) ∨ atHundred 55 < ip Y i j

def oneGeometry (Y : Config) (s : Nat) : Prop :=
  ∀ i j c, i ≠ j → augmented s i j = false → Links.common s i j = [c] →
    ip Y i j < 295 / 1000 ∧
    (25 / 100 ≤ ip Y i j → ip Y i j + 1.172 < ip Y i c + ip Y j c)

variable {Y : Config} {s : Nat} {i j c : Vertex}

theorem exclude_band (hu : energy Y ≤ U) (hc : zeroChecks Y s)
    (hne : i ≠ j) (hz : Links.common s i j = []) {l r : ℤ}
    (hcov : covers l r) (hl : atHundred l ≤ ip Y i j) (hr : ip Y i j ≤ atHundred r) :
    False :=
  (hcov _ hl hr).elim fun p ⟨hp,h1,h2⟩ =>
    (hc i j hne hz p hp h1 h2).elim fun w =>
      (band_exclusion w.hl w.hu w.a w.b h1 h2 (width hp) w.marked).not_ge hu

theorem zero_limits (hu : energy Y ≤ U) (hg : separationGap Y s) (hc : zeroChecks Y s)
    (hne : i ≠ j) (hz : Links.common s i j = []) :
    ip Y i j < -23 / 100 ∨ 56 / 100 < ip Y i j :=
  (hg i j hne hz).imp
    (fun h => lt_of_not_ge fun hn => exclude_band hu hc hne hz covered_negative
      (by simpa [atHundred] using hn) h.le)
    (fun h => lt_of_not_ge fun hn => exclude_band hu hc hne hz covered_positive
      h.le (by simpa [atHundred] using hn))

theorem zero_nonedge (hu : energy Y ≤ U) (hy : realizes Y s) (hg : separationGap Y s)
    (hc : zeroChecks Y s) : noCommon Y s :=
  fun i j hne hn hz => ((zero_limits hu hg hc hne hz).resolve_right
    (fun h => (h.trans (noncontact_ceiling hy hne hn)).not_ge (by norm_num))).le

theorem zero_edge (hu : energy Y ≤ U) (hy : realizes Y s) (hg : separationGap Y s)
    (hc : zeroChecks Y s) (he : augmented s i j = true) (hz : Links.common s i j = []) :
    56 / 100 < ip Y i j :=
  (zero_limits hu hg hc (endpoints_ne he) hz).resolve_left
    (fun h => ((contact_floor hy he).trans_lt h).not_ge (by norm_num))

theorem one_nonedge (hu : energy Y ≤ U) (hg : oneGeometry Y s) (hc : oneChecks Y s)
    (hne : i ≠ j) (hn : augmented s i j = false) (hm : Links.common s i j = [c]) :
    ip Y i j < 25 / 100 :=
  have h := hg i j c hne hn hm
  lt_of_not_ge fun h1 =>
    (hc i j c hne hn hm h1 h.1.le (h.2 h1)).elim fun w =>
      (one_anchor_exclusion w.hw w.a w.marked).not_ge hu

end
end T17.Anchors

