import T17.ScreenDomainTable

/-! Raw C10 product domains for every graph satisfying the pair-count controls. -/
noncomputable section
namespace T17.Screen5

variable {Y : Config} {q : ℕ} {i j : Fin 17}

structure Hypotheses (Y : Config) (q : ℕ) : Prop where
  adm : admissible Y
  stat : stationary Y
  energy_bound : energy Y ≤ U
  cap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734
  graph : Rank.contactGraph Y q
  valid : Rank.ValidCounts q
  gap : Rank.shortGap Y
  boxes : Anchors.Local.BoxTests
  geometry : OneGeometry Y

namespace Hypotheses

theorem zero (h : Hypotheses Y q) (hij : i ≠ j) (hn : Rank.common q i j = 0) :
    gram Y i j < -23/100 ∨ 56/100 < gram Y i j :=
  zero_limits h.adm h.stat h.energy_bound h.gap h.boxes hij ((h.graph.common i j).symm.trans hn)

theorem edge_bounds (h : Hypotheses Y q) (hij : i ≠ j) (e : Labels.edge q i j = true) :
    (lower true (Rank.common q i j) : ℝ) ≤ 1000*gram Y i j * scale (Rank.common q i j) ∧
    1000*gram Y i j ≤ 734 :=
  have hlo : 33/100 ≤ gram Y i j := (h.graph i j hij).mpr e
  have key : ((if Rank.common q i j = 0 then 560 else 330 : ℤ) : ℝ) ≤ 1000*gram Y i j :=
    if hn : Rank.common q i j = 0 then
      have h1 := (h.zero hij hn).resolve_left (fun hh => by linarith only [hh,hlo])
      have h2 : (560:ℝ) ≤ 1000*gram Y i j := by linarith only [h1]
      by simpa only [if_pos hn,Int.cast_ofNat] using h2
    else
      have h2 : (330:ℝ) ≤ 1000*gram Y i j := by linarith only [hlo]
      by simpa only [if_neg hn,Int.cast_ofNat] using h2
  ⟨by simpa only [lower,if_true,Int.cast_mul] using
      (mul_le_mul_of_nonneg_right key (scale_pos (Rank.common q i j)).le),
    by linarith only [h.cap _ _ hij]⟩

theorem nonedge_lower (h : Hypotheses Y q) (i j : Fin 17) :
    (lower false (Rank.common q i j) : ℝ) ≤ 1000*gram Y i j * scale (Rank.common q i j) := by
  simpa only [lower,Bool.false_eq_true,if_false,Int.cast_sub,Int.cast_mul,
    Int.cast_ofNat,Int.cast_natCast,scale_val,gram,h.graph.common] using Rank.cauchy h.adm h.cap i j

theorem nonedge_upper (h : Hypotheses Y q) (strong : Bool)
    (hij : i ≠ j) (e : Labels.edge q i j = false) :
    1000 * gram Y i j ≤ (upper strong false (Rank.common q i j) : ℝ) :=
  have hn : j ∉ Counts.neighbors Y i := fun m =>
    Bool.false_ne_true (e.symm.trans ((h.graph.iff i j).mp m))
  have hu : gram Y i j < 33/100 :=
    lt_of_not_ge fun w => Bool.false_ne_true (e.symm.trans ((h.graph _ _ hij).mp w))
  if h₀ : Rank.common q i j = 0 then
    have h₁ := (h.zero hij h₀).resolve_right (fun v => by linarith only [v,hu])
    have h₂ : 1000 * gram Y i j ≤ -230 := by linarith only [h₁]
    by simpa [upper,h₀] using h₂
  else if h₁ : Rank.common q i j = 1 then
    have he : (joint Y i j).card = 1 := (h.graph.common _ _).symm.trans h₁
    let ⟨c,hc⟩ := Finset.card_eq_one.mp he
    if hs : strong = true then
      have h₂ := one_limit h.adm h.stat h.energy_bound h.boxes h.geometry hij hn hc
      have h₃ : 1000 * gram Y i j ≤ 250 := by linarith only [h₂]
      by simpa [upper,h₁,hs] using h₃
    else
      have h₂ := (h.geometry i j c hij hn hc).1
      have h₃ : 1000 * gram Y i j ≤ 295 := by linarith only [h₂]
      by simpa [upper,h₁,hs] using h₃
  else
    have h₂ : 1000 * gram Y i j ≤ 330 := by linarith only [hu]
    by simpa [upper,h₀,h₁] using h₂

theorem domain (h : Hypotheses Y q) (strong : Bool) : InDomain strong q Y :=
  fun i j hij =>
    have hn := Nat.lt_succ_of_le ((Rank.common_le q i j).trans (h.valid.deg i).2)
    have low : (lower (Labels.edge q i j) (Rank.common q i j) : ℝ) ≤
        1000 * gram Y i j * scale (Rank.common q i j) :=
      if e : Labels.edge q i j = true then by simpa only [e] using (h.edge_bounds hij.ne e).1
      else by simpa only [Bool.eq_false_iff.mpr e] using h.nonedge_lower i j
    have high : 1000*gram Y i j ≤ (upper strong (Labels.edge q i j) (Rank.common q i j) : ℝ) :=
      if e : Labels.edge q i j = true then by
        simpa only [e,upper,if_true,Int.cast_ofNat] using (h.edge_bounds hij.ne e).2
      else by
        simpa only [Bool.eq_false_iff.mpr e] using h.nonedge_upper strong hij.ne (Bool.eq_false_iff.mpr e)
    interval_selection_sound hn (h.valid.adj _ _ hij) low high

end Hypotheses

theorem domain_of_contacts (strong : Bool) (ha : admissible Y) (hs : stationary Y)
    (hu : energy Y ≤ U) (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hr : Rank.contactGraph Y q) (hv : Rank.ValidCounts q)
    (hg : Rank.shortGap Y) (hb : Anchors.Local.BoxTests) (ho : OneGeometry Y) :
    InDomain strong q Y :=
  Hypotheses.domain ⟨ha,hs,hu,hc,hr,hv,hg,hb,ho⟩ strong

end T17.Screen5
#print axioms T17.Screen5.domain_of_contacts
