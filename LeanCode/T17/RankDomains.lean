import T17.RankCounting
import T17.Degrees

/-!
# Gram ranges for the histogram tables
The only analytic inputs other than admissibility are the product cap
and the gap for a pair without a common neighbor. The lower bound from
all common contacts uses the Cauchy inequality on their sum.
-/

noncomputable section
namespace T17.Rank
open Finset Labels
open scoped RealInnerProductSpace

def contactGraph (Y : Config) (q : ℕ) : Prop :=
  ∀ i j, i ≠ j → ((33:ℝ)/100 ≤ ⟪Y i,Y j⟫ ↔ edge q i j = true)

def shortGap (Y : Config) : Prop :=
  ∀ i j, i ≠ j → (Counts.neighbors Y i ∩ Counts.neighbors Y j).card = 0 →
    ⟪Y i,Y j⟫ ≤ -(14/100) ∨ 55/100 ≤ ⟪Y i,Y j⟫

def commonLimit (Y : Config) : Prop :=
  ∀ i j, j ∈ Counts.neighbors Y i →
    (Counts.neighbors Y i ∩ Counts.neighbors Y j).card ≤ 2

variable {Y : Config} {q : ℕ} {i j : Label}

theorem contactGraph.iff (h : contactGraph Y q) (i j : Label) :
    j ∈ Counts.neighbors Y i ↔ edge q i j = true :=
  if e : i = j then by simp [e, Counts.mem_neighbors, edge_diag]
  else by simpa [Counts.mem_neighbors, Ne.symm e, gram, show (0.33 : ℝ) = 33/100 by norm_num]
    using! h i j e

theorem contactGraph.degree (h : contactGraph Y q) (i : Label) :
    degree q i = Counts.degree Y i :=
  calc
    _ = ∑ j, if j ∈ Counts.neighbors Y i then 1 else (0 : ℕ) := by
      rw [degree_eq]
      exact sum_congr rfl fun j _ => by simp only [h.iff]; cases edge q i j <;> rfl
    _ = _ := by simp [Counts.degree]

theorem contactGraph.common (h : contactGraph Y q) (i j : Label) :
    common q i j = (Counts.neighbors Y i ∩ Counts.neighbors Y j).card :=
  calc
    _ = ∑ k, if k ∈ Counts.neighbors Y i ∩ Counts.neighbors Y j then 1 else (0 : ℕ) := by
      rw [common_eq]
      exact sum_congr rfl fun k _ => by simp only [mem_inter, h.iff]; cases edge q i k <;> cases edge q j k <;> decide
    _ = _ := by rw [sum_boole, Nat.cast_id]; exact congrArg card (by ext k; simp)

theorem contactGraph.counts (h : contactGraph Y q) (hd : Counts.Degrees Y) (ha : commonLimit Y) :
    ValidCounts q :=
  ⟨fun i => by rw [h.degree]; exact ⟨hd.lower i,hd.upper i⟩,
   fun i j _ e => (h.common i j).trans_le (ha i j ((h.iff i j).mpr e))⟩

theorem gram_lower (hy : admissible Y) (i j : Label) : -1 ≤ ⟪Y i,Y j⟫ :=
  have hn := norm_add_sq_real (Y i) (Y j)
  by
    rw [hy.2,hy.2] at hn
    linarith only [hn, sq_nonneg ‖Y i + Y j‖]

theorem aggregate (hy : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (W : Finset Label) :
    ‖∑ k ∈ W, Y k‖^2 ≤ W.card * ((266 + 734 * W.card) / 1000 : ℝ) :=
  have hrow (k : Label) (hk : k ∈ W) :
      ∑ l ∈ W, ⟪Y k,Y l⟫ ≤ (266 + 734 * W.card) / 1000 :=
    calc
      _ ≤ ∑ l ∈ W, ((734 : ℝ)/1000 + if l = k then 266/1000 else 0) :=
        sum_le_sum fun l _ =>
          if e : l = k then by norm_num [e, hy.2] else
            by simpa only [if_neg e, add_zero, show (0.734 : ℝ) = 734/1000 by norm_num]
               using! hc k l (Ne.symm e)
      _ = _ := by simp [sum_add_distrib, hk]; ring
  calc
    _ = ∑ k ∈ W, ∑ l ∈ W, ⟪Y k,Y l⟫ := by rw [← real_inner_self_eq_norm_sq, sum_inner]; simp only [inner_sum]
    _ ≤ _ := by simpa only [sum_const, nsmul_eq_mul] using! sum_le_sum hrow

private theorem cancel_count (n t : ℝ) (hn : 0 ≤ n) (ht : -1 ≤ t)
    (h : (n*(66/100))^2 ≤ (1+2*t+1)*(n*((266+734*n)/1000))) :
    217800*n - 1000*(266+734*n) ≤ 1000*t*(266+734*n) :=
  hn.eq_or_lt.elim
    (fun e => by rw [← e]; linarith)
    (fun e => le_of_mul_le_mul_left (by linarith only [h]) e)

theorem cauchy (hy : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (i j : Label) :
    let n := ((Counts.neighbors Y i ∩ Counts.neighbors Y j).card : ℝ)
    217800*n - 1000*(266+734*n) ≤ 1000*⟪Y i,Y j⟫*(266+734*n) :=
  let W := Counts.neighbors Y i ∩ Counts.neighbors Y j
  have hl : W.card * (66/100 : ℝ) ≤ ⟪Y i + Y j, ∑ k ∈ W, Y k⟫ :=
    calc
      _ = ∑ _ ∈ W, (66/100:ℝ) := by simp
      _ ≤ _ := by
        rw [inner_sum]
        exact sum_le_sum fun k hk =>
          let h₁ : 0.33 ≤ ⟪Y i,Y k⟫ := (Counts.mem_neighbors.mp (mem_inter.mp hk).1).2
          let h₂ : 0.33 ≤ ⟪Y j,Y k⟫ := (Counts.mem_neighbors.mp (mem_inter.mp hk).2).2
          by rw [inner_add_left]; linarith only [h₁,h₂]
  have h1 := pow_le_pow_left₀ (show 0 ≤ W.card * (66/100 : ℝ) by positivity) hl 2
  have h2 := h1.trans ((inner_sq_le _ _).trans
    (mul_le_mul_of_nonneg_left (aggregate hy hc W) (sq_nonneg _)))
  cancel_count _ _ (Nat.cast_nonneg _) (gram_lower hy i j)
    (by simpa only [norm_add_sq_real, hy.2, one_pow] using! h2)


theorem legal_pair (hy : admissible Y) (hr : contactGraph Y q)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hg : shortGap Y) (hv : ValidCounts q) (hij : i < j) :
    Poly.domain (pairType q i j) (G Y i j) :=
  let v := pairType q i j
  let ⟨_,_,he,_,hn⟩ := hv.decode hij
  have h1 : (v % 7 : ℕ) = (Counts.neighbors Y i ∩ Counts.neighbors Y j).card :=
    hn.trans (hr.common i j)
  have h2 := hr i j hij.ne
  have h3 : ⟪Y i,Y j⟫ ≤ 0.734 := hc i j hij.ne
  have h4 := hg i j hij.ne
  have h5 := cauchy hy hc i j
  have h6 : 0 < (266 + 734 * ((v % 7 : ℕ) : ℝ)) := by positivity
  have bound : (Poly.denom v : ℝ) = 266 + 734 * ((v % 7 : ℕ) : ℝ) := by
    simp only [Poly.denom, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  have h7 : (v < 35) ↔ edge q i j = false := by
    change v / 35 = (edge q i j).toNat at he
    cases hh : edge q i j <;> simp [hh] at he ⊢ <;> omega
  by
    change Poly.domain v _
    rw [Poly.domain, gram_apply, Poly.left, Poly.right, bound]
    by_cases he' : v < 35
    · have hf := h7.mp he'
      have hlt : ⟪Y i,Y j⟫ < 33/100 := lt_of_not_ge fun h => Bool.false_ne_true (hf.symm.trans (h2.mp h))
      have h1' : 217800 * ((v % 7 : ℕ) : ℝ) - 1000*(266+734*((v % 7 : ℕ) : ℝ)) ≤
          1000 * ⟪Y i,Y j⟫ * (266+734*((v % 7 : ℕ) : ℝ)) := by simpa only [h1] using! h5
      have hup : 1000 * ⟪Y i,Y j⟫ ≤ ((if v % 7 = 0 then -140 else 330 : ℤ) : ℝ) :=
        if hz : v % 7 = 0 then
          let hgap := h4 (h1.symm.trans hz)
          by norm_num [hz]; rcases hgap with hgap | hgap <;> linarith
        else by norm_num [hz]; linarith
      simpa only [if_pos he', Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, bound]
        using! (And.intro h1' hup)
    · have ht := h2.mpr (Bool.eq_true_of_not_eq_false fun h => he' (h7.mpr h))
      have hlo : ((if v % 7 = 0 then 550 else 330 : ℤ) : ℝ) ≤ 1000 * ⟪Y i,Y j⟫ :=
        if hz : v % 7 = 0 then
          let hgap := h4 (h1.symm.trans hz)
          by norm_num [hz]; rcases hgap with hgap | hgap <;> linarith
        else by norm_num [hz]; linarith
      simpa only [if_neg he', Int.cast_mul, Int.cast_ofNat, bound] using!
        And.intro (mul_le_mul_of_nonneg_right hlo h6.le)
          (show 1000 * ⟪Y i,Y j⟫ ≤ 734 by linarith only [h3])


theorem legal_of_gap (hy : admissible Y) (hr : contactGraph Y q)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hg : shortGap Y) (hv : ValidCounts q) :
    Shares.legal Y (pairType q) :=
  fun _ _ hij =>
    let ⟨h1,h2,_⟩ := hv.decode hij
    ⟨h1, h2, legal_pair hy hr hc hg hv hij⟩

end T17.Rank

