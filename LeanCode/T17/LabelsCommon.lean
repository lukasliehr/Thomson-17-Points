import T17.LabelsDomains

namespace T17.Labels
open scoped RealInnerProductSpace
noncomputable section

variable {Y : Config} {s : Nat} {i j u v : Vertex}

def capped (Y : Config) : Prop :=
  ∀ i j, i ≠ j → ip Y i j ≤ 734 / 1000

theorem endpoints_ne (h : augmented s i j = true) : i ≠ j :=
  fun he => by simp [augmented,he,no_loop] at h

theorem contact_floor (hy : realizes Y s) (h : augmented s i j = true) :
    33 / 100 ≤ ip Y i j :=
  (hy i j (endpoints_ne h)).mpr h

theorem noncontact_ceiling (hy : realizes Y s) (hne : i ≠ j)
    (h : augmented s i j = false) : ip Y i j < 33 / 100 :=
  lt_of_not_ge fun h0 => Bool.false_ne_true (h.symm.trans ((hy i j hne).mp h0))

theorem common_floor (hy : realizes Y s) (h : u ∈ Links.common s i j) :
    33 / 100 ≤ ip Y i u ∧ 33 / 100 ≤ ip Y j u :=
  let h1 := List.mem_filter.mp h
  ⟨contact_floor hy (List.mem_filter.mp h1.1).2,contact_floor hy h1.2⟩

theorem one_common (ha : admissible Y) (hy : realizes Y s) (h : u ∈ Links.common s i j) :
    -7822 / 10000 ≤ ip Y i j :=
  one_neighbor (ha.2 _) (ha.2 _) (ha.2 _) (common_floor hy h).1 (common_floor hy h).2

theorem two_common (ha : admissible Y) (hy : realizes Y s) (hc : capped Y)
    (hu : u ∈ Links.common s i j) (hv : v ∈ Links.common s i j) (hne : u ≠ v) :
    -1082 / 1445 ≤ ip Y i j :=
  two_neighbors (ha.2 _) (ha.2 _) (ha.2 _) (ha.2 _) (hc _ _ hne)
    (common_floor hy hu).1 (common_floor hy hu).2 (common_floor hy hv).1 (common_floor hy hv).2

def pairCap (s : Nat) (u v : Vertex) : ℝ :=
  if u = v then 1 else if augmented s u v then 734 / 1000 else 33 / 100

def denominator (s : Nat) (W : Finset Vertex) := ∑ u ∈ W, ∑ v ∈ W, pairCap s u v

theorem pair_le (ha : admissible Y) (hy : realizes Y s) (hc : capped Y)
    (u v : Vertex) : ip Y u v ≤ pairCap s u v :=
  if he : u = v then by simp only [ip, he, real_inner_self_eq_norm_sq, ha.2, one_pow,
    pairCap, if_true, le_refl]
  else if hg : augmented s u v = true then by
    simpa only [pairCap, he, if_false, hg, if_true] using hc u v he
  else by
    simpa [pairCap, he, hg] using (noncontact_ceiling hy he (Bool.eq_false_iff.mpr hg)).le

theorem pair_pos (s : Nat) (u v : Vertex) : 0 < pairCap s u v :=
  if he : u = v then by simp [pairCap, he]
  else if hg : augmented s u v = true then by norm_num [pairCap, he, hg]
  else by norm_num [pairCap, he, hg]

theorem denominator_pos (s : Nat) {W : Finset Vertex} (h : W.Nonempty) :
    0 < denominator s W :=
  Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => pair_pos s i j) h) h

/-- Equation (7.1). The denominator is the ordered sum with unit diagonal,
hence each off-diagonal pair has exactly two contributions. -/
theorem common_cauchy (ha : admissible Y) (hy : realizes Y s) (hc : capped Y)
    (W : Finset Vertex) (hne : W.Nonempty) (hw : ∀ u ∈ W, u ∈ Links.common s i j) :
    (W.card * (66 / 100 : ℝ)) ^ 2 / (2 * denominator s W) - 1 ≤ ip Y i j :=
  let Z := fun k => Y (order.symm k)
  have hl : 0 ≤ W.card * (66 / 100 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (by norm_num)
  have h1 : W.card * (66 / 100 : ℝ) ≤ ⟪Z i + Z j, ∑ u ∈ W, Z u⟫ :=
    have hsum : (∑ _ ∈ W, (66 / 100 : ℝ)) ≤ ∑ u ∈ W, ⟪Z i + Z j, Z u⟫ :=
      Finset.sum_le_sum fun u hu =>
        have h := common_floor hy (hw u hu)
        have hh : 33 / 100 ≤ ⟪Z i,Z u⟫ ∧ 33 / 100 ≤ ⟪Z j,Z u⟫ := h
        by linarith only [hh.1, hh.2, show ⟪Z i+Z j,Z u⟫ = ⟪Z i,Z u⟫ + ⟪Z j,Z u⟫
          from inner_add_left _ _ _]
    by simpa only [Finset.sum_const, nsmul_eq_mul, inner_sum] using hsum
  have h2 : ‖∑ u ∈ W, Z u‖ ^ 2 ≤ denominator s W :=
    have hsum : (∑ u ∈ W, ∑ v ∈ W, ⟪Z u,Z v⟫) ≤ denominator s W :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => pair_le ha hy hc u v
    by simpa only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum] using (Finset.sum_comm.ge.trans hsum)
  cs_bound (ha.2 _) (ha.2 _) hl (denominator_pos _ hne) h1 h2

end
end T17.Labels

