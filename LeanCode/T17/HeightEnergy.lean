import T17.Height

/-! Counting the pentagonal pairs without expanding 136 real radical expressions. -/
open scoped BigOperators Classical RealInnerProductSpace
open Real
noncomputable section
namespace T17

private def layer (i : Fin 17) : ℕ :=
  if i.val < 2 then i.val else if i.val < 7 then 2 else if i.val < 12 then 3 else 4

private def pairCode (ij : Fin 17 × Fin 17) : ℕ × ℕ × ℕ :=
  let (i,j) := ij
  let k := (angleK i + 10 - angleK j) % 10
  (layer i, layer j, if i.val < 2 then 0 else min k (10-k))

private def pairs17 : List (Fin 17 × Fin 17) :=
  ((List.finRange 17).product (List.finRange 17)).filter (fun ij => ij.1 < ij.2)

/-- Each triple records the two layers and the unsigned angle in units of π/5. -/
private def census : List (ℕ × ℕ × ℕ) :=
    ((((List.replicate 1 (0, 1, 0) ++
      List.replicate 5 (0, 2, 0)) ++
      (List.replicate 5 (0, 3, 0) ++
      (List.replicate 5 (0, 4, 0) ++
      List.replicate 5 (1, 2, 0)))) ++
      ((List.replicate 5 (1, 3, 0) ++
      (List.replicate 5 (1, 4, 0) ++
      List.replicate 5 (2, 2, 2))) ++
      (List.replicate 5 (2, 2, 4) ++
      (List.replicate 5 (2, 3, 0) ++
      List.replicate 10 (2, 3, 2))))) ++
      (((List.replicate 10 (2, 3, 4) ++
      List.replicate 10 (2, 4, 1)) ++
      (List.replicate 10 (2, 4, 3) ++
      (List.replicate 5 (2, 4, 5) ++
      List.replicate 5 (3, 3, 2)))) ++
      ((List.replicate 5 (3, 3, 4) ++
      (List.replicate 10 (3, 4, 1) ++
      List.replicate 10 (3, 4, 3))) ++
      (List.replicate 5 (3, 4, 5) ++
      (List.replicate 5 (4, 4, 2) ++
      List.replicate 5 (4, 4, 4))))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem census_eq : (pairs17.map pairCode).Perm census := by
  decide +kernel


private def layerZ (h : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -1
  | 2 => h
  | 3 => -h
  | _ => 0

private def layerR (h : ℝ) : ℕ → ℝ
  | 0 | 1 => 0
  | 2 | 3 => √(1 - h^2)
  | _ => 1

private def gramCode (h : ℝ) (code : ℕ × ℕ × ℕ) : ℝ :=
  layerZ h code.1 * layerZ h code.2.1 +
  layerR h code.1 * layerR h code.2.1 * pcos code.2.2

private theorem layerZ_eq (h : ℝ) (i : Fin 17) : layerZ h (layer i) = heightZ h i := by
  fin_cases i <;> rfl

private theorem layerR_eq (h : ℝ) (i : Fin 17) : layerR h (layer i) = heightR h i := by
  fin_cases i <;> rfl

private theorem pcos_min {k : ℕ} (hk : k < 10) : pcos (min k (10-k)) = pcos k := by
  interval_cases k <;> rfl

private theorem gramCode_eq {h : ℝ} (hh : h ∈ Set.Ioo (0:ℝ) 1) (i j : Fin 17) :
    gramCode h (pairCode (i,j)) = ⟪X h i, X h j⟫ := by
  simp only [inner_X hh, gramCode, pairCode, layerZ_eq, layerR_eq]
  by_cases h2 : i.val < 2 <;> simp [h2, pcos_min (Nat.mod_lt _ (by decide : 0 < 10)),
    heightR]

private theorem pairs17_nodup : pairs17.Nodup :=
  List.Nodup.filter _ ((List.nodup_finRange 17).product (List.nodup_finRange 17))

private theorem pairs17_set : pairs17.toFinset =
    Finset.univ.filter (fun ij : Fin 17 × Fin 17 => ij.1 < ij.2) := by
  ext ⟨i,j⟩
  simp [pairs17]

private theorem pair_sum (g : ℕ × ℕ × ℕ → ℝ) :
    (census.map g).sum = ∑ i : Fin 17, ∑ j : Fin 17, if i < j then g (pairCode (i,j)) else 0 := by
  rw [← (census_eq.map g).sum_eq, List.map_map, ← List.sum_toFinset _ pairs17_nodup,
    pairs17_set, Finset.sum_filter, Fintype.sum_prod_type]
  rfl

private theorem coul_X {h : ℝ} (hh : h ∈ Set.Ioo (0:ℝ) 1) (i j : Fin 17) :
    coul (gramCode h (pairCode (i,j))) = ‖X h i - X h j‖⁻¹ := by
  rw [gramCode_eq hh, coul, ← Real.sqrt_sq (norm_nonneg (X h i - X h j)), norm_sub_sq_real,
    X_norm hh, X_norm hh]
  ring_nf

private theorem sum_append_map (g : ℕ × ℕ × ℕ → ℝ)
    (xs ys : List (ℕ × ℕ × ℕ)) :
    ((xs ++ ys).map g).sum = (xs.map g).sum + (ys.map g).sum := by
  rw [List.map_append, List.sum_append]

private theorem sum_replicate_map (g : ℕ × ℕ × ℕ → ℝ) (n : ℕ) (t : ℕ × ℕ × ℕ) :
    ((List.replicate n t).map g).sum = n * g t := by
  rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]

set_option maxHeartbeats 800000
private theorem census_sum (g : ℕ × ℕ × ℕ → ℝ) :
    (census.map g).sum =
      ((((1 * g (0, 1, 0) +
      5 * g (0, 2, 0)) +
      (5 * g (0, 3, 0) +
      (5 * g (0, 4, 0) +
      5 * g (1, 2, 0)))) +
      ((5 * g (1, 3, 0) +
      (5 * g (1, 4, 0) +
      5 * g (2, 2, 2))) +
      (5 * g (2, 2, 4) +
      (5 * g (2, 3, 0) +
      10 * g (2, 3, 2))))) +
      (((10 * g (2, 3, 4) +
      10 * g (2, 4, 1)) +
      (10 * g (2, 4, 3) +
      (5 * g (2, 4, 5) +
      5 * g (3, 3, 2)))) +
      ((5 * g (3, 3, 4) +
      (10 * g (3, 4, 1) +
      10 * g (3, 4, 3))) +
      (5 * g (3, 4, 5) +
      (5 * g (4, 4, 2) +
      5 * g (4, 4, 4)))))) := by
  simp only [census, sum_append_map, sum_replicate_map, Nat.cast_ofNat, Nat.cast_one]

private theorem coul_neg_one : coul (-1) = 1/2 := by
  norm_num [coul]
  rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2), one_div]

private theorem census_energy {h : ℝ} (hh : h ∈ Set.Ioo (0:ℝ) 1) :
    (census.map (coul ∘ gramCode h)).sum =
      ringEnergy (h^2) h (Real.sqrt (1-h^2)) := by
  rw [census_sum]
  simp [gramCode, layerZ, layerR, pcos, ringEnergy, coul_neg_one,
    Real.mul_self_sqrt (by nlinarith [hh.1,hh.2] : 0 ≤ 1 - h^2)]
  ring_nf


theorem F_eq_ringEnergy {h : ℝ} (hh : h ∈ Set.Ioo (0:ℝ) 1) :
    F h = ringEnergy (h^2) h (Real.sqrt (1-h^2)) := by
  rw [← census_energy hh, pair_sum, F, energy]
  simp only [Function.comp_apply, coul_X hh]

end T17
