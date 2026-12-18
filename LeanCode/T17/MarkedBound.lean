import T17.MarkedFit
import T17.MarkedPolarAll
import T17.MarkedDomain

/-! Recover the exact marked slack for all feasible Gram points, including
the shared endpoints of adjacent approximation domains. -/
noncomputable section
namespace T17.Anchors.MarkCode
open Real T17.Anchors.Local T17.Anchors.PlainProof T17.Labels.Many

variable {n : Fin 11} {i : Case} {j k : Band} {t r s : ℝ}

theorem Geom.r_mem (h : Geom i j k t r s) : r ∈ Set.Icc (left j) (right j) :=
  ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) (by norm_num)).trans h.hr.1,
   h.hr.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_right _ _)) (by norm_num))⟩

theorem Geom.s_mem (h : Geom i j k t r s) : s ∈ Set.Icc (left k) (right k) :=
  ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) (by norm_num)).trans h.hs.1,h.hs.2⟩

theorem Geom.t_mem (h : Geom i j k t r s) : t ∈ Set.Icc (left (anchor i)) (right (anchor i)) :=
  have hl : (endpoint (anchor i).castSucc : ℝ) ≤ lowT i * (10:ℝ)^7 := by
    exact_mod_cast (charts i).2.2.2.2.2.1
  have hh : (highT i : ℝ) * 10^7 ≤ endpoint (anchor i).succ := by
    exact_mod_cast (charts i).2.2.2.2.2.2.1
  ⟨(show (endpoint (anchor i).castSucc:ℝ)/10^10 ≤ lowT i / (1000:ℝ) by
    linarith only [hl]).trans h.ht.1,h.ht.2.trans
      (show (highT i : ℝ)/1000 ≤ (endpoint (anchor i).succ:ℝ)/10^10 by linarith only [hh])⟩

theorem Geom.toOn (h : Geom i j k t r s) (a : (row n).lo ≤ lowT i) (b : highT i ≤ (row n).hi) :
    On n (anchor i) j k t r s :=
  ⟨h.t_mem,h.r_mem,h.s_mem,
    (Int.cast_le.mpr a).trans (by linarith only [h.ht.1]),
    (show 1000*t ≤ (highT i:ℝ) by linarith only [h.ht.2]).trans (Int.cast_le.mpr b)⟩

theorem Geom.front (h : Geom i j k t r s) : On (firstID i) (anchor i) j k t r s :=
  h.toOn (charts i).1 (charts i).2.1

theorem Geom.back (h : Geom i j k t r s) : On (nextID i) (anchor i) j k t r s :=
  h.toOn (charts i).2.2.2.1 (charts i).2.2.2.2.1

theorem Geom.det_cap (h : Geom i j k t r s) : Δ t r s ≤ 1 :=
  have ht : t^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (unit_bound h.t_mem) 2
  show 1-t^2-r^2-s^2+2*t*r*s ≤ 1 by
    linarith only [sq_nonneg (r-t*s),sq_nonneg t,mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg s)]

theorem On.weaken {l : Band} (h : On n l j k t r s) :
    fitP n l j k t r s ≤ exactP (endpointWitness n) t r s :=
  (le_add_of_nonneg_right (show 0 ≤ 2*eps by norm_num [eps])).trans (h.even (polar_all _))

theorem On.error {l : Band} (h : On n l j k t r s) {z : ℝ} (hz : |z| ≤ 1) :
    fitP n l j k t r s + z * fitQ n j k t r s ≤
      exactP (endpointWitness n) t r s + z * exactQ (endpointWitness n) t r s :=
  have hh := (abs_le.mp (abs_times hz h.odd)).2
  by linarith only [hh,h.even (polar_all _)]

end T17.Anchors.MarkCode
