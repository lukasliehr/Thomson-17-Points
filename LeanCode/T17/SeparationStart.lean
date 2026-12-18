import T17.SeparationSmall
import T17.SeparationH9
import T17.SeparationH10
import T17.SeparationH11
import T17.SeparationH16
import T17.SeparationInitial

/-! The initial exclusion in C03, including the degree-16 Legendre minorant. -/
noncomputable section
namespace T17
namespace Separation

theorem initial_formula (t : ℝ) :
    initialH t - mean =
      (5965584858267/10000000000000) * p1 t +
      (3695120386871/10000000000000) * p2 t +
      (506979206879/2500000000000) * p3 t +
      (217379364259/2500000000000) * p4 t +
      (292532589837/10000000000000) * p5 t +
      (28945845819/5000000000000) * p9 t +
      (31934711407/10000000000000) * p10 t +
      (29044326813/10000000000000) * p11 t +
      (2571531203/10000000000000) * p16 t := by
  unfold initialH mean p1 p2 p3 p4 p5 p9 p10 p11 p16
  ring

theorem initial_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => initialH (gram Y i j) - mean) :=
  ((((((((((p1_psd hy).scale (by norm_num : (0:ℝ) ≤ (5965584858267/10000000000000))).add
    ((p2_psd hy).scale (by norm_num : (0:ℝ) ≤ (3695120386871/10000000000000)))).add
    ((p3_psd hy).scale (by norm_num : (0:ℝ) ≤ (506979206879/2500000000000)))).add
    ((p4_psd hy).scale (by norm_num : (0:ℝ) ≤ (217379364259/2500000000000)))).add
    ((p5_psd hy).scale (by norm_num : (0:ℝ) ≤ (292532589837/10000000000000)))).add
    ((p9_psd hy).scale (by norm_num : (0:ℝ) ≤ (28945845819/5000000000000)))).add
    ((p10_psd hy).scale (by norm_num : (0:ℝ) ≤ (31934711407/10000000000000)))).add
    ((p11_psd hy).scale (by norm_num : (0:ℝ) ≤ (29044326813/10000000000000)))).add
    ((p16_psd hy).scale (by norm_num : (0:ℝ) ≤ (2571531203/10000000000000)))).congr
    (fun i j => initial_formula (gram Y i j))

end Separation

theorem C03_initial {Y : Config} (hy : admissible Y) (hu : energy Y ≤ 106.05040484) :
    ∀ i j, i ≠ j → gram Y i j < 0.82 :=
  Separation.initial_bound hy (Separation.initial_psd hy) hu

end T17
