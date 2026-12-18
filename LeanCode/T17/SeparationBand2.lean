import CAP.UniPos.PolySound
import T17.SeparationInitial
import T17.SeparationSmall
import T17.SeparationH9
import T17.SeparationH10
import T17.SeparationH11
open scoped RealInnerProductSpace
noncomputable section
namespace T17.Separation

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

open CAP.UniPos

namespace Band2
def minor (x : ℝ) := ((452547742628941/640000000000000)*x^0 + (904820686412429/2560000000000000)*x^1 + (167065327082397/640000000000000)*x^2 + (95448533548319/512000000000000)*x^3 + (7092277322207/64000000000000)*x^4 + (348841505265561/1280000000000000)*x^5 + (230858844368691/320000000000000)*x^6 + (110281149375111/256000000000000)*x^7 + (-95061547976967/128000000000000)*x^8 + (-376452306467523/512000000000000)*x^9 + (200685490173597/640000000000000)*x^10 + (940665429936687/2560000000000000)*x^11)

def params : PParams := ⟨25, 60, 60, 357, 9, 0, 0⟩
def data : ℕ := 20219166106969189358361205857478983383310865178491363201962476589221631992922079093142460445520468251246380719594481249705944377532803520127406195858797748437187269808745532225541947487270750219169681092893292650702343231787736588699650114847127148305234275033979215967632350392300916644543198429856332147540131790537451032305009816794997815629203447634367143434857978855422084299994484448472632150682690414330569899230137883535786500137813487066476094585226070358315008
def cuts : List ℕ := [128, 192, 224, 228, 229, 230, 232, 240, 256, 320, 352, 360, 368, 384, 400, 416, 448, 456, 464, 480, 488, 492, 496, 512]
theorem valid : checkPoly params data 0 cuts = true := by decide +kernel
theorem bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ pEvalG params data x :=
  (checkPoly_sound params data 0 cuts valid x
    (by simpa [params] using h0)
    (h1.trans (by norm_num [params, show lastCut 0 cuts = 512 by rfl]))).1

theorem coef0 : coefZG params data 0 = 5000000000000 := by decide +kernel
theorem coef1 : coefZG params data 1 = -22466745640131 := by decide +kernel
theorem coef2 : coefZG params data 2 = 0 := by decide +kernel
theorem coef3 : coefZG params data 3 = 104075731135580 := by decide +kernel
theorem coef4 : coefZG params data 4 = 0 := by decide +kernel
theorem coef5 : coefZG params data 5 = -445393336151892 := by decide +kernel
theorem coef6 : coefZG params data 6 = 0 := by decide +kernel
theorem coef7 : coefZG params data 7 = 2221393228037580 := by decide +kernel
theorem coef8 : coefZG params data 8 = 0 := by decide +kernel
theorem coef9 : coefZG params data 9 = -11176115820856910 := by decide +kernel
theorem coef10 : coefZG params data 10 = 0 := by decide +kernel
theorem coef11 : coefZG params data 11 = 41022808103249280 := by decide +kernel
theorem coef12 : coefZG params data 12 = 0 := by decide +kernel
theorem coef13 : coefZG params data 13 = -100346339001079248 := by decide +kernel
theorem coef14 : coefZG params data 14 = 0 := by decide +kernel
theorem coef15 : coefZG params data 15 = 162440087907857760 := by decide +kernel
theorem coef16 : coefZG params data 16 = 0 := by decide +kernel
theorem coef17 : coefZG params data 17 = -172491599420222940 := by decide +kernel
theorem coef18 : coefZG params data 18 = 0 := by decide +kernel
theorem coef19 : coefZG params data 19 = 115763513442248100 := by decide +kernel
theorem coef20 : coefZG params data 20 = 0 := by decide +kernel
theorem coef21 : coefZG params data 21 = -44600246759991780 := by decide +kernel
theorem coef22 : coefZG params data 22 = 0 := by decide +kernel
theorem coef23 : coefZG params data 23 = 7525323439493496 := by decide +kernel
theorem coef24 : coefZG params data 24 = 0 := by decide +kernel
theorem coef25 : coefZG params data 25 = 0 := by decide +kernel

theorem identity (x : ℝ) : pEvalG params data x =
    5000000000000 * (1 - (2 * x) * (minor (1 - (2 * x)^2 / 2) + 0)) := by
  simp only [pEvalG, show params.n = 25 by rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    coef0, coef1, coef2, coef3, coef4, coef5, coef6, coef7, coef8, coef9, coef10, coef11, coef12, coef13, coef14, coef15, coef16, coef17, coef18, coef19, coef20, coef21, coef22, coef23, coef24, coef25]
  norm_num [minor]
  ring


theorem formula (t : ℝ) : minor t = (2163330366507/2500000000000) +
      (6099647289941/10000000000000)*p1 t +
      (3904624536147/10000000000000)*p2 t +
      (1112115596011/5000000000000)*p3 t +
      (530797120819/5000000000000)*p4 t +
      (4941189847/125000000000)*p5 t +
      (76069031713/10000000000000)*p6 t +
      (23915508937/10000000000000)*p9 t +
      (4344876273/2500000000000)*p10 t +
      (10667680853/10000000000000)*p11 t := by
  unfold minor p1 p2 p3 p4 p5 p6 p9 p10 p11
  ring

theorem proven {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (2 * x) * (minor (1 - (2 * x)^2 / 2) + 0) ≤ 1 :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_right ((identity x) ▸ bound h0 h1)
    (by norm_num : (0:ℝ) < 5000000000000))

theorem valid_minorant {Y : Config} (hy : admissible Y) {i j : Fin 17} (hij : i ≠ j) :
    minor (gram Y i j) ≤ ‖Y i - Y j‖⁻¹ := by
  have h := proven (x := ‖Y i - Y j‖ / 2) (by positivity)
    (by linarith [norm_sub_le (Y i) (Y j), hy.2 i, hy.2 j])
  rw [show 2*(‖Y i - Y j‖/2) = ‖Y i - Y j‖ by ring, add_zero, ← gram_chord hy, mul_comm] at h
  simpa only [one_div] using
    (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne hij)))).mpr h

end Band2
end T17.Separation
