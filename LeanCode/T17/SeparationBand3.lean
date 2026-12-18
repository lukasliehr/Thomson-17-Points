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

namespace Band3
def minor (x : ℝ) := ((226273777265151/320000000000000)*x^0 + (452380589365041/1280000000000000)*x^1 + (83412401136807/320000000000000)*x^2 + (11867356727167/64000000000000)*x^3 + (1835229026729/16000000000000)*x^4 + (181646593081443/640000000000000)*x^5 + (11256095897739/16000000000000)*x^6 + (24605996960259/64000000000000)*x^7 + (-9087182311779/12800000000000)*x^8 + (-168067810518179/256000000000000)*x^9 + (19184051547089/64000000000000)*x^10 + (26252346692481/80000000000000)*x^11)

def params : PParams := ⟨25, 60, 60, 357, 9, 0, 0⟩
def data : ℕ := 20219166106969189358361205857478983383289630765432644420130267982206816995150103582092180122309894191957068019896053306271291793199918565603074707316383998755418930133972890945307296942440217051391934474899437794373445138980931246420073217957419430174079806562944534078107100732869825352134149185048740496455631726966746479080297639947308491076494111950467907453907664014458166252012319779954418602036423316022414333800477121932497112259086937182007683221667756209950720
def cuts : List ℕ := [128, 192, 224, 228, 229, 230, 232, 240, 256, 320, 352, 368, 384, 400, 416, 448, 464, 472, 480, 488, 492, 496, 512]
theorem valid : checkPoly params data 0 cuts = true := by decide +kernel
theorem bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ pEvalG params data x :=
  (checkPoly_sound params data 0 cuts valid x
    (by simpa [params] using h0)
    (h1.trans (by norm_num [params, show lastCut 0 cuts = 512 by rfl]))).1

theorem coef0 : coefZG params data 0 = 5000000000000 := by decide +kernel
theorem coef1 : coefZG params data 1 = -22545725399175 := by decide +kernel
theorem coef2 : coefZG params data 2 = 0 := by decide +kernel
theorem coef3 : coefZG params data 3 = 104807062990022 := by decide +kernel
theorem coef4 : coefZG params data 4 = 0 := by decide +kernel
theorem coef5 : coefZG params data 5 = -439773803710674 := by decide +kernel
theorem coef6 : coefZG params data 6 = 0 := by decide +kernel
theorem coef7 : coefZG params data 7 = 2097670075678440 := by decide +kernel
theorem coef8 : coefZG params data 8 = 0 := by decide +kernel
theorem coef9 : coefZG params data 9 = -10298400928448570 := by decide +kernel
theorem coef10 : coefZG params data 10 = 0 := by decide +kernel
theorem coef11 : coefZG params data 11 = 37518690729029832 := by decide +kernel
theorem coef12 : coefZG params data 12 = 0 := by decide +kernel
theorem coef13 : coefZG params data 13 = -91471549802116176 := by decide +kernel
theorem coef14 : coefZG params data 14 = 0 := by decide +kernel
theorem coef15 : coefZG params data 15 = 147624282445823040 := by decide +kernel
theorem coef16 : coefZG params data 16 = 0 := by decide +kernel
theorem coef17 : coefZG params data 17 = -156200143912067970 := by decide +kernel
theorem coef18 : coefZG params data 18 = 0 := by decide +kernel
theorem coef19 : coefZG params data 19 = 104394145384840740 := by decide +kernel
theorem coef20 : coefZG params data 20 = 0 := by decide +kernel
theorem coef21 : coefZG params data 21 = -40032752390547488 := by decide +kernel
theorem coef22 : coefZG params data 22 = 0 := by decide +kernel
theorem coef23 : coefZG params data 23 = 6720600753275136 := by decide +kernel
theorem coef24 : coefZG params data 24 = 0 := by decide +kernel
theorem coef25 : coefZG params data 25 = 0 := by decide +kernel

theorem identity (x : ℝ) : pEvalG params data x =
    5000000000000 * (1 - (2 * x) * (minor (1 - (2 * x)^2 / 2) + 0)) := by
  simp only [pEvalG, show params.n = 25 by rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    coef0, coef1, coef2, coef3, coef4, coef5, coef6, coef7, coef8, coef9, coef10, coef11, coef12, coef13, coef14, coef15, coef16, coef17, coef18, coef19, coef20, coef21, coef22, coef23, coef24, coef25]
  norm_num [minor]
  ring


theorem formula (t : ℝ) : minor t = (4329014865939/5000000000000) +
      (611151791613/1000000000000)*p1 t +
      (3922876815339/10000000000000)*p2 t +
      (2241246348091/10000000000000)*p3 t +
      (1078075724537/10000000000000)*p4 t +
      (8082912183/200000000000)*p5 t +
      (16464446043/2000000000000)*p6 t +
      (21370570547/10000000000000)*p9 t +
      (415338101/250000000000)*p10 t +
      (297716539/312500000000)*p11 t := by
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

end Band3
end T17.Separation
