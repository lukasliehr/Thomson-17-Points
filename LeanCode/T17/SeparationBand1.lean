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

namespace Band1
def minor (x : ℝ) := ((1810192539340679/2560000000000000)*x^0 + (905215135347721/2560000000000000)*x^1 + (672314035670751/2560000000000000)*x^2 + (96595673396177/512000000000000)*x^3 + (24033685650611/256000000000000)*x^4 + (308195598894057/1280000000000000)*x^5 + (1005395714870547/1280000000000000)*x^6 + (142212587860629/256000000000000)*x^7 + (-429226021747809/512000000000000)*x^8 + (-474684167001759/512000000000000)*x^9 + (906143823689819/2560000000000000)*x^10 + (1175831507430489/2560000000000000)*x^11)

def params : PParams := ⟨25, 59, 59, 356, 9, 0, 0⟩
def data : ℕ := 301289053365129074095167769680857700162419362456055982780403875573100634120535877474714629667458631719648119126185852096306123390632424223815944782623803147501552741913458946270961455591820634974358233337031701469218267494149202146499595681757111352535367813697474196272426580961704873605862484317938257883240976044221408965152798444080477529580071581258512061589002656890678220879740209250618102322726215060120074292414891114163906237033146729985280944142854144
def cuts : List ℕ := [128, 192, 224, 228, 229, 230, 232, 240, 256, 320, 352, 360, 368, 384, 400, 416, 448, 456, 460, 464, 480, 488, 492, 496, 512]
theorem valid : checkPoly params data 0 cuts = true := by decide +kernel
theorem bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ pEvalG params data x :=
  (checkPoly_sound params data 0 cuts valid x
    (by simpa [params] using h0)
    (h1.trans (by norm_num [params, show lastCut 0 cuts = 512 by rfl]))).1

theorem coef0 : coefZG params data 0 = 2500000000000 := by decide +kernel
theorem coef1 : coefZG params data 1 = -11177284819051 := by decide +kernel
theorem coef2 : coefZG params data 2 = 0 := by decide +kernel
theorem coef3 : coefZG params data 3 = 51669796425506 := by decide +kernel
theorem coef4 : coefZG params data 4 = 0 := by decide +kernel
theorem coef5 : coefZG params data 5 = -231766476719442 := by decide +kernel
theorem coef6 : coefZG params data 6 = 0 := by decide +kernel
theorem coef7 : coefZG params data 7 = 1262457710243940 := by decide +kernel
theorem coef8 : coefZG params data 8 = 0 := by decide +kernel
theorem coef9 : coefZG params data 9 = -6634157426464540 := by decide +kernel
theorem coef10 : coefZG params data 10 = 0 := by decide +kernel
theorem coef11 : coefZG params data 11 = 24680866995574524 := by decide +kernel
theorem coef12 : coefZG params data 12 = 0 := by decide +kernel
theorem coef13 : coefZG params data 13 = -60753879850287624 := by decide +kernel
theorem coef14 : coefZG params data 14 = 0 := by decide +kernel
theorem coef15 : coefZG params data 15 = 98892897810804240 := by decide +kernel
theorem coef16 : coefZG params data 16 = 0 := by decide +kernel
theorem coef17 : coefZG params data 17 = -105640876584127170 := by decide +kernel
theorem coef18 : coefZG params data 18 = 0 := by decide +kernel
theorem coef19 : coefZG params data 19 = 71358750310566290 := by decide +kernel
theorem coef20 : coefZG params data 20 = 0 := by decide +kernel
theorem coef21 : coefZG params data 21 = -27680580810850396 := by decide +kernel
theorem coef22 : coefZG params data 22 = 0 := by decide +kernel
theorem coef23 : coefZG params data 23 = 4703326029721956 := by decide +kernel
theorem coef24 : coefZG params data 24 = 0 := by decide +kernel
theorem coef25 : coefZG params data 25 = 0 := by decide +kernel

theorem identity (x : ℝ) : pEvalG params data x =
    2500000000000 * (1 - (2 * x) * (minor (1 - (2 * x)^2 / 2) + 0)) := by
  simp only [pEvalG, show params.n = 25 by rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    coef0, coef1, coef2, coef3, coef4, coef5, coef6, coef7, coef8, coef9, coef10, coef11, coef12, coef13, coef14, coef15, coef16, coef17, coef18, coef19, coef20, coef21, coef22, coef23, coef24, coef25]
  norm_num [minor]
  ring


theorem formula (t : ℝ) : minor t = (4323317027357/5000000000000) +
      (3041525219501/5000000000000)*p1 t +
      (242376626139/625000000000)*p2 t +
      (1099826106261/5000000000000)*p3 t +
      (207386837437/2000000000000)*p4 t +
      (382420419649/10000000000000)*p5 t +
      (2057884907/312500000000)*p6 t +
      (1452360911/500000000000)*p9 t +
      (19618173671/10000000000000)*p10 t +
      (13334597891/10000000000000)*p11 t := by
  unfold minor p1 p2 p3 p4 p5 p6 p9 p10 p11
  ring

theorem proven {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (2 * x) * (minor (1 - (2 * x)^2 / 2) + 0) ≤ 1 :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_right ((identity x) ▸ bound h0 h1)
    (by norm_num : (0:ℝ) < 2500000000000))

theorem valid_minorant {Y : Config} (hy : admissible Y) {i j : Fin 17} (hij : i ≠ j) :
    minor (gram Y i j) ≤ ‖Y i - Y j‖⁻¹ := by
  have h := proven (x := ‖Y i - Y j‖ / 2) (by positivity)
    (by linarith [norm_sub_le (Y i) (Y j), hy.2 i, hy.2 j])
  rw [show 2*(‖Y i - Y j‖/2) = ‖Y i - Y j‖ by ring, add_zero, ← gram_chord hy, mul_comm] at h
  simpa only [one_div] using
    (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne hij)))).mpr h

end Band1
end T17.Separation
