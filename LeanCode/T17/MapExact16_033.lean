import T17.MapSection16_033
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_33_0 : leaf16_33_0.compact = true := by decide +kernel
theorem rootleaf16_33_0 : leaf16_33_0.inRoots := high_row leaf16_33_0 high33 33 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_33_1 : leaf16_33_1.compact = true := by decide +kernel
theorem rootleaf16_33_1 : leaf16_33_1.inRoots := high_row leaf16_33_1 high33 33 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_33_2 : leaf16_33_2.compact = true := by decide +kernel
theorem rootleaf16_33_2 : leaf16_33_2.inRoots := high_row leaf16_33_2 high33 33 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_33_3 : leaf16_33_3.compact = true := by decide +kernel
theorem rootleaf16_33_3 : leaf16_33_3.inRoots := high_row leaf16_33_3 high33 33 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_33_4 : leaf16_33_4.compact = true := by decide +kernel
theorem rootleaf16_33_4 : leaf16_33_4.inRoots := high_row leaf16_33_4 high33 33 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_33_5 : leaf16_33_5.compact = true := by decide +kernel
theorem rootleaf16_33_5 : leaf16_33_5.inRoots := high_row leaf16_33_5 high33 33 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_33_6 : leaf16_33_6.compact = true := by decide +kernel
theorem rootleaf16_33_6 : leaf16_33_6.inRoots := high_row leaf16_33_6 high33 33 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_33_7 : leaf16_33_7.compact = true := by decide +kernel
theorem rootleaf16_33_7 : leaf16_33_7.inRoots := high_row leaf16_33_7 high33 33 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_33_8 : leaf16_33_8.compact = true := by decide +kernel
theorem rootleaf16_33_8 : leaf16_33_8.inRoots := high_row leaf16_33_8 high33 33 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_33_9 : leaf16_33_9.compact = true := by decide +kernel
theorem rootleaf16_33_9 : leaf16_33_9.inRoots := high_row leaf16_33_9 high33 33 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_33_10 : leaf16_33_10.compact = true := by decide +kernel
theorem rootleaf16_33_10 : leaf16_33_10.inRoots := high_row leaf16_33_10 high33 33 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_33_11 : leaf16_33_11.compact = true := by decide +kernel
theorem rootleaf16_33_11 : leaf16_33_11.inRoots := high_row leaf16_33_11 high33 33 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_33_12 : leaf16_33_12.compact = true := by decide +kernel
theorem rootleaf16_33_12 : leaf16_33_12.inRoots := high_row leaf16_33_12 high33 33 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_33_13 : leaf16_33_13.compact = true := by decide +kernel
theorem rootleaf16_33_13 : leaf16_33_13.inRoots := high_row leaf16_33_13 high33 33 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_33_14 : leaf16_33_14.compact = true := by decide +kernel
theorem rootleaf16_33_14 : leaf16_33_14.inRoots := high_row leaf16_33_14 high33 33 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_33_15 : leaf16_33_15.compact = true := by decide +kernel
theorem rootleaf16_33_15 : leaf16_33_15.inRoots := high_row leaf16_33_15 high33 33 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_33 : tier16_33.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_33_0,coverleaf16_33_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_33_2,coverleaf16_33_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_33_4,coverleaf16_33_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_33_6,coverleaf16_33_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_33_8,coverleaf16_33_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_33_10,coverleaf16_33_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_33_12,coverleaf16_33_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_33_14,coverleaf16_33_15⟩)⟩)⟩)⟩)
theorem rooted16_33 : tier16_33.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_33_0 rootleaf16_33_1) (Bank.branchRoots rootleaf16_33_2 rootleaf16_33_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_33_4 rootleaf16_33_5) (Bank.branchRoots rootleaf16_33_6 rootleaf16_33_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_33_8 rootleaf16_33_9) (Bank.branchRoots rootleaf16_33_10 rootleaf16_33_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_33_12 rootleaf16_33_13) (Bank.branchRoots rootleaf16_33_14 rootleaf16_33_15))))
end T17.Maps.Layers
