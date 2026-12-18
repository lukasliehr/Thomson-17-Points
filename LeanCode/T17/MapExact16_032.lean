import T17.MapSection16_032
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_32_0 : leaf16_32_0.compact = true := by decide +kernel
theorem rootleaf16_32_0 : leaf16_32_0.inRoots := high_row leaf16_32_0 high32 32 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_32_1 : leaf16_32_1.compact = true := by decide +kernel
theorem rootleaf16_32_1 : leaf16_32_1.inRoots := high_row leaf16_32_1 high32 32 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_32_2 : leaf16_32_2.compact = true := by decide +kernel
theorem rootleaf16_32_2 : leaf16_32_2.inRoots := high_row leaf16_32_2 high32 32 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_32_3 : leaf16_32_3.compact = true := by decide +kernel
theorem rootleaf16_32_3 : leaf16_32_3.inRoots := high_row leaf16_32_3 high32 32 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_32_4 : leaf16_32_4.compact = true := by decide +kernel
theorem rootleaf16_32_4 : leaf16_32_4.inRoots := high_row leaf16_32_4 high32 32 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_32_5 : leaf16_32_5.compact = true := by decide +kernel
theorem rootleaf16_32_5 : leaf16_32_5.inRoots := high_row leaf16_32_5 high32 32 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_32_6 : leaf16_32_6.compact = true := by decide +kernel
theorem rootleaf16_32_6 : leaf16_32_6.inRoots := high_row leaf16_32_6 high32 32 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_32_7 : leaf16_32_7.compact = true := by decide +kernel
theorem rootleaf16_32_7 : leaf16_32_7.inRoots := high_row leaf16_32_7 high32 32 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_32_8 : leaf16_32_8.compact = true := by decide +kernel
theorem rootleaf16_32_8 : leaf16_32_8.inRoots := high_row leaf16_32_8 high32 32 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_32_9 : leaf16_32_9.compact = true := by decide +kernel
theorem rootleaf16_32_9 : leaf16_32_9.inRoots := high_row leaf16_32_9 high32 32 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_32_10 : leaf16_32_10.compact = true := by decide +kernel
theorem rootleaf16_32_10 : leaf16_32_10.inRoots := high_row leaf16_32_10 high32 32 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_32_11 : leaf16_32_11.compact = true := by decide +kernel
theorem rootleaf16_32_11 : leaf16_32_11.inRoots := high_row leaf16_32_11 high32 32 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_32_12 : leaf16_32_12.compact = true := by decide +kernel
theorem rootleaf16_32_12 : leaf16_32_12.inRoots := high_row leaf16_32_12 high32 32 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_32_13 : leaf16_32_13.compact = true := by decide +kernel
theorem rootleaf16_32_13 : leaf16_32_13.inRoots := high_row leaf16_32_13 high32 32 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_32_14 : leaf16_32_14.compact = true := by decide +kernel
theorem rootleaf16_32_14 : leaf16_32_14.inRoots := high_row leaf16_32_14 high32 32 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_32_15 : leaf16_32_15.compact = true := by decide +kernel
theorem rootleaf16_32_15 : leaf16_32_15.inRoots := high_row leaf16_32_15 high32 32 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_32 : tier16_32.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_32_0,coverleaf16_32_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_32_2,coverleaf16_32_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_32_4,coverleaf16_32_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_32_6,coverleaf16_32_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_32_8,coverleaf16_32_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_32_10,coverleaf16_32_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_32_12,coverleaf16_32_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_32_14,coverleaf16_32_15⟩)⟩)⟩)⟩)
theorem rooted16_32 : tier16_32.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_32_0 rootleaf16_32_1) (Bank.branchRoots rootleaf16_32_2 rootleaf16_32_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_32_4 rootleaf16_32_5) (Bank.branchRoots rootleaf16_32_6 rootleaf16_32_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_32_8 rootleaf16_32_9) (Bank.branchRoots rootleaf16_32_10 rootleaf16_32_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_32_12 rootleaf16_32_13) (Bank.branchRoots rootleaf16_32_14 rootleaf16_32_15))))
end T17.Maps.Layers
