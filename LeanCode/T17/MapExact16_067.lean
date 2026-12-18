import T17.MapSection16_067
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_67_0 : leaf16_67_0.compact = true := by decide +kernel
theorem rootleaf16_67_0 : leaf16_67_0.inRoots := high_row leaf16_67_0 high67 67 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_67_1 : leaf16_67_1.compact = true := by decide +kernel
theorem rootleaf16_67_1 : leaf16_67_1.inRoots := high_row leaf16_67_1 high67 67 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_67_2 : leaf16_67_2.compact = true := by decide +kernel
theorem rootleaf16_67_2 : leaf16_67_2.inRoots := high_row leaf16_67_2 high67 67 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_67_3 : leaf16_67_3.compact = true := by decide +kernel
theorem rootleaf16_67_3 : leaf16_67_3.inRoots := high_row leaf16_67_3 high67 67 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_67_4 : leaf16_67_4.compact = true := by decide +kernel
theorem rootleaf16_67_4 : leaf16_67_4.inRoots := high_row leaf16_67_4 high67 67 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_67_5 : leaf16_67_5.compact = true := by decide +kernel
theorem rootleaf16_67_5 : leaf16_67_5.inRoots := high_row leaf16_67_5 high67 67 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_67_6 : leaf16_67_6.compact = true := by decide +kernel
theorem rootleaf16_67_6 : leaf16_67_6.inRoots := high_row leaf16_67_6 high67 67 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_67_7 : leaf16_67_7.compact = true := by decide +kernel
theorem rootleaf16_67_7 : leaf16_67_7.inRoots := high_row leaf16_67_7 high67 67 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_67_8 : leaf16_67_8.compact = true := by decide +kernel
theorem rootleaf16_67_8 : leaf16_67_8.inRoots := high_row leaf16_67_8 high67 67 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_67_9 : leaf16_67_9.compact = true := by decide +kernel
theorem rootleaf16_67_9 : leaf16_67_9.inRoots := high_row leaf16_67_9 high67 67 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_67_10 : leaf16_67_10.compact = true := by decide +kernel
theorem rootleaf16_67_10 : leaf16_67_10.inRoots := high_row leaf16_67_10 high67 67 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_67_11 : leaf16_67_11.compact = true := by decide +kernel
theorem rootleaf16_67_11 : leaf16_67_11.inRoots := high_row leaf16_67_11 high67 67 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_67_12 : leaf16_67_12.compact = true := by decide +kernel
theorem rootleaf16_67_12 : leaf16_67_12.inRoots := high_row leaf16_67_12 high67 67 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_67_13 : leaf16_67_13.compact = true := by decide +kernel
theorem rootleaf16_67_13 : leaf16_67_13.inRoots := high_row leaf16_67_13 high67 67 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_67_14 : leaf16_67_14.compact = true := by decide +kernel
theorem rootleaf16_67_14 : leaf16_67_14.inRoots := high_row leaf16_67_14 high67 67 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_67_15 : leaf16_67_15.compact = true := by decide +kernel
theorem rootleaf16_67_15 : leaf16_67_15.inRoots := high_row leaf16_67_15 high67 67 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_67 : tier16_67.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_67_0,coverleaf16_67_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_67_2,coverleaf16_67_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_67_4,coverleaf16_67_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_67_6,coverleaf16_67_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_67_8,coverleaf16_67_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_67_10,coverleaf16_67_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_67_12,coverleaf16_67_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_67_14,coverleaf16_67_15⟩)⟩)⟩)⟩)
theorem rooted16_67 : tier16_67.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_67_0 rootleaf16_67_1) (Bank.branchRoots rootleaf16_67_2 rootleaf16_67_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_67_4 rootleaf16_67_5) (Bank.branchRoots rootleaf16_67_6 rootleaf16_67_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_67_8 rootleaf16_67_9) (Bank.branchRoots rootleaf16_67_10 rootleaf16_67_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_67_12 rootleaf16_67_13) (Bank.branchRoots rootleaf16_67_14 rootleaf16_67_15))))
end T17.Maps.Layers
