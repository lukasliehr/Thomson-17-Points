import T17.MapSection16_069
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_69_0 : leaf16_69_0.compact = true := by decide +kernel
theorem rootleaf16_69_0 : leaf16_69_0.inRoots := high_row leaf16_69_0 high69 69 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_69_1 : leaf16_69_1.compact = true := by decide +kernel
theorem rootleaf16_69_1 : leaf16_69_1.inRoots := high_row leaf16_69_1 high69 69 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_69_2 : leaf16_69_2.compact = true := by decide +kernel
theorem rootleaf16_69_2 : leaf16_69_2.inRoots := high_row leaf16_69_2 high69 69 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_69_3 : leaf16_69_3.compact = true := by decide +kernel
theorem rootleaf16_69_3 : leaf16_69_3.inRoots := high_row leaf16_69_3 high69 69 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_69_4 : leaf16_69_4.compact = true := by decide +kernel
theorem rootleaf16_69_4 : leaf16_69_4.inRoots := high_row leaf16_69_4 high69 69 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_69_5 : leaf16_69_5.compact = true := by decide +kernel
theorem rootleaf16_69_5 : leaf16_69_5.inRoots := high_row leaf16_69_5 high69 69 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_69_6 : leaf16_69_6.compact = true := by decide +kernel
theorem rootleaf16_69_6 : leaf16_69_6.inRoots := high_row leaf16_69_6 high69 69 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_69_7 : leaf16_69_7.compact = true := by decide +kernel
theorem rootleaf16_69_7 : leaf16_69_7.inRoots := high_row leaf16_69_7 high69 69 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_69_8 : leaf16_69_8.compact = true := by decide +kernel
theorem rootleaf16_69_8 : leaf16_69_8.inRoots := high_row leaf16_69_8 high69 69 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_69_9 : leaf16_69_9.compact = true := by decide +kernel
theorem rootleaf16_69_9 : leaf16_69_9.inRoots := high_row leaf16_69_9 high69 69 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_69_10 : leaf16_69_10.compact = true := by decide +kernel
theorem rootleaf16_69_10 : leaf16_69_10.inRoots := high_row leaf16_69_10 high69 69 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_69_11 : leaf16_69_11.compact = true := by decide +kernel
theorem rootleaf16_69_11 : leaf16_69_11.inRoots := high_row leaf16_69_11 high69 69 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_69_12 : leaf16_69_12.compact = true := by decide +kernel
theorem rootleaf16_69_12 : leaf16_69_12.inRoots := high_row leaf16_69_12 high69 69 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_69_13 : leaf16_69_13.compact = true := by decide +kernel
theorem rootleaf16_69_13 : leaf16_69_13.inRoots := high_row leaf16_69_13 high69 69 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_69_14 : leaf16_69_14.compact = true := by decide +kernel
theorem rootleaf16_69_14 : leaf16_69_14.inRoots := high_row leaf16_69_14 high69 69 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_69_15 : leaf16_69_15.compact = true := by decide +kernel
theorem rootleaf16_69_15 : leaf16_69_15.inRoots := high_row leaf16_69_15 high69 69 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_69 : tier16_69.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_69_0,coverleaf16_69_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_69_2,coverleaf16_69_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_69_4,coverleaf16_69_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_69_6,coverleaf16_69_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_69_8,coverleaf16_69_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_69_10,coverleaf16_69_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_69_12,coverleaf16_69_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_69_14,coverleaf16_69_15⟩)⟩)⟩)⟩)
theorem rooted16_69 : tier16_69.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_69_0 rootleaf16_69_1) (Bank.branchRoots rootleaf16_69_2 rootleaf16_69_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_69_4 rootleaf16_69_5) (Bank.branchRoots rootleaf16_69_6 rootleaf16_69_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_69_8 rootleaf16_69_9) (Bank.branchRoots rootleaf16_69_10 rootleaf16_69_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_69_12 rootleaf16_69_13) (Bank.branchRoots rootleaf16_69_14 rootleaf16_69_15))))
end T17.Maps.Layers
