import T17.MapSection16_055
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_55_0 : leaf16_55_0.compact = true := by decide +kernel
theorem rootleaf16_55_0 : leaf16_55_0.inRoots := high_row leaf16_55_0 high55 55 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_55_1 : leaf16_55_1.compact = true := by decide +kernel
theorem rootleaf16_55_1 : leaf16_55_1.inRoots := high_row leaf16_55_1 high55 55 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_55_2 : leaf16_55_2.compact = true := by decide +kernel
theorem rootleaf16_55_2 : leaf16_55_2.inRoots := high_row leaf16_55_2 high55 55 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_55_3 : leaf16_55_3.compact = true := by decide +kernel
theorem rootleaf16_55_3 : leaf16_55_3.inRoots := high_row leaf16_55_3 high55 55 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_55_4 : leaf16_55_4.compact = true := by decide +kernel
theorem rootleaf16_55_4 : leaf16_55_4.inRoots := high_row leaf16_55_4 high55 55 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_55_5 : leaf16_55_5.compact = true := by decide +kernel
theorem rootleaf16_55_5 : leaf16_55_5.inRoots := high_row leaf16_55_5 high55 55 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_55_6 : leaf16_55_6.compact = true := by decide +kernel
theorem rootleaf16_55_6 : leaf16_55_6.inRoots := high_row leaf16_55_6 high55 55 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_55_7 : leaf16_55_7.compact = true := by decide +kernel
theorem rootleaf16_55_7 : leaf16_55_7.inRoots := high_row leaf16_55_7 high55 55 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_55_8 : leaf16_55_8.compact = true := by decide +kernel
theorem rootleaf16_55_8 : leaf16_55_8.inRoots := high_row leaf16_55_8 high55 55 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_55_9 : leaf16_55_9.compact = true := by decide +kernel
theorem rootleaf16_55_9 : leaf16_55_9.inRoots := high_row leaf16_55_9 high55 55 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_55_10 : leaf16_55_10.compact = true := by decide +kernel
theorem rootleaf16_55_10 : leaf16_55_10.inRoots := high_row leaf16_55_10 high55 55 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_55_11 : leaf16_55_11.compact = true := by decide +kernel
theorem rootleaf16_55_11 : leaf16_55_11.inRoots := high_row leaf16_55_11 high55 55 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_55_12 : leaf16_55_12.compact = true := by decide +kernel
theorem rootleaf16_55_12 : leaf16_55_12.inRoots := high_row leaf16_55_12 high55 55 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_55_13 : leaf16_55_13.compact = true := by decide +kernel
theorem rootleaf16_55_13 : leaf16_55_13.inRoots := high_row leaf16_55_13 high55 55 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_55_14 : leaf16_55_14.compact = true := by decide +kernel
theorem rootleaf16_55_14 : leaf16_55_14.inRoots := high_row leaf16_55_14 high55 55 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_55_15 : leaf16_55_15.compact = true := by decide +kernel
theorem rootleaf16_55_15 : leaf16_55_15.inRoots := high_row leaf16_55_15 high55 55 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_55 : tier16_55.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_55_0,coverleaf16_55_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_55_2,coverleaf16_55_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_55_4,coverleaf16_55_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_55_6,coverleaf16_55_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_55_8,coverleaf16_55_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_55_10,coverleaf16_55_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_55_12,coverleaf16_55_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_55_14,coverleaf16_55_15⟩)⟩)⟩)⟩)
theorem rooted16_55 : tier16_55.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_55_0 rootleaf16_55_1) (Bank.branchRoots rootleaf16_55_2 rootleaf16_55_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_55_4 rootleaf16_55_5) (Bank.branchRoots rootleaf16_55_6 rootleaf16_55_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_55_8 rootleaf16_55_9) (Bank.branchRoots rootleaf16_55_10 rootleaf16_55_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_55_12 rootleaf16_55_13) (Bank.branchRoots rootleaf16_55_14 rootleaf16_55_15))))
end T17.Maps.Layers
