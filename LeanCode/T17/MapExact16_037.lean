import T17.MapSection16_037
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_37_0 : leaf16_37_0.compact = true := by decide +kernel
theorem rootleaf16_37_0 : leaf16_37_0.inRoots := high_row leaf16_37_0 high37 37 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_37_1 : leaf16_37_1.compact = true := by decide +kernel
theorem rootleaf16_37_1 : leaf16_37_1.inRoots := high_row leaf16_37_1 high37 37 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_37_2 : leaf16_37_2.compact = true := by decide +kernel
theorem rootleaf16_37_2 : leaf16_37_2.inRoots := high_row leaf16_37_2 high37 37 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_37_3 : leaf16_37_3.compact = true := by decide +kernel
theorem rootleaf16_37_3 : leaf16_37_3.inRoots := high_row leaf16_37_3 high37 37 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_37_4 : leaf16_37_4.compact = true := by decide +kernel
theorem rootleaf16_37_4 : leaf16_37_4.inRoots := high_row leaf16_37_4 high37 37 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_37_5 : leaf16_37_5.compact = true := by decide +kernel
theorem rootleaf16_37_5 : leaf16_37_5.inRoots := high_row leaf16_37_5 high37 37 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_37_6 : leaf16_37_6.compact = true := by decide +kernel
theorem rootleaf16_37_6 : leaf16_37_6.inRoots := high_row leaf16_37_6 high37 37 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_37_7 : leaf16_37_7.compact = true := by decide +kernel
theorem rootleaf16_37_7 : leaf16_37_7.inRoots := high_row leaf16_37_7 high37 37 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_37_8 : leaf16_37_8.compact = true := by decide +kernel
theorem rootleaf16_37_8 : leaf16_37_8.inRoots := high_row leaf16_37_8 high37 37 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_37_9 : leaf16_37_9.compact = true := by decide +kernel
theorem rootleaf16_37_9 : leaf16_37_9.inRoots := high_row leaf16_37_9 high37 37 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_37_10 : leaf16_37_10.compact = true := by decide +kernel
theorem rootleaf16_37_10 : leaf16_37_10.inRoots := high_row leaf16_37_10 high37 37 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_37_11 : leaf16_37_11.compact = true := by decide +kernel
theorem rootleaf16_37_11 : leaf16_37_11.inRoots := high_row leaf16_37_11 high37 37 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_37_12 : leaf16_37_12.compact = true := by decide +kernel
theorem rootleaf16_37_12 : leaf16_37_12.inRoots := high_row leaf16_37_12 high37 37 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_37_13 : leaf16_37_13.compact = true := by decide +kernel
theorem rootleaf16_37_13 : leaf16_37_13.inRoots := high_row leaf16_37_13 high37 37 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_37_14 : leaf16_37_14.compact = true := by decide +kernel
theorem rootleaf16_37_14 : leaf16_37_14.inRoots := high_row leaf16_37_14 high37 37 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_37_15 : leaf16_37_15.compact = true := by decide +kernel
theorem rootleaf16_37_15 : leaf16_37_15.inRoots := high_row leaf16_37_15 high37 37 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_37 : tier16_37.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_37_0,coverleaf16_37_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_37_2,coverleaf16_37_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_37_4,coverleaf16_37_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_37_6,coverleaf16_37_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_37_8,coverleaf16_37_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_37_10,coverleaf16_37_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_37_12,coverleaf16_37_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_37_14,coverleaf16_37_15⟩)⟩)⟩)⟩)
theorem rooted16_37 : tier16_37.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_37_0 rootleaf16_37_1) (Bank.branchRoots rootleaf16_37_2 rootleaf16_37_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_37_4 rootleaf16_37_5) (Bank.branchRoots rootleaf16_37_6 rootleaf16_37_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_37_8 rootleaf16_37_9) (Bank.branchRoots rootleaf16_37_10 rootleaf16_37_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_37_12 rootleaf16_37_13) (Bank.branchRoots rootleaf16_37_14 rootleaf16_37_15))))
end T17.Maps.Layers
