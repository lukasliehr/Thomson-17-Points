import T17.MapSection16_071
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_71_0 : leaf16_71_0.compact = true := by decide +kernel
theorem rootleaf16_71_0 : leaf16_71_0.inRoots := high_row leaf16_71_0 high71 71 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_71_1 : leaf16_71_1.compact = true := by decide +kernel
theorem rootleaf16_71_1 : leaf16_71_1.inRoots := high_row leaf16_71_1 high71 71 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_71_2 : leaf16_71_2.compact = true := by decide +kernel
theorem rootleaf16_71_2 : leaf16_71_2.inRoots := high_row leaf16_71_2 high71 71 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_71_3 : leaf16_71_3.compact = true := by decide +kernel
theorem rootleaf16_71_3 : leaf16_71_3.inRoots := high_row leaf16_71_3 high71 71 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_71_4 : leaf16_71_4.compact = true := by decide +kernel
theorem rootleaf16_71_4 : leaf16_71_4.inRoots := high_row leaf16_71_4 high71 71 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_71_5 : leaf16_71_5.compact = true := by decide +kernel
theorem rootleaf16_71_5 : leaf16_71_5.inRoots := high_row leaf16_71_5 high71 71 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_71_6 : leaf16_71_6.compact = true := by decide +kernel
theorem rootleaf16_71_6 : leaf16_71_6.inRoots := high_row leaf16_71_6 high71 71 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_71_7 : leaf16_71_7.compact = true := by decide +kernel
theorem rootleaf16_71_7 : leaf16_71_7.inRoots := high_row leaf16_71_7 high71 71 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_71_8 : leaf16_71_8.compact = true := by decide +kernel
theorem rootleaf16_71_8 : leaf16_71_8.inRoots := high_row leaf16_71_8 high71 71 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_71_9 : leaf16_71_9.compact = true := by decide +kernel
theorem rootleaf16_71_9 : leaf16_71_9.inRoots := high_row leaf16_71_9 high71 71 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_71_10 : leaf16_71_10.compact = true := by decide +kernel
theorem rootleaf16_71_10 : leaf16_71_10.inRoots := high_row leaf16_71_10 high71 71 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_71_11 : leaf16_71_11.compact = true := by decide +kernel
theorem rootleaf16_71_11 : leaf16_71_11.inRoots := high_row leaf16_71_11 high71 71 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_71_12 : leaf16_71_12.compact = true := by decide +kernel
theorem rootleaf16_71_12 : leaf16_71_12.inRoots := high_row leaf16_71_12 high71 71 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_71_13 : leaf16_71_13.compact = true := by decide +kernel
theorem rootleaf16_71_13 : leaf16_71_13.inRoots := high_row leaf16_71_13 high71 71 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_71_14 : leaf16_71_14.compact = true := by decide +kernel
theorem rootleaf16_71_14 : leaf16_71_14.inRoots := high_row leaf16_71_14 high71 71 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_71_15 : leaf16_71_15.compact = true := by decide +kernel
theorem rootleaf16_71_15 : leaf16_71_15.inRoots := high_row leaf16_71_15 high71 71 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_71 : tier16_71.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_71_0,coverleaf16_71_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_71_2,coverleaf16_71_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_71_4,coverleaf16_71_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_71_6,coverleaf16_71_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_71_8,coverleaf16_71_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_71_10,coverleaf16_71_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_71_12,coverleaf16_71_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_71_14,coverleaf16_71_15⟩)⟩)⟩)⟩)
theorem rooted16_71 : tier16_71.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_71_0 rootleaf16_71_1) (Bank.branchRoots rootleaf16_71_2 rootleaf16_71_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_71_4 rootleaf16_71_5) (Bank.branchRoots rootleaf16_71_6 rootleaf16_71_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_71_8 rootleaf16_71_9) (Bank.branchRoots rootleaf16_71_10 rootleaf16_71_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_71_12 rootleaf16_71_13) (Bank.branchRoots rootleaf16_71_14 rootleaf16_71_15))))
end T17.Maps.Layers
