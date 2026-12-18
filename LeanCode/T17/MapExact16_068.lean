import T17.MapSection16_068
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_68_0 : leaf16_68_0.compact = true := by decide +kernel
theorem rootleaf16_68_0 : leaf16_68_0.inRoots := high_row leaf16_68_0 high68 68 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_68_1 : leaf16_68_1.compact = true := by decide +kernel
theorem rootleaf16_68_1 : leaf16_68_1.inRoots := high_row leaf16_68_1 high68 68 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_68_2 : leaf16_68_2.compact = true := by decide +kernel
theorem rootleaf16_68_2 : leaf16_68_2.inRoots := high_row leaf16_68_2 high68 68 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_68_3 : leaf16_68_3.compact = true := by decide +kernel
theorem rootleaf16_68_3 : leaf16_68_3.inRoots := high_row leaf16_68_3 high68 68 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_68_4 : leaf16_68_4.compact = true := by decide +kernel
theorem rootleaf16_68_4 : leaf16_68_4.inRoots := high_row leaf16_68_4 high68 68 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_68_5 : leaf16_68_5.compact = true := by decide +kernel
theorem rootleaf16_68_5 : leaf16_68_5.inRoots := high_row leaf16_68_5 high68 68 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_68_6 : leaf16_68_6.compact = true := by decide +kernel
theorem rootleaf16_68_6 : leaf16_68_6.inRoots := high_row leaf16_68_6 high68 68 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_68_7 : leaf16_68_7.compact = true := by decide +kernel
theorem rootleaf16_68_7 : leaf16_68_7.inRoots := high_row leaf16_68_7 high68 68 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_68_8 : leaf16_68_8.compact = true := by decide +kernel
theorem rootleaf16_68_8 : leaf16_68_8.inRoots := high_row leaf16_68_8 high68 68 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_68_9 : leaf16_68_9.compact = true := by decide +kernel
theorem rootleaf16_68_9 : leaf16_68_9.inRoots := high_row leaf16_68_9 high68 68 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_68_10 : leaf16_68_10.compact = true := by decide +kernel
theorem rootleaf16_68_10 : leaf16_68_10.inRoots := high_row leaf16_68_10 high68 68 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_68_11 : leaf16_68_11.compact = true := by decide +kernel
theorem rootleaf16_68_11 : leaf16_68_11.inRoots := high_row leaf16_68_11 high68 68 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_68_12 : leaf16_68_12.compact = true := by decide +kernel
theorem rootleaf16_68_12 : leaf16_68_12.inRoots := high_row leaf16_68_12 high68 68 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_68_13 : leaf16_68_13.compact = true := by decide +kernel
theorem rootleaf16_68_13 : leaf16_68_13.inRoots := high_row leaf16_68_13 high68 68 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_68_14 : leaf16_68_14.compact = true := by decide +kernel
theorem rootleaf16_68_14 : leaf16_68_14.inRoots := high_row leaf16_68_14 high68 68 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_68_15 : leaf16_68_15.compact = true := by decide +kernel
theorem rootleaf16_68_15 : leaf16_68_15.inRoots := high_row leaf16_68_15 high68 68 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_68 : tier16_68.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_68_0,coverleaf16_68_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_68_2,coverleaf16_68_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_68_4,coverleaf16_68_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_68_6,coverleaf16_68_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_68_8,coverleaf16_68_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_68_10,coverleaf16_68_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_68_12,coverleaf16_68_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_68_14,coverleaf16_68_15⟩)⟩)⟩)⟩)
theorem rooted16_68 : tier16_68.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_68_0 rootleaf16_68_1) (Bank.branchRoots rootleaf16_68_2 rootleaf16_68_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_68_4 rootleaf16_68_5) (Bank.branchRoots rootleaf16_68_6 rootleaf16_68_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_68_8 rootleaf16_68_9) (Bank.branchRoots rootleaf16_68_10 rootleaf16_68_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_68_12 rootleaf16_68_13) (Bank.branchRoots rootleaf16_68_14 rootleaf16_68_15))))
end T17.Maps.Layers
