import T17.MapSection16_064
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_64_0 : leaf16_64_0.compact = true := by decide +kernel
theorem rootleaf16_64_0 : leaf16_64_0.inRoots := high_row leaf16_64_0 high64 64 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_64_1 : leaf16_64_1.compact = true := by decide +kernel
theorem rootleaf16_64_1 : leaf16_64_1.inRoots := high_row leaf16_64_1 high64 64 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_64_2 : leaf16_64_2.compact = true := by decide +kernel
theorem rootleaf16_64_2 : leaf16_64_2.inRoots := high_row leaf16_64_2 high64 64 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_64_3 : leaf16_64_3.compact = true := by decide +kernel
theorem rootleaf16_64_3 : leaf16_64_3.inRoots := high_row leaf16_64_3 high64 64 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_64_4 : leaf16_64_4.compact = true := by decide +kernel
theorem rootleaf16_64_4 : leaf16_64_4.inRoots := high_row leaf16_64_4 high64 64 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_64_5 : leaf16_64_5.compact = true := by decide +kernel
theorem rootleaf16_64_5 : leaf16_64_5.inRoots := high_row leaf16_64_5 high64 64 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_64_6 : leaf16_64_6.compact = true := by decide +kernel
theorem rootleaf16_64_6 : leaf16_64_6.inRoots := high_row leaf16_64_6 high64 64 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_64_7 : leaf16_64_7.compact = true := by decide +kernel
theorem rootleaf16_64_7 : leaf16_64_7.inRoots := high_row leaf16_64_7 high64 64 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_64_8 : leaf16_64_8.compact = true := by decide +kernel
theorem rootleaf16_64_8 : leaf16_64_8.inRoots := high_row leaf16_64_8 high64 64 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_64_9 : leaf16_64_9.compact = true := by decide +kernel
theorem rootleaf16_64_9 : leaf16_64_9.inRoots := high_row leaf16_64_9 high64 64 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_64_10 : leaf16_64_10.compact = true := by decide +kernel
theorem rootleaf16_64_10 : leaf16_64_10.inRoots := high_row leaf16_64_10 high64 64 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_64_11 : leaf16_64_11.compact = true := by decide +kernel
theorem rootleaf16_64_11 : leaf16_64_11.inRoots := high_row leaf16_64_11 high64 64 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_64_12 : leaf16_64_12.compact = true := by decide +kernel
theorem rootleaf16_64_12 : leaf16_64_12.inRoots := high_row leaf16_64_12 high64 64 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_64_13 : leaf16_64_13.compact = true := by decide +kernel
theorem rootleaf16_64_13 : leaf16_64_13.inRoots := high_row leaf16_64_13 high64 64 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_64_14 : leaf16_64_14.compact = true := by decide +kernel
theorem rootleaf16_64_14 : leaf16_64_14.inRoots := high_row leaf16_64_14 high64 64 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_64_15 : leaf16_64_15.compact = true := by decide +kernel
theorem rootleaf16_64_15 : leaf16_64_15.inRoots := high_row leaf16_64_15 high64 64 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_64 : tier16_64.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_64_0,coverleaf16_64_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_64_2,coverleaf16_64_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_64_4,coverleaf16_64_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_64_6,coverleaf16_64_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_64_8,coverleaf16_64_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_64_10,coverleaf16_64_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_64_12,coverleaf16_64_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_64_14,coverleaf16_64_15⟩)⟩)⟩)⟩)
theorem rooted16_64 : tier16_64.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_64_0 rootleaf16_64_1) (Bank.branchRoots rootleaf16_64_2 rootleaf16_64_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_64_4 rootleaf16_64_5) (Bank.branchRoots rootleaf16_64_6 rootleaf16_64_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_64_8 rootleaf16_64_9) (Bank.branchRoots rootleaf16_64_10 rootleaf16_64_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_64_12 rootleaf16_64_13) (Bank.branchRoots rootleaf16_64_14 rootleaf16_64_15))))
end T17.Maps.Layers
