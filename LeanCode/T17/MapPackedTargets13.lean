import T17.MapGoals13
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

private theorem appendOK {s t : List Graph} (a : allList layout s = true)
    (b : allList layout t = true) : allList layout (s ++ t) = true := by
  simp only [allList_iff,List.mem_append] at a b ⊢
  exact fun g e => e.elim (a g) (b g)

theorem block13_0 : allList layout ((output13.drop 0).take 64) = true := by decide +kernel
theorem block13_64 : allList layout ((output13.drop 64).take 64) = true := by decide +kernel
theorem block13_128 : allList layout ((output13.drop 128).take 64) = true := by decide +kernel
theorem block13_192 : allList layout ((output13.drop 192).take 64) = true := by decide +kernel
theorem block13_256 : allList layout ((output13.drop 256).take 64) = true := by decide +kernel
theorem block13_320 : allList layout ((output13.drop 320).take 64) = true := by decide +kernel
theorem block13_384 : allList layout ((output13.drop 384).take 64) = true := by decide +kernel
theorem block13_448 : allList layout ((output13.drop 448).take 64) = true := by decide +kernel
theorem block13_512 : allList layout ((output13.drop 512).take 64) = true := by decide +kernel
theorem block13_576 : allList layout ((output13.drop 576).take 64) = true := by decide +kernel
theorem block13_640 : allList layout ((output13.drop 640).take 64) = true := by decide +kernel
theorem block13_704 : allList layout ((output13.drop 704).take 64) = true := by decide +kernel
theorem block13_768 : allList layout ((output13.drop 768).take 64) = true := by decide +kernel
theorem block13_832 : allList layout ((output13.drop 832).take 64) = true := by decide +kernel
theorem block13_896 : allList layout ((output13.drop 896).take 64) = true := by decide +kernel
theorem block13_960 : allList layout ((output13.drop 960).take 64) = true := by decide +kernel
theorem block13_1024 : allList layout ((output13.drop 1024).take 64) = true := by decide +kernel
theorem block13_1088 : allList layout ((output13.drop 1088).take 64) = true := by decide +kernel
theorem block13_1152 : allList layout ((output13.drop 1152).take 64) = true := by decide +kernel
theorem block13_1216 : allList layout ((output13.drop 1216).take 64) = true := by decide +kernel
theorem block13_1280 : allList layout ((output13.drop 1280).take 64) = true := by decide +kernel
theorem block13_1344 : allList layout ((output13.drop 1344).take 64) = true := by decide +kernel

theorem layout13 : allList layout output13 = true :=
  appendOK block13_0 (
  appendOK block13_64 (
  appendOK block13_128 (
  appendOK block13_192 (
  appendOK block13_256 (
  appendOK block13_320 (
  appendOK block13_384 (
  appendOK block13_448 (
  appendOK block13_512 (
  appendOK block13_576 (
  appendOK block13_640 (
  appendOK block13_704 (
  appendOK block13_768 (
  appendOK block13_832 (
  appendOK block13_896 (
  appendOK block13_960 (
  appendOK block13_1024 (
  appendOK block13_1088 (
  appendOK block13_1152 (
  appendOK block13_1216 (
  appendOK block13_1280 (block13_1344)))))))))))))))))))))

end T17.Maps.Layers
