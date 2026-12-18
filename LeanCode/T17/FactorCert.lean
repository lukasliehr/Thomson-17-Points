import T17.FactorModel

/-! Closed checks for the local certificate. Reduction uses only the kernel. -/

namespace T17.Factor
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem pair_cert :
    CAP.Enum.allBelow (fun i => CAP.Enum.allBelow (pairCheck i) 17) 17 = true := by
  decide +kernel

theorem frame_cert :
    CAP.Enum.allBelow (fun a => positive (margin 3 frameE a)) 3 = true := by
  decide +kernel

theorem matrix_cert : CAP.Enum.allBelow checkRow 51 = true := by
  decide +kernel

end T17.Factor

