import T17.SeparationKernel
open scoped RealInnerProductSpace
noncomputable section
namespace T17.Separation

theorem first_planar (x y : V) : ⟪x,y⟫ = x 0 * y 0 + planar x y := by
  rw [Packed.inner_xyz, planar, add_assoc]

theorem phase0 {x y : V} (_hx : ‖x‖ = 1) (_hy : ‖y‖ = 1) : phase 0 x y = 1 := phase_zero x y

theorem phase1 {x y : V} (_hx : ‖x‖ = 1) (_hy : ‖y‖ = 1) : phase 1 x y = (1*(planar x y)^1*((1-x 0^2)*(1-y 0^2))^0) := (phase_one x y).trans (by ring)

theorem phase2 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 2 x y = (2*(planar x y)^2*((1-x 0^2)*(1-y 0^2))^0 + -1*(planar x y)^0*((1-x 0^2)*(1-y 0^2))^1) := by
  rw [show phase 2 x y = 2 * planar x y * phase 1 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 0 x y from phase_rec_unit hx hy 0,
      phase1 hx hy, phase0 hx hy]
  ring

theorem phase3 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 3 x y = (4*(planar x y)^3*((1-x 0^2)*(1-y 0^2))^0 + -3*(planar x y)^1*((1-x 0^2)*(1-y 0^2))^1) := by
  rw [show phase 3 x y = 2 * planar x y * phase 2 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 1 x y from phase_rec_unit hx hy 1,
      phase2 hx hy, phase1 hx hy]
  ring

theorem phase4 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 4 x y = (8*(planar x y)^4*((1-x 0^2)*(1-y 0^2))^0 + -8*(planar x y)^2*((1-x 0^2)*(1-y 0^2))^1 + 1*(planar x y)^0*((1-x 0^2)*(1-y 0^2))^2) := by
  rw [show phase 4 x y = 2 * planar x y * phase 3 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 2 x y from phase_rec_unit hx hy 2,
      phase3 hx hy, phase2 hx hy]
  ring

theorem phase5 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 5 x y = (16*(planar x y)^5*((1-x 0^2)*(1-y 0^2))^0 + -20*(planar x y)^3*((1-x 0^2)*(1-y 0^2))^1 + 5*(planar x y)^1*((1-x 0^2)*(1-y 0^2))^2) := by
  rw [show phase 5 x y = 2 * planar x y * phase 4 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 3 x y from phase_rec_unit hx hy 3,
      phase4 hx hy, phase3 hx hy]
  ring

theorem phase6 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 6 x y = (32*(planar x y)^6*((1-x 0^2)*(1-y 0^2))^0 + -48*(planar x y)^4*((1-x 0^2)*(1-y 0^2))^1 + 18*(planar x y)^2*((1-x 0^2)*(1-y 0^2))^2 + -1*(planar x y)^0*((1-x 0^2)*(1-y 0^2))^3) := by
  rw [show phase 6 x y = 2 * planar x y * phase 5 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 4 x y from phase_rec_unit hx hy 4,
      phase5 hx hy, phase4 hx hy]
  ring

theorem phase7 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 7 x y = (64*(planar x y)^7*((1-x 0^2)*(1-y 0^2))^0 + -112*(planar x y)^5*((1-x 0^2)*(1-y 0^2))^1 + 56*(planar x y)^3*((1-x 0^2)*(1-y 0^2))^2 + -7*(planar x y)^1*((1-x 0^2)*(1-y 0^2))^3) := by
  rw [show phase 7 x y = 2 * planar x y * phase 6 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 5 x y from phase_rec_unit hx hy 5,
      phase6 hx hy, phase5 hx hy]
  ring

theorem phase8 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 8 x y = (128*(planar x y)^8*((1-x 0^2)*(1-y 0^2))^0 + -256*(planar x y)^6*((1-x 0^2)*(1-y 0^2))^1 + 160*(planar x y)^4*((1-x 0^2)*(1-y 0^2))^2 + -32*(planar x y)^2*((1-x 0^2)*(1-y 0^2))^3 + 1*(planar x y)^0*((1-x 0^2)*(1-y 0^2))^4) := by
  rw [show phase 8 x y = 2 * planar x y * phase 7 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 6 x y from phase_rec_unit hx hy 6,
      phase7 hx hy, phase6 hx hy]
  ring

theorem phase9 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 9 x y = (256*(planar x y)^9*((1-x 0^2)*(1-y 0^2))^0 + -576*(planar x y)^7*((1-x 0^2)*(1-y 0^2))^1 + 432*(planar x y)^5*((1-x 0^2)*(1-y 0^2))^2 + -120*(planar x y)^3*((1-x 0^2)*(1-y 0^2))^3 + 9*(planar x y)^1*((1-x 0^2)*(1-y 0^2))^4) := by
  rw [show phase 9 x y = 2 * planar x y * phase 8 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 7 x y from phase_rec_unit hx hy 7,
      phase8 hx hy, phase7 hx hy]
  ring

theorem phase10 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 10 x y = (512*(planar x y)^10*((1-x 0^2)*(1-y 0^2))^0 + -1280*(planar x y)^8*((1-x 0^2)*(1-y 0^2))^1 + 1120*(planar x y)^6*((1-x 0^2)*(1-y 0^2))^2 + -400*(planar x y)^4*((1-x 0^2)*(1-y 0^2))^3 + 50*(planar x y)^2*((1-x 0^2)*(1-y 0^2))^4 + -1*(planar x y)^0*((1-x 0^2)*(1-y 0^2))^5) := by
  rw [show phase 10 x y = 2 * planar x y * phase 9 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 8 x y from phase_rec_unit hx hy 8,
      phase9 hx hy, phase8 hx hy]
  ring

theorem phase11 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 11 x y = (1024*(planar x y)^11*((1-x 0^2)*(1-y 0^2))^0 + -2816*(planar x y)^9*((1-x 0^2)*(1-y 0^2))^1 + 2816*(planar x y)^7*((1-x 0^2)*(1-y 0^2))^2 + -1232*(planar x y)^5*((1-x 0^2)*(1-y 0^2))^3 + 220*(planar x y)^3*((1-x 0^2)*(1-y 0^2))^4 + -11*(planar x y)^1*((1-x 0^2)*(1-y 0^2))^5) := by
  rw [show phase 11 x y = 2 * planar x y * phase 10 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 9 x y from phase_rec_unit hx hy 9,
      phase10 hx hy, phase9 hx hy]
  ring

theorem phase12 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 12 x y = (2048*(planar x y)^12*((1-x 0^2)*(1-y 0^2))^0 + -6144*(planar x y)^10*((1-x 0^2)*(1-y 0^2))^1 + 6912*(planar x y)^8*((1-x 0^2)*(1-y 0^2))^2 + -3584*(planar x y)^6*((1-x 0^2)*(1-y 0^2))^3 + 840*(planar x y)^4*((1-x 0^2)*(1-y 0^2))^4 + -72*(planar x y)^2*((1-x 0^2)*(1-y 0^2))^5 + 1*(planar x y)^0*((1-x 0^2)*(1-y 0^2))^6) := by
  rw [show phase 12 x y = 2 * planar x y * phase 11 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 10 x y from phase_rec_unit hx hy 10,
      phase11 hx hy, phase10 hx hy]
  ring

theorem phase13 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 13 x y = (4096*(planar x y)^13*((1-x 0^2)*(1-y 0^2))^0 + -13312*(planar x y)^11*((1-x 0^2)*(1-y 0^2))^1 + 16640*(planar x y)^9*((1-x 0^2)*(1-y 0^2))^2 + -9984*(planar x y)^7*((1-x 0^2)*(1-y 0^2))^3 + 2912*(planar x y)^5*((1-x 0^2)*(1-y 0^2))^4 + -364*(planar x y)^3*((1-x 0^2)*(1-y 0^2))^5 + 13*(planar x y)^1*((1-x 0^2)*(1-y 0^2))^6) := by
  rw [show phase 13 x y = 2 * planar x y * phase 12 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 11 x y from phase_rec_unit hx hy 11,
      phase12 hx hy, phase11 hx hy]
  ring

theorem phase14 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 14 x y = (8192*(planar x y)^14*((1-x 0^2)*(1-y 0^2))^0 + -28672*(planar x y)^12*((1-x 0^2)*(1-y 0^2))^1 + 39424*(planar x y)^10*((1-x 0^2)*(1-y 0^2))^2 + -26880*(planar x y)^8*((1-x 0^2)*(1-y 0^2))^3 + 9408*(planar x y)^6*((1-x 0^2)*(1-y 0^2))^4 + -1568*(planar x y)^4*((1-x 0^2)*(1-y 0^2))^5 + 98*(planar x y)^2*((1-x 0^2)*(1-y 0^2))^6 + -1*(planar x y)^0*((1-x 0^2)*(1-y 0^2))^7) := by
  rw [show phase 14 x y = 2 * planar x y * phase 13 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 12 x y from phase_rec_unit hx hy 12,
      phase13 hx hy, phase12 hx hy]
  ring

theorem phase15 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 15 x y = (16384*(planar x y)^15*((1-x 0^2)*(1-y 0^2))^0 + -61440*(planar x y)^13*((1-x 0^2)*(1-y 0^2))^1 + 92160*(planar x y)^11*((1-x 0^2)*(1-y 0^2))^2 + -70400*(planar x y)^9*((1-x 0^2)*(1-y 0^2))^3 + 28800*(planar x y)^7*((1-x 0^2)*(1-y 0^2))^4 + -6048*(planar x y)^5*((1-x 0^2)*(1-y 0^2))^5 + 560*(planar x y)^3*((1-x 0^2)*(1-y 0^2))^6 + -15*(planar x y)^1*((1-x 0^2)*(1-y 0^2))^7) := by
  rw [show phase 15 x y = 2 * planar x y * phase 14 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 13 x y from phase_rec_unit hx hy 13,
      phase14 hx hy, phase13 hx hy]
  ring

theorem phase16 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 16 x y = (32768*(planar x y)^16*((1-x 0^2)*(1-y 0^2))^0 + -131072*(planar x y)^14*((1-x 0^2)*(1-y 0^2))^1 + 212992*(planar x y)^12*((1-x 0^2)*(1-y 0^2))^2 + -180224*(planar x y)^10*((1-x 0^2)*(1-y 0^2))^3 + 84480*(planar x y)^8*((1-x 0^2)*(1-y 0^2))^4 + -21504*(planar x y)^6*((1-x 0^2)*(1-y 0^2))^5 + 2688*(planar x y)^4*((1-x 0^2)*(1-y 0^2))^6 + -128*(planar x y)^2*((1-x 0^2)*(1-y 0^2))^7 + 1*(planar x y)^0*((1-x 0^2)*(1-y 0^2))^8) := by
  rw [show phase 16 x y = 2 * planar x y * phase 15 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 14 x y from phase_rec_unit hx hy 14,
      phase15 hx hy, phase14 hx hy]
  ring

end T17.Separation
