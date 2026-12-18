import T17.SeparationBasis
open scoped RealInnerProductSpace
noncomputable section
namespace T17.Separation

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


theorem addition1 (u v a : ℝ) : (1*(u*v+a)^1) =
      1*(1*u^1)*(1*v^1)*1 +
      1*(1*u^0)*(1*v^0)*(1*a^1*((1-u^2)*(1-v^2))^0) := by
  ring



theorem addition2 (u v a : ℝ) : ((-1/2)*(u*v+a)^0 + (3/2)*(u*v+a)^2) =
      1*((-1/2)*u^0 + (3/2)*u^2)*((-1/2)*v^0 + (3/2)*v^2)*1 +
      (1/3)*(3*u^1)*(3*v^1)*(1*a^1*((1-u^2)*(1-v^2))^0) +
      (1/12)*(3*u^0)*(3*v^0)*(2*a^2*((1-u^2)*(1-v^2))^0 + -1*a^0*((1-u^2)*(1-v^2))^1) := by
  ring



theorem addition3 (u v a : ℝ) : ((-3/2)*(u*v+a)^1 + (5/2)*(u*v+a)^3) =
      1*((-3/2)*u^1 + (5/2)*u^3)*((-3/2)*v^1 + (5/2)*v^3)*1 +
      (1/6)*((-3/2)*u^0 + (15/2)*u^2)*((-3/2)*v^0 + (15/2)*v^2)*(1*a^1*((1-u^2)*(1-v^2))^0) +
      (1/60)*(15*u^1)*(15*v^1)*(2*a^2*((1-u^2)*(1-v^2))^0 + -1*a^0*((1-u^2)*(1-v^2))^1) +
      (1/360)*(15*u^0)*(15*v^0)*(4*a^3*((1-u^2)*(1-v^2))^0 + -3*a^1*((1-u^2)*(1-v^2))^1) := by
  ring



theorem addition4 (u v a : ℝ) : ((3/8)*(u*v+a)^0 + (-15/4)*(u*v+a)^2 + (35/8)*(u*v+a)^4) =
      1*((3/8)*u^0 + (-15/4)*u^2 + (35/8)*u^4)*((3/8)*v^0 + (-15/4)*v^2 + (35/8)*v^4)*1 +
      (1/10)*((-15/2)*u^1 + (35/2)*u^3)*((-15/2)*v^1 + (35/2)*v^3)*(1*a^1*((1-u^2)*(1-v^2))^0) +
      (1/180)*((-15/2)*u^0 + (105/2)*u^2)*((-15/2)*v^0 + (105/2)*v^2)*(2*a^2*((1-u^2)*(1-v^2))^0 + -1*a^0*((1-u^2)*(1-v^2))^1) +
      (1/2520)*(105*u^1)*(105*v^1)*(4*a^3*((1-u^2)*(1-v^2))^0 + -3*a^1*((1-u^2)*(1-v^2))^1) +
      (1/20160)*(105*u^0)*(105*v^0)*(8*a^4*((1-u^2)*(1-v^2))^0 + -8*a^2*((1-u^2)*(1-v^2))^1 + 1*a^0*((1-u^2)*(1-v^2))^2) := by
  ring



theorem addition5 (u v a : ℝ) : ((15/8)*(u*v+a)^1 + (-35/4)*(u*v+a)^3 + (63/8)*(u*v+a)^5) =
      1*((15/8)*u^1 + (-35/4)*u^3 + (63/8)*u^5)*((15/8)*v^1 + (-35/4)*v^3 + (63/8)*v^5)*1 +
      (1/15)*((15/8)*u^0 + (-105/4)*u^2 + (315/8)*u^4)*((15/8)*v^0 + (-105/4)*v^2 + (315/8)*v^4)*(1*a^1*((1-u^2)*(1-v^2))^0) +
      (1/420)*((-105/2)*u^1 + (315/2)*u^3)*((-105/2)*v^1 + (315/2)*v^3)*(2*a^2*((1-u^2)*(1-v^2))^0 + -1*a^0*((1-u^2)*(1-v^2))^1) +
      (1/10080)*((-105/2)*u^0 + (945/2)*u^2)*((-105/2)*v^0 + (945/2)*v^2)*(4*a^3*((1-u^2)*(1-v^2))^0 + -3*a^1*((1-u^2)*(1-v^2))^1) +
      (1/181440)*(945*u^1)*(945*v^1)*(8*a^4*((1-u^2)*(1-v^2))^0 + -8*a^2*((1-u^2)*(1-v^2))^1 + 1*a^0*((1-u^2)*(1-v^2))^2) +
      (1/1814400)*(945*u^0)*(945*v^0)*(16*a^5*((1-u^2)*(1-v^2))^0 + -20*a^3*((1-u^2)*(1-v^2))^1 + 5*a^1*((1-u^2)*(1-v^2))^2) := by
  ring



theorem addition6 (u v a : ℝ) : ((-5/16)*(u*v+a)^0 + (105/16)*(u*v+a)^2 + (-315/16)*(u*v+a)^4 + (231/16)*(u*v+a)^6) =
      1*((-5/16)*u^0 + (105/16)*u^2 + (-315/16)*u^4 + (231/16)*u^6)*((-5/16)*v^0 + (105/16)*v^2 + (-315/16)*v^4 + (231/16)*v^6)*1 +
      (1/21)*((105/8)*u^1 + (-315/4)*u^3 + (693/8)*u^5)*((105/8)*v^1 + (-315/4)*v^3 + (693/8)*v^5)*(1*a^1*((1-u^2)*(1-v^2))^0) +
      (1/840)*((105/8)*u^0 + (-945/4)*u^2 + (3465/8)*u^4)*((105/8)*v^0 + (-945/4)*v^2 + (3465/8)*v^4)*(2*a^2*((1-u^2)*(1-v^2))^0 + -1*a^0*((1-u^2)*(1-v^2))^1) +
      (1/30240)*((-945/2)*u^1 + (3465/2)*u^3)*((-945/2)*v^1 + (3465/2)*v^3)*(4*a^3*((1-u^2)*(1-v^2))^0 + -3*a^1*((1-u^2)*(1-v^2))^1) +
      (1/907200)*((-945/2)*u^0 + (10395/2)*u^2)*((-945/2)*v^0 + (10395/2)*v^2)*(8*a^4*((1-u^2)*(1-v^2))^0 + -8*a^2*((1-u^2)*(1-v^2))^1 + 1*a^0*((1-u^2)*(1-v^2))^2) +
      (1/19958400)*(10395*u^1)*(10395*v^1)*(16*a^5*((1-u^2)*(1-v^2))^0 + -20*a^3*((1-u^2)*(1-v^2))^1 + 5*a^1*((1-u^2)*(1-v^2))^2) +
      (1/239500800)*(10395*u^0)*(10395*v^0)*(32*a^6*((1-u^2)*(1-v^2))^0 + -48*a^4*((1-u^2)*(1-v^2))^1 + 18*a^2*((1-u^2)*(1-v^2))^2 + -1*a^0*((1-u^2)*(1-v^2))^3) := by
  ring



theorem addition7 (u v a : ℝ) : ((-35/16)*(u*v+a)^1 + (315/16)*(u*v+a)^3 + (-693/16)*(u*v+a)^5 + (429/16)*(u*v+a)^7) =
      1*((-35/16)*u^1 + (315/16)*u^3 + (-693/16)*u^5 + (429/16)*u^7)*((-35/16)*v^1 + (315/16)*v^3 + (-693/16)*v^5 + (429/16)*v^7)*1 +
      (1/28)*((-35/16)*u^0 + (945/16)*u^2 + (-3465/16)*u^4 + (3003/16)*u^6)*((-35/16)*v^0 + (945/16)*v^2 + (-3465/16)*v^4 + (3003/16)*v^6)*(1*a^1*((1-u^2)*(1-v^2))^0) +
      (1/1512)*((945/8)*u^1 + (-3465/4)*u^3 + (9009/8)*u^5)*((945/8)*v^1 + (-3465/4)*v^3 + (9009/8)*v^5)*(2*a^2*((1-u^2)*(1-v^2))^0 + -1*a^0*((1-u^2)*(1-v^2))^1) +
      (1/75600)*((945/8)*u^0 + (-10395/4)*u^2 + (45045/8)*u^4)*((945/8)*v^0 + (-10395/4)*v^2 + (45045/8)*v^4)*(4*a^3*((1-u^2)*(1-v^2))^0 + -3*a^1*((1-u^2)*(1-v^2))^1) +
      (1/3326400)*((-10395/2)*u^1 + (45045/2)*u^3)*((-10395/2)*v^1 + (45045/2)*v^3)*(8*a^4*((1-u^2)*(1-v^2))^0 + -8*a^2*((1-u^2)*(1-v^2))^1 + 1*a^0*((1-u^2)*(1-v^2))^2) +
      (1/119750400)*((-10395/2)*u^0 + (135135/2)*u^2)*((-10395/2)*v^0 + (135135/2)*v^2)*(16*a^5*((1-u^2)*(1-v^2))^0 + -20*a^3*((1-u^2)*(1-v^2))^1 + 5*a^1*((1-u^2)*(1-v^2))^2) +
      (1/3113510400)*(135135*u^1)*(135135*v^1)*(32*a^6*((1-u^2)*(1-v^2))^0 + -48*a^4*((1-u^2)*(1-v^2))^1 + 18*a^2*((1-u^2)*(1-v^2))^2 + -1*a^0*((1-u^2)*(1-v^2))^3) +
      (1/43589145600)*(135135*u^0)*(135135*v^0)*(64*a^7*((1-u^2)*(1-v^2))^0 + -112*a^5*((1-u^2)*(1-v^2))^1 + 56*a^3*((1-u^2)*(1-v^2))^2 + -7*a^1*((1-u^2)*(1-v^2))^3) := by
  ring



theorem addition8 (u v a : ℝ) : ((35/128)*(u*v+a)^0 + (-315/32)*(u*v+a)^2 + (3465/64)*(u*v+a)^4 + (-3003/32)*(u*v+a)^6 + (6435/128)*(u*v+a)^8) =
      1*((35/128)*u^0 + (-315/32)*u^2 + (3465/64)*u^4 + (-3003/32)*u^6 + (6435/128)*u^8)*((35/128)*v^0 + (-315/32)*v^2 + (3465/64)*v^4 + (-3003/32)*v^6 + (6435/128)*v^8)*1 +
      (1/36)*((-315/16)*u^1 + (3465/16)*u^3 + (-9009/16)*u^5 + (6435/16)*u^7)*((-315/16)*v^1 + (3465/16)*v^3 + (-9009/16)*v^5 + (6435/16)*v^7)*(1*a^1*((1-u^2)*(1-v^2))^0) +
      (1/2520)*((-315/16)*u^0 + (10395/16)*u^2 + (-45045/16)*u^4 + (45045/16)*u^6)*((-315/16)*v^0 + (10395/16)*v^2 + (-45045/16)*v^4 + (45045/16)*v^6)*(2*a^2*((1-u^2)*(1-v^2))^0 + -1*a^0*((1-u^2)*(1-v^2))^1) +
      (1/166320)*((10395/8)*u^1 + (-45045/4)*u^3 + (135135/8)*u^5)*((10395/8)*v^1 + (-45045/4)*v^3 + (135135/8)*v^5)*(4*a^3*((1-u^2)*(1-v^2))^0 + -3*a^1*((1-u^2)*(1-v^2))^1) +
      (1/9979200)*((10395/8)*u^0 + (-135135/4)*u^2 + (675675/8)*u^4)*((10395/8)*v^0 + (-135135/4)*v^2 + (675675/8)*v^4)*(8*a^4*((1-u^2)*(1-v^2))^0 + -8*a^2*((1-u^2)*(1-v^2))^1 + 1*a^0*((1-u^2)*(1-v^2))^2) +
      (1/518918400)*((-135135/2)*u^1 + (675675/2)*u^3)*((-135135/2)*v^1 + (675675/2)*v^3)*(16*a^5*((1-u^2)*(1-v^2))^0 + -20*a^3*((1-u^2)*(1-v^2))^1 + 5*a^1*((1-u^2)*(1-v^2))^2) +
      (1/21794572800)*((-135135/2)*u^0 + (2027025/2)*u^2)*((-135135/2)*v^0 + (2027025/2)*v^2)*(32*a^6*((1-u^2)*(1-v^2))^0 + -48*a^4*((1-u^2)*(1-v^2))^1 + 18*a^2*((1-u^2)*(1-v^2))^2 + -1*a^0*((1-u^2)*(1-v^2))^3) +
      (1/653837184000)*(2027025*u^1)*(2027025*v^1)*(64*a^7*((1-u^2)*(1-v^2))^0 + -112*a^5*((1-u^2)*(1-v^2))^1 + 56*a^3*((1-u^2)*(1-v^2))^2 + -7*a^1*((1-u^2)*(1-v^2))^3) +
      (1/10461394944000)*(2027025*u^0)*(2027025*v^0)*(128*a^8*((1-u^2)*(1-v^2))^0 + -256*a^6*((1-u^2)*(1-v^2))^1 + 160*a^4*((1-u^2)*(1-v^2))^2 + -32*a^2*((1-u^2)*(1-v^2))^3 + 1*a^0*((1-u^2)*(1-v^2))^4) := by
  ring



def p1 (x : ℝ) : ℝ := (1*x^1)

def amp1m0 (x : ℝ) : ℝ := (1*x^1)
def amp1m1 (x : ℝ) : ℝ := (1*x^0)

theorem expand1 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p1 ⟪x,y⟫ =
      1 * amp1m0 (x 0) * amp1m0 (y 0) * phase 0 x y +
      1 * amp1m1 (x 0) * amp1m1 (y 0) * phase 1 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy]
  exact addition1 (x 0) (y 0) (planar x y)

theorem p1_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p1 (gram Y i j)) :=
  ((phase_psd Y 0 amp1m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp1m1 (by norm_num : (0:ℝ) ≤ 1))).congr
    (fun i j => expand1 (hy.2 i) (hy.2 j))

def p2 (x : ℝ) : ℝ := ((-1/2)*x^0 + (3/2)*x^2)

def amp2m0 (x : ℝ) : ℝ := ((-1/2)*x^0 + (3/2)*x^2)
def amp2m1 (x : ℝ) : ℝ := (3*x^1)
def amp2m2 (x : ℝ) : ℝ := (3*x^0)

theorem expand2 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p2 ⟪x,y⟫ =
      1 * amp2m0 (x 0) * amp2m0 (y 0) * phase 0 x y +
      (1/3) * amp2m1 (x 0) * amp2m1 (y 0) * phase 1 x y +
      (1/12) * amp2m2 (x 0) * amp2m2 (y 0) * phase 2 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy, phase2 hx hy]
  exact addition2 (x 0) (y 0) (planar x y)

theorem p2_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p2 (gram Y i j)) :=
  (((phase_psd Y 0 amp2m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp2m1 (by norm_num : (0:ℝ) ≤ (1/3)))).add
    (phase_psd Y 2 amp2m2 (by norm_num : (0:ℝ) ≤ (1/12)))).congr
    (fun i j => expand2 (hy.2 i) (hy.2 j))

def p3 (x : ℝ) : ℝ := ((-3/2)*x^1 + (5/2)*x^3)

def amp3m0 (x : ℝ) : ℝ := ((-3/2)*x^1 + (5/2)*x^3)
def amp3m1 (x : ℝ) : ℝ := ((-3/2)*x^0 + (15/2)*x^2)
def amp3m2 (x : ℝ) : ℝ := (15*x^1)
def amp3m3 (x : ℝ) : ℝ := (15*x^0)

theorem expand3 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p3 ⟪x,y⟫ =
      1 * amp3m0 (x 0) * amp3m0 (y 0) * phase 0 x y +
      (1/6) * amp3m1 (x 0) * amp3m1 (y 0) * phase 1 x y +
      (1/60) * amp3m2 (x 0) * amp3m2 (y 0) * phase 2 x y +
      (1/360) * amp3m3 (x 0) * amp3m3 (y 0) * phase 3 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy, phase2 hx hy, phase3 hx hy]
  exact addition3 (x 0) (y 0) (planar x y)

theorem p3_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p3 (gram Y i j)) :=
  ((((phase_psd Y 0 amp3m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp3m1 (by norm_num : (0:ℝ) ≤ (1/6)))).add
    (phase_psd Y 2 amp3m2 (by norm_num : (0:ℝ) ≤ (1/60)))).add
    (phase_psd Y 3 amp3m3 (by norm_num : (0:ℝ) ≤ (1/360)))).congr
    (fun i j => expand3 (hy.2 i) (hy.2 j))

def p4 (x : ℝ) : ℝ := ((3/8)*x^0 + (-15/4)*x^2 + (35/8)*x^4)

def amp4m0 (x : ℝ) : ℝ := ((3/8)*x^0 + (-15/4)*x^2 + (35/8)*x^4)
def amp4m1 (x : ℝ) : ℝ := ((-15/2)*x^1 + (35/2)*x^3)
def amp4m2 (x : ℝ) : ℝ := ((-15/2)*x^0 + (105/2)*x^2)
def amp4m3 (x : ℝ) : ℝ := (105*x^1)
def amp4m4 (x : ℝ) : ℝ := (105*x^0)

theorem expand4 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p4 ⟪x,y⟫ =
      1 * amp4m0 (x 0) * amp4m0 (y 0) * phase 0 x y +
      (1/10) * amp4m1 (x 0) * amp4m1 (y 0) * phase 1 x y +
      (1/180) * amp4m2 (x 0) * amp4m2 (y 0) * phase 2 x y +
      (1/2520) * amp4m3 (x 0) * amp4m3 (y 0) * phase 3 x y +
      (1/20160) * amp4m4 (x 0) * amp4m4 (y 0) * phase 4 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy, phase2 hx hy, phase3 hx hy, phase4 hx hy]
  exact addition4 (x 0) (y 0) (planar x y)

theorem p4_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p4 (gram Y i j)) :=
  (((((phase_psd Y 0 amp4m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp4m1 (by norm_num : (0:ℝ) ≤ (1/10)))).add
    (phase_psd Y 2 amp4m2 (by norm_num : (0:ℝ) ≤ (1/180)))).add
    (phase_psd Y 3 amp4m3 (by norm_num : (0:ℝ) ≤ (1/2520)))).add
    (phase_psd Y 4 amp4m4 (by norm_num : (0:ℝ) ≤ (1/20160)))).congr
    (fun i j => expand4 (hy.2 i) (hy.2 j))

def p5 (x : ℝ) : ℝ := ((15/8)*x^1 + (-35/4)*x^3 + (63/8)*x^5)

def amp5m0 (x : ℝ) : ℝ := ((15/8)*x^1 + (-35/4)*x^3 + (63/8)*x^5)
def amp5m1 (x : ℝ) : ℝ := ((15/8)*x^0 + (-105/4)*x^2 + (315/8)*x^4)
def amp5m2 (x : ℝ) : ℝ := ((-105/2)*x^1 + (315/2)*x^3)
def amp5m3 (x : ℝ) : ℝ := ((-105/2)*x^0 + (945/2)*x^2)
def amp5m4 (x : ℝ) : ℝ := (945*x^1)
def amp5m5 (x : ℝ) : ℝ := (945*x^0)

theorem expand5 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p5 ⟪x,y⟫ =
      1 * amp5m0 (x 0) * amp5m0 (y 0) * phase 0 x y +
      (1/15) * amp5m1 (x 0) * amp5m1 (y 0) * phase 1 x y +
      (1/420) * amp5m2 (x 0) * amp5m2 (y 0) * phase 2 x y +
      (1/10080) * amp5m3 (x 0) * amp5m3 (y 0) * phase 3 x y +
      (1/181440) * amp5m4 (x 0) * amp5m4 (y 0) * phase 4 x y +
      (1/1814400) * amp5m5 (x 0) * amp5m5 (y 0) * phase 5 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy, phase2 hx hy, phase3 hx hy, phase4 hx hy, phase5 hx hy]
  exact addition5 (x 0) (y 0) (planar x y)

theorem p5_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p5 (gram Y i j)) :=
  ((((((phase_psd Y 0 amp5m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp5m1 (by norm_num : (0:ℝ) ≤ (1/15)))).add
    (phase_psd Y 2 amp5m2 (by norm_num : (0:ℝ) ≤ (1/420)))).add
    (phase_psd Y 3 amp5m3 (by norm_num : (0:ℝ) ≤ (1/10080)))).add
    (phase_psd Y 4 amp5m4 (by norm_num : (0:ℝ) ≤ (1/181440)))).add
    (phase_psd Y 5 amp5m5 (by norm_num : (0:ℝ) ≤ (1/1814400)))).congr
    (fun i j => expand5 (hy.2 i) (hy.2 j))

def p6 (x : ℝ) : ℝ := ((-5/16)*x^0 + (105/16)*x^2 + (-315/16)*x^4 + (231/16)*x^6)

def amp6m0 (x : ℝ) : ℝ := ((-5/16)*x^0 + (105/16)*x^2 + (-315/16)*x^4 + (231/16)*x^6)
def amp6m1 (x : ℝ) : ℝ := ((105/8)*x^1 + (-315/4)*x^3 + (693/8)*x^5)
def amp6m2 (x : ℝ) : ℝ := ((105/8)*x^0 + (-945/4)*x^2 + (3465/8)*x^4)
def amp6m3 (x : ℝ) : ℝ := ((-945/2)*x^1 + (3465/2)*x^3)
def amp6m4 (x : ℝ) : ℝ := ((-945/2)*x^0 + (10395/2)*x^2)
def amp6m5 (x : ℝ) : ℝ := (10395*x^1)
def amp6m6 (x : ℝ) : ℝ := (10395*x^0)

theorem expand6 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p6 ⟪x,y⟫ =
      1 * amp6m0 (x 0) * amp6m0 (y 0) * phase 0 x y +
      (1/21) * amp6m1 (x 0) * amp6m1 (y 0) * phase 1 x y +
      (1/840) * amp6m2 (x 0) * amp6m2 (y 0) * phase 2 x y +
      (1/30240) * amp6m3 (x 0) * amp6m3 (y 0) * phase 3 x y +
      (1/907200) * amp6m4 (x 0) * amp6m4 (y 0) * phase 4 x y +
      (1/19958400) * amp6m5 (x 0) * amp6m5 (y 0) * phase 5 x y +
      (1/239500800) * amp6m6 (x 0) * amp6m6 (y 0) * phase 6 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy, phase2 hx hy, phase3 hx hy, phase4 hx hy, phase5 hx hy, phase6 hx hy]
  exact addition6 (x 0) (y 0) (planar x y)

theorem p6_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p6 (gram Y i j)) :=
  (((((((phase_psd Y 0 amp6m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp6m1 (by norm_num : (0:ℝ) ≤ (1/21)))).add
    (phase_psd Y 2 amp6m2 (by norm_num : (0:ℝ) ≤ (1/840)))).add
    (phase_psd Y 3 amp6m3 (by norm_num : (0:ℝ) ≤ (1/30240)))).add
    (phase_psd Y 4 amp6m4 (by norm_num : (0:ℝ) ≤ (1/907200)))).add
    (phase_psd Y 5 amp6m5 (by norm_num : (0:ℝ) ≤ (1/19958400)))).add
    (phase_psd Y 6 amp6m6 (by norm_num : (0:ℝ) ≤ (1/239500800)))).congr
    (fun i j => expand6 (hy.2 i) (hy.2 j))

def p7 (x : ℝ) : ℝ := ((-35/16)*x^1 + (315/16)*x^3 + (-693/16)*x^5 + (429/16)*x^7)

def amp7m0 (x : ℝ) : ℝ := ((-35/16)*x^1 + (315/16)*x^3 + (-693/16)*x^5 + (429/16)*x^7)
def amp7m1 (x : ℝ) : ℝ := ((-35/16)*x^0 + (945/16)*x^2 + (-3465/16)*x^4 + (3003/16)*x^6)
def amp7m2 (x : ℝ) : ℝ := ((945/8)*x^1 + (-3465/4)*x^3 + (9009/8)*x^5)
def amp7m3 (x : ℝ) : ℝ := ((945/8)*x^0 + (-10395/4)*x^2 + (45045/8)*x^4)
def amp7m4 (x : ℝ) : ℝ := ((-10395/2)*x^1 + (45045/2)*x^3)
def amp7m5 (x : ℝ) : ℝ := ((-10395/2)*x^0 + (135135/2)*x^2)
def amp7m6 (x : ℝ) : ℝ := (135135*x^1)
def amp7m7 (x : ℝ) : ℝ := (135135*x^0)

theorem expand7 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p7 ⟪x,y⟫ =
      1 * amp7m0 (x 0) * amp7m0 (y 0) * phase 0 x y +
      (1/28) * amp7m1 (x 0) * amp7m1 (y 0) * phase 1 x y +
      (1/1512) * amp7m2 (x 0) * amp7m2 (y 0) * phase 2 x y +
      (1/75600) * amp7m3 (x 0) * amp7m3 (y 0) * phase 3 x y +
      (1/3326400) * amp7m4 (x 0) * amp7m4 (y 0) * phase 4 x y +
      (1/119750400) * amp7m5 (x 0) * amp7m5 (y 0) * phase 5 x y +
      (1/3113510400) * amp7m6 (x 0) * amp7m6 (y 0) * phase 6 x y +
      (1/43589145600) * amp7m7 (x 0) * amp7m7 (y 0) * phase 7 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy, phase2 hx hy, phase3 hx hy, phase4 hx hy, phase5 hx hy, phase6 hx hy, phase7 hx hy]
  exact addition7 (x 0) (y 0) (planar x y)

theorem p7_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p7 (gram Y i j)) :=
  ((((((((phase_psd Y 0 amp7m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp7m1 (by norm_num : (0:ℝ) ≤ (1/28)))).add
    (phase_psd Y 2 amp7m2 (by norm_num : (0:ℝ) ≤ (1/1512)))).add
    (phase_psd Y 3 amp7m3 (by norm_num : (0:ℝ) ≤ (1/75600)))).add
    (phase_psd Y 4 amp7m4 (by norm_num : (0:ℝ) ≤ (1/3326400)))).add
    (phase_psd Y 5 amp7m5 (by norm_num : (0:ℝ) ≤ (1/119750400)))).add
    (phase_psd Y 6 amp7m6 (by norm_num : (0:ℝ) ≤ (1/3113510400)))).add
    (phase_psd Y 7 amp7m7 (by norm_num : (0:ℝ) ≤ (1/43589145600)))).congr
    (fun i j => expand7 (hy.2 i) (hy.2 j))

def p8 (x : ℝ) : ℝ := ((35/128)*x^0 + (-315/32)*x^2 + (3465/64)*x^4 + (-3003/32)*x^6 + (6435/128)*x^8)

def amp8m0 (x : ℝ) : ℝ := ((35/128)*x^0 + (-315/32)*x^2 + (3465/64)*x^4 + (-3003/32)*x^6 + (6435/128)*x^8)
def amp8m1 (x : ℝ) : ℝ := ((-315/16)*x^1 + (3465/16)*x^3 + (-9009/16)*x^5 + (6435/16)*x^7)
def amp8m2 (x : ℝ) : ℝ := ((-315/16)*x^0 + (10395/16)*x^2 + (-45045/16)*x^4 + (45045/16)*x^6)
def amp8m3 (x : ℝ) : ℝ := ((10395/8)*x^1 + (-45045/4)*x^3 + (135135/8)*x^5)
def amp8m4 (x : ℝ) : ℝ := ((10395/8)*x^0 + (-135135/4)*x^2 + (675675/8)*x^4)
def amp8m5 (x : ℝ) : ℝ := ((-135135/2)*x^1 + (675675/2)*x^3)
def amp8m6 (x : ℝ) : ℝ := ((-135135/2)*x^0 + (2027025/2)*x^2)
def amp8m7 (x : ℝ) : ℝ := (2027025*x^1)
def amp8m8 (x : ℝ) : ℝ := (2027025*x^0)

theorem expand8 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p8 ⟪x,y⟫ =
      1 * amp8m0 (x 0) * amp8m0 (y 0) * phase 0 x y +
      (1/36) * amp8m1 (x 0) * amp8m1 (y 0) * phase 1 x y +
      (1/2520) * amp8m2 (x 0) * amp8m2 (y 0) * phase 2 x y +
      (1/166320) * amp8m3 (x 0) * amp8m3 (y 0) * phase 3 x y +
      (1/9979200) * amp8m4 (x 0) * amp8m4 (y 0) * phase 4 x y +
      (1/518918400) * amp8m5 (x 0) * amp8m5 (y 0) * phase 5 x y +
      (1/21794572800) * amp8m6 (x 0) * amp8m6 (y 0) * phase 6 x y +
      (1/653837184000) * amp8m7 (x 0) * amp8m7 (y 0) * phase 7 x y +
      (1/10461394944000) * amp8m8 (x 0) * amp8m8 (y 0) * phase 8 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy, phase2 hx hy, phase3 hx hy, phase4 hx hy, phase5 hx hy, phase6 hx hy, phase7 hx hy, phase8 hx hy]
  exact addition8 (x 0) (y 0) (planar x y)

theorem p8_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p8 (gram Y i j)) :=
  (((((((((phase_psd Y 0 amp8m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp8m1 (by norm_num : (0:ℝ) ≤ (1/36)))).add
    (phase_psd Y 2 amp8m2 (by norm_num : (0:ℝ) ≤ (1/2520)))).add
    (phase_psd Y 3 amp8m3 (by norm_num : (0:ℝ) ≤ (1/166320)))).add
    (phase_psd Y 4 amp8m4 (by norm_num : (0:ℝ) ≤ (1/9979200)))).add
    (phase_psd Y 5 amp8m5 (by norm_num : (0:ℝ) ≤ (1/518918400)))).add
    (phase_psd Y 6 amp8m6 (by norm_num : (0:ℝ) ≤ (1/21794572800)))).add
    (phase_psd Y 7 amp8m7 (by norm_num : (0:ℝ) ≤ (1/653837184000)))).add
    (phase_psd Y 8 amp8m8 (by norm_num : (0:ℝ) ≤ (1/10461394944000)))).congr
    (fun i j => expand8 (hy.2 i) (hy.2 j))

end T17.Separation
