import T17.LabelsSides

/-! Exact denominator-free dependence on the three variables of C03.
The remaining scalar denominators are positive rational constants. -/
namespace T17.Separation
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def polynomialCost (h : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (t : ℝ) :=
  ((((((w 1 0)^2 * ((1+t)/2)^1 * ((1-t)/2)^0/(2*(h 1*1))) + (0^2/(2*(h 1*1)))) + (((w 2 0)^2 * ((1+t)/2)^2 * ((1-t)/2)^0/(2*(h 2*1))) + ((0^2/(2*(h 2*(1/3)))) + ((w 2 2)^2 * ((1+t)/2)^2 * ((1-t)/2)^2/(2*(h 2*(1/12))))))) + (((((w 3 0)^2 * ((1+t)/2)^3 * ((1-t)/2)^0/(2*(h 3*1))) + (0^2/(2*(h 3*(1/6))))) + (((w 3 2)^2 * ((1+t)/2)^3 * ((1-t)/2)^2/(2*(h 3*(1/60)))) + (0^2/(2*(h 3*(1/360)))))) + ((((w 4 0)^2 * ((1+t)/2)^4 * ((1-t)/2)^0/(2*(h 4*1))) + (0^2/(2*(h 4*(1/10))))) + (((w 4 2)^2 * ((1+t)/2)^4 * ((1-t)/2)^2/(2*(h 4*(1/180)))) + ((0^2/(2*(h 4*(1/2520)))) + ((w 4 4)^2 * ((1+t)/2)^4 * ((1-t)/2)^4/(2*(h 4*(1/20160))))))))) + ((((((w 5 0)^2 * ((1+t)/2)^5 * ((1-t)/2)^0/(2*(h 5*1))) + ((0^2/(2*(h 5*(1/15)))) + ((w 5 2)^2 * ((1+t)/2)^5 * ((1-t)/2)^2/(2*(h 5*(1/420)))))) + ((0^2/(2*(h 5*(1/10080)))) + (((w 5 4)^2 * ((1+t)/2)^5 * ((1-t)/2)^4/(2*(h 5*(1/181440)))) + (0^2/(2*(h 5*(1/1814400))))))) + ((((w 6 0)^2 * ((1+t)/2)^6 * ((1-t)/2)^0/(2*(h 6*1))) + ((0^2/(2*(h 6*(1/21)))) + ((w 6 2)^2 * ((1+t)/2)^6 * ((1-t)/2)^2/(2*(h 6*(1/840)))))) + (((0^2/(2*(h 6*(1/30240)))) + ((w 6 4)^2 * ((1+t)/2)^6 * ((1-t)/2)^4/(2*(h 6*(1/907200))))) + ((0^2/(2*(h 6*(1/19958400)))) + ((w 6 6)^2 * ((1+t)/2)^6 * ((1-t)/2)^6/(2*(h 6*(1/239500800)))))))) + ((((((w 9 0)^2 * ((1+t)/2)^9 * ((1-t)/2)^0/(2*(h 9*1))) + (0^2/(2*(h 9*(1/45))))) + (((w 9 2)^2 * ((1+t)/2)^9 * ((1-t)/2)^2/(2*(h 9*(1/3960)))) + ((0^2/(2*(h 9*(1/332640)))) + ((w 9 4)^2 * ((1+t)/2)^9 * ((1-t)/2)^4/(2*(h 9*(1/25945920))))))) + (((0^2/(2*(h 9*(1/1816214400)))) + ((w 9 6)^2 * ((1+t)/2)^9 * ((1-t)/2)^6/(2*(h 9*(1/108972864000))))) + ((0^2/(2*(h 9*(1/5230697472000)))) + (((w 9 8)^2 * ((1+t)/2)^9 * ((1-t)/2)^8/(2*(h 9*(1/177843714048000)))) + (0^2/(2*(h 9*(1/3201186852864000)))))))) + ((((((w 10 0)^2 * ((1+t)/2)^10 * ((1-t)/2)^0/(2*(h 10*1))) + (0^2/(2*(h 10*(1/55))))) + (((w 10 2)^2 * ((1+t)/2)^10 * ((1-t)/2)^2/(2*(h 10*(1/5940)))) + ((0^2/(2*(h 10*(1/617760)))) + ((w 10 4)^2 * ((1+t)/2)^10 * ((1-t)/2)^4/(2*(h 10*(1/60540480))))))) + (((0^2/(2*(h 10*(1/5448643200)))) + (((w 10 6)^2 * ((1+t)/2)^10 * ((1-t)/2)^6/(2*(h 10*(1/435891456000)))) + (0^2/(2*(h 10*(1/29640619008000)))))) + (((w 10 8)^2 * ((1+t)/2)^10 * ((1-t)/2)^8/(2*(h 10*(1/1600593426432000)))) + ((0^2/(2*(h 10*(1/60822550204416000)))) + ((w 10 10)^2 * ((1+t)/2)^10 * ((1-t)/2)^10/(2*(h 10*(1/1216451004088320000)))))))) + (((((w 11 0)^2 * ((1+t)/2)^11 * ((1-t)/2)^0/(2*(h 11*1))) + ((0^2/(2*(h 11*(1/66)))) + ((w 11 2)^2 * ((1+t)/2)^11 * ((1-t)/2)^2/(2*(h 11*(1/8580)))))) + ((0^2/(2*(h 11*(1/1081080)))) + (((w 11 4)^2 * ((1+t)/2)^11 * ((1-t)/2)^4/(2*(h 11*(1/129729600)))) + (0^2/(2*(h 11*(1/14529715200))))))) + ((((w 11 6)^2 * ((1+t)/2)^11 * ((1-t)/2)^6/(2*(h 11*(1/1482030950400)))) + ((0^2/(2*(h 11*(1/133382785536000)))) + ((w 11 8)^2 * ((1+t)/2)^11 * ((1-t)/2)^8/(2*(h 11*(1/10137091700736000)))))) + ((0^2/(2*(h 11*(1/608225502044160000)))) + (((w 11 10)^2 * ((1+t)/2)^11 * ((1-t)/2)^10/(2*(h 11*(1/25545471085854720000)))) + (0^2/(2*(h 11*(1/562000363888803840000))))))))))))

def polynomialLinear (w : ℕ → ℕ → ℝ) (t r s : ℝ) :=
  ((((w 1 0/4 * mode1m0 (axisA r s) (axisB r s) (1+t) (1-t) + 0) + (w 2 0/32 * mode2m0 (axisA r s) (axisB r s) (1+t) (1-t) + (0 + w 2 2/32 * mode2m2 (axisA r s) (axisB r s) (1+t) (1-t)))) + (((w 3 0/128 * mode3m0 (axisA r s) (axisB r s) (1+t) (1-t) + 0) + (w 3 2/128 * mode3m2 (axisA r s) (axisB r s) (1+t) (1-t) + 0)) + ((w 4 0/2048 * mode4m0 (axisA r s) (axisB r s) (1+t) (1-t) + 0) + (w 4 2/1024 * mode4m2 (axisA r s) (axisB r s) (1+t) (1-t) + (0 + w 4 4/1024 * mode4m4 (axisA r s) (axisB r s) (1+t) (1-t)))))) + ((((w 5 0/8192 * mode5m0 (axisA r s) (axisB r s) (1+t) (1-t) + (0 + w 5 2/4096 * mode5m2 (axisA r s) (axisB r s) (1+t) (1-t))) + (0 + (w 5 4/4096 * mode5m4 (axisA r s) (axisB r s) (1+t) (1-t) + 0))) + ((w 6 0/65536 * mode6m0 (axisA r s) (axisB r s) (1+t) (1-t) + (0 + w 6 2/65536 * mode6m2 (axisA r s) (axisB r s) (1+t) (1-t))) + ((0 + w 6 4/32768 * mode6m4 (axisA r s) (axisB r s) (1+t) (1-t)) + (0 + w 6 6/32768 * mode6m6 (axisA r s) (axisB r s) (1+t) (1-t))))) + ((((w 9 0/33554432 * mode9m0 (axisA r s) (axisB r s) (1+t) (1-t) + 0) + (w 9 2/8388608 * mode9m2 (axisA r s) (axisB r s) (1+t) (1-t) + (0 + w 9 4/8388608 * mode9m4 (axisA r s) (axisB r s) (1+t) (1-t)))) + ((0 + w 9 6/4194304 * mode9m6 (axisA r s) (axisB r s) (1+t) (1-t)) + (0 + (w 9 8/4194304 * mode9m8 (axisA r s) (axisB r s) (1+t) (1-t) + 0)))) + ((((w 10 0/268435456 * mode10m0 (axisA r s) (axisB r s) (1+t) (1-t) + 0) + (w 10 2/268435456 * mode10m2 (axisA r s) (axisB r s) (1+t) (1-t) + (0 + w 10 4/67108864 * mode10m4 (axisA r s) (axisB r s) (1+t) (1-t)))) + ((0 + (w 10 6/67108864 * mode10m6 (axisA r s) (axisB r s) (1+t) (1-t) + 0)) + (w 10 8/33554432 * mode10m8 (axisA r s) (axisB r s) (1+t) (1-t) + (0 + w 10 10/33554432 * mode10m10 (axisA r s) (axisB r s) (1+t) (1-t))))) + (((w 11 0/1073741824 * mode11m0 (axisA r s) (axisB r s) (1+t) (1-t) + (0 + w 11 2/1073741824 * mode11m2 (axisA r s) (axisB r s) (1+t) (1-t))) + (0 + (w 11 4/268435456 * mode11m4 (axisA r s) (axisB r s) (1+t) (1-t) + 0))) + ((w 11 6/268435456 * mode11m6 (axisA r s) (axisB r s) (1+t) (1-t) + (0 + w 11 8/134217728 * mode11m8 (axisA r s) (axisB r s) (1+t) (1-t))) + (0 + (w 11 10/134217728 * mode11m10 (axisA r s) (axisB r s) (1+t) (1-t) + 0))))))))

namespace Gap00

def H : ℕ → ℝ
  | 0 => (8663096222521/10000000000000)
  | 1 => (6123702653937/10000000000000)
  | 2 => (788118256379/2000000000000)
  | 3 => (2256789395483/10000000000000)
  | 4 => (547603967739/5000000000000)
  | 5 => (8289499237/200000000000)
  | 6 => (89950238103/10000000000000)
  | 9 => (19585857699/10000000000000)
  | 10 => (17724754157/10000000000000)
  | 11 => (9725579471/10000000000000)
  | _ => 0

def concrete : AnchorWitness where
  c := witness.c
  base t := 105 * H 0 - 15/2 * (minor 1 - H 0) - polynomialCost H coefficient t
  lin := polynomialLinear coefficient

theorem base_match (t : ℝ) (hl : -1 < t) (hu : t < 1) :
    witness.base t = concrete.base t := by
  simp only [witness,induced,concrete,H,polynomialCost,support,
    order1, order2, order3, order4, order5, order6, order9, order10, order11,cost_add,cost_atom,weight,coefficient,zero_mul,square_weight _ _ _ t hl hu]

theorem linear_match (t r s : ℝ) (hl : -1 < t) (hu : t < 1) :
    witness.lin t r s = concrete.lin t r s := by
  simp only [witness,induced,concrete,polynomialLinear,support,
    order1, order2, order3, order4, order5, order6, order9, order10, order11,linear_add,linear_atom,weight,coefficient,zero_mul,
    mode1m0_eq _ t r s hl hu,
    mode2m0_eq _ t r s hl hu,
    mode2m2_eq _ t r s hl hu,
    mode3m0_eq _ t r s hl hu,
    mode3m2_eq _ t r s hl hu,
    mode4m0_eq _ t r s hl hu,
    mode4m2_eq _ t r s hl hu,
    mode4m4_eq _ t r s hl hu,
    mode5m0_eq _ t r s hl hu,
    mode5m2_eq _ t r s hl hu,
    mode5m4_eq _ t r s hl hu,
    mode6m0_eq _ t r s hl hu,
    mode6m2_eq _ t r s hl hu,
    mode6m4_eq _ t r s hl hu,
    mode6m6_eq _ t r s hl hu,
    mode9m0_eq _ t r s hl hu,
    mode9m2_eq _ t r s hl hu,
    mode9m4_eq _ t r s hl hu,
    mode9m6_eq _ t r s hl hu,
    mode9m8_eq _ t r s hl hu,
    mode10m0_eq _ t r s hl hu,
    mode10m2_eq _ t r s hl hu,
    mode10m4_eq _ t r s hl hu,
    mode10m6_eq _ t r s hl hu,
    mode10m8_eq _ t r s hl hu,
    mode10m10_eq _ t r s hl hu,
    mode11m0_eq _ t r s hl hu,
    mode11m2_eq _ t r s hl hu,
    mode11m4_eq _ t r s hl hu,
    mode11m6_eq _ t r s hl hu,
    mode11m8_eq _ t r s hl hu,
    mode11m10_eq _ t r s hl hu]

theorem same (l f x y t : ℝ) (hl : -1 < t) (hu : t < 1) :
    price witness l f x y t = price concrete l f x y t := by
  rw [price,price, base_match t hl hu, linear_match t _ _ hl hu,
    show witness.c = concrete.c from rfl]

end Gap00

end
end T17.Separation
