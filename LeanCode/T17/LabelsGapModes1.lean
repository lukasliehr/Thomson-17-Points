import T17.LabelsGapModes
namespace T17.Separation
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

namespace Gap01

def H : ℕ → ℝ
  | 0 => (8664710283361/10000000000000)
  | 1 => (3063980377709/5000000000000)
  | 2 => (3946515530253/10000000000000)
  | 3 => (2262418510209/10000000000000)
  | 4 => (1100209623541/10000000000000)
  | 5 => (104336375641/2500000000000)
  | 6 => (18275659159/2000000000000)
  | 9 => (9761976253/5000000000000)
  | 10 => (9073194883/5000000000000)
  | 11 => (9927635379/10000000000000)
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

end Gap01


namespace Gap02

def H : ℕ → ℝ
  | 0 => (8665954967541/10000000000000)
  | 1 => (6131194525727/10000000000000)
  | 2 => (987809941599/2500000000000)
  | 3 => (453372555421/2000000000000)
  | 4 => (552195216829/5000000000000)
  | 5 => (104914290613/2500000000000)
  | 6 => (18561107233/2000000000000)
  | 9 => (19097517279/10000000000000)
  | 10 => (18200851769/10000000000000)
  | 11 => (9807137111/10000000000000)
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

end Gap02


namespace Gap03

def H : ℕ → ℝ
  | 0 => (1733497689979/2000000000000)
  | 1 => (3067654362307/5000000000000)
  | 2 => (197856796887/500000000000)
  | 3 => (2272593821287/10000000000000)
  | 4 => (1109326561061/10000000000000)
  | 5 => (211170200093/5000000000000)
  | 6 => (47068710693/5000000000000)
  | 9 => (2353670607/1250000000000)
  | 10 => (9147317197/5000000000000)
  | 11 => (77940841/80000000000)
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

end Gap03


namespace Gap04

def H : ℕ → ℝ
  | 0 => (2167148362029/2500000000000)
  | 1 => (3069122056099/5000000000000)
  | 2 => (1980801970431/5000000000000)
  | 3 => (227694372117/1000000000000)
  | 4 => (139151869469/1250000000000)
  | 5 => (212166686681/5000000000000)
  | 6 => (95367154599/10000000000000)
  | 9 => (4562108791/2500000000000)
  | 10 => (1125993889/625000000000)
  | 11 => (4672081717/5000000000000)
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

end Gap04


namespace Gap05

def H : ℕ → ℝ
  | 0 => (1083850386223/1250000000000)
  | 1 => (3072117674471/5000000000000)
  | 2 => (79406801921/200000000000)
  | 3 => (114279493203/500000000000)
  | 4 => (1120489767989/10000000000000)
  | 5 => (428171148203/10000000000000)
  | 6 => (24315562271/2500000000000)
  | 9 => (17718553861/10000000000000)
  | 10 => (17888859981/10000000000000)
  | 11 => (4493306647/5000000000000)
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

end Gap05

end
end T17.Separation
