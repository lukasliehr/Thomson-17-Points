import T17.LabelsGapModes
namespace T17.Separation
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

namespace Gap11

def H : ℕ → ℝ
  | 0 => (271149157547/312500000000)
  | 1 => (6160748663559/10000000000000)
  | 2 => (3994213326641/10000000000000)
  | 3 => (28872590773/125000000000)
  | 4 => (71231591731/625000000000)
  | 5 => (219119180799/5000000000000)
  | 6 => (20264781157/2000000000000)
  | 9 => (2141382391/1250000000000)
  | 10 => (17675804257/10000000000000)
  | 11 => (258497151/312500000000)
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

end Gap11


namespace Gap12

def H : ℕ → ℝ
  | 0 => (8678072435519/10000000000000)
  | 1 => (3082207005277/5000000000000)
  | 2 => (799836443903/2000000000000)
  | 3 => (2314933860299/10000000000000)
  | 4 => (571721973607/5000000000000)
  | 5 => (440326802721/10000000000000)
  | 6 => (50847200079/5000000000000)
  | 9 => (2205665267/1250000000000)
  | 10 => (18104057767/10000000000000)
  | 11 => (1728746347/2000000000000)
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

end Gap12


namespace Gap13

def H : ℕ → ℝ
  | 0 => (8678197203793/10000000000000)
  | 1 => (1541209970753/2500000000000)
  | 2 => (3999600088777/10000000000000)
  | 3 => (1157731993461/5000000000000)
  | 4 => (1143512887151/10000000000000)
  | 5 => (440391506821/10000000000000)
  | 6 => (101310454789/10000000000000)
  | 9 => (3620300827/2000000000000)
  | 10 => (18364718437/10000000000000)
  | 11 => (17466271/19531250000)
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

end Gap13


namespace Gap14

def H : ℕ → ℝ
  | 0 => (4338653771087/5000000000000)
  | 1 => (24650191927/40000000000)
  | 2 => (199794201231/500000000000)
  | 3 => (2311914608817/10000000000000)
  | 4 => (569999510109/5000000000000)
  | 5 => (438608236923/10000000000000)
  | 6 => (99830343401/10000000000000)
  | 9 => (19032481029/10000000000000)
  | 10 => (9434522387/5000000000000)
  | 11 => (957638101/1000000000000)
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

end Gap14


namespace Gap15

def H : ℕ → ℝ
  | 0 => (8674671129317/10000000000000)
  | 1 => (6155660601747/10000000000000)
  | 2 => (3985568170259/10000000000000)
  | 3 => (2302029816041/10000000000000)
  | 4 => (226151910427/2000000000000)
  | 5 => (54200458703/1250000000000)
  | 6 => (12077149069/1250000000000)
  | 9 => (20213138799/10000000000000)
  | 10 => (596752557/312500000000)
  | 11 => (10195599977/10000000000000)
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

end Gap15

end
end T17.Separation
