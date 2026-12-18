import T17.LabelsGapModes
namespace T17.Separation
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

namespace Gap06

def H : ℕ → ℝ
  | 0 => (1084034439701/1250000000000)
  | 1 => (6148258633057/10000000000000)
  | 2 => (159053439583/400000000000)
  | 3 => (572900786541/2500000000000)
  | 4 => (562735648843/5000000000000)
  | 5 => (215355444539/5000000000000)
  | 6 => (98543771853/10000000000000)
  | 9 => (17232078927/10000000000000)
  | 10 => (8800739107/5000000000000)
  | 11 => (133650777/156250000000)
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

end Gap06


namespace Gap07

def H : ℕ → ℝ
  | 0 => (2168382229499/2500000000000)
  | 1 => (1537931522473/2500000000000)
  | 2 => (159258128177/400000000000)
  | 3 => (459359510077/2000000000000)
  | 4 => (564808035923/5000000000000)
  | 5 => (86563237957/2000000000000)
  | 6 => (99465843963/10000000000000)
  | 9 => (3392465233/2000000000000)
  | 10 => (4352189321/2500000000000)
  | 11 => (824668507/1000000000000)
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

end Gap07


namespace Gap08

def H : ℕ → ℝ
  | 0 => (2168546190089/2500000000000)
  | 1 => (6153562504637/10000000000000)
  | 2 => (3984302991247/10000000000000)
  | 3 => (1149870065261/5000000000000)
  | 4 => (282978912313/2500000000000)
  | 5 => (433893345469/10000000000000)
  | 6 => (19996312663/2000000000000)
  | 9 => (16669895293/10000000000000)
  | 10 => (17093177501/10000000000000)
  | 11 => (7907471767/10000000000000)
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

end Gap08


namespace Gap09

def H : ℕ → ℝ
  | 0 => (8674212189537/10000000000000)
  | 1 => (6153633638229/10000000000000)
  | 2 => (3984421468421/10000000000000)
  | 3 => (1149929607289/5000000000000)
  | 4 => (1132026986509/10000000000000)
  | 5 => (433949871219/10000000000000)
  | 6 => (50015071521/5000000000000)
  | 9 => (8320585391/5000000000000)
  | 10 => (213404211/125000000000)
  | 11 => (393851781/500000000000)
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

end Gap09


namespace Gap10

def H : ℕ → ℝ
  | 0 => (4337901692621/5000000000000)
  | 1 => (123161043021/200000000000)
  | 2 => (3990571452953/10000000000000)
  | 3 => (1153052895019/5000000000000)
  | 4 => (45475134547/400000000000)
  | 5 => (109154581339/2500000000000)
  | 6 => (20179945773/2000000000000)
  | 9 => (16832982479/10000000000000)
  | 10 => (3468627041/2000000000000)
  | 11 => (400782297/500000000000)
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

end Gap10

end
end T17.Separation
