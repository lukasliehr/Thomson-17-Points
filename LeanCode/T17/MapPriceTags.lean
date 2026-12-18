import T17.MapPriceGrid

/-!
One shifted outer product supplies the common-neighbor count and both
endpoint degrees. All entries of the price matrix are recovered at once.
-/
noncomputable section
open CAP T17.Labels T17.Drawing Finset
namespace T17.Maps.Walk.Price
set_option exponentiation.threshold 3000

variable {S : State} {A : Atlas} {p : Equiv.Perm Vertex} {q : Graph}

def products (z : ℕ) (k : Vertex) :=
  Nat.mul (Nat.add (col8 z k) (Nat.mul 7 (ones 136 17)))
    (Nat.add (row8 z k) (Nat.mul 7 (ones 8 17)))

def matrix (z : ℕ) :=
  Nat.sub (Nat.add (Nat.mul 35 z) (sumV (products z))) (Nat.mul 889 (ones 8 289))

def tag (q : Graph) (k i j : Vertex) :=
  ((edge q i k).toNat + 7) * ((edge q j k).toNat + 7)

theorem outer (a b : Vertex → ℕ) :
    packSum 136 17 (fun i => a (vertex i)) * packSum 8 17 (fun j => b (vertex j)) =
      plane8 (fun i j => a i * b j) := by
  simp only [plane8_eq,packSum,← Fin.sum_univ_eq_sum_range,vertex,Nat.mod_eq_of_lt (Fin.isLt _)]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by
    rw [show 8*(17*i.val+j.val) = 136*i.val+8*j.val by ring, pow_add]
    ring

theorem outer_eq (h : TrueAt S A p) (r : Reads A q p) (k : Vertex) :
    products (bytes S.M) k = plane8 (tag q k) := by
  rw [products,Nat.mul_eq,Nat.add_eq,Nat.add_eq,col_eq h r,row_eq h r]
  have a (w : ℕ) (hw : 0 < w) :
      Nat.mul 7 (ones w 17) = packSum w 17 (fun _ => 7) := by
    rw [Nat.mul_eq,ones_eq _ _ hw,packSum_const w 17 7]
  rw [a _ (by decide),a _ (by decide),← packSum_add,← packSum_add]
  exact outer (fun i => (edge q i k).toNat+7) (fun j => (edge q j k).toNat+7)

theorem shifted_sum (q : Graph) (i j : Vertex) (hi : 4 ≤ Rank.degree q i)
    (hj : 4 ≤ Rank.degree q j) :
    35 * (edge q i j).toNat + ∑ k, tag q k i j = Rank.pairType q i j + 889 := by
  have he (u v : Bool) : (u.toNat+7)*(v.toNat+7) =
      (u && v).toNat + 7*u.toNat + 7*v.toNat + 49 := by cases u <;> cases v <;> decide
  simp only [tag,he,sum_add_distrib,←mul_sum,←Rank.degree_eq,←Rank.common_eq,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Rank.pairType]
  omega

def entry (q : Graph) (i j : Vertex) := (edge q i j).toNat

theorem matrix_eq (h : TrueAt S A p) (r : Reads A q p)
    (hd : ∀ i, 4 ≤ Rank.degree q i) : matrix (bytes S.M) = plane8 (Rank.pairType q) :=
  have hz : bytes S.M = plane8 (entry q) := plane8_ext (bytes_lt _) (byte_read h r)
  have hr : sumV (products (bytes S.M)) = plane8 (fun i j => ∑ k, tag q k i j) :=
    (sumV_eq _).trans ((sum_congr rfl fun k _ => outer_eq h r k).trans (plane8_sum _).symm)
  have hu : 889 * ones 8 289 = plane8 (fun _ _ => 889) := by
    rw [plane8,ones_eq _ _ (by decide),packSum_const 8 289 889]
  by
    rw [matrix,Nat.sub_eq,Nat.add_eq,Nat.mul_eq,Nat.mul_eq,hr,hu,hz,
      ← plane8_mul,←plane8_add]
    exact Nat.sub_eq_of_eq_add
      (by rw [←plane8_add]; exact congrArg plane8 (funext fun i => funext fun j => shifted_sum q i j (hd _) (hd _)))

def degreeOK (S : State) := allV fun i => Nat.ble 4 (S.degAt i)

theorem enough (h : TrueAt S A p) (r : Reads A q p) (hd : degreeOK S = true) (i : Vertex) :
    4 ≤ Rank.degree q i :=
  (Nat.ble_eq.mp (allV_sound hd i)).trans_eq ((h.degAt i).trans (r.degree i).symm)

theorem small (r : Reads A q p) (he : A.Envelope 0) (i j : Vertex) :
    Rank.pairType q i j < 2^8 := by
  have hi := (r.degree i).trans_le (he.1 (p i))
  have hj := (r.degree j).trans_le (he.1 (p j))
  have hc := Rank.common_le q i j
  unfold Rank.pairType
  cases edge q i j <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem tag_read (h : TrueAt S A p) (r : Reads A q p) (he : A.Envelope 0)
    (hd : degreeOK S = true) (i j : Vertex) :
    slot 8 (matrix (bytes S.M)) (addr i j) = Rank.pairType q i j :=
  (congrArg (fun z => slot 8 z (addr i j)) (matrix_eq h r (enough h r hd))).trans
    (plane8_slot (small r he) i j)

end T17.Maps.Walk.Price
#print axioms T17.Maps.Walk.Price.tag_read
