import T17.MapPriceMask
noncomputable section
open CAP T17.Labels T17.Rank T17.Drawing Finset
namespace T17.Maps.Walk.Price

abbrev Cuts := List (Fin 70 × ℕ)

def eval (f : ℕ → ℕ) : Cuts → ℕ
  | [] => 0
  | (k,w)::t => Nat.add (Nat.mul w (f k.val)) (eval f t)

def mass (z : ℕ) (t : Cuts) : ℕ := eval (countGE z) t
def point (v : ℕ) (t : Cuts) : ℕ := eval (fun k => (Nat.ble k v).toNat) t

theorem count_cast {f : Vertex → Vertex → ℕ} (h : ∀ i j, f i j < 70) (k : Fin 70) :
    (countGE (plane8 f) k.val : ℤ) =
    Packed.pairs (fun i j => ((Nat.ble k.val (f i j)).toNat:ℤ)) := by
  rw [countGE_eq h k.isLt]
  simp only [Packed.pairs, Nat.cast_sum,apply_ite (fun x : ℕ => (x:ℤ)),Nat.cast_zero]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases a : k.val ≤ f i j
  · simp [a,Nat.ble_eq.mpr a]
  · simp [a,show Nat.ble k.val (f i j) = false from Bool.eq_false_iff.mpr (a ∘ Nat.ble_eq.mp)]

theorem mass_sum {f : Vertex → Vertex → ℕ} (h : ∀ i j, f i j < 70) (t : Cuts) :
    (mass (plane8 f) t : ℤ) = Packed.pairs (fun i j => (point (f i j) t:ℤ)) := by
  induction t with
  | nil => simp [mass,point,eval,Packed.pairs]
  | cons u t ih =>
    rcases u with ⟨k,w⟩
    change ((w * countGE (plane8 f) k.val + mass (plane8 f) t : ℕ) : ℤ) =
      Packed.pairs (fun i j =>
        ((w * (Nat.ble k.val (f i j)).toNat + point (f i j) t : ℕ):ℤ))
    rw [Nat.cast_add,Nat.cast_mul,ih,count_cast h]
    simp only [Packed.pairs,mul_sum,←sum_add_distrib,Nat.cast_add,Nat.cast_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> simp

def Prices (s : Shares) (a b : Cuts) : Prop :=
  ∀ v : Fin 70, s.entry v = s.entry 0 + ((point v a : ℤ) - point v b)

instance (s : Shares) (a b : Cuts) : Decidable (Prices s a b) :=
  inferInstanceAs (Decidable (∀ v : Fin 70,
    s.entry v = s.entry 0 + ((point v a : ℤ) - point v b)))

theorem constant_pairs (c : ℤ) : Packed.pairs (fun _ _ => c) = 136*c :=
  have he : Packed.pairs (fun _ _ => (1:ℤ)) = 136 := by decide +kernel
  by
    rw [←he]
    simp only [Packed.pairs,sum_mul,ite_mul,one_mul,zero_mul]

theorem exact_cost {s : Shares} {a b : Cuts} {f : Vertex → Vertex → ℕ}
    (ok : Prices s a b) (h : ∀ i j, f i j < 70) :
    s.tableSum f = (s.base + 136*s.entry 0) +
      ((mass (plane8 f) a : ℤ) - mass (plane8 f) b) :=
  have eq : (fun i j => s.entry (f i j)) = (fun i j =>
      s.entry 0 + ((point (f i j) a:ℤ) - point (f i j) b)) :=
    funext fun i => funext fun j => ok ⟨f i j,h i j⟩
  by
    rw [Shares.tableSum,eq,mass_sum h,mass_sum h,←constant_pairs,add_assoc]
    refine congrArg (s.base + ·) ?_
    simp only [Packed.pairs,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> simp

def compareAt (s : Shares) (a b : Cuts) (z : ℕ) :=
  let c := s.base + 136*s.entry 0
  Nat.ble (Nat.add (-c).toNat (mass z b)) (Nat.add c.toNat (mass z a))

theorem compare_sound {s : Shares} {a b : Cuts} {f : Vertex → Vertex → ℕ}
    (ok : Prices s a b) (h : ∀ i j, f i j < 70) (check : compareAt s a b (plane8 f) = true) :
    0 ≤ s.tableSum f := by
  rw [exact_cost ok h]
  simp only [compareAt,Nat.ble_eq,Nat.add_eq] at check
  omega

theorem small70 {q : Graph} {A : Atlas} {p : Equiv.Perm Vertex}
    (r : Reads A q p) (he : A.Envelope 0) (i j : Vertex) : pairType q i j < 70 := by
  have hi := (r.degree i).trans_le (he.1 (p i))
  have hj := (r.degree j).trans_le (he.1 (p j))
  have hc := Rank.common_le q i j
  unfold pairType
  cases edge q i j <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

end T17.Maps.Walk.Price
#print axioms T17.Maps.Walk.Price.compare_sound
