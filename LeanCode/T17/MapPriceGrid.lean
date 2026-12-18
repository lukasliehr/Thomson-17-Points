import T17.MapPriceWiden
import T17.RankCounting
noncomputable section
set_option exponentiation.threshold 3000
open CAP T17.Labels T17.Drawing Finset
namespace T17.Maps.Walk.Price

def plane8 (f : Vertex → Vertex → ℕ) :=
  packSum 8 289 (fun k => f (vertex (Nat.div k 17)) (vertex k))

theorem plane8_eq (f : Vertex → Vertex → ℕ) :
    plane8 f = ∑ i : Vertex, ∑ j : Vertex, f i j * 2^(8*(17*i.val+j.val)) := by
  rw [plane8,packSum,show 289 = 17*17 by decide,sum_range_mul' 17]
  simp only [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [add_comm j.val]
    exact congrArg (fun a => a * 2 ^ (8*(17*i.val+j.val)))
      (congrArg₂ f (decode i j).1 (decode i j).2)

theorem plane8_add (f g : Vertex → Vertex → ℕ) :
    plane8 (fun i j => f i j + g i j) = plane8 f + plane8 g :=
  packSum_add _ _ _ _

theorem plane8_mul (c : ℕ) (f : Vertex → Vertex → ℕ) :
    plane8 (fun i j => c * f i j) = c * plane8 f :=
  packSum_mul _ _ _ _

theorem plane8_sum (F : Vertex → Vertex → Vertex → ℕ) :
    plane8 (fun i j => ∑ k, F k i j) = ∑ k, plane8 (F k) :=
  packSum_sum 8 289 univ (fun k n => F k (vertex (Nat.div n 17)) (vertex n))

theorem plane8_slot {f : Vertex → Vertex → ℕ} (h : ∀ i j, f i j < 2^8) (i j : Vertex) :
    slot 8 (plane8 f) (addr i j) = f i j := by
  rw [plane8,slot_packSum _ _ _ (fun _ _ => h _ _) _ (fit i j),
    (decode i j).1,(decode i j).2]

theorem plane8_ext {f : Vertex → Vertex → ℕ} {x : ℕ}
    (hs : x < 2^(8*289)) (h : ∀ i j, slot 8 x (addr i j) = f i j) : x = plane8 f :=
  (packSum_slot 8 289 x hs).symm.trans
    (packSum_congr 8 289 (fun n hn =>
      have eq : addr (vertex (Nat.div n 17)) (vertex n) = n := by
        change 17 * (n / 17 % 17) + n % 17 = n
        rw [Nat.mod_eq_of_lt (by omega : n / 17 < 17),Nat.div_add_mod]
      (congrArg (slot 8 x) eq.symm).trans (h _ _)))

variable {S : State} {A : Atlas} {p : Equiv.Perm Vertex} {q : Graph}

theorem byte_read (h : TrueAt S A p) (r : Reads A q p) (i j : Vertex) :
    slot 8 (bytes S.M) (addr i j) = (edge q i j).toNat :=
  (byte_eq _ (fit i j)).trans (congrArg Bool.toNat (Bool.eq_iff_iff.mpr
    ((h.read i j).trans (r i j).symm)))

def col8 (z : ℕ) (k : Vertex) := Nat.land (Nat.shiftRight z (Nat.mul 8 k.val)) (ones 136 17)
def row8 (z : ℕ) (k : Vertex) := slot 136 z k.val

theorem row_slot (z : ℕ) (k j : Vertex) :
    slot 8 (row8 z k) j.val = slot 8 z (addr k j) := by
  change slot 8 ((z >>> (136*k.val)) &&& mask 136) j.val = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  exact (slot_mod 8 (z / 2^(136*k.val)) 17 j.val j.isLt).trans
    (by rw [show 136*k.val = 8*(17*k.val) by ring, slot_div]; rfl)

theorem row_eq (h : TrueAt S A p) (r : Reads A q p) (k : Vertex) :
    row8 (bytes S.M) k = packSum 8 17 (fun j => (edge q (vertex j) k).toNat) :=
  (packSum_slot 8 17 _ (slot_lt 136 (bytes S.M) k.val)).symm.trans
    (packSum_congr _ _ fun j hj => by
      have e := (row_slot (bytes S.M) k ⟨j,hj⟩).trans (byte_read h r k ⟨j,hj⟩)
      simpa only [row8,vertex,Nat.mod_eq_of_lt hj,Rank.edge_swap q k] using! e)

theorem col_eq (h : TrueAt S A p) (r : Reads A q p) (k : Vertex) :
    col8 (bytes S.M) k = packSum 136 17 (fun i => (edge q (vertex i) k).toNat) := by
  let w := bytes S.M >>> (8*k.val)
  have hw : w < 2^(136*17) :=
    Nat.shiftRight_le _ _ |>.trans_lt (bytes_lt S.M)
  change (w &&& ones 136 17) = _
  rw [ones_eq _ _ (by decide),← packSum_slot 136 17 w hw,
    packSum_and _ _ _ _ (fun j _ => slot_lt 136 w j) (fun _ _ => by decide)]
  refine packSum_congr _ _ fun i hi => ?_
  have hb := byte_read h r ⟨i,hi⟩ k
  have hu : slot 136 w i &&& 1 = slot 8 (bytes S.M) (addr ⟨i,hi⟩ k) % 2 := by
    rw [Nat.and_one_is_mod,slot_eq,slot_eq,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^136),
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^8)]
    simp only [w,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_add]
    rw [show 8*k.val + 136*i = 8 * (addr ⟨i,hi⟩ k) by change _ = 8 * (17*i+k.val); ring]
  have small : (edge q ⟨i,hi⟩ k).toNat < 2 := by cases edge q ⟨i,hi⟩ k <;> decide
  rw [hu,hb,Nat.mod_eq_of_lt small]
  simp only [vertex,Nat.mod_eq_of_lt hi]

end T17.Maps.Walk.Price
#print axioms T17.Maps.Walk.Price.col_eq
