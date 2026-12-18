import T17.Screen6OnceProof

noncomputable section
namespace T17.Screen6.Once
open CAP Labels Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def entry (q i j : ℕ) := cnt q i j + 3 * (1-adjBit q i j)

theorem bitBound (q i j : ℕ) : adjBit q i j ≤ 1 := Nat.le_of_lt_succ (Rank.Fast.small q (vertex j) i)

theorem entry_bound (q i j : ℕ) : entry q i j < 2^40 :=
  have h : cnt q i j ≤ ∑ _k ∈ range 17, (1:ℕ) := sum_le_sum fun k _ =>
    Nat.mul_le_mul (bitBound q i k) (bitBound q j k)
  have h1 : cnt q i j ≤ 17 := by simpa only [sum_const,card_range,smul_eq_mul,mul_one] using h
  show cnt q i j + 3*(1-adjBit q i j) < 2^40 from by omega

private theorem mat_general (q v u : ℕ) (hv : v = Fast.mat (cnt q)) (hu : u = Fast.mat (adjBit q)) :
    Nat.add v (Nat.mul 3 (Nat.sub Fast.gridOnes u)) = Fast.mat (entry q) :=
  let sub := Fast.mat_sub (f := fun _ _ => 1) (g := adjBit q) (fun i j _ _ => bitBound q i j)
  let d := (congrArg₂ Nat.sub Fast.mat_one.symm hu).trans sub
  let e := (congrArg (Nat.mul 3) d).trans (Fast.mat_mul 3 (fun i j => 1-adjBit q i j)).symm
  (congrArg₂ Nat.add hv e).trans
    (Fast.mat_add (cnt q) (fun i j => 3*(1-adjBit q i j))).symm

theorem mat_eq {q : ℕ} (hq : q < 2^138) :
    matRows (rows q) = Fast.mat (entry q) :=
  mat_general q (gramRows (rows q)) (adj (rows q)) (gram_eq hq) (adj_eq hq)

theorem bit_eq (q : ℕ) (i j : Fin 17) : adjBit q i.val j.val = (edge q i j).toNat :=
  let a : vertex i.val = i := Fin.ext (eq_vertex i.isLt)
  let b : vertex j.val = j := Fin.ext (eq_vertex j.isLt)
  congrArg Bool.toNat ((congrArg₂ (edge q) b a).trans (Rank.edge_swap q j i))

private theorem tand (a b : Bool) : a.toNat*b.toNat = (a && b).toNat :=
  match a,b with
  | true,true | true,false | false,true | false,false => rfl

theorem count_eq (q : ℕ) (i j : Fin 17) :
    cnt q i.val j.val = Rank.common q i j :=
  (Fin.sum_univ_eq_sum_range (fun k => adjBit q i.val k * adjBit q j.val k) 17).symm.trans
    ((sum_congr rfl (fun k _ => (congrArg₂ (· * ·) (bit_eq q i k) (bit_eq q j k)).trans
      (tand _ _))).trans (Rank.common_eq q i j).symm)

private theorem selectWeak (e : Bool) (n : ℕ) :
    n + 3*(1-e.toNat) = (if e then n else 3+n) :=
  match e with
  | true => rfl
  | false => Nat.add_comm n 3

theorem read_entry {q : ℕ} (hq : q < 2^138) (i j : Fin 17) (hij : i < j) :
    slot 40 (matRows (rows q)) (slot 9 Fast.address (Packed.index i j).val) =
      Screen5.select false q i j :=
  (congrArg₂ (slot 40) (mat_eq hq) (Fast.address_ok i j hij)).trans
    ((Fast.slot_mat (fun a b _ _ => entry_bound q a b) i.val j.val i.isLt j.isLt).trans
      ((congrArg₂ (fun n b : ℕ => n+3*(1-b)) (count_eq q i j) (bit_eq q i j)).trans
        (selectWeak (edge q i j) (Rank.common q i j))))

theorem slots_sound {q slots : ℕ} (h : slotsOK q slots = true) :
    Screen5.slotOK false q slots = true :=
  let ⟨hq,hc⟩ := Bool.and_eq_true_iff.mp h
  let f := fun z => frcN (matRows z) (terms Bool.and test slots)
  let m := matRows (rows q)
  have hu : terms Bool.and test slots m = true :=
    (Fast.force m (terms Bool.and test slots)).symm.trans ((Fast.force (rows q) f).symm.trans hc)
  have hv : CAP.Enum.allBelow (step test slots m) 136 = true :=
    (terms_eq Bool.and test slots m).symm.trans hu
  Raw.all_pairs fun i j =>
    if hp : i.val < j.val then
      (if_pos hp).trans ((congrArg (test (slot 4 slots (Packed.index i j).val))
         (read_entry (Nat.blt_eq.mp hq) i j hp)).symm.trans
           ((CAP.Enum.allBelow_iff _ _).mp hv _ (Packed.index i j).isLt))
    else if_neg hp
end T17.Screen6.Once
#print axioms T17.Screen6.Once.slots_sound
