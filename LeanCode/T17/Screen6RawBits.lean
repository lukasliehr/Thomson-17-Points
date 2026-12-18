import T17.Screen6Raw

/-! The raw graph6 offsets and the positions in the price slot vector are
the ones used by the labelled contact graph. -/
noncomputable section
namespace T17.Screen6.Raw
open CAP Labels

def offset (i j : Fin 17) : ℕ :=
  if Nat.blt i.val j.val then 137 - (i.val + j.val * (j.val - 1) / 2)
  else if Nat.blt j.val i.val then 137 - (j.val + i.val * (i.val - 1) / 2)
  else 138

set_option maxHeartbeats 1000000 in
theorem offsets : ∀ i j : Fin 17,
    slot 8 address (Nat.add (Nat.mul 17 i.val) j.val) = offset i j := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem positions : ∀ i j : Fin 17, i < j →
    let a := slot 9 Fast.address (Packed.index i j).val
    Nat.mod a 18 = i.val ∧ Nat.div a 18 = j.val := by decide +kernel

theorem low_bit (x : ℕ) : Nat.land x 1 = (Nat.beq (Nat.land 1 x) 1).toNat :=
  have hv : (x &&& 1) = 0 ∨ (x &&& 1) = 1 :=
    (Nat.le_one_iff_eq_zero_or_eq_one).mp Nat.and_le_right
  hv.elim
    (fun h => by simp only [Nat.land_eq,Nat.and_comm 1 x,h]; rfl)
    (fun h => by simp only [Nat.land_eq,Nat.and_comm 1 x,h]; rfl)

theorem bit_eq {q : ℕ} (hq : q < 2^138) (i j : Fin 17) :
    bit q i.val j.val = (edge q i j).toNat :=
  let e := (congrArg (fun a => Nat.land (Nat.shiftRight q a) 1)
    (offsets i j)).trans (low_bit _)
  if h : Nat.blt i.val j.val = true then
    by simpa only [bit,offset, edge, upper, if_pos h] using e
  else if k : Nat.blt j.val i.val = true then
    by simpa only [bit,offset, edge, upper, if_neg h, if_pos k, k, if_true, Bool.true_and] using e
  else
    have hq' : Nat.shiftRight q 138 = 0 :=
      (Nat.shiftRight_eq_div_pow q 138).trans (Nat.div_eq_of_lt hq)
    have h0 : (Nat.beq (Nat.land 1 0) 1).toNat = false.toNat := rfl
    by simpa only [bit,offset,edge, if_neg h, if_neg k, Bool.eq_false_iff.mpr k,
        Bool.false_eq_true, if_false, Bool.false_and, hq', h0] using e

theorem row_eq {q : ℕ} (hq : q < 2^138) (i : ℕ) (hi : i < 17) :
    Fast.addUp 17 (fun j => Nat.shiftLeft (bit q i j) (Nat.mul 8 j)) =
      Rank.Fast.nbr q (vertex i) :=
  let key (j : ℕ) (hj : j < 17) : bit q i j = Rank.Fast.bits q (vertex i) j :=
    (congrArg₂ (bit q) (Nat.mod_eq_of_lt hi).symm
      (Nat.mod_eq_of_lt hj).symm).trans (bit_eq hq (vertex i) (vertex j))
  (Fast.addUp_eq 17 _).trans ((Finset.sum_congr rfl (fun j hj =>
    (Nat.shiftLeft_eq (bit q i j) (8*j)).trans (congrArg (· * 2^(8*j))
      (key j (Finset.mem_range.mp hj))))).trans
    (Rank.Fast.encode_eq (Rank.Fast.bits q (vertex i)) 17).symm)

theorem raw_eq {q : ℕ} (hq : q < 2^138) : rawRows q = neighborsWord q :=
  (Fast.addUp_eq 17 _).trans ((Finset.sum_congr rfl (fun i hi =>
    (Nat.shiftLeft_eq _ (136*i)).trans (congrArg (· * 2^(136*i))
      (row_eq hq i (Finset.mem_range.mp hi))))).trans (neighbors_eq q).symm)

theorem slot_bit (q : ℕ) (i j : Fin 17) :
    slot 8 (Rank.Fast.nbr q i) j.val = (edge q i j).toNat :=
  let h := Rank.Fast.encode_eq (Rank.Fast.bits q i) 17
  let hv : vertex j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  (congrArg (fun z => slot 8 z j.val) h).trans
    ((slot_packSum 8 17 (Rank.Fast.bits q i)
      (fun k _ => (Rank.Fast.small q i k).trans (by decide)) j.val j.isLt).trans
        (congrArg (fun v => (edge q i v).toNat) hv))

theorem choose_eq (s e : Bool) (n : ℕ) :
    choose s e.toNat n = (if e then n else if s && Nat.beq n 1 then 10 else 3+n) :=
  match e with
  | true => rfl
  | false => rfl

theorem at_eq (s : Bool) (q slots : ℕ) (i j : Fin 17) :
    atAddr s slots (neighborsWord q) (Packed.index i j).val i.val j.val =
      let k := slot 4 slots (Packed.index i j).val
      Nat.blt k 11 && Nat.beq k (Screen5.select s q i j) := by
  simp only [atAddr,Fast.force,neighbors_at,slot_bit,Rank.Fast.common_eq',choose_eq,Screen5.select]

theorem step_eq (s : Bool) (slots z p : ℕ) {i j : ℕ}
    (hi : Nat.mod (slot 9 Fast.address p) 18 = i)
    (hj : Nat.div (slot 9 Fast.address p) 18 = j) :
    atPair s slots z p = atAddr s slots z p i j :=
  (Fast.force (slot 9 Fast.address p)
    (fun a => atAddr s slots z p (Nat.mod a 18) (Nat.div a 18))).trans
    (congrArg₂ (atAddr s slots z p) hi hj)

theorem at_pair_eq (s : Bool) (q slots : ℕ) (i j : Fin 17) (hij : i < j) :
    atPair s slots (neighborsWord q) (Packed.index i j).val =
      let k := slot 4 slots (Packed.index i j).val
      Nat.blt k 11 && Nat.beq k (Screen5.select s q i j) :=
  (step_eq s slots (neighborsWord q) (Packed.index i j).val
    (positions i j hij).1 (positions i j hij).2).trans (at_eq s q slots i j)

theorem all_pairs {f : Vertex → Vertex → Bool} (h : ∀ i j, f i j = true) :
    allPairs f = true :=
  (CAP.Enum.allBelow_iff _ 17).mpr fun i _ =>
    (CAP.Enum.allBelow_iff _ 17).mpr fun j _ => h (vertex i) (vertex j)

theorem slots_sound {s : Bool} {q slots : ℕ} (h : slotsOK s q slots = true) :
    Screen5.slotOK s q slots = true :=
  let ⟨hq,hc⟩ := Bool.and_eq_true_iff.mp h
  let f := fun z => CAP.Enum.allBelow (atPair s slots z) 136
  have hf : f (neighborsWord q) = true :=
    (congrArg f (raw_eq (Nat.blt_eq.mp hq)).symm).trans
      ((Fast.force (rawRows q) f).symm.trans hc)
  all_pairs fun i j =>
    if hp : i.val < j.val then
      (if_pos hp).trans ((at_pair_eq s q slots i j hp).symm.trans
        ((CAP.Enum.allBelow_iff _ _).mp hf _ (Packed.index i j).isLt))
    else if_neg hp

end T17.Screen6.Raw
