import T17.MapWalkFast

/-! Decode the graph6 matrix once. A byte table counts population in each
of the two complete bytes of the row. No graph indexing outside Lean. -/
noncomputable section
open CAP T17.Drawing T17.Labels T17.Maps.Layers.Decode Finset
namespace T17.Maps.Walk

def lookup (b : ℕ) := slot 4 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 b

set_option maxHeartbeats 2000000 in
theorem byte_count : ∀ n : Fin 256, lookup n = ∑ i : Fin 8, (n.val.testBit i.val).toNat := by
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_eq_empty,Finset.sum_empty]
  decide +kernel

def countWord (r : ℕ) :=
  Nat.add (Nat.add (lookup (Nat.land r 255)) (lookup (Nat.land (Nat.shiftRight r 8) 255)))
    (Nat.shiftRight r 16)

theorem block_pop (r : ℕ) (s : ℕ) :
    lookup ((r >>> s) &&& 255) = ∑ i : Fin 8, (r.testBit (s+i.val)).toNat := by
  have h : ((r >>> s) &&& 255) < 256 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact (byte_count ⟨_,h⟩).trans (sum_congr rfl fun i _ => by
    simp only [Nat.testBit_and,show 255 = 2^8-1 by decide,Nat.testBit_two_pow_sub_one,
      decide_eq_true i.isLt,Bool.and_true,Nat.testBit_shiftRight])

theorem count_eq (r : ℕ) (h : r < 2^17) :
    countWord r = ∑ i : Fin 17, (r.testBit i.val).toNat := by
  have lo := block_pop r 0
  have hi := block_pop r 8
  have e : (r >>> 16) = (r.testBit 16).toNat := by
    rw [Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq]
    rcases (by omega : r/2^16 = 0 ∨ r/2^16 = 1) with e|e <;> rw [e] <;> decide
  change lookup (r &&& 255) + lookup ((r >>> 8) &&& 255) + (r >>> 16) = _
  exact
    have he : lookup (r &&& 255) = ∑ i : Fin 8, (r.testBit i.val).toNat := by simpa using lo
    by rw [he,hi,e]
       simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_eq_empty,
         Finset.sum_empty,add_zero,add_assoc,Nat.reduceAdd]

theorem decoded (g : ℕ) (i j : Vertex) :
    (Layers.Decode.decode g).testBit (addr i j) = edge g i j := by
  change (mix switches6 (copies g)).testBit (17*i.val+j.val) = _
  rw [mix_sound _ certified.1, Nat.eq_of_beq_eq_true (allPairs_sound certified.2 i j), origin_bit]

def valence (M : ℕ) (i : Vertex) := countWord (slot 17 M i.val)

theorem valence_eq (g : ℕ) (i : Vertex) :
    valence (Layers.Decode.decode g) i = Rank.degree g i := by
  rw [valence,count_eq _ (slot_lt _ _ _)]
  exact
    have e : Rank.degree g i = ∑ j, (edge g i j).toNat := sumV_eq (fun j => (edge g i j).toNat)
    (sum_congr rfl fun j _ => congrArg Bool.toNat
      ((Layers.slot_bit (Layers.Decode.decode g) i j).trans (decoded g i j))).trans e.symm

def start (M : ℕ) : State :=
  let d := valence M
  ⟨M,sumV (fun i => Nat.mul (d i) (lane i.val)),sumV (fun i => lane (d i)),
   sumV (fun i => (Nat.beq (d i) 4).toNat),sumV (fun i => Nat.sub (d i) 6)⟩

def sumGrid (M : ℕ) := sumV fun i => Nat.mul (valence M i) (cross i)

def impossible (g : ℕ) : Bool :=
  let M := Layers.Decode.decode g
  fast 6 (start M) (spread M) (sumGrid M) none

variable {A T : Atlas} {p : Equiv.Perm Vertex} {g : ℕ}

theorem start_ok (h : Reads A g p) : GridAt (start (Layers.Decode.decode g)) A p (spread (Layers.Decode.decode g)) := by
  have hi := init_ok h
  refine ⟨⟨⟨fun i j => ?_⟩,?_,?_,?_,?_⟩,fun i j hij he => ?_⟩
  · rw [start,decoded]; exact h _ _
  · simpa only [start,valence_eq,init,degreeWord] using hi.packed
  · simpa only [start,valence_eq,init] using hi.population
  · simpa only [start,valence_eq,init] using hi.count
  · simpa only [start,valence_eq,init] using hi.excess
  · rw [spread_ok _ _ _ hij,decoded]; exact (h _ _).mpr he

theorem grid_ok (h : Reads A g p) : sumGrid (Layers.Decode.decode g) = matrixDeg A p := by
  simp only [sumGrid,sumV_eq,valence_eq,h.degree,matrix_form]
  rfl

theorem possible {k : ℕ} (read : Reads T g p) (ht : A.Envelope 0)
    (path : T.Reverse A k) (hk : k ≤ 6) : impossible g = false := by
  simp only [impossible,grid_ok read]
  exact Bool.eq_false_iff.mpr (fast_sound (k := 6) (Origin.lift path (.base ht))
    (by omega) (by omega) (start_ok read) (prev := none) trivial)

end T17.Maps.Walk
