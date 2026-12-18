import T17.MapWalkCatalog

/-! Optimized C09 image lookups. A nonzero result is a graph6 key plus one.
The index arithmetic need not be trusted. Every successful lookup has an
explicit membership proof in the catalog whose packets were traversed. -/
noncomputable section
open CAP T17.Labels T17.Screen5
namespace T17.Maps.Walk.Image

abbrev Packets := List (ℕ × ℕ)

def skip (xs : Packets) (k : ℕ) :=
  Nat.rec (motive := fun _ => Packets → Packets)
    id (fun _ prev l => prev l.tail) k xs

def skip16 (xs : Packets) (lo hi : ℕ) :=
  Nat.rec (motive := fun _ => Packets → Packets)
    (fun s => skip s lo)
    (fun _ prev l => prev l.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail)
    hi xs

def seek : Catalog → ℕ → ℕ :=
  Catalog.rec (motive := fun _ => ℕ → ℕ)
    (fun base xs j =>
      let k := Nat.sub j base
      let a := Nat.div k 96
      match skip16 xs (Nat.land a 15) (Nat.shiftRight a 4) with
      | [] => 0
      | (r,p)::_ =>
        let b := Nat.mod k 96
        if Nat.blt b r then Nat.succ (Nat.land (Nat.shiftRight p (Nat.mul 144 b)) (mask 144))
        else 0)
    (fun k _ _ il ir j => Bool.rec (motive := fun _ => ℕ → ℕ) ir il (Nat.blt j k) j)

theorem skip_mem {a : ℕ × ℕ} (xs : Packets) (k : ℕ) (h : a ∈ skip xs k) : a ∈ xs := by
  induction k generalizing xs with
  | zero => exact h
  | succ k ih => exact List.mem_of_mem_tail (ih _ h)

theorem block_mem {a : ℕ × ℕ} (xs : Packets) (lo hi : ℕ)
    (h : a ∈ skip16 xs lo hi) : a ∈ xs := by
  induction hi generalizing xs with
  | zero => exact skip_mem xs lo h
  | succ n ih => exact List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_of_mem_tail (ih _ h))))))))))))))))

theorem seek_mem (c : Catalog) (j : ℕ) (h : 0 < seek c j) :
    Nat.sub (seek c j) 1 ∈ keysOf c.packets := by
  induction c with
  | leaf base blocks =>
    simp only [seek,Catalog.packets] at h ⊢
    cases e : skip16 blocks (Nat.land (Nat.div (Nat.sub j base) 96) 15)
      (Nat.shiftRight (Nat.div (Nat.sub j base) 96) 4) with
    | nil => simp only [e,lt_self_iff_false] at h
    | cons a l =>
      obtain ⟨r,p⟩ := a
      let b := Nat.mod (Nat.sub j base) 96
      exact if hb : Nat.blt (Nat.mod (Nat.sub j base) 96) r = true then
        have hm := block_mem (a := (r,p)) blocks _ _ (e.symm ▸ List.mem_cons_self ..)
        have he : slot 144 p b ∈ keysOf blocks :=
          List.mem_flatMap.mpr ⟨_,hm,List.mem_map.mpr ⟨b,List.mem_range.mpr (Nat.blt_eq.mp hb),rfl⟩⟩
        by simpa only [if_pos hb] using! he
      else False.elim (by simp only [e,if_neg hb,lt_self_iff_false] at h)
  | fork pivot l r hl hr =>
    rw [Catalog.packets,keys_append,List.mem_append]
    rw [show seek (.fork pivot l r) j =
      Bool.rec (motive := fun _ => ℕ → ℕ) (seek r) (seek l) (Nat.blt j pivot) j from rfl] at h ⊢
    cases e : Nat.blt j pivot <;> rw [e] at h
    · exact Or.inr (hr h)
    · exact Or.inl (hl h)

end T17.Maps.Walk.Image
