import T17.RankBlock

/-! Bounded-memory joins for rank blocks.
Each interval of input blocks is checked against a small interval of
retained graph keys. Composition uses no reduction of the full key list. -/
noncomputable section
namespace T17.Rank.Fast
open T17.Screen5

abbrev Input := List (ℕ × ℕ)
def Slice (a : Input) (b : List ℕ) (i j : ℕ) :=
  Pass ((a.drop i).take (j-i)) b

variable {a : Input} {b : List ℕ} {i j k : ℕ}

theorem slice (u : Input) (v : List ℕ) (h : Pass u v)
    (a z : Input) (i j lo len off num : ℕ)
    (e : u = (a.drop i).take (j-i))
    (f : v = ((keysOf ((z.drop lo).take len)).drop off).take num) :
    Slice a (keysOf z) i j := by
  intro q hq Y ha hu hh
  have hv := h q (e.symm ▸ hq) Y ha hu hh
  rw [f] at hv
  have hv' := List.mem_of_mem_drop (List.mem_of_mem_take hv)
  obtain ⟨t,ht,em⟩ := List.mem_flatMap.mp hv'
  exact List.mem_flatMap.mpr ⟨t,List.mem_of_mem_drop (List.mem_of_mem_take ht),em⟩

theorem Slice.append (h : Slice a b i j) (h' : Slice a b j k)
    (e : i ≤ j) (f : j ≤ k) : Slice a b i k := by
  intro q hq Y ha hu hh
  have hc := Pass.append h h'
  have he : (a.drop i).take (j-i) ++ (a.drop j).take (k-j) =
      (a.drop i).take (k-i) := by
    have hs := List.take_append_drop (j-i) ((a.drop i).take (k-i))
    rw [List.take_take,min_eq_left (show j-i ≤ k-i by omega),
      List.drop_take,List.drop_drop,
      show i+(j-i)=j by omega,show k-i-(j-i)=k-j by omega] at hs
    exact hs
  rw [he] at hc
  exact (List.mem_append.mp (hc q hq Y ha hu hh)).elim id id

theorem Slice.final (h : Slice a b 0 k) (e : a.length ≤ k) : Pass a b := by
  unfold Slice at h
  rwa [Nat.sub_zero,List.drop_zero,List.take_of_length_le e] at h

theorem Slice.prefix (h : Slice a b 0 k) : Pass (a.take k) b := by
  unfold Slice at h
  rwa [Nat.sub_zero,List.drop_zero] at h

theorem Slice.extend (h : Slice a b 0 k) (h' : Pass (a.drop k) b) : Pass a b := by
  intro q hq Y ha hu hh
  have h₁ := h.prefix.append h'
  rw [List.take_append_drop] at h₁
  exact (List.mem_append.mp (h₁ q hq Y ha hu hh)).elim id id

end T17.Rank.Fast
