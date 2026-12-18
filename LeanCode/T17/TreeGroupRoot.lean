import T17.TreeGroupFits

/-!
All grouped roots use the same table library as the C16 pilots. There is
no distinguished added edge at a grouped root. Only the upper cap 0.65
applies to every diagonal. The next contraction chooses viable marks.
-/
namespace T17.Maximum

open T17.Labels T17.Packed T17.V34Batch CAP

noncomputable section

variable {r : Row} {Y : Config} {s : ℕ} {i j : Vertex}

theorem common_eq (k : Trees.Cut) : Bern.gridAt (a 5) (b 5) k.val = Links.chord 1 k.val := by
  change (((32 * (836660026 : ℤ) + (1157583691 - 836660026) * k.val : ℤ) : ℝ) /
    (32000000000 : ℤ)) =
    ((836660026 * (32 - k.val) + 1157583691 * k.val : ℕ) : ℝ) / (32000000000 : ℕ)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
    Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt_succ k.isLt), Nat.cast_ofNat]
  ring

theorem uses (hr : r ∈ targets) : Uses (job r hr).grid r :=
  fun p hp =>
    let he : (job r hr).cell (coord p) = 5 := Fin.ext ((correct hr).2 p hp)
    fun k => by simpa only [Fast.Job.grid, he] using common_eq k

theorem low_bound (ha : admissible Y) (hy : realizes Y s) :
    (lowUnits s i j : ℝ) / 1000 ≤ ip Y i j :=
  if h : augmented s i j = true then
    by simpa [lowUnits, h] using (show (330:ℝ)/1000 ≤ ip Y i j by
      linarith only [contact_floor hy h])
  else by
    simpa [lowUnits, h, ip] using neg_one_le_real_inner_of_norm_eq_one
      (ha.2 (order.symm i)) (ha.2 (order.symm j))

theorem high_bound (hc : capped Y) (he : Pilot.Upper Y s) (hne : i ≠ j)
    (hy : realizes Y s) (hu : Labels.below Y (65/100)) :
    ip Y i j ≤ (Pilot.high s i j : ℝ) / 1000 := by
  unfold Pilot.high
  split_ifs with h₁ h₂ h₃ h₄ h₅
  · exact (hu i j h₂).trans (by norm_num)
  · exact (hc i j hne).trans (by norm_num)
  · exact (he.zero i j hne (Bool.eq_false_iff.mpr h₁) h₃).trans (by norm_num)
  · exact (he.one i j hne (Bool.eq_false_iff.mpr h₁) h₄).trans (by norm_num)
  · exact (noncontact_ceiling hy hne (Bool.eq_false_iff.mpr h₁)).le.trans (by norm_num)
  · exact (he.many i j hne (Bool.eq_false_iff.mpr h₁) (by omega)).trans (by norm_num)

theorem fits_mem (ha : admissible Y) (hc : capped Y) (he : Pilot.Upper Y s)
    (hy : realizes Y s) (hu : Labels.below Y (65/100))
    {I : Interval} (hf : fits s i j I) : I.Mem (ip Y i j) :=
  let ⟨hne, hm, hn, hh, hlo⟩ := hf
  let hm' : (0:ℝ) < I.m := Int.cast_pos.mpr hm
  let hn' : (0:ℝ) < I.n := Int.cast_pos.mpr hn
  ⟨hlo.elim
    (fun hl' => le_trans
      ((div_le_div_iff₀ hm' (by norm_num : (0:ℝ)<1000)).mpr (by exact_mod_cast hl'))
      (low_bound ha hy))
    (fun hx => Pilot.cs_ok ha hy hc hm (Links.common s i j).toFinset
      (fun _ hk => List.mem_toFinset.mp hk) hx.1 hx.2),
   (high_bound hc he hne hy hu).trans
     ((div_le_div_iff₀ (by norm_num : (0:ℝ)<1000) hn').mpr (by exact_mod_cast hh))⟩


theorem each_root (hr : r ∈ targets) (p : Trees.Pair) :
    fits r.additions (unpair p).1 (unpair p).2 (bounds ((job r hr).cell p)) :=
  let h : ∀ q : Trees.Pair, fits r.additions (unpair q).1 (unpair q).2
      (bounds (Fin.ofNat 10 (slot 4 (word r) q.val))) :=
    of_decide_eq_true (List.all_eq_true.mp all_roots r hr)
  let hidx : Fin.ofNat 10 (slot 4 (word r) p.val) = (job r hr).cell p :=
    Fin.ext (Nat.mod_eq_of_lt ((correct hr).1 p))
  hidx ▸ h p

theorem first (hr : r ∈ targets) (ha : admissible Y) (hc : capped Y)
    (he : Pilot.Upper Y r.additions) (hy : realizes Y r.additions)
    (hu : Labels.below Y (65/100)) :
    Trees.Contains (job r hr).grid (chords (Y ∘ order.symm)) Trees.full :=
  let hz := admissible_congruent (reorder Y) ha
  fun p => by
    simp only [Trees.full, Fast.grid_first, Fast.grid_last, chords]
    exact V34Batch.rounded ((job r hr).cell p) _ _ (norm_nonneg _)
      (by linarith! only [chord_inner hz (unpair p).1 (unpair p).2])
      (fits_mem ha hc he hy hu (each_root hr p))

theorem ceiling {g : Group} {e : Event} (hs : Survives Y r g e)
    (hu : value Y e.added < 65 / 100) : Labels.below Y (65/100) :=
  fun i j hd => (hs.maximum i j hd).trans hu.le

theorem from_run {g : Group} {e : Event} {p : Grouped.Forest} {angles : Bool}
    {l : List Links.Incidence} (hr : r ∈ targets) (ha : admissible Y) (hc : capped Y)
    (he : Pilot.Upper Y r.additions) (hy : realizes Y r.additions)
    (hs : Survives Y r g e) (hu : value Y e.added < 65/100)
    (hg : Links.Consistent)
    (hl : ∀ a ∈ l, Links.Valid (job r hr).grid (chords (Y ∘ order.symm)) a)
    (h : Grouped.Replay ⟨trim r g, Links.propagate l, (catalog r hr).priced⟩
      angles p false [Trees.full]) (hp : Grouped.Closed p 1) : U < energy Y :=
  compact_strict hr ha hs (catalog_sound hr) (uses hr)
    (first hr ha hc he hy (ceiling hs hu)) hg hl h hp

end
end T17.Maximum
