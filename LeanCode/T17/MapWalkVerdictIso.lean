import T17.MapWalkBy

/-! Transport all four terminal conclusions and the analytic shortcut
across a witnessed relabeling of the 17 vertices. -/
noncomputable section
open T17.Labels Finset
namespace T17.Maps.Walk
namespace Rename

variable {q q' : Graph} {p : Equiv.Perm Vertex}

theorem twice {R : Type} [CommRing R] (f : Vertex → Vertex → R)
    (hs : ∀ i j, f i j = f j i) :
    2 * Packed.pairs f = ∑ i, ∑ j, if i = j then 0 else f i j := by
  rw [two_mul,Packed.pairs]
  conv_lhs => rhs; rw [sum_comm]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,h.ne,h.not_gt]
  · simp
  · simp [h,h.ne',h.not_gt,hs j i]

theorem pairs {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (p : Equiv.Perm Vertex) (f : Vertex → Vertex → R) (hs : ∀ i j, f i j = f j i) :
    Packed.pairs (fun i j => f (p i) (p j)) = Packed.pairs f := by
  apply mul_left_cancel₀ (two_ne_zero : (2:R) ≠ 0)
  rw [twice _ (fun _ _ => hs _ _),twice f hs]
  refine Eq.trans ?_ (Equiv.sum_comp p (fun i => ∑ j, if i = j then 0 else f i j))
  refine sum_congr rfl fun i _ => ?_
  simpa only [p.injective.eq_iff] using!
    (Equiv.sum_comp p (fun j => if p i = j then 0 else f (p i) j))

theorem energy_eq (p : Equiv.Perm Vertex) (Y : Config) : energy (Y ∘ p) = energy Y :=
  pairs p (fun i j => (‖Y i - Y j‖)⁻¹) fun i j => by rw [norm_sub_rev]

variable (h : ∀ i j, edge q i j = edge q' (p i) (p j))
include h

theorem degrees (i : Vertex) : Rank.degree q i = Rank.degree q' (p i) := by
  rw [Rank.degree_eq,Rank.degree_eq]
  simp only [h]
  exact Equiv.sum_comp p (fun k => (edge q' (p i) k).toNat)

theorem common (i j : Vertex) :
    Rank.common q i j = Rank.common q' (p i) (p j) := by
  rw [Rank.common_eq,Rank.common_eq]
  simp only [h]
  exact Equiv.sum_comp p (fun k => (edge q' (p i) k && edge q' (p j) k).toNat)

theorem table (s : Rank.Shares) :
    s.tableSum (Rank.pairType q) = s.tableSum (Rank.pairType q') := by
  have he : Rank.pairType q = fun i j => Rank.pairType q' (p i) (p j) := by
    funext i j
    rw [Rank.pairType,Rank.pairType,degrees h,degrees h,common h,h]
  rw [Rank.Shares.tableSum,Rank.Shares.tableSum,he]
  exact congrArg (s.base + ·) (pairs p (fun i j => s.entry (Rank.pairType q' i j))
    (fun i j => by
      rw [Rank.pairType,Rank.pairType,Rank.edge_swap q' i j,Rank.common_swap q' i j,
        add_comm (Rank.degree q' i)]))

theorem excluded (x : Excluded q') : Excluded q := by
  simpa only [Excluded,table h] using! x

theorem three (x : Three q) : Three q' := by
  intro u v huv i j hi hj
  have a := p.symm.injective
  have path := x _ _ (a.ne huv) _ _ ⟨a.ne hi.1,a.ne hi.2⟩ ⟨a.ne hj.1,a.ne hj.2⟩
  have lift : Relation.ReflTransGen (EdgePair q' u v) (p (p.symm i)) (p (p.symm j)) :=
    Relation.ReflTransGen.lift (p := EdgePair q' u v) p (fun b c z => by
      have e : edge q' (p b) (p c) = true := (h _ _).symm.trans z.2.2
      refine ⟨?_,?_,e⟩
      · simpa using And.intro (p.injective.ne z.1.1) (p.injective.ne z.1.2)
      · simpa using And.intro (p.injective.ne z.2.1.1) (p.injective.ne z.2.1.2)) _ _ path
  simpa using lift

theorem valid (x : Rank.ValidCounts q') : Rank.ValidCounts q := by
  refine ⟨fun i => ?_,fun i j hij he => ?_⟩
  · rw [degrees h]
    exact x.deg _
  · rw [common h]
    have a := (h _ _).symm.trans he
    rcases lt_or_gt_of_ne (p.injective.ne hij.ne) with b|b
    · exact x.adj _ _ b a
    · rw [Rank.common_swap]
      exact x.adj _ _ b ((Rank.edge_swap _ _ _).symm.trans a)

theorem pass {Y : Config} (x : Screen5.Pass Y q') : Screen5.Pass (Y ∘ p) q := by
  intro strong i j hij
  change (Screen5.interval (Fin.ofNat 11 (Screen5.select strong q i j))).Mem (gram Y (p i) (p j))
  have he : Screen5.select strong q i j = Screen5.select strong q' (p i) (p j) := by
    simp only [Screen5.select,h,common h]
  rw [he]
  rcases lt_or_gt_of_ne (p.injective.ne hij.ne) with b|b
  · exact x strong _ _ b
  · have hs : Screen5.select strong q' (p i) (p j) = Screen5.select strong q' (p j) (p i) := by
      rw [Screen5.select,Screen5.select,Rank.common_swap,Rank.edge_swap]
    have hg : gram Y (p i) (p j) = gram Y (p j) (p i) := real_inner_comm _ _
    rw [hs,hg]
    exact x strong _ _ b

theorem shortcut (x : Shortcut q') : Shortcut q := by
  intro cnt Y hy hu hp
  have b : ∀ i j, edge q' i j = edge q (p.symm i) (p.symm j) := by
    intro i j
    simpa only [p.apply_symm_apply] using! (h (p.symm i) (p.symm j)).symm
  exact x (valid b cnt) (Y ∘ p.symm) ⟨hy.1.comp p.symm.injective,fun _ => hy.2 _⟩
    ((energy_eq _ _).trans_le hu) (pass b hp)

end Rename

theorem verdict_rename {ts : List Graph} {q q' : Graph} (v : verdict ts q')
    (iso : Iso q q') : verdict ts q := by
  obtain ⟨p,h⟩ := iso
  rcases v with (⟨i,hi⟩ | hex | hn | ⟨t,ht,hit⟩) | hs
  · have d : Rank.degree q (p.symm i) = Rank.degree q' i := by
      rw [Rename.degrees h,p.apply_symm_apply]
    exact .inl (.inl ⟨p.symm i,hi.trans_eq d.symm⟩)
  · exact .inl (.inr (.inl (Rename.excluded h hex)))
  · exact .inl (.inr (.inr (.inl (hn ∘ Rename.three h))))
  · exact .inl (.inr (.inr (.inr ⟨t,ht,Iso.trans ⟨p,h⟩ hit⟩)))
  · exact .inr (Rename.shortcut h hs)

end T17.Maps.Walk
#print axioms T17.Maps.Walk.verdict_rename
