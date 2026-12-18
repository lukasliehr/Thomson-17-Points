import T17.MapPrimitive

noncomputable section
open T17.Labels CAP CAP.Enum
namespace T17.Maps.Layers
variable {q : Graph} {n : Nat} {i : Vertex} {R : Ring} {s r : Nat} {p : Code}

theorem bit_iff (x k : ℕ) : Nat.beq (bit x k) 1 = x.testBit k := by
  apply Bool.eq_iff_iff.mpr
  change Nat.beq (1 &&& (x >>> k)) 1 = true ↔ _
  simp [Nat.beq_eq,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]

theorem lookup_adj (ht : layout (supplied p) = true)
    (h : cert q n i R s r p = true) (x j : Vertex) :
    Nat.beq (bit ((aligned p) >>> (17*x.val)) (digit p.fwd j)) 1 =
      edge (supplied p) (p.fn x) (p.fn j) := by
  have e (x) : (p.fn x).val = digit p.fwd x := Nat.mod_eq_of_lt (line h x).ok
  rw [bit_iff,Nat.testBit_shiftRight,← e j,← slot_bit _ _ _,(line h x).row,← e x,
    slot_bit,layout_bit ht]

theorem ring_pos (hc : cycles q n i R = true) (j : Vertex) :
    digit R.order.rev j = pos R j ∧ edge q i j = Nat.blt (digit R.order.rev j) R.d := by
  obtain ⟨t,_⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp t
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1).1
  have ok := (Bool.and_eq_true_iff.mp (allV_sound valid j)).1
  have val : pos R j = digit R.order.rev j := Nat.mod_eq_of_lt
    (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).2)
  have hp := (R.order.perm valid).apply_symm_apply j
  change R.order.fn (applyCode R.order.rev j) = j at hp
  exact ⟨val.symm,by
    have et := eq_of_beq (allV_sound b (applyCode R.order.rev j))
    rw [hp] at et
    rw [et,← val];rfl⟩

theorem fast_pivot (hn : n < 17) (hi : i.val < n) (hc : cycles q n i R = true)
    (ht : layout (supplied p) = true) (h : cert q n i R s r p = true) (j : Vertex) :
    newEdge q n i R s r i j = edge (supplied p) (p.fn i) (p.fn j) ∧
    newEdge q n i R s r (vertex n) j = edge (supplied p) (p.fn (vertex n)) (p.fn j) := by
  have ev : (vertex n).val = n := Nat.mod_eq_of_lt hn
  rw [← lookup_adj ht h i j,← lookup_adj ht h (vertex n) j,ev,(line h j).pivot,(line h j).fresh]
  have a : Nat.beq n j.val = (j.val == n) := by
    apply Bool.eq_iff_iff.mpr;rw [Nat.beq_eq,beq_iff_eq];exact eq_comm
  have b : Nat.beq i.val j.val = (j == i) := by
    apply Bool.eq_iff_iff.mpr;rw [Nat.beq_eq,beq_iff_eq,Fin.val_inj];exact eq_comm
  rw [a,b,(ring_pos hc j).1]
  have t : edge q i j = Nat.blt (pos R j) R.d :=
    (ring_pos hc j).2.trans (congrArg (fun a => Nat.blt a R.d) (ring_pos hc j).1)
  constructor
  · by_cases e : j.val = n
    · simp [newEdge,hi.ne,e]
    by_cases z : j = i
    · subst j
      rw [← t]
      simp [newEdge,hi.ne]
    simp [newEdge,hi.ne,e,t,show (j == i) = false by simp [z]]
  · simp [newEdge,ev]

theorem fast_valid (hn : n < 17) (hi : i.val < n) (hc : cycles q n i R = true)
    (ht : layout (supplied p) = true) (h : cert q n i R s r p = true) :
    matrixMatch q (supplied p) n i R s r p = true := by
  unfold matrixMatch allV
  refine (allBelow_iff _ _).mpr fun z _ => ?_
  let j := vertex z
  have c := line h j
  have a := fast_pivot hn hi hc ht h j
  have val : digit p.fwd j = (p.fn j).val := (Nat.mod_eq_of_lt c.ok).symm
  have row := c.row
  have mask := c.mask
  rw [val] at row mask
  simp only [Bool.and_eq_true,Nat.beq_eq,beq_iff_eq,Bool.or_eq_true]
  exact ⟨⟨⟨row,by simpa only [or_assoc,eq_comm,j] using mask⟩,a.1⟩,a.2⟩

end T17.Maps.Layers

