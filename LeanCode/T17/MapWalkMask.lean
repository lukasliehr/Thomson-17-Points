import T17.MapWalkBudget
import T17.MapFast
import CAP.Subdivision.BernArray

/-! A compact edge scan indexed by the highest remaining set bit. -/
noncomputable section
open T17.Drawing T17.Labels CAP
open scoped Classical
namespace T17.Maps.Walk

def maskUpper : ℕ := 0x8000600038001e000f8007e003f801fe00ff807fe03ff81ffe0fff87ffe3fff9fffe

def addr (i j : Vertex) := Nat.add (Nat.mul 17 i.val) j.val
def bit (i : Vertex) := Nat.shiftLeft 1 i.val
def edgeBit (i j : Vertex) := Nat.shiftLeft 1 (addr i j)
def remove (g : ℕ) (i j : Vertex) := Nat.xor g (Nat.lor (edgeBit i j) (edgeBit j i))
def commonMask (g : ℕ) (i j : Vertex) := Nat.land (slot 17 g i.val) (slot 17 g j.val)
def first (n : ℕ) := vertex (Nat.log2 n)
def second (n : ℕ) := first (Nat.xor n (bit (first n)))
def twoBits (i j : Vertex) := Nat.lor (bit i) (bit j)

def scan (f : Vertex → Vertex → Bool) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun bits => Nat.beq bits 0)
    (fun _ go bits =>
      if Nat.beq bits 0 then true else
      let k := Nat.log2 bits
      f (vertex (Nat.div k 17)) (vertex k) &&
        go (Nat.xor bits (Nat.shiftLeft 1 k)))

theorem index_inj : ∀ i j a b : Vertex, addr i j = addr a b → i=a ∧ j=b := by
  intro i j a b e
  change 17*i.val + j.val = 17*a.val + b.val at e
  rcases lt_trichotomy i.val a.val with hl|hl|hl
  · omega
  · exact ⟨Fin.ext hl, Fin.ext (Nat.add_left_cancel (by rwa [hl] at e : 17*a.val+j.val=17*a.val+b.val))⟩
  · omega

theorem addr_eq (i j a b : Vertex) : addr i j = addr a b ↔ i=a ∧ j=b :=
  ⟨index_inj _ _ _ _,fun ⟨e,f⟩ => by rw [e,f]⟩
theorem upper_bit (i j : Vertex) (hij : i < j) : maskUpper.testBit (addr i j) = true :=
  (by decide +kernel : ∀ i j : Vertex, i < j → maskUpper.testBit (addr i j) = true) _ _ hij

theorem decode (i j : Vertex) : vertex (Nat.div (addr i j) 17) = i ∧ vertex (addr i j) = j :=
  (by decide +kernel : ∀ i j : Vertex, vertex (Nat.div (addr i j) 17) = i ∧ vertex (addr i j) = j) i j

theorem scan_sound {f : Vertex → Vertex → Bool} {m b : ℕ}
    (h : scan f m b = true) {i j : Vertex} (hb : b.testBit (addr i j) = true) :
    f i j = true := by
  induction m generalizing b with
  | zero =>
    have e : b=0 := Nat.eq_of_beq_eq_true h
    simp [e] at hb
  | succ n ih =>
    change (if Nat.beq b 0 then true else
      f (vertex (Nat.div (Nat.log2 b) 17)) (vertex (Nat.log2 b)) &&
        scan f n (Nat.xor b (Nat.shiftLeft 1 (Nat.log2 b)))) = true at h
    exact
      have nz : b ≠ 0 := fun e => by simp [e] at hb
      let he := Bool.and_eq_true_iff.mp ((if_neg (fun e => nz (Nat.eq_of_beq_eq_true e))).symm.trans h)
      if eq : Nat.log2 b = addr i j then
        by simpa only [eq,(decode i j).1,(decode i j).2] using he.1
      else ih he.2 (by
        change (b ^^^ (1 <<< b.log2)).testBit _ = true
        rw [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_false eq,hb]
        rfl)

theorem recover2 : ∀ i j : Vertex, i ≠ j →
    (first (twoBits i j) = i ∧ second (twoBits i j) = j) ∨
    (first (twoBits i j) = j ∧ second (twoBits i j) = i) := by decide +kernel

theorem twoBit_iff (i j k : Vertex) : (twoBits i j).testBit k.val = true ↔ k=i ∨ k=j :=
  (by decide +kernel : ∀ i j k : Vertex, (twoBits i j).testBit k.val = true ↔ k=i ∨ k=j) i j k

structure At (A : Atlas) (p : Equiv.Perm Vertex) (M : ℕ) : Prop where
  read : ∀ i j, M.testBit (addr i j) = true ↔ A.edge (p i) (p j)

variable {A : Atlas} {p : Equiv.Perm Vertex} {M : ℕ} {x u y v : Label}

theorem common_read (h : At A p M) (i j k : Vertex) :
    (commonMask M i j).testBit k.val = true ↔ A.edge (p i) (p k) ∧ A.edge (p j) (p k) := by
  change ((slot 17 M i.val) &&& (slot 17 M j.val)).testBit k.val = true ↔ _
  rw [Nat.testBit_and, Layers.slot_bit,Layers.slot_bit,Bool.and_eq_true,← h.read,← h.read]
  rfl

theorem common_small (M : ℕ) (i j : Vertex) : commonMask M i j < 2^17 :=
  lt_of_le_of_lt (Nat.and_le_left) (slot_lt 17 M i.val)


theorem common_two (h : At A p M) {i j a b : Vertex}
    (he : A.nbr (p i) ∩ A.nbr (p j) = {p a,p b}) :
    commonMask M i j = twoBits a b := by
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < 17
  · exact
      let k : Vertex := ⟨m,hm⟩
      have hmem : (p k ∈ A.nbr (p i) ∩ A.nbr (p j)) ↔ k=a ∨ k=b := by
        simp [he,p.injective.eq_iff]
      Bool.eq_iff_iff.mpr ((common_read h i j k).trans
        ((by simpa only [Finset.mem_inter,Atlas.mem_nbr] using hmem :
            A.edge (p i) (p k) ∧ A.edge (p j) (p k) ↔ k=a ∨ k=b).trans (twoBit_iff a b k).symm))
  · have hm' := Nat.testBit_lt_two_pow ((common_small M i j).trans_le
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt hm)))
    change _ = ((1 <<< a.val) ||| (1 <<< b.val)).testBit m
    simp [hm',Nat.testBit_or,Nat.one_shiftLeft,
      show a.val ≠ m by omega,show b.val ≠ m by omega]

theorem At.down (s : A.Cut x u y v) (h : At (A.split x u y v) p M)
    {i j : Vertex} (hx : p i = x) (hy : p j = y) : At A p (remove M i j) := by
  constructor
  intro a b
  change (M ^^^ ((1 <<< (addr i j)) ||| (1 <<< (addr j i)))).testBit (addr a b) = true ↔ _
  rw [Nat.testBit_xor,Nat.testBit_or,Nat.one_shiftLeft,Nat.one_shiftLeft,
    Nat.testBit_two_pow,Nat.testBit_two_pow]
  have h₁ : ((decide (addr i j = addr a b)) || decide (addr j i = addr a b)) = true ↔
      Atlas.Diagonal x y (p a) (p b) := by
    simp only [Atlas.Diagonal,Bool.or_eq_true,decide_eq_true_iff,addr_eq,← hx,← hy,p.injective.eq_iff]
    grind
  have h₂ := h.read a b
  by_cases ht : Atlas.Diagonal x y (p a) (p b)
  · have hn : ¬A.edge (p a) (p b) := fun he => s.not_diag he ht
    simp only [h₁.mpr ht,h₂.mpr (Or.inr ht),Bool.xor_self,Bool.false_eq_true,hn]
  · have hn := Bool.eq_false_iff.mpr (mt h₁.mp ht)
    simp only [hn,Bool.xor_false,h₂,Atlas.split]
    exact ⟨fun h => h.resolve_right ht,Or.inl⟩

theorem At.down_rev (s : A.Cut x u y v) (h : At (A.split x u y v) p M)
    {i j : Vertex} (hx : p i = x) (hy : p j = y) : At A p (remove M j i) := by
  exact (show remove M i j = remove M j i from congrArg (Nat.xor M) (Nat.or_comm _ _)) ▸ At.down s h hx hy


theorem common_delete (s : A.Cut x u y v) (h : At (A.split x u y v) p M)
    {i j a b : Vertex} (hx : p i = x) (hy : p j = y) (hu : p a = u) (hv : p b = v) :
    commonMask M i j = twoBits a b :=
  common_two h (by rw [hx,hy,hu,hv]; exact s.can_delete.2.2.2.1)

theorem common_card (h : At A p M) {i j a b : Vertex}
    (e : commonMask M i j = twoBits a b) (ne : a ≠ b) :
    (A.nbr (p i) ∩ A.nbr (p j)).card = 2 := by
  have he : A.nbr (p i) ∩ A.nbr (p j) = {p a,p b} := by
    ext k
    obtain ⟨z,rfl⟩ := p.surjective k
    simp only [Finset.mem_inter,Atlas.mem_nbr,← common_read h i j z,e,twoBit_iff,
      Finset.mem_insert,Finset.mem_singleton,p.injective.eq_iff]
  simp [he, p.injective.ne ne]

end T17.Maps.Walk
