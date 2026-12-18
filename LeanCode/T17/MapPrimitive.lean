import T17.MapBank

/-! Compressed C09 split checks. The matrix comparison uses only the
    primitive natural-number operations in the kernel loop. -/
noncomputable section
open T17.Labels CAP CAP.Enum
namespace T17.Maps.Layers

def val (w j : Nat) := Nat.land 31 (Nat.shiftRight w (Nat.mul 5 j))
def bit (x k : Nat) := Nat.land 1 (Nat.shiftRight x k)
def mark (i j : Nat) := Nat.add (Nat.mul 17 i) j
def cutMask (i n : Nat) :=
  Nat.xor (Nat.xor (ones 17 17) (Nat.shiftLeft 1 (Nat.mul 17 i))) (Nat.shiftLeft 1 (Nat.mul 17 n))

def fastCheck (q n i d rev s r f g : Nat) :=
  let m := Nat.shiftRight f 85
  let t := Nat.shiftRight g 223
  let q' := Nat.shiftRight q 138
  let z := cutMask i n
  let rowI := Nat.shiftRight m (Nat.mul 17 i)
  let rowN := Nat.shiftRight m (Nat.mul 17 n)
  allBelow (fun j =>
    let a := val f j
    let b := val rev j
    Nat.blt a 17 && Nat.beq (val g a) j &&
    Nat.beq (slot 17 m j) (slot 17 t a) &&
    (Nat.beq i j || Nat.beq n j ||
      Nat.beq (Nat.land (Nat.shiftRight m a) z) (Nat.land (Nat.shiftRight q' j) z)) &&
    (Nat.beq (bit rowI a) 1 ==
      (Nat.beq n j || (Nat.blt b d && !(Nat.blt s b && Nat.blt b r)))) &&
    (Nat.beq (bit rowN a) 1 ==
      (Nat.beq i j || (Nat.ble s b && Nat.ble b r)))) 17

variable {q : Graph} {n : Nat} {i : Vertex} {R : Ring} {s r : Nat} {p : Code}

def cert (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) (p : Code) :=
  fastCheck q n i.val R.d R.order.rev s r p.fwd p.rev

structure Line (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) (p : Code) (j : Vertex) : Prop where
  ok : digit p.fwd j < 17
  back : val p.rev (digit p.fwd j) = j.val
  row : slot 17 (aligned p) j.val = slot 17 (matrix (supplied p)) (digit p.fwd j)
  mask : i = j ∨ n = j.val ∨
    col (digit p.fwd j) i n (aligned p) = col j.val i n (matrix q)
  pivot : Nat.beq (bit ((aligned p) >>> (17 * i.val)) (digit p.fwd j)) 1 =
    (Nat.beq n j.val || (Nat.blt (digit R.order.rev j) R.d &&
      !(Nat.blt s (digit R.order.rev j) && Nat.blt (digit R.order.rev j) r)))
  fresh : Nat.beq (bit ((aligned p) >>> (17 * n)) (digit p.fwd j)) 1 =
    (Nat.beq i.val j.val ||
      (Nat.ble s (digit R.order.rev j) && Nat.ble (digit R.order.rev j) r))

theorem line (h : cert q n i R s r p = true) (j : Vertex) : Line q n i R s r p j := by
  unfold cert fastCheck at h
  dsimp only at h
  have e := (allBelow_iff _ _).mp h _ j.isLt
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,Bool.or_eq_true,beq_iff_eq] at e
  have sh : Nat.shiftRight p.rev 223 = matrix (supplied p) := by
    change p.rev >>> 223 = (p.rev >>> 85) >>> 138
    rw [← Nat.shiftRight_add]
  rw [sh] at e
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := e
  exact ⟨ha,hb,hc,by simpa only [or_assoc,Fin.val_inj] using! hd,he,hf⟩

theorem code_ok (h : cert q n i R s r p = true) : p.valid = true := by
  have ok (j) : digit p.fwd j < 17 := (line h j).ok
  have e (j) : (p.fn j).val = digit p.fwd j := Nat.mod_eq_of_lt (ok j)
  have u (j) : digit p.rev (p.fn j) = j.val := by
    change val p.rev (p.fn j).val = _
    rw [e]; exact (line h j).back
  have le (j) : applyCode p.rev (p.fn j) = j :=
    Fin.ext (by rw [applyCode,vertex,u];exact Nat.mod_eq_of_lt j.isLt)
  have surj := (Finite.injective_iff_surjective (f:=p.fn)).mp (Function.LeftInverse.injective le)
  have c (j) : digit p.rev j < 17 ∧ p.fn (applyCode p.rev j) = j := by
    obtain ⟨k,rfl⟩ := surj j
    rw [le,u]; exact ⟨k.isLt,rfl⟩
  unfold Code.valid allV
  exact (allBelow_iff _ _).mpr fun j _ => by
    simp only [Bool.and_eq_true,Nat.blt_eq,beq_iff_eq]
    exact ⟨⟨ok _,(c _).1⟩,le _,(c _).2⟩

