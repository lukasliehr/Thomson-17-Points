import T17.MapWalkCheap
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
namespace T17.Maps.Walk

def pickN (p : Bool) (yes no : ℕ) := Bool.rec (motive := fun _ => ℕ) no yes p
def fl3 (x : ℕ) := pickN (Nat.blt x 256) (byteLog x) (bl3 x)
def fl4 (x : ℕ) := pickN (Nat.blt x (Nat.shiftLeft 1 8))
  (fl3 x) (Nat.add 8 (fl3 (Nat.shiftRight x 8)))
def fl5 (x : ℕ) := pickN (Nat.blt x (Nat.shiftLeft 1 16))
  (fl4 x) (Nat.add 16 (fl4 (Nat.shiftRight x 16)))
def fl6 (x : ℕ) := pickN (Nat.blt x (Nat.shiftLeft 1 32))
  (fl5 x) (Nat.add 32 (fl5 (Nat.shiftRight x 32)))
def fl7 (x : ℕ) := pickN (Nat.blt x (Nat.shiftLeft 1 64))
  (fl6 x) (Nat.add 64 (fl6 (Nat.shiftRight x 64)))
def fl8 (x : ℕ) := pickN (Nat.blt x (Nat.shiftLeft 1 128))
  (fl7 x) (Nat.add 128 (fl7 (Nat.shiftRight x 128)))
def fl9 (x : ℕ) := pickN (Nat.blt x (Nat.shiftLeft 1 256))
  (fl8 x) (Nat.add 256 (fl8 (Nat.shiftRight x 256)))
def fl10 (x : ℕ) := pickN (Nat.blt x (Nat.shiftLeft 1 512))
  (fl9 x) (Nat.add 512 (fl9 (Nat.shiftRight x 512)))
def fl11 (x : ℕ) := pickN (Nat.blt x (Nat.shiftLeft 1 1024))
  (fl10 x) (Nat.add 1024 (fl10 (Nat.shiftRight x 1024)))
def fastFold (f : Vertex → Vertex → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun bits t => pickN (Nat.beq bits 0) t 0)
    (fun _ go bits t =>
      pickN (Nat.beq t 0) 0 <|
      pickN (Nat.beq bits 0) t <|
      let z := fl11 bits
      let k := Nat.div z 6
      go (Nat.xor bits (Nat.shiftLeft 1 z)) (f (vertex (Nat.div k 17)) (vertex k) t))


theorem pickN_eq (p : Bool) (u v : ℕ) : pickN p u v = if p then u else v :=
  by cases p <;> rfl

theorem fl3_eq (x : ℕ) : fl3 x = bl3 x :=
  (pickN_eq _ _ _).trans <|
    if h : Nat.blt x 256 = true then
      (if_pos h).trans ((by decide +kernel : ∀ t : Fin 256, byteLog t.val = bl3 t.val) ⟨x,Nat.blt_eq.mp h⟩)
    else if_neg h

theorem fl4_eq (x : ℕ) : fl4 x = bl4 x := by
  simp only [fl4,pickN_eq,fl3_eq]; rfl

theorem fl5_eq (x : ℕ) : fl5 x = bl5 x := by
  simp only [fl5,pickN_eq,fl4_eq]; rfl

theorem fl6_eq (x : ℕ) : fl6 x = bl6 x := by
  simp only [fl6,pickN_eq,fl5_eq]; rfl

theorem fl7_eq (x : ℕ) : fl7 x = bl7 x := by
  simp only [fl7,pickN_eq,fl6_eq]; rfl

theorem fl8_eq (x : ℕ) : fl8 x = bl8 x := by
  simp only [fl8,pickN_eq,fl7_eq]; rfl

theorem fl9_eq (x : ℕ) : fl9 x = bl9 x := by
  simp only [fl9,pickN_eq,fl8_eq]; rfl

theorem fl10_eq (x : ℕ) : fl10 x = bl10 x := by
  simp only [fl10,pickN_eq,fl9_eq]; rfl

theorem fl11_eq (x : ℕ) : fl11 x = bl11 x := by
  simp only [fl11,pickN_eq,fl10_eq]; rfl

theorem fastFold_eq (f : Vertex → Vertex → ℕ → ℕ) (n : ℕ) : fastFold f n = foldBits f n := by
  induction n with
  | zero => exact funext fun b => funext fun t => pickN_eq _ _ _
  | succ n ih =>
    exact
      have exp : fastFold f (n+1) = fun b t =>
          pickN (Nat.beq t 0) 0 (pickN (Nat.beq b 0) t
            (fastFold f n (Nat.xor b (Nat.shiftLeft 1 (fl11 b)))
              (f (vertex (Nat.div (Nat.div (fl11 b) 6) 17)) (vertex (Nat.div (fl11 b) 6)) t))) :=
        rfl
      exp.trans (by simp only [pickN_eq,fl11_eq,ih]; rfl)

end T17.Maps.Walk

#print axioms T17.Maps.Walk.fastFold_eq
