import T17.MapWalkQuick

/-! Unrolled degree heat and a certified two-byte table for the two
neighbours of a deletable edge. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


def byteLog (x : ℕ) := slot 3 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6b6db6db6db6db6db6db6db6d9249249249246db6db492240 x

theorem byteLog_eq {a : ℕ} (ha : a < 256) : byteLog a = a.log2 :=
  (by decide +kernel : ∀ i : Fin 256, byteLog i.val = i.val.log2) ⟨a,ha⟩

def tinyLog (x : ℕ) :=
  if Nat.blt x 256 then byteLog x
  else if Nat.blt x 65536 then Nat.add 8 (byteLog (Nat.shiftRight x 8))
  else if Nat.blt x 131072 then 16 else x.log2

theorem tinyLog_eq (a : ℕ) : tinyLog a = a.log2 := by
  rw [tinyLog]
  split
  · rename_i h
    exact byteLog_eq (Nat.blt_eq.mp h)
  · rename_i h
    have l : 256 ≤ a := Nat.le_of_not_lt (fun e => h (Nat.blt_eq.mpr e))
    split
    · rename_i t
      have u := Nat.blt_eq.mp t
      change 8 + byteLog (a >>> 8) = _
      rw [Nat.shiftRight_eq_div_pow,byteLog_eq (by omega)]
      have hf := (Nat.log2_eq_iff (show a/2^8 ≠ 0 by omega)).mp rfl
      symm
      rw [Nat.log2_eq_iff (by omega),Nat.add_assoc,pow_add,pow_add]
      rw [Nat.le_div_iff_mul_le (by decide),mul_comm] at hf
      constructor
      · exact hf.1
      · exact (Nat.div_lt_iff_lt_mul (by decide)).mp hf.2 |>.trans_eq (mul_comm _ _)
    · rename_i j
      split
      · rename_i z
        have := Nat.blt_eq.mp z
        have : 65536 ≤ a := Nat.le_of_not_lt (fun e => j (Nat.blt_eq.mpr e))
        exact ((Nat.log2_eq_iff (by omega : a ≠ 0)).mpr (by omega : 2^16 ≤ a ∧ a < 2^(16+1))).symm
      · rfl

def shortcutAlt (M : ℕ) (e : Pair) :=
  let x := commonMask M e.1 e.2
  let i := vertex (tinyLog x)
  (i,vertex (tinyLog (Nat.xor x (bit i))))

theorem shortcutAlt_eq (M : ℕ) (e : Pair) : shortcutAlt M e = alternate M e := by
  simp only [shortcutAlt,tinyLog_eq];rfl

def heatWord (d : ℕ) :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 0) 31) 4)) 0)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 5) 31) 4)) 114)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 10) 31) 4)) 228)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 15) 31) 4)) 342)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 20) 31) 4)) 456)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 25) 31) 4)) 570)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 30) 31) 4)) 684)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 35) 31) 4)) 798)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 40) 31) 4)) 912)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 45) 31) 4)) 1026)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 50) 31) 4)) 1140)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 55) 31) 4)) 1254)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 60) 31) 4)) 1368)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 65) 31) 4)) 1482)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 70) 31) 4)) 1596)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 75) 31) 4)) 1710)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (Nat.land (Nat.shiftRight d 80) 31) 4)) 1824)))

def atomicWeight (S : State) (i : Vertex) :=
  Nat.shiftLeft 1 (Nat.add (Nat.mul 4 (Nat.sub (S.degAt i) 4)) (Nat.mul 114 i.val))

theorem heatWord_eq (S : State) : heatWord S.deg = heat S := by
  have e : heatWord S.deg = sumV (atomicWeight S) := rfl
  rw [e,sumV_eq,heat,sumV_eq]
  apply sum_congr rfl
  intro i _
  change (1 <<< (4 * (S.degAt i - 4) + 114 * i.val)) =
    ((1 <<< (4 * (S.degAt i - 4))) <<< (114 * i.val))
  rw [Nat.one_shiftLeft,Nat.one_shiftLeft,Nat.shiftLeft_eq,pow_add]

def high (S : State) := Nat.ble 34359738368 S.pop

theorem high_eq (S : State) : high S = Nat.blt 6 (top S) := by
  apply Bool.eq_iff_iff.mpr
  rw [high,Nat.ble_eq,Nat.blt_eq]
  change _ ↔ 6 < S.pop.log2 / 5
  by_cases h : S.pop = 0
  · rw [h];decide
  have e := Nat.le_log2 (k := 35) h
  omega

end T17.Maps.Walk
