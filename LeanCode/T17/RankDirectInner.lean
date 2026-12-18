import T17.RankDirectQuick

/-! Keep the arithmetic of the inner loop in primitive natural operations.
Each compact mask is checked against the corresponding signed-Gram digit. -/
noncomputable section
namespace T17.Rank.Direct.Inner
open CAP CAP.PSD Finset Fast CAP.Enum
set_option exponentiation.threshold 10240

def pop (x : ℕ) := Nat.land (Nat.shiftRight (Nat.mul x (ones 8 17)) 128) 255
def kind (g i j : ℕ) :=
  Nat.add (Nat.mul 35 (Nat.land 1 (Nat.shiftRight g (Wide.pos i j))))
    (Nat.add (Nat.mul 7 (Nat.sub (Nat.add (pop (Wide.neigh g i)) (pop (Wide.neigh g j))) 8))
      (pop (Nat.land (Wide.neigh g i) (Wide.neigh g j))))

def offer (s m : ℕ) :=
  Nat.sub
    (Nat.add (Nat.shiftRight m 81) (Nat.mul (Nat.land (Nat.shiftRight m 64) 131071) s))
    (Nat.add (Nat.shiftLeft s 15) (Nat.shiftLeft (Nat.add (Nat.sub (Nat.land m 4294967295) s)
      (Nat.sub s (Nat.land (Nat.shiftRight m 32) 4294967295))) 64))
def read (r : Ticket) (i j : ℕ) :=
  Nat.land (Nat.shiftRight (Row.spread r.factor j) (Nat.mul 576 i)) 4294967295
def index (x i j : ℕ) :=
  Nat.land (Nat.shiftRight x (Nat.add (Nat.mul 153 i) (Nat.mul 9 j))) 511
def cost (r : Ticket) (i j : ℕ) :=
  frcN (kind r.graph i j) fun t =>
    offer (read r i j) (Nat.land (Nat.shiftRight (Jump.select t)
      (Nat.mul 144 (index r.hint i j))) (mask 144))
def income (r : Ticket) := addUp (fun j => addUp (fun i => cost r i j) j) 17
def test (r : Ticket) :=
  let p := Nat.add (Nat.add 107881513663 (income r)) (Nat.shiftLeft (Row.diag r) 14)
  Nat.blt r.graph (Nat.shiftLeft 1 138) && (Nat.blt r.factor (Nat.shiftLeft 1 9792) &&
    (valid r.factor && enough p (first r.factor 0) (first r.factor 1) (cross r.factor)))

theorem kind_eq (g i j : ℕ) : kind g i j = Wide.classify g i j := rfl
theorem index_eq (x i j : ℕ) :
    index x i j = slot 9 x (Nat.add (Nat.mul 17 i) j) := by
  have he : Nat.add (Nat.mul 153 i) (Nat.mul 9 j) =
      Nat.mul 9 (Nat.add (Nat.mul 17 i) j) := by
    simp only [Nat.add_eq,Nat.mul_eq]
    omega
  rw [index,he]
  rfl

private theorem slot0 (m k : ℕ) : slot k m 0 = m &&& mask k := by
  change (m >>> (k*0)) &&& mask k = _
  rw [mul_zero, Nat.shiftRight_eq_div_pow,pow_zero,Nat.div_one]

theorem offer_eq (s m : ℕ) : offer s m = Row.bid s m := by
  unfold Row.bid Jump.slope Jump.low
  rw [slot0,slot0]
  rfl

variable {r : Ticket}

theorem read_eq (hv : valid r.factor = true) (hx : r.factor < 2^(w*272))
    {i j : ℕ} (hi : i < 17) (hj : j < 17) :
    read r i j = slot Row.stride (Row.spread r.factor j) i := by
  have he := Row.digit_eq hv hx hi hj
  have hl : slot Row.stride (Row.spread r.factor j) i < 2^32 :=
    he.trans_lt (code_lt (row_ok hv hi) (good_flip (row_ok hv hj)) (by decide) (by decide))
  have hs (x : ℕ) (h : x &&& mask 576 < 2^32) : x &&& mask 32 = x &&& mask 576 := by
    simp only [mask_eq,Nat.and_two_pow_sub_one_eq_mod] at h ⊢
    exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow (2:ℕ) (show 32 ≤ 576 by decide))).symm.trans
      (Nat.mod_eq_of_lt h)
  exact hs _ hl

theorem cost_eq (hv : valid r.factor = true) (hx : r.factor < 2^(w*272))
    {i j : ℕ} (hi : i < 17) (hj : j < 17) :
    cost r i j = Row.cost r i j := by
  rw [cost,kind_eq]
  exact congrArg (frcN (Wide.classify r.graph i j)) (funext fun t => by
    rw [offer_eq,read_eq hv hx hi hj,index_eq]
    rfl)

end T17.Rank.Direct.Inner
