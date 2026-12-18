import T17.PackedV34Sound

/-!
Fast exact comparison of every claimed v34 leaf box. Pack the stack of
pending boxes into 6-bit slots and prove a simulation of the generic
decoded checker. One equality now checks 272 endpoint indices at once.
-/
namespace T17.V34Batch

open CAP T17.Trees
noncomputable section

def setCut (x j : ℕ) (v : Cut) : ℕ :=
  x % 2^(6*j) + (v.val + (x / 2^(6*(j+1))) * 2^6) * 2^(6*j)

theorem slot_set (x i j : ℕ) (v : Cut) :
    slot 6 (setCut x j v) i = if i = j then v.val else slot 6 x i :=
  let hr := Nat.mod_lt x (Nat.two_pow_pos (6*j))
  let hv : v.val < 2^6 := by omega
  (lt_trichotomy i j).elim
    (fun hij => (slot_add_mul_lo 6 j _ _ i hr hij).trans
      ((slot_mod 6 x j i hij).trans (if_neg hij.ne).symm))
    (Or.rec
      (fun hij => by
        subst i
        exact (slot_add_mul_hi 6 j _ _ 0 hr).trans
          ((slot_cons_zero _ _ _ hv).trans (if_pos rfl).symm))
      (fun hji => by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ i from hji)
        rw [if_neg hji.ne', show i = j + (k+1) by omega, setCut,
          slot_add_mul_hi 6 j _ _ (k+1) hr, slot_cons_succ 6 _ _ k hv,
          slot_div, show j+(k+1) = j+1+k by omega]))

def lowerCode (x : ℕ) (p : Pair) (k : Cut) := setCut x (2*p.val+1) k
def upperCode (x : ℕ) (p : Pair) (k : Cut) := setCut x (2*p.val) k

theorem box_lower (x : ℕ) (p : Pair) (k : Cut) :
    box (lowerCode x p k) = below (box x) p k := by
  funext j
  by_cases hj : j = p <;> simp [box, lowerCode, slot_set, below, hj,
    show 2 * j.val ≠ 2*p.val+1 by omega, Fin.val_inj]

theorem box_upper (x : ℕ) (p : Pair) (k : Cut) :
    box (upperCode x p k) = above (box x) p k := by
  funext j
  by_cases hj : j = p <;> simp [box, upperCode, slot_set, above, hj,
    show 2 * j.val+1 ≠ 2*p.val by omega, Fin.val_inj]

theorem box_mask (x : ℕ) : box (x % 2^1632) = box x :=
  funext fun p => by
    simp only [box, show 1632 = 6 * 272 by rfl,
      slot_mod 6 x 272 (2*p.val) (by omega), slot_mod 6 x 272 (2*p.val+1) (by omega)]

def initial : ℕ := 2048 * ones 12 136

theorem box_initial : box initial = full :=
  funext (show ∀ p, box initial p = full p from by decide +kernel)

def push (x : ℕ) (p : Pair) (k : Cut) (high : Bool) (s : List ℕ) :=
  if high then upperCode x p k :: lowerCode x p k :: s
  else lowerCode x p k :: upperCode x p k :: s

theorem push_map (x : ℕ) (p : Pair) (k : Cut) (high : Bool) (s : List ℕ) :
    (push x p k high s).map box = children (box x) p k high ++ s.map box := by
  cases high <;> simp [push, children, box_lower, box_upper]

def fast : List (Op ℕ) → List ℕ → Bool
  | [], s => s.isEmpty
  | _ :: _, [] => false
  | .price n :: ops, x :: s => (n % 2^1632 == x) && fast ops s
  | .split p k high :: ops, x :: s =>
    decide ((box x p).1 < k ∧ k < (box x p).2) && fast ops (push x p k high s)
  | _ :: _, _ :: _ => false

theorem same_of_mask {n x : ℕ} (h : (n % 2^1632 == x) = true) : same (box x) n = true :=
  let he : box x = box n := (congrArg box (beq_iff_eq.mp h)).symm.trans (box_mask n)
  decide_eq_true (fun p => congrFun he p)

theorem fast_sound :
    ∀ (ops : List (Op ℕ)) (s : List ℕ), fast ops s = true →
      (run (ordinary same) false ops (s.map box)).any List.isEmpty = true
  | [], s, h => by simpa [run] using (show s.isEmpty = true from h)
  | _ :: _, [], h => by simp [fast] at h
  | .price n :: ops, x :: s, h => by
    simp only [fast, Bool.and_eq_true] at h
    simpa [run, ordinary, step, angular, stepCore, same_of_mask h.1] using fast_sound ops s h.2
  | .split p k high :: ops, x :: s, h => by
    simp only [fast, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [run, ordinary, step, angular, stepCore, h.1, push_map] using fast_sound ops (push x p k high s) h.2
  | .noAngle :: _, _ :: _, h => by simp [fast] at h
  | .noMaximum :: _, _ :: _, h => by simp [fast] at h

theorem fast_root {ops : List (Op ℕ)} (h : fast ops [initial] = true) :
    (run (ordinary same) false ops [full]).any List.isEmpty = true := by
  simpa [box_initial] using fast_sound ops [initial] h

end
end T17.V34Batch
