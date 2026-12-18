import T17.SpeedTiesReplay
import T17.GroupRunFlagWord

/-! Recover a checked price by equality of the entire packed certificate.
An unmatched position is verified by the ordinary live price checker. -/
namespace T17.Speed.Reuse
open Trees V34Batch Grouped GroupRun
noncomputable section

def term (cheap : Op ℕ → Bool) (memo : List (Op ℕ)) (k : ℕ) (op : Op ℕ) :=
  if Nat.beq k 65535 then cheap op else
    match op, memo[k]? with
    | .price w, some (.price v) => Nat.beq w v
    | _, _ => false

def check (cheap : Op ℕ → Bool) (memo : List (Op ℕ)) : ℕ → List (Op ℕ) → Bool
  | _, [] => true
  | k, op :: ops =>
    term cheap memo (Nat.land k 65535) op && check cheap memo (Nat.shiftRight k 16) ops

variable {d : Data} {cheap : Op ℕ → Bool} {memo ops other : List (Op ℕ)}
  {k : ℕ} {op : Op ℕ}

theorem term_sound (hc : ∀ {l : List (Op ℕ)}, l.all cheap = true → l.all d.prices.good = true)
    (hm : memo.all d.prices.good = true) (h : term cheap memo k op = true) :
    d.prices.good op = true := by
  unfold term at h
  split at h
  · exact List.all_eq_true.mp (hc (l:=[op]) (by simp [h])) _ (List.mem_cons_self ..)
  split at h
  · rename_i w v he
    obtain rfl := Nat.eq_of_beq_eq_true h
    obtain ⟨hk,hv⟩ := List.getElem?_eq_some_iff.mp he
    exact List.all_eq_true.mp hm _ (hv ▸ List.getElem_mem hk)
  · contradiction

theorem sound (hc : ∀ {l : List (Op ℕ)}, l.all cheap = true → l.all d.prices.good = true)
    (hm : memo.all d.prices.good = true) : ∀ (k : ℕ) (ops : List (Op ℕ)),
    check cheap memo k ops = true → ops.all d.prices.good = true
  | _, [], _ => rfl
  | k, op::ops, h =>
    let ⟨hp,hr⟩ := Bool.and_eq_true_iff.mp h
    Bool.and_eq_true_iff.mpr ⟨term_sound hc hm hp, sound hc hm (Nat.shiftRight k 16) ops hr⟩

theorem append {p : Op ℕ → Bool} (h : memo.all p = true) (h' : other.all p = true) :
    (memo ++ other).all p = true := by
  rw [List.all_append,h,h']; rfl

theorem assemble {o : Orbit.Guide} {part : Fragment} {eword a b c : ℕ}
    {s t : Ties.State} (ho : Orbit.Ready d o)
    (hg : FlagWord.exceptions part.exceptions = eword)
    (hc : ∀ {l : List (Op ℕ)}, l.all cheap = true → l.all d.prices.good = true)
    (hm : memo.all d.prices.good = true)
    (hf : FlagWord.check part eword a b ops = true)
    (hp : check cheap memo c ops = true)
    (hs : Ties.process d o k ops s = some t) :
    Ties.Piece d o part a b s t :=
  Ties.piece (ops := ops) ho (FlagWord.checked hg hf) (sound hc hm c ops hp) hs

end
end T17.Speed.Reuse
#print axioms T17.Speed.Reuse.assemble
