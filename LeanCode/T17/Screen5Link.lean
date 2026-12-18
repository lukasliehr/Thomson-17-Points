import T17.ScreenKeys
import T17.Screen6

/-! Verify all graph keys against each stage of the single-box screen. -/
namespace T17.Screen5

def Link (input : List (ℕ × ℕ)) (kept : List ℕ) : Prop :=
  ∀ {q : ℕ}, q ∈ keysOf input → ∀ {Y : Config}, admissible Y → energy Y ≤ U → Pass Y q →
    q ∈ kept

theorem block_link {w : ℕ × ℕ} {after : List ℕ} {r : List Instance}
    (h : r.all Instance.check = true)
    (hc : ∀ q ∈ blockKeys w, q ∈ after ∨ q ∈ Keys r ∨ q ∈ Keys Screen6.rows) :
    Link [w] after :=
  fun {_} hq {_} ha hu hd =>
    (hc _ (by simpa [keysOf] using hq)).resolve_right fun hz =>
      hu.not_gt (hz.elim (fun e => exclude h e ha hd)
        (fun e => Screen6.exclude_weak e ha (hd false)))

theorem merge {a b : List (ℕ × ℕ)} {u v : List ℕ} (h : Link a u) (g : Link b v) :
    Link (a ++ b) (u ++ v) :=
  fun {_} hq {_} ha hu hd =>
    List.mem_append.mpr ((List.mem_append.mp ((keys_append a b) ▸ hq)).imp
      (fun hm => h hm ha hu hd) (fun hm => g hm ha hu hd))

theorem link_change {a b : List (ℕ × ℕ)} {u : List (ℕ × ℕ)} {v : List ℕ}
    (h : Link a v) (ha : a = b) (hv : v = keysOf u) : Link b (keysOf u) :=
  ha ▸ hv ▸ h

end T17.Screen5

