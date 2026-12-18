import T17.GroupRunCache

/-! C17. The three incidences of a fan need no additional information
beyond their own two spokes and opposite pair. Frequent triples are
prechecked. Any other triple goes through the original table lookups. -/
namespace T17.GroupRun
open Trees Grouped V34Batch CAP
noncomputable section

structure Memo where
  item : Links.Incidence
  fields : ℕ
  keys : List ℕ

def completePair (m : ℕ) (i : Pair) :=
  Nat.beq (first m i) 63 && Nat.beq (last m i) 63

def Memo.ok (a : Memo) :=
  completePair a.fields a.item.leftCoord && completePair a.fields a.item.rightCoord &&
    completePair a.fields a.item.oppCoord && a.keys.all (unchanged a.item)

theorem read_pair {x y m : ℕ} {i : Pair} (hm : completePair m i = true)
    (hy : Nat.land x m = y) : first x i = first y i ∧ last x i = last y i :=
  let ⟨l,r⟩ := Bool.and_eq_true_iff.mp hm
  ⟨Speed.mask_slot x m y (2*i.val) hy (Nat.eq_of_beq_eq_true l),
    Speed.mask_slot x m y (2*i.val+1) hy (Nat.eq_of_beq_eq_true r)⟩

theorem Memo.unchanged_of_hit {a : Memo} (ha : a.ok = true) {x : ℕ}
    (hx : hit a.fields a.keys x = true) : unchanged a.item x = true :=
  let ⟨h₁,hk⟩ := Bool.and_eq_true_iff.mp ha
  let ⟨h₂,ho⟩ := Bool.and_eq_true_iff.mp h₁
  let ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h₂
  let ⟨y,hmem,h⟩ := List.any_eq_true.mp
    (show a.keys.any (Nat.beq (Nat.land x a.fields)) = true from hx)
  have he := Nat.eq_of_beq_eq_true h
  let ⟨u,v⟩ := read_pair hl he
  let ⟨w,z⟩ := read_pair hr he
  let ⟨c,d⟩ := read_pair ho he
  by simpa only [unchanged, u,v,w,z,c,d] using List.all_eq_true.mp hk y hmem

def Memo.touch (a : Memo) (x : ℕ) : Option ℕ :=
  if hit a.fields a.keys x then some x else angle a.item x

theorem Memo.touch_eq {a : Memo} (ha : a.ok = true) (x : ℕ) :
    a.touch x = angle a.item x :=
  if h : hit a.fields a.keys x = true then
    (if_pos h).trans (unchanged_angle (unchanged_of_hit ha h)).symm
  else if_neg h

def lookup : List Memo → ℕ → Option ℕ
  | [], x => some x
  | a :: as, x => (a.touch x).bind (fun w => frcN w (lookup as))

theorem lookup_eq : ∀ {as : List Memo}, as.all Memo.ok = true → ∀ x,
    lookup as x = propagate (as.map Memo.item) x
  | [], _, _ => rfl
  | a :: as, h, x =>
    let ⟨ha,hh⟩ := Bool.and_eq_true_iff.mp (List.all_cons .. |>.symm.trans h)
    by simp only [lookup, Memo.touch_eq ha, Fast.force, lookup_eq hh, List.map_cons, propagate]

def armed (d : Data) (m : ℕ) (l : List ℕ) (as : List Memo) (x : ℕ) :=
  if hit m l x then some (lookup as x)
  else (maxTrim d x).map fun y => frcN y (lookup as)

def walk (d : Data) (m : ℕ) (l : List ℕ) (as : List Memo) :
    List (Op ℕ) → List ℕ → Option (List ℕ)
  | [], s => some s
  | _ :: _, [] => none
  | op :: ops, x :: s =>
    frcN x fun y => (execute op (armed d m l as y)).bind fun t => walk d m l as ops (t ++ s)

variable {d : Data} {m : ℕ} {l : List ℕ} {as : List Memo}

theorem armed_eq (h : as.all Memo.ok = true) (he : as.map Memo.item = d.links) (x : ℕ) :
    armed d m l as x = cached d m l x :=
  by simp only [armed, cached, inspect, Fast.force, lookup_eq h, he, skip_eq, if_true]

theorem walk_eq (h : as.all Memo.ok = true) (he : as.map Memo.item = d.links) :
    ∀ ops s, walk d m l as ops s = replay d m l ops s
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: ops, _ :: _ => by simp only [walk, replay, armed_eq h he, walk_eq h he ops]

theorem walk_piece {a b : ℕ} {f : Fragment} {s t : List ℕ} {ops : List (Op ℕ)}
    (hc : cacheOK d m l = true) (h : as.all Memo.ok = true) (he : as.map Memo.item = d.links)
    (hf : layout f a b ops = true) (hp : ops.all d.prices.good = true)
    (hs : walk d m l as ops s = some t) : Piece d true f a b s t :=
  cached_piece hc hf hp ((walk_eq h he ..).symm.trans hs)

end
end T17.GroupRun
#print axioms T17.GroupRun.walk_piece
