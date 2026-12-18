import T17.GroupRunPacked
import T17.SpeedLeaf

/-! Reuse a previously checked identity contraction after masking out all
unmarked coordinates. Each cached word must pass the full contraction. -/
namespace T17.GroupRun
open Trees Grouped V34Batch CAP
noncomputable section

def Agree (r : Labels.Row) (a b : Box) :=
  ∀ e ∈ r.events, a (Maximum.coord e) = b (Maximum.coord e)

theorem eq_min {f h : Labels.Event → Cut} : ∀ {l : List Labels.Event},
    (∀ t ∈ l, f t = h t) → Maximum.minimum f l = Maximum.minimum h l
  | [], _ => rfl
  | _ :: _, he => congrArg₂ min (he _ (List.mem_cons_self ..))
      (eq_min fun e h => he e (List.mem_cons_of_mem _ h))

theorem eq_any {f h : Labels.Event → Bool} : ∀ {l : List Labels.Event},
    (∀ t ∈ l, f t = h t) → l.any f = l.any h
  | [], _ => rfl
  | _ :: _, he => congrArg₂ Bool.or (he _ (List.mem_cons_self ..))
      (eq_any fun e h => he e (List.mem_cons_of_mem _ h))

variable {r : Labels.Row} {g : Labels.Group} {a b : Box}

theorem Agree.stop (he : Agree r a b) : Maximum.stop r a = Maximum.stop r b :=
  eq_min fun e h => congrArg Prod.snd (he e h)

theorem Agree.limit (he : Agree r a b) (e : Labels.Event) :
    Maximum.limit r a e = Maximum.limit r b e :=
  have h : Maximum.another r a e = Maximum.another r b e :=
    eq_any fun q hq => by simp only [Maximum.lo,he q hq]; rfl
  by simp only [Maximum.limit,h]

theorem Agree.chosen (he : Agree r a b) (g : Labels.Group) :
    Maximum.chosen r g a = Maximum.chosen r g b :=
  List.filter_congr fun e h => by
    simp only [Maximum.keep,he.limit,he.stop,Maximum.lo,he e h]
    rfl

theorem Agree.updated (he : Agree r a b) {l : List Labels.Event}
    (hl : ∀ p ∈ l, p ∈ r.events) (q : Labels.Event) (hq : q ∈ r.events) :
    Maximum.updated r a l (Maximum.coord q) = Maximum.updated r b l (Maximum.coord q) :=
  have eq : Maximum.minimum (Maximum.lo a) l = Maximum.minimum (Maximum.lo b) l :=
    eq_min fun e h => congrArg Prod.fst (he e (hl e h))
  have eh (u : Cut) :
      Maximum.upperEnd r a l (Maximum.coord q) u = Maximum.upperEnd r b l (Maximum.coord q) u :=
    match l with
    | [] => congrArg Prod.snd (he q hq)
    | [_] => by simp only [Maximum.upperEnd, he q hq, he.limit, he.stop]
    | _ :: _ :: _ => congrArg Prod.snd (he q hq)
  by simp only [Maximum.updated,eq,Maximum.raised,he q hq,eh]

theorem Agree.identity (he : Agree r a b) (h : Maximum.trim r g b = some b) :
    Maximum.trim r g a = some a :=
  let l := Maximum.chosen r g b
  have hl : ∀ e ∈ l, e ∈ r.events := fun e he => (List.mem_filter.mp he).1
  have trx : (if l.isEmpty then none else some (Maximum.updated r b l)) = some b := h
  let ⟨hn,hv⟩ := Option.ite_none_left_eq_some.mp trx
  have ht : Maximum.updated r b l = b := Option.some.inj hv
  have ha : Maximum.updated r a l = a :=
    funext fun i =>
      if hi : i ∈ r.events.map Maximum.coord then
        (List.mem_map.mp hi).elim fun q ⟨hq,eq⟩ =>
          eq ▸ (he.updated hl q hq).trans ((congrFun ht _).trans (he q hq).symm)
      else unmarked hi l hl
  by simp only [Maximum.trim, he.chosen, show Maximum.chosen r g b = l from rfl,
       ha, if_neg hn]

variable {d : Data} {x m : ℕ} {l : List ℕ}

def holds (d : Data) (m : ℕ) :=
  d.row.events.all fun e =>
    Nat.beq (first m (Maximum.coord e)) 63 && Nat.beq (last m (Maximum.coord e)) 63

def cacheOK (d : Data) (m : ℕ) (l : List ℕ) :=
  holds d m && l.all fun y => (maxTrim d y == some y)

def hit (m : ℕ) (l : List ℕ) (x : ℕ) :=
  frcN (Nat.land x m) fun z => l.any (Nat.beq z)

theorem mask_agree (hm : holds d m = true) {y : ℕ} (hy : Nat.land x m = y) :
    Agree d.row (box x) (box y) :=
  fun e h =>
    let k := Maximum.coord e
    let ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hm e h)
    have h₁ := Speed.mask_slot x m y (2*k.val) hy (Nat.eq_of_beq_eq_true a)
    have h₂ := Speed.mask_slot x m y (2*k.val+1) hy (Nat.eq_of_beq_eq_true b)
    by simp only [box,k] at h₁ h₂ ⊢; rw [h₁,h₂]

theorem hit_spec (hc : cacheOK d m l = true) (hh : hit m l x = true) :
    d.checker.trim (box x) = some (box x) :=
  let ⟨hm,hl⟩ := Bool.and_eq_true_iff.mp hc
  let ⟨y,hmem,hy⟩ := List.any_eq_true.mp
    (show l.any (Nat.beq (Nat.land x m)) = true from hh)
  have he : maxTrim d y = some y := beq_iff_eq.mp (List.all_eq_true.mp hl y hmem)
  have h : Maximum.trim d.row d.group (box y) = some (box y) :=
    (maximum_spec ..).symm.trans (congrArg (Option.map box) ((maxTrim_eq ..).symm.trans he))
  (mask_agree hm (Nat.eq_of_beq_eq_true hy)).identity h

def cached (d : Data) (m : ℕ) (l : List ℕ) (x : ℕ) : Option (Option ℕ) :=
  if hit m l x then some (skip d.links x) else inspect d true x

theorem cache_spec (hc : cacheOK d m l = true) (x : ℕ) :
    (cached d m l x).map (Option.map box) =
    (d.checker.trim (box x)).map (angular d.checker true) :=
  if h : hit m l x = true then
    have hm : Maximum.trim d.row d.group (box x) = some (box x) := hit_spec hc h
    by simp only [cached,h,if_true,hm,Option.map_some,skip_eq,propagate_spec,
      angular,Data.checker]
  else (congrArg (Option.map (Option.map box)) ((if_neg h).trans (inspect_eq ..))).trans
    (prepare_spec ..)

def replay (d : Data) (m : ℕ) (l : List ℕ) : List (Op ℕ) → List ℕ → Option (List ℕ)
  | [], s => some s
  | _ :: _, [] => none
  | op :: ops, x :: s =>
    frcN x fun y => (execute op (cached d m l y)).bind fun t => replay d m l ops (t ++ s)

theorem replay_spec (hc : cacheOK d m l = true) {t : List ℕ} :
    ∀ ops s, List.all ops d.prices.good = true → replay d m l ops s = some t →
    run d.checker true ops (s.map box) = some (t.map box)
  | [], s, _, h => congrArg (Option.map (List.map box)) h
  | _ :: _, [], _, h => by contradiction
  | op :: ops, x :: s, hp, h =>
    let ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (List.all_cons .. |>.symm.trans hp)
    have h₁ : ((execute op (cached d m l x)).bind fun u => replay d m l ops (u ++ s)) = some t := h
    let ⟨u,hu,hr⟩ := Option.bind_eq_some_iff.mp h₁
    have hs : step d.checker true (box x) op = some (u.map box) :=
      (finish_spec ..).trans ((congrArg (finish d.checker op) (cache_spec hc x).symm).trans
        (execute_spec ha _ hu))
    by simpa only [List.map_cons, run, hs, Option.bind_some, List.map_append]
      using replay_spec hc ops (u ++ s) hb hr

theorem cached_piece {a b : ℕ} {f : Fragment} {s t : List ℕ} {ops : List (Op ℕ)}
    (hc : cacheOK d m l = true) (hf : layout f a b ops = true)
    (hp : ops.all d.prices.good = true) (hs : replay d m l ops s = some t) :
    Piece d true f a b s t :=
  let ⟨hn,hg⟩ := Bool.and_eq_true_iff.mp hf
  ⟨ops,Nat.eq_of_beq_eq_true hn,hg,replay_spec hc _ _ hp hs⟩

end
end T17.GroupRun
#print axioms T17.GroupRun.cached_piece
