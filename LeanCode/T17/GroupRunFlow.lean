import T17.GroupRunMemo

/-! Reuse an unchanged maximum and all unchanged angles until a split
changes a relevant coordinate. Reuse compares every masked field. -/
namespace T17.GroupRun.Flow
open CAP Trees Grouped V34Batch
noncomputable section

structure Guide where
  marks : ℕ
  keys : List ℕ
  memo : List Memo
  mask : ℕ

def covers (g : Guide) :=
  Nat.beq (Nat.land g.marks g.mask) g.marks &&
  g.memo.all fun a => Nat.beq (Nat.land a.fields g.mask) a.fields

def clear (g : Guide) (x : ℕ) :=
  hit g.marks g.keys x && g.memo.all (fun a => hit a.fields a.keys x)

def ready (g : Guide) (x : ℕ) : Option ℕ → Bool
  | none => clear g x
  | some y => Nat.beq (Nat.land x g.mask) (Nat.land y g.mask) || clear g x

abbrev State := List (ℕ × Option ℕ)
def send (t : List ℕ) (key : Option ℕ) := t.map fun w => (w,key)

def process (d : Data) (g : Guide) : List (Op ℕ) → State → Option (List ℕ)
  | [], s => some (s.map Prod.fst)
  | _ :: _, [] => none
  | op :: ops, (x,k) :: s =>
    frcN x fun y =>
      if ready g y k then
        (core y op).bind fun t => process d g ops (send t (some y) ++ s)
      else
        (execute op (armed d g.marks g.keys g.memo y)).bind fun t =>
          process d g ops (send t none ++ s)

def run (d : Data) (g : Guide) (ops : List (Op ℕ)) (s : List ℕ) :=
  process d g ops (send s none)

structure Valid (d : Data) (g : Guide) : Prop where
  maskOK : covers g = true
  trim : cacheOK d g.marks g.keys = true
  angles : g.memo.all Memo.ok = true
  list : g.memo.map Memo.item = d.links

variable {d : Data} {g : Guide} {x y : ℕ}

theorem hit_eq {m w x y : ℕ} (l : List ℕ)
    (hs : Nat.beq (Nat.land m w) m = true) (he : Nat.land x w = Nat.land y w) :
    hit m l x = hit m l y :=
  have hm : w &&& m = m := (Nat.and_comm _ _).trans (Nat.eq_of_beq_eq_true hs)
  have hh : x &&& m = y &&& m := by
    simpa only [Nat.and_assoc,hm] using congrArg (fun z => z &&& m) (show x &&& w = y &&& w from he)
  by simp only [hit,Nat.land_eq,hh]

theorem transferred (h : covers g = true) (hy : clear g y = true)
    (he : Nat.land x g.mask = Nat.land y g.mask) : clear g x = true :=
  let ⟨hm,ha⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hk,hl⟩ := Bool.and_eq_true_iff.mp hy
  (Bool.and_eq_true ..).mpr ⟨(hit_eq _ hm he).trans hk,
    List.all_eq_true.mpr fun a mem =>
      (hit_eq _ (List.all_eq_true.mp ha a mem) he).trans (List.all_eq_true.mp hl a mem)⟩

theorem lookup_clean : ∀ {l : List Memo}, l.all (fun a => hit a.fields a.keys x) = true →
    lookup l x = some x
  | [], _ => rfl
  | a :: as, h =>
    let ⟨ha,hh⟩ := Bool.and_eq_true_iff.mp (List.all_cons .. |>.symm.trans h)
    by simp only [lookup,Memo.touch,ha,if_true,Option.bind_some,Fast.force,lookup_clean hh]

theorem step_clean (v : Valid d g) (h : clear g x = true)
    {op : Op ℕ} {t : List ℕ} (hp : d.prices.good op = true) (hs : core x op = some t) :
    step d.checker true (box x) op = some (t.map box) :=
  let ⟨hm,ha⟩ := Bool.and_eq_true_iff.mp h
  have ht := hit_spec v.trim hm
  have he : d.checker.angles (box x) = some (box x) :=
    have hg : propagate d.links x = some x :=
      v.list ▸ (lookup_eq v.angles x).symm.trans (lookup_clean ha)
    (propagate_spec d.links x).symm.trans (congrArg (Option.map box) hg)
  by simp only [step,ht,angular,if_true,he,core_spec hp hs]

theorem step_normal (v : Valid d g) {op : Op ℕ} {t : List ℕ}
    (hp : d.prices.good op = true)
    (hs : execute op (armed d g.marks g.keys g.memo x) = some t) :
    step d.checker true (box x) op = some (t.map box) :=
  let h := (congrArg (fun z => execute op z) (armed_eq v.angles v.list x)).symm.trans hs
  (finish_spec ..).trans ((congrArg (finish d.checker op) (cache_spec v.trim x).symm).trans
    (execute_spec hp _ h))

def live (g : Guide) (s : State) :=
  ∀ b ∈ s, ∀ y : ℕ, b.2 = some y → clear g y = true

theorem live_sent {k : Option ℕ} {s : State} (hs : live g s)
    (t : List ℕ) (hk : ∀ y, k = some y → clear g y = true) :
    live g (send t k ++ s) :=
  fun b hb y hy =>
    (List.mem_append.mp hb).elim
      (fun ht => (List.mem_map.mp ht).elim fun _ ⟨_,e⟩ => hk y (by simpa only [← e] using hy))
      (fun h => hs b h y hy)

theorem fst_send (t : List ℕ) (k : Option ℕ) :
    (send t k).map Prod.fst = t :=
  by simp [send,Function.comp_def]

theorem chosen {k : Option ℕ} (h : covers g = true)
    (hk : ∀ y, k = some y → clear g y = true)
    (hr : ready g x k = true) : clear g x = true :=
  match k with
  | none => hr
  | some y => (Bool.or_eq_true_iff.mp hr).elim
      (fun he => transferred h (hk y rfl) (Nat.eq_of_beq_eq_true he)) id

theorem process_ok (v : Valid d g) {t : List ℕ} :
    ∀ (ops : List (Op ℕ)) (s : State), live g s → ops.all d.prices.good = true →
      process d g ops s = some t →
      Trees.run d.checker true ops ((s.map Prod.fst).map box) = some (t.map box)
  | [], s, _, _, h => congrArg (Option.map (List.map box)) h
  | _ :: _, [], _, _, h => by contradiction
  | op :: ops, (x,k) :: s, hs, hp, h =>
    let ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (List.all_cons .. |>.symm.trans hp)
    have hx : ∀ y, k = some y → clear g y = true := hs _ (List.mem_cons_self ..)
    have hl : live g s := fun _ hm => hs _ (List.mem_cons_of_mem _ hm)
    have h' : (if ready g x k then
        (core x op).bind fun q => process d g ops (send q (some x) ++ s)
      else (execute op (armed d g.marks g.keys g.memo x)).bind fun q =>
        process d g ops (send q none ++ s)) = some t := h
    if he : ready g x k = true then
      let ⟨u,hu,hr⟩ := Option.bind_eq_some_iff.mp ((if_pos he).symm.trans h')
      have hc := chosen v.maskOK hx he
      have st := step_clean v hc ha hu
      have lv := live_sent hl u (show ∀ y, some x = some y → clear g y = true from
        fun y e => Option.some.inj e ▸ hc)
      by simpa only [List.map_cons,Trees.run,st,Option.bind_some,List.map_append,fst_send]
        using process_ok v ops _ lv hb hr
    else
      let ⟨u,hu,hr⟩ := Option.bind_eq_some_iff.mp ((if_neg he).symm.trans h')
      have st := step_normal v ha hu
      have lv := live_sent hl u (show ∀ y, none = some y → clear g y = true from
        fun _ e => by contradiction)
      by simpa only [List.map_cons,Trees.run,st,Option.bind_some,List.map_append,fst_send]
        using process_ok v ops _ lv hb hr

theorem piece {a b : ℕ} {f : Fragment} {s t : List ℕ} {ops : List (Op ℕ)}
    (v : Valid d g) (hf : layout f a b ops = true) (hp : ops.all d.prices.good = true)
    (hs : run d g ops s = some t) : Piece d true f a b s t :=
  let ⟨hn,hg⟩ := Bool.and_eq_true_iff.mp hf
  have h : live g (send s none) := by simp [live,send]
  ⟨ops,Nat.eq_of_beq_eq_true hn,hg,by simpa only [fst_send] using process_ok v ops _ h hp hs⟩

end
end T17.GroupRun.Flow
#print axioms T17.GroupRun.Flow.piece
