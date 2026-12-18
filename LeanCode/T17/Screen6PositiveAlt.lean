import T17.Screen6Positive

noncomputable section
namespace T17.Screen6.Pos
open CAP Fast Speed Screen5 Finset
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

theorem coords : ∀ i : Fin 136,
    coord PriceRoot.mask PriceRoot.word 0 (Nat.mul 2 i.val) = 0 ∧
    coord PriceRoot.mask PriceRoot.word 0 (Nat.add (Nat.mul 2 i.val) 1) = 32 := by
  decide +kernel

theorem pay_row {a b c d e : ℕ} (z h lo hi : ℕ) (hl : lo = 0) (hu : hi = 32)
    (ha : Range a) (hb : Range b) (hc : Range c) (hd : Range d) (he : Range e) :
    pay z a b c d e lo hi h = payment z a b c d e lo hi h :=
  (Fast.force z (fun x => amount x h)).trans
    ((amount_eq z h ha hb hc hd he).trans
      ((Offset.shifted_eq z a b c d e 0 32 h (by decide)).trans
        (congrArg₂ (fun u v => payment z a b c d e u v h) hl.symm hu.symm)))

theorem pair_gen (L : ℕ → Linear) (s h a b c d e i : ℕ) (hi : i < 136)
    (ha : good a = true) (hb : good b = true) (hc : good c = true)
    (hd : good d = true) (he : good e = true) :
    generic (runP pay L) s PriceRoot.mask PriceRoot.word 0 h a b c d e i =
      generic (runP payment L) s PriceRoot.mask PriceRoot.word 0 h a b c d e i :=
  let j := slot 9 address i
  let A := L (slot 4 s i) (slot 40 a j) (slot 40 b j)
    (slot 40 c j) (slot 40 d j) (slot 40 e j)
  let ⟨l,r⟩ := coords ⟨i,hi⟩
  (Speed.gen_eq pay L s PriceRoot.mask PriceRoot.word 0 h a b c d e i).trans
    ((pay_row A (slot 9 h i) _ _ l r (bounds ha hi) (bounds hb hi) (bounds hc hi)
      (bounds hd hi) (bounds he hi)).trans
      (Speed.gen_eq payment L s PriceRoot.mask PriceRoot.word 0 h a b c d e i).symm)

def price (s h : ℕ) := PriceRoot.cost s Nat.add (runP pay Sc5.adapted) 0 h

theorem price_eq (s h a b c d e : ℕ)
    (ha : good a = true) (hb : good b = true) (hc : good c = true)
    (hd : good d = true) (he : good e = true) :
    price s h a b c d e = PriceRoot.kernel s 0 h a b c d e :=
  let g := fun p => generic (runP p Sc5.adapted) s PriceRoot.mask PriceRoot.word 0 h a b c d e
  have hf (p : Pay) :
      PriceRoot.cost s Nat.add (runP p Sc5.adapted) 0 h a b c d e = addUp 136 (g p) :=
    PriceRoot.known s Nat.add (runP p Sc5.adapted) 0 h a b c d e
  (hf pay).trans ((addUp_eq _ (g pay)).trans
    ((sum_congr rfl fun i hi => pair_gen Sc5.adapted s h a b c d e i (mem_range.mp hi) ha hb hc hd he).trans
      ((addUp_eq _ (g payment)).symm.trans (hf payment).symm)))

def run (s h a b c d e : ℕ) :=
  good a && (good b && (good c && (good d && (good e &&
    frcN (price s h a b c d e) fun z =>
      totalOK z (s5 (diag a) (diag b) (diag c) (diag d) (diag e))))))

def passes (s h f : ℕ) :=
  frcN (G f 0) fun a =>
  frcN (G f 1) fun b =>
  frcN (G f 2) fun c =>
  frcN (G f 3) fun d =>
  frcN (G f 4) fun e => run s h a b c d e

theorem push (a b c d e : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    (frcN a fun x => frcN b fun y => frcN c fun z => frcN d fun u => frcN e fun v =>
      f x y z u v) = f a b c d e := rfl

theorem pass_eq (s h f : ℕ) (hp : passes s h f = true) :
    totalOK (PriceRoot.kernel s 0 h (G f 0) (G f 1) (G f 2) (G f 3) (G f 4)) (traceAll f) = true :=
  let hv := (push (G f 0) (G f 1) (G f 2) (G f 3) (G f 4) (run s h)).symm.trans hp
  let ⟨a,t⟩ := Bool.and_eq_true_iff.mp hv
  let ⟨b,t⟩ := Bool.and_eq_true_iff.mp t
  let ⟨c,t⟩ := Bool.and_eq_true_iff.mp t
  let ⟨d,t⟩ := Bool.and_eq_true_iff.mp t
  let ⟨e,t⟩ := Bool.and_eq_true_iff.mp t
  let v := price s h (G f 0) (G f 1) (G f 2) (G f 3) (G f 4)
  let g := fun n => totalOK n (traceAll f)
  (congrArg g (price_eq s h _ _ _ _ _ a b c d e).symm).trans
    ((Fast.force v g).symm.trans t)

end T17.Screen6.Pos
