import T17.MapWalkTurbo
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels T17.Screen5 Finset
namespace T17.Maps.Walk.KeyProbe
open Prune
set_option maxRecDepth 7000
set_option maxHeartbeats 800000

def salt (t x : ℕ) := Nat.add (Nat.mod t (Nat.pow 2 32)) (Nat.shiftLeft x 32)

def bind (t x : ℕ) (k : ℕ → α) :=
  frcN (salt t x) fun y => k (Nat.shiftRight y 32)

theorem unshift (t x : ℕ) : Nat.shiftRight (salt t x) 32 = x :=
  let k := (2:ℕ)^32
  let b := t % k
  have hk : 0 < k := Nat.two_pow_pos _
  have hb : b < k := Nat.mod_lt _ hk
  have hm := (Nat.add_mul_div_right b x hk).trans
    ((congrArg (· + x) (Nat.div_eq_of_lt hb)).trans (Nat.zero_add x))
  (Nat.shiftRight_eq_div_pow (salt t x) 32).trans
    ((congrArg (fun y => (b + y) / k) (Nat.shiftLeft_eq x 32)).trans hm)

theorem bind_eq (t x : ℕ) (k : ℕ → α) : bind t x k = k x :=
  (force_once (salt t x) (fun y => k (Nat.shiftRight y 32))).trans
    (congrArg k (unshift t x))

def free (_t x : ℕ) (k : ℕ → α) := k x
def force (_t x : ℕ) (k : ℕ → α) := frcN x k

def tag (M : ℕ) := Nat.xor (Nat.xor M (Nat.shiftRight M 64))
    (Nat.xor (Nat.shiftRight M 128) (Nat.xor (Nat.shiftRight M 192) (Nat.shiftRight M 256)))


abbrev Binder := ℕ → ℕ → (ℕ → Bool) → Bool

theorem bind_free : (bind : Binder) = free :=
  funext fun t => funext fun x => funext fun k => bind_eq t x k

theorem force_free : (force : Binder) = free :=
  funext fun _ => funext fun x => funext fun k => force_once x k

def usingPrice (p q : Binder) (S : State) (k t : ℕ) :=
  Price.checkDegree S.deg &&
  p t (Price.Lit.expandFast S.M) fun z => q t (Price.dots z) (Price.Lit.check k)

def usingImage (m : Binder) (P : Catalog) (M j code t : ℕ) :=
  m t (Image.seek P j) fun n =>
    Nat.blt 0 n && Nat.beq M (Image.fixed code (Image.scatter (Nat.sub n 1)))

def decideSide (p q m : Binder) (P : Catalog) (S : State) (w t : ℕ) :=
  let k := Nat.land w 3
  Direct.choose (Nat.blt k 3) (usingPrice p q S k t)
    (Direct.choose (Nat.beq (Nat.land w 7) 7) (cutPass S.M (readCut (Nat.shiftRight w 3)))
      (usingImage m P S.M (Nat.land (Nat.shiftRight w 3) 4194303) (Nat.shiftRight w 25) t))

def read (p q m : Binder) (index : State → ℕ → ℕ) (P : Catalog) (J : Journal) : Finish :=
  fun S t => frcN (Direct.scan J (Nat.sub t 1)) fun w =>
    pickN (decideSide p q m P S w (index S t)) (Nat.add t 1) 0

theorem read_eq (index : State → ℕ → ℕ) (P : Catalog) (J : Journal) :
    read force force free index P J = rate P J := rfl

def replay (p q m : Binder) (index : State → ℕ → ℕ) (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) :=
  !(Nat.beq (turboRun (read p q m index P J) k C (prior C) 1) 0)

theorem correct {p q m : Binder} {index : State → ℕ → ℕ}
    (hp : p = free) (hq : q = free) (hm : m = free)
    {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : replay p q m index P k C J = true) : LocalBy (keysOf P.packets) k C :=
  let h₁ := congrArg (fun f => replay f q m index P k C J) (hp.trans force_free.symm)
  let h₂ := congrArg (fun f => replay force f m index P k C J) (hq.trans force_free.symm)
  let h₃ := congrArg (fun f => replay force force f index P k C J) hm
  let h₄ := congrArg (fun fn => !(Nat.beq (turboRun fn k C (prior C) 1) 0)) (read_eq index P J)
  turboReplay_ok (J:=J) (P:=P) (k:=k) (C:=C)
    (h₄.symm.trans (h₃.symm.trans (h₂.symm.trans (h₁.symm.trans h))))

theorem NoForce.sound {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : replay free free free (fun _ t => t) P k C J = true) :
    LocalBy (keysOf P.packets) k C :=
  correct (p:=free) (q:=free) (m:=free) rfl rfl rfl h

theorem Salty.sound {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : replay bind bind free (fun _ t => t) P k C J = true) :
    LocalBy (keysOf P.packets) k C :=
  correct (p:=bind) (q:=bind) (m:=free) bind_free bind_free rfl h

theorem Image.sound {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : replay force force force (fun _ t => t) P k C J = true) :
    LocalBy (keysOf P.packets) k C :=
  correct (p:=force) (q:=force) (m:=force) force_free force_free force_free h

theorem Mixed.sound {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : replay bind bind bind (fun S _ => tag S.M) P k C J = true) :
    LocalBy (keysOf P.packets) k C :=
  correct (p:=bind) (q:=bind) (m:=bind) bind_free bind_free bind_free h

theorem Outer.sound {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : replay free force free (fun _ t => t) P k C J = true) :
    LocalBy (keysOf P.packets) k C :=
  correct (p:=free) (q:=force) (m:=free) rfl force_free rfl h

theorem Inner.sound {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : replay force free free (fun _ t => t) P k C J = true) :
    LocalBy (keysOf P.packets) k C :=
  correct (p:=force) (q:=free) (m:=free) force_free rfl rfl h
end T17.Maps.Walk.KeyProbe
#print axioms T17.Maps.Walk.KeyProbe.correct
