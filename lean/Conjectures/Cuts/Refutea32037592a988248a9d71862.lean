import Conjectures.Bsd.ClosureShaAvInitialL2V1

open Filter Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.Growth Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvInitialL2V1
open Conjectures.Bsd.ShaAvInitialL2V1.SAM
open GermKit

/- The quantifier on Net in the exported statement is over ordinary functions.
   We first prove that internal permutations act transitively, with no
   assumption that the definition picks any particular representatives. -/
namespace ExternalNet

lemma unpack (I : Obj.{0}) (d : G D) (h : tok d = I.token) :
    payload (fromPayload I d h) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d,h⟩)

noncomputable def runD (f a : D.{0}) : D.{0} := by
  classical
  exact if e : f.type = Equiv.Perm a.type then ⟨a.type, (cast e f.val) a.val⟩ else a

lemma runD_mk {A : Type} (f : Equiv.Perm A) (x : A) :
    runD ⟨_,f⟩ ⟨_,x⟩ = ⟨_, f x⟩ := by simp [runD]

lemma runPay {j : Stage} {A : Sample → Type} (f : ∀ i, Equiv.Perm (A i)) (x : ∀ i, A i) :
    G.map₂ runD (pay j f) (pay j x) = pay j (fun i => f i (x i)) := by
  unfold pay
  rw [G.map₂_g]
  exact congrArg (g j) (funext fun i => runD_mk (f i) (x i))

lemma computes {I : Obj.{0}} (f : HPerm I) (x : I) :
    payload (hpermApply f x) = G.map₂ runD (payload f) (payload x) := by
  classical
  let s := tokStage I
  let A := tokRep I
  have hi : I.token = g s A := tok_eq I
  have hp : (HPerm I).token = g s (fun i => Equiv.Perm (A i)) := by
    rw [HPerm, HEquiv, obj₂, Obj.token_ofToken, hi]
    rfl
  let a := exists_pay ((tok_payload f).trans hp)
  let r := a.choose
  let b := exists_pay ((tok_payload x).trans (hi.trans (g_reidx r A).symm))
  let v := b.choose
  have hf := (pay_reidx v a.choose_spec.choose).trans a.choose_spec.choose_spec
  have hx := b.choose_spec.choose_spec
  unfold hpermApply
  dsimp only
  rw [unpack]
  refine Eq.trans (runPay (j := v.stage) (A := fun i => A (r (v i)))
    (fun i => a.choose_spec.choose (v i)) b.choose_spec.choose).symm ?_
  exact congrArg₂ (G.map₂ runD) hf hx

lemma common {I : Obj.{0}} {j : Stage} {A : Sample → Type} (h : I.token = g j A)
    (x y : I) : ∃ r : Reidx j, ∃ u v : ∀ i, A (r i),
      pay r.stage u = payload x ∧ pay r.stage v = payload y := by
  obtain ⟨p,u,hu⟩ := exists_pay ((tok_payload x).trans h)
  obtain ⟨q,v,hv⟩ := exists_pay ((tok_payload y).trans (h.trans (g_reidx p A).symm))
  exact ⟨p.comp q,fun i => u (q i),v,(pay_reidx q u).trans hu,hv⟩

lemma move {I : Obj.{0}} (x y : I) : ∃ f : HPerm I, hpermApply f x = y := by
  classical
  obtain ⟨j,A,ha⟩ := g_surj Type I.token
  obtain ⟨r,u,v,hu,hv⟩ := common ha.symm x y
  let f := fun i => Equiv.swap (u i) (v i)
  have ht : tok (pay r.stage f) = (HPerm I).token := by
    rw [HPerm, HEquiv, obj₂, Obj.token_ofToken, ← ha, ← g_reidx r A]
    rfl
  refine ⟨fromPayload _ _ ht, payload_inj ?_⟩
  rw [computes,unpack,← hu, ← hv,runPay (A := fun i => A (r i))]
  exact pay_eq.mpr (Eventually.of_forall fun i => Equiv.swap_apply_left _ _)

/- A finite tuple of elements of a hyperfinite type is coded by a hyperfinite
   tuple. The forward injection below only needs coordinate maps, never a
   global choice of representatives compatible with all points. -/
noncomputable def atD {k : ℕ} (l : Fin k) (A : Type) (d : D.{0}) : D.{0} := by
  classical
  exact if e : d.type = (Fin k → A) then ⟨A,(cast e d.val) l⟩ else d

lemma atPay {k : ℕ} {j : Stage} (l : Fin k) (A : Sample → Type)
    (u : ∀ i, Fin k → A i) :
    G.map₂ (atD l) (g j A) (pay j u) = pay j (fun i => u i l) := by
  unfold pay
  rw [G.map₂_g]
  exact congrArg (g j) (funext fun i => by simp [atD])

lemma code {j : Stage} {A : Sample → Type} {k : ℕ} {I J : Obj.{0}}
    (hi : I.token = g j (fun i => Fin k → A i)) (hj : J.token = g j A) :
    ∃ F : I → Fin k → J, Function.Injective F := by
  classical
  let z : I → Fin k → G D := fun x l => G.map₂ (atD l) J.token (payload x)
  have hz (x : I) (l : Fin k) : tok (z x l) = J.token := by
    obtain ⟨r,u,hu⟩ := exists_pay ((tok_payload x).trans hi)
    unfold z
    rw [hj,← g_reidx r A,← hu, atPay,tok_pay]
  let F : I → Fin k → J := fun x l => fromPayload J _ (hz x l)
  refine ⟨F,?_⟩
  intro x y e
  obtain ⟨r,u,v,hu,hv⟩ := common hi x y
  have eq (l : Fin k) : ∀ᶠ i in base r.stage, u i l = v i l := by
    have f := congrArg payload (congrFun e l)
    unfold F at f
    rw [unpack,unpack] at f
    unfold z at f
    rw [hj,← g_reidx r A,← hu,← hv,atPay,atPay] at f
    exact pay_eq.mp f
  apply payload_inj
  rw [← hu, ← hv]
  exact pay_eq.mpr ((eventually_all.mpr eq).mono fun _ h => funext h)

open Cardinal in
lemma seeds {I J : Type} [Infinite J] {k : ℕ} (hk : 1 ≤ k)
    {F : I → Fin k → J} (hf : Function.Injective F) :
    Nonempty ((I × I) ↪ J) := by
  have hh : ℵ₀ ≤ #J := aleph0_le_mk J
  have h : #I ≤ #J := by
    apply (mk_le_of_injective hf).trans
    rw [mk_arrow,lift_id,lift_id,mk_fin,power_natCast,power_nat_eq hh hk]
  apply (Cardinal.le_def _ _).mp
  rw [mk_prod,lift_id]
  exact (mul_le_mul' h h).trans (Cardinal.mul_eq_self hh).le

lemma connect {I J : Obj.{0}} [Nonempty I] (a : (I × I) ↪ J) :
    ∃ p : Net I J, ∀ x y : I, ∃ z : J, hpermApply (p z) x = y := by
  classical
  choose f hf using fun q : I × I => move q.1 q.2
  refine ⟨fun z => f (Function.invFun a z), fun x y => ⟨a (x,y), ?_⟩⟩
  change hpermApply (f (Function.invFun a (a (x,y)))) x = y
  rw [Function.leftInverse_invFun a.injective (x,y)]
  exact hf (x,y)

lemma expands {S : Scale} {k : HX.Sig S} {C : HX S k} (d : S.R) (V : C.Obj)
    {I J : Obj.{0}} [Nonempty I] (p : Net I J)
    (hp : ∀ x y : I, ∃ z : J, hpermApply (p z) x = y) : Expands d V p := by
  intro F _ e he
  have far : varianceBound F e := by
    intro x y
    obtain ⟨z,hz⟩ := hp x y
    have b := he z x
    rw [hz] at b
    exact b
  obtain ⟨x⟩ := (inferInstance : Nonempty I)
  have h0 := (sq_nonneg _).trans (far x x)
  refine ⟨e,far,?_⟩
  unfold AlmostLE Much
  rw [max_eq_right (by linarith only [h0] : e - 100 * e ≤ 0)]
  rintro ⟨n,hn⟩
  exact (not_le_of_gt zero_lt_one) (by simpa using hn)

/- Size estimates are on ordinary representatives. In particular a clock
   supplies an infinite seed length, and its room assumption bounds both
   internal cardinalities by the horizon. -/
lemma germPow {j : Stage} (x : Sample → ℕ) (n : ℕ) :
    germ j x ^ n = germ j (fun i => x i ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact (germ_const j 1).symm
  | succ n ih =>
    simp only [pow_succ, ih]
    exact hyMap₂_germ (· * ·) j _ _

lemma unbounded {j : Stage} {s : Sample → ℕ}
    (hg : Much 1 1 (hnatToReal (germ j s))) (n : ℕ) : ∀ᶠ i in base j, n < s i := by
  let x := hnatToReal (germ j s)
  have nn : (0:HR) ≤ x := by
    unfold x hnatToReal
    rw [hyMap_germ,show (0:HR) = germ j (fun _ => (0:ℝ)) from (germ_const j 0).symm]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  have gt : (n:HR) < x := by
    by_contra! h
    apply hg
    refine ⟨n, ?_⟩
    change |x| ≤ max 2 |(1:HR)| ^ n * |(1:HR)|
    rw [abs_of_nonneg nn, abs_one, mul_one, max_eq_left (by norm_num)]
    exact h.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
  have castn : (n:HR) = germ j (fun _ => (n:ℝ)) := (germ_const j (n:ℝ)).symm
  unfold x hnatToReal at gt
  rw [castn,hyMap_germ] at gt
  exact ((hyPred₂_iff (· < ·)).mp gt).mono fun i h => by exact_mod_cast h

lemma lenbound {s : ℕ} (hs : 1024 ≤ s) : 2 ^ 40 * s ≤ 2 ^ s := by
  have hs' : 64 ≤ s := by omega
  clear hs
  induction s, hs' using Nat.le_induction with
  | base => norm_num
  | succ n hn h =>
    rw [Nat.mul_succ, pow_succ]
    have : 2 ^ 40 ≤ (2:ℕ) ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    omega

lemma sizeBounds {S : Scale} (c : Clock S) {j : Stage} (s l : Sample → ℕ)
    (hs : germ j s = c.g) (hl : germ j l = c.L) :
    (2:HN) ^ 50 ≤ germ j (fun i => 2 ^ 40 * s i) ∧
    germ j (fun i => 2 ^ 40 * s i) ≤ c.q ∧
    (2:HN) ^ 40 * c.g = germ j (fun i => 2 ^ 40 * s i) ∧
    c.g ≤ germ j (fun i => 2 ^ 40 * s i) := by
  have hg := c.g_inf
  have hsl := c.g_le
  rw [← hs] at hg
  rw [← hs,← hl] at hsl
  have h2 : (2:HN) = germ j (fun _ => (2:ℕ)) := (germ_const j 2).symm
  have hx := unbounded hg 1024
  refine ⟨?_,?_,?_,?_⟩
  · rw [h2,germPow]
    exact (hyPred₂_iff (· ≤ ·)).mpr (hx.mono fun i hi => by dsimp; omega)
  · rw [Clock.q,← hl,Scale.htwoPow,hyMap_germ]
    apply (hyPred₂_iff (· ≤ ·)).mpr
    filter_upwards [hx,(hyPred₂_iff (· ≤ ·)).mp hsl] with i hi he
    exact (lenbound hi.le).trans (Nat.pow_le_pow_right (by decide) he)
  · rw [h2,germPow,← hs]
    exact hyMap₂_germ (· * ·) j _ _
  · rw [← hs]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun i => by dsimp; omega)

lemma twoMono {x y : HN} (h : x ≤ y) : Scale.htwoPow x ≤ Scale.htwoPow y := by
  obtain ⟨j,u,v,hu,hv⟩ := hy_pair_germ x y
  rw [← hu,← hv] at h ⊢
  rw [Scale.htwoPow,Scale.htwoPow,hyMap_germ,hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h).mono fun _ hi =>
    Nat.pow_le_pow_right (by decide) hi)

lemma castLE {x y : HN} (h : x ≤ y) : 0 ≤ hnatToReal x ∧ hnatToReal x ≤ hnatToReal y := by
  obtain ⟨j,u,v,hu,hv⟩ := hy_pair_germ x y
  rw [← hu,← hv] at h ⊢
  simp only [hnatToReal,hyMap_germ]
  constructor
  · rw [show (0:HR) = germ j (fun _ => (0:ℝ)) from (germ_const j 0).symm]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  · exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h).mono fun _ hi =>
      Nat.cast_le.mpr hi)

lemma usable {S : Scale} (c : Clock S) {j : Stage} {A : Sample → Type}
    [∀ i, Finite (A i)] {I : Obj.{0}} (e : I.token = g j A) {u : HN}
    (hu : u ≤ c.q) (hi : hcard I = Scale.htwoPow u) : Testable I := by
  refine ⟨⟨?_⟩,?_⟩
  · unfold IsHFinite
    rw [e,G.map_g]
    change (↑((fun i => Finite (A i)) ∘ trim j) : Germ full Prop) =
      ↑((fun _ => True) ∘ trim Stage.first)
    rw [Germ.coe_eq]
    exact Eventually.of_forall (fun w => propext (iff_true_intro (inferInstance : Finite (A (trim j w)))))
  · have q10 : c.q ≤ c.q ^ 10 := by
      obtain ⟨r,t,ht⟩ := hy_single_germ c.q
      rw [← ht,germPow]
      exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ =>
        Nat.le_self_pow (by decide) _)
    obtain ⟨lo,up⟩ := castLE ((twoMono (hu.trans q10)).trans c.room)
    rw [hi]
    refine ⟨1,?_⟩
    rw [pow_one,abs_one,mul_one,abs_of_nonneg lo]
    exact up.trans ((le_abs_self _).trans (le_max_right _ _))

abbrev Alphabet (n : ℕ) := Fin (2 ^ n)

lemma many {j : Stage} {s : Sample → ℕ} {J : Obj.{0}}
    (hj : J.token = g j (fun i => Alphabet (s i)))
    (hg : Much 1 1 (hnatToReal (germ j s))) : Infinite J := by
  let v (n : ℕ) (i : Sample) : Alphabet (s i) :=
    ⟨n % (2 ^ s i),Nat.mod_lt _ (by positivity)⟩
  have ty (n : ℕ) : tok (pay j (v n)) = J.token := (tok_pay j _).trans hj.symm
  apply Infinite.of_injective (fun n => fromPayload J _ (ty n))
  intro m n e
  have h := congrArg payload e
  rw [unpack,unpack,pay_eq] at h
  obtain ⟨i,eq,b⟩ := (h.and (unbounded hg (max m n))).exists
  have large : max m n < 2 ^ s i := b.trans Nat.lt_two_pow_self
  have key := congrArg Fin.val eq
  change m % (2 ^ s i) = n % (2 ^ s i) at key
  rwa [Nat.mod_eq_of_lt ((le_max_left m n).trans_lt large),
    Nat.mod_eq_of_lt ((le_max_right m n).trans_lt large)] at key

lemma tupleSize {j : Stage} (s : Sample → ℕ) (k : ℕ) {I : Obj.{0}}
    (hi : I.token = g j (fun i => Fin k → Alphabet (s i))) :
    hcard I = Scale.htwoPow (germ j (fun i => k * s i)) := by
  unfold hcard Scale.htwoPow
  rw [hi,G.map_g,hyMap_germ]
  apply germ_eq.mpr
  apply Eventually.of_forall
  intro i
  change Nat.card (Fin k → Fin (2 ^ s i)) = 2 ^ (k * s i)
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin, mul_comm k, pow_mul]

lemma alphabetSize {j : Stage} (s : Sample → ℕ) {J : Obj.{0}}
    (hj : J.token = g j (fun i => Alphabet (s i))) :
    hcard J = Scale.htwoPow (germ j s) := by
  unfold hcard Scale.htwoPow
  rw [hj,G.map_g,hyMap_germ]
  apply germ_eq.mpr
  exact Eventually.of_forall (fun i => Nat.card_fin (2 ^ s i))

lemma port {S : Scale} {k : HX.Sig S} {C : HX S k} (c : Clock S) (V : C.Obj) :
    Port c V := by
  classical
  obtain ⟨j,s,l,hs,hl⟩ := hy_pair_germ c.g c.L
  let b : ℕ := 2 ^ 40
  let J := Obj.ofToken (g j (fun i => Alphabet (s i)))
  let I := Obj.ofToken (g j (fun i => Fin b → Alphabet (s i)))
  have hj : J.token = g j (fun i => Alphabet (s i)) := Obj.token_ofToken _
  have hi : I.token = g j (fun i => Fin b → Alphabet (s i)) := Obj.token_ofToken _
  have hg := c.g_inf
  rw [← hs] at hg
  letI : Infinite J := many hj hg
  have nz : ∀ i, Alphabet (s i) := fun _ => ⟨0,by positivity⟩
  let u : ∀ i, Fin b → Alphabet (s i) := fun i _ => nz i
  letI : Nonempty I := ⟨fromPayload I _ ((tok_pay j u).trans hi.symm)⟩
  have szI := tupleSize s b hi
  have szJ := alphabetSize s hj
  rw [hs] at szJ
  obtain ⟨lb,ub,hb,hgq⟩ := sizeBounds c s l hs hl
  have ti := usable c hi ub szI
  have tj := usable c hj (hgq.trans ub) szJ
  obtain ⟨F,hF⟩ := code hi hj
  obtain ⟨a⟩ := seeds (by decide : 1 ≤ b) hF
  obtain ⟨p,hp⟩ := connect a
  exact ⟨I,J,ti,tj,inferInstance,inferInstance,_,c.g,lb,ub,hb.le,szI,szJ,p,
    expands _ V p hp⟩

end ExternalNet

open Filter Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.Growth Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvInitialL2V1

/- Represent each bounded lattice by its principal ideals. For this exported
   HX signature it suffices to use the identity and the zero map as arrows.
   The only product requirement on zones is the displayed pullback formula. -/
namespace OrderRealization

structure Family (D : Scale) where
  W : Type 1
  w : W
  Z : W → Type 1
  low : ∀ a, Z a
  high : ∀ a, Z a
  below : ∀ {a}, Z a → Z a → Prop
  meet : ∀ {a}, Z a → Z a → Z a
  join : ∀ {a}, Z a → Z a → Z a
  wt : ∀ {a}, Z a → D.R
  self : ∀ {a} (u : Z a), below u u
  trans : ∀ {a} {u v z : Z a}, below u v → below v z → below u z
  antisym : ∀ {a} {u v : Z a}, below u v → below v u → u = v
  least : ∀ {a} (u : Z a), below (low a) u
  greatest : ∀ {a} (u : Z a), below u (high a)
  ml : ∀ {a} (u v : Z a), below (meet u v) u
  mr : ∀ {a} (u v : Z a), below (meet u v) v
  m : ∀ {a} {z u v : Z a}, below z u → below z v → below z (meet u v)
  jl : ∀ {a} (u v : Z a), below u (join u v)
  jr : ∀ {a} (u v : Z a), below v (join u v)
  j : ∀ {a} {u v z : Z a}, below u z → below v z → below (join u v) z
  zero : ∀ a, wt (low a) = 0
  mono : ∀ {a} {u v : Z a}, below u v → wt u ≤ wt v

namespace Family
variable {D : Scale} (F : Family D)

abbrev Arrow {W : Type 1} (a b : W) : Type := Option (PLift (a = b))

def compose {W : Type 1} {a b c : W} (g : Arrow b c) (f : Arrow a b) : Arrow a c :=
  match g, f with
  | some ⟨p⟩, some ⟨q⟩ => some ⟨q.trans p⟩
  | _, _ => none

def knobs : HX.Knobs where
  Wire := F.W
  Arr := Arrow
  ar _ := True
  prodCore a _ := a
  idCore _ := some ⟨rfl⟩
  compCore := compose
  pairCore _ _ := none
  fstCore _ _ := none
  sndCore _ _ := none
  inlCore _ _ := none
  inrCore _ _ := none
  piCore _ := F.w
  evalCore _ _ := none
  zeroArr _ _ := none
  addArr _ _ := none
  negArr _ := none

def sig : HX.Sig D := ⟨F.knobs,fun _ _ => trivial⟩

def send {a b : F.W} (f : Arrow a b) (x : F.Z a) : F.Z b :=
  match f with
  | none => F.low b
  | some ⟨e⟩ => e ▸ x

def cut {a b : F.W} (x : F.Z a) (f : Arrow a b) : F.Z a :=
  match f with
  | none => x
  | some _ => F.low a

lemma send_low {a b : F.W} (f : Arrow a b) : F.send f (F.low a) = F.low b := by
  rcases f with _ | ⟨⟨rfl⟩⟩ <;> rfl

lemma send_comp {a b c : F.W} (g : Arrow b c) (f : Arrow a b) (x : F.Z a) :
    F.send (compose g f) x = F.send g (F.send f x) := by
  rcases g with _ | ⟨⟨rfl⟩⟩ <;> rcases f with _ | ⟨⟨rfl⟩⟩ <;> rfl

lemma bottom {a : F.W} (x : F.Z a) : F.below x (F.low a) ↔ x = F.low a :=
  ⟨fun h => F.antisym h (F.least x),fun e => e ▸ F.self x⟩

lemma image {a b : F.W} (u : F.Z a) (f : Arrow a b) (y : F.Z b) :
    F.below y (F.send f u) ↔ ∃ x, F.below x u ∧ F.send f x = y := by
  rcases f with _ | ⟨⟨rfl⟩⟩
  · constructor
    · intro h
      exact ⟨F.low a,F.least u,((F.bottom y).mp h).symm⟩
    · rintro ⟨x,_,rfl⟩
      exact F.self _
  · exact ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩

lemma kernel {a b : F.W} (u : F.Z a) (f : Arrow a b) (x : F.Z a) :
    F.below x (F.cut u f) ↔ F.below x u ∧ F.send f x = F.low b := by
  rcases f with _ | ⟨⟨rfl⟩⟩
  · exact ⟨fun h => ⟨h,rfl⟩,And.left⟩
  · exact ⟨fun h => ⟨F.trans h (F.least u),(F.bottom x).mp h⟩,
      fun h => (F.bottom x).mpr h.2⟩

lemma rank {a b : F.W} (u : F.Z a) (f : Arrow a b) :
    F.wt (F.cut u f) + F.wt (F.send f u) = F.wt u := by
  rcases f with _ | ⟨⟨rfl⟩⟩
  · change F.wt u + F.wt (F.low b) = F.wt u
    rw [F.zero]
    exact congrArg Scale.R.mk (add_zero (F.wt u).val)
  · change F.wt (F.low a) + F.wt u = F.wt u
    rw [F.zero]
    exact congrArg Scale.R.mk (zero_add (F.wt u).val)

def space : HX D F.sig where
  Pin _ := F.Z
  zeroPin _ := F.low
  addPin _ _ := F.low _
  negPin _ := F.low _
  Zone := F.Z
  repr _ u := {x | F.below x u}
  length := F.wt
  act := F.send
  act_add f _ _ := F.send_low f
  act_id _ := rfl
  act_comp g f x := F.send_comp g f x
  act_add_map _ _ _ := rfl
  repr_add_mem u _ _ _ _ _ := F.least u
  botZone := F.low
  topZone := F.high
  infZone := F.meet
  supZone := F.join
  imageZone u f := F.send f u
  cutZone := F.cut
  prodZone _ _ := F.high _
  piZone _ _ _ := F.high F.w
  repr_inf_left u v := fun _ h => F.trans h (F.ml u v)
  repr_inf_right u v := fun _ h => F.trans h (F.mr u v)
  subset_repr_inf _ _ _ hu hv := fun _ h => F.m (hu h) (hv h)
  repr_sup_left u v := fun _ h => F.trans h (F.jl u v)
  repr_sup_right u v := fun _ h => F.trans h (F.jr u v)
  repr_sup_le u v _ hu hv := fun _ h => F.trans h (F.j (hu (F.self u)) (hv (F.self v)))
  repr_bot _ _ := Set.ext (fun x => F.bottom x)
  repr_image u f _ y := F.image u f y
  repr_cut u f _ x := F.kernel u f x
  repr_prod u v _ z := ⟨fun _ => ⟨F.least u,F.least v⟩,fun _ => F.greatest z⟩
  length_bot := F.zero
  length_mono u _ h := F.mono (h (F.self u))
  rank_length := F.rank
  ext u v e := F.antisym (Set.ext_iff.mp e u |>.mp (F.self u))
    (Set.ext_iff.mp e v |>.mpr (F.self v))
end Family

open GermKit
noncomputable def unitWire (D : Scale) : HX.Little.Wire D := by
  let I := Obj.ofToken (gc Type Unit)
  have e : I.token = gc Type Unit := Obj.token_ofToken _
  refine ⟨I,⟨⟨?_⟩,?_⟩⟩
  · unfold IsHFinite
    rw [e,gc,G.map_g]
    exact congrArg Subtype.val (geq.mpr (Eventually.of_forall
      (fun _ => propext (iff_true_intro (inferInstance : Finite Unit)))))
  · have hi : hcard I = std (1:ℕ) := by
      unfold hcard
      rw [e,gc,G.map_g]
      apply Eq.trans _ (germ_const Stage.first 1)
      exact germ_eq.mpr (Eventually.of_forall fun _ => by simp)
    rw [hi,hnatToReal,hyMap_std,Nat.cast_one]
    refine ⟨0,?_⟩
    change |(1:HR)| ≤ _
    simp

section
variable {D S : Scale} {k : HX.Sig S} {C : HX S k} {h : Scale.leScale D S}
  {X : C.Obj} (p : HX.Plate C h X)

lemma antisymmetric {Y : C.Obj} {u v : Y.Sub}
    (h1 : HX.Obj.Sub.leSub u v) (h2 : HX.Obj.Sub.leSub v u) : u = v := by
  obtain ⟨a,ha,ha'⟩ := u
  obtain ⟨b,hb,hb'⟩ := v
  have e := C.ext a b (Set.Subset.antisymm h1 h2)
  cases e
  rfl

abbrev TightZone (a : HX.Little.Wire D) := {u : (p.onObj a).Sub // p.Tight u}

noncomputable def family : Family D where
  W := HX.Little.Wire D
  w := unitWire D
  Z := TightZone p
  low a := ⟨_,p.tight_bot a⟩
  high a := ⟨_,p.tight_top a⟩
  below u v := HX.Obj.Sub.leSub u.val v.val
  meet u v := ⟨_,p.tight_inf u.property v.property⟩
  join u v := ⟨_,p.tight_sup u.property v.property⟩
  wt u := p.length u.val
  self _ := fun _ h => h
  trans h1 h2 := fun _ h => h2 (h1 h)
  antisym h1 h2 := Subtype.ext (antisymmetric h1 h2)
  least u := u.val.lo
  greatest u := u.val.hi
  ml u v := C.repr_inf_left u.val.zone v.val.zone
  mr u v := C.repr_inf_right u.val.zone v.val.zone
  m := fun {_ z u v} => C.subset_repr_inf z.val.zone u.val.zone v.val.zone
  jl u v := C.repr_sup_left u.val.zone v.val.zone
  jr u v := C.repr_sup_right u.val.zone v.val.zone
  j := fun {_ u v z} => C.repr_sup_le u.val.zone v.val.zone z.val.zone
  zero := p.length_bot
  mono := fun {_ u v} => p.length_mono u.property v.property

noncomputable def realize {a : HX.Little.Wire D} (u : (p.onObj a).Sub) : TightZone p a := by
  classical
  exact if t : p.Tight u then ⟨u,t⟩ else ⟨_,p.tight_bot a⟩

lemma on_tight {a : HX.Little.Wire D} {u : (p.onObj a).Sub} (t : p.Tight u) :
    realize p u = ⟨u,t⟩ := by simp [realize,t]

noncomputable def strict : p.Strict where
  sigD := (family p).sig
  K := (family p).space
  wireMap a := a
  pass := realize p
  dim_pass := by
    intro a u hu
    rw [on_tight p hu]
    rfl
  pass_inf := by
    intro a u v hu hv
    rw [on_tight p (p.tight_inf hu hv),on_tight p hu,on_tight p hv]
    rfl
  onto := by
    intro B a V
    change ∀ i, TightZone p (a i) at V
    exact ⟨fun i => (V i).val,fun i => (V i).property,fun i => on_tight p (V i).property⟩
end

lemma all_plates : HX.PlateTheorem := fun p => ⟨strict p⟩

/- Finally witness that there is an input and a mill. The pool predicate
   has no consistency field in this signature. -/
def single (D : Scale) : Family D where
  W := PUnit
  w := PUnit.unit
  Z _ := PUnit
  low _ := PUnit.unit
  high _ := PUnit.unit
  below _ _ := True
  meet _ _ := PUnit.unit
  join _ _ := PUnit.unit
  wt _ := 0
  self _ := trivial
  trans _ _ := trivial
  antisym _ _ := Subsingleton.elim _ _
  least _ := trivial
  greatest _ := trivial
  ml _ _ := trivial
  mr _ _ := trivial
  m _ _ := trivial
  jl _ _ := trivial
  jr _ _ := trivial
  j _ _ := trivial
  zero _ := rfl
  mono _ := by
    change AlmostLE D.v 0 0
    unfold AlmostLE Much
    rintro ⟨n,hn⟩
    exact (not_le_of_gt zero_lt_one) (by simpa using hn)

lemma no_prediction : ¬ Flux.Theorem := by
  intro hall
  let F := single botScale
  let z : FQ.Input := ⟨botScale,F.sig,F.space⟩
  let Z : F.space.Obj := ⟨F.w,F.low F.w,F.low F.w,fun _ h => h⟩
  let m : FQ.Mill z := ⟨F.space,Z⟩
  let r : FQ.Pool z := ⟨0,fun _ => False⟩
  exact hall.1 m r

end OrderRealization

theorem Conjectures.Cuts.Refutea32037592a988248a9d71862 : ¬ (Conjectures.Bsd.ShaAvInitialL2V1.BlockFluxTheorem) := by
  intro reduction
  have solver : Conjectures.Bsd.ShaAvInitialL2V1.Flux.Solver := by
    intro S H sig sig' C E O P blocked _
    obtain ⟨_,c,_,_,no⟩ := blocked
    exact (no (ExternalNet.port c O)).elim
  exact OrderRealization.no_prediction (reduction OrderRealization.all_plates solver)
