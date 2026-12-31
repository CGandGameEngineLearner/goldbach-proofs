import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P03Matrices
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace ArenaTransport.Picture
open Filter OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2
variable {I K : Type} [Field K] {d : Scripts K} {c : Frame d I}
variable {M N : d.Lo} {y : RG I} {B C : d.Hi}

def zero (c : Frame d I) : Picture c 0 :=
  ⟨fun _ => 0, L.MV.zero c.hs⟩

def one (c : Frame d I) : Picture c 1 :=
  ⟨fun _ => 1, L.MV.one c.hs⟩

def gate (c : Frame d I) (g : Gate) : Picture c (Op.gate g) :=
  ⟨fun _ => Matrix.diagonal fun _ => MonoidAlgebra.single g 1, L.MV.gate c.hs g⟩

def scalar {a : LH K} {v : I → K} (c : Frame d I) (ha : L.Scalar c.x a v) :
    Picture c (Op.scalar a) :=
  ⟨fun i => Matrix.diagonal fun _ => MonoidAlgebra.single 1 (v i), L.MV.scalar c.hs ha⟩

def inv (p : Picture c M) : Picture c (Ring.inverse M) :=
  ⟨fun i => Ring.inverse (p.v i), L.MV.inverse c.hs p.val⟩

def mul (p : Picture c M) (q : Picture c N) : Picture c (M * N) :=
  ⟨fun i => p.v i * q.v i, L.MV.mul c.hs p.val q.val⟩

def add (p : Picture c M) (q : Picture c N) : Picture c (M + N) :=
  ⟨fun i => p.v i + q.v i, L.MV.add c.hs p.val q.val⟩

def sub (p : Picture c M) (q : Picture c N) : Picture c (M - N) :=
  ⟨fun i => p.v i - q.v i, L.MV.sub c.hs p.val q.val⟩

variable {p : Picture c M} {q : Picture c N}

theorem Shows.zero (hy : c.Fits y) : (zero c).Shows y 0 := by
  apply (R.MV.zero hy.hs).change
  exact .of_forall fun i => (changeGate.zero d.e).symm

theorem Shows.one (hy : c.Fits y) : (one c).Shows y 1 := by
  apply (R.MV.one hy.hs).change
  exact .of_forall fun i => (changeGate.one d.e).symm

theorem Shows.gate (hy : c.Fits y) (g : Gate) :
    (gate c g).Shows y (RFS.Op.gate (d.e g)) := by
  apply (R.MV.gate hy.hs (d.e g)).change
  exact .of_forall fun i =>
    (changeGate.control d.e (fun _ : c.Index i => g) (fun _ => (1 : K))).symm

theorem Shows.scalar {a : LH K} {v : I → K} {b : RH K} (hy : c.Fits y)
    (ha : L.Scalar c.x a v) (hb : R.Scalar y b v) :
    (scalar c ha).Shows y (RFS.Op.scalar b) := by
  apply (R.MV.scalar hy.hs hb).change
  exact .of_forall fun i => (changeGate.scalar d.e (v i)).symm

theorem Shows.inv (h : p.Shows y B) (hy : c.Fits y) :
    p.inv.Shows y (Ring.inverse B) := by
  apply (R.MV.inverse hy.hs h).change
  exact .of_forall fun i => (changeGate.inverse d.e (p.v i)).symm

theorem Shows.mul (h : p.Shows y B) (k : q.Shows y C) (hy : c.Fits y) :
    (p.mul q).Shows y (B * C) := by
  apply (R.MV.mul hy.hs h k).change
  exact .of_forall fun i => (changeGate.mul d.e (p.v i) (q.v i)).symm

theorem Shows.add (h : p.Shows y B) (k : q.Shows y C) (hy : c.Fits y) :
    (p.add q).Shows y (B + C) := by
  apply (R.MV.add hy.hs h k).change
  exact .of_forall fun i => (changeGate.add d.e (p.v i) (q.v i)).symm

theorem Shows.sub (h : p.Shows y B) (k : q.Shows y C) (hy : c.Fits y) :
    (p.sub q).Shows y (B - C) := by
  apply (R.MV.sub hy.hs h k).change
  exact .of_forall fun i => (changeGate.sub d.e (p.v i) (q.v i)).symm

theorem eq (p : Picture c M) (q : Picture c N) (e : M = N) :
    c.Sends (fun y => ∀ B C, p.Shows y B → q.Shows y C → B = C) := by
  subst N
  have h := (p.val.eq q.val).mp rfl
  exact Frame.Sends.of_push ((Push.test h).mono fun _ a _ _ u v =>
    (R.Val.eq u v).mpr (a.mono fun _ z => congrArg (changeGate d.e) z))

theorem unit (p : Picture c M) (u : IsUnit M) : p.Sends IsUnit := by
  have h := (L.MV.unit c.hs p.val).mp u
  apply (Push.test h).mono
  intro y a hy B b
  exact (R.MV.unit hy.hs b).mpr (a.mono fun _ z => changeGate.unit d.e z)

theorem Sends.mono {P Q : d.Hi → Prop} (h : p.Sends P)
    (f : ∀ B, P B → Q B) : p.Sends Q :=
  Frame.Sends.mono h fun _ _ h B r => f B (h B r)

theorem Sends.both {P Q : d.Hi → Prop} (h : p.Sends P) (k : p.Sends Q) :
    p.Sends fun B => P B ∧ Q B :=
  (Frame.Sends.both h k).mono fun _ _ a B r => ⟨a.1 B r, a.2 B r⟩

theorem Sends.inv {P : d.Hi → Prop} (h : p.inv.Sends P) :
    p.Sends (fun B => P (Ring.inverse B)) :=
  Frame.Sends.mono h fun _ hy a _ r => a _ (r.inv hy)

end ArenaTransport.Picture

end

/-!
Integrality and matrix support are single tests. Normalized rank and cost
are transferred by preserving their standard parts.
-/
noncomputable section
namespace ArenaTransport.Picture
open Filter OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1 (FinEmb)

variable {I K : Type} [Field K] {d : Scripts K} {c : Frame d I}
variable {M : d.Lo} (p : Picture c M)

theorem integral (h : Op.Integral M) : p.Sends RFS.Op.Integral := by
  apply (Push.test ((L.MV.integral c.hs p.val).mp h)).mono
  intro y a hy B b
  refine (R.MV.integral hy.hs b).mpr (a.mono fun i h r s g => ?_)
  rw [changeGate.coeff]
  exact h r s (d.e.symm g)

theorem integralAt {q : Nat.Primes} (w : FinEmb K q) (h : Op.IntegralAt w M) :
    p.Sends (RFS.Op.IntegralAt w) := by
  apply (Push.test ((L.MV.integralAt w c.hs p.val).mp h)).mono
  intro y a hy B b
  refine (R.MV.integralAt w hy.hs b).mpr (a.mono fun i h r s g => ?_)
  rw [changeGate.coeff]
  exact h r s (d.e.symm g)

theorem supported {A : Set Gate} {U : Set RFS.Gate} (h : Op.Supported M A)
    (k : ∀ g ∈ A, d.e g ∈ U) : p.Sends (fun B => RFS.Op.Supported B U) := by
  apply (Push.test ((L.MV.supported A c.hs p.val).mp h)).mono
  intro y a hy B b
  refine (R.MV.supported U hy.hs b).mpr (a.mono fun i z r s g e => ?_)
  rw [changeGate.coeff] at e
  simpa only [MulEquiv.apply_symm_apply] using k _ (z r s (d.e.symm g) e)

theorem finiteSupport (h : Op.FiniteSupport M) : p.Sends RFS.Op.FiniteSupport := by
  obtain ⟨t,ht,v⟩ := h
  apply (p.supported (U := d.e '' t) v (fun _ hg => Set.mem_image_of_mem _ hg)).mono
  exact fun _ b => ⟨_,ht.image _,b⟩

theorem pure (h : Op.Pure M) : p.Sends RFS.Op.Pure := by
  apply p.supported (A := {1}) (U := {1}) h
  rintro _ (rfl : _ = (1 : Gate))
  exact d.e.map_one

theorem localAt {q : Nat.Primes} (w : FinEmb K q) (h : Op.Local w M) :
    p.Sends (RFS.Op.Local w) :=
  ((p.finiteSupport h.supp).both (p.integralAt w h.integral)).mono fun _ z => ⟨z.1,z.2⟩

theorem rank : p.Sends (fun B => RFS.Op.rank B = Op.rank M) := by
  have hm := (L.MV.rawRank c.hs p.val).nreal.div c.hs.card.nreal
  apply (Push.st_eq hm (Conjectures.Bsd.ShaAvJetsComplete.OpAlg.rank_hasSt M)).mono
  intro y a hy B b
  have r := R.MV.rawRank hy.hs b
  simp only [changeGate.rank] at r
  exact a _ (r.nreal.div hy.hs.card.nreal)

variable [NumberField K]

theorem bound (h : Growth.Grow 2 (Op.logHouse M) (NSA.hnatToReal d.n)) :
    p.Sends (fun B => RankCircuits.Growth.Grow 2 (RFS.Op.logHouse B)
      (RankCircuits.NSA.hnatCast (α := ℝ) d.r)) := by
  apply (Push.grow (L.MV.house c.hs p.val) c.hn.nreal h).mono
  intro y a hy B b
  have r := R.MV.house hy.hs b
  simp only [changeGate.house_eq] at r
  exact a _ _ r hy.hn.nreal

theorem good (h : Op.Good d.n M) : p.Sends (RFS.Op.Good d.r) :=
  (((p.finiteSupport h.supp).both (p.integral h.integral)).both (p.bound h.bound)).mono
    fun _ u => ⟨u.1.1,u.1.2,u.2⟩

theorem cost (h : Op.Good d.n M) :
    p.Sends (fun B => RFS.Op.cost d.r B = Op.cost d.n M) := by
  have hm := (L.MV.house c.hs p.val).div c.hn.nreal
  apply (Push.st_eq hm (Conjectures.Bsd.ShaAvJetsComplete.OpAlg.Good.hasSt h)).mono
  intro y a hy B b
  have r := R.MV.house hy.hs b
  simp only [changeGate.house_eq] at r
  exact a _ (r.div hy.hn.nreal)

end ArenaTransport.Picture

end

noncomputable section
namespace ArenaTransport.Picture
open Filter OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1 (FinEmb)
variable {I K : Type} [Field K] {d : Scripts K} {c : Frame d I}
variable {M : d.Lo} (p : Picture c M)

theorem atPlace {q : Nat.Primes} (w : FinEmb K q) (h : Jets.At w M) :
    p.Sends (fun B => RFS.Op.Local w B ∧ RFS.Op.Local w (Ring.inverse B)) :=
  (p.localAt w h.1).both (p.inv.localAt w h.2).inv

variable [NumberField K]

theorem goodCost (h : Op.Good d.n M) :
    p.Sends (fun B => RFS.Op.Good d.r B ∧ RFS.Op.cost d.r B = Op.cost d.n M) :=
  (p.good h).both (p.cost h)

theorem denominator {a : LH K} (ha : a ≠ 0)
    (u : Op.Good d.n (Op.scalar a : d.Lo)) (v : Op.Good d.n (Op.scalar a * M)) :
    p.Sends (fun B => ∃ b : RH K, b ≠ 0 ∧
      let Y : d.Hi := RFS.Op.scalar b
      RFS.Op.Good d.r Y ∧ RFS.Op.cost d.r Y = Op.cost d.n (Op.scalar a : d.Lo) ∧
      RFS.Op.Good d.r (Y * B) ∧ RFS.Op.cost d.r (Y * B) = Op.cost d.n (Op.scalar a * M)) := by
  obtain ⟨z,e,az⟩ := L.scalar_collect c.x a
  apply Frame.Sends.pullback e
  let t := c.pull e
  let q := scalar t az
  have hne := Push.scalar_ne az (L.Scalar.fixed z (0:K)) ha
  apply Frame.Sends.mono (Frame.Sends.both (Frame.Sends.of_push hne)
    (Frame.Sends.both (q.goodCost u) ((q.mul (p.pull e)).goodCost v)))
  intro y hy h B b
  obtain ⟨a',ay⟩ := R.scalar_realize y Prod.snd
  have aq := Shows.scalar hy az ay
  have g := h.2.1 _ aq
  exact ⟨a',h.1 _ _ ay (R.Scalar.fixed y (0:K)),g.1,g.2,h.2.2 _ (aq.mul (b.pull e rfl) hy)⟩

theorem rat (h : Op.Rat d.n M) : p.Sends (RFS.Op.Rat d.r) := by
  obtain ⟨a,ha,u,v⟩ := h
  apply (p.denominator ha u v).mono
  rintro B ⟨b,hb,w,_,t,_⟩
  exact ⟨b,hb,w,t⟩

theorem twoWay (h : Jets.TwoWay d.n M) :
    p.Sends fun B => IsUnit B ∧ RFS.Op.Rat d.r B ∧ RFS.Op.Rat d.r (Ring.inverse B) :=
  (p.unit h.1).both ((p.rat h.2.1).both (p.inv.rat h.2.2).inv)

theorem clears (r : ℝ) (h : Jets.Clears d.n r M) :
    p.Sends fun B => ∃ b : RH K, b ≠ 0 ∧
      let Y : d.Hi := RFS.Op.scalar b
      RFS.Op.Good d.r Y ∧ RFS.Op.cost d.r Y ≤ r ∧ RFS.Op.Good d.r (Y * B) ∧
        RFS.Op.cost d.r (Y * B) ≤ r := by
  obtain ⟨a,ha,u,s,v,t⟩ := h
  apply (p.denominator ha u v).mono
  rintro B ⟨b,hb,w,e,j,f⟩
  exact ⟨b,hb,w,e.le.trans s,j,f.le.trans t⟩

end ArenaTransport.Picture

end

noncomputable section
namespace ArenaTransport.Picture
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2
variable {I K : Type} [Field K] {d : Scripts K} {c : Frame d I}
variable {M : d.Lo} (p : Picture c M)

def Portable (M : d.Lo) (P : d.Hi → Prop) : Prop :=
  ∀ {J : Type} {t : Frame d J} (q : Picture t M), q.Sends P

theorem triple {X Y Z : d.Lo} (e : M = X * Y * Z) {P Q T : d.Hi → Prop}
    (hX : Portable X P) (hY : Portable Y Q) (hZ : Portable Z T) :
    p.Sends fun B => ∃ X' Y' Z' : d.Hi, P X' ∧ Q Y' ∧ T Z' ∧ B = X' * Y' * Z' := by
  obtain ⟨z,g,h⟩ := family c (![X,Y,Z] : Fin 3 → d.Lo)
  obtain ⟨u⟩ : Nonempty (Picture (c.pull g) X) := h 0
  obtain ⟨v⟩ : Nonempty (Picture (c.pull g) Y) := h 1
  obtain ⟨w⟩ : Nonempty (Picture (c.pull g) Z) := h 2
  apply Frame.Sends.pullback g
  apply Frame.Sends.mono (Frame.Sends.both ((p.pull g).eq ((u.mul v).mul w) e)
    (Frame.Sends.both (hX u) (Frame.Sends.both (hY v) (hZ w))))
  intro y hy a B b
  obtain ⟨X',x⟩ := u.realize hy
  obtain ⟨Y',r⟩ := v.realize hy
  obtain ⟨Z',s⟩ := w.realize hy
  exact ⟨X',Y',Z',a.2.1 _ x,a.2.2.1 _ r,a.2.2.2 _ s,
    a.1 _ _ (b.pull g rfl) ((x.mul r hy).mul s hy)⟩

variable [NumberField K]

theorem low {ε : ℝ} (h : Jets.Low d.n ε M) :
    p.Sends fun B => ∃ X Y Z : d.Hi,
      RFS.Op.Rat d.r X ∧ RFS.Op.Rat d.r Y ∧ RFS.Op.Rat d.r Z ∧
      RFS.Op.Pure Y ∧ RFS.Op.rank Y ≤ ε ∧ B = X * Y * Z := by
  obtain ⟨X,Y,Z,x,y,z,a,b,e⟩ := h
  have t : Portable Y (fun C => RFS.Op.Rat d.r C ∧ RFS.Op.Pure C ∧ RFS.Op.rank C ≤ ε) :=
    fun q => (q.rat y).both ((q.pure a).both (q.rank.mono fun _ e => e.le.trans b))
  apply (p.triple e (P := RFS.Op.Rat d.r) (T := RFS.Op.Rat d.r)
    (fun q => q.rat x) t (fun q => q.rat z)).mono
  rintro B ⟨X',Y',Z',u,⟨v,k,s⟩,w,r⟩
  exact ⟨X',Y',Z',u,v,w,k,s,r⟩

def BothWays (d : Scripts K) (B : d.Hi) :=
  IsUnit B ∧ RFS.Op.Rat d.r B ∧ RFS.Op.Rat d.r (Ring.inverse B)

def Factor (d : Scripts K) (B : d.Hi) :=
  ∃ X Y Z : d.Hi, BothWays d X ∧ BothWays d Z ∧
    RFS.Op.Rat d.r Y ∧ RFS.Op.Pure Y ∧ IsUnit Y ∧ B = X * Y * Z

theorem factor {s : Subgroup Gate} (h : Jets.Eligible d.n s M) :
    p.Sends (Factor d) := by
  obtain ⟨X,Y,Z,x,z,y,a,b,e⟩ := h.factor
  have t : Portable Y (fun C => RFS.Op.Rat d.r C ∧ RFS.Op.Pure C ∧ IsUnit C) :=
    fun q => (q.rat y).both ((q.pure a).both (q.unit b))
  apply (p.triple e (P := BothWays d) (T := BothWays d)
    (fun q => q.twoWay x) t (fun q => q.twoWay z)).mono
  rintro B ⟨X',Y',Z',u,⟨v,k,s⟩,w,r⟩
  exact ⟨X',Y',Z',u,w,v,k,s,r⟩

theorem eligible {s : Subgroup Gate} {t : Subgroup RFS.Gate}
    (h : Jets.Eligible d.n s M) (k : ∀ g ∈ s, d.e g ∈ t) :
    p.Sends fun B => IsUnit B ∧ RFS.Op.Rat d.r B ∧ RFS.Op.Supported B t ∧
      RFS.Op.Supported (Ring.inverse B) t ∧ Factor d B :=
  (p.unit h.unit).both ((p.rat h.rat).both ((p.supported h.supp k).both
    ((p.inv.supported h.inv_supp k).inv.both (p.factor h))))

end ArenaTransport.Picture

end

/-! Bounded quantification over the finite index types, which may include empty types. -/
noncomputable section
namespace ArenaTransport
open Filter
variable {I J : Type}

theorem L.forallAt {x : LG I} {T : I → Type} {P : ∀ i, T i → Prop}
    (h : ∀ z : LG (Σ i, T i), lm Sigma.fst z = x →
      ∀ᶠ j in (L.law z : Filter (Σ i, T i)), P j.1 j.2) :
    ∀ᶠ i in (L.law x : Filter I), ∀ a, P i a := by
  classical
  by_contra hn
  have bad : ∀ᶠ i in (L.law x : Filter I), ∃ a, ¬ P i a :=
    (Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)).mono
      fun _ n => not_forall.mp n
  obtain ⟨r,b,_⟩ := bad.exists
  let f (i : I) : Σ i, T i :=
    if e : ∃ a, ¬ P i a then ⟨i,e.choose⟩ else ⟨r,b⟩
  have e : lm Sigma.fst (lm f x) = x := by
    refine (L.map_comp ..).trans (Eq.trans (L.map_eq.mpr ?_) (L.map_id x))
    exact bad.mono fun i k => by simp only [f,dite_eq_left k,id]
  have ok := L.law_ev_map.mp (h _ e)
  obtain ⟨i, k, a⟩ := (bad.and ok).exists
  have fi : f i = ⟨i,k.choose⟩ := by simp only [f,dite_eq_left k]
  rw [fi] at a
  exact k.choose_spec a

namespace R
open OAI.NumberTheory.RankCircuits.NSA

theorem gather {y : RG I} {A : Obj.{0}} {T : I → Type} (h : Typed y A T)
    (a b : A) {G : Type} (g : Hy G) :
    ∃ (J : Type) (z : RG J) (f : J → I) (r s : ∀ j, T (f j)) (v : J → G),
      rm f z = y ∧ Val z a r ∧ Val z b s ∧ Scalar z g v := by
  obtain ⟨x,e,ha⟩ := h.collect a
  obtain ⟨w,k,hb⟩ := (h.refine e).collect b
  obtain ⟨z,t,hg⟩ := scalar_collect w g
  refine ⟨_,z,fun j => j.1.1.1,fun j => j.1.1.2,fun j => j.1.2,Prod.snd,?_,
    (ha.refine k).refine t,hb.refine t,hg⟩
  have k' : rm (fun i => i.1.1) w = y :=
    (map_comp _ _ _).symm.trans ((congrArg (rm Sigma.fst) k).trans e)
  exact (map_comp (fun i => i.1.1) Prod.fst z).symm.trans ((congrArg (rm (fun i => i.1.1)) t).trans k')

end R
end ArenaTransport

end

/-! Read a constraint on pairs of indices using ordinary finite data. -/
noncomputable section
namespace ArenaTransport
open Filter
variable {I K : Type} [Field K] {d : Scripts K} (c : Frame d I)

structure Rule (P : d.S → d.S → Prop) (Q : d.U → d.U → Prop) where
  vals : ∀ i, c.Index i → c.Index i → Prop
  left : ∀ {J : Type} {f : J → I} {z : LG J}, lm f z = c.x →
    ∀ {a b : d.S} {r s : ∀ j, c.Index (f j)}, L.Val z a r → L.Val z b s →
      (P a b ↔ ∀ᶠ j in (L.law z : Filter J), vals (f j) (r j) (s j))
  right : ∀ {J : Type} {f : J → I} {z : RG J}, c.Fits (rm f z) →
    ∀ {a b : d.U} {r s : ∀ j, c.Index (f j)}, R.Val z a r → R.Val z b s →
      (Q a b ↔ ∀ᶠ j in (R.law z : Filter J), vals (f j) (r j) (s j))

structure Reading (P : d.S → d.S → LH ℕ) (Q : d.U → d.U → RH ℕ) where
  vals : ∀ i, c.Index i → c.Index i → ℕ
  left : ∀ {J : Type} {f : J → I} {z : LG J}, lm f z = c.x →
    ∀ {a b : d.S} {r s : ∀ j, c.Index (f j)}, L.Val z a r → L.Val z b s →
      L.Scalar z (P a b) (fun j => vals (f j) (r j) (s j))
  right : ∀ {J : Type} {f : J → I} {z : RG J}, c.Fits (rm f z) →
    ∀ {a b : d.U} {r s : ∀ j, c.Index (f j)}, R.Val z a r → R.Val z b s →
      R.Scalar z (Q a b) (fun j => vals (f j) (r j) (s j))

namespace Reading
variable {c} {P T : d.S → d.S → LH ℕ} {Q U : d.U → d.U → RH ℕ}
variable (r : Reading c P Q) (s : Reading c T U)

def swap : Reading c (fun a b => P b a) (fun a b => Q b a) where
  vals := fun i a b => r.vals i b a
  left {_ _ _} e {_ _ _ _} h k := r.left e k h
  right {_ _ _} e {_ _ _ _} h k := r.right e k h

def add : Reading c (fun a b => P a b + T a b) (fun a b => Q a b + U a b) where
  vals := fun i a b => r.vals i a b + s.vals i a b
  left {_ _ _} e {_ _ _ _} h k := (r.left e h k).add (s.left e h k)
  right {_ _ _} e {_ _ _ _} h k := (r.right e h k).add (s.right e h k)

def le : Rule c (fun a b => P a b ≤ T a b) (fun a b => Q a b ≤ U a b) where
  vals := fun i a b => r.vals i a b ≤ s.vals i a b
  left {_ _ _} e {_ _ _ _} h k := (r.left e h k).le (s.left e h k)
  right {_ _ _} e {_ _ _ _} h k := (r.right e h k).le (s.right e h k)

def eq : Rule c (fun a b => P a b = T a b) (fun a b => Q a b = U a b) where
  vals := fun i a b => r.vals i a b = s.vals i a b
  left {_ _ _} e {_ _ _ _} h k := (r.left e h k).eq (s.left e h k)
  right {_ _ _} e {_ _ _ _} h k := (r.right e h k).eq (s.right e h k)

def fixed {n : LH ℕ} {m : RH ℕ} {v : I → ℕ}
    (l : L.Scalar c.x n v) (h : ∀ {y}, c.Fits y → R.Scalar y m v) :
    Reading c (fun _ _ => n) (fun _ _ => m) where
  vals := fun i _ _ => v i
  left {_ _ _} e {_ _ _ _} _ _ := l.refine e
  right {_ _ _} e {_ _ _ _} _ _ := (h e).refine rfl

end Reading
end ArenaTransport

end

noncomputable section
namespace ArenaTransport.Picture
open Filter OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2
variable {I K : Type} [Field K] {d : Scripts K} {c : Frame d I}
variable {M : d.Lo} (p : Picture c M)
variable {P : d.S → d.S → Prop} {Q : d.U → d.U → Prop} (t : Rule c P Q)

theorem rows_left (h : ∀ x y g, Op.coeff M x y g ≠ 0 → P x y) :
    ∀ᶠ i in (L.law c.x : Filter I), ∀ a b g,
      (p.v i a b).coeff g ≠ 0 → t.vals i a b := by
  let T (i : I) := c.Index i × c.Index i × Gate
  let R (i : I) (s : T i) := (p.v i s.1 s.2.1).coeff s.2.2 ≠ 0 → t.vals i s.1 s.2.1
  suffices ∀ᶠ i in (L.law c.x : Filter I), ∀ a, R i a from
    this.mono fun _ k a b g => k (a,b,g)
  apply L.forallAt
  intro z e
  have hs := c.hs.refine e
  obtain ⟨a,r⟩ := hs.realize (fun i => i.2.1)
  obtain ⟨b,s⟩ := hs.realize (fun i => i.2.2.1)
  obtain ⟨g,u⟩ := L.scalar_realize z (fun i => i.2.2.2)
  have k := L.MV.coeff hs (p.val.refine e) r s u
  by_cases hc : Op.coeff M a b g = 0
  · have hw := (k.eq (L.Scalar.fixed z (0 : K))).mp hc
    exact hw.mono fun _ e n => (n e).elim
  · exact ((t.left e r s).mp (h a b g hc)).mono fun _ a _ => a

include t in
theorem rows (h : ∀ x y g, Op.coeff M x y g ≠ 0 → P x y) :
    p.Sends (fun B => ∀ x y g, RFS.Op.coeff B x y g ≠ 0 → Q x y) := by
  apply (Push.test (p.rows_left t h)).mono
  intro y ok hy B hb a b g ne
  obtain ⟨J,z,f,r,s,v,e,ha,hb',hg⟩ := R.gather hy.hs a b g
  subst y
  have k := R.MV.coeff (hy.hs.refine (y := z) rfl) (R.Val.refine hb rfl) ha hb' hg
  have hw := mt (k.eq (R.Scalar.fixed z (0 : K))).mpr ne
  have nz := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hw)
  apply (t.right hy ha hb').mpr
  refine (nz.and (R.law_ev_map.mp ok)).mono fun j hj => hj.2 (r j) (s j) (d.e.symm (v j)) ?_
  exact fun ee => hj.1 ((changeGate.coeff d.e _ _ _ _).trans ee)

end ArenaTransport.Picture

end
