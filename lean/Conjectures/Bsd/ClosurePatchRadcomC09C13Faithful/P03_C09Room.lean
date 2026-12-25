import Mathlib
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P01_Foundation

/-!
Faithful `C09` Sky/MatrixLaw, `C10` NW/Pulse/Signal/Fees/Atom/Kit/AtomLaw/Calib/Room/Room.Good,
and `C09.Spine` over real `SeedEcTower.Curve`, `RadcomMegaC07C08.cohN`, `RadcomMegaC07C08.curveTr`,
`RadcomC06Faithful.Monster`, `RadcomC08Spine.HasTapes`, and `upSheet`.
Zero dependency on `MegaC09C10` or `BridgeLowerMega`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
`C09/Matrix/MatrixLaw.lean`, `C10/Qry/{Signal,Atom,Kit,Calib}.lean`,
`C10/Actual/{AtomLaw,Room,RoomLaws,RoomGood}.lean`, `C09/Spine.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.PatchC09C13Faithful

open Filter Set Topology
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet EvalTheory)
open Conjectures.Bsd.SeedC07 (QGroup Z Rotation PhaseRF)
open Conjectures.Bsd.SeedC08 (CoreAction)
open Conjectures.Bsd.SeedC10C13 (QCol)
open Conjectures.Bsd.RadcomC08Spine (Rotor HasTapes rotor)
open Conjectures.Bsd.RadcomC06Faithful (Monster)
open Conjectures.Bsd.RadcomMegaC07C08 (FreeUl cohN cohNuEta curveTr)
open Conjectures.Bsd.RadcomMegaC07C08.UPP (upSheet model instUPTensor)

/-! ## 0. Exact `HasOrder` matching `L-bsd-closure-radcom-spine-lower-short` -/

def isLFunction (E : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes =>
    (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
     ((E.baseChange (Padic p)).localPolynomial (PadicInt p)).eval₂
       (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s)

def weierQ (a b : ℤ) : WeierstrassCurve ℚ :=
  WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ)

def HasOrder (a b : ℤ) (k : ℕ) : Prop :=
  ∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧
    ∃ u : WeierstrassCurve.VariableChange ℚ, u • E = weierQ a b ∧
      ∃ L : ℂ → ℂ, isLFunction E L ∧ analyticOrderAt L 1 = (k : ℕ∞)

/-! ## 1. C09 Sky & MatrixLaw (`C09/Matrix/MatrixLaw.lean`) -/

namespace C09

abbrev NW := ℕ × ℕ

structure Pulse where
  q : ℍ
  offset : ℝ
  zero_offset : q = 0 → offset = 0

def Pulse.zero : Pulse := ⟨0, 0, fun _ => rfl⟩

def Pulse.rt {G : QGroup} (p : Pulse) (z : Z G) : Pulse :=
  letI := Classical.propDecidable
  ⟨(z.R : ℝ) • ((z.g : ℍ) * p.q), if p.q = 0 then 0 else p.offset - z.t,
    fun h => by
      by_cases hp : p.q = 0
      · exact ite_eq_left hp
      · exfalso
        have hpos : 0 < z.R := Real.exp_pos z.t
        have hunit : (z.g : ℍ) ≠ 0 := SeedC07.QGroup.coe_ne_zero z.g
        have : (z.R : ℝ) • ((z.g : ℍ) * p.q) ≠ 0 :=
          smul_ne_zero (ne_of_gt hpos) (mul_ne_zero hunit hp)
        exact this h⟩

structure Signal where
  val : NW → Pulse
  norm_bdd : ∃ C : ℝ, ∀ x, ‖(val x).q‖ ≤ C
  offset_bdd : ∃ C : ℝ, ∀ x, C ≤ (val x).offset

def Signal.zero : Signal := ⟨fun _ => Pulse.zero, ⟨0, fun _ => by simp [Pulse.zero]⟩, ⟨0, fun _ => le_rfl⟩⟩

def Signal.mapFin {I I' : Type} (v : I → Signal) (f : I ↪ I') : I' → Signal :=
  letI := Classical.propDecidable
  Function.extend f v (fun _ => Signal.zero)

abbrev Shade := ℕ ⊕ ℕ

inductive Hue
  | anc (tag : ℕ)
  | spr (tag : Shade)
  | ind (tag : ℕ)
  | extra (tag : ℕ)

inductive Plug
  | anc
  | spr (width : NW → ℝ) (r : ℝ)
  | ind (width : NW → ℝ) (l r : ℝ)

structure Ind (I : Type) where
  ask : I → Signal
  b : ℝ
  h : ℝ
  nonneg : 0 ≤ b
  fits : b ≤ h

def Ind.map {I I' : Type} (v : Ind I) (f : I ↪ I') : Ind I' where
  ask := Signal.mapFin v.ask f
  b := v.b
  h := v.h
  nonneg := v.nonneg
  fits := v.fits

structure Pins (I : Type) where
  J : Type
  fin : Fintype J
  mat : SeedC03.QMat I J

local instance pinsFintype {I : Type} (P : Pins I) : Fintype P.J := P.fin
local instance pinsFinite {I : Type} (P : Pins I) : Finite P.J := P.fin.finite

structure Packet where
  val : NW → ℝ
  nonneg : ∀ x, 0 ≤ val x

def Packet.zero : Packet := ⟨fun _ => 0, fun _ => le_rfl⟩

def Packet.add (p q : Packet) : Packet :=
  ⟨fun x => p.val x + q.val x, fun x => add_nonneg (p.nonneg x) (q.nonneg x)⟩

structure Edges (K : Type) (α : Type) where
  toFun : K → K → α

def Edges.zeroPkt {K : Type} : Edges K Packet := ⟨fun _ _ => Packet.zero⟩

def Edges.addPkt {K : Type} (e f : Edges K Packet) : Edges K Packet :=
  ⟨fun i j => Packet.add (e.toFun i j) (f.toFun i j)⟩

def Edges.singlePkt {K : Type} [DecidableEq K] (i j : K) (p : Packet) : Edges K Packet :=
  ⟨fun u v => if u = i ∧ v = j then p else Packet.zero⟩

def Edges.submatrix {K K' α : Type} (e : Edges K α) (g : K' → K) : Edges K' α :=
  ⟨fun u v => e.toFun (g u) (g v)⟩

def Edges.blockPkt {J K : Type} (e : Edges J Packet) (f : Edges K Packet) : Edges (J ⊕ K) Packet :=
  ⟨fun u v => match u, v with
    | .inl i, .inl j => e.toFun i j
    | .inr i, .inr j => f.toFun i j
    | _, _ => Packet.zero⟩

def fiberSize {L J : Type} [Finite L] (f : L → J) (j : J) : ℕ :=
  Nat.card {l : L // f l = j}

def expandMat {J K L : Type} [Finite J] [Finite K] [Finite L]
    (a : ℕ) (f : L → J) (D : SeedC03.HMat (J ⊕ K)) : SeedC03.HMat (L ⊕ K) :=
  letI := Classical.propDecidable
  letI : Nonempty (SeedC03.HMat (L ⊕ K)) := ⟨0⟩
  Classical.epsilon fun M : SeedC03.HMat (L ⊕ K) =>
    ∀ u v : L ⊕ K, M u v =
      match u, v with
      | .inl l1, .inl l2 => if f l1 = f l2 then D (.inl (f l1)) (.inl (f l2)) else 0
      | .inl l, .inr k => (a : ℝ)⁻¹ • D (.inl (f l)) (.inr k)
      | .inr k, .inl l => (a : ℝ)⁻¹ • D (.inr k) (.inl (f l))
      | .inr k1, .inr k2 => D (.inr k1) (.inr k2)

def hmatSelect {I J : Type} [Finite I] [Finite J] (f : I → J) (D : SeedC03.HMat J) :
    SeedC03.HMat I :=
  letI : Nonempty (SeedC03.HMat I) := ⟨0⟩
  Classical.epsilon fun M : SeedC03.HMat I => ∀ i j : I, M i j = D (f i) (f j)

def hmatBlock {I K : Type} [Finite I] [Finite K]
    (A : SeedC03.HMat I) (B : SeedC03.QMat I K) (D : SeedC03.HMat K) : SeedC03.HMat (I ⊕ K) :=
  letI : Nonempty (SeedC03.HMat (I ⊕ K)) := ⟨0⟩
  Classical.epsilon fun M : SeedC03.HMat (I ⊕ K) =>
    (∀ i i', M (.inl i) (.inl i') = A i i') ∧
    (∀ i k, M (.inl i) (.inr k) = B i k) ∧
    (∀ k k', M (.inr k) (.inr k') = D k k')

def hmatSchur {I K : Type} [Finite I] [Finite K]
    (A : SeedC03.HMat I) (B : SeedC03.QMat I K) (D : SeedC03.HMat K) : SeedC03.HMat K :=
  D - A.pull (Ring.inverse A.mat * B)

def hmatAug {K : Type} [Finite K] (C : SeedC03.HMat K) (b : SeedC03.QCol K) (c : ℝ) :
    SeedC03.HMat (K ⊕ Unit) :=
  letI : Nonempty (SeedC03.HMat Unit) := ⟨0⟩
  hmatBlock C b (Classical.epsilon fun M : SeedC03.HMat Unit => M () () = (c : ℍ))

def hmatUl {J K : Type} [Finite J] [Finite K] (D : SeedC03.HMat (J ⊕ K)) : SeedC03.HMat J :=
  hmatSelect Sum.inl D

def hmatLr {J K : Type} [Finite J] [Finite K] (D : SeedC03.HMat (J ⊕ K)) : SeedC03.HMat K :=
  hmatSelect Sum.inr D

def hmatDetP {I : Type} [Finite I] (A : SeedC03.HMat I) : ℝ :=
  letI := Fintype.ofFinite I
  let M : SeedEcTower.QMat I I :=
    SeedEcTower.QMat.of (fun i j => A i j)
      ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  Real.sqrt (Real.sqrt |LinearMap.det (MegaC14C15.qmatColMap M)|)

structure Sky (G : QGroup) (a : ℕ) where
  center : ∀ {K : Type} [Finite K], Edges K Packet → SeedC03.HMat K → ℝ
  spreadVol : ∀ {J K : Type} [Finite J] [Finite K], Edges K Packet → SeedC03.HMat (J ⊕ K) → ℝ

namespace Sky

structure MatrixLaw {G : QGroup} {a : ℕ} (S : Sky G a) : Prop where
  center_repeat {J K L : Type} [Finite J] [Finite K] [Finite L]
      (B : Edges K Packet) (D : SeedC03.HMat (J ⊕ K))
      (f : L → J) (hf : ∀ j, fiberSize f j = a) :
    S.center (Edges.blockPkt (Edges.zeroPkt : Edges L Packet) B)
      (hmatSelect (I := L ⊕ K) (J := J ⊕ K) (Sum.map f id) D) =
      (a.factorial : ℝ) ^ Nat.card J * S.spreadVol B D
  center_expand {J K : Type} [Finite J] [Finite K]
      (D : SeedC03.HMat (J ⊕ K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ D' : SeedC03.HMat (J ⊕ K),
      (∀ i j, ‖D' i j - D i j‖ < (m + 1 : ℝ)⁻¹) →
      ∀ (B : Edges K Packet) {L : Type} [Finite L] (f : L → J),
      (∀ j, (∀ i, D (.inl j) i = (1 : SeedC03.HMat (J ⊕ K)) (.inl j) i) ∨ m ≤ fiberSize f j) →
      |S.center (Edges.blockPkt (Edges.zeroPkt : Edges L Packet) B) (expandMat a f D') -
        S.spreadVol B D| < ε
  spreadVol_mono {J K : Type} [Finite J] [Finite K]
      (B : Edges K Packet) : Monotone (S.spreadVol (J := J) B)
  spreadVol_reindex {J K J' K' : Type} [Finite J] [Finite K] [Finite J'] [Finite K']
      (B : Edges K Packet) (D : SeedC03.HMat (J ⊕ K)) (f : J' ≃ J) (g : K' ≃ K) :
    S.spreadVol (B.submatrix g) (hmatSelect (Sum.map f g) D) = S.spreadVol B D
  spreadVol_elim {I J K : Type} [Finite I] [Finite J] [Finite K]
      (B : Edges K Packet) (A : SeedC03.HMat I) (X : SeedC03.QMat I (J ⊕ K))
      (D : SeedC03.HMat (J ⊕ K)) :
    S.spreadVol B (hmatSelect (Equiv.sumAssoc I J K) (hmatBlock A X D)) =
      hmatDetP A ^ a * S.spreadVol B (hmatSchur A X D)
  spreadVol_no_spread {J K : Type} [IsEmpty J] [Finite K]
      (B : Edges K Packet) (D : SeedC03.HMat (J ⊕ K)) :
    S.spreadVol B D = S.center B (hmatLr D)
  spreadVol_all_spread {J K : Type} [Finite J] [IsEmpty K]
      (B : Edges K Packet) (D : SeedC03.HMat (J ⊕ K)) :
    S.spreadVol B D = hmatDetP (hmatUl D) ^ a

end Sky

def signalQ (σ : Signal) : ℍ :=
  limUnder nwUl (fun x => (σ.val x).q)

end C09

/-! ## 2. C10 Fees, Atom, Kit, AtomLaw, Calib, Room, Room.Good (`C10/*`) -/

namespace C10

open C09

structure Fees where
  sprFee : ℍ → NW → ℝ
  indFee : Signal → NW → ℝ
  sprFee_zero : sprFee 0 = 0
  indFee_zero : indFee Signal.zero = 0
  sprFee_nonneg (q) : 0 ≤ sprFee q
  indFee_nonneg (q) : 0 ≤ indFee q

def Fees.sprWidth (s : Fees) {I : Type} [Fintype I] (P : Pins I) (j : P.J) : NW → ℝ :=
  1 + ∑ i, s.sprFee (P.mat i j)

def Fees.indWidth (s : Fees) {I : Type} [Fintype I] (v : Ind I) : NW → ℝ :=
  (fun _ => v.b) + ∑ i, s.indFee (v.ask i)

def Fees.sprPlug (s : Fees) {I : Type} [Fintype I] (P : Pins I) (j : P.J) (r : ℝ) : Plug :=
  .spr (s.sprWidth P j) r

def Fees.indPlug (s : Fees) {I : Type} [Fintype I] (v : Ind I) (l r : ℝ) : Plug :=
  .ind (s.indWidth v) l r

inductive PlugTo : Plug → Plug → Prop
  | refl (p : Plug) : PlugTo p p
  | spr {w : NW → ℝ} {r r' : ℝ} (hl : 0 < r') (hle : r' ≤ r) (hu : r ≤ 1) :
      PlugTo (.spr w r) (.spr w r')
  | ind {w : NW → ℝ} {l r l' r' : ℝ} (h : Set.Ico l' r' ⊆ Set.Ico l r) :
      PlugTo (.ind w l r) (.ind w l' r')

def PlugPassive (b : ℝ) : Plug := .ind (fun _ => b) 0 b

def IndPassive {I : Type} (v : Ind I) : Prop := (∀ i, v.ask i = Signal.zero) ∧ v.h = v.b

structure Atom (I : Type) where
  spr : Pins I
  tint : spr.J ↪ Shade
  K : Type
  fin : Fintype K
  ind : K → Ind I
  ink : K ↪ ℕ
  bg : Edges K Packet

local instance atomFintype {I : Type} (A : Atom I) : Fintype A.K := A.fin
local instance atomFinite {I : Type} (A : Atom I) : Finite A.K := A.fin.finite

def Atom.plusBg {I : Type} (A : Atom I) (E : Edges A.K Packet) : Atom I :=
  { A with bg := Edges.addPkt A.bg E }

def Packet.mass (p : Packet) : ℝ :=
  limUnder nwUl p.val

def Edges.fee {K : Type} [Finite K] (B : Edges K Packet) (i : K) : ℝ :=
  ∑ᶠ j, Packet.mass (B.toFun j i)

def hmatDiag {K : Type} [Finite K] (d : K → ℝ) : SeedC03.HMat K :=
  letI := Classical.propDecidable
  letI : Nonempty (SeedC03.HMat K) := ⟨0⟩
  Classical.epsilon fun M : SeedC03.HMat K =>
    ∀ i j : K, M i j = if i = j then (d i : ℍ) else 0

def qmatVcat {I J K : Type} [Finite I] [Finite J] [Finite K]
    (A : SeedC03.QMat I K) (B : SeedC03.QMat J K) : SeedC03.QMat (I ⊕ J) K :=
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite J
  letI := Fintype.ofFinite K
  SeedC03.QMat.of (fun u k => match u with | .inl i => A i k | .inr j => B j k)
    ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩

def Atom.eff {I : Type} [Fintype I] (A : Atom I) (k : A.K) : ℝ :=
  (A.ind k).b - Edges.fee A.bg k

def Atom.indD {I : Type} [Fintype I] (A : Atom I) (a : ℕ) : SeedC03.HMat A.K :=
  hmatDiag fun k => A.eff k / (a : ℝ)

def Atom.asks {I : Type} [Fintype I] (A : Atom I) : SeedC03.QMat I A.K :=
  SeedC03.QMat.of (fun i k => signalQ ((A.ind k).ask i))
    ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩

def Atom.rawWith {I : Type} [Fintype I] (A : Atom I) (a : ℕ)
    (Q : SeedC03.QMat I A.K) : SeedC03.HMat ((I ⊕ A.spr.J) ⊕ A.K) :=
  letI := A.spr.fin
  letI : Finite A.spr.J := A.spr.fin.finite
  let z0 : SeedC03.QMat A.spr.J A.K :=
    SeedC03.QMat.of (fun _ _ => 0) ⟨∅, ∅, fun _ _ h => (h rfl).elim⟩
  hmatBlock (hmatBlock (1 : SeedC03.HMat I) A.spr.mat (1 : SeedC03.HMat A.spr.J))
    (qmatVcat Q z0) (A.indD a)

def Atom.raw {I : Type} [Fintype I] (A : Atom I) (a : ℕ) :
    SeedC03.HMat ((I ⊕ A.spr.J) ⊕ A.K) :=
  A.rawWith a A.asks

structure AtomEmb {I I' : Type} [Finite I] (f : I ↪ I') (A : Atom I) (B : Atom I') where
  spr : A.spr.J ↪ B.spr.J
  ind : A.K ↪ B.K
  cols :
    letI := A.spr.fin
    letI := B.spr.fin
    letI : Finite A.spr.J := A.spr.fin.finite
    letI : Finite B.spr.J := B.spr.fin.finite
    B.spr.mat * (SeedC03.QMat.select spr).adj =
      (SeedC03.QMat.select f).adj * A.spr.mat
  verts : ∀ k, B.ind (ind k) = (A.ind k).map f
  edges : ∀ k l, B.bg.toFun (ind k) (ind l) = A.bg.toFun k l

structure AtomEmb.Preserving {I I' : Type} [Finite I] {f : I ↪ I'} {A : Atom I} {B : Atom I'}
    (e : AtomEmb f A B) : Prop where
  tint : ∀ j, B.tint (e.spr j) = A.tint j
  ink : ∀ k, B.ink (e.ind k) = A.ink k

structure AtomEmb.Full {I I' : Type} [Finite I] {f : I ↪ I'} {A : Atom I} {B : Atom I'}
    (e : AtomEmb f A B) : Prop where
  spr : Function.Surjective e.spr
  ind : Function.Surjective e.ind

structure AtomSplit {I₁ I₂ I : Type} [Finite I₁] [Finite I₂]
    {A₁ : Atom I₁} {A₂ : Atom I₂} {A : Atom I} {f₁ : I₁ ↪ I} {f₂ : I₂ ↪ I}
    (e₁ : AtomEmb f₁ A₁ A) (e₂ : AtomEmb f₂ A₂ A) : Prop where
  disj_spr : Disjoint (Set.range e₁.spr) (Set.range e₂.spr)
  cover_spr (j) : j ∈ Set.range e₁.spr ∨ j ∈ Set.range e₂.spr
  disj_ind : Disjoint (Set.range e₁.ind) (Set.range e₂.ind)
  cover_ind (k) : k ∈ Set.range e₁.ind ∨ k ∈ Set.range e₂.ind
  bg_cross (k₁ k₂) : A.bg.toFun (e₁.ind k₁) (e₂.ind k₂) = Packet.zero

structure AtomGrow {I : Type} [Finite I] (A B : Atom I) (v : Ind I) (k : ℕ) where
  e : AtomEmb (.refl _) A B
  pos : B.K
  pres : e.Preserving
  spr : Function.Surjective e.spr
  ne (i) : e.ind i ≠ pos
  image (j) : j = pos ∨ j ∈ Set.range e.ind
  ind : B.ind pos = v
  ink : B.ink pos = k
  bg (j) : B.bg.toFun pos j = Packet.zero

def offRange {I I' : Type} [Fintype I'] (f : I ↪ I') : Finset I' :=
  letI := Classical.propDecidable
  Finset.univ.filter fun i => i ∉ Set.range f

structure Kit extends Fees where
  a : ℕ
  pos : 0 < a
  N : Sheet
  ab : N.Ab
  tensor : N.Tensor
  rectangle : N.Rectangle
  biexact : N.Biexact
  length : N.Length
  ranked : N.Ranked
  complete : N.Complete
  tag : N.Tag
  rk_mul (X Y : N.Ob) : (X * Y).rk = X.rk * Y.rk
  rk_one : (1 : N.Ob).rk = 1
  extra : ℕ ↪ ℝ
  plug : Hue → Plug → N.Ob
  retag (c d : Hue) (p : Plug) : N.Arr
  exit (c : Hue) (p p' : Plug) : N.Arr
  atom {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) : N.Cut
  passive (tag tag' : ℕ) (b b' : ℝ) (p : Packet) : N.Cut
  vol {J K : Type} [Fintype J] [Fintype K] (bg : Edges K Packet)
      (D : SeedC03.HMat (J ⊕ K)) : ℝ

local instance kitAb (s : Kit) : s.N.Ab := s.ab
local instance kitTen (s : Kit) : s.N.Tensor := s.tensor
local instance kitRect (s : Kit) : s.N.Rectangle := s.rectangle
local instance kitBiex (s : Kit) : s.N.Biexact := s.biexact
local instance kitLen (s : Kit) : s.N.Length := s.length
local instance kitRank (s : Kit) : s.N.Ranked := s.ranked
local instance kitComp (s : Kit) : s.N.Complete := s.complete
local instance kitTag (s : Kit) : s.N.Tag := s.tag

namespace Kit

variable (s : Kit) {I I' : Type} [Fintype I] [Fintype I']

def window (v : Ind I) (k : ℕ) (l r : ℝ) : s.N.Ob := s.plug (.ind k) (s.indPlug v l r)
def full (v : Ind I) (k : ℕ) : s.N.Ob := s.window v k 0 v.h
def project (v : Ind I) (k : ℕ) (l r : ℝ) : s.N.Arr :=
  s.exit (.ind k) (s.indPlug v 0 v.h) (s.indPlug v l r)
def pinWindows (P : Pins I) (t : P.J ↪ Shade) (r : P.J → ℝ) : s.N.Ob :=
  letI := P.fin
  finTen Finset.univ fun j => s.plug (.spr (t j)) (s.sprPlug P j (r j))
def plate (P : Pins I) (t : P.J ↪ Shade) : s.N.Ob := s.pinWindows P t (fun _ => 1)
def tray (A : Atom I) : s.N.Ob := finTen Finset.univ fun k => s.full (A.ind k) (A.ink k)
def panel (A : Atom I) : s.N.Ob := s.plate A.spr A.tint * s.tray A
def anc (t : I ↪ ℕ) : s.N.Ob := finTen Finset.univ fun i => s.plug (.anc (t i)) .anc
def board (t : I ↪ ℕ) (A : Atom I) : s.N.Ob := s.anc t * s.panel A

def ancOn (t : I ↪ ℕ) (S : Finset I) : s.N.Ob := finTen S fun i => s.plug (.anc (t i)) .anc
def plateOn (P : Pins I) (c : P.J ↪ Shade) (S : Finset P.J) : s.N.Ob :=
  finTen S fun j => s.plug (.spr (c j)) (s.sprPlug P j 1)
def trayOn (A : Atom I) (S : Finset A.K) : s.N.Ob :=
  finTen S fun k => s.full (A.ind k) (A.ink k)
def panelRest {A : Atom I} {B : Atom I'} {f : I ↪ I'} (e : AtomEmb f A B) : s.N.Ob :=
  letI := B.spr.fin
  s.plateOn B.spr B.tint (offRange e.spr) * s.trayOn B (offRange e.ind)
def boardRest {A : Atom I} {B : Atom I'} {f : I ↪ I'} (t' : I' ↪ ℕ) (e : AtomEmb f A B) :
    s.N.Ob := s.ancOn t' (offRange f) * s.panelRest e

def ancRetag (t t' : I ↪ ℕ) : s.N.Arr :=
  finTen Finset.univ fun i => s.retag (.anc (t i)) (.anc (t' i)) .anc
def plateRetag (P : Pins I) (c c' : P.J ↪ Shade) : s.N.Arr :=
  letI := P.fin
  finTen Finset.univ fun j => s.retag (.spr (c j)) (.spr (c' j)) (s.sprPlug P j 1)
def trayRetag (A : Atom I) (d' : A.K ↪ ℕ) : s.N.Arr :=
  finTen Finset.univ fun k =>
    s.retag (.ind (A.ink k)) (.ind (d' k)) (s.indPlug (A.ind k) 0 (A.ind k).h)
def boardMap {A : Atom I} {B : Atom I'} {f : I ↪ I'} (t : I ↪ ℕ) (t' : I' ↪ ℕ)
    (e : AtomEmb f A B) : s.N.Arr :=
  s.ancRetag t (f.trans t') *
    (s.plateRetag A.spr A.tint (e.spr.trans B.tint) * s.trayRetag A (e.ind.trans B.ink))

def passiveWindow (k : ℕ) (b : ℝ) : s.N.Ob := s.plug (.ind k) (PlugPassive b)

def passivePanel (A : Atom I) (i j : A.K) (p : Packet) : s.N.Cut :=
  letI := Classical.propDecidable
  (s.plate A.spr A.tint).full *
    (s.passive (A.ink i) (A.ink j) (A.ind i).b (A.ind j).b p *
      (s.trayOn A (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j)).full)

def trial {ι : Type} [Fintype ι] (X Y : s.N.Ob) (v : Ind I) (k : ℕ)
    (C : s.N.Cut) (p : Pens ι s.N.Cut) (lo : ι → ℝ) : s.N.Cut :=
  meets ((X.id * (s.full v k).swap Y).map (C * Y.full)) fun i =>
    (X.id * Y.id * s.project v k (lo i) (lo i + p.w i)).comap
      (p.tgt i * (s.window v k (lo i) (lo i + p.w i)).full)

def indVol {K : Type} [Fintype K] (bg : Edges K Packet) (D : SeedC03.HMat K) : ℝ :=
  s.vol (J := Empty) bg
    (hmatBlock (1 : SeedC03.HMat Empty)
      (SeedC03.QMat.of (fun _ _ => 0) ⟨∅, ∅, fun _ _ h => (h rfl).elim⟩) D)

def bareVol {K : Type} [Fintype K] (D : SeedC03.HMat K) : ℝ :=
  s.indVol Edges.zeroPkt D

structure PlugLaw : Prop where
  plug_apart {c d : Hue} {p q : Plug} : c ≠ d → (s.plug c p).Apart (s.plug d q)
  plug_apart_extra (c p) (Y : s.N.Ob) (k) : (s.plug c p).Apart (Y.tag (s.extra k))
  retag_on (c d p) : Arr.On (s.retag c d p) (s.plug c p) (s.plug d p)
  retag_self (c p) : s.retag c c p = (s.plug c p).id
  retag_comp (c d e p) : Arr.comp (s.retag d e p) (s.retag c d p) = s.retag c e p
  exit_on (c p q) : Arr.On (s.exit c p q) (s.plug c p) (s.plug c q)
  exit_self (c p) : s.exit c p p = (s.plug c p).id
  exit_epi (c) {p q : Plug} : PlugTo p q → (s.exit c p q).Epi
  exit_comp (c) {p q u : Plug} : PlugTo p q → PlugTo q u →
    Arr.comp (s.exit c q u) (s.exit c p q) = s.exit c p u
  retag_exit (c d p q) :
    Arr.comp (s.retag c d q) (s.exit c p q) = Arr.comp (s.exit d p q) (s.retag c d p)
  rk_plug_anc (c) : (s.plug c .anc).rk = 1
  rk_plug_spr_le (c w r) : (s.plug c (.spr w r)).rk ≤ 1
  rk_plug_spr (c) {w : NW → ℝ} {r : ℝ} : (∀ x, 1 ≤ w x) → 0 < r → r ≤ 1 →
    (s.plug c (.spr w r)).rk = r ^ s.a
  rk_plug_ind_le (c w l r) : (s.plug c (.ind w l r)).rk ≤ max (r - l) 0
  rk_plug_ind (c) {w : NW → ℝ} {l r : ℝ} : l ≤ r → (∀ x, r - l ≤ w x) →
    (s.plug c (.ind w l r)).rk = r - l

structure AtomLaw : Prop extends s.PlugLaw where
  atom_le {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) :
    s.atom t A ≤ (s.board t A).full
  atom_free {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) :
    A.spr.mat = 0 → (∀ k i, (A.ind k).ask i = Signal.zero) → A.bg = Edges.zeroPkt →
    s.atom t A = (s.board t A).full
  atom_emb {I I' : Type} [Fintype I] [Fintype I'] {A : Atom I} {B : Atom I'} {f : I ↪ I'}
      (t' : I' ↪ ℕ) {e : AtomEmb f A B} : e.Preserving →
    s.atom t' B ≤ s.atom (f.trans t') A * (s.boardRest t' e).full
  atom_iso {I I' : Type} [Fintype I] [Fintype I'] {A : Atom I} {B : Atom I'} {f : I ↪ I'}
      (t : I ↪ ℕ) (t' : I' ↪ ℕ) {e : AtomEmb f A B} :
    Function.Surjective f → e.Full →
    s.atom t' B = (s.boardMap t t' e).map (s.atom t A)
  atom_split {I₁ I₂ I : Type} [Fintype I₁] [Fintype I₂] [Fintype I]
      {A₁ : Atom I₁} {A₂ : Atom I₂} {A : Atom I} {f₁ : I₁ ↪ I} {f₂ : I₂ ↪ I}
      (t : I ↪ ℕ) {e₁ : AtomEmb f₁ A₁ A} {e₂ : AtomEmb f₂ A₂ A} :
    AtomSplit e₁ e₂ → e₁.Preserving → e₂.Preserving →
    s.atom t A = s.atom (f₁.trans t) A₁ * s.atom (f₂.trans t) A₂
  atom_passive {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)
      {i j : A.K} : i ≠ j → IndPassive (A.ind i) → IndPassive (A.ind j) →
    A.bg.toFun i j = Packet.zero → ∀ p : Packet,
    s.atom t (A.plusBg (letI := Classical.decEq A.K; Edges.singlePkt i j p)) =
      s.atom t A ⊓ (s.anc t).full * s.passivePanel A i j p

def sweepPath (c s : ℝ) : ℝ := 1 + s * (c - 1)
def sweepRate (c s : ℝ) : ℝ := (c - 1) / sweepPath c s

def sweepPeel {J K : Type} [Finite J] [Finite K] (D : SeedC03.HMat (J ⊕ K))
    (q : J) (m c : ℝ) (b : SeedC03.QCol K) (C : SeedC03.HMat K) : Prop :=
  0 < c ∧ ∃ I : Type, ∃ _ : Fintype I, ∃ f : I ↪ J,
    (∀ j, j ∈ Set.range f ↔ j ≠ q) ∧ ∃ (A : SeedC03.HMat I) (B : SeedC03.QMat I (K ⊕ Unit))
      (C₀ : SeedC03.HMat (K ⊕ Unit)),
      hmatSelect (Sum.elim (Sum.inl ∘ f) (Sum.elim Sum.inr fun _ => Sum.inl q)) D =
        hmatBlock A B C₀ ∧
      A.PosDef ∧ m = hmatDetP A ∧ hmatSchur A B C₀ = hmatAug C b c

structure Calib : Prop where
  len_atom {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) :
    letI := A.spr.fin
    len (s.atom t A) = s.vol A.bg (A.raw s.a)
  len_ker_exitInd {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)
      (k : A.K) {l r : ℝ} :
    0 ≤ l → l ≤ r → r ≤ (A.ind k).h →
    ∃ f : s.N.Arr, Arr.On f (s.board t A) (s.board t A) ∧
      len (s.atom t A ⊓ f.ker) =
        letI := A.spr.fin
        s.vol A.bg (A.raw s.a - ((r - l) / s.a) • SeedC03.HMat.diagId {Sum.inr k})
  len_ker_exitSpr_le {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)
      (q : A.spr.J) {r m c : ℝ} {b : SeedC03.QCol A.K} {C : SeedC03.HMat A.K} :
    letI := A.spr.fin
    letI : Finite A.spr.J := A.spr.fin.finite
    r ∈ Set.Ioc (0 : ℝ) 1 → A.bg = Edges.zeroPkt →
    sweepPeel (A.raw s.a) (Sum.inr q) m c b C →
    ∃ f : s.N.Arr, Arr.On f (s.board t A) (s.board t A) ∧
      len (s.atom t A ⊓ f.ker) ≤
        m ^ s.a * ⨆ t' : Set.Icc (0 : ℝ) 1,
          sweepPath c t' ^ s.a *
            s.bareVol (hmatAug (C - (t' / sweepPath c t') • b.cov)
              ((sweepPath c t')⁻¹ • b) (sweepRate c t' - sweepRate r t'))

end Kit

private lemma rank_one_s {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] :
    (1 : D.Ob).rk = 1 := by
  change len (1 : D.Ob).full = 1; rw [Rectangle.full_one]; exact ProductLength.len_one

private lemma rank_mul_s {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength]
    (x y : D.Ob) : (x * y).rk = x.rk * y.rk := by
  change len (x * y).full = len x.full * len y.full
  rw [Rectangle.full_mul]; exact ProductLength.len_mul le_rfl le_rfl

private abbrev limSheet (W : Coh) [W.Core] [UPTheory] : Sheet :=
  upSheet nwUl (fun _ => cohN W)

private abbrev limTen (W : Coh) [W.Core] [UPTheory] : (limSheet W).Tensor :=
  instUPTensor (U := nwUl) (C := fun _ => cohN W)

/-- Canonical ultraproduct sheet structure pack pinned to `UPP.model` (`Cat/UP/{Algebra,Rectangle,Extras}`). -/
structure RoomLim (W : Coh) [W.Core] [UPTheory] where
  ab : (limSheet W).Ab
  rectangle : @Sheet.Rectangle (limSheet W) (limTen W)
  biexact : @Sheet.Biexact (limSheet W) (limTen W)
  complete : (limSheet W).Complete
  tag : @Sheet.Tag (limSheet W) (limTen W)
  rk_mul (X Y : (limSheet W).Ob) :
    Ob.rk ((limTen W).obMonoid.mul X Y) = Ob.rk X * Ob.rk Y
  rk_one : Ob.rk (limTen W).obMonoid.one = 1
  rect_cut_one :
    (model nwUl (fun _ => cohN W)).data.cut (fun _ => (1 : (cohN W).Cut)) =
      rectangle.cutMonoid.one
  rect_cut_mul {A B : NW → (cohN W).Cut} :
    UP.FitsCut nwUl A → UP.FitsCut nwUl B →
    (model nwUl (fun _ => cohN W)).data.cut (fun x => A x * B x) =
      rectangle.cutMonoid.mul ((model nwUl (fun _ => cohN W)).data.cut A)
        ((model nwUl (fun _ => cohN W)).data.cut B)
  tag_ob {X : NW → (cohN W).Ob} (r : ℝ) :
    UP.Fits nwUl X →
    (model nwUl (fun _ => cohN W)).data.ob (fun x => (X x).tag r) =
      tag.tagged ((model nwUl (fun _ => cohN W)).data.ob X) r
  tag_enter {X : NW → (cohN W).Ob} (r : ℝ) :
    UP.Fits nwUl X →
    (model nwUl (fun _ => cohN W)).data.arr (fun x => (X x).enter r) =
      tag.enter ((model nwUl (fun _ => cohN W)).data.ob X) r

/-- Faithful `C10.Room` built directly over real `RadcomMegaC07C08.cohN W` (`C10/Actual/Room.lean`). -/
structure Room (W : Coh) [W.Core] (G : QGroup) (a : ℕ) where
  Φ : CoreAction W G
  sky : Sky G a
  pos : 0 < a
  extra : ℕ ↪ ℝ
  fees : Fees
  toll : NW → Pulse → ℝ
  plug : NW → Hue → Plug → (cohN W).Ob
  retag : NW → Hue → Hue → Plug → (cohN W).Arr
  exit : NW → Hue → Plug → Plug → (cohN W).Arr
  atom {I : Type} [Fintype I] : NW → (I ↪ ℕ) → Atom I → (cohN W).Cut
  passive : NW → ℕ → ℕ → ℝ → ℝ → Packet → (cohN W).Cut
  query {I : Type} [Fintype I] : NW → (I ↪ ℕ) → Atom I → (I → Pulse) → W.G.Cut
  limExtra : ∀ [UPTheory], RoomLim W

namespace Room

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)

def due {I : Type} [Fintype I] (x : NW) (p : I → Pulse) : ℝ :=
  ∑ i, r.toll x (p i)

def kit (x : NW) : Kit where
  toFees := r.fees
  a := a
  pos := r.pos
  N := cohN W
  ab := inferInstance
  tensor := inferInstance
  rectangle := inferInstance
  biexact := inferInstance
  length := inferInstance
  ranked := inferInstance
  complete := inferInstance
  tag := inferInstance
  rk_mul := rank_mul_s
  rk_one := rank_one_s
  extra := r.extra
  plug := r.plug x
  retag := r.retag x
  exit := r.exit x
  atom := r.atom x
  passive := r.passive x
  vol := r.sky.spreadVol

def limit [UPTheory] : Kit where
  toFees := r.fees
  a := a
  pos := r.pos
  N := limSheet W
  ab := r.limExtra.ab
  tensor := limTen W
  rectangle := r.limExtra.rectangle
  biexact := r.limExtra.biexact
  length := inferInstance
  ranked := inferInstance
  complete := r.limExtra.complete
  tag := r.limExtra.tag
  rk_mul := r.limExtra.rk_mul
  rk_one := r.limExtra.rk_one
  extra := r.extra
  plug c p := (model nwUl (fun _ => cohN W)).data.ob (fun x => (r.kit x).plug c p)
  retag c d p := (model nwUl (fun _ => cohN W)).data.arr (fun x => (r.kit x).retag c d p)
  exit c p q := (model nwUl (fun _ => cohN W)).data.arr (fun x => (r.kit x).exit c p q)
  atom t A := (model nwUl (fun _ => cohN W)).data.cut (fun x => (r.kit x).atom t A)
  passive k l b b' p := (model nwUl (fun _ => cohN W)).data.cut (fun x => (r.kit x).passive k l b b' p)
  vol := r.sky.spreadVol

structure QueryLaw : Prop where
  atoms (x) : (r.kit x).AtomLaw
  toll_nonneg (x p) : 0 ≤ r.toll x p
  toll_zero (x) : r.toll x Pulse.zero = 0
  toll_rt (x) (p : Pulse) (z : Z G) : r.toll x (p.rt z) = z.R * r.toll x p
  indFee_eq (σ x) : r.fees.indFee σ x = r.toll x (σ.val x)
  query_le {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (p) :
    r.query x t A p ≤ (cohNuEta W).cut ((r.kit x).atom t A)
  query_zero {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) :
    r.query x t A (fun _ => Pulse.zero) = (cohNuEta W).cut ((r.kit x).atom t A)
  query_code {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (p) :
    r.Φ.Code ((r.kit x).board t A).1 (r.query x t A p)
  query_tr {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (p z) :
    r.Φ.tr ((r.kit x).board t A).1 (r.query x t A p) z =
      r.query x t A (fun i => (p i).rt z)
  query_emb {I I' : Type} [Fintype I] [Fintype I']
      {A : Atom I} {B : Atom I'} {f : I ↪ I'} (x) (t' : I' ↪ ℕ) (p)
      {e : AtomEmb f A B} : e.Preserving →
    r.query x t' B p ≤
      r.query x (f.trans t') A (p ∘ f) * ((cohNuEta W).ob ((r.kit x).boardRest t' e)).full
  query_iso {I I' : Type} [Fintype I] [Fintype I']
      {A : Atom I} {B : Atom I'} {f : I ↪ I'}
      (x) (t : I ↪ ℕ) (t' : I' ↪ ℕ) (p) {e : AtomEmb f A B} :
    Function.Surjective f → e.Full →
    r.query x t' B p =
      ((cohNuEta W).arr ((r.kit x).boardMap t t' e)).map (r.query x t A (p ∘ f))
  query_split {I₁ I₂ I : Type} [Fintype I₁] [Fintype I₂] [Fintype I]
      {A₁ : Atom I₁} {A₂ : Atom I₂} {A : Atom I} {f₁ : I₁ ↪ I} {f₂ : I₂ ↪ I}
      (x) (t : I ↪ ℕ) (p) {e₁ : AtomEmb f₁ A₁ A} {e₂ : AtomEmb f₂ A₂ A} :
    AtomSplit e₁ e₂ → e₁.Preserving → e₂.Preserving →
    r.query x t A p =
      r.query x (f₁.trans t) A₁ (p ∘ f₁) * r.query x (f₂.trans t) A₂ (p ∘ f₂)

structure TrialLaw : Prop where
  query_pressure {ι I : Type} [Fintype ι] [Fintype I]
      (x) (t : I ↪ ℕ) {A B : Atom I} {v : Ind I} {k : ℕ} (g : AtomGrow A B v k)
      (q : I → Pulse) (hq : ∀ i, (v.ask i).val x = q i)
      (Y : (cohN W).Ob) (p : Pens ι (cohN W).Cut)
      (ht : ∀ i, p.tgt i ≤
        let b : (cohN W).Ob := (r.kit x).board t A
        (b * Y).full)
      {lo : ι → ℝ} (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i + p.w i ≤ v.h) :
    let b : (cohN W).Ob := (r.kit x).board t A
    ((W.D (b * Y).1).restrict
        (· ≤ r.query x t A q * ((cohNuEta W).ob Y).full)).P
        (p.map (cohNuEta W).cut) (v.b + r.due x q) =
      len ((r.kit x).trial b Y v k ((r.kit x).atom t B) p lo)

structure Secants [UPTheory] : Prop where
  query_loss {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I)
      (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ p : I → Pulse, (∀ i, ‖(p i).q‖ ≤ C) →
      (∀ i, p i ≠ Pulse.zero → K ≤ (p i).offset) →
      len ((r.kit x).atom t A) - len (r.query x t A p) < ε
  query_len {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) (σ : I → Signal) :
    Tendsto (fun x => len (r.query x t A fun i => (σ i).val x))
      nwUl (𝓝 (len (r.limit.atom t A)))
  query_secant {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) (σ : I → Signal)
      (q : SeedC03.QCol I) (hq : ∀ i, q i () = signalQ (σ i))
      {s c : ℝ} (hs : 0 < s)
      (hc :
        letI := A.spr.fin
        letI : Finite A.spr.J := A.spr.fin.finite
        let zIS : SeedC03.QMat I A.spr.J :=
          SeedC03.QMat.of (fun _ _ => 0) ⟨∅, ∅, fun _ _ h => (h rfl).elim⟩
        let zK : SeedC03.QMat (I ⊕ A.spr.J) A.K :=
          SeedC03.QMat.of (fun _ _ => 0) ⟨∅, ∅, fun _ _ h => (h rfl).elim⟩
        c < -((r.limit.vol A.bg (A.raw a +
          hmatBlock (hmatBlock (s • q.cov) zIS (0 : SeedC03.HMat A.spr.J))
            zK (0 : SeedC03.HMat A.K)) -
        r.limit.vol A.bg (A.raw a)) / s)) :
    ∀ᶠ x in (nwUl : Filter NW),
      let p := fun i => (σ i).val x
      let U := r.query x t A p
      c < W.deg ((r.kit x).board t A).1 U + r.due x p * len U

/-- Full `C10.Room.Good` verbatim (`C10/Actual/RoomGood.lean:64`). -/
structure Good [UPTheory] : Prop extends r.QueryLaw, r.TrialLaw, r.Secants where
  skyLaw : r.sky.MatrixLaw
  atomLaw : r.limit.AtomLaw
  calib : r.limit.Calib

end Room

end C10

/-! ## 3. Faithful `C09.Spine` verbatim (`C09/Spine.lean`) -/

namespace C09

class Spine [EvalTheory] [UPTheory] : Prop where
  room {E : SeedEcTower.Curve} {a : ℕ} (ha : 0 < a) (hord : HasOrder E.a E.b a)
      {W : Coh} [W.Here] [W.Dense] [W.Trimmed] [Monster W]
      [W.Scaled] [W.TorComplete]
      {P : GoodSet} {G : QGroup} (hG : G.Full)
      {R : Rotation (W.evalBase P) G}
      (htrace : R.Trace (curveTr E))
      (hready : ∃ F : PhaseRF W P G, F.Ready R) :
    HasTapes (rotor R) ∧
    ∃ r : C10.Room W G a, r.Φ = (rotor R).action ∧ r.Good

end C09

end Conjectures.Bsd.PatchC09C13Faithful
