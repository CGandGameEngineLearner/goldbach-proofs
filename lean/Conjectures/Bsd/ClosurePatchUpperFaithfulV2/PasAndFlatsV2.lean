import Mathlib
import Conjectures.Bsd.ClosureExportHwCoreMega
import Conjectures.Bsd.ClosureExportRcSqVfMega

/-!
Faithful zero-command v2 repairs for two refuted Upper Mega targets:
1. PasCockpitBoardPackV2 (fixes the non-associative swap-addition counterexample
   in Conjectures.Cuts.Refute5efbfa4ebe31823beb5f7cfc against RcSqVfMega.Pas).
   Source: OAI/NumberTheory/RankCircuits/Pas/{Cockpit/Deck,Board/Dust,Board/Pass,Pack/Switch}.lean.
2. FlatsStampDeployBarrierV2 (fixes the degenerate Unit and E = 0 counterexample
   in Conjectures.Cuts.Refute9de72aa48bbb7e14c3cce89d against HwCoreMega.Flats).
   Source: OAI/NumberTheory/HeckeWeil/Flats/{Scale,TripSpec,StampSpec,TaskSpec,Goal}.lean.

Attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
No extra declarations of proof or typeclass kind appear in this module.
-/

noncomputable section

namespace Conjectures.Bsd.PatchUpperFaithfulV2.V2

open Filter Real
open scoped Classical

/-! ## Repair 1: PasCockpitBoardPackV2 (full ring laws) -/

structure LocalRingV2 where
  Mat : Type
  zero : Mat
  one : Mat
  add : Mat → Mat → Mat
  neg : Mat → Mat
  mul : Mat → Mat → Mat
  Ok : Mat → Prop
  ok_zero : Ok zero
  ok_one : Ok one
  ok_add : ∀ {A B}, Ok A → Ok B → Ok (add A B)
  ok_neg : ∀ {A}, Ok A → Ok (neg A)
  ok_mul : ∀ {A B}, Ok A → Ok B → Ok (mul A B)
  sum_assoc : ∀ A B C, add (add A B) C = add A (add B C)
  sum_comm : ∀ A B, add A B = add B A
  zero_sum : ∀ A, add zero A = A
  sum_zero : ∀ A, add A zero = A
  neg_sum : ∀ A, add (neg A) A = zero
  sum_neg : ∀ A, add A (neg A) = zero
  mul_assoc : ∀ A B C, mul (mul A B) C = mul A (mul B C)
  one_mul : ∀ A, mul one A = A
  mul_one : ∀ A, mul A one = A
  left_distrib : ∀ A B C, mul A (add B C) = add (mul A B) (mul A C)
  right_distrib : ∀ A B C, mul (add A B) C = add (mul A C) (mul B C)
  zero_mul : ∀ A, mul zero A = zero
  mul_zero : ∀ A, mul A zero = zero

def LocalRingV2.UnitLocal (L : LocalRingV2) (A : L.Mat) : Prop :=
  L.Ok A ∧ ∃ B : L.Mat, L.Ok B ∧ L.mul A B = L.one ∧ L.mul B A = L.one

structure EndRingV2 where
  EndT : Type
  zero : EndT
  one : EndT
  add : EndT → EndT → EndT
  neg : EndT → EndT
  mul : EndT → EndT → EndT
  sum_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  sum_comm : ∀ x y, add x y = add y x
  zero_sum : ∀ x, add zero x = x
  sum_zero : ∀ x, add x zero = x
  neg_sum : ∀ x, add (neg x) x = zero
  sum_neg : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  zero_mul : ∀ x, mul zero x = zero
  mul_zero : ∀ x, mul x zero = zero

structure DeckHomV2 (L : LocalRingV2) (E : EndRingV2) where
  spin : L.Mat → E.EndT
  spin_one : spin L.one = E.one
  spin_add : ∀ {A B}, L.Ok A → L.Ok B → spin (L.add A B) = E.add (spin A) (spin B)
  spin_mul : ∀ {A B}, L.Ok A → L.Ok B → spin (L.mul A B) = E.mul (spin A) (spin B)

def EndDustV2 {E : EndRingV2} (R : E.EndT → E.EndT → Prop) : Prop :=
  (∀ x, R x x) ∧
  (∀ {x y}, R x y → R y x) ∧
  (∀ {x y z}, R x y → R y z → R x z) ∧
  (∀ {x y} z, R x y → R (E.mul z x) (E.mul z y)) ∧
  (∀ {x y} z, R x y → R (E.mul x z) (E.mul y z)) ∧
  (∀ {x y} z, R x y → R (E.add z x) (E.add z y)) ∧
  (∀ {x y} z, R x y → R (E.add x z) (E.add y z))

structure BoardPassDataV2 (E : EndRingV2) where
  Dust : E.EndT → E.EndT → Prop
  dust_law : EndDustV2 Dust
  seatPass : E.EndT
  seatDiff : E.EndT
  seatMaskOk : E.EndT
  cancel_ok : Dust (E.mul seatPass seatDiff) E.one

structure PackSwitchDataV2 (α β : Type) where
  size : ℕ
  switchEquiv : Fin size ≃ Fin size
  encode : (Fin size → α) → (Fin size → β)
  decode : (Fin size → β) → (Fin size → α)
  left_inv : ∀ x, decode (encode x) = x
  right_inv : ∀ y, encode (decode y) = y

def DeckUnitMulTheoryV2 : Prop :=
  ∀ {L : LocalRingV2} {E : EndRingV2} (K : DeckHomV2 L E),
    K.spin L.zero = E.zero ∧
    (∀ {A}, L.Ok A → K.spin (L.neg A) = E.neg (K.spin A)) ∧
    (∀ {A B}, L.Ok A → L.Ok B →
      K.spin (L.add A (L.neg B)) = E.add (K.spin A) (E.neg (K.spin B))) ∧
    (∀ {A B}, L.Ok A → L.Ok B →
      K.spin (L.mul A B) = E.mul (K.spin A) (K.spin B) ∧
      (E.mul (K.spin A) (K.spin B) = E.one →
        ∀ u v, E.mul u (K.spin A) = E.mul v (K.spin A) → u = v) ∧
      (E.mul (K.spin B) (K.spin A) = E.one →
        ∀ u v, E.mul (K.spin A) u = E.mul (K.spin A) v → u = v)) ∧
    (∀ {A}, L.UnitLocal A →
      ∃ B : L.Mat, L.Ok B ∧
        E.mul (K.spin A) (K.spin B) = E.one ∧
        E.mul (K.spin B) (K.spin A) = E.one)

def BoardDustPassTheoryV2 : Prop :=
  ∀ {E : EndRingV2} (B : BoardPassDataV2 E) {f g p q : E.EndT},
    B.Dust (E.mul p q) E.one → B.Dust (E.mul f p) (E.mul g p) → B.Dust f g

def PackSwitchTheoryV2 : Prop :=
  ∀ {α β : Type} (P : PackSwitchDataV2 α β),
    Function.Bijective P.encode ∧ Function.Bijective P.decode

def PasCockpitBoardPackV2Body : Prop :=
  DeckUnitMulTheoryV2 ∧ BoardDustPassTheoryV2 ∧ PackSwitchTheoryV2

def PasCockpitBoardPackV2 : Prop :=
  ∀ [Conjectures.Bsd.RcSqVfMega.Pas.BoardAPI], PasCockpitBoardPackV2Body

/-! ## Repair 2: FlatsStampDeployBarrierV2 (full parameter tower and soundness) -/

def flatsGap : ℕ := 1000000000000000000

/-- Non-reducible natural wrapper matching HeckeWeil/Flats/Oom/Arithmetic.lean:15. -/
def shieldV2 (n : ℕ) : ℕ :=
  (Classical.choice (show Nonempty { x : ℕ // x = n } from ⟨⟨n, rfl⟩⟩)).val

/-- Full exponential parameter tower matching HeckeWeil/Flats/Scale.lean. -/
structure FlatsScaleV2 where
  k : ℕ
  M : ℕ
  R0 : ℕ
  R : ℕ
  dS : ℕ
  S : ℕ
  dp : ℕ
  dJ : ℕ
  dH : ℕ
  dT : ℕ
  r0 : ℕ
  r : ℕ
  s : ℕ
  p : ℕ
  J : ℕ
  H : ℕ
  T : ℕ
  h : ℕ
  P : ℕ
  E : ℕ
  q : ℕ
  k_upper : k ≤ M
  k_lower : 1 ≤ k
  M_lower : flatsGap ≤ M
  R0_lower : flatsGap * M ≤ R0
  R_lower : flatsGap * R0 ≤ R
  dS_lower : flatsGap * R ≤ dS
  S_eq : S = 2 ^ dS
  S_lower : flatsGap * dS ≤ S
  dp_eq : dp = M * S
  dp_lower : flatsGap * S ≤ dp
  dJ_eq : dJ = S ^ 2
  dJ_lower : flatsGap * dp ≤ dJ
  dH_eq : dH = 10 * dJ
  dT_eq : dT = S ^ 4
  dT_lower : flatsGap * dJ ≤ dT
  r0_eq : r0 = 2 ^ R0
  r_eq : r = 2 ^ R
  s_eq : s = 2 ^ S
  p_eq : p = 2 ^ dp
  J_eq : J = 2 ^ dJ
  H_eq : H = 2 ^ dH
  T_eq : T = 2 ^ dT
  h_eq : h = p ^ shieldV2 10000
  h_lower : flatsGap * dT ≤ h
  P_eq : P = 2 ^ h * h / s ^ 4
  E_eq : E = T * P
  q_eq : q = H / p ^ 20

/-- Iterated four-quantifier largeness matching HeckeWeil/Flats/Scale.lean. -/
def LargeV2 (k : ℕ) (Q : FlatsScaleV2 → Prop) : Prop :=
  ∀ᶠ M in atTop, ∀ᶠ R0 in atTop, ∀ᶠ R in atTop, ∀ᶠ dS in atTop,
  ∀ c : FlatsScaleV2,
    c.k = k → c.M = M → c.R0 = R0 → c.R = R → c.dS = dS → Q c

def fullPriceV2 (c : FlatsScaleV2) : ℕ := 2 * c.k * c.E
def speedSaveV2 (c : FlatsScaleV2) : ℕ := c.E / c.r ^ shieldV2 100
def tripSaveV2 (c : FlatsScaleV2) : ℕ := c.E / c.r ^ shieldV2 500
def taskCostV2 (c : FlatsScaleV2) : ℕ := c.E / c.J ^ 9
def quotaV2 (c : FlatsScaleV2) : ℕ := c.T ^ 2 - c.T ^ 2 / c.r ^ shieldV2 1100
def maxInputsV2 (c : FlatsScaleV2) : ℕ := c.p ^ shieldV2 128
def keyBitsV2 (c : FlatsScaleV2) : ℕ := c.p ^ shieldV2 512
def stateBitsV2 (c : FlatsScaleV2) : ℕ := c.p ^ shieldV2 4096
def hardwareV2 (w b B : ℕ) : ℕ :=
  B * (1 + w + b) * (1 + Nat.clog 2 (w + b)) ^ shieldV2 100

/-- Simple explicit Boolean fan-in-2 gate circuits for faithful gate bounds. -/
inductive BoolCircuit (n : ℕ) : Type
  | const (b : Bool)
  | var (i : Fin n)
  | neg (a : BoolCircuit n)
  | conj (a b : BoolCircuit n)
  | disj (a b : BoolCircuit n)

def BoolCircuit.size {n : ℕ} : BoolCircuit n → ℕ
  | .const _ => 1
  | .var _ => 0
  | .neg a => a.size + 1
  | .conj a b => a.size + b.size + 1
  | .disj a b => a.size + b.size + 1

def BoolCircuit.eval {n : ℕ} (x : Fin n → Bool) : BoolCircuit n → Bool
  | .const b => b
  | .var i => x i
  | .neg a => !(a.eval x)
  | .conj a b => a.eval x && b.eval x
  | .disj a b => a.eval x || b.eval x

def HasGates {α β : Type} (f : α → β) (budget : ℕ) : Prop :=
  ∃ (n m : ℕ) (enc : α → Fin n → Bool) (dec : (Fin m → Bool) → β)
    (circ : Fin m → BoolCircuit n),
    (∀ x, dec (fun j => (circ j).eval (enc x)) = f x) ∧
    (∑ j : Fin m, (circ j).size) ≤ budget

abbrev FlatsBits (n : ℕ) := Conjectures.Bsd.HwCoreMega.Flats.Bits n
abbrev FlatsTip (k : ℕ) := Conjectures.Bsd.HwCoreMega.Flats.Tip k
abbrev FlatsPoint (k : ℕ) := Conjectures.Bsd.HwCoreMega.Flats.Point k

def TripV2 (c : FlatsScaleV2) : Prop :=
  ∃ n ≤ c.E, c.E ≤ n + c.E / c.r ^ shieldV2 900 ∧
  ∃ (A : Type) (_ : Finite A), Nat.card A = 2 ^ n ∧
  ∃ d : (FlatsTip c.k → A) → ℚ,
    (∀ x, Conjectures.Bsd.HwCoreMega.Flats.Near (c.r * c.E)
      (Conjectures.Bsd.HwCoreMega.Flats.returnRail x) (d x)) ∧
    (∀ x, |d x| ≤ (2 : ℚ) ^ (c.E * c.s ^ shieldV2 500)) ∧
    Conjectures.Bsd.HwCoreMega.Flats.Paid
      (Conjectures.Bsd.HwCoreMega.Flats.railView c.k A) d
      ((fullPriceV2 c : ℝ) - (tripSaveV2 c : ℝ))

def BarrierAPIV2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Conjectures.Bsd.HwCoreMega.Flats.EucFlat k →
    LargeV2 k (fun c => ¬ TripV2 c)

structure FlatsProcessorV2 (c : FlatsScaleV2) where
  start : FlatsBits (stateBitsV2 c)
  query : FlatsBits (stateBitsV2 c) → Option (Fin (maxInputsV2 c) × Fin c.q)
  step : FlatsBits (stateBitsV2 c) → Bool → FlatsBits (stateBitsV2 c)
  finish : FlatsBits (stateBitsV2 c) → SignType

def FlatsProcessorV2.run {c : FlatsScaleV2} (proc : FlatsProcessorV2 c)
    (x : Fin (maxInputsV2 c) → FlatsBits c.q) (st : FlatsBits (stateBitsV2 c)) :
    FlatsBits (stateBitsV2 c) :=
  proc.step st ((proc.query st).elim false fun ij => x ij.1 ij.2)

def FlatsProcessorV2.eval {c : FlatsScaleV2} (proc : FlatsProcessorV2 c)
    (arity : ℕ) (x : Fin (maxInputsV2 c) → FlatsBits c.q) : SignType :=
  proc.finish ((proc.run x)^[8 * arity * c.q] proc.start)

abbrev FlatsPageV2 (c : FlatsScaleV2) := Fin (2 * c.k)
abbrev FlatsAddrV2 (c : FlatsScaleV2) := Fin c.T
abbrev FlatsExteriorV2 (c : FlatsScaleV2) := FlatsPageV2 c × FlatsAddrV2 c → FlatsBits c.q
abbrev FlatsScratchV2 (c : FlatsScaleV2) := FlatsPageV2 c × FlatsAddrV2 c → FlatsBits c.q
abbrev FlatsSettingV2 (c : FlatsScaleV2) := FlatsBits c.q
abbrev FlatsSocketV2 (c : FlatsScaleV2) := FlatsPageV2 c × FlatsAddrV2 c → FlatsBits c.q
abbrev FlatsWorkerV2 (c : FlatsScaleV2) := FlatsSettingV2 c × FlatsSocketV2 c → ℚ

def fetchV2 {c : FlatsScaleV2} (x : FlatsExteriorV2 c) (u : FlatsScratchV2 c)
    (pg : FlatsPageV2 c) (ad : FlatsAddrV2 c) : FlatsBits c.q :=
  fun i => Bool.xor (x (pg, ad) i) (u (pg, ad) i)

def FlatsTaggableV2 (c : FlatsScaleV2) (w : FlatsWorkerV2 c) : Prop :=
  ∀ s : FlatsSettingV2 c, ∀ x : FlatsSocketV2 c, |w (s, x)| ≤ (2 : ℚ) ^ c.h

structure FlatsJobV2 (c : FlatsScaleV2) where
  size : Fin (maxInputsV2 c)
  key : FlatsBits (keyBitsV2 c)
  src : Fin (maxInputsV2 c) → FlatsPageV2 c × FlatsAddrV2 c

def FlatsJobV2.uses {c : FlatsScaleV2} (j : FlatsJobV2 c) (pg : FlatsPageV2 c) : ℕ :=
  ∑ i : Fin (maxInputsV2 c), if i ≤ j.size ∧ (j.src i).1 = pg then 1 else 0

def FlatsJobV2.eval {c : FlatsScaleV2} (j : FlatsJobV2 c)
    (dict : Fin (maxInputsV2 c) → FlatsBits (keyBitsV2 c) → FlatsProcessorV2 c)
    (x : FlatsExteriorV2 c) (u : FlatsScratchV2 c) : SignType :=
  (dict j.size j.key).eval (j.size.val + 1) fun i =>
    if i ≤ j.size then fetchV2 x u (j.src i).1 (j.src i).2 else fun _ => false

structure FlatsRosterV2 (c : FlatsScaleV2) (n : ℕ) where
  jobs : Fin n → FlatsJobV2 c
  exponent : ℤ
  exp_bound : |exponent| ≤ (c.h : ℤ)

def FlatsRosterV2.eval {c : FlatsScaleV2} {n : ℕ} (r : FlatsRosterV2 c n)
    (dict : Fin (maxInputsV2 c) → FlatsBits (keyBitsV2 c) → FlatsProcessorV2 c)
    (x : FlatsExteriorV2 c) : ℚ :=
  (2 : ℚ) ^ r.exponent *
    ∑ u : FlatsScratchV2 c, ∏ i : Fin n, ((r.jobs i).eval dict x u : ℚ)

structure FlatsTasksV2 (c : FlatsScaleV2) where
  dictionary : Fin (maxInputsV2 c) → FlatsBits (keyBitsV2 c) → FlatsProcessorV2 c
  n : ℕ
  small : n ≤ taskCostV2 c
  bits : ℕ
  short : bits ≤ taskCostV2 c
  plan : FlatsBits bits → Option (FlatsRosterV2 c n)
  gates : HasGates plan (taskCostV2 c)
  uses : ∀ (b : FlatsBits bits) (r : FlatsRosterV2 c n) (x : FlatsExteriorV2 c) (pg : FlatsPageV2 c),
    plan b = some r → r.eval dictionary x ≠ 0 →
      (∑ i : Fin n, (r.jobs i).uses pg) ≤ quotaV2 c

def FlatsTasksV2.eval {c : FlatsScaleV2} (t : FlatsTasksV2 c) (x : FlatsExteriorV2 c) : ℚ :=
  ∑ b : FlatsBits t.bits, (t.plan b).elim 0 fun r => r.eval t.dictionary x

structure FlatsPlanV2 (c : FlatsScaleV2) where
  bits : ℕ
  small : bits ≤ taskCostV2 c
  eval : FlatsWorkerV2 c → FlatsExteriorV2 c → ℚ

def DeployV2 (c : FlatsScaleV2) : Prop :=
  ∃ w : FlatsWorkerV2 c, FlatsTaggableV2 c w ∧
    ∀ t : FlatsTasksV2 c, ∃ pl : FlatsPlanV2 c, ∀ x : FlatsExteriorV2 c, t.eval x = pl.eval w x

def DeployAPIV2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → LargeV2 k DeployV2

structure StampFormV2 (S A : Type) {D : Type} (d : D → ℕ) (w b : ℕ) where
  valid : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Key A w b → Prop
  sign : S → Conjectures.Bsd.HwCoreMega.Flats.Stamp.Key A w b →
    Conjectures.Bsd.HwCoreMega.Flats.Stamp.Pins d → (A → FlatsBits w) → SignType

def StampFormV2.digit {S A D : Type} {d : D → ℕ} {w b : ℕ}
    (F : StampFormV2 S A d w b)
    (k : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Key A w b)
    (x : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Pins d)
    (y : ∀ a : A, FlatsBits (k.width a).val) (s : S) : SignType :=
  F.sign s k x (Conjectures.Bsd.HwCoreMega.Flats.Stamp.pad y)

def StampFormV2.ticket {S A D : Type} [Fintype S] [Fintype A] {d : D → ℕ} {w b : ℕ}
    (F : StampFormV2 S A d w b)
    (k : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Key A w b)
    (x : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Pins d) : ℚ :=
  (2 : ℚ) ^ k.exponent *
    ∑ y : (∀ a : A, FlatsBits (k.width a).val),
      ∏ s : S, (F.digit k x y s : ℚ)

/-- Full Stamp.Sound including total, balance, locality, widths, mark, price, and gate bounds. -/
structure StampSoundV2 (M : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Market)
    {D : Type} [Fintype D]
    (r : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Request M.S D)
    (N L H B w b : ℕ) (F : StampFormV2 M.S M.A r.width w b) : Prop where
  total : ∀ x : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Pins r.width,
    letI := M.finS
    letI := M.finA
    (∑ᶠ k : {k : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Key M.A w b // F.valid k},
      F.ticket k.val x) = Conjectures.Bsd.HwCoreMega.Flats.Stamp.ask x
  balance : ∀ x : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Pins r.width,
    letI := M.finS
    letI := M.finA
    ∀ [Fintype {k : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Key M.A w b // F.valid k}],
      Conjectures.Bsd.HwCoreMega.Flats.Balance L H (N * r.mass)
        (fun k : {k // F.valid k} => k.val.lo.val)
        (fun k : {k // F.valid k} => k.val.hi.val)
        (fun k : {k // F.valid k} => F.ticket k.val x)
  locality : ∀ (s : M.S) (k : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Key M.A w b),
    F.valid k →
    ∀ (x x' : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Pins r.width)
      (y y' : ∀ a : M.A, FlatsBits (k.width a).val),
      (∀ i t, r.edge i t = s → x i t = x' i t) →
      (∀ a t, M.edge a t = s → y a = y' a) →
      F.digit k x y s = F.digit k x' y' s
  widths : ∀ k, F.valid k →
    letI := M.finA
    (∑ a : M.A, (k.width a).val) ≤ N * r.mass
  mark : ∀ k, F.valid k → Conjectures.Bsd.HwCoreMega.Flats.Stamp.marked M k ≤ r.mark
  price : ∀ k, F.valid k → ∀ z : ℝ, Conjectures.Bsd.HwCoreMega.Flats.Stamp.Quote M r z →
    Conjectures.Bsd.HwCoreMega.Flats.Stamp.charges M k ≤
      z + (M.ε : ℝ) * r.mass + (N : ℝ) * ((k.lo.val : ℝ) + (k.hi.val : ℝ)) + (B : ℝ)
  test_gates : HasGates F.valid (hardwareV2 w b B)
  sign_gates : ∀ s : M.S, HasGates
    (fun pt : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Key M.A w b ×
      Conjectures.Bsd.HwCoreMega.Flats.Stamp.Pins r.width × (M.A → FlatsBits w) =>
      F.sign s pt.1 pt.2.1 pt.2.2) (hardwareV2 w b B)

def StampOffersV2 (M : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Market)
    (D : Type) [Fintype D] (N L H B : ℕ) : Prop :=
  ∀ (r : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Request M.S D) (w b : ℕ),
    N * r.mass ≤ w → B * r.mass ≤ b →
    ∃ F : StampFormV2 M.S M.A r.width w b, StampSoundV2 M r N L H B w b F

def StampAPIV2 : Prop :=
  ∀ M : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Market, ∃ N : ℕ, 0 < N ∧
    ∀ (D : Type) [Fintype D] (L H : ℕ), 0 < L → 0 < H →
      ∃ B : ℕ, 0 < B ∧ StampOffersV2 M D N L H B

def FlatsStampDeployBarrierV2 : Prop :=
  Conjectures.Bsd.HwCoreMega.Flats.FlatsSpecAPI ∧
  StampAPIV2 ∧
  DeployAPIV2 ∧
  BarrierAPIV2

end Conjectures.Bsd.PatchUpperFaithfulV2.V2
