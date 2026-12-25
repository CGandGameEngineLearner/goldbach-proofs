import Mathlib
import Conjectures.Bsd.ClosureUpperFlatsV1
import Conjectures.Bsd.ClosurePatchUpperFaithfulV3.EViewPaidV3
import Conjectures.Bsd.ClosureShaFlatsIndstepV1.ScaleIfaces

/-!
Pure signature-only Stamp, Speed (Box/Pair/Radix), Goal APIs, and the 6 coarse
on-spine public task propositions for `P443FlatsIndStepProp` (carrier prime 607).

Reuses verbatim already-merged modules on `goldbach-official-mirror`:
- `Conjectures.Bsd.ClosureUpperFlatsV1`
  (`TensorPriceLawsProp`, `EucFlatOAI`, `EucFrameAPI`, `EucMeshAPI`, `NoTripOfEucFlatOAIProp`)
- `Conjectures.Bsd.ClosurePatchUpperFaithfulV3.EViewPaidV3`
  (`EViewV3`, `PointV3`, `PaidV3`, `NearV3`, `EntV3`, `BalanceV3`, `TipV3`, `poleV3`,
   `railViewV3`, `returnRailV3`)

Zero theorems, zero lemmas, zero proof bodies, zero custom tactics, zero custom sugar.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/HeckeWeil/Flats/StampSpec.lean
- OAI/NumberTheory/HeckeWeil/Flats/Stamp.lean
- OAI/NumberTheory/HeckeWeil/Flats/Speed/{Bank,Compact,Run,Twin,Common,BoxSpec,RadixSpec}.lean
- OAI/NumberTheory/HeckeWeil/Flats/Speed/{Box,Assemble}.lean
- OAI/NumberTheory/HeckeWeil/Flats/Press/{FeedbackAPI,Result}.lean
- OAI/NumberTheory/HeckeWeil/Flats/Diag/Close.lean
- OAI/NumberTheory/HeckeWeil/Flats/Goal.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1

open scoped Classical
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice (Price)
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1

/-! ## 1. Stamp Market Specification (OAI StampSpec.lean) -/

namespace Stamp

structure Market where
  S : Type
  A : Type
  [finS : Fintype S]
  [finA : Fintype A]
  edge : A → Bool → S
  cost : A → ℚ
  nn : ∀ a, 0 ≤ cost a
  size : 2 ≤ Fintype.card S
  connected : ∀ (P : S → Prop),
    (∀ a, 0 < cost a → (P (edge a false) ↔ P (edge a true))) →
    ∀ x y, P x → P y
  ε : ℚ
  pos : 0 < ε

instance (M : Market) : Fintype M.S := M.finS
instance (M : Market) : Fintype M.A := M.finA

structure Request (S D : Type) where
  edge : D → Bool → S
  width : D → ℕ
  mark : ℕ

def Request.mass {S D : Type} [Fintype D] (r : Request S D) : ℕ :=
  (∑ i, r.width i) + r.mark

abbrev Pins {D : Type} (w : D → ℕ) := ∀ i, Bool → Bits (w i)

def ask {D : Type} {w : D → ℕ} (x : Pins w) : ℚ :=
  if ∀ i, x i false = x i true then 1 else 0

def distOn {S : Type} (p : Price ℚ S) (e : Bool → S) : ℝ :=
  p.d (e false) (e true)

def Quote {D : Type} (M : Market) [Fintype D] (r : Request M.S D) (z : ℝ) : Prop :=
  0 ≤ z ∧ ∀ (p : Price ℚ M.S) (y : ℝ), 0 ≤ y →
    (∀ a, 0 < M.cost a → distOn p (M.edge a) ≤ M.cost a) →
    (∀ a, M.cost a = 0 → distOn p (M.edge a) ≤ y) →
    ∑ i, r.width i * distOn p (r.edge i) ≤ z + r.mark * y

structure Key (A : Type) (w b : ℕ) where
  width : A → Fin (w + 1)
  exponent : Signed b
  lo : Fin (b + 1)
  hi : Fin (b + 1)

def keyEquiv (A : Type) (w b : ℕ) :
    Key A w b ≃ (A → Fin (w + 1)) × Signed b × Fin (b + 1) × Fin (b + 1) where
  toFun k := (k.width, k.exponent, k.lo, k.hi)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv k := by cases k; rfl
  right_inv p := by cases p; rfl

instance (A : Type) (w b : ℕ) : Bus (Key A w b) := Bus.equiv (keyEquiv A w b)
instance (A : Type) [Finite A] (w b : ℕ) : Finite (Bus.Pin (Key A w b)) :=
  inferInstanceAs
    (Finite (Bus.Pin ((A → Fin (w + 1)) × Signed b × Fin (b + 1) × Fin (b + 1))))
instance (A : Type) [Finite A] (w b : ℕ) : Fintype (Key A w b) :=
  letI := Fintype.ofFinite A
  Fintype.ofEquiv _ (keyEquiv A w b).symm

abbrev Load {A : Type} {w b : ℕ} (k : Key A w b) :=
  ∀ a, Bits (k.width a).val

def pad {A : Type} {w b : ℕ} {k : Key A w b} (y : Load k) : A → Bits w :=
  fun a i => if h : i.val < (k.width a).val then y a ⟨i.val, h⟩ else false

structure Form {D : Type} (S A : Type) (d : D → ℕ) (w b : ℕ) where
  valid : Key A w b → Prop
  sign : S → Key A w b → Pins d → (A → Bits w) → SignType

namespace Form

def digit {D S A : Type} {d : D → ℕ} {w b : ℕ}
    (F : Form S A d w b) (k : Key A w b) (x : Pins d) (y : Load k) (s : S) : SignType :=
  F.sign s k x (pad y)

def ticket {D S A : Type} {d : D → ℕ} {w b : ℕ}
    (F : Form S A d w b) [Fintype S] [Fintype A] (k : Key A w b) (x : Pins d) : ℚ :=
  2 ^ k.exponent.val * ∑ y : Load k, ∏ s, (F.digit k x y s : ℚ)

abbrev Choice {D S A : Type} {d : D → ℕ} {w b : ℕ} (F : Form S A d w b) :=
  {k // F.valid k}

end Form

def marked (M : Market) {w b : ℕ} (k : Key M.A w b) : ℕ :=
  ∑ a, if M.cost a = 0 then (k.width a).val else 0

def charges (M : Market) {w b : ℕ} (k : Key M.A w b) : ℝ :=
  ∑ a, (k.width a).val * (M.cost a : ℝ)

def hardware (w b B : ℕ) : ℕ :=
  B * (1 + w + b) * (1 + Nat.clog 2 (w + b)) ^ shield 100

structure Sound {D : Type} (M : Market) [Fintype D] (r : Request M.S D)
    (N L H B : ℕ) {w b : ℕ} (F : Form M.S M.A r.width w b) : Prop where
  total : ∀ x, ∑ k : F.Choice, F.ticket k.val x = ask x
  balance : ∀ x, BalanceV3 L H (N * r.mass) (fun k : F.Choice => k.val.lo.val)
    (fun k => k.val.hi.val) (fun k => F.ticket k.val x)
  locality : ∀ s k, F.valid k → ∀ (x x' : Pins r.width) (y y' : Load k),
    (∀ i t, r.edge i t = s → x i t = x' i t) →
    (∀ a t, M.edge a t = s → y a = y' a) →
    F.digit k x y s = F.digit k x' y' s
  widths : ∀ k, F.valid k → ∑ a, (k.width a).val ≤ N * r.mass
  mark : ∀ k, F.valid k → marked M k ≤ r.mark
  price : ∀ k, F.valid k → ∀ z, Quote M r z →
    charges M k ≤ z + (M.ε : ℝ) * r.mass + N * (k.lo.val + (k.hi.val : ℝ)) + B
  test : Gates F.valid (hardware w b B)
  gate : ∀ s, Gates
    (fun p : Key M.A w b × Pins r.width × (M.A → Bits w) => F.sign s p.1 p.2.1 p.2.2)
    (hardware w b B)

def Offers (M : Market) (D : Type) [Fintype D] (N L H B : ℕ) : Prop :=
  ∀ (r : Request M.S D) (w b : ℕ),
    N * r.mass ≤ w → B * r.mass ≤ b →
    ∃ F : Form M.S M.A r.width w b, Sound M r N L H B F

class API : Prop where
  stamps : ∀ (M : Market), ∃ N, 0 < N ∧
    ∀ (D : Type) [Fintype D] (L H : ℕ), 0 < L → 0 < H →
      ∃ B, 0 < B ∧ Offers M D N L H B

end Stamp

/-! ## 2. Speed Specification: Bank, Pair, Radix, Twin, Box (OAI Speed/*.lean) -/

namespace Speed

/-- Bundle a guess type and its circuit encoding (OAI Speed/Bank.lean). -/
structure Bank where
  α : Type
  [bus : Bus α]
  [pins : Finite (Bus.Pin α)]
  [fin : Fintype α]
  [ready : Ready α]

instance (B : Bank) : Bus B.α := B.bus
instance (B : Bank) : Finite (Bus.Pin B.α) := B.pins
instance (B : Bank) : Fintype B.α := B.fin
instance (B : Bank) : Ready B.α := B.ready

def pairCost (I C α : Type) [Bus C] [Bus α] : ℕ :=
  2 ^ shield 1000000 * (1 + Nat.card C) ^ 8 * (1 + Nat.card I) *
  (1 + width C + width α + Nat.clog 2 (Nat.card I))

/-- Deterministic equal-color permutation matching (OAI Speed/RadixSpec.lean). -/
class PairAPI : Prop where
  pair : ∀ (I C : Type) [Finite I] [Bus C] [Finite (Bus.Pin C)],
    ∃ π : (I → C) → (I → C) → Equiv.Perm I,
      (∀ a b : I → C, (∀ z, Nat.card {i // a i = z} = Nat.card {i // b i = z}) →
        ∀ i, b (π a b i) = a i) ∧
      ∀ (α : Type) [Bus α] [Finite (Bus.Pin α)],
        Gates (fun p : (I → C) × (I → C) × (I → α) =>
          (fun i => p.2.2 (π p.1 p.2.1 i))) (pairCost I C α) ∧
        Gates (fun p : (I → C) × (I → C) × (I → α) =>
          (fun i => p.2.2 ((π p.1 p.2.1).symm i))) (pairCost I C α)

def radixFee (D : ℕ) : ℕ := 2 ^ (shield 1000000000000000 * D)
def radixExtra : ℕ := 2 ^ shield 20
def radixSlots (D n b : ℕ) : ℕ := radixExtra * D * n / b

/-- Arity-reduction factorization for Tag calls (OAI Speed/RadixSpec.lean). -/
class RadixAPI : Prop where
  radix : ∀ (g d D n b w : ℕ),
    2 ^ shield 1000000000 ≤ D → Binary D → Binary d → D ≤ d →
    g = D * d → n = 2 ^ g → b = 2 ^ d → Binary w →
    2 ^ shield 1000000000 * g ≤ w → w ^ shield 1000000 ≤ b →
    ∃ (p : Bank)
      (f : Call n w × p.α → SignType × (Fin (radixSlots D n b) → Call b (4 * w))),
      width p.α ≤ radixFee D * n * w ∧
      Gates f (radixFee D * n * w) ∧
      ∀ x, ∑ u, ((f (x, u)).1 : ℚ) * ∏ i, ((f (x, u)).2 i).eval = x.eval

/-- Mask cardinality (OAI Speed/Compact.lean). -/
def pop {I : Type} (p : I → Prop) : ℕ := Nat.card {i // p i}

/-- Optional Tag query socket (OAI Speed/Run.lean). -/
abbrev Query (n w : ℕ) := Option (Call n w)

def called {n w : ℕ} (q : Query n w) : Call n w :=
  q.getD (Call.idle n w)

def valid {n w : ℕ} (q : Query n w) : ℚ := (called q).eval

abbrev Finish (n w : ℕ) (I : Type) := SignType × (I → Query n w)

def weight {n w : ℕ} {I : Type} [Fintype I] (x : Finish n w I) : ℚ :=
  x.1 * ∏ i, valid (x.2 i)

def visits {n w : ℕ} {I : Type} (x : Finish n w I) : ℕ :=
  pop (fun i => (x.2 i).isSome)

/-- Two-stage meter and Twin balance (OAI Speed/Twin.lean). -/
abbrev Ticks := Bool → ℕ
abbrev Meter := Bool → Ticks

structure Side (L H m : ℕ) {ι : Type} [Fintype ι] (μ : ι → Meter) (f : ι → ℚ) : Prop where
  low : ∀ (t : Ticks → ℕ → ℚ) (c : ℤ),
    (∀ k l, |t k l| ≤ 2 ^ (c + ((L * l : ℕ) : ℤ))) →
      |∑ i, f i * t (μ i false) (μ i true false)| ≤ 2 ^ (c + (m : ℤ))
  high : ∀ (t : Ticks → ℕ → ℕ → ℚ) (c : ℤ),
    (∀ k l h, EntV3 (c - ((H * h : ℕ) : ℤ)) (t k l h)) →
      EntV3 (c - ((L * m : ℕ) : ℤ)) (∑ i, f i * t (μ i false) (μ i true false) (μ i true true))

def L1 (c : Scale) : ℕ := c.r0 ^ shield 1000000000
def H1 (c : Scale) : ℕ := c.r0 ^ shield 3000000000
def L2 (c : Scale) : ℕ := c.r ^ shield 1000000000
def H2 (c : Scale) : ℕ := c.r ^ shield 3000000000
def boost (c : Scale) : ℕ := c.r ^ shield 100000

structure Twin (c : Scale) (m : ℕ) {ι : Type} [Fintype ι] (μ : ι → Meter)
    (f : ι → ℚ) : Prop where
  first : BalanceV3 (L1 c) (H1 c) m (fun i => μ i false false) (fun i => μ i false true) f
  second : Side (L2 c) (H2 c) (boost c * m) μ f

/-- Shared speed parameters (OAI Speed/Common.lean). -/
def radixD (M : ℕ) : ℕ := 2 ^ (shield 10000 * M - 1)

structure Focus (c : Scale) where
  d : ℕ
  b : ℕ
  w : ℕ
  v : ℕ
  d_low : d ≥ c.s
  d_top : d ≤ c.h
  bits : ℕ
  binary : d = 2 ^ bits
  b_eq : b = 2 ^ d
  w_eq : w = d * c.s ^ shield 104
  v_eq : v = 4 * (radixD c.M * w)

structure Layout (c : Scale) where
  M : ℕ
  factor : ℕ
  M_pos : M ≥ 1
  M_le : M ≤ c.r0
  factor_pos : factor ≥ 1
  factor_le : factor ≤ c.r0
  bits : ℕ
  binary : factor = 2 ^ bits

def Focus.hop {c : Scale} (f : Focus c) : ℕ := f.b * f.w
def Layout.capacity {c : Scale} (l : Layout c) (f : Focus c) : ℕ := l.factor * f.hop
def slots (c : Scale) : ℕ := c.r0 ^ shield 100000
def boxGuess {c : Scale} (f : Focus c) : ℕ := f.hop * c.r0 ^ shield 1000000
def boxCost {c : Scale} (f : Focus c) : ℕ := f.hop * c.s ^ 8
def boxScore {c : Scale} (f : Focus c) : ℕ := f.hop * c.s
def toll (c : Scale) : ℕ := c.r0

structure Score (m p : ℕ) where
  exp : Signed m
  room : Fin (p + 1)
  log : Bool → Bool → Fin (m + 1)

def scoreEquiv (m p : ℕ) :
    Score m p ≃ Signed m × Fin (p + 1) × (Bool → Bool → Fin (m + 1)) where
  toFun s := (s.exp, s.room, s.log)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv s := by cases s; rfl
  right_inv q := by cases q; rfl

instance (m p : ℕ) : Bus (Score m p) := Bus.equiv (scoreEquiv m p)
instance (m p : ℕ) : Finite (Bus.Pin (Score m p)) :=
  inferInstanceAs
    (Finite (Bus.Pin (Signed m × Fin (p + 1) × (Bool → Bool → Fin (m + 1)))))
instance (m p : ℕ) : Fintype (Score m p) := Fintype.ofEquiv _ (scoreEquiv m p).symm

def Score.meter {m p : ℕ} (s : Score m p) : Meter :=
  fun i j => (s.log i j).val

def ticks (t : Meter) : ℕ := ∑ i, ∑ j, t i j

abbrev BoxScore {c : Scale} (f : Focus c) := Score (boxScore f) (slots c)

/-! ## Box Specification (OAI Speed/BoxSpec.lean) -/

def Layout.contact {c : Scale} (l : Layout c) (t : TipV3 c.k) : PointV3 c.k :=
  (l.M : ℝ) • poleV3 t

def Layout.portView {c : Scale} (l : Layout c) (A : Type) :
    EViewV3 (PointV3 c.k) (TipV3 c.k → A) :=
  EViewV3.pi fun t => EViewV3.atom (l.contact t) A

abbrev Catalyst {c : Scale} (l : Layout c) (f : Focus c) :=
  TipV3 c.k → Bits (l.capacity f)

abbrev BoxInput {c : Scale} (l : Layout c) (f : Focus c) :=
  Call f.b f.v × Catalyst l f

def boxView {c : Scale} (l : Layout c) (f : Focus c) :
    EViewV3 (PointV3 c.k) (BoxInput l f) :=
  EViewV3.prod (EViewV3.atom 0 (Call f.b f.v)) (l.portView (Bits (l.capacity f)))

structure Box {c : Scale} (l : Layout c) (f : Focus c) where
  coeff : BoxScore f → BoxInput l f → ℚ
  total : ∀ x, ∑ s, 2 ^ s.exp.val * coeff s x = x.1.eval * returnRailV3 x.2
  balance : ∀ x, Twin c (boxGuess f) Score.meter (fun s => 2 ^ s.exp.val * coeff s x)
  price : ∀ s, PaidV3 (boxView l f) (coeff s)
    (2 * (l.M : ℝ) * c.k * l.capacity f + 128 * f.hop + toll c * (ticks s.meter : ℝ) -
      s.room.val * (f.hop : ℝ))
  bank : Bank
  small : width bank.α ≤ boxGuess f
  run : BoxScore f × BoxInput l f × bank.α → Finish f.b f.w (Fin (slots c))
  gates : Gates run (boxCost f)
  spec : ∀ s x, coeff s x = ∑ u, weight (run (s, x, u))
  visited : ∀ s x u, weight (run (s, x, u)) ≠ 0 → visits (run (s, x, u)) ≤ s.room.val

def Boxed (c : Scale) : Prop :=
  ∃ l : Layout c, ∀ f : Focus c, Nonempty (Box l f)

class BoxAPI : Prop where
  boxes : ∀ (k : ℕ), 2 ≤ k → ¬EucFlatOAI (k + 1) → Scale.Large k Boxed

end Speed

/-! ## 3. Top-Level Induction APIs (OAI Goal.lean & Press/FeedbackAPI.lean) -/

class FeedbackAPI : Prop where
  feedback : ∀ (k : ℕ), 1 ≤ k → ¬EucFlatOAI (k + 1) → Scale.Large k Scale.Feedback

class SpeedAPI : Prop where
  speed : ∀ (k : ℕ), 2 ≤ k → ¬EucFlatOAI (k + 1) → Scale.Large k Scale.Speed

class DiagonalAPI : Prop where
  diagonal : ∀ (k : ℕ), 2 ≤ k → Scale.Large k (fun c => c.Feedback → c.Speed → c.Trip)

class BarrierAPI : Prop where
  barrier : ∀ (k : ℕ), 2 ≤ k → EucFlatOAI k → Scale.Large k (fun c => ¬c.Trip)

/-! ## 4. Six Coarse Real On-Spine Public Pillars for `P443FlatsIndStepProp` -/

/-- Pillar 1 (`Press/Result.lean` + `Press/Geo/Strategy.lean` + `Press/*.lean`):
builds `FeedbackAPI` from merged `TensorPrice.Laws`, merged `EucMeshAPI`,
`Stamp.API`, and `Scale.DeployAPI`. -/
def PressFeedbackProp : Prop :=
  TensorPriceLawsProp → EucMeshAPI → Stamp.API → Scale.DeployAPI → FeedbackAPI

/-- Pillar 2 (`Deploy/Result.lean` + `Deploy/*.lean`):
universal taggable worker deploying arbitrary bounded-quota `Tasks`. -/
def DeployAPIProp : Prop :=
  Scale.DeployAPI

/-- Pillar 3 (`Stamp.lean` + `Stamp/*.lean`):
finite supply market stamp existence from merged `TensorPrice.Laws`. -/
def StampAPIProp : Prop :=
  TensorPriceLawsProp → Stamp.API

/-- Pillar 4 (`Diag/Close.lean` + `Diag/*.lean`):
diagonal closure `Feedback → Speed → Trip` at every scale. -/
def DiagonalAPIProp : Prop :=
  DiagonalAPI

/-- Pillar 5 (`Speed/Box.lean` + `Speed/Box/*.lean`):
catalyst-box decomposition from `PairAPI`, `Stamp.API`, and merged `EucFrameAPI`. -/
def SpeedBoxProp : Prop :=
  Speed.PairAPI → Stamp.API → EucFrameAPI → Speed.BoxAPI

/-- Pillar 6 (`Speed/Assemble.lean` + `Speed/Radix/{Pair,Proof}.lean` + `Sort/*.lean`):
color-pairing, radix Tag factorization, and assembly of `SpeedAPI` from `BoxAPI`. -/
def SpeedAssembleProp : Prop :=
  Speed.PairAPI ∧ Speed.RadixAPI ∧ (Speed.BoxAPI → SpeedAPI)

end Conjectures.Bsd.ShaFlatsIndstepV1
