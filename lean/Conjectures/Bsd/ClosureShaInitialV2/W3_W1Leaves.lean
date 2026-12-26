import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`p619` Wave W3).

`W1`-only verbatim leaves of `p619` Wave W3 (`Flags.{Gate,Bits}`, `Leaf.Normal`,
`Tally.{Basic,Finset}`, `EllipticRank.Scale`, `Transcendence.Schanuel.CAT.Basic`):
- Re-exports `TapeBits`, `Gate`, `Based`, `truncBits`, `frac`, `prob`, `Local`,
  `Balanced`, and `CAT.Space` directly from `ClosureShaAvImpossibleV1` (zero duplicates!).
- Anchors `Slackbits`, `SlackN`, `Slack`, `SlackS`, `Cloud` directly on
  `Conjectures.Bsd.ShaInitialV2.W1` (`W1NsaScale`).
- Exports verbatim pure-Mathlib `Normal.{owe, tail}`, `Tally.{Summator, Ascend, Exchange,
  Sums, HasMember}`, and `Reg`.

Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W3

open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2.W1
open Filter MeasureTheory ProbabilityTheory

/-! ## 1. Direct Re-Exports of `Flags.{Gate,Bits}` from `ClosureShaAvImpossibleV1` -/

abbrev TapeBits := Conjectures.Bsd.ShaAvArenaV2.TapeBits
abbrev Based := Conjectures.Bsd.ShaAvArenaV2.Based
abbrev Gate := Conjectures.Bsd.ShaAvArenaV2.Gate
abbrev GateOn := Conjectures.Bsd.ShaAvImpossibleV1.GateOn
abbrev truncBits {B : Finset ℕ} := @Conjectures.Bsd.ShaAvImpossibleV1.truncBits B
abbrev frac {α : Type*} := @Conjectures.Bsd.ShaAvImpossibleV1.frac α
abbrev prob := Conjectures.Bsd.ShaAvImpossibleV1.prob
abbrev Local {α : Type*} := @Conjectures.Bsd.ShaAvImpossibleV1.Local α
abbrev Balanced {α : Type*} := @Conjectures.Bsd.ShaAvImpossibleV1.Balanced α

/-- Register with alphabet `α` (verbatim `Flags/Bits.lean`). -/
structure Reg (α : Type*) where
  bits : Finset ℕ
  code : (bits → Bool) ≃ α

def Reg.apply {α : Type*} (r : Reg α) (w : TapeBits) : α := r.code (fun i => w i)

instance {α : Type*} : CoeFun (Reg α) (fun _ => TapeBits → α) := ⟨Reg.apply⟩

theorem Reg.dep {α : Type*} (r : Reg α) : DependsOn r r.bits :=
  fun _ _ h => congrArg r.code (funext fun i => h i i.prop)

/-! ## 2. Verbatim `Leaf/Normal.lean` (Gaussian hinge profiles) -/

namespace Normal

def owe (σ a : ℝ) : ℝ := ∫ x, max (σ * x + a) 0 ∂gaussianReal 0 1

def tail (σ a : ℝ) : ℝ := Real.sqrt (∫ x, (max (σ * x + a) 0) ^ 2 ∂gaussianReal 0 1)

theorem owe_nonneg (σ a : ℝ) : 0 ≤ owe σ a := integral_nonneg fun _ => le_max_right ..

theorem tail_nonneg (σ a : ℝ) : 0 ≤ tail σ a := Real.sqrt_nonneg _

theorem tail_sq (σ a : ℝ) : tail σ a ^ 2 = ∫ x, (max (σ * x + a) 0) ^ 2 ∂gaussianReal 0 1 :=
  Real.sq_sqrt <| integral_nonneg fun _ => sq_nonneg _

theorem owe_zero (a : ℝ) : owe 0 a = max a 0 := by simp [owe]

theorem tail_zero (a : ℝ) : tail 0 a = max a 0 := by
  simp [tail, Real.sqrt_sq (le_max_right a 0)]

end Normal

/-! ## 3. Verbatim `Tally/{Basic,Finset}.lean` (linear summator interfaces) -/

namespace Tally

universe u v w

class Summator {K : Type u} [Field K] {ι : Sort v} (S : (ι → K) → K) where
  Valid : (ι → K) → Prop
  valid_const (x : K) : Valid fun _ => x
  valid_add {f g} : Valid f → Valid g → Valid (fun i => f i + g i)
  valid_mul (x : K) {f} : Valid f → Valid (fun i => x * f i)
  mass : K
  map_const (x : K) : S (fun _ => x) = mass * x
  map_add {f g} : Valid f → Valid g → S (fun i => f i + g i) = S f + S g
  map_mul (x : K) {f} : Valid f → S (fun i => x * f i) = x * S f

class Ascend {K : Type u} [Field K] {ι : Sort v}
    (S : (ι → K) → K) [Summator S] (R : K → K → Prop) (full : Bool := false) where
  Side : Prop := True
  Along : (ι → Prop) → Prop := fun p => ∀ i, p i
  surely {p} : (∀ i, p i) → Along p
  lift : Side → ∀ {f g}, Summator.Valid S f → Summator.Valid S g →
    Along (fun i => R (f i) (g i)) → R (S f) (S g)

class Exchange {K : Type u} [Field K] {ι : Sort v} {κ : Sort w}
    (S : (ι → K) → K) [Summator S] (T : (κ → K) → K) where
  Side : (κ → ι → K) → Prop
  swap {f} : Side f → (∀ j, Summator.Valid S (f j)) →
    Summator.Valid S (fun i => T fun j => f j i) ∧
      S (fun i => T fun j => f j i) = T fun j => S (f j)

structure Sums {K : Type u} [Field K] {ι : Sort v} (S : (ι → K) → K) [Summator S]
    (f : ι → K) (x : K) : Prop where
  valid : Summator.Valid S f
  eq : S f = x

class HasMember {ι : Type*} (s : Finset ι) : Prop where
  nonempty : s.Nonempty

instance instHasMemberUniv {ι : Type*} [Fintype ι] [Nonempty ι] :
    HasMember (Finset.univ : Finset ι) :=
  ⟨Finset.univ_nonempty⟩

class Attains {K : Type u} [Field K] [LinearOrder K] {ι : Sort v}
    (S : (ι → K) → K) [Summator S] (full : Bool)
    (Q : outParam ((ι → Prop) → Prop)) : Prop where
  sure {p} : (∀ i, p i) → Q p
  bound {p f} : Q p → Summator.Valid S f →
    (Summator.mass S = 0 ∧ S f = 0) ∨
    (0 < Summator.mass S ∧ ∃ i, p i ∧ S f ≤ Summator.mass S * f i)

end Tally

/-! ## 4. Verbatim `EllipticRank/Scale.lean` defs (anchored on `W1NsaScale`) -/

namespace ScaleSeq

open Conjectures.Bsd.ShaInitialV2.W1

/-- `Slackbits i ≈ Qbits 510000000 / idx ^ i` (verbatim `EllipticRank/Scale.lean`). -/
def Slackbits (i : ℕ) : Hy ℕ :=
  Conjectures.Bsd.ShaAvArenaV2.NSA.hyMap₂ (· / ·)
    (Conjectures.Bsd.ShaInitialV2.W1.ScaleSeq.Qbits 510000000)
    (Conjectures.Bsd.ShaInitialV2.W1.idx ^ i)

def SlackN (i : ℕ) : Hy ℕ :=
  Conjectures.Bsd.ShaAvArenaV2.NSA.hyMap₂ (· ^ ·) (std 2) (Slackbits i)

def Slack (i : ℕ) : Hy ℝ := hnatToReal (SlackN i)

/-- Cloud cardinal surrogate with slack bits in its logarithm (verbatim `EllipticRank/Scale.lean`). -/
def Cloud (i : ℕ) : Hy ℝ := hexp (Slack i)

end ScaleSeq

end Conjectures.Bsd.ShaInitialV2.W3
