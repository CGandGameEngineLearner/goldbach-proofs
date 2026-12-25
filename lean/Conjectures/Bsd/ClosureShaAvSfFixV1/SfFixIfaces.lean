import Mathlib
import Conjectures.Bsd.ClosureShaAvSfRestV1

/-!
Repaired pure signature-only interfaces for the two refuted tasks from
`Conjectures.Bsd.ClosureShaAvSfRestV1` (p401):
1. `SfTerminalTail` (refuted by `Conjectures.Cuts.Refute3d62c62661193a783876d871`):
   missing the gate-invariance equality `step_inv` and the nearby flag `x` with
   `dist x H ≤ r` (matching upstream `OAI/NumberTheory/ShaAV/SF/Terminal/Tail.lean`).
2. `SfAssemblyThresholdDisc` (refuted by `Conjectures.Cuts.Refutea63f1f5c17364e2292b0ff12`):
   missing the `volume.real I *` factor on `v * s` in the `aheadV` strict-inequality
   hypothesis (matching `setIntegral_const` in `OAI/NumberTheory/ShaAV/SF/Assembly/Threshold.lean`).

Reuses verbatim `TailSchedule`, `SmallIntegral`, `proxyV`, `AheadV`, `ParamV`, `Step`,
`width`, `AR.Flags`, `AR.CutTheory`, `AR.rate`, `AR.cut` from `ClosureShaAvSfRestV1`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvSfFixV1.TermAsm

open Filter MeasureTheory
open scoped BigOperators Topology
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Conjectures.Bsd.ShaAvSfRestV1.TermAsm

/-- Repaired pairing law for `TailSchedule`: includes the exact nearby flag `x`
and the gate-invariance step cancellation `step_inv` from
`OAI/NumberTheory/ShaAV/SF/Terminal/Tail.lean`. -/
structure TailPairingFixed {n k : ℕ} {X : Type*} [PseudoMetricSpace X] {τ : ℝ}
    (s : TailSchedule (n := n) (k := k) (X := X) τ) (x H S : X) (d : ℝ) where
  pairFn : X → X → ℝ
  bill : Step n k → Bool → ℝ
  symm : ∀ a b : X, pairFn a b = pairFn b a
  cross_le : ∀ a b c e : X,
    |pairFn a c - pairFn a e - (pairFn b c - pairFn b e)| ≤ dist a b * dist c e
  proj_dist_le : ∀ a b : X, dist a b ≤ Real.sqrt d * dist a b
  step_trim : ∀ (j : Fin n) (i : Fin k),
    pairFn x (s.C j i.castSucc) - pairFn x (s.C j i.succ) ≤
      width * (∑ b : Bool, bill (j, i) b)
  step_inv : ∀ (j : Fin n) (i : Fin k),
    pairFn H (s.D j i.castSucc) - pairFn H (s.C j i.castSucc) =
      pairFn H (s.D j i.succ) - pairFn H (s.C j i.succ)
  renew_bound : ∀ j : Fin n,
    pairFn x (s.D j (Fin.last k)) + pairFn x S ≤ pairFn x (s.T j.succ)

/-- Repaired public task 1 (fixing `Refute3d62c62661193a783876d871`):
parameterized trim-tail step bound and telescoped carries bound. -/
def SfTerminalTailFixed : Prop :=
  ∀ {n k : ℕ} {X : Type*} [PseudoMetricSpace X] {τ d r : ℝ}
    (s : TailSchedule (n := n) (k := k) τ) (x H S : X)
    (P : TailPairingFixed s x H S d),
    0 ≤ d → 0 ≤ τ → 0 ≤ r → dist x H ≤ r →
    (∀ (j : Fin n) (i : Fin k),
      P.pairFn x (s.D j i.castSucc) - P.pairFn x (s.D j i.succ) ≤
        width * (∑ b : Bool, P.bill (j, i) b) + 2 * (r * Real.sqrt d * τ)) ∧
    ((n : ℝ) * P.pairFn x S - width * (∑ st : Step n k, ∑ b : Bool, P.bill st b) ≤
      P.pairFn H (s.T (Fin.last n)) - P.pairFn H (s.T 0) +
        (n : ℝ) * (k : ℝ) * (2 * (r * Real.sqrt d * τ)) +
        r * Real.sqrt d * Real.sqrt n)

/-- Repaired public task 2 (fixing `Refutea63f1f5c17364e2292b0ff12`):
adds the missing `volume.real I *` factor on `v * s` in the `aheadV` hypothesis. -/
def SfAssemblyThresholdDiscFixed : Prop :=
  (∀ {r a b : ℝ}, 0 < r → a * b ≤ a ^ 2 / r + r * b ^ 2) ∧
  (∀ {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)]
    (u : ParamV) {s g a : ℝ} {c₀ c D : ℝ → ℝ},
    volume.real I ≤ 1e21 → 0 < s → 0 < g → 0 < a →
    g ≤ a * (2 * u.P / u.X ^ 60) →
    SmallIntegral I c₀ (u.X ^ 52 * s) →
    SmallIntegral I c (u.X ^ 52 * s) →
    SmallIntegral I D (a * (s * u.P / (u.Y : ℝ) ^ 20)) →
    SmallIntegral I (fun t => proxyV u s g a (c₀ t) (c t) (D t)) (s / (u.Y : ℝ) ^ 15)) ∧
  (∀ {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)] {n k : ℕ}
    (u : ParamV) {s v : ℝ} {z : ℝ → ℝ} {c : Step n k → Bool → ℝ → ℝ},
    MeasurableSet I → volume.real I ≤ 1e21 → 0 < s → 0 < n →
    IntegrableOn z I volume →
    s / (u.Y : ℝ) ^ 7 ≤ ∫ t in I, z t →
    (∀ i b, SmallIntegral I (c i b) (s / (u.Y : ℝ) ^ 15)) →
    (volume.real I * (v * s) + width * ((n : ℝ) * (k : ℝ) * 2 * (s / (u.Y : ℝ) ^ 15)) <
      (n : ℝ) * (s / (u.Y : ℝ) ^ 7)) →
    ∃ t ∈ I, AheadV v s (z t) (fun i b => c i b t)) ∧
  (∀ {ι : Type*} (e : Finset ι), e.Nonempty →
    ∀ (u : ParamV) {s : ℝ} (I : Set ℝ), 0 < s →
    ∀ (X : ι → Type) [∀ i, Flags (X i)] [∀ i, CutTheory (X i)],
    (∀ i, rate (X i) ≤ s * u.P) →
    ∀ (x y : (i : ι) → X i),
    (∑ i ∈ e, dist (x i) (y i) ^ 2) / (e.card : ℝ) ≤ s * u.P / u.L ^ (0.01 : ℝ) →
    IntegrableOn (fun t => ∑ i ∈ e, dist (cut (x i) t) (cut (y i) t)) I volume)

end Conjectures.Bsd.ShaAvSfFixV1.TermAsm
