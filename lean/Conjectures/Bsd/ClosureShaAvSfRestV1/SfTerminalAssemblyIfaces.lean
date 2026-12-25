import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1

/-!
Pure signature-only interfaces for `ShaAV/SF/Terminal` and `ShaAV/SF/Assembly`
(excluding `SF/Jets`, owned separately).

Reuses verbatim already-merged `ClosureShaAvImpossibleV1` / `ClosureShaAvArenaV2`
/ `ClosureShaAvCoarseV1` declarations (`ParamV`, `Step`, `Moves`, `width`,
`AR.Balanced`, `AR.DependsOn`, `AR.TapeBits`, `AR.Gate`, `AR.Flags`, `AR.CutTheory`,
`AR.rate`, `AR.cut`, `AR.dist_cut`, `AR.pair`, `AR.cross`, `AR.dist`).
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvSfRestV1.TermAsm

open Filter MeasureTheory
open scoped BigOperators Topology
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal

/-- Abstract switching schedule with bounded trim tail `dist (D j i) (C j i) ≤ τ`
(OAI ShaAV/SF/Terminal/Tail.lean). -/
structure TailSchedule {n k : ℕ} {X : Type*} [PseudoMetricSpace X] (τ : ℝ) where
  T : Fin (n + 1) → X
  D : Fin n → Fin (k + 1) → X
  C : Fin n → Fin (k + 1) → X
  start : ∀ j : Fin n, D j 0 = T j.castSucc
  tail_le : ∀ (j : Fin n) (i : Fin (k + 1)), dist (D j i) (C j i) ≤ τ
  span : dist (T (Fin.last n)) (T 0) ≤ Real.sqrt n

/-- Abstract pairing law for `TailSchedule` carrying the exact four-point cross
inequality and step/renewal bounds (OAI ShaAV/SF/Terminal/Tail.lean). -/
structure TailPairing {n k : ℕ} {X : Type*} [PseudoMetricSpace X] {τ : ℝ}
    (s : TailSchedule (n := n) (k := k) (X := X) τ) (H S : X) (d : ℝ) where
  pairFn : X → X → ℝ
  bill : Step n k → Bool → ℝ
  symm : ∀ a b : X, pairFn a b = pairFn b a
  cross_le : ∀ a b c e : X,
    |pairFn a c - pairFn a e - (pairFn b c - pairFn b e)| ≤ dist a b * dist c e
  proj_dist_le : ∀ a b : X, dist a b ≤ Real.sqrt d * dist a b
  step_trim : ∀ (j : Fin n) (i : Fin k),
    pairFn H (s.C j i.castSucc) - pairFn H (s.C j i.succ) ≤
      width * (∑ b : Bool, bill (j, i) b)
  renew_bound : ∀ j : Fin n,
    pairFn H (s.D j (Fin.last k)) + pairFn H S ≤ pairFn H (s.T j.succ)

/-- `SmallIntegral I f B`: integrable on `I` with `∫ t in I, f t ≤ B`
(OAI ShaAV/SF/Assembly/Threshold.lean). -/
def SmallIntegral (I : Set ℝ) (f : ℝ → ℝ) (B : ℝ) : Prop :=
  IntegrableOn f I volume ∧ ∫ t in I, f t ≤ B

/-- Proxy test cost on a pair of masks (OAI ShaAV/SF/Assembly/Threshold.lean). -/
def proxyV (u : ParamV) (s g a c₀ c D : ℝ) : ℝ :=
  (2 * g * ((c₀ + s) + (c + s)) + D) / (a * u.P)

/-- Ahead-of-schedule comparison in raw units `s` (OAI ShaAV/SF/Assembly/Threshold.lean). -/
def AheadV {n k : ℕ} (v s z : ℝ) (c : Step n k → Bool → ℝ) : Prop :=
  v * s ≤ (n : ℝ) * z - width * ∑ i : Step n k, ∑ b : Bool, c i b

/-- Round-history space through `j` completed rounds (OAI ShaAV/SF/Assembly/Rounds.lean). -/
abbrev Pref (u : ParamV) (n k : ℕ) (j : Fin (n + 1)) : Type :=
  (Step n k → pBox u × pΓ u) × (Fin j.val → pΓ u)

/-- Word space encoding locations, offsets, and round digits (OAI ShaAV/SF/Assembly/Rounds.lean). -/
abbrev WordV (u : ParamV) (n k : ℕ) : Type :=
  Step n k → (pBox u × pΓ u) × pΓ u

/-- Public task 1 (OAI ShaAV/SF/Terminal/Tail.lean): parameterized trim-tail step
and total carries bound. -/
def SfTerminalTail : Prop :=
  ∀ {n k : ℕ} {X : Type*} [PseudoMetricSpace X] {τ d r : ℝ}
    (s : TailSchedule (n := n) (k := k) τ) (H S : X)
    (P : TailPairing s H S d),
    0 ≤ d → 0 ≤ τ → 0 ≤ r →
    (∀ (j : Fin n) (i : Fin k),
      P.pairFn H (s.D j i.castSucc) - P.pairFn H (s.D j i.succ) ≤
        width * (∑ b : Bool, P.bill (j, i) b) + 2 * (r * Real.sqrt d * τ)) ∧
    ((n : ℝ) * P.pairFn H S - width * (∑ st : Step n k, ∑ b : Bool, P.bill st b) ≤
      P.pairFn H (s.T (Fin.last n)) - P.pairFn H (s.T 0) +
        (n : ℝ) * (k : ℝ) * (2 * (r * Real.sqrt d * τ)))

/-- Public task 2 (OAI ShaAV/SF/Assembly/{Threshold,Discrepancy}.lean): proxy integral
smallness, `aheadV` pigeonhole existence, Young's inequality, and averaged cut
discrepancy bound. -/
def SfAssemblyThresholdDisc : Prop :=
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
    (v * s + width * ((n : ℝ) * (k : ℝ) * 2 * (s / (u.Y : ℝ) ^ 15)) <
      (n : ℝ) * (s / (u.Y : ℝ) ^ 7)) →
    ∃ t ∈ I, AheadV v s (z t) (fun i b => c i b t)) ∧
  (∀ {ι : Type*} (e : Finset ι), e.Nonempty →
    ∀ (u : ParamV) {s : ℝ} (I : Set ℝ), 0 < s →
    ∀ (X : ι → Type) [∀ i, Flags (X i)] [∀ i, CutTheory (X i)],
    (∀ i, rate (X i) ≤ s * u.P) →
    ∀ (x y : (i : ι) → X i),
    (∑ i ∈ e, dist (x i) (y i) ^ 2) / (e.card : ℝ) ≤ s * u.P / u.L ^ (0.01 : ℝ) →
    IntegrableOn (fun t => ∑ i ∈ e, dist (cut (x i) t) (cut (y i) t)) I volume)

/-- Public task 3 (OAI ShaAV/SF/Assembly/{Code,Rounds}.lean): word-history bijections,
round-split equivalence, redistribution renewal bijection, and `Balanced` preservation. -/
def SfAssemblyRounds : Prop :=
  (∀ (u : ParamV) (n k : ℕ) (enc : (Fin k → pΓ u) ≃ pΓ u),
    ∃ e : WordV u n k ≃ Pref u n k (Fin.last n),
      (∀ (m : WordV u n k), (e m).1 = (fun st => (m st).1)) ∧
      (∀ (m : WordV u n k) (a : Fin (Fin.last n).val),
        (e m).2 a = enc (fun i => (m (⟨a.val, a.isLt⟩, i)).2))) ∧
  (∀ (u : ParamV) (n k : ℕ) (j : Fin n),
    Nonempty (Pref u n k j.succ ≃ Pref u n k j.castSucc × pΓ u)) ∧
  (∀ (u : ParamV) (n k : ℕ) (j : Fin n),
    ∃ e : (Pref u n k j.succ × pΓ u) ≃ (Pref u n k j.castSucc × pΓ u) × pΓ u,
      ∀ (p : Pref u n k j.castSucc) (b y : pΓ u),
        ∃ p' : Pref u n k j.succ, e (p', y) = ((p, y - b), y)) ∧
  (∀ {α β : Type*} (r : TapeBits → α) (f : α ≃ β),
    Balanced r → Balanced (f ∘ r)) ∧
  (∀ {α β : Type*} (r : TapeBits → α × β),
    Balanced r → Balanced (Prod.fst ∘ r) ∧ Balanced (Prod.snd ∘ r))

end Conjectures.Bsd.ShaAvSfRestV1.TermAsm
