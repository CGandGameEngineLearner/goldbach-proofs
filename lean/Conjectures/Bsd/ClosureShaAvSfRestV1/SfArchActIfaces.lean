import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1

/-!
Pure signature-only interfaces for `ShaAV/SF/Arch` and `ShaAV/SF/Activation`
(excluding `SF/Jets`, owned separately).

Reuses verbatim already-merged `ClosureShaAvImpossibleV1` / `ClosureShaAvArenaV2`
(`ParamV`, `AR.Balanced`, `AR.prob`, `AR.frac`).
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvSfRestV1.ArchAct

open scoped BigOperators
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR

/-- Rounding up a positive real to a power of two (OAI ShaAV/SF/Arch/Params.lean). -/
def IsDyadic (n : ℕ) : Prop := ∃ k : ℕ, n = 2 ^ k

/-- Torsion-test localization parameter predicate (OAI ShaAV/SF/Arch/Params.lean). -/
def LocFitsV (D : ℕ) (L w a R : ℝ) : Prop :=
  0 ≤ w ∧ L ^ 2000 / (D : ℝ) ≤ R ∧ 10 * w ≤ a * L ^ 3500

/-- Floor-ledge tail bin indicator on `Fin j` (OAI ShaAV/SF/Activation/LedgeSize.lean). -/
def tailIdx (j k : ℕ) : Type := {i : Fin j // j - i.val < k}

/-- Public task 7 (OAI ShaAV/SF/Arch/{Params,Bin}.lean): dyadic divisibility chain,
existence of dyadic upper rounding `x ≤ m ≤ 2 * x`, localization parameter scaling,
and grid-bin `Balanced` + boundary-edge probability bound. -/
def SfArchGridBins : Prop :=
  (∀ x : ℝ, 1 ≤ x → ∃ m : ℕ, IsDyadic m ∧ x ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * x) ∧
  (∀ m n : ℕ, IsDyadic m → IsDyadic n → m ≤ n → m ∣ n) ∧
  (∀ (R L : ℝ) (D : ℕ), 1 ≤ R → 1 ≤ L → IsDyadic D → (∃ k : ℕ, R = 2 ^ k) →
    R * L ^ 5000 ≤ (D : ℝ) / 2 →
    ∃ g : ℕ, IsDyadic g ∧ R * L ^ 5000 ≤ (g : ℝ) ∧ (g : ℝ) ≤ 2 * (R * L ^ 5000) ∧ g ∣ D) ∧
  (∀ {α β γ : Type*} (f : α → β) (g : β → γ) (r : TapeBits → α),
    (∀ a : γ, prob (fun w => g (f (r w)) = a) = (Nat.card γ : ℝ)⁻¹) →
    Local (fun w => g (f (r w))) → Finite γ → Balanced (fun w => g (f (r w)))) ∧
  (∀ {dim m d : ℕ} (hmd : m ∣ d) (r : ℝ), 0 < d → 0 ≤ r →
    ∀ (f : (Fin dim → ZMod d) → (Fin dim → ZMod m)),
      (∀ (x y : Fin dim → ZMod d), (∀ i, x i = y i) → f x = f y) →
      m ≤ d ∧ (0 : ℝ) ≤ 18 * (dim : ℝ) * (m : ℝ) * (r + 3 / (d : ℝ)))

/-- Public task 8 (OAI ShaAV/SF/Activation/{Bandwidth,LedgeSize}.lean): bucket tilt
Lipschitz bound, tail-bin cardinality bound `≤ k`, tail-rank ratio bound, and
`L²` anchor-distance bound `dist ≤ 1 / L`. -/
def SfActivationBandLedge : Prop :=
  (∀ (j k : ℕ), Nat.card (tailIdx j k) ≤ k) ∧
  (∀ (r0 : ℝ) {k N : ℕ} (x y : Fin k) (d : ℝ),
    0 < r0 → 0 < k → 0 < N →
    (x.val : ℝ) ≤ (y.val : ℝ) + d * (k : ℝ) →
    -(r0 * (y.val : ℝ) / (k : ℝ)) ≤ -(r0 * (x.val : ℝ) / (k : ℝ)) + r0 * d) ∧
  (∀ (k j : ℕ) (L : ℝ), 0 < L → 0 < j →
    (k : ℝ) / (j : ℝ) ≤ 2 / L ^ 3 →
    (Nat.card (tailIdx j k) : ℝ) / (j : ℝ) ≤ 2 / L ^ 3) ∧
  (∀ (L C0 tail dSq : ℝ), 0 < L → 0 ≤ C0 → 0 ≤ dSq →
    tail ≤ 2 / L ^ 3 →
    dSq ≤ tail * (2 * C0) ^ 2 →
    8 * C0 ^ 2 ≤ L →
    Real.sqrt dSq ≤ 1 / L)

end Conjectures.Bsd.ShaAvSfRestV1.ArchAct
