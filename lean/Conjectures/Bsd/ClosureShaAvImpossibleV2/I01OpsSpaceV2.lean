import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1

/-!
Pure signature-only patch restoring the omitted `Comparison.Main.energy` field
from upstream `OAI.NumberTheory.ShaFiniteness.Ops.Space.main`
(`Ops/Space.lean:65-70`) over merged `Conjectures.Bsd.ClosureShaAvImpossibleV1`
(`p263`, `I05TapeAndOps.lean:843-850`).

Reuses every existing type and class from `Conjectures.Bsd.ClosureShaAvImpossibleV1`
verbatim (zero duplicate FQNs, zero theorems, zero lemmas, zero instances, zero
proof bodies).

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV2

open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Ops
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1

namespace Ops

/-- Upstream `OAI.NumberTheory.ShaFiniteness.Ops.Space` with `Comparison.Main.energy`
restored verbatim over `ClosureShaAvImpossibleV1`'s `Site`, `Transfer`, `Comparison`,
and `readdr`. -/
structure SpaceV2 [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {M : Type*} (s : M → Site w B) : Prop where
  compact :
    ∃ need : Set B, need.Countable ∧ ∀ m : ℕ → M,
      (∀ b ∈ need, ∃ C : ℝ, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
        (s (m n)).budget b ≤ C) →
      ∃ m' : M, Nonempty (Transfer (Filter.hyperfilter ℕ : Filter ℕ) (s ∘ m) (s m'))
  main (m : M) (e : ℕ ↪ ℕ) (d : V → Chamber)
      (hd : ∀ v, (d v).On (Set.range e)ᶜ) (r : ℝ) :
    let l := (s m).atom d
    ∃ m' : Bool → M, ∃ f : Comparison (s m) (s ∘ m') l (cut l r),
      (∀ c : V → Chamber,
        -pair l ((s m).atom (readdr e c)) ≤
          (∑ i, f.wt i * pair ((s (m' i)).atom c) (f.g i ((s m).atom (readdr e c)))) -
            size ((s m).atom (readdr e c)) ^ 2) ∧
      (∀ c : V → Chamber,
        size ((s m).price (fun v =>
          cadd ((s m).meter.eval (readdr e c v)) ((s m).meter.eval (d v)))) ^ 2 ≤
          (∑ i, f.wt i * size ((s (m' i)).atom c) ^ 2) + size l ^ 2)
  auxiliary (m : M) (e : ℕ ↪ ℕ) (x : (s m).X)
      (hx : (s m).Term (Set.range e)ᶜ x) (r : ℝ) :
    let l := (s m).aux x
    ∃ m' : Bool → M, ∃ f : Comparison (s m) (s ∘ m') l (cut l r),
      ∀ c : V → Chamber,
        pair x ((s m).atom (readdr e c)) - pair l ((s m).atom (readdr e c)) ≤
          (∑ i, f.wt i * pair ((s (m' i)).atom c) (f.g i ((s m).atom (readdr e c)))) -
            size ((s m).atom (readdr e c)) ^ 2

end Ops

universe u

/-- Corrected `Tensorization` class taking `Ops.SpaceV2` (with `Comparison.Main.energy`). -/
class TensorizationV2 : Prop where
  tensorize [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ} {M : Type u}
      {s : M → Site w B} (space : Ops.SpaceV2 s) (bill : ℚ → (B → ℝ) → ℝ)
      (fee : ∀ q, IsFee (bill q))
      (init : ∃ m : M, ∀ q, bill q (s m).budget ≤ 1) :
    ∃ m : M, ∃ T : TensorModel (s m), T.Approx bill

/-- Corrected `OpsTheory` class producing `Ops.SpaceV2` (with `Comparison.Main.energy`). -/
class OpsTheoryV2 [TapeTheory] [FlagTheory.{1}] : Prop extends PriceTheory where
  space {D : Script} {p : Nat.Primes} (hp : Unram D.K p) {M : Menu} (hc : Countable M) :
    Ops.SpaceV2 (fun w : Requested D M => w.val.site hp M)

def BlockTensorizationV2 : Prop := TensorizationV2.{3}
def BlockOpsTheoryV2 : Prop := [TapeTheory] → [FlagTheory.{1}] → OpsTheoryV2
def BlockGlueImpossibleToArenaTheoryV2 : Prop :=
  [TapeTheory] → [FlagTheory.{1}] → [InitialTheory] → [OpsTheoryV2] →
  [TensorizationV2.{3}] → [EdgeCollisionV] → [AccessV] →
  Conjectures.Bsd.ShaAvArenaV2.BlockArenaTheory

end Conjectures.Bsd.ShaAvImpossibleV2
