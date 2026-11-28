/-!
# GoldbachParity.Statements

Top-level umbrella module for **`goldbach-parity-reduction`**.
Re-exports all four modular Lean 4 interface files covering Rounds 0–8:
1. `GoldbachParity.Basic`
2. `GoldbachParity.EarlySpectral` (Round 0: `v2`–`v4.4`)
3. `GoldbachParity.OuterStripping` (Rounds 1–6B: `v4.4`–`v5.58` + Round 6B)
4. `GoldbachParity.HenriotRound8` (Rounds 7–8: enlarged sieve, Henriot 2014, Lemma 1(a), Thm 2A/2B audit, pure bilinear core)

Also exposes `formalizationRegistry` (the selected Lean-facing subset, currently 24 claims) and terminal epistemic status locks. It is not the complete research registry in `data/claim_registry.json`:
- Binary Goldbach (`GSP-GOAL-001`) is `EvidenceLevel.openProblem`.
- Round 8 Theorem 2A & 2B (`GSP-R8-2A`, `GSP-R8-2B`) are `EvidenceLevel.auditPending`.
-/

import GoldbachParity.Basic
import GoldbachParity.EarlySpectral
import GoldbachParity.OuterStripping
import GoldbachParity.HenriotRound8

namespace GoldbachParity

/-- Terminal open goal entry: Binary Goldbach pointwise positivity (`GSP-GOAL-001`). -/
def binaryGoldbachGoalClaim : AuditedClaim :=
  { id := "GSP-GOAL-001"
    round := "Program Goal"
    title := "Binary Goldbach pointwise positivity for every sufficiently large even N"
    level := .openProblem
    assumptions := .none
    docRef := "docs/rounds/R8_sliver_audit_and_pure_bilinear_core.md"
    summary := "OPEN. Equivalent via Round 8 exact identity to lifting C_V(N) strictly above the negative parity floor -HL(N)." }

/-- Lean-facing formalization registry: a curated subset of the full research registry in data/claim_registry.json. -/
def formalizationRegistry : List AuditedClaim :=
  EarlySpectral.earlySpectralClaims ++
  OuterStripping.outerStrippingClaims ++
  HenriotRound8.henriotRound8Claims ++
  [binaryGoldbachGoalClaim]

/-- Epistemic lock: Binary Goldbach is explicitly `openProblem` in this archive. -/
theorem binary_goldbach_remains_open :
    binaryGoldbachGoalClaim.level = .openProblem := rfl

/-- Backward-compatible alias. This is the Lean formalization subset, not the full research registry. -/
abbrev masterRegistry : List AuditedClaim := formalizationRegistry

/-- Epistemic lock: the Lean-facing formalization registry contains exactly 24 selected claims. -/
theorem formalization_registry_count_exact :
    formalizationRegistry.length = 24 := by
  decide

/-- Backward-compatible count lock for the old alias. -/
theorem master_registry_count_exact :
    masterRegistry.length = 24 := by
  decide

/-- Epistemic lock: Every entry in `formalizationRegistry` with id `"GSP-R8-2B"` is `auditPending`. -/
theorem theorem2B_locked_audit_pending :
    formalizationRegistry.all (fun c => c.id != "GSP-R8-2B" || c.level == .auditPending) = true := by
  decide

/-- Epistemic lock: Every entry in `formalizationRegistry` with id `"GSP-R8-2A"` is `auditPending`. -/
theorem theorem2A_locked_audit_pending :
    formalizationRegistry.all (fun c => c.id != "GSP-R8-2A" || c.level == .auditPending) = true := by
  decide

end GoldbachParity
