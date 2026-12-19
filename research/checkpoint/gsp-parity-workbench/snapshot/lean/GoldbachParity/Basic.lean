/-!
# GoldbachParity.Basic

Core epistemic classifications, canonical parameters, abstract analytic model
interfaces, and audited claim metadata for the Goldbach Spectral Program (GSP)
Rounds 0–8 research archive.

**Design discipline**:
- Pure Lean 4 standard library (no heavy Mathlib or external tactic dependencies).
- Every theorem statement is packaged as a lightweight interface declaration
  paired with explicit assumptions (`ExternalAssumptions`) and epistemic status
  (`EvidenceLevel`).
- Binary Goldbach remains `EvidenceLevel.openProblem`.
- Round 8 Theorem 2A and Theorem 2B remain `EvidenceLevel.auditPending`.
-/

namespace GoldbachParity

/-- Eight-tier epistemic classification enforced across Rounds 0–8. -/
inductive EvidenceLevel where
  | exactAlgebra          -- Pointwise error-free finite algebraic/combinatorial identity
  | unconditional         -- Rigorous theorem with zero unproven conjectures
  | conditionalOnRHGRH    -- Internal proof explicitly assuming RH / Dirichlet GRH / external bounds
  | exploratoryCandidate  -- Geometric/algebraic candidate missing unified proof (e.g. v5.59–v5.65)
  | auditPending          -- Handoff with explicit open audit obligations (Round 8 Thm 2A/2B, NEW-SF)
  | finiteCheck           -- Exact finite integer/rational verification (never implies asymptotics)
  | noGo                  -- Method-specific obstruction or countermodel (not a global impossibility)
  | openProblem           -- Unproven core arithmetic target
  deriving DecidableEq, Repr

/-- Explicit external analytic assumptions tracked per claim (never hidden as global axioms). -/
structure ExternalAssumptions where
  usesRH             : Bool := false
  usesDirichletGRH   : Bool := false
  usesBettinChandee  : Bool := false
  usesWrightI        : Bool := false
  usesWrightII       : Bool := false
  usesHenriot2014    : Bool := false
  usesShiu1980       : Bool := false
  usesBV             : Bool := false
  deriving DecidableEq, Repr

namespace ExternalAssumptions

def none : ExternalAssumptions := {}

def bvOnly : ExternalAssumptions :=
  { usesBV := true }

def rhAndGRH : ExternalAssumptions :=
  { usesRH := true, usesDirichletGRH := true }

def rhGRHAndBC : ExternalAssumptions :=
  { usesRH := true, usesDirichletGRH := true, usesBettinChandee := true }

def henriotUnconditional : ExternalAssumptions :=
  { usesHenriot2014 := true }

def shiuUnconditional : ExternalAssumptions :=
  { usesHenriot2014 := true, usesShiu1980 := true }

end ExternalAssumptions

/-- Exact rational numbers represented via integer numerator and positive denominator
    for zero-dependency parameter certification in interface declarations. -/
structure RatParam where
  num : Int
  den : Nat
  den_pos : den > 0
  deriving Repr

/-- Canonical frozen parameters across Rounds 0–8 (see `docs/00_notation_conventions_and_evidence_ledger.md`). -/
structure CanonicalParams where
  /-- Single-axis cutoff exponent θ = 7/16 = 1/2 - 2ζ (with ζ = 1/32). -/
  theta       : RatParam := ⟨7, 16, by decide⟩
  /-- Low-edge strip parameter ζ = 1/32. -/
  zeta        : RatParam := ⟨1, 32, by decide⟩
  /-- Product-band redundancy exponent δ = 1/76. -/
  delta       : RatParam := ⟨1, 76, by decide⟩
  /-- Product-band threshold τ = 39/38 - δ = 77/76. -/
  tau         : RatParam := ⟨77, 76, by decide⟩
  /-- Canonical central kernel integral c_F = 13007023 / 519750000 > 1/40. -/
  cF          : RatParam := ⟨13007023, 519750000, by decide⟩
  /-- Round 6B multiscale sieve-limit parameter ε_0 = 1 / 1245184. -/
  eps0Round6B : RatParam := ⟨1, 1245184, by decide⟩
  /-- Round 7 sieve-limit enlargement ratio 155648 / 125 = 1245.184. -/
  sieveRatio  : RatParam := ⟨155648, 125, by decide⟩
  /-- Round 8 true sliver polygon maximum single-axis exponent 497 / 950. -/
  sliverMaxAx : RatParam := ⟨497, 950, by decide⟩
  deriving Repr

/-- Default canonical parameter record for the research archive. -/
def canonicalParams : CanonicalParams := {}

/-- Abstract interface packaging the arithmetic observables on even targets `N`.
    Concrete Mathlib analytic realizations can instantiate this record cleanly. -/
structure AnalyticModel where
  /-- Even target predicate (e.g. `N ≥ 4 ∧ N % 2 = 0`). -/
  IsEvenTarget    : Nat → Prop
  /-- Asymptotic predicate for a real-valued (abstractly indexed) sequence being `o(N)`
      or bounded by `O_B(N (log N)^(-B))`. -/
  MainTerm        : Nat → Int          -- Abstract scaled observable slot for HL main term A_N
  GoldbachSum     : Nat → Int          -- Weighted prime-pair sum G_{F_0}(N)
  ShortPartSum    : Nat → Int          -- Complementary short-cutoff sum A_U(N)
  PureBilinearVV  : Nat → Int          -- Untruncated pure bilinear core C_V(N)
  RawDeepRem      : Nat → Int          -- v5.50 raw deep remainder R_{δ,ζ}^1(N)
  SliverResidual  : Nat → Int          -- Round 8 C_N^(2) complement (2A + 2B)
  /-- Abstract asymptotic order predicates (parameterized by precision tag). -/
  IsPolyLogNeg    : (Nat → Int) → Prop -- O_B(N L^{-B})
  IsIterLogNeg    : (Nat → Int) → Prop -- O_{B,E}(N ℓ^{-E})
  IsPowerSaving   : (Nat → Int) → Prop -- O(N^{1 - c}) for some fixed c > 0
  IsLittleON      : (Nat → Int) → Prop -- o(N)
  IsPointwisePos  : (Nat → Int) → Prop -- > 0 for all sufficiently large even N
  IsOneSidedAbove : (Nat → Int) → Prop -- ≥ -(1 - ϑ) A_N for some fixed ϑ > 0

/-- Machine-checkable metadata entry for a claim selected into the Lean formalization registry. The full research registry is maintained in data/claim_registry.json. -/
structure AuditedClaim where
  id           : String
  round        : String
  title        : String
  level        : EvidenceLevel
  assumptions  : ExternalAssumptions
  docRef       : String
  summary      : String
  deriving Repr

/-- Exact algebraic check that `13007023 / 519750000 > 1 / 40` (kernel integral `c_F > 1/40`). -/
theorem canonical_cF_gt_one_fortieth :
    canonicalParams.cF.num * 40 > canonicalParams.cF.den := by
  decide

/-- Exact algebraic check that `77/76 - 49/100 = 497/950` (true sliver polygon corner). -/
theorem sliver_polygon_corner_exact :
    (77 : Int) * 100 - 49 * 76 = 497 * 8 := by
  decide

/-- Exact algebraic check of Round 7 sieve enlargement ratio `1245184 / 1000 = 155648 / 125`. -/
theorem round7_sieve_ratio_exact :
    (1245184 : Nat) * 125 = 155648 * 1000 := by
  decide

end GoldbachParity
