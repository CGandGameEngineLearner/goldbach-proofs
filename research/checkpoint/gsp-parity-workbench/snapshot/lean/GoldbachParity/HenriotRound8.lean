/-!
# GoldbachParity.HenriotRound8

Lightweight Lean 4 interface declarations for **Rounds 7–8**:
- Round 7 exploratory candidates (`v5.59`–`v5.65`: `DUAL-SW/L/R`, strictly `exploratoryCandidate`).
- Round 7 Eq. (3.3)/(9.1) full-valuation `L¹` physical-mask cancellation (`D_* = (2N)^{1/1000}`)
  and Eq. (4.3) `1245.184×` sieve-limit enlargement (`Z_B^*`).
- Round 7 Henriot 2014 New Theorem 5 unconditional weighted rough moments (`N ℓ⁵ / ℓ₂⁴`)
  and standalone elementary alternative bound (`ρ^{154}` + `Z^{-4}`).
- Round 7 growing total-rank compression `K_E(N) = ⌈(E+10)/log 2 * log ℓ⌉` and `N = 11166`
  finite Cauchy counterexample.
- Round 8 Lemma 1(a) unconditional boundary smoothing (`Δ = ℓ^{-(E+6)}`) and 1D decoupling.
- Round 8 strict No-GRH stratification: exact algebra `G_F = A_U + C_V`, unconditional BV+Type-I
  main term `A_U = HL(N) + O_B(N L^{-B})`, and logical scope distinction (`C_V = o(N)` vs `G_F > 0`).
- Round 8 Theorem 2A & Theorem 2B (`1/76` sliver) with explicit **`Theorem2BAuditObligations`**
  (all 9 open obligations locking Theorem 2B strictly to `EvidenceLevel.auditPending`).
- Terminal **Pure Untruncated Bilinear Parity Core** and Selberg negative parity floor `-HL(N)`.

See `docs/rounds/R7_enlarged_sieve_henriot_and_triple_log_core.md` and
`docs/rounds/R8_sliver_audit_and_pure_bilinear_core.md`.
-/

import GoldbachParity.Basic

namespace GoldbachParity.HenriotRound8

/-- All 9 explicit independent-audit obligations required before Round 8 Theorem 2B
    (the `1/76` sliver) can ever be promoted from `auditPending` to `closed`.
    v2.4.0 constructs conditioned squarefree Type-II coefficients (closing CRT inverse
    legality and the unconditional linear main term); full nonzero-frequency triple-Poisson
    Weil summation and the Round 7 restricted bridge remain OPEN. -/
structure Theorem2BAuditObligations where
  /-- #1: Exact J=4 Mobius identity (coefficients 4,-6,4,-1), slot partitions, outer mu^2(ab) conditioning, and support coverage. -/
  hbGroupingSupport       : Prop
  /-- #2: Complete 2D & triple-1D Poisson formulae retaining all `(mn, hk)=1` & rough masks. -/
  poissonCompleteMasks    : Prop
  /-- #3: Exact 1/phi(b) conditional centering on conditioned support, g=1 vanishing, and g>1 bound N^{1773/1900+eps}. -/
  zeroFreqActualNormalization     : Prop
  /-- #4: Universal CRT inverse legality on conditioned support (Prop. 8.1) and full nonzero-frequency Weil summation. -/
  modularInverseLegality  : Prop
  /-- #5: Uniform moving-modulus `(h, aN) = 1` cost in the unconditional linear main term (Prop. 9.1). -/
  mobiusMainTermCoprime   : Prop
  /-- #6: Small-divisor `d ≤ N^{0.01}` length shift across the true `497/950` polygon + tail `d > N^{0.01}`. -/
  smallDivisorShift       : Prop
  /-- #7: Combined dyadic, 1D-Fourier `O(ℓ_2)`, divisor, and endpoint summation budget. -/
  dyadicMellinEndpointSums : Prop
  /-- #8: Full reconciliation of `0.955592 / 0.962171 / 0.963 / 0.964342` exponent ledger. -/
  exponentLedgerReconciled : Prop
  /-- #9: Exact mask-by-mask bridge back to the Round 7 squarefree `Z_B^*` low-rank core. -/
  round7BridgeVerified    : Prop

/-- Round 8 Theorem 2B interface: explicitly conditioned on all 9 audit obligations. -/
def Round8Theorem2BInterface (M : AnalyticModel) (O : Theorem2BAuditObligations)
    (Sliver2B : Nat → Int) : Prop :=
  (O.hbGroupingSupport ∧ O.poissonCompleteMasks ∧ O.zeroFreqActualNormalization ∧
   O.modularInverseLegality ∧ O.mobiusMainTermCoprime ∧ O.smallDivisorShift ∧
   O.dyadicMellinEndpointSums ∧ O.exponentLedgerReconciled ∧ O.round7BridgeVerified) →
  M.IsPolyLogNeg Sliver2B

/-- Round 8 pure algebraic No-GRH identity (`GSP-R8-ALG-001`):
    for every even target `N`, `G_{F_0}(N) = A_U(N) + C_V(N)` with zero error and zero RH/GRH;
    all three observables use the same coprime-pair domain `(t,s)=1`. -/
def Round8ExactAlgebraSplit (M : AnalyticModel) : Prop :=
  ∀ N, M.IsEvenTarget N → M.GoldbachSum N = M.ShortPartSum N + M.PureBilinearVV N

/-- Round 8 unconditional Bombieri–Vinogradov + elementary Type-I main term for frozen `U`
    (`θ = 7/16 < 1/2`): `A_U(N) = HL(N) + O_B(N L^{-B})` on the same coprime-pair domain. -/
def Round8UnconditionalMainTerm (M : AnalyticModel) : Prop :=
  M.IsPolyLogNeg (fun N => M.ShortPartSum N - M.MainTerm N)

/-- Consequence: unconditional reduction identity (zero RH/GRH) expressing the pure
    untruncated bilinear parity core `C_V(N) = G_{F_0}(N) - HL(N) + O_B(N L^{-B})`. -/
theorem round8_pure_bilinear_core_identity
    (M : AnalyticModel)
    (hAlg : Round8ExactAlgebraSplit M)
    (hMain : Round8UnconditionalMainTerm M)
    (hCong : ∀ f g : Nat → Int, (∀ N, M.IsEvenTarget N → f N = g N) →
      M.IsPolyLogNeg f → M.IsPolyLogNeg g) :
    M.IsPolyLogNeg (fun N => M.GoldbachSum N - M.MainTerm N - M.PureBilinearVV N) := by
  apply hCong (fun N => M.ShortPartSum N - M.MainTerm N)
  · intro N hN
    have hEq := hAlg N hN
    omega
  · exact hMain

/-- Logical scope distinction (`GSP-R8-LOGIC-001`):
    `C_V(N) = o(N)` is strictly stronger than one-sided Goldbach positivity `G_{F_0}(N) > 0`;
    in the Selberg binary parity fake model, `G_fake(N) = 0` forces `C_V_fake(N) = -HL(N) + o(N)`. -/
def SelbergNegativeParityFloor (M : AnalyticModel) (FakeVV : Nat → Int) : Prop :=
  M.IsLittleON (fun N => FakeVV N + M.MainTerm N)

/-- Exact rational verification of Round 7 Eq. (3.3) product-box index `11/40 + (19/20)*(77/76) = 99/80`
    and splicing margin `1/126 - 7/3000 = 353/63000 > 1/200`. -/
theorem round7_rational_margins_exact :
    (11 * 76 + 19 * 77 * 2 = 99 * 38) ∧
    (3000 - 7 * 126 = 353 * 6) ∧
    (353 * 200 > 63000) := by
  decide

/-- Audited claims registry slice for Rounds 7–8. -/
def henriotRound8Claims : List AuditedClaim :=
  [ { id := "GSP-C-565"
      round := "Round 7A (v5.59–v5.65)"
      title := "Exploratory Vaughan product lift DUAL-SW / DUAL-L / DUAL-R"
      level := .exploratoryCandidate
      assumptions := { usesDirichletGRH := true, usesWrightII := true }
      docRef := "docs/rounds/R7_enlarged_sieve_henriot_and_triple_log_core.md"
      summary := "Exact Perron twist A^z q^z d^{-z}; ceiling max(a,r) < 17/33; unified progression lemma unproved." }
  , { id := "GSP-R7-EQ33"
      round := "Round 7B–C (2026-11-25)"
      title := "Unrestricted low-level physical-mask L¹ bound (3.3) and 1245.184× sieve enlargement (4.3)"
      level := .conditionalOnRHGRH
      assumptions := .rhGRHAndBC
      docRef := "docs/rounds/R7_enlarged_sieve_henriot_and_triple_log_core.md"
      summary := "D_* = (2N)^{1/1000} with N^{1-1/200} L¹ bound (excluding I_{(1,1)}); Z_B^* / Z_B^{(6)} exponent ratio = 1245.184." }
  , { id := "GSP-R7-HENRIOT"
      round := "Round 7D (2026-11-25)"
      title := "Henriot 2014 New Theorem 5 weighted rough moments and standalone elementary bound"
      level := .unconditional
      assumptions := .henriotUnconditional
      docRef := "docs/rounds/R7_enlarged_sieve_henriot_and_triple_log_core.md"
      summary := "V_{sf, Z_B^*} ≪_B N ℓ⁵ / ℓ₂⁴ unconditionally; standalone elementary bound N S_0² ρ^{154} + N L³ ρ^{140} Z^{-4}." }
  , { id := "GSP-R7-RANK"
      round := "Round 7E–F (2026-11-25)"
      title := "Triple-log rank compression K_E(N) and N = 11166 finite Cauchy counterexample"
      level := .unconditional
      assumptions := .henriotUnconditional
      docRef := "docs/rounds/R7_enlarged_sieve_henriot_and_triple_log_core.md"
      summary := "K_E(N) = ⌈(E+10)/log 2 * log ℓ⌉ gives O_{B,E}(N ℓ^{-E}); N=11166 (21 rank-3, 5 pairs) refutes generic algebraic Cauchy." }
  , { id := "GSP-R8-L1A"
      round := "Round 8 (2026-11-26)"
      title := "Unconditional boundary smoothing Lemma 1(a) and 1D Fourier decoupling"
      level := .unconditional
      assumptions := .shiuUnconditional
      docRef := "docs/rounds/R8_sliver_audit_and_pure_bilinear_core.md"
      summary := "Smoothing error O_{B,E}(N ℓ^{-E}) with Δ = ℓ^{-(E+6)}; 1D decoupling gives g̃_{t(ξ)}(p) ≡ 0 and L¹ norm O(ℓ_2)." }
  , { id := "GSP-R8-ALG-001"
      round := "Round 8 (2026-11-27)"
      title := "Unconditional No-GRH algebraic expansion Λ = U + V and BV main term A_U"
      level := .unconditional
      assumptions := .bvOnly
      docRef := "docs/rounds/R8_sliver_audit_and_pure_bilinear_core.md"
      summary := "Exact G_F = A_U + C_V (zero RH/GRH); frozen θ = 7/16 < 1/2 yields A_U = HL(N) + O_B(N L^{-B}) via BV + Type-I." }
  , { id := "GSP-R8-2A"
      round := "Round 8 (2026-11-26)"
      title := "Round 8 Theorem 2A: sub-half region min(m,h) ≤ N^{0.49}"
      level := .auditPending
      assumptions := .rhAndGRH
      docRef := "docs/rounds/R8_sliver_audit_and_pure_bilinear_core.md"
      summary := "GRH large-sieve handoff claiming O(N^{1-0.005}); full source proof and Round 7 bridge pending audit." }
  , { id := "GSP-R8-2B"
      round := "Round 8 (2026-11-26/27)"
      title := "Round 8 Theorem 2B: 1/76 sliver (9 open obligations; true polygon corner 497/950 → 0.964342)"
      level := .auditPending
      assumptions := .none
      docRef := "docs/rounds/R8_sliver_audit_and_pure_bilinear_core.md"
      summary := "Reconciles 0.955592 / 0.962171 / 0.963 against true polygon worst 0.964342; locked AUDIT-PENDING until all 9 obligations close." }
  , { id := "GSP-R8-CORE-001"
      round := "Round 8 (Terminal)"
      title := "Pure untruncated bilinear parity core C_V(N) and Selberg negative parity floor"
      level := .openProblem
      assumptions := .none
      docRef := "docs/rounds/R8_sliver_audit_and_pure_bilinear_core.md"
      summary := "∑ V(t)V(s)F_0 = G_F(N) - HL(N) + O_B(NL^{-B}); pointwise positivity requires lifting C_V strictly above -HL(N)." }
  ]

end GoldbachParity.HenriotRound8
