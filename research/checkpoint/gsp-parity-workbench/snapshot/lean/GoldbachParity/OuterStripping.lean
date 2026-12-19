/-!
# GoldbachParity.OuterStripping

Lightweight Lean 4 interface declarations for **Rounds 1–6B (`v4.4`–`v5.58` + Round 6B)**:
- Round 1–3 (`v4.4`–`v5.30`): Masked Gram invertibility, Ramanujan high-denominator bound,
  Montgomery–Vaughan Hilbert reduction, and Type-I capture theorem.
- Round 4 (`v5.31`–`v5.37`): Minimal-norm zero-mean extension, Mellin gauge conjugation,
  Type-II gcd step geometry, character parity energy `E_+ - E_-`, and non-multiplicative
  single-input information-boundary countermodel (`N_j = 8^j`, `C_a(N_j) ≥ N_j/4000`).
- Round 5 (`v5.38`–`v5.50`): Theorems `BF`, `BP1`–`BP35` (raw deep remainder `R_{δ,ζ}^w`),
  `OB7`–`OB35` (high-prime label bridge), `PF-D` (sharp slow-arc `c = 4`), and `GST-v1.17`
  Appendices A/B `(4 + ε)` linear-sieve dominance and single-anchor sufficiency.
- Round 6A (`v5.51`–`v5.58`): Reflected dispersion `RD`, infinite singleton unit-fibre
  counterexample, Wright I v2 (`W-R1`–`W-R4`), exact double divisor completion
  `(μ * β_V)(t) = Λ(t)`, `W-Divisor`, `O3` equivalence, fixed determinant `-N Δ`,
  and Wright II `WII-BAL-WEDGE`.
- Round 6B: Multiscale squarefree core, `4×4` explicit negative-weight certificate,
  and sharp `N^{1/4}` roughness threshold theorem (`W_N(t)/H² ∈ {0} ∪ [1/16, 1]`).

See `docs/rounds/R1_to_R3_*`, `R4_*`, `R5_*`, `R6a_*`, `R6b_*`.
-/

import GoldbachParity.Basic

namespace GoldbachParity.OuterStripping

/-- Interface: Round 3 (`v5.27`–`v5.28`) Type-I orthogonal complement capture. -/
def TypeICaptureInterface (residualEnergySq bound : Int) : Prop :=
  residualEnergySq ≤ bound

/-- Interface: Round 4 (`v5.37`) single-input non-multiplicative countermodel. -/
structure SingleInputCountermodel where
  seq               : Nat → Int
  MatchesMobiusSq   : ∀ n, seq n * seq n = 0 ∨ seq n * seq n = 1
  PassesPolyTests   : Prop
  LargeReflectedSeq : ∀ j, j ≥ 1 → Prop -- C_a(8^j) ≥ 8^j / 4000

/-- Interface: Round 5 (`v5.50` BP33) reduction of the original ordinary tail to the
    canonical raw deep remainder `R_{δ,ζ}^1(N)` (`A, m > N^{7/16}, Am > N^{77/76}`). -/
def V550RawDeepReductionInterface (M : AnalyticModel) (OrigTail : Nat → Int) : Prop :=
  M.IsPowerSaving (fun N => OrigTail N - M.RawDeepRem N)

/-- Interface: Round 5 (`v5.50` PF-D) sharp slow-arc leading constant `c = 4` at `N / (log L)^3`. -/
def V550SharpSlowArcC4Interface (cSufficient : Nat → Prop) : Prop :=
  cSufficient 4 ∧ ∀ c, c < 4 → ¬ cSufficient c

/-- Interface: Round 6A (`v5.53` `GSP-T-553`) exact double divisor completion identity:
    `(μ * β_V)(t) = Λ(t)` for `t > V`, and `(μ * log)(r) = Λ(r)`. -/
def DoubleDivisorCompletionInterface
    (muBetaConv muLogConv vonMangoldt : Nat → Int) (V : Nat) : Prop :=
  (∀ t, t > V → muBetaConv t = vonMangoldt t) ∧
  (∀ r, r ≥ 1 → muLogConv r = vonMangoldt r)

/-- Exact integer determinant identity (`v5.56` `GSP-T-556`):
    on the affine fibre `m_j = m_0 + k*j`, `h_j = h_0 - n*j` with `n*m_0 + k*h_0 = N`,
    the two-point determinant equals `N * (j1 - j2)` identically. -/
theorem v556_fixed_determinant_identity
    (N m0 h0 n k j1 j2 : Int) (hBase : n * m0 + k * h0 = N) :
    (m0 + k * j1) * (h0 - n * j2) - (m0 + k * j2) * (h0 - n * j1) = N * (j1 - j2) := by
  have h1 :
      (m0 + k * j1) * (h0 - n * j2) - (m0 + k * j2) * (h0 - n * j1)
        = (n * m0 + k * h0) * (j1 - j2) := by
    have a1 : (m0 + k * j1) * (h0 - n * j2)
        = m0 * h0 - m0 * (n * j2) + (k * j1) * h0 - (k * j1) * (n * j2) := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
      omega
    have a2 : (m0 + k * j2) * (h0 - n * j1)
        = m0 * h0 - m0 * (n * j1) + (k * j2) * h0 - (k * j2) * (n * j1) := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
      omega
    have cCross : (k * j1) * (n * j2) = (k * j2) * (n * j1) :=
      calc
        (k * j1) * (n * j2) = k * (j1 * (n * j2)) := Int.mul_assoc k j1 (n * j2)
        _ = k * (j1 * (j2 * n)) := by rw [Int.mul_comm n j2]
        _ = k * ((j1 * j2) * n) := by rw [← Int.mul_assoc j1 j2 n]
        _ = k * ((j2 * j1) * n) := by rw [Int.mul_comm j1 j2]
        _ = k * (j2 * (j1 * n)) := by rw [Int.mul_assoc j2 j1 n]
        _ = k * (j2 * (n * j1)) := by rw [Int.mul_comm j1 n]
        _ = (k * j2) * (n * j1) := (Int.mul_assoc k j2 (n * j1)).symm
    have cM1 : m0 * (n * j1) = (n * m0) * j1 := by
      rw [← Int.mul_assoc, Int.mul_comm m0 n]
    have cM2 : m0 * (n * j2) = (n * m0) * j2 := by
      rw [← Int.mul_assoc, Int.mul_comm m0 n]
    have cK1 : (k * j1) * h0 = (k * h0) * j1 := by
      rw [Int.mul_assoc, Int.mul_comm j1 h0, ← Int.mul_assoc]
    have cK2 : (k * j2) * h0 = (k * h0) * j2 := by
      rw [Int.mul_assoc, Int.mul_comm j2 h0, ← Int.mul_assoc]
    have hRHS : (n * m0 + k * h0) * (j1 - j2)
        = (n * m0) * j1 - (n * m0) * j2 + (k * h0) * j1 - (k * h0) * j2 := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
      omega
    rw [a1, a2, cCross, cM1, cM2, cK1, cK2, hRHS]
    omega
  rw [h1, hBase]

/-- Exact rational verification of Round 6B `(3,3)` quarter-threshold gap:
    `15/128 - 3/64 = 9/128 > 1/16 = 8/128`. -/
theorem round6b_quarter_threshold_gap_exact :
    (15 : Int) * 16 - 3 * 2 * 16 > 128 := by
  decide

/-- Exact rational check of all four `v5.52` Wright I v2 rectangles `W-R1`–`W-R4`
    (scaled by 10000): `15*h1 + 14*nu1 < 80000`, `33*h0 + 36*nu0 > 170000`,
    and `33*h1 + 28*nu1 < 170000`. -/
theorem v552_wright1_four_rectangles_exact :
    (15 * 5005 + 14 * 165 < 80000 ∧ 33 * 5000 + 36 * 160 > 170000 ∧ 33 * 5005 + 28 * 165 < 170000) ∧
    (15 * 5020 + 14 * 145 < 80000 ∧ 33 * 5005 + 36 * 140 > 170000 ∧ 33 * 5020 + 28 * 145 < 170000) ∧
    (15 * 5045 + 14 * 125 < 80000 ∧ 33 * 5022 + 36 * 120 > 170000 ∧ 33 * 5045 + 28 * 125 < 170000) ∧
    (15 * 5080 + 14 *  80 < 80000 ∧ 33 * 5070 + 36 *  75 > 170000 ∧ 33 * 5080 + 28 *  80 < 170000) := by
  decide

/-- Audited claims registry slice for Rounds 1–6B. -/
def outerStrippingClaims : List AuditedClaim :=
  [ { id := "GSP-M-524"
      round := "Round 2 (v5.19–v5.24)"
      title := "N-local masked Gram invertibility and Ramanujan high-denominator average"
      level := .unconditional
      assumptions := .none
      docRef := "docs/rounds/R1_to_R3_central_gram_and_typeI_v44_to_v530.md"
      summary := "Uniformly invertible masked Gram on (q,N)=1; Ramanujan tail ≪ X log(2Q)/Q; 18,441 finite checks." }
  , { id := "GSP-M-530"
      round := "Round 3 (v5.25–v5.30)"
      title := "Hilbert Gram reduction and Type-I orthogonal-complement capture"
      level := .unconditional
      assumptions := .none
      docRef := "docs/rounds/R1_to_R3_central_gram_and_typeI_v44_to_v530.md"
      summary := "Farey Gram error reduced to 2^{ω(N)} Q²; ‖(I-Π)(χ_N U_I)‖₂² ≪ C_c² N Y L² Q⁻² at P = Q²." }
  , { id := "GSP-R-537"
      round := "Round 4 (v5.31–v5.37)"
      title := "Minimal-norm gauge extension and single-input information-boundary countermodel"
      level := .noGo
      assumptions := .none
      docRef := "docs/rounds/R4_local_gauge_and_one_input_barrier_v531_to_v537.md"
      summary := "Singular values 1, √2/p; Borel–Cantelli non-multiplicative sequence with C_a(8^j) ≥ 8^j/4000." }
  , { id := "GSP-R-550"
      round := "Round 5 (v5.38–v5.50)"
      title := "Raw complete-β reduction to R_{δ,ζ}^w, OB bridge, sharp PF c=4, and GST-v1.17 A/B"
      level := .conditionalOnRHGRH
      assumptions := .rhGRHAndBC
      docRef := "docs/rounds/R5_raw_deep_reduction_and_gst_v538_to_v550.md"
      summary := "Captures raw low edges and Am ≤ N^{39/38-δ}; attains sharp c=4 slow-arc constant; 166-node DAG." }
  , { id := "GSP-R-551"
      round := "Round 6A (v5.51)"
      title := "Reflected dispersion RD, singleton unit-fibre family, and short-fibre deletion"
      level := .unconditional
      assumptions := .none
      docRef := "docs/rounds/R6a_reflected_dispersion_wright_and_chowla_v551_to_v558.md"
      summary := "Unconditional exponential saving on RD strip; infinite 1-point nonzero unit fibres; |R_{≤N^{1/152}}| ≪ N^{151/152+o(1)}." }
  , { id := "GSP-C-551-SF"
      round := "Round 6A (2026-11-25)"
      title := "NEW-SF six-endpoint short-fibre refinement (301/304 → 149/152)"
      level := .auditPending
      assumptions := .none
      docRef := "docs/rounds/R6a_reflected_dispersion_wright_and_chowla_v551_to_v558.md"
      summary := "Candidate exponent 149/152 pending prime-by-prime CRT verification of all four original unit masks." }
  , { id := "GSP-R-552"
      round := "Round 6A (v5.52)"
      title := "Wright I v2 four unbalanced rectangles W-R1–W-R4"
      level := .conditionalOnRHGRH
      assumptions := { usesWrightI := true, usesRH := true }
      docRef := "docs/rounds/R6a_reflected_dispersion_wright_and_chowla_v551_to_v558.md"
      summary := "Four rectangles satisfying 33h_0+36ν_0 > 17 and 33h_1+28ν_1 < 17." }
  , { id := "GSP-T-553"
      round := "Round 6A (v5.53–v5.54)"
      title := "Double divisor completion (μ * β_V = Λ) and ordinary vs window parity split"
      level := .exactAlgebra
      assumptions := .none
      docRef := "docs/rounds/R6a_reflected_dispersion_wright_and_chowla_v551_to_v558.md"
      summary := "Exact completion identities, W-Divisor, minimal counterexample P_1={p_1,p_2}, ρ=1/3, O(1) vs log(N/P)." }
  , { id := "GSP-T-556"
      round := "Round 6A (v5.55–v5.56)"
      title := "O3 equivalence and fixed-determinant (-NΔ) four-point Chowla wall"
      level := .exactAlgebra
      assumptions := .none
      docRef := "docs/rounds/R6a_reflected_dispersion_wright_and_chowla_v551_to_v558.md"
      summary := "m_{j1}h_{j2} - m_{j2}h_{j1} = N(j1-j2); N=41 cross-time gcd counterexample; far off-diagonal OPEN." }
  , { id := "GSP-R-558"
      round := "Round 6A (v5.57–v5.58)"
      title := "Wright II balanced box and weighted balanced wedge WII-BAL-WEDGE"
      level := .conditionalOnRHGRH
      assumptions := { usesDirichletGRH := true, usesWrightII := true }
      docRef := "docs/rounds/R6a_reflected_dispersion_wright_and_chowla_v551_to_v558.md"
      summary := "0.509 ≤ b ≤ 0.514, τ+0.001-b < q < b-0.001; main term N^{0.746+o(1)}; asymmetric blind diagonal." }
  , { id := "GSP-R6B-QTR"
      round := "Round 6B (2026-11-25)"
      title := "Multiscale squarefree core and sharp N^{1/4} roughness threshold"
      level := .unconditional
      assumptions := .none
      docRef := "docs/rounds/R6b_multiscale_squarefree_and_quarter_threshold.md"
      summary := "4×4 negative certificate C_N(t) = -5 log t log s; for P^-(ts) > N^{1/4}, W_N(t)/H² ∈ {0} ∪ [1/16, 1]." }
  ]

end GoldbachParity.OuterStripping
