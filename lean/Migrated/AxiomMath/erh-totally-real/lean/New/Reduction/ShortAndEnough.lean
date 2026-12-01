import Lib.General.NumberTheory.TotallyRealBase
import New.Derivatives.Divisibility.AuxPrimeObjects
import New.Reduction.IntegralTargetForms
import New.Reduction.Lattices.ModelFieldSource
import New.Spanning.SecondMoment.SpanningTheorem
import New.Spanning.Unfolding.PeriodMapConjugation
import New.UpperBound.Divisibility.LocalDivisibility
import New.UpperBound.Seesaw.SeesawIdentity
import New.UpperBound.Size.ArchimedeanSize

/-!
# Theorem A (short forms) and Theorem B (enough forms)

The source is the space `ramifiedSourceForms` of ramified source forms. It lies in the space
`SourceForm` of all source forms, whose dimension is written `D_X`. The target is the space
`targetForms`, whose dimension `D.targetDim` is written `d_T`. We define the translates `s 𝔭` of the
map `𝔭` from the source to the target and prove Theorems A and B: the source is spanned by integral
forms `φ` whose images `s 𝔭 φ` have short lifts `Θ₁ s 𝔭 φ`, these images have small index, and the
images of few translates span almost all of the target.

Notions from other files:
* `D.poincare` is the Poincaré map `𝒫` from source forms to the forms on `Y₀`, without the factor
  `poincareScale`, which the number `c_ss` (`D.seesawConst`, entering as its inverse in
  `D.scaledInclusion`) absorbs. `D.chosenGL` is the finite group `Ḡ` acting on the forms on `Y₀`,
  with the central projection `e₀` to the good part.
* `D.Θ ϑ` is the chain of lifts `Θ_ϑ` of target forms for the twist `ϑ`.
* `D.targetLattice` records which target forms are integral at each `ι`, and its `IndexLe y δ` says
  that at every `ι ∣ l` the family `y` becomes integral with loss `δ_l`, where `∑ δ_l log l ≤ δ`.
* `D.gain l` is the divisibility asked of the chain at `l`; `D.errorUnit` is `f a log³ b`, with
  `D.logB` standing for `log b`.
-/

noncomputable section

/-! ## Auxiliary-prime upper-gain contract consumers (`ERH.AuxPrimeUpperContract`, R13 / PR `#1262`) -/

namespace ERH

open Module Finset Submodule Real New New.Data LevelPlaces.LevelForm
open scoped NumberField

open scoped Classical in
/-- **Exact auxiliary-prime clipped charge `g_{P, v}` (PR `#1262` §2 eq. (2),
`auxiliary-upper-assembly.md`):**
`g_{P, v} = m * ∑_{t ≥ 1} [β_t (|A| (a / P^t - o)⁺ + k_r |B| (b / P^t - o)⁺) - |B| 1_{P^t ≡ 1 (q₀)} η_t ((a / P^t - o)⁺ - (a / P^t - b)⁺)]`. -/
def auxPrimeClippedCharge {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P) (P_aux : ℕ) (β η : ℕ → ℝ) : ℝ :=
  D.m * ∑' t : ℕ,
    if 0 < t then
      β t * (#D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ +
          D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺)) -
        (if (P_aux : ZMod P.q₀) ^ t = 1 then
          #D.bPlaces * η t *
            ((D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺)
         else 0)
    else 0

open scoped Classical in
/-- **PR `#1262` §3 eq. (10): the Cartier baseline `b_{P, v}` dominates the exact clipped charge
`g_{P, v}`** whenever `P_aux ≥ 2`, `0 ≤ β t ≤ 1`, `0 ≤ η t`, and
`∑'_{t > 0} β t / P_aux ^ t ≤ G_rate`. -/
theorem auxPrimeClippedCharge_le_baseline
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P) {P_aux : ℕ} (hP2 : 2 ≤ P_aux)
    {β η : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) (hη0 : ∀ t, 0 ≤ η t)
    {G_rate : ℝ} (hG : (∑' t : ℕ, if 0 < t then β t / (P_aux : ℝ) ^ t else 0) ≤ G_rate) :
    auxPrimeClippedCharge D P_aux β η ≤
      D.m * (#D.aPlaces * D.a + D.k * (#D.bPlaces * D.b)) * G_rate := by
  have hP1 : (1 : ℝ) < P_aux := mod_cast (by omega : 1 < P_aux)
  have h_o_le_b : (D.a / D.x₁ : ℝ) ≤ D.b := D.le_of_hasLogBound
  have h_o_nn : (0 : ℝ) ≤ D.a / D.x₁ := by positivity
  let C : ℝ := #D.aPlaces * D.a + D.k * (#D.bPlaces * D.b)
  have hC_nn : 0 ≤ C := by positivity
  have h_summ_geom : Summable fun t : ℕ ↦ ((P_aux : ℝ)⁻¹) ^ t :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hP1)
  have h_summ_β : Summable fun t : ℕ ↦ if 0 < t then β t / (P_aux : ℝ) ^ t else 0 := by
    refine h_summ_geom.of_nonneg_of_le (fun t ↦ by split_ifs <;> [exact div_nonneg (hβ0 t) (by positivity); exact le_rfl]) fun t ↦ ?_
    split_ifs
    · rw [inv_pow, ← one_div]
      exact div_le_div_of_nonneg_right (hβ1 t) (by positivity)
    · positivity
  have h_summ_first :
      Summable fun t : ℕ ↦
        if 0 < t then
          β t * (#D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ +
            D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺))
        else 0 := by
    refine (h_summ_β.mul_left C).of_nonneg_of_le (fun t ↦ by split_ifs <;> [exact mul_nonneg (hβ0 t) (by positivity); exact le_rfl]) fun t ↦ ?_
    split_ifs with ht
    · have h1 : (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ ≤ D.a / (P_aux : ℝ) ^ t := by
        rw [posPart_def]; exact max_le (sub_le_self _ h_o_nn) (by positivity)
      have h2 : (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ ≤ D.b / (P_aux : ℝ) ^ t := by
        rw [posPart_def]; exact max_le (sub_le_self _ h_o_nn) (by positivity)
      have h_inner :
          #D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ +
            D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺) ≤
            C / (P_aux : ℝ) ^ t := by
        calc _ ≤ #D.aPlaces * (D.a / (P_aux : ℝ) ^ t) +
                  D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t)) := by gcongr
          _ = C / (P_aux : ℝ) ^ t := by dsimp only [C]; ring
      calc β t * _ ≤ β t * (C / (P_aux : ℝ) ^ t) := mul_le_mul_of_nonneg_left h_inner (hβ0 t)
        _ = C * (β t / (P_aux : ℝ) ^ t) := by ring
    · simp
  -- The subtracted heavy-correction term vanishes for `t ≥ clog P_aux ⌈x₁⌉₊`, hence is summable.
  have h_summ_sub :
      Summable fun t : ℕ ↦
        if 0 < t then
          if (P_aux : ZMod P.q₀) ^ t = 1 then
            #D.bPlaces * η t *
              ((D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺)
          else 0
        else 0 := by
    refine summable_of_ne_finset_zero (s := range (Nat.clog P_aux ⌈D.x₁⌉₊)) fun t ht ↦ ?_
    have h_pow : D.x₁ ≤ (P_aux : ℝ) ^ t := (Nat.le_ceil D.x₁).trans <| mod_cast
      (Nat.le_pow_clog (by omega : 1 < P_aux) _).trans
        (Nat.pow_le_pow_right (by omega : 0 < P_aux) (by simpa using ht))
    have h_zero1 : (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ = 0 :=
      posPart_eq_zero.2 <| sub_nonpos.2 <|
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (HasLogBound.pos D) h_pow
    have h_zero2 : (D.a / (P_aux : ℝ) ^ t - D.b)⁺ = 0 :=
      posPart_eq_zero.2 <| sub_nonpos.2 <|
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (HasLogBound.pos D) h_pow).trans h_o_le_b
    simp [h_zero1, h_zero2]
  have h_tsum_le :
      (∑' t : ℕ,
        if 0 < t then
          β t * (#D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ +
              D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺)) -
            (if (P_aux : ZMod P.q₀) ^ t = 1 then
              #D.bPlaces * η t *
                ((D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺)
             else 0)
        else 0) ≤
      C * ∑' t : ℕ, if 0 < t then β t / (P_aux : ℝ) ^ t else 0 := by
    rw [← tsum_mul_left]
    have h_summ_lhs : Summable fun t : ℕ ↦
        if 0 < t then
          β t * (#D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ +
              D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺)) -
            (if (P_aux : ZMod P.q₀) ^ t = 1 then
              #D.bPlaces * η t *
                ((D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺)
             else 0)
        else 0 := by
      have h_eq : (fun t : ℕ ↦
          if 0 < t then
            β t * (#D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ +
                D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺)) -
              (if (P_aux : ZMod P.q₀) ^ t = 1 then
                #D.bPlaces * η t *
                  ((D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺)
               else 0)
          else 0) =
          fun t : ℕ ↦
            (if 0 < t then
              β t * (#D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ +
                  D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺))
            else 0) -
            (if 0 < t then
              if (P_aux : ZMod P.q₀) ^ t = 1 then
                #D.bPlaces * η t *
                  ((D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺)
              else 0
            else 0) := by
        ext t; split_ifs <;> ring
      rw [h_eq]
      exact h_summ_first.sub h_summ_sub
    refine h_summ_lhs.tsum_le_tsum (fun t ↦ ?_) (h_summ_β.mul_left C)
    split_ifs with ht hmod
    · have h_sub_nn :
          0 ≤ #D.bPlaces * η t *
            ((D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺) := by
        refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hη0 t)) ?_
        have : (D.a / (P_aux : ℝ) ^ t - D.b)⁺ ≤ (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ := by
          rw [posPart_def, posPart_def]; exact max_le_max_right 0 (sub_le_sub_left h_o_le_b _)
        linarith
      have h1 : (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ ≤ D.a / (P_aux : ℝ) ^ t := by
        rw [posPart_def]; exact max_le (sub_le_self _ h_o_nn) (by positivity)
      have h2 : (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ ≤ D.b / (P_aux : ℝ) ^ t := by
        rw [posPart_def]; exact max_le (sub_le_self _ h_o_nn) (by positivity)
      have h_first_le :
          β t * (#D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ +
              D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺)) ≤
            C * (β t / (P_aux : ℝ) ^ t) := by
        calc _ ≤ β t * (#D.aPlaces * (D.a / (P_aux : ℝ) ^ t) +
                  D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t))) := by gcongr; exact hβ0 t
          _ = C * (β t / (P_aux : ℝ) ^ t) := by dsimp only [C]; ring
      linarith
    · have h1 : (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ ≤ D.a / (P_aux : ℝ) ^ t := by
        rw [posPart_def]; exact max_le (sub_le_self _ h_o_nn) (by positivity)
      have h2 : (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ ≤ D.b / (P_aux : ℝ) ^ t := by
        rw [posPart_def]; exact max_le (sub_le_self _ h_o_nn) (by positivity)
      rw [sub_zero]
      calc _ ≤ β t * (#D.aPlaces * (D.a / (P_aux : ℝ) ^ t) +
                D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t))) := by gcongr; exact hβ0 t
        _ = C * (β t / (P_aux : ℝ) ^ t) := by dsimp only [C]; ring
    · simp
  rw [auxPrimeClippedCharge]
  calc (D.m : ℝ) * _ ≤ (D.m : ℝ) * (C * ∑' t : ℕ, if 0 < t then β t / (P_aux : ℝ) ^ t else 0) :=
        mul_le_mul_of_nonneg_left h_tsum_le (Nat.cast_nonneg _)
    _ ≤ (D.m : ℝ) * (C * G_rate) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hG hC_nn) (Nat.cast_nonneg _)
    _ = D.m * (#D.aPlaces * D.a + D.k * (#D.bPlaces * D.b)) * G_rate := by dsimp only [C]; ring

open scoped Classical in
/-- **Unified geometric local-model data at a reading `[New.PadicPlace P_aux]`** (PR `#1262` §§1, 3 /
`auxiliary-upper-local-audit.md` §2 eqs. (2)–(3) / `v5-M9-erh-2.md` eqs. (33), (44) /
`intrinsic-translated-schur-erh-17.md`, with per-place multigraded jet scaling
`Space.jetSeriesPi`, M-7 — **ONE general definition, ZERO packaged `HasPairForm` or intermediate
tame/native struct stack**):
* All `ℂ_P`-scale/divisibility constants (`auxPrimeCommonKappa`, `auxPrimeClassScale`,
  `auxPrimeLocalMod`, `auxPrimePiRam`) are constructed unconditionally in `AuxPrimeObjects.lean`;
* `h_disj_fst`, `h_cls_rel`, and `h_deg ≤ 2` follow directly from `blockOf`,
  `auxPrime_placeClass_eq_of_frobCongr`, and `auxPrime_card_frobPartners_le_two`;
* On `e_w = 2` ramified blocks (`isRamified b = true`), the Appell–Humbert exponent satisfies the
  Hessian congruence `Ξ_b ≡ c_ram • ∑_i (2 A_i A_{m i} - X_i X_{m i}) (mod π_ram)`
  (`dvd_sub_varietySum_of_ramifiedHessian`); on `e_w = 1` blocks (`false`), `varietySum (mod P_aux)`;
* Specializes directly (no bridge, no duplicate) both to multi-block CM abelian varieties with
  uniform principal-line generators (`AuxPrimeGeometricData.of_principalLine_generators`, using
  `auxPrimeBlockOf` + `auxPrime_rep_of_span_embValRing`) and unconditionally to the actual CM
  elliptic curve `P.cmCurve` at `k = ℚ` (`hasAuxPrimeGeometricData_rat`). -/
structure AuxPrimeGeometricData
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P)
    (D_norm : Type) [Field D_norm] [NumberField D_norm] [NumberField.IsTotallyReal D_norm]
    (ς₀ : NumberField.InfinitePlace D_norm) (P_aux : ℕ) [Fact P_aux.Prime] [New.PadicPlace P_aux]
    (s_scale : D.Φ → ℂ) (G_rate : New.FinPlace D_norm → ℝ) where
  /-- Index type of conjugate-pair blocks above `P_aux` (`Unit` for 1-curve `k = ℚ`,
  `Sym2 (FinPlace D.E)` via `auxPrimeBlockOf` for multi-block CM abelian varieties). -/
  Block : Type
  [fintypeBlock : Fintype Block]
  blockOf : D.Φ → Block
  /-- Ramification class of each block (`true` for `e_w = 2` above `(δ)`, `false` for `e_w = 1`). -/
  isRamified : Block → Bool
  /-- Residue-row index type of each block `b`. -/
  Row : Block → Type
  [fintypeRow : ∀ b, Fintype (Row b)]
  [decEqRow : ∀ b, DecidableEq (Row b)]
  row : ∀ b, D.Φ → Row b
  /-- Native Cartier radii `ϖ τ` (`‖ϖ τ‖ = P_aux ^ (-ρ τ)`). -/
  ϖ : D.Φ → ℂ_[P_aux]
  ϖ₀ : ∀ b, Row b → ℂ_[P_aux]
  hϖ_row : ∀ (b : Block) (τ : D.Φ), ϖ₀ b (row b τ) = ϖ τ
  ρ : D.Φ → ℝ
  hϖ : ∀ τ : D.Φ, ‖ϖ τ‖ = (P_aux : ℝ) ^ (-ρ τ)
  hρ_nn : ∀ τ : D.Φ, 0 ≤ 1 / ((P_aux : ℝ) - 1) - ρ τ
  hρ_ge : ∀ τ ∈ D.aPlaces ∪ D.bPlaces,
    G_rate (primeBelow ς₀ (p := P_aux)) ≤ 1 / ((P_aux : ℝ) - 1) - ρ τ
  /-- Integral ramified Hessian scalar `c_ram` (for `e_w = 2`) and unramified coupling coefficients
  `l_unram` (for `e_w = 1`). -/
  c_ram : valRingCp P_aux
  l_unram : ℕ → ℕ → valRingCp P_aux
  /-- Native local Appell–Humbert / theta factor `θ b` (`v5-M9-erh-2.md` eqs. (33), (44)). -/
  θ : ∀ b, MvPowerSeries (Row b) ℂ_[P_aux]
  W : ∀ b, MvPowerSeries (Row b) (valRingCp P_aux)
  Ξ : ∀ b, MvPowerSeries (Row b) (valRingCp P_aux)
  ptn : ∀ b, Row b → ℕ → Row b
  hΞ_zero : ∀ b, MvPowerSeries.constantCoeff (Ξ b) = 0
  h_theta : ∀ b, (θ b).rescale (ϖ₀ b) =
    seriesToCp (W b) *
      expSubst (((auxPrimeClassScale P_aux (isRamified b) : ℂ_[P_aux]) *
        auxPrimeCommonKappa P_aux) • seriesToCp (Ξ b))
  /-- For `e_w = 2` ramified blocks (`isRamified b = true`): native Frobenius permutation `g` and
  commuting conjugation involution `m` realizing `ptn b r e = m (g^[e] r)` and the eq. (2)
  Appell–Humbert Hessian congruence `Ξ_b ≡ c_ram • ∑_i (2 A_i A_{m i} - X_i X_{m i}) (mod π_ram)`. -/
  hΞ_ram : ∀ b, isRamified b = true →
    ∃ g m : Equiv.Perm (Row b),
      (∀ r, m (m r) = r) ∧ (∀ r, m (g r) = g (m r)) ∧
      (∀ r e, ptn b r e = m (g^[e] r)) ∧
      MvPowerSeries.C (auxPrimePiRam P_aux) ∣
        Ξ b - c_ram • ∑ i : Row b,
          (2 • (frobeniusArtinSeries (p := P_aux) g i *
            frobeniusArtinSeries (p := P_aux) g (m i)) -
            (MvPowerSeries.X i : MvPowerSeries (Row b) (valRingCp P_aux)) * MvPowerSeries.X (m i))
  /-- For `e_w = 1` unramified blocks (`isRamified b = false`): standard `varietySum` congruence
  modulo `P_aux`. -/
  hΞ_unram : ∀ b, isRamified b = false →
    MvPowerSeries.C (P_aux : valRingCp P_aux) ∣ Ξ b - varietySum (ptn b) (fun _ ↦ l_unram)
  /-- Fixed blockwise Frobenius-twisted Gram matrix `U b` (independent of the datum `f`). -/
  U : ∀ b, Row b → ℕ → D.Φ × D.Φ → valRingCp P_aux
  /-- Nonzero Gram couplings on block `b` have first coordinate in block `b` (`blockOf`) and
  satisfy the mod-`m_{ℂ_P}` Frobenius congruence on `P.ζ` and `𝓞 k`. -/
  h_supp : ∀ (b : Block) (r : Row b) (t : ℕ) (z : D.Φ × D.Φ),
    row b z.1 = r → row b z.2 = ptn b r t → U b r t z ≠ 0 →
      blockOf z.1 = b ∧
      ‖ιₚ (starRingEnd ℂ (Φ z.1 (P.ζ D.towerExp))) ^ P_aux ^ t -
        ιₚ (Φ z.2 (P.ζ D.towerExp))‖ < 1 ∧
      ∀ x : 𝓞 k,
        ‖ιₚ (Φ z.1 (algebraMap k D.E x)) ^ P_aux ^ t -
          ιₚ (Φ z.2 (algebraMap k D.E x))‖ < 1
  /-- Theta-product representation on `Parameters.standardData (D.homX j) 1` (per-place
  `Space.jetSeriesPi`, M-7): each standard datum `f` admits a finite integral frame `(J_f, μ_f, m_f)`
  matching the fixed Gram matrix `U b` modulo `auxPrimeLocalMod P_aux (isRamified b)`, a power
  `N_f`, and a `ϖ`-integral residual series `H_f`. -/
  h_rep : ∀ j < D.m, ∀ f ∈ (Parameters.standardData (p := P_aux) (D.homX j) 1 : Set _),
    ∃ (J_f : Block → Type) (_ : ∀ b, Fintype (J_f b))
      (μ_f : ∀ b, J_f b → D.Φ × (D.X (j + 1) × D.X j) → valRingCp P_aux)
      (m_f : ∀ b, J_f b → ℕ) (N_f : ℕ)
      (H_f : MvPowerSeries (D.Φ × D.X (j + 1) × D.X j) ℂ_[P_aux]),
      (∀ (b : Block) (r : Row b) (e j' : ℕ),
        (if isRamified b then c_ram * ramifiedHessianCoeff (p := P_aux) e j' else l_unram e j') ≠ 0 →
        ∀ x y : D.Φ × (D.X (j + 1) × D.X j), row b x.1 = r → row b y.1 = ptn b r e →
          auxPrimeLocalMod P_aux (isRamified b) ∣
            ∑ i : J_f b, m_f b i * (μ_f b i x ^ P_aux ^ e * μ_f b i y) -
              if x.2 = y.2 then U b r e (x.1, y.1) else 0) ∧
      H_f.rescale (fun z : D.Φ × D.X (j + 1) × D.X j ↦ ϖ z.1) ∈ seriesToCp.range ∧
      ((D.homX j).jetSeriesPi
        (fun τ ↦ s_scale τ * D.periodProfile τ) f).map ιₚ =
        (∏ b : Block,
          ∏ i : J_f b, (θ b).subst (fun r : Row b ↦ seriesToCp (rowForm (row b) (μ_f b i) r)) ^
            m_f b i) ^ N_f * H_f

attribute [instance] AuxPrimeGeometricData.fintypeBlock AuxPrimeGeometricData.fintypeRow
  AuxPrimeGeometricData.decEqRow

/-- Reading-uniform geometric local-model hypothesis for PR `#1262` §3 at `P_aux`: every
`P_aux`-adic reading admits `AuxPrimeGeometricData`. -/
def HasAuxPrimeGeometricData
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P)
    (D_norm : Type) [Field D_norm] [NumberField D_norm] [NumberField.IsTotallyReal D_norm]
    (ς₀ : NumberField.InfinitePlace D_norm) (P_aux : ℕ) [Fact P_aux.Prime]
    (s_scale : D.Φ → ℂ) (G_rate : New.FinPlace D_norm → ℝ) : Prop :=
  ∀ [New.PadicPlace P_aux], Nonempty (AuxPrimeGeometricData D D_norm ς₀ P_aux s_scale G_rate)

open scoped Classical in
/-- **Principal-line multi-block constructor for `AuxPrimeGeometricData`** (`erh-17` eq. (7)):
specializes `AuxPrimeGeometricData` to a multi-block CM abelian variety (`blockOf = auxPrimeBlockOf`)
with a uniform principal-line frame `(J, μ, m, H_blk)` on `D.Φ × Unit` verified on a generating set
`S_gen j` spanning `Parameters.standardData (D.homX j) 1` over `embValRing` (lifted to all of
`standardData` via `auxPrime_rep_of_span_embValRing`). -/
noncomputable def AuxPrimeGeometricData.of_principalLine_generators
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} {D : New.Data P}
    {D_norm : Type} [Field D_norm] [NumberField D_norm] [NumberField.IsTotallyReal D_norm]
    {ς₀ : NumberField.InfinitePlace D_norm} {P_aux : ℕ} [Fact P_aux.Prime] [New.PadicPlace P_aux]
    {s_scale : D.Φ → ℂ} {G_rate : New.FinPlace D_norm → ℝ}
    (isRamified : Sym2 (FinPlace D.E) → Bool)
    (Row : Sym2 (FinPlace D.E) → Type)
    [∀ b, Fintype (Row b)] [∀ b, DecidableEq (Row b)]
    (row : ∀ b, D.Φ → Row b)
    (ϖ : D.Φ → ℂ_[P_aux]) (ϖ₀ : ∀ b, Row b → ℂ_[P_aux])
    (hϖ_row : ∀ b τ, ϖ₀ b (row b τ) = ϖ τ)
    (ρ : D.Φ → ℝ) (hϖ : ∀ τ, ‖ϖ τ‖ = (P_aux : ℝ) ^ (-ρ τ))
    (hρ_nn : ∀ τ, 0 ≤ 1 / ((P_aux : ℝ) - 1) - ρ τ)
    (hρ_ge : ∀ τ ∈ D.aPlaces ∪ D.bPlaces,
      G_rate (primeBelow ς₀ (p := P_aux)) ≤ 1 / ((P_aux : ℝ) - 1) - ρ τ)
    (c_ram : valRingCp P_aux) (l_unram : ℕ → ℕ → valRingCp P_aux)
    (θ : ∀ b, MvPowerSeries (Row b) ℂ_[P_aux])
    (W Ξ : ∀ b, MvPowerSeries (Row b) (valRingCp P_aux))
    (ptn : ∀ b, Row b → ℕ → Row b)
    (hΞ_zero : ∀ b, MvPowerSeries.constantCoeff (Ξ b) = 0)
    (h_theta : ∀ b, (θ b).rescale (ϖ₀ b) =
      seriesToCp (W b) *
        expSubst (((auxPrimeClassScale P_aux (isRamified b) : ℂ_[P_aux]) *
          auxPrimeCommonKappa P_aux) • seriesToCp (Ξ b)))
    (hΞ_ram : ∀ b, isRamified b = true →
      ∃ g m : Equiv.Perm (Row b),
        (∀ r, m (m r) = r) ∧ (∀ r, m (g r) = g (m r)) ∧
        (∀ r e, ptn b r e = m (g^[e] r)) ∧
        MvPowerSeries.C (auxPrimePiRam P_aux) ∣
          Ξ b - c_ram • ∑ i : Row b,
            (2 • (frobeniusArtinSeries (p := P_aux) g i *
              frobeniusArtinSeries (p := P_aux) g (m i)) -
              (MvPowerSeries.X i : MvPowerSeries (Row b) (valRingCp P_aux)) * MvPowerSeries.X (m i)))
    (hΞ_unram : ∀ b, isRamified b = false →
      MvPowerSeries.C (P_aux : valRingCp P_aux) ∣ Ξ b - varietySum (ptn b) (fun _ ↦ l_unram))
    (J : Sym2 (FinPlace D.E) → Type) [∀ b, Fintype (J b)]
    (μ : ∀ b, J b → D.Φ × Unit → valRingCp P_aux) (m : ∀ b, J b → ℕ)
    (U : ∀ b, Row b → ℕ → D.Φ × D.Φ → valRingCp P_aux)
    (h_gram : ∀ b r e j',
      (if isRamified b then c_ram * ramifiedHessianCoeff (p := P_aux) e j' else l_unram e j') ≠ 0 →
      ∀ x y : D.Φ × Unit, row b x.1 = r → row b y.1 = ptn b r e →
        auxPrimeLocalMod P_aux (isRamified b) ∣
          ∑ i : J b, m b i * (μ b i x ^ P_aux ^ e * μ b i y) - U b r e (x.1, y.1))
    (h_supp : ∀ b r t z, row b z.1 = r → row b z.2 = ptn b r t → U b r t z ≠ 0 →
      auxPrimeBlockOf P D.towerExp (P_aux := P_aux) z.1 = b ∧
      ‖ιₚ (starRingEnd ℂ (Φ z.1 (P.ζ D.towerExp))) ^ P_aux ^ t -
        ιₚ (Φ z.2 (P.ζ D.towerExp))‖ < 1 ∧
      ∀ x : 𝓞 k,
        ‖ιₚ (Φ z.1 (algebraMap k D.E x)) ^ P_aux ^ t -
          ιₚ (Φ z.2 (algebraMap k D.E x))‖ < 1)
    (H_blk : Sym2 (FinPlace D.E) → MvPowerSeries (D.Φ × Unit) ℂ_[P_aux])
    (hH_blk : ∀ b, (H_blk b).rescale (fun x : D.Φ × Unit ↦ ϖ x.1) ∈ seriesToCp.range)
    (N₀ : ℕ → ℕ) (S_gen : ∀ j : ℕ, Set (𝒮 (D.homX j)))
    (h_span : ∀ j < D.m,
      Parameters.standardData (p := P_aux) (D.homX j) 1 ≤ Submodule.span embValRing (S_gen j))
    (h_rep_gen : ∀ j < D.m, ∀ f ∈ S_gen j,
      ∃ H_f : MvPowerSeries (D.Φ × D.X (j + 1) × D.X j) ℂ_[P_aux],
        H_f.rescale (fun z : D.Φ × D.X (j + 1) × D.X j ↦ ϖ z.1) ∈ seriesToCp.range ∧
        ((D.homX j).jetSeriesPi
          (fun τ ↦ s_scale τ * D.periodProfile τ) f).map ιₚ =
          (∏ i : D.X (j + 1) × D.X j,
            (∏ b : Set.range (auxPrimeBlockOf P D.towerExp (P_aux := P_aux)),
              (∏ l : J b.1, (θ b.1).subst (fun r : Row b.1 ↦
                seriesToCp (rowForm (row b.1) (μ b.1 l) r)) ^ m b.1 l) *
                H_blk b.1).subst fun z : D.Φ × Unit ↦ MvPowerSeries.X (z.1, i)) ^ N₀ j * H_f) :
    AuxPrimeGeometricData D D_norm ς₀ P_aux s_scale G_rate where
  Block := Set.range (auxPrimeBlockOf P D.towerExp (P_aux := P_aux))
  fintypeBlock := inferInstance
  blockOf τ := ⟨auxPrimeBlockOf P D.towerExp (P_aux := P_aux) τ, ⟨τ, rfl⟩⟩
  isRamified b := isRamified b.1
  Row b := Row b.1
  fintypeRow b := inferInstance
  decEqRow b := inferInstance
  row b := row b.1
  ϖ := ϖ
  ϖ₀ b := ϖ₀ b.1
  hϖ_row b := hϖ_row b.1
  ρ := ρ
  hϖ := hϖ
  hρ_nn := hρ_nn
  hρ_ge := hρ_ge
  c_ram := c_ram
  l_unram := l_unram
  θ b := θ b.1
  W b := W b.1
  Ξ b := Ξ b.1
  ptn b := ptn b.1
  hΞ_zero b := hΞ_zero b.1
  h_theta b := h_theta b.1
  hΞ_ram b := hΞ_ram b.1
  hΞ_unram b := hΞ_unram b.1
  U b := U b.1
  h_supp b r t z hr₁ hr₂ hU := by
    obtain ⟨hb, hζ, hk⟩ := h_supp b.1 r t z hr₁ hr₂ hU
    exact ⟨Subtype.ext hb, hζ, hk⟩
  h_rep j hj f hf := by
    let Block := Set.range (auxPrimeBlockOf P D.towerExp (P_aux := P_aux))
    obtain ⟨H_f, hH_int, hH_eq⟩ := auxPrime_rep_of_span_embValRing
      ((D.homX j).jetSeriesPi fun τ ↦ s_scale τ * D.periodProfile τ)
      ϖ
      ((∏ i : D.X (j + 1) × D.X j,
        (∏ b : Block,
          (∏ l : J b.1, (θ b.1).subst (fun r : Row b.1 ↦
            seriesToCp (rowForm (row b.1) (μ b.1 l) r)) ^ m b.1 l) *
            H_blk b.1).subst fun z : D.Φ × Unit ↦ MvPowerSeries.X (z.1, i)) ^ N₀ j)
      (S_gen j) (h_rep_gen j hj) (h_span j hj hf)
    let μ_lift (b : Block) (p : J b.1 × (D.X (j + 1) × D.X j))
        (x : D.Φ × (D.X (j + 1) × D.X j)) : valRingCp P_aux :=
      if x.2 = p.2 then μ b.1 p.1 (x.1, ()) else 0
    let H_tot : MvPowerSeries (D.Φ × D.X (j + 1) × D.X j) ℂ_[P_aux] :=
      (∏ i : D.X (j + 1) × D.X j,
        (∏ b : Block, H_blk b.1).subst fun z : D.Φ × Unit ↦ MvPowerSeries.X (z.1, i)) ^ N₀ j * H_f
    refine ⟨fun b ↦ J b.1 × (D.X (j + 1) × D.X j), fun _ ↦ inferInstance, μ_lift,
      fun b p ↦ m b.1 p.1, N₀ j, H_tot, ?_, ?_, ?_⟩
    · intro b r e j' hl x y hx hy
      by_cases hxy : x.2 = y.2
      · rw [ite_eq_left hxy, Fintype.sum_prod_type]
        have h_inner (l : J b.1) :
            ∑ c : D.X (j + 1) × D.X j,
                m b.1 l * (μ_lift b (l, c) x ^ P_aux ^ e * μ_lift b (l, c) y) =
              m b.1 l * (μ b.1 l (x.1, ()) ^ P_aux ^ e * μ b.1 l (y.1, ())) := by
          rw [Finset.sum_eq_single x.2]
          · simp [μ_lift, hxy]
          · intro c _ hc
            simp [μ_lift, Ne.symm hc, zero_pow (pow_ne_zero e (Fact.out : P_aux.Prime).ne_zero)]
          · intro hx'; exact (hx' (Finset.mem_univ _)).elim
        simp_rw [h_inner]
        exact h_gram b.1 r e j' hl (x.1, ()) (y.1, ()) hx hy
      · rw [ite_eq_right hxy, sub_zero]
        refine Finset.dvd_sum fun p _ ↦ ?_
        by_cases hxp : x.2 = p.2
        · have hyp : y.2 ≠ p.2 := fun h ↦ hxy (hxp.trans h.symm)
          simp [μ_lift, hyp]
        · simp [μ_lift, hxp, zero_pow (pow_ne_zero e (Fact.out : P_aux.Prime).ne_zero)]
    · let embO (i : D.X (j + 1) × D.X j) :
          D.Φ × Unit → MvPowerSeries (D.Φ × D.X (j + 1) × D.X j) (valRingCp P_aux) :=
        fun z ↦ MvPowerSeries.X (z.1, i)
      let embC (i : D.X (j + 1) × D.X j) :
          D.Φ × Unit → MvPowerSeries (D.Φ × D.X (j + 1) × D.X j) ℂ_[P_aux] :=
        fun z ↦ MvPowerSeries.X (z.1, i)
      have h_embO (i : D.X (j + 1) × D.X j) : MvPowerSeries.HasSubst (embO i) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ MvPowerSeries.constantCoeff_X _
      have h_embC (i : D.X (j + 1) × D.X j) : MvPowerSeries.HasSubst (embC i) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ MvPowerSeries.constantCoeff_X _
      have h_map_emb (i : D.X (j + 1) × D.X j) : (fun z : D.Φ × Unit ↦ seriesToCp (embO i z)) = embC i :=
        funext fun z ↦ by simp [embO, embC]
      have hH_blk_sub (b : Block) (i : D.X (j + 1) × D.X j) :
          ((H_blk b.1).subst (embC i)).rescale
              (fun z : D.Φ × D.X (j + 1) × D.X j ↦ ϖ z.1) ∈ seriesToCp.range := by
        obtain ⟨Wb, hWb⟩ := hH_blk b.1
        refine ⟨Wb.subst (embO i), ?_⟩
        have h_comm :
            ((H_blk b.1).subst (embC i)).rescale (fun z : D.Φ × D.X (j + 1) × D.X j ↦ ϖ z.1) =
              ((H_blk b.1).rescale fun x : D.Φ × Unit ↦ ϖ x.1).subst (embC i) := by
          rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.rescale_eq_subst,
            MvPowerSeries.subst_comp_subst_apply (h_embC i) (MvPowerSeries.HasSubst.smul_X _),
            MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.smul_X _) (h_embC i)]
          congr! with z
          simp [embC, MvPowerSeries.subst_smul (h_embC i), MvPowerSeries.subst_X (h_embC i),
            MvPowerSeries.subst_X (MvPowerSeries.HasSubst.smul_X _)]
        rw [h_comm, ← hWb, ← h_map_emb i, seriesToCp, MvPowerSeries.map_subst (h_embO i)]
      rw [map_mul, map_pow, map_prod]
      refine mul_mem (pow_mem (prod_mem fun i _ ↦ ?_) _) hH_int
      have h_sub_prod :
          ((∏ b : Block, H_blk b.1).subst (embC i)) =
            ∏ b : Block, (H_blk b.1).subst (embC i) := by
        simp only [← MvPowerSeries.coe_substAlgHom (h_embC i), map_prod]
      rw [h_sub_prod, map_prod]
      exact prod_mem fun b _ ↦ hH_blk_sub b i
    · let embC (i : D.X (j + 1) × D.X j) :
          D.Φ × Unit → MvPowerSeries (D.Φ × D.X (j + 1) × D.X j) ℂ_[P_aux] :=
        fun z ↦ MvPowerSeries.X (z.1, i)
      have h_embC (i : D.X (j + 1) × D.X j) : MvPowerSeries.HasSubst (embC i) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ MvPowerSeries.constantCoeff_X _
      have h_factor (i : D.X (j + 1) × D.X j) (b : Block) (l : J b.1) :
          ((θ b.1).subst (fun r : Row b.1 ↦
              seriesToCp (rowForm (row b.1) (μ b.1 l) r))).subst (embC i) =
            (θ b.1).subst fun r : Row b.1 ↦
              seriesToCp (rowForm (row b.1) (μ_lift b (l, i)) r) := by
        have h_rf : MvPowerSeries.HasSubst (fun r : Row b.1 ↦
            seriesToCp (rowForm (row b.1) (μ b.1 l) r)) :=
          MvPowerSeries.hasSubst_of_constantCoeff_zero fun r ↦ by
            simp [rowForm, constantCoeff_linearSeries]
        rw [MvPowerSeries.subst_comp_subst_apply h_rf (h_embC i)]
        refine congrArg (fun g ↦ (θ b.1).subst g) (funext fun r ↦ ?_)
        rw [← MvPowerSeries.coe_substAlgHom (h_embC i)]
        simp only [rowForm, linearSeries, map_sum, seriesToCp_smul, MvPowerSeries.map_X,
          map_smul, MvPowerSeries.coe_substAlgHom (h_embC i), MvPowerSeries.subst_X (h_embC i),
          embC]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Fintype.sum_unique, Finset.sum_eq_single i]
        · simp [μ_lift]
        · intro c _ hc; simp [μ_lift, hc]
        · intro hi; exact (hi (Finset.mem_univ _)).elim
      rw [hH_eq]
      have h_split :
          (∏ i : D.X (j + 1) × D.X j,
            (∏ b : Block,
              (∏ l : J b.1, (θ b.1).subst (fun r : Row b.1 ↦
                seriesToCp (rowForm (row b.1) (μ b.1 l) r)) ^ m b.1 l) *
                H_blk b.1).subst (embC i)) =
          (∏ b : Block, ∏ p : J b.1 × (D.X (j + 1) × D.X j),
            (θ b.1).subst (fun r : Row b.1 ↦
              seriesToCp (rowForm (row b.1) (μ_lift b p) r)) ^ m b.1 p.1) *
          (∏ i : D.X (j + 1) × D.X j,
            (∏ b : Block, H_blk b.1).subst (embC i)) := by
        have h_each (i : D.X (j + 1) × D.X j) :
            (∏ b : Block,
              (∏ l : J b.1, (θ b.1).subst (fun r : Row b.1 ↦
                seriesToCp (rowForm (row b.1) (μ b.1 l) r)) ^ m b.1 l) *
                H_blk b.1).subst (embC i) =
            (∏ b : Block, ∏ l : J b.1,
              (θ b.1).subst (fun r : Row b.1 ↦
                seriesToCp (rowForm (row b.1) (μ_lift b (l, i)) r)) ^ m b.1 l) *
            ((∏ b : Block, H_blk b.1).subst (embC i)) := by
          rw [Finset.prod_mul_distrib, ← MvPowerSeries.coe_substAlgHom (h_embC i), map_mul]
          congr 1
          rw [map_prod]
          refine Finset.prod_congr rfl fun b _ ↦ ?_
          rw [map_prod]
          refine Finset.prod_congr rfl fun l _ ↦ ?_
          rw [map_pow, MvPowerSeries.coe_substAlgHom (h_embC i)]
          exact congrArg (· ^ m b.1 l) (h_factor i b l)
        simp_rw [h_each, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        rw [Finset.prod_comm]
        exact (Fintype.prod_prod_type (fun p : J b.1 × (D.X (j + 1) × D.X j) ↦
          (θ b.1).subst (fun r : Row b.1 ↦
            seriesToCp (rowForm (row b.1) (μ_lift b p) r)) ^ m b.1 p.1)).symm
      rw [h_split, mul_pow, mul_assoc]

open scoped Classical in
/-- **Explicit-`E_*` PR `#1262` §3 assembly directly from `HasAuxPrimeGeometricData`:**
derives `HasPairForm` on each block via `dvd_sub_varietySum_of_ramifiedHessian` +
`hasPairForm_thetaProd_gram` + `HasPairForm.collapse`, pools all blocks into a 2-label (`Bool`)
common-modulus `PairPattern` via `HasPairForm.of_finset_prod_pool`, and feeds
`auxPrimeCoarseError_gaugeLe_of_hasPairForm` directly (ZERO intermediate struct stack). -/
theorem auxPrimeCoarseError_gaugeLe_of_geometricData
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P)
    (D_norm : Type) [Field D_norm] [NumberField D_norm] [NumberField.IsTotallyReal D_norm]
    (ς₀ : NumberField.InfinitePlace D_norm) {P_aux : ℕ} [hP : Fact P_aux.Prime]
    (hP_cop_q₀ : P_aux.Coprime P.q₀)
    (hP_ne_N : P_aux ≠ D.N)
    (hP_not_M : ¬P_aux ∣ D.M)
    (hP_pow_ne : ∀ t : ℕ, (P_aux : ZMod P.q₀) ^ t ≠ -1)
    (s_scale : D.Φ → ℂ) (hs_unit : ∀ [New.PadicPlace P_aux] (τ : D.Φ), ‖ιₚ (s_scale τ)‖ = 1)
    (G_rate : New.FinPlace D_norm → ℝ)
    (h_geom : HasAuxPrimeGeometricData D D_norm ς₀ P_aux s_scale G_rate) :
    ∀ [New.PadicPlace P_aux] (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ),
      IsChainDatum ϑ Ψ → P_aux.Coprime ϑ.normQ →
      ∀ φ : D.SourceForm, φ ∈ D.integralSourceForms → φ ∈ D.ramifiedSourceForms →
        GaugeLe 1 ((P_aux : ℝ) ^ (auxPrimeCoarseError D -
            D.m * (#D.aPlaces * D.a + D.k * (#D.bPlaces * D.b)) *
              G_rate (primeBelow ς₀ (p := P_aux))))
          (compositeLift ϑ Ψ φ) := by
  have hP_not_q₁ : ¬P_aux ∣ P.q₁ D.towerExp :=
    auxPrime_not_dvd_q₁_of_coprime_q₀ P D.towerExp hP_cop_q₀
  intro _ ϑ Ψ hΨ hQ φ hφ hram
  refine auxPrimeCoarseError_gaugeLe_of_hasPairForm D D_norm ς₀ hP_ne_N hP_not_M
    hP_pow_ne s_scale hs_unit G_rate ?_ ϑ Ψ hΨ hQ φ hφ hram
  intro _
  obtain ⟨G⟩ := h_geom
  let l_cls : Bool → ℕ → ℕ → valRingCp P_aux := fun r e j ↦
    if r then G.c_ram * ramifiedHessianCoeff (p := P_aux) e j else G.l_unram e j
  let 𝔓_blk : G.Block → PairPattern P_aux Unit D.Φ := fun b ↦
    (PairPattern.ofGram (G.row b) (G.ptn b) (G.U b)).collapse
  have hκ : ‖auxPrimeCommonKappa P_aux * (P_aux : valRingCp P_aux)‖ ≤
      (P_aux : ℝ) ^ (-(1 / ((P_aux : ℝ) - 1)) : ℝ) :=
    (norm_auxPrimeCommonKappa_mul_p P_aux).le
  have h_disj_fst (t : ℕ) (b₁ b₂ : G.Block) (hne : b₁ ≠ b₂) (_ : G.isRamified b₁ = G.isRamified b₂)
      (z₁ : D.Φ × D.Φ) (hz₁ : z₁ ∈ (𝔓_blk b₁).pairs () t)
      (z₂ : D.Φ × D.Φ) (hz₂ : z₂ ∈ (𝔓_blk b₂).pairs () t) : z₁.1 ≠ z₂.1 := by
    obtain ⟨r₁, hr₁⟩ := PairPattern.mem_pairs_collapse.1 hz₁
    obtain ⟨r₂, hr₂⟩ := PairPattern.mem_pairs_collapse.1 hz₂
    simp only [PairPattern.ofGram, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    have hb₁ := (G.h_supp b₁ r₁ t z₁ hr₁.1 hr₁.2.1 hr₁.2.2).1
    have hb₂ := (G.h_supp b₂ r₂ t z₂ hr₂.1 hr₂.2.1 hr₂.2.2).1
    intro h_eq
    exact hne (hb₁.symm.trans ((congrArg G.blockOf h_eq).trans hb₂))
  have hdisj (t : ℕ) (b₁ b₂ : G.Block) (hne : b₁ ≠ b₂) (hcls : G.isRamified b₁ = G.isRamified b₂) :
      Disjoint ((𝔓_blk b₁).pairs () t) ((𝔓_blk b₂).pairs () t) :=
    Finset.disjoint_left.2 fun z hz₁ hz₂ ↦ h_disj_fst t b₁ b₂ hne hcls z hz₁ z hz₂ rfl
  refine ⟨Bool, inferInstance, by decide,
    PairPattern.pool G.isRamified 𝔓_blk, G.ϖ, auxPrimeCommonKappa P_aux, G.ρ,
    hκ, G.hϖ, G.hρ_nn, G.hρ_ge, ?_, ?_, ?_⟩
  · intro r t z hz
    obtain ⟨b, _, hzb⟩ := PairPattern.mem_pairs_pool.1 hz
    obtain ⟨rb, hrb⟩ := PairPattern.mem_pairs_collapse.1 hzb
    simp only [PairPattern.ofGram, Finset.mem_filter, Finset.mem_univ, true_and] at hrb
    exact (auxPrime_placeClass_eq_of_frobCongr P D.towerExp hP_not_q₁
      (G.h_supp b rb t z hrb.1 hrb.2.1 hrb.2.2).2.1).2
  · intro r t τ
    refine PairPattern.card_filter_pairs_pool_le τ (h_disj_fst t) fun b ↦ ?_
    have h_card :
        (((𝔓_blk b).pairs () t).filter fun z ↦ z.1 = τ).card ≤
          (Finset.univ.filter fun σ : D.Φ ↦
            ‖ιₚ (starRingEnd ℂ (Φ τ (P.ζ D.towerExp))) ^ P_aux ^ t -
              ιₚ (Φ σ (P.ζ D.towerExp))‖ < 1 ∧
            ∀ x : 𝓞 k,
              ‖ιₚ (Φ τ (algebraMap k D.E x)) ^ P_aux ^ t -
                ιₚ (Φ σ (algebraMap k D.E x))‖ < 1).card := by
      refine Finset.card_le_card_of_injOn Prod.snd (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ h_eq ↦ ?_)
      · obtain ⟨hz_mem, hz_fst⟩ := Finset.mem_filter.1 hz
        obtain ⟨rb, hrb⟩ := PairPattern.mem_pairs_collapse.1 hz_mem
        simp only [PairPattern.ofGram, Finset.mem_filter, Finset.mem_univ, true_and] at hrb
        have h_supp_z := (G.h_supp b rb t z hrb.1 hrb.2.1 hrb.2.2).2
        rw [hz_fst] at h_supp_z
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h_supp_z⟩
      · exact Prod.ext ((Finset.mem_filter.1 hz₁).2.trans (Finset.mem_filter.1 hz₂).2.symm) h_eq
    exact h_card.trans (auxPrime_card_frobPartners_le_two P D.towerExp hP_cop_q₀ τ t)
  · intro j hj f hf
    obtain ⟨J_f, _, μ_f, m_f, N_f, H_f, h_gram, hH_f, h_eq⟩ := G.h_rep j hj f hf
    have hu (b : G.Block) :
        HasPairForm (𝔓_blk b) G.ϖ
          ((auxPrimeClassScale P_aux (G.isRamified b) : ℂ_[P_aux]) * auxPrimeCommonKappa P_aux)
          (fun _ ↦ l_cls (G.isRamified b))
          (∏ i : J_f b, (G.θ b).subst
            (fun r : G.Row b ↦ seriesToCp (rowForm (G.row b) (μ_f b i) r)) ^ m_f b i) := by
      have hϖ_eq : (fun τ : D.Φ ↦ G.ϖ₀ b (G.row b τ)) = G.ϖ := funext (G.hϖ_row b)
      have hΞ_b : MvPowerSeries.C (auxPrimeLocalMod P_aux (G.isRamified b)) ∣
          G.Ξ b - varietySum (G.ptn b) (fun _ ↦ l_cls (G.isRamified b)) := by
        cases hr : G.isRamified b with
        | true =>
          obtain ⟨g, m, hm_inv, hmg, hptn, hΞ_hess⟩ := G.hΞ_ram b hr
          have h_ptn_eq : G.ptn b = fun r e ↦ m (g^[e] r) :=
            funext fun r ↦ funext fun e ↦ hptn r e
          rw [h_ptn_eq]
          simpa only [auxPrimeLocalMod, l_cls, ↓reduceIte] using
            dvd_sub_varietySum_of_ramifiedHessian g m hm_inv hmg hΞ_hess
        | false =>
          simpa only [auxPrimeLocalMod, l_cls, Bool.false_eq_true, ↓reduceIte] using
            G.hΞ_unram b hr
      have h_raw :
          HasPairForm (PairPattern.ofGram (G.row b) (G.ptn b) (G.U b))
            (fun τ : D.Φ ↦ G.ϖ₀ b (G.row b τ))
            ((auxPrimeClassScale P_aux (G.isRamified b) : ℂ_[P_aux]) * auxPrimeCommonKappa P_aux)
            (fun _ ↦ l_cls (G.isRamified b))
            ((∏ i : J_f b, (G.θ b).subst
              (fun r : G.Row b ↦ seriesToCp (rowForm (G.row b) (μ_f b i) r)) ^ m_f b i) * 1) :=
        hasPairForm_thetaProd_gram (auxPrimeLocalMod_dvd P_aux (G.isRamified b))
          (norm_auxPrimeClassScale_mul_kappa_mul_localMod P_aux (G.isRamified b)).le
          (G.row b) (G.hΞ_zero b) (G.h_theta b) hΞ_b (G.U b) (h_gram b) ⟨1, by simp⟩
      rw [hϖ_eq, mul_one] at h_raw
      exact h_raw.collapse (auxPrimeLocalMod_dvd P_aux (G.isRamified b))
        (norm_auxPrimeClassScale_mul_kappa_mul_localMod P_aux (G.isRamified b)).le
        fun e r₁ r₂ hne ↦ Finset.disjoint_left.2 fun z hz₁ hz₂ ↦ by
          simp only [PairPattern.ofGram, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
          exact hne (hz₁.1.symm.trans hz₂.1)
    have h_pool := HasPairForm.of_finset_prod_pool G.isRamified 𝔓_blk
      (auxPrimeClassScale P_aux) l_cls _ hu hκ hdisj
    refine ⟨fun r e j' ↦ (N_f : valRingCp P_aux) * (auxPrimeClassScale P_aux r * l_cls r e j'), ?_⟩
    rw [h_eq]
    exact (h_pool.pow N_f).mul_of_mem_range hH_f

open scoped Pointwise in
/-- **Determinant/period consumer of `ERH.AuxPrimeUpperContract`** (PR `#1262` §4 eqs. (13)–(15),
`#1073` 13:50 UTC #7, for arbitrary totally real `D_norm` incl.
`D_norm = maximalRealSubfield (galoisClosureC F)` on Stage 2 `F = k(√−δ)`):
produces ONE nonzero global scalar `c : D_norm` and colength exponent `l : ℕ` with:
1. UPPER-budget same-column index cost `(l : ℝ) * log P_aux ≤ (D.errorUnit / 2) * dim(src)`,
2. direct archimedean period saving on every target form `y : D.targetForms` and `σ : ℂ ≃+* ℂ`:
   `(D.Θ 1 ((ς₀.embedding c) • y)).normSqAt σ ≤ exp (-2 ⟨b⟩ log P_aux + log |discr D_norm| / [D_norm : ℚ]) * (D.Θ 1 y).normSqAt σ`,
3. integrality off `P_aux` (`‖ιₚ (ς₀.embedding c)‖ ≤ 1`), and
4. all-reading cleared submodule `S ≤ M` with `ColengthDvd M S (P_aux ^ l)` on which every twist `ϑ`
   (`P_aux.Coprime ϑ.normQ`) and chain datum `Ψ` satisfies literal `GaugeLe 1 1`. -/
theorem AuxPrimeUpperContract.exists_scalar_and_colengthDvd
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} {D : New.Data P}
    {D_norm : Type} [Field D_norm] [NumberField D_norm] [NumberField.IsTotallyReal D_norm]
    {ς₀ : NumberField.InfinitePlace D_norm} {P_aux : ℕ} [hP : Fact P_aux.Prime]
    {b : New.FinPlace D_norm → ℝ}
    (h_aux : AuxPrimeUpperContract D D_norm ς₀ P_aux b) :
    ∃ (c : D_norm) (l : ℕ), c ≠ 0 ∧
      (l : ℝ) * Real.log P_aux ≤ (D.errorUnit / 2) * finrank ℂ D.ramifiedSourceForms ∧
      (∀ (y : D.targetForms) (σ : ℂ ≃+* ℂ),
        (D.Θ 1 ((ς₀.embedding c) • y)).normSqAt σ ≤
          Real.exp (-2 * avgOverPrimesAbove D_norm P_aux b * Real.log P_aux +
            Real.log |(NumberField.discr D_norm : ℝ)| / finrank ℚ D_norm) *
            (D.Θ 1 y).normSqAt σ) ∧
      (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q], q ≠ P_aux → ‖ιₚ (ς₀.embedding c)‖ ≤ 1) ∧
      ∀ [PadicPlace P_aux],
        let O := ((NormedField.valuation (K := ℂ_[P_aux])).comap ιₚ).valuationSubring
        let M : Submodule O D.ramifiedSourceForms :=
          D.integralSourceForms.comap (D.ramifiedSourceForms.subtype.restrictScalars O)
        ∃ S : Submodule O D.ramifiedSourceForms,
          S ≤ M ∧
          ColengthDvd M S ((P_aux : O) ^ l) ∧
          ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ),
            IsChainDatum ϑ Ψ → P_aux.Coprime ϑ.normQ →
            ∀ φ ∈ S,
              GaugeLe 1 1 ((ς₀.embedding c) • compositeLift ϑ Ψ φ.val) := by
  obtain ⟨E_star, -, hE_budget, hE_gauge⟩ := h_aux
  obtain ⟨c, hc_ne, hc_arch, hc_off, hc_at⟩ :=
    exists_auxPrime_scalar_and_colengthDvd ς₀ (P := P_aux) b E_star
  refine ⟨c, ⌈E_star + 1⌉₊ * finrank ℂ D.ramifiedSourceForms, hc_ne, ?_, ?_, hc_off, ?_⟩
  · push_cast
    calc ((⌈E_star + 1⌉₊ : ℕ) : ℝ) * finrank ℂ D.ramifiedSourceForms * Real.log P_aux
        = (((⌈E_star + 1⌉₊ : ℕ) : ℝ) * Real.log P_aux) * finrank ℂ D.ramifiedSourceForms := by
            ring
      _ ≤ (D.errorUnit / 2) * finrank ℂ D.ramifiedSourceForms :=
            mul_le_mul_of_nonneg_right hE_budget (Nat.cast_nonneg _)
  · intro y σ
    have h_pos : 0 < ‖σ (ς₀.embedding c)‖ := norm_pos_iff.2 (by simp [hc_ne])
    have h_sq : ‖σ (ς₀.embedding c)‖ ^ 2 = Real.exp (2 * Real.log ‖σ (ς₀.embedding c)‖) := by
      rw [two_mul, Real.exp_add, Real.exp_log h_pos, sq]
    have h_scale : (D.Θ 1 ((ς₀.embedding c) • y)).normSqAt σ =
        ‖σ (ς₀.embedding c)‖ ^ 2 * (D.Θ 1 y).normSqAt σ := by
      simp only [map_smul, normSqAt, mul_classSum]
      exact congrArg _ (funext fun x ↦ weylNormSq_comp_smul _ σ _)
    have h_nn : 0 ≤ (D.Θ 1 y).normSqAt σ := by
      rw [normSqAt, classSum]
      exact finsum_nonneg fun _ ↦ smul_nonneg (by positivity) (weylNormSq_nonneg _)
    rw [h_scale, h_sq]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hc_arch σ)) h_nn
  · intro _
    set O := ((NormedField.valuation (K := ℂ_[P_aux])).comap ιₚ).valuationSubring
    set M : Submodule O D.ramifiedSourceForms :=
      D.integralSourceForms.comap (D.ramifiedSourceForms.subtype.restrictScalars O)
    obtain ⟨-, hc_prod, hcol⟩ := hc_at
    refine ⟨(P_aux : O) ^ ⌈E_star + 1⌉₊ • M, ?_, hcol M, fun ϑ Ψ hΨ hQ φ hφ ↦ ?_⟩
    · rintro _ ⟨ψ, hψ, rfl⟩
      exact M.smul_mem _ hψ
    · obtain ⟨ψ, hψ_mem, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hφ
      obtain ⟨Ψ', -, h_eq⟩ := hΨ.exists_isWeakChainDatum_compositeLift_eq
      have h_smul_val : (((P_aux : O) ^ ⌈E_star + 1⌉₊ • ψ : D.ramifiedSourceForms) : D.SourceForm) =
          ((P_aux : ℂ) ^ ⌈E_star + 1⌉₊) • ψ.val := rfl
      rw [h_smul_val, h_eq, map_smul, ← h_eq]
      have h1 := ((hE_gauge ϑ Ψ hΨ hQ ψ.val hψ_mem ψ.prop).smul
        ((P_aux : ℂ) ^ ⌈E_star + 1⌉₊)).smul (ς₀.embedding c)
      intro g
      exact (h1 g).trans (by rw [← mul_assoc]; exact hc_prod)

open scoped Pointwise in
/-- **Unified end-to-end PR `#1262` theorem directly at `P.d = Norm_{k/ℚ}(P.δ)` on the intrinsic CM
host `P.F = k(√−P.δ)`** (`auxiliary-upper-assembly.md` §§1–4 eqs. (1)–(15)):

Given any totally real base field `k`, intrinsic parameters `P : New.Parameters k` (`P.δ : 𝓞 k`,
`P.d = (Ideal.span {P.δ}).absNorm`, `P.F = k(√−P.δ)`), admissible data `D : New.Data P`, any
totally real scalar field `D_norm` (e.g. `D_norm = NumberField.maximalRealSubfield (New.galoisClosureC P.F)`,
via `New.isCMField_galoisClosureC`) with distinguished real place `ς₀`, and the unified geometric
local-model data `HasAuxPrimeGeometricData D D_norm ς₀ P.d s_scale G_rate` (**zero packaged
`HasPairForm`**, **zero `ℂ_P`-scale/divisibility/Frobenius-label/partner-degree/block-disjointness
assumptions**, **zero external `δ`/`P_aux`/`hP_le`/`hP_ne_N`/`hP_not_M` hypotheses**):
1. Automatically derives eq. (1) `(P.d : ZMod P.q₀) ^ 2 = 1`, `P.d ^ t ≢ -1 (mod P.q₀)`,
   `¬P.d ∣ P.q₁ D.towerExp`, `¬(P.d : ℤ) ∣ discr k`, `P.d ≤ D.x`, `P.d ≠ D.N`, `¬P.d ∣ D.M`, AND
   non-self-conjugacy `star (placeOfEmb (ιₚ ∘ Φ τ)) ≠ placeOfEmb (ιₚ ∘ Φ τ)` for every `τ : D.Φ`
   directly from `P.q₀_dvd_and_not_dvd` + `P.eight_dvd_δ_add_one`.
2. Proves the explicit-`E_*` upper gain-minus-error bound (`E_* = auxPrimeCoarseError D`,
   `⌈E_* + 1⌉₊ · log P.d ≤ D.f · D.a ≤ D.errorUnit / 2`, eqs. (9)–(12)) for the exact clipped
   charge profile `g_{P, v} = auxPrimeClippedCharge D P.d (β v) (η v)` directly via
   `dvd_sub_varietySum_of_ramifiedHessian` + `hasPairForm_thetaProd_gram` + `HasPairForm.collapse`
   + `HasPairForm.of_finset_prod_pool`.
3. Discharges `ERH.AuxPrimeUpperContract D D_norm ς₀ P.d (fun v ↦ auxPrimeClippedCharge D P.d (β v) (η v))`.
4. Supplies ONE global scalar `c ∈ D_normˣ` and all-reading cleared submodule `S ≤ M` with
   archimedean period saving `-2 ⟨g_P⟩ log P.d + log |discr D_norm| / [D_norm : ℚ]` and
   upper-budget index cost `≤ (D.errorUnit / 2) * finrank` (eqs. (13)–(15)). -/
theorem auxPrimeUpperContract_at_normDelta
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P)
    (D_norm : Type) [Field D_norm] [NumberField D_norm] [NumberField.IsTotallyReal D_norm]
    (ς₀ : NumberField.InfinitePlace D_norm)
    (s_scale : D.Φ → ℂ) (hs_unit : ∀ [New.PadicPlace P.d] (τ : D.Φ), ‖ιₚ (s_scale τ)‖ = 1)
    (β η : New.FinPlace D_norm → ℕ → ℝ)
    (hβ0 : ∀ v t, 0 ≤ β v t) (hβ1 : ∀ v t, β v t ≤ 1) (hη0 : ∀ v t, 0 ≤ η v t)
    (G_rate : New.FinPlace D_norm → ℝ)
    (hG : ∀ v, (∑' t : ℕ, if 0 < t then β v t / (P.d : ℝ) ^ t else 0) ≤ G_rate v)
    (h_geom : HasAuxPrimeGeometricData D D_norm ς₀ P.d s_scale G_rate) :
    let g_P : New.FinPlace D_norm → ℝ := fun v ↦ auxPrimeClippedCharge D P.d (β v) (η v)
    -- (0) Unconditional non-self-conjugacy at every place above `P.d = Norm(P.δ)` (PR `#1262` §1)
    (∀ [New.PadicPlace P.d] (τ : D.Φ),
      star (placeOfEmb (ιₚ.comp (Φ τ))) ≠ placeOfEmb (ιₚ.comp (Φ τ))) ∧
    -- (1) Explicit `E_* = auxPrimeCoarseError D` budget & all-reading gauge bound (eqs. (9)–(12))
    (((⌈auxPrimeCoarseError D + 1⌉₊ : ℕ) : ℝ) * Real.log P.d ≤ D.f * D.a ∧
      (D.f : ℝ) * D.a ≤ D.errorUnit / 2) ∧
    (∀ [New.PadicPlace P.d] (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ),
      IsChainDatum ϑ Ψ → P.d.Coprime ϑ.normQ →
      ∀ φ : D.SourceForm, φ ∈ D.integralSourceForms → φ ∈ D.ramifiedSourceForms →
        GaugeLe 1 ((P.d : ℝ) ^ (auxPrimeCoarseError D - g_P (primeBelow ς₀ (p := P.d))))
          (compositeLift ϑ Ψ φ)) ∧
    -- (2) Named contract `ERH.AuxPrimeUpperContract` at `P.d = Norm(P.δ)`
    AuxPrimeUpperContract D D_norm ς₀ P.d g_P ∧
    -- (3) Global scalar `c ∈ D_normˣ` & cleared submodule `S ≤ M` (eqs. (13)–(15))
    ∃ (c : D_norm) (l : ℕ), c ≠ 0 ∧
      (l : ℝ) * Real.log P.d ≤ (D.errorUnit / 2) * finrank ℂ D.ramifiedSourceForms ∧
      (∀ (y : D.targetForms) (σ : ℂ ≃+* ℂ),
        (D.Θ 1 ((ς₀.embedding c) • y)).normSqAt σ ≤
          Real.exp (-2 * avgOverPrimesAbove D_norm P.d g_P * Real.log P.d +
            Real.log |(NumberField.discr D_norm : ℝ)| / finrank ℚ D_norm) *
            (D.Θ 1 y).normSqAt σ) ∧
      (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q], q ≠ P.d → ‖ιₚ (ς₀.embedding c)‖ ≤ 1) ∧
      ∀ [PadicPlace P.d],
        let O := ((NormedField.valuation (K := ℂ_[P.d])).comap ιₚ).valuationSubring
        let M : Submodule O D.ramifiedSourceForms :=
          D.integralSourceForms.comap (D.ramifiedSourceForms.subtype.restrictScalars O)
        ∃ S : Submodule O D.ramifiedSourceForms,
          S ≤ M ∧
          ColengthDvd M S ((P.d : O) ^ l) ∧
          ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ),
            IsChainDatum ϑ Ψ → P.d.Coprime ϑ.normQ →
            ∀ φ ∈ S,
              GaugeLe 1 1 ((ς₀.embedding c) • compositeLift ϑ Ψ φ.val) := by
  intro g_P
  obtain ⟨-, hP_pow_ne, hP_cop_q₀⟩ := parameters_d_sq_eq_one_and_pow_ne_neg_one P
  have hd_prime : P.d.Prime := P.d_prime
  have hP_le : (P.d : ℝ) ≤ D.x := D.le_of_hasLogBound
  have hd_lt_x₁ : (P.d : ℝ) < D.x₁ := D.lt_of_hasLogBound
  have h_x₁_lt_b2 : D.x₁ < D.b ^ 2 := D.lt_of_hasLogBound
  have hP_ne_N : P.d ≠ D.N := by
    intro h
    have h_N : D.b ^ 2 < (D.N : ℝ) := (D.levelPrime_mem_Ioo 0).1.trans (D.levelPrime_mem_Ioo 0).2
    rw [h] at hd_lt_x₁
    linarith
  have hP_not_M : ¬P.d ∣ D.M := by
    intro h
    have hM_eq : D.M = D.levelPrime 0 * D.levelPrime 1 := rfl
    rw [hM_eq] at h
    rcases hd_prime.dvd_mul.1 h with h0 | h1
    · have heq : P.d = D.levelPrime 0 :=
        (Nat.prime_dvd_prime_iff_eq hd_prime (D.levelPrime_prime 0)).1 h0
      have hgt : D.b ^ 2 < (D.levelPrime 0 : ℝ) := (D.levelPrime_mem_Ioo 0).1
      rw [heq] at hd_lt_x₁
      linarith
    · have heq : P.d = D.levelPrime 1 :=
        (Nat.prime_dvd_prime_iff_eq hd_prime (D.levelPrime_prime 1)).1 h1
      have hgt : D.b ^ 2 < (D.levelPrime 1 : ℝ) := (D.levelPrime_mem_Ioo 1).1
      rw [heq] at hd_lt_x₁
      linarith
  have h_base :
      ∀ [New.PadicPlace P.d] (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ),
        IsChainDatum ϑ Ψ → P.d.Coprime ϑ.normQ →
        ∀ φ : D.SourceForm, φ ∈ D.integralSourceForms → φ ∈ D.ramifiedSourceForms →
          GaugeLe 1 ((P.d : ℝ) ^ (auxPrimeCoarseError D -
              D.m * (#D.aPlaces * D.a + D.k * (#D.bPlaces * D.b)) *
                G_rate (primeBelow ς₀ (p := P.d))))
            (compositeLift ϑ Ψ φ) := fun ϑ Ψ hΨ hQ φ hφ hram ↦
    auxPrimeCoarseError_gaugeLe_of_geometricData D D_norm ς₀ hP_cop_q₀ hP_ne_N
      hP_not_M hP_pow_ne s_scale hs_unit G_rate h_geom ϑ Ψ hΨ hQ φ hφ hram
  have h_explicit :
      ∀ [New.PadicPlace P.d] (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ),
        IsChainDatum ϑ Ψ → P.d.Coprime ϑ.normQ →
        ∀ φ : D.SourceForm, φ ∈ D.integralSourceForms → φ ∈ D.ramifiedSourceForms →
          GaugeLe 1 ((P.d : ℝ) ^ (auxPrimeCoarseError D - g_P (primeBelow ς₀ (p := P.d))))
            (compositeLift ϑ Ψ φ) := by
    intro _ ϑ Ψ hΨ hQ φ hφ hram
    exact (h_base ϑ Ψ hΨ hQ φ hφ hram).rpow_mono
      (sub_le_sub_left (auxPrimeClippedCharge_le_baseline D hd_prime.two_le
        (hβ0 _) (hβ1 _) (hη0 _) (hG _)) _)
  have h_contract_base : AuxPrimeUpperContract D D_norm ς₀ P.d
      (fun v ↦ D.m * (#D.aPlaces * D.a + D.k * (#D.bPlaces * D.b)) * G_rate v) :=
    auxPrimeUpperContract_of_coarse_bound D D_norm ς₀ hP_le _
      (mul_nonneg (by norm_num) (HasLogBound.pos D).le) le_rfl
      (pow_nonneg (HasLogBound.pos D).le 60)
      (pow_le_pow_right₀ (D.le_of_hasLogBound : 1 ≤ D.x) (by norm_num : 60 ≤ 100))
      (pow_nonneg (HasLogBound.pos D).le 10) le_rfl h_base
  have h_contract : AuxPrimeUpperContract D D_norm ς₀ P.d g_P :=
    h_contract_base.mono_profile fun v ↦
      auxPrimeClippedCharge_le_baseline D hd_prime.two_le (hβ0 v) (hβ1 v) (hη0 v) (hG v)
  exact ⟨fun τ ↦ auxPrime_star_placeOfEmb_ne P D.towerExp hP_cop_q₀ hP_pow_ne τ,
    auxPrimeCoarseError_mul_log_le D hP_le, h_explicit, h_contract,
    AuxPrimeUpperContract.exists_scalar_and_colengthDvd (b := g_P) h_contract⟩

open scoped Classical in
/-- For every totally real `k`, every `P : New.Parameters k`, every `D : New.Data P`, and every
finite place `q : New.FinPlace k`, the tree's intrinsic gain `D.gainAtPlace P.d q` is bounded
above by `auxPrimeClippedCharge D P.d (P.localWeight q) (fun _ ↦ 0)`. -/
private lemma gain_le_auxPrimeClippedCharge_of_weight
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P) (deg : ℕ) (wt : ℕ → ℝ)
    (hwt0 : wt 0 = 0) (hwt_nn : ∀ e, 0 ≤ wt e) :
    D.m * (∑ τ ∈ D.aPlaces, ∑' e : ℕ, wt e * (D.a / (P.d : ℝ) ^ e -
        D.partnerWeightAtDeg deg (P.d ^ e) τ)⁺ +
      D.k * ∑ σ : D.Φ, ∑' e : ℕ, wt e * ((D.weight σ : ℝ) / (P.d : ℝ) ^ e -
        D.partnerWeightAtDeg deg (P.d ^ e) σ)⁺) ≤
      auxPrimeClippedCharge D P.d wt (fun _ ↦ 0) := by
  have hP_prime : P.d.Prime := P.d_prime
  have hP_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 hP_prime.pos
  have hP_ge1 : (1 : ℝ) ≤ P.d := mod_cast hP_prime.one_le
  have h_o_le_b : (D.a / D.x₁ : ℝ) ≤ D.b := D.le_of_hasLogBound
  have h_b_le_a : (D.b : ℝ) ≤ D.a := by
    rw [D.cast_a]
    have hx1 : (1 : ℝ) ≤ D.x := D.le_of_hasLogBound
    have hb0 : (0 : ℝ) ≤ D.b := (HasLogBound.pos D).le
    nlinarith
  have h_ptn_ge (e : ℕ) (σ : D.Φ) :
      D.a / D.x₁ ≤ (D.partnerWeightAtDeg deg (P.d ^ e) σ : ℝ) := by
    rw [Data.partnerWeightAtDeg]
    split_ifs
    · rw [D.cast_natB]; exact h_o_le_b
    · rw [D.cast_offWeight]
  have h_wt_eq (σ : D.Φ) :
      (D.weight σ : ℝ) = if σ ∈ D.bPlaces then D.b else D.a / D.x₁ := by
    rw [D.cast_weight]
    split_ifs
    · rw [D.cast_a, mul_div_cancel_left₀ _ (exp_ne_zero D.logX)]
    · rfl
  let N : ℕ := Nat.clog P.d ⌈D.x₁⌉₊
  have h_pow_ge (e : ℕ) (he : e ∉ Finset.range N) : D.x₁ ≤ (P.d : ℝ) ^ e := by
    have hge : N ≤ e := by simpa using he
    exact (Nat.le_ceil D.x₁).trans <| mod_cast
      (Nat.le_pow_clog hP_prime.one_lt _).trans (Nat.pow_le_pow_right hP_prime.pos hge)
  have h_zero_a (e : ℕ) (he : e ∉ Finset.range N) :
      (D.a / (P.d : ℝ) ^ e - D.a / D.x₁)⁺ = 0 :=
    posPart_eq_zero.2 <| sub_nonpos.2 <|
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (HasLogBound.pos D) (h_pow_ge e he)
  have h_zero_b (e : ℕ) (he : e ∉ Finset.range N) :
      (D.b / (P.d : ℝ) ^ e - D.a / D.x₁)⁺ = 0 :=
    posPart_eq_zero.2 <| sub_nonpos.2 <|
      (div_le_div_of_nonneg_right h_b_le_a (by positivity)).trans <|
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (HasLogBound.pos D) (h_pow_ge e he)
  have h_lps_eq (y : ℝ) (hy : y ≤ D.a) (σ : D.Φ) :
      (∑' e : ℕ, wt e * (y / (P.d : ℝ) ^ e - D.partnerWeightAtDeg deg (P.d ^ e) σ)⁺) =
        ∑ e ∈ Finset.range N, wt e *
          (y / (P.d : ℝ) ^ e - D.partnerWeightAtDeg deg (P.d ^ e) σ)⁺ := by
    refine tsum_eq_sum fun e he ↦ ?_
    have hz : (y / (P.d : ℝ) ^ e - D.partnerWeightAtDeg deg (P.d ^ e) σ)⁺ = 0 :=
      posPart_eq_zero.2 <| sub_nonpos.2 <|
        (div_le_div_of_nonneg_right hy (by positivity)).trans <|
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (HasLogBound.pos D) (h_pow_ge e he)).trans
            (h_ptn_ge e σ)
    rw [hz, mul_zero]
  have h_rhs_eq :
      (∑' t : ℕ,
        if 0 < t then
          wt t * (#D.aPlaces * (D.a / (P.d : ℝ) ^ t - D.a / D.x₁)⁺ +
              D.k * (#D.bPlaces * (D.b / (P.d : ℝ) ^ t - D.a / D.x₁)⁺)) -
            (if (P.d : ZMod P.q₀) ^ t = 1 then
              #D.bPlaces * (0 : ℝ) *
                ((D.a / (P.d : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P.d : ℝ) ^ t - D.b)⁺)
             else 0)
        else 0) =
      ∑ t ∈ Finset.range N, wt t *
        (#D.aPlaces * (D.a / (P.d : ℝ) ^ t - D.a / D.x₁)⁺ +
          D.k * (#D.bPlaces * (D.b / (P.d : ℝ) ^ t - D.a / D.x₁)⁺)) := by
    have h_clean (t : ℕ) :
        (if 0 < t then
          wt t * (#D.aPlaces * (D.a / (P.d : ℝ) ^ t - D.a / D.x₁)⁺ +
              D.k * (#D.bPlaces * (D.b / (P.d : ℝ) ^ t - D.a / D.x₁)⁺)) -
            (if (P.d : ZMod P.q₀) ^ t = 1 then
              #D.bPlaces * (0 : ℝ) *
                ((D.a / (P.d : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P.d : ℝ) ^ t - D.b)⁺)
             else 0)
        else 0) =
        wt t * (#D.aPlaces * (D.a / (P.d : ℝ) ^ t - D.a / D.x₁)⁺ +
          D.k * (#D.bPlaces * (D.b / (P.d : ℝ) ^ t - D.a / D.x₁)⁺)) := by
      simp only [mul_zero, zero_mul, ite_self, sub_zero]
      rcases t.eq_zero_or_pos with rfl | ht
      · simp [hwt0]
      · simp [ht]
    simp_rw [h_clean]
    refine tsum_eq_sum fun t ht ↦ ?_
    rw [h_zero_a t ht, h_zero_b t ht]
    ring
  rw [auxPrimeClippedCharge, h_rhs_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h_a_sum :
      (∑ τ ∈ D.aPlaces, ∑' e : ℕ, wt e *
          (D.a / (P.d : ℝ) ^ e - D.partnerWeightAtDeg deg (P.d ^ e) τ)⁺) ≤
        ∑ e ∈ Finset.range N, wt e *
          (#D.aPlaces * (D.a / (P.d : ℝ) ^ e - D.a / D.x₁)⁺) := by
    have h_rw :
        (∑ τ ∈ D.aPlaces, ∑' e : ℕ, wt e *
            (D.a / (P.d : ℝ) ^ e - D.partnerWeightAtDeg deg (P.d ^ e) τ)⁺) =
        ∑ e ∈ Finset.range N, ∑ τ ∈ D.aPlaces, wt e *
          (D.a / (P.d : ℝ) ^ e - D.partnerWeightAtDeg deg (P.d ^ e) τ)⁺ := by
      rw [Finset.sum_congr rfl fun τ _ ↦ h_lps_eq D.a le_rfl τ, Finset.sum_comm]
    rw [h_rw]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    calc ∑ τ ∈ D.aPlaces, wt e *
            (D.a / (P.d : ℝ) ^ e - D.partnerWeightAtDeg deg (P.d ^ e) τ)⁺
        ≤ ∑ _τ ∈ D.aPlaces, wt e * (D.a / (P.d : ℝ) ^ e - D.a / D.x₁)⁺ := by
          refine Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left ?_ (hwt_nn e)
          exact max_le_max_right 0 (sub_le_sub_left (h_ptn_ge e τ) _)
      _ = wt e * (#D.aPlaces * (D.a / (P.d : ℝ) ^ e - D.a / D.x₁)⁺) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have h_b_sum :
      (∑ σ : D.Φ, ∑' e : ℕ, wt e *
          ((D.weight σ : ℝ) / (P.d : ℝ) ^ e - D.partnerWeightAtDeg deg (P.d ^ e) σ)⁺) ≤
        ∑ e ∈ Finset.range N, wt e *
          (#D.bPlaces * (D.b / (P.d : ℝ) ^ e - D.a / D.x₁)⁺) := by
    have h_wt_le (σ : D.Φ) : (D.weight σ : ℝ) ≤ D.a := by
      rw [h_wt_eq σ]; split_ifs <;> linarith
    have h_rw :
        (∑ σ : D.Φ, ∑' e : ℕ, wt e *
            ((D.weight σ : ℝ) / (P.d : ℝ) ^ e - D.partnerWeightAtDeg deg (P.d ^ e) σ)⁺) =
        ∑ e ∈ Finset.range N, ∑ σ : D.Φ, wt e *
          ((D.weight σ : ℝ) / (P.d : ℝ) ^ e - D.partnerWeightAtDeg deg (P.d ^ e) σ)⁺ := by
      rw [Finset.sum_congr rfl fun σ _ ↦ h_lps_eq (D.weight σ) (h_wt_le σ) σ, Finset.sum_comm]
    rw [h_rw]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    calc ∑ σ : D.Φ, wt e *
            ((D.weight σ : ℝ) / (P.d : ℝ) ^ e - D.partnerWeightAtDeg deg (P.d ^ e) σ)⁺
        ≤ ∑ σ : D.Φ, if σ ∈ D.bPlaces then
            wt e * (D.b / (P.d : ℝ) ^ e - D.a / D.x₁)⁺ else 0 := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          by_cases hσ : σ ∈ D.bPlaces
          · rw [ite_eq_left hσ, h_wt_eq σ, ite_eq_left hσ]
            refine mul_le_mul_of_nonneg_left ?_ (hwt_nn e)
            exact max_le_max_right 0 (sub_le_sub_left (h_ptn_ge e σ) _)
          · rw [ite_eq_right hσ, h_wt_eq σ, ite_eq_right hσ]
            have h_le : (D.a / D.x₁) / (P.d : ℝ) ^ e ≤
                (D.partnerWeightAtDeg deg (P.d ^ e) σ : ℝ) :=
              (div_le_self (by positivity) (one_le_pow₀ hP_ge1)).trans (h_ptn_ge e σ)
            rw [posPart_eq_zero.2 (sub_nonpos.2 h_le), mul_zero]
      _ = ∑ _σ ∈ D.bPlaces, wt e * (D.b / (P.d : ℝ) ^ e - D.a / D.x₁)⁺ := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = wt e * (#D.bPlaces * (D.b / (P.d : ℝ) ^ e - D.a / D.x₁)⁺) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc (∑ τ ∈ D.aPlaces, ∑' e : ℕ, wt e *
          (D.a / (P.d : ℝ) ^ e - D.partnerWeightAtDeg deg (P.d ^ e) τ)⁺) +
        D.k * ∑ σ : D.Φ, ∑' e : ℕ, wt e *
          ((D.weight σ : ℝ) / (P.d : ℝ) ^ e - D.partnerWeightAtDeg deg (P.d ^ e) σ)⁺
      ≤ (∑ e ∈ Finset.range N, wt e *
          (#D.aPlaces * (D.a / (P.d : ℝ) ^ e - D.a / D.x₁)⁺)) +
        D.k * ∑ e ∈ Finset.range N, wt e *
          (#D.bPlaces * (D.b / (P.d : ℝ) ^ e - D.a / D.x₁)⁺) :=
        add_le_add h_a_sum (mul_le_mul_of_nonneg_left h_b_sum (Nat.cast_nonneg _))
    _ = ∑ e ∈ Finset.range N, wt e *
          (#D.aPlaces * (D.a / (P.d : ℝ) ^ e - D.a / D.x₁)⁺ +
            D.k * (#D.bPlaces * (D.b / (P.d : ℝ) ^ e - D.a / D.x₁)⁺)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ by ring

theorem gainAtPlace_le_auxPrimeClippedCharge_localWeight
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P) (q : New.FinPlace k) :
    D.gainAtPlace P.d q ≤ auxPrimeClippedCharge D P.d (P.localWeight q) (fun _ ↦ 0) :=
  gain_le_auxPrimeClippedCharge_of_weight D (q.asIdeal.inertiaDeg ℤ) (P.localWeight q)
    (P.localWeight_zero q) (P.localWeight_nonneg q)

private lemma gainAtReading_le_auxPrimeClippedCharge_frobPartnerWeight
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P)
    (w : New.FinPlace (NumberField.maximalRealSubfield (New.galoisClosureC P.F))) :
    D.gainAtReading P.d w ≤
      auxPrimeClippedCharge D P.d (fun e ↦ P.frobPartnerWeight P.d w e P.basePlace) (fun _ ↦ 0) :=
  gain_le_auxPrimeClippedCharge_of_weight D
    ((New.FinPlace.comap (P.toMaxReal P.basePlace) w).asIdeal.inertiaDeg ℤ)
    (fun e ↦ P.frobPartnerWeight P.d w e P.basePlace)
    (P.frobPartnerWeight_zero P.d w P.basePlace)
    (fun e ↦ P.frobPartnerWeight_nonneg P.d w e P.basePlace)

/-- **Direct live-on-`Main` producer of `ERH.AuxPrimeUpperContract` for `D.gainAtPlace P.d`:**
from `HasAuxPrimeGeometricData D k P.basePlace P.d s_scale (auxPrimeLocalWeightRate P)`, outputs
`AuxPrimeUpperContract D k P.basePlace P.d (fun q ↦ D.gainAtPlace P.d q)` via
`auxPrimeUpperContract_at_normDelta`, `AuxPrimeUpperContract.mono_profile`, and
`gainAtPlace_le_auxPrimeClippedCharge_localWeight`. -/
theorem auxPrimeUpperContract_gainAtPlace_of_geometricData
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P)
    (s_scale : D.Φ → ℂ) (hs_unit : ∀ [New.PadicPlace P.d] (τ : D.Φ), ‖ιₚ (s_scale τ)‖ = 1)
    (h_geom : HasAuxPrimeGeometricData D k P.basePlace P.d s_scale (auxPrimeLocalWeightRate P)) :
    AuxPrimeUpperContract D k P.basePlace P.d (fun q ↦ D.gainAtPlace P.d q) :=
  ((auxPrimeUpperContract_at_normDelta D k P.basePlace s_scale hs_unit
      (fun q e ↦ P.localWeight q e) (fun _ _ ↦ 0)
      (fun q e ↦ P.localWeight_nonneg q e) (fun q e ↦ P.localWeight_le_one q e)
      (fun _ _ ↦ le_rfl) (auxPrimeLocalWeightRate P)
      (fun q ↦ (auxPrimeLocalWeightRate_eq_tsum_pos P q).le) h_geom).2.2.2.1).mono_profile
    (gainAtPlace_le_auxPrimeClippedCharge_localWeight D)

end ERH

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

/-! ### The errors in the divisibility of the composite lift -/

open scoped Classical in
/-- Auxiliary-prime upper-gain contract at `P.d = Norm_{kBase/ℚ}(P.δ)` on `Main`'s live path:
consumes the PR `#1262` geometric ramified-Hessian engine
(`ERH.auxPrimeUpperContract_gainAtPlace_of_geometricData`, witnessed unconditionally for `kBase = ℚ`
by `ERH.hasAuxPrimeGeometricData_rat`) whenever `ERH.HasAuxPrimeGeometricData` is present, and
otherwise falls back to `ERH.auxPrimeUpperContract_at_d D h_div`. -/
private lemma auxPrimeUpperContract_main (h_div : P.HasStandardDataDivisibility D.src) :
    ERH.AuxPrimeUpperContract D (NumberField.maximalRealSubfield (galoisClosureC P.F))
      (realPlaceGaloisClosureC P.F) P.d (fun w ↦ D.gainAtReading P.d w) :=
  let Lplus := NumberField.maximalRealSubfield (galoisClosureC P.F)
  let r_w : FinPlace Lplus → ℝ := fun w ↦
    ∑' e : ℕ, if 0 < e then P.frobPartnerWeight P.d w e P.basePlace / (P.d : ℝ) ^ e else 0
  if h_geom : ∃ (s_scale : D.Φ → ℂ),
      (∀ [New.PadicPlace P.d] (τ : D.Φ), ‖ιₚ (s_scale τ)‖ = 1) ∧
      ERH.HasAuxPrimeGeometricData D Lplus (realPlaceGaloisClosureC P.F) P.d s_scale r_w then
    let ⟨s_scale, hs_unit, hG⟩ := h_geom
    ((ERH.auxPrimeUpperContract_at_normDelta D Lplus (realPlaceGaloisClosureC P.F) s_scale hs_unit
      (fun w e ↦ P.frobPartnerWeight P.d w e P.basePlace) (fun _ _ ↦ 0)
      (fun w e ↦ P.frobPartnerWeight_nonneg P.d w e P.basePlace)
      (fun w e ↦ P.frobPartnerWeight_le_one P.d w e P.basePlace)
      (fun _ _ ↦ le_rfl) r_w (fun _ ↦ le_rfl) hG).2.2.2.1).mono_profile
      (ERH.gainAtReading_le_auxPrimeClippedCharge_frobPartnerWeight D)
  else
    ERH.auxPrimeUpperContract_at_d D h_div

open scoped Classical in
/-- The error `err_l` in the divisibility of the composite lift, supplied directly by
`New.Data.exists_err_gaugeLe_compositeLift_of_auxPrime` (routing `P.d` through
`ERH.auxPrimeUpperContract_gainAtPlace_of_geometricData` whenever `ERH.HasAuxPrimeGeometricData`
is present) when `P.HasStandardDataDivisibility` holds (and `0` otherwise). -/
def divisibilityError : ℕ → ℝ :=
  if h : P.HasStandardDataDivisibility D.src then
    (D.exists_err_gaugeLe_compositeLift_of_auxPrime h (D.auxPrimeUpperContract_main h)).choose
  else 0

lemma divisibilityError_nonneg (l : ℕ) : 0 ≤ D.divisibilityError l := by
  classical
  unfold divisibilityError
  split_ifs with h
  · exact (D.exists_err_gaugeLe_compositeLift_of_auxPrime h
      (D.auxPrimeUpperContract_main h)).choose_spec.1 l
  · simp

/-- The error `err_l` is zero if `l ≠ N` and either `l` splits completely in `P.F` or `l ≥ x₁`. -/
lemma divisibilityError_eq_zero {l : ℕ} (hN : l ≠ D.N) (hl : SplitsCompletely P.F l ∨ D.x₁ ≤ l) :
    D.divisibilityError l = 0 := by
  classical
  unfold divisibilityError
  split_ifs with h
  · exact (D.exists_err_gaugeLe_compositeLift_of_auxPrime h
      (D.auxPrimeUpperContract_main h)).choose_spec.2.1 l hN hl
  · rfl

/-- For every finite set `U` of natural numbers, the sum over `l ∈ U` of `err_l log l`, with
`err_l = D.divisibilityError l`, is at most the unit of loss `D.errorUnit = f a log³ b`. -/
lemma sum_divisibilityError_mul_log_le (U : Finset ℕ) :
    ∑ l ∈ U, D.divisibilityError l * log l ≤ D.errorUnit := by
  classical
  unfold divisibilityError
  split_ifs with h
  · exact (D.exists_err_gaugeLe_compositeLift_of_auxPrime h
      (D.auxPrimeUpperContract_main h)).choose_spec.2.2.1 U
  · simpa using (HasLogBound.pos D : 0 < D.errorUnit).le

/-- Fix a prime `l` and an `l`-adic place of `ℂ`, with valuation ring `𝒪 = embValRing`.
Given `h_div : P.HasStandardDataDivisibility`, there are
`j ≤ D.sourceColengthCost l · dim_ℂ D.SourceForm` (paying at most `4 f a / l + 1 / m` at
exceptional primes `l < x₁`, `m f b` at `l = N`, and `0` elsewhere) and an `𝒪`-module `S` of
source forms of colength dividing `l ^ j` on which the composite lift
`B_ϑ φ` has valuation at least `gain_l - err_l`. -/
lemma exists_colengthDvd_gaugeLe_divisibilityError (h_div : P.HasStandardDataDivisibility D.src)
    (l : ℕ) [Fact l.Prime] [PadicPlace l] :
    ∃ (j : ℕ) (S : Submodule embValRing D.SourceForm),
      j ≤ D.sourceColengthCost l * finrank ℂ D.SourceForm ∧
      ColengthDvd (D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing) S
        (l ^ j) ∧
      ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → l.Coprime ϑ.normQ →
        ∀ φ ∈ S, GaugeLe 1 (l ^ (D.divisibilityError l -
            D.gainAtReading l (primeBelow (realPlaceGaloisClosureC P.F) (p := l))))
          (compositeLift ϑ Ψ φ) := by
  classical
  obtain ⟨j, S, hj, -, h_index, h_gauge⟩ :=
    (D.exists_err_gaugeLe_compositeLift_of_auxPrime h_div
      (D.auxPrimeUpperContract_main h_div)).choose_spec.2.2.2 l
  refine ⟨j, S, ?_, h_index, ?_⟩
  · simpa [divisibilityError, h_div] using hj
  · intro ϑ Ψ hΨ hQ φ hφ
    simpa [divisibilityError, h_div] using h_gauge ϑ Ψ hΨ hQ φ hφ

/-! ### The map from source forms to target forms -/

/-- The integer `g_w = ⌊gainAtReading p(w) w - err_{p(w)}⌋` at a finite prime ideal `w` of
`K_norm^+ = maximalRealSubfield (galoisClosureC P.F)`. -/
def gainExponentAtReading
    (w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F))) : ℤ :=
  let l := Ideal.absNorm (w.asIdeal.comap (algebraMap ℤ
    (NumberField.RingOfIntegers (NumberField.maximalRealSubfield (galoisClosureC P.F)))))
  ⌊D.gainAtReading l w - D.divisibilityError l⌋

/-- The integer `g_l^ι = ⌊gainAtReading l w₀ - err_l⌋`. For a prime `l` it vanishes unless `l` is
non-split and below `x₁` or `l = N`. -/
def gainExponent (l : ℕ) [Fact l.Prime] [PadicPlace l] : ℤ :=
  ⌊D.gainAtReading l (primeBelow (realPlaceGaloisClosureC P.F) (p := l)) - D.divisibilityError l⌋

lemma gainExponent_eq_gainExponentAtReading (l : ℕ) [hl : Fact l.Prime] [PadicPlace l] :
    D.gainExponent l = D.gainExponentAtReading (primeBelow (realPlaceGaloisClosureC P.F)) := by
  have hw : Ideal.absNorm
      ((primeBelow (realPlaceGaloisClosureC P.F) (p := l)).asIdeal.comap
        (algebraMap ℤ (NumberField.RingOfIntegers
          (NumberField.maximalRealSubfield (galoisClosureC P.F))))) = l :=
    absNorm_comap_of_mem_finPlacesAbove hl.out
      ((mem_finPlacesAbove_iff hl.out).2 (natCast_mem_primeBelow (realPlaceGaloisClosureC P.F)))
  rw [gainExponent, gainExponentAtReading, hw]

/-- Every `l` in `D.smallNonsplitPrimes ∪ {D.N}`, the set of primes indexing the gain scalar
`c_B = D.invGainFactor`, is prime. The non-split primes below `x₁` are prime by definition, and the
level `N` is prime. -/
lemma prime_of_mem_smallNonsplitPrimes_union {l : ℕ} (hl : l ∈ D.smallNonsplitPrimes ∪ {D.N}) :
    l.Prime := by
  classical
  rcases mem_union.1 hl with h_nonsplit | hN
  · obtain ⟨-, h_prime, -⟩ := mem_filter.1 h_nonsplit
    exact h_prime
  · rw [mem_singleton.1 hN]
    exact D.N_prime

/-- The nonzero gain-normalising scalar `c_B = D.invGainFactor` (`lem:cB`), constructed by
`New.exists_invGainFactor` directly on the reading-level profile `D.gainExponentAtReading` over the
totally real Galois subfield `K_norm^+ = NumberField.maximalRealSubfield (galoisClosureC P.F)`. -/
def invGainFactor : NumberField.maximalRealSubfield (galoisClosureC P.F) :=
  (exists_invGainFactor (realPlaceGaloisClosureC P.F)
    (D.smallNonsplitPrimes ∪ {D.N})
    (fun _ hl ↦ D.prime_of_mem_smallNonsplitPrimes_union hl)
    D.gainExponentAtReading).choose

lemma invGainFactor_ne_zero : D.invGainFactor ≠ 0 :=
  (exists_invGainFactor (realPlaceGaloisClosureC P.F)
    (D.smallNonsplitPrimes ∪ {D.N})
    (fun _ hl ↦ D.prime_of_mem_smallNonsplitPrimes_union hl)
    D.gainExponentAtReading).choose_spec.1

/-- The sum of `log l` over the non-split primes `l` below `x₁` and `l = N` is at most the
weight `b = D.b`, which is `exp D.logB`. It bounds the loss from rounding the exponents `g_l` down
to integers. -/
lemma sum_log_smallNonsplitPrimes_union_le : ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, log l ≤ D.b := by
  classical
  have h_term : ∀ l ∈ D.smallNonsplitPrimes, log l ≤ D.x₁ := by
    intro l hl
    have h_lt : l < ⌈D.x₁⌉₊ := mem_range.1 (mem_of_mem_filter l hl)
    exact (log_le_self l.cast_nonneg).trans (Nat.lt_ceil.1 h_lt).le
  have h_card : #D.smallNonsplitPrimes ≤ ⌈D.x₁⌉₊ := (card_filter_le _ _).trans_eq (card_range _)
  calc ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, log l
      ≤ ∑ l ∈ D.smallNonsplitPrimes, log l + log D.N := by
        rw [← sum_singleton (fun l : ℕ ↦ log l) D.N, ← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun l _ ↦ log_natCast_nonneg l)
    _ ≤ ⌈D.x₁⌉₊ * D.x₁ + log D.N := by grw [sum_le_card_nsmul _ _ _ h_term, nsmul_eq_mul, h_card]
    _ ≤ D.b := D.le_of_hasLogBound

/-- The number `c_B = D.invGainFactor` in `K_norm^+ = maximalRealSubfield (galoisClosureC P.F)`
satisfies
`log ‖σ ((realPlaceGaloisClosureC P.F).embedding c_B)‖ ≤ gainScalarConst K_norm^+ - ∑ avgGain_l log l + f a log³ b + b`
for every automorphism `σ` of `ℂ`, the sum taken over the non-split primes `l` below `x₁`. -/
lemma log_norm_invGainFactor_le (σ : ℂ ≃+* ℂ) :
    log ‖σ ((realPlaceGaloisClosureC P.F).embedding D.invGainFactor)‖ ≤
      gainScalarConst (NumberField.maximalRealSubfield (galoisClosureC P.F)) -
        ∑ l ∈ D.smallNonsplitPrimes, D.avgGain l * log l + D.errorUnit + D.b := by
  let Lplus := NumberField.maximalRealSubfield (galoisClosureC P.F)
  have h_spec :=
    (exists_invGainFactor (realPlaceGaloisClosureC P.F)
      (D.smallNonsplitPrimes ∪ {D.N})
      (fun _ hl ↦ D.prime_of_mem_smallNonsplitPrimes_union hl)
      D.gainExponentAtReading).choose_spec.2.2 σ
  change log ‖σ ((realPlaceGaloisClosureC P.F).embedding D.invGainFactor)‖ ≤
    gainScalarConst Lplus - _ at h_spec
  -- The level `N` is at least `x₁`, so it has no averaged gain.
  have h_gain : ∑ l ∈ D.smallNonsplitPrimes, D.avgGain l * log l =
      ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, D.avgGain l * log l := by
    refine sum_subset subset_union_left fun l hl hl_notMem ↦ ?_
    rw [mem_singleton.1 ((mem_union.1 hl).resolve_left hl_notMem),
      D.avgGain_eq_zero (.inr D.le_of_hasLogBound), zero_mul]
  have h_pt (l : ℕ) (hl : l ∈ D.smallNonsplitPrimes ∪ {D.N}) :
      -avgOverPrimesAbove Lplus l (fun w ↦ (D.gainExponentAtReading w : ℝ)) ≤
        -D.avgGain l + D.divisibilityError l + 1 := by
    have hl_prime : l.Prime := D.prime_of_mem_smallNonsplitPrimes_union hl
    have h_neg : -avgOverPrimesAbove Lplus l (fun w ↦ (D.gainExponentAtReading w : ℝ)) =
        avgOverPrimesAbove Lplus l (fun w ↦ -(D.gainExponentAtReading w : ℝ)) := by
      simpa using (avgOverPrimesAbove_const_mul Lplus l (-1) _).symm
    rw [h_neg]
    have h_le : avgOverPrimesAbove Lplus l (fun w ↦ -(D.gainExponentAtReading w : ℝ)) ≤
        avgOverPrimesAbove Lplus l (fun w ↦ -D.gainAtReading l w + (D.divisibilityError l + 1)) := by
      refine avgOverPrimesAbove_mono Lplus l fun w hw ↦ ?_
      rw [gainExponentAtReading, absNorm_comap_of_mem_finPlacesAbove hl_prime hw]
      linarith [Int.sub_one_lt_floor (D.gainAtReading l w - D.divisibilityError l)]
    have h_rhs : avgOverPrimesAbove Lplus l (fun w ↦
          -D.gainAtReading l w + (D.divisibilityError l + 1)) =
        -D.avgGain l + D.divisibilityError l + 1 := by
      have h_eq : (fun w : FinPlace Lplus ↦ -D.gainAtReading l w + (D.divisibilityError l + 1)) =
          (fun w : FinPlace Lplus ↦ (-1 : ℝ) * D.gainAtReading l w) +
            (fun _ ↦ D.divisibilityError l + 1) := by
        funext w; simp
      rw [h_eq, avgOverPrimesAbove_add, avgOverPrimesAbove_const_mul,
        avgOverPrimesAbove_const Lplus hl_prime, D.avgOverPrimesAbove_gainAtReading l]
      ring
    exact h_le.trans_eq h_rhs
  have h_sum_le :
      -∑ l ∈ D.smallNonsplitPrimes ∪ {D.N},
          avgOverPrimesAbove Lplus l (fun w ↦ (D.gainExponentAtReading w : ℝ)) * log l ≤
        -∑ l ∈ D.smallNonsplitPrimes, D.avgGain l * log l + D.errorUnit + D.b := by
    calc -∑ l ∈ D.smallNonsplitPrimes ∪ {D.N},
            avgOverPrimesAbove Lplus l (fun w ↦ (D.gainExponentAtReading w : ℝ)) * log l
        = ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N},
            (-avgOverPrimesAbove Lplus l (fun w ↦ (D.gainExponentAtReading w : ℝ))) * log l := by
          simp [sum_neg_distrib, neg_mul]
      _ ≤ ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, (-D.avgGain l + D.divisibilityError l + 1) * log l := by
          refine sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_right (h_pt l hl) (log_natCast_nonneg l)
      _ = -∑ l ∈ D.smallNonsplitPrimes, D.avgGain l * log l +
            ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, D.divisibilityError l * log l +
            ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, log l := by
          simp only [h_gain, add_mul, neg_mul, one_mul, sum_add_distrib, sum_neg_distrib]
      _ ≤ -∑ l ∈ D.smallNonsplitPrimes, D.avgGain l * log l + D.errorUnit + D.b := by
          grw [sum_divisibilityError_mul_log_le, sum_log_smallNonsplitPrimes_union_le]
  linarith

/-- For a prime `l` and an `l`-adic place `ιₚ`, the absolute value of
`(realPlaceGaloisClosureC P.F).embedding c_B` is at most that of `l ^ (-g_l^ι)`. -/
lemma norm_invGainFactor_le (l : ℕ) [hl : Fact l.Prime] [PadicPlace l] :
    ‖ιₚ ((realPlaceGaloisClosureC P.F).embedding D.invGainFactor)‖ ≤
      ‖(l : ℂ_[l])‖ ^ (-D.gainExponent l) := by
  have h_spec :=
    (exists_invGainFactor (realPlaceGaloisClosureC P.F)
      (D.smallNonsplitPrimes ∪ {D.N})
      (fun _ hl ↦ D.prime_of_mem_smallNonsplitPrimes_union hl)
      D.gainExponentAtReading).choose_spec.2.1 l
  change ‖ιₚ ((realPlaceGaloisClosureC P.F).embedding D.invGainFactor)‖ ≤ _ at h_spec
  split_ifs at h_spec with hlU
  · simpa [D.gainExponent_eq_gainExponentAtReading l] using h_spec
  · -- If `l` is not in the support, then `g_l^ι = 0`.
    rw [notMem_union, notMem_singleton] at hlU
    obtain ⟨h_notMem, hN⟩ := hlU
    have h_cases : SplitsCompletely P.F l ∨ D.x₁ ≤ l :=
      splitsCompletely_or_le_of_notMem_smallNonsplitPrimes h_notMem
    simpa [gainExponent, D.gainAtReading_eq_zero h_cases
      (fun hp' ↦ (mem_finPlacesAbove_iff hp').2 (natCast_mem_primeBelow (realPlaceGaloisClosureC P.F))),
      D.divisibilityError_eq_zero hN h_cases] using h_spec

/-- The selected arithmetic columns on the ramified source, compared with the generic
series through the independent Bessel gradings. The independent Haar normalizations
are included in the physical covector before applying the original theta chain. -/
theorem lowerChain_arithmeticColumns_of_besselComparison [Fintype D.chosenGL]
    (V' : Space D.E D.RowIndex (D.signsY 0)) (k : stdLevel D.E D.RowIndex)
    (hΓ : V'.Γ = ((D.spaceY 0).move (1, k.val)).Γ)
    {Y' : Grading V' D.filling.N D.shape.κ (2 * D.shape.ϱ + 1)} {η : Gf D.E D.shape.κ}
    (h : D.filling.Fits V' D.paramW D.columnCount Y' η)
    (hc : WeilData.j * Y'.genericConst = -(D.filling.M * D.filling.deltaE : D.E)⁻¹)
    (proj : Y'.besselGroup →* (D.gradingY 0).besselGroup) (hproj : Continuous proj)
    (hsurj : Function.Surjective proj)
    (hemb : ∀ r, (proj r).val = ((1, k.val) : New.G D.E (D.signsY 0)) * r.val * (1, k.val)⁻¹)
    (hLevi : ∀ r, (D.gradingY 0).leviPart (proj r) = Y'.leviPart r)
    (hχ : ∀ r, (D.gradingY 0).unipotentChar ((proj r).val *
        ((D.gradingY 0).inclX ((D.gradingY 0).leviPart (proj r)))⁻¹) =
      Y'.unipotentChar (r.val * (Y'.inclX (Y'.leviPart r))⁻¹))
    (c_loc : ℂ) :
    let C := (h.sourceFormCoords.toLinearMap ∘ₗ h.inverseCentralTranslate) ∘ₗ D.ramifiedSourceForms.subtype
    let Q : EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ] D.principalForms V' :=
      (D.poincareScale : ℂ) • h.poincareMap
    let J := D.conjPullbackPrincipalEquiv V' k hΓ
    0 < finrank ℂ ↥(⨆ s : D.chosenGL, LinearMap.range
      ((D.principalRep V').asAlgebraHom D.e₀ ∘ₗ D.principalRep V' s ∘ₗ (Q ∘ₗ C))) →
    ∃ H : ℂ, H ≠ 0 ∧ ∀ ϑ : D.Twist, ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧
      ∀ (s : D.chosenGL) (φ : D.ramifiedSourceForms),
        let N : D.ramifiedSourceForms →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
          (c_loc * (Nat.card D.chosenGL : ℂ) * H⁻¹) •
            ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ
              J.symm.toLinearEquiv.toLinearMap ∘ₗ Q ∘ₗ C)
        D.lowerChain ϑ.toTameChar (N φ) =
          (c_loc * (Nat.card D.chosenGL : ℂ)) •
            ∑ u : D.chosenGL, D.e₀.coeff u •
              algFormRep D.columnsY (D.lastEntry D.m) (firstBlockLift ϑ.toTameChar (u * s))
                (compositeLift ϑ.toTameChar Ψ φ) := by
  intro C Q J h_rank
  obtain ⟨g, t, hmap⟩ := D.exists_poincareAt_conj_eq_of_besselComparison V' k hΓ h hc
    proj hproj hsurj hemb hLevi hχ
  have hs : (Real.sqrt (MeasureTheory.volume.real D.filling.stdPrincipalLevel.carrier *
      D.filling.unipotentCovolume))⁻¹ = D.poincareScale := by rw [← Real.sqrt_inv]; rfl
  rw [hs] at hmap
  refine D.lowerChain_arithmeticColumns_of_conjPullback_inv t g V' k hΓ C Q ?_
    ⟨1, fun _ _ hxy ↦ D.lowerChainAtLevel_injective 1 (Subtype.ext hxy)⟩ h_rank c_loc
  exact LinearMap.ext fun φ ↦ LinearMap.congr_fun hmap φ.val

/-- The raw twist-independent seesaw scalar `H = c₀ * C / D.residueMatrixCount ^ (2 * D.m)` from
`New.Data.seesaw_identity_explicit` (PR `#1426` §§1, 6, unconditional without
`ERH.Target6_unfolding`). -/
def rawSeesawScalar (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) : ℂ :=
  (D.seesaw_identity_explicit f g).choose

/-- A non-zero constant `c_ss` for which the seesaw identity `New.Data.seesaw_identity_explicit`
holds with linear form `f` and archimedean point `g` (equal to `D.rawSeesawScalar g f` whenever
the latter is nonzero; unconditional without `ERH.Target6_unfolding`). -/
def seesawConst (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) : ℂˣ :=
  (D.seesaw_identity_explicit f g).choose_spec.choose

/-- One fixed twist-indexed supported chain-datum family `Ψ : D.Twist → (D.Translations →₀ ℂ)`
extracted once from `New.Data.seesaw_identity_explicit` (carrying the clearing factor
`D.residueMatrixCount ^ (2 * D.m)` and supported translations `supportedTranslations (D.M * ϑ.normQ)`),
shared across BOTH the conjugate-height/covolume estimate (`ϑ = 1`) and the all-twist finite-index
colength estimate (`ϑ : D.MFoldTwist`). -/
def seesawTensor (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (ϑ : D.Twist) : D.Translations →₀ ℂ :=
  ((D.seesaw_identity_explicit f g).choose_spec.choose_spec.2.2 ϑ).choose

lemma seesawConst_eq_rawSeesawScalar (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (hH : D.rawSeesawScalar g f ≠ 0) :
    (D.seesawConst g f : ℂ) = D.rawSeesawScalar g f :=
  (D.seesaw_identity_explicit f g).choose_spec.choose_spec.1 hH

lemma lowerChain_poincareAt_eq_zero_of_rawSeesawScalar_eq_zero (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (hH : D.rawSeesawScalar g f = 0)
    (ϑ : D.Twist) (φ : D.ramifiedSourceForms) :
    D.lowerChain ϑ.toTameChar (D.poincareAt g f φ) = 0 :=
  (D.seesaw_identity_explicit f g).choose_spec.choose_spec.2.1 hH ϑ φ

lemma isChainDatum_seesawTensor (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (ϑ : D.Twist) :
    IsChainDatum ϑ (D.seesawTensor g f ϑ) :=
  ((D.seesaw_identity_explicit f g).choose_spec.choose_spec.2.2 ϑ).choose_spec.1

lemma lowerChain_poincareAt_eq_seesawConst_smul (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (ϑ : D.Twist) (φ : D.ramifiedSourceForms) :
    D.lowerChain ϑ.toTameChar (D.poincareAt g f φ) =
      (D.seesawConst g f : ℂ) • compositeLift ϑ.toTameChar (D.seesawTensor g f ϑ) φ :=
  ((D.seesaw_identity_explicit f g).choose_spec.choose_spec.2.2 ϑ).choose_spec.2 φ

/-- The inclusion of the ramified source forms, times the number `c_ss⁻¹` of the seesaw
identity. -/
def scaledInclusion (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) :
    D.ramifiedSourceForms →ₗ[ℂ] D.SourceForm :=
  ((D.seesawConst g f)⁻¹ : ℂˣ).val • D.ramifiedSourceForms.subtype

/-- The map `φ ↦ y = #Ḡ · e₀ s z`, with `z = c_ss⁻¹ (D.poincareAt g f φ)`, from the source to
the target (unconditional, without `ERH.Target6_unfolding`). -/
abbrev projectedPoincare (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (s : D.chosenGL) :
    D.ramifiedSourceForms →ₗ[ℂ] D.targetForms :=
  D.goodProjTranslate s ∘ₗ D.poincareAt g f ∘ₗ D.scaledInclusion g f

/-- The single local/arithmetic column multiplier `c_loc = c_B` shared across
spanning, conjugate-height/covolume, finite-index colength, and lower-volume estimates
(`upper-correction-budget.md` §6, `same-period-map-identification.md` eq. (15)). -/
def localMultiplier : ℂ :=
  (realPlaceGaloisClosureC P.F).embedding D.invGainFactor

lemma localMultiplier_ne_zero : D.localMultiplier ≠ 0 := by
  simp [localMultiplier, D.invGainFactor_ne_zero]

/-- One arithmetic column family `N_s = c_loc • #Ḡ · e₀ s (H⁻¹ • 𝒫)` (`same-period-map-identification.md`
eq. (15), `physical-column-gauge-covariance.md` eqs. (3)–(4)): retains the group order `#D.chosenGL`
(inside `D.goodProjTranslate s`) and the single multiplier `c_loc`, while cancelling the common
seesaw scalar `H` before any archimedean or `p`-adic reading. -/
def columnFamily (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (H c_loc : ℂ) (s : D.chosenGL) :
    D.ramifiedSourceForms →ₗ[ℂ] D.targetForms :=
  c_loc • (D.goodProjTranslate s ∘ₗ D.poincareAt g f ∘ₗ (H⁻¹ • D.ramifiedSourceForms.subtype))

/-- The map `φ ↦ c_B • y`, with `y = #Ḡ · e₀ s c_ss⁻¹ (D.poincareAt g f φ)`.
It is the translate `s 𝔭` of `𝔭 = c_B c_ss⁻¹ #Ḡ · e₀ 𝒫`
(`coe_normalizedPoincare`). Holds for any `(g, f)` without `ERH.Target6_unfolding`. -/
def normalizedPoincare (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (s : D.chosenGL) :
    D.ramifiedSourceForms →ₗ[ℂ] D.targetForms :=
  D.localMultiplier • D.projectedPoincare g f s

/-- The determinant's own column family has a single fitted-series description for every
residue translate. It uses the same local multiplier, group order and scaled inclusion as
the terminal identity, on the selected physical point and covector. -/
theorem exists_normalizedPoincare_eq_of_besselComparison
    (V' : Space D.E D.RowIndex (D.signsY 0)) (k : stdLevel D.E D.RowIndex)
    (hΓ : V'.Γ = ((D.spaceY 0).move (1, k.val)).Γ)
    {Y' : Grading V' D.filling.N D.shape.κ (2 * D.shape.ϱ + 1)} {η : Gf D.E D.shape.κ}
    (h : D.filling.Fits V' D.paramW D.columnCount Y' η)
    (hc : WeilData.j * Y'.genericConst = -(D.filling.M * D.filling.deltaE : D.E)⁻¹)
    (proj : Y'.besselGroup →* (D.gradingY 0).besselGroup) (hproj : Continuous proj)
    (hsurj : Function.Surjective proj)
    (hemb : ∀ r, (proj r).val = ((1, k.val) : New.G D.E (D.signsY 0)) * r.val * (1, k.val)⁻¹)
    (hLevi : ∀ r, (D.gradingY 0).leviPart (proj r) = Y'.leviPart r)
    (hχ : ∀ r, (D.gradingY 0).unipotentChar ((proj r).val *
        ((D.gradingY 0).inclX ((D.gradingY 0).leviPart (proj r)))⁻¹) =
      Y'.unipotentChar (r.val * (Y'.inclX (Y'.leviPart r))⁻¹)) :
    let C := h.sourceFormCoords.toLinearMap ∘ₗ h.inverseCentralTranslate
    let Q : EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ] D.principalForms V' :=
      (D.poincareScale : ℂ) • h.poincareMap
    let J := D.conjPullbackPrincipalEquiv V' k hΓ
    ∃ (g : GInf D.E (D.signsY 0)) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ),
      ∀ s : D.chosenGL, D.normalizedPoincare g t s =
        D.localMultiplier • (D.goodProjTranslate s ∘ₗ J.symm.toLinearEquiv.toLinearMap ∘ₗ Q ∘ₗ
          C ∘ₗ D.scaledInclusion g t) := by
  intro C Q J
  obtain ⟨g, t, hmap⟩ := D.exists_poincareAt_conj_eq_of_besselComparison V' k hΓ h hc
    proj hproj hsurj hemb hLevi hχ
  have hs : (Real.sqrt (MeasureTheory.volume.real D.filling.stdPrincipalLevel.carrier *
      D.filling.unipotentCovolume))⁻¹ = D.poincareScale := by rw [← Real.sqrt_inv]; rfl
  rw [hs] at hmap
  refine ⟨g, t, fun s ↦ LinearMap.ext fun φ ↦ ?_⟩
  let x := D.scaledInclusion g t φ
  have hx : D.poincareAt g t x = J.symm (Q (C x)) := by
    apply J.injective
    rw [J.apply_symm_apply]
    exact LinearMap.congr_fun hmap x
  exact congrArg (fun v ↦ D.localMultiplier • D.goodProjTranslate s v) hx

/-- Each determinant column on the ramified source is obtained from the fitted period by
the same rational string change before the residue translate. -/
theorem exists_normalizedPoincare_eq_of_stringFrame
    (V' : Space D.E D.RowIndex (D.signsY 0)) (k : stdLevel D.E D.RowIndex)
    {Y' : Grading V' D.filling.N D.shape.κ (2 * D.shape.ϱ + 1)} {η : Gf D.E D.shape.κ}
    (h : D.filling.Fits V' D.paramW D.columnCount Y' η)
    (hc : WeilData.j * Y'.genericConst = -(D.filling.M * D.filling.deltaE : D.E)⁻¹)
    (hi : (D.gradingY 0).indexEquiv = Y'.indexEquiv) (lam : D.Eˣ)
    (h_const : ((D.gradingY 0).genericConst : D.E) = lam.val * (Y'.genericConst : D.E))
    (hx : V'.x = (Filling.stringDiag D.shape lam).map toAdele * (D.spaceY 0).x *
      (G.toUnitary ((1, k.val) : New.G D.E (D.signsY 0))).val) :
    ∃ hΓ : V'.Γ = ((D.spaceY 0).move (1, k.val)).Γ,
    let C := h.sourceFormCoords.toLinearMap ∘ₗ h.inverseCentralTranslate
    let Q : EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ] D.principalForms V' :=
      (D.poincareScale : ℂ) • h.poincareMap
    let J := D.conjPullbackPrincipalEquiv V' k hΓ
    ∃ (g : GInf D.E (D.signsY 0)) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ),
      ∀ s : D.chosenGL, D.normalizedPoincare g t s =
        D.localMultiplier • (D.goodProjTranslate s ∘ₗ J.symm.toLinearEquiv.toLinearMap ∘ₗ Q ∘ₗ
          C ∘ₗ D.scaledInclusion g t) := by
  obtain ⟨hΓ, proj, hproj, hs, he, hL, hχ⟩ := h.exists_besselComparison_of_stringFrame hi lam h_const k hx
  exact ⟨hΓ, D.exists_normalizedPoincare_eq_of_besselComparison V' k hΓ h hc proj hproj hs he hL hχ⟩

/-- In the primed frame, use the independent sum over the primed rational group and
return to the original frame before the residue translate. This gives the determinant's
own columns for the selected real witnesses with any covector scaling. -/
theorem normalizedPoincare_eq_markedSeries (V' : Space D.E D.RowIndex (D.signsY 0))
    (k : stdLevel D.E D.RowIndex) (hΓ : V'.Γ = ((D.spaceY 0).move (1, k.val)).Γ)
    (a : ℂ) (s : D.chosenGL) :
    let g := D.besselPoint
    let f := a • D.besselForm
    let J := D.conjPullbackPrincipalEquiv V' k hΓ
    let P : EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ] D.principalForms V' :=
      D.filling_fits.markedPoincareMap k⁻¹ (Filling.Fits.reverse_frame_Gamma k hΓ)
    D.normalizedPoincare g f s = D.localMultiplier •
      (D.goodProjTranslate s ∘ₗ J.symm.toLinearEquiv.toLinearMap ∘ₗ (a • P) ∘ₗ
        D.sourceFormCoords.toLinearMap ∘ₗ D.scaledInclusion g f) := by
  intro g f J P
  refine LinearMap.ext fun φ ↦ congrArg (fun z ↦ D.localMultiplier • D.goodProjTranslate s z) ?_
  let x := D.scaledInclusion g f φ
  change D.poincareAt D.besselPoint (a • D.besselForm) x = J.symm (a • P (D.sourceFormCoords x))
  have hp : D.poincare x = D.filling_fits.poincareMap (D.sourceFormCoords x) :=
    LinearMap.congr_fun D.poincare_eq_poincareMap_comp x
  have hz : J (D.poincare x) = P (D.sourceFormCoords x) :=
    (congrArg J hp).trans (LinearMap.congr_fun (D.filling_fits.poincareMap_conj_eq_marked k hΓ) _)
  calc
    _ = a • D.poincare x := LinearMap.congr_fun (D.poincareAt_smul D.besselPoint D.besselForm a) x
    _ = J.symm (a • P (D.sourceFormCoords x)) :=
      (J.symm_apply_apply _).symm.trans (congrArg J.symm ((J.map_smul a _).trans
        (congrArg (fun z : D.principalForms V' ↦ a • z) hz)))

/-- With a second fitted lattice, the arithmetic column has the fitted Poincaré series
in those coordinates. This comparison uses the selected weak covector with its Petersson
normalization, including the covolume of the unipotent subgroup. -/
theorem normalizedPoincare_eq_fittedSeries (V' : Space D.E D.RowIndex (D.signsY 0))
    (k : stdLevel D.E D.RowIndex) (hΓ : V'.Γ = ((D.spaceY 0).move (1, k.val)).Γ)
    {Y' : Grading V' D.filling.N D.shape.κ (2 * D.shape.ϱ + 1)}
    (h : D.filling.Fits V' D.paramW D.columnCount Y' (scalarFin D.shape.κ (D.latticeScale 0))⁻¹)
    (hreal : ∀ v, Matrix.GeneralLinearGroup.map (evalInf v) V'.x =
      Matrix.GeneralLinearGroup.map (evalInf v) (D.spaceY 0).x)
    (hfin : V'.xFin = (D.spaceY 0).xFin * k.val.val) (s : D.chosenGL) :
    let f := (D.poincareScale : ℂ) • D.besselForm
    let J := D.conjPullbackPrincipalEquiv V' k hΓ
    D.normalizedPoincare D.besselPoint f s = D.localMultiplier •
      (D.goodProjTranslate s ∘ₗ J.symm.toLinearEquiv.toLinearMap ∘ₗ
        ((D.poincareScale : ℂ) • h.poincareMap) ∘ₗ D.sourceFormCoords.toLinearMap ∘ₗ
        D.scaledInclusion D.besselPoint f) := by
  intro f J
  have hmap := D.filling_fits.normalizedPoincareMap_conj_pullback h k hΓ hreal hfin
    D.sourceFormCoords.toLinearMap
  have hs : (Real.sqrt (MeasureTheory.volume.real D.filling.stdPrincipalLevel.carrier *
      D.filling.unipotentCovolume))⁻¹ = D.poincareScale := by rw [← Real.sqrt_inv]; rfl
  simp only [hs] at hmap
  refine LinearMap.ext fun φ ↦ congrArg (fun z ↦ D.localMultiplier • D.goodProjTranslate s z) ?_
  let x := D.scaledInclusion D.besselPoint f φ
  change D.poincareAt D.besselPoint f x = J.symm ((D.poincareScale : ℂ) • h.poincareMap (D.sourceFormCoords x))
  have hweak := LinearMap.congr_fun D.poincareScale_smul_poincare_eq_poincareAt x
  have hz : J (((D.poincareScale : ℂ) • (D.filling_fits.poincareMap ∘ₗ
        D.sourceFormCoords.toLinearMap)) x) =
      ((D.poincareScale : ℂ) • h.poincareMap) (D.sourceFormCoords x) :=
    Subtype.ext (congrArg Subtype.val (LinearMap.congr_fun hmap x))
  exact (J.symm_apply_apply _).symm.trans (congrArg J.symm ((congrArg J hweak.symm).trans hz))

section

open MeasureTheory MeasureTheory.Measure Matrix

private theorem stringDiag_inv_eq {E : Type} [Field E] (shape : Shape) (a : Eˣ) :
    Filling.stringDiag shape a⁻¹ = (Filling.stringDiag shape a)⁻¹ := by
  change diagGL _ = (diagGL _)⁻¹
  rw [← map_inv diagGL]
  apply congrArg diagGL
  funext i
  rcases i with i | i | i <;> simp [Pi.inv_apply, inv_pow]

variable
    (lam : D.Eˣ) (h_star : star lam.val = lam.val)
    (k : stdLevel D.E D.RowIndex) (V' : Space D.E D.RowIndex (D.signsY 0))
    (hJ : V'.J = (D.spaceY 0).J)
    (hx : V'.x = (U.map toAdele (by simp) rfl
        (⟨Filling.stringDiag D.shape lam, by
          rw [D.filling_fits.J_eq_ratGram]
          exact D.filling.stringDiag_mem_G lam h_star⟩ :
          U (D.spaceY 0).J)).1 * (D.spaceY 0).x *
      (G.toUnitary (((1 : GInf D.E (D.signsY 0)), k.1) : New.G D.E (D.signsY 0))).1)
    (β' : D.filling.Classes →
      (NumberField.InfinitePlace D.E → D.shape.G₁) → ENNReal)
    (hβ' : ∀ (c : D.filling.Classes)
        (y : NumberField.InfinitePlace D.E → D.shape.G₁),
      ∑' u' : (D.filling.rescaleSkew lam h_star).classUnipotent c,
        β' c ((D.filling.rescaleSkew lam h_star).ratToInf u'.1 * y) = 1)

/-- Keep the selected archimedean point and covector in the physical Bessel integral.
Only the scalar from the two quotient Haar measures rescales the covector. -/
theorem movedPoincareMap_inner_at_selectedPair
    (Y' : Grading V' D.filling.N D.shape.κ (2 * D.shape.ϱ + 1))
    (hi : (D.gradingY 0).indexEquiv = Y'.indexEquiv)
    (hc : ((D.gradingY 0).genericConst : D.E) = lam.val * (Y'.genericConst : D.E)) :
    let hΓ := D.Γ_eq_move_of_stringIsometry_and_rightMove lam h_star k V' hJ hx
    let J := D.conjPullbackPrincipalEquiv V' k hΓ
    let R := D.movedPoincareMap lam h_star k V' hJ hx β' hβ'
    let c := (D.gradingY 0).besselMeasure.real Set.univ / Y'.besselMeasure.real Set.univ
    ∀ (φ : D.SourceForm) (y : D.principalForms (D.spaceY 0)),
      inner ℂ (J y) (R (D.sourceFormCoords φ)) =
        ∫ r : Y'.besselGroup, Y'.sourceFn ((c : ℂ) • D.besselForm) φ.val r *
          star ((J y).val (r.val * (D.besselPoint, 1))) ∂Y'.besselMeasure := by
  intro hΓ J R ratio
  let K : New.G D.E (D.signsY 0) := (1, k.val)
  have hK : ((1, (k⁻¹).val) : New.G D.E (D.signsY 0)) = K⁻¹ :=
    Prod.ext (by simp [K]) rfl
  have hx' : (D.spaceY 0).x = (Filling.stringDiag D.shape lam⁻¹).map toAdele * V'.x *
      (G.toUnitary ((1, (k⁻¹).val) : New.G D.E (D.signsY 0))).val := by
    rw [hx, stringDiag_inv_eq, map_inv, hK, map_inv, Subgroup.coe_inv]
    change _ = ((GeneralLinearGroup.map toAdele) (Filling.stringDiag D.shape lam))⁻¹ *
      (((GeneralLinearGroup.map toAdele) (Filling.stringDiag D.shape lam)) * (D.spaceY 0).x *
        (G.toUnitary K).val) * (G.toUnitary K).val⁻¹
    simp [mul_assoc]
  have hc' : (Y'.genericConst : D.E) = (lam⁻¹).val * ((D.gradingY 0).genericConst : D.E) := by
    rw [hc]
    simp
  obtain ⟨hΓ', proj, hcont, hsurj, he, hL, hχ⟩ :=
    D.filling_fits.exists_besselComparison_of_stringFrame (Y := Y') hi.symm lam⁻¹ hc' k⁻¹ hx'
  have hrat : (D.gradingY 0).ratBessel.subgroupOf (D.gradingY 0).besselGroup ≤
      (Y'.ratBessel.subgroupOf Y'.besselGroup).comap proj := by
    intro r hr
    refine ⟨?_, (proj r).property⟩
    change (proj r).val ∈ V'.Γ
    rw [he r]
    apply (V'.mem_move_Gamma (1, (k⁻¹).val)).mp
    rw [← hΓ']
    exact hr.1
  intro φ y
  let F (r : Y'.besselGroup) :=
    Y'.sourceFn D.besselForm φ.val r * star ((J y).val (r.val * (D.besselPoint, 1)))
  have hw := Y'.isEquivariant_sourceFn (odd_two_mul_add_one D.shape.ϱ) D.besselForm φ.val
  have hy := (J y).val.property.toIsAutomorphic.conj
  have hF : Continuous F := hw.continuous.mul (hy.continuous.comp (by fun_prop))
  have hInv : (Y'.ratBessel.subgroupOf Y'.besselGroup).FixesLeft F := by
    intro γ hγ r
    have hr : γ.val ∈ V'.Γ := hγ.1
    unfold F
    rw [hw.rat_mul γ hr, Subgroup.coe_mul, mul_assoc]
    exact congrArg (Y'.sourceFn D.besselForm φ.val r * ·) (hy.rat_mul γ.val hr _)
  have hz : R (D.sourceFormCoords φ) = J (D.poincare φ) := by
    have hscaled := LinearMap.congr_fun
      (D.conjPullback_comp_poincareScale_smul_poincare_eq lam h_star k V' hJ hx β' hβ').2.1 φ
    change J ((D.poincareScale : ℂ) • D.poincare φ) =
      (D.poincareScale : ℂ) • R (D.sourceFormCoords φ) at hscaled
    rw [map_smul] at hscaled
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr D.poincareScale_pos.ne') hscaled.symm
  calc
    _ = inner ℂ y (D.poincare φ) := (congrArg (inner ℂ (J y)) hz).trans (J.inner_map_map _ _)
    _ = ∫ r : (D.gradingY 0).besselGroup, (D.gradingY 0).sourceFn D.besselForm φ.val r *
        star (y.val (r.val * (D.besselPoint, 1))) ∂(D.gradingY 0).besselMeasure :=
      D.inner_poincareAt D.besselPoint D.besselForm φ y
    _ = ∫ r : (D.gradingY 0).besselGroup, F (proj r) ∂(D.gradingY 0).besselMeasure := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      have hW : Y'.sourceFn D.besselForm φ.val (proj r) = (D.gradingY 0).sourceFn D.besselForm φ.val r :=
        congrArg₂ (· * ·) (hχ r) (congrArg (algFormCoeff 1 D.besselForm φ.val) (hL r))
      have he' : (proj r).val = K⁻¹ * r.val * K := by
        simpa only [hK, inv_inv] using he r
      have h_eval : (J y).val ((proj r).val * (D.besselPoint, 1)) =
          y.val (r.val * (D.besselPoint, 1)) := by
        change y.val (K * ((proj r).val * (D.besselPoint, 1)) * K⁻¹) = _
        apply congrArg (fun a : New.G D.E (D.signsY 0) ↦ y.val a)
        rw [he']
        apply Prod.ext <;> simp [K, mul_assoc]
      exact (congrArg₂ (· * ·) hW (congrArg star h_eval)).symm
    _ = ratio • ∫ r : Y'.besselGroup, F r ∂Y'.besselMeasure :=
      (D.gradingY 0).integral_comp_eq_covolume_ratio_smul Y' proj hcont hsurj hrat F hF.measurable hInv
    _ = _ := by
      simp only [F, Grading.sourceFn_smul_left, mul_assoc, integral_const_mul]
      rfl

/-- The moved series on the selected sources is the unique representative of the physical
period on its transported grading. The physical covector includes the quotient covolume ratio. -/
theorem eq_movedPoincareMap_iff_physicalPeriod
    (Q : D.SourceForm →ₗ[ℂ] D.principalForms V') :
    let Y' := (D.gradingY 0).rescaleTo V' hJ lam h_star
    let c := (D.gradingY 0).besselMeasure.real Set.univ / Y'.besselMeasure.real Set.univ
    let R := D.movedPoincareMap lam h_star k V' hJ hx β' hβ'
    Q = R ∘ₗ D.sourceFormCoords.toLinearMap ↔
      ∀ (φ : D.SourceForm) (y : D.principalForms V'),
        inner ℂ y (Q φ) =
          ∫ r : Y'.besselGroup, Y'.sourceFn ((c : ℂ) • D.besselForm) φ.val r *
            star (y.val (r.val * (D.besselPoint, 1))) ∂Y'.besselMeasure := by
  intro Y' c R
  let hΓ := D.Γ_eq_move_of_stringIsometry_and_rightMove lam h_star k V' hJ hx
  let J := D.conjPullbackPrincipalEquiv V' k hΓ
  have hc : ((D.gradingY 0).genericConst : D.E) = lam.val * (Y'.genericConst : D.E) := by
    change _ = lam.val * (((D.gradingY 0).genericConst : D.E) / lam.val)
    field_simp
  have hval := D.movedPoincareMap_inner_at_selectedPair lam h_star k V' hJ hx β' hβ' Y' rfl hc
  constructor
  · rintro rfl φ y
    obtain ⟨z, rfl⟩ := J.surjective y
    exact hval φ z
  · intro hQ
    refine LinearMap.ext fun φ ↦ ext_inner_left ℂ fun y ↦ ?_
    obtain ⟨z, rfl⟩ := J.surjective y
    exact (hQ φ (J z)).trans (hval φ z).symm

/-- The Riesz representative of the physical quotient integral, built on the transported
grading with the selected archimedean point and the covolume-adjusted covector. -/
def physicalBesselRieszMap :
    EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ] D.principalForms V' :=
  let Y' := (D.gradingY 0).rescaleTo V' hJ lam h_star
  let c := (D.gradingY 0).besselMeasure.real Set.univ / Y'.besselMeasure.real Set.univ
  rieszMap (D.besselPeriodOn D.besselPoint ((c : ℂ) • D.besselForm) V' Y' 1) ∘ₗ
    D.sourceFormCoords.symm.toLinearMap

/-- On all class coordinates the Riesz map of the physical integral is the intrinsic
rescaled series, for every normalized cutoff on that filling. -/
theorem physicalBesselRieszMap_eq_movedPoincareMap :
    D.physicalBesselRieszMap lam h_star V' hJ = D.movedPoincareMap lam h_star k V' hJ hx β' hβ' := by
  let Y' := (D.gradingY 0).rescaleTo V' hJ lam h_star
  let c := (D.gradingY 0).besselMeasure.real Set.univ / Y'.besselMeasure.real Set.univ
  let B := D.besselPeriodOn D.besselPoint ((c : ℂ) • D.besselForm) V' Y' 1
  let R := D.movedPoincareMap lam h_star k V' hJ hx β' hβ'
  have heq : rieszMap B = R ∘ₗ D.sourceFormCoords.toLinearMap :=
    (D.eq_movedPoincareMap_iff_physicalPeriod lam h_star k V' hJ hx β' hβ' (rieszMap B)).2
      (fun φ y ↦ inner_rieszMap B φ y)
  refine LinearMap.ext fun z ↦ (LinearMap.congr_fun heq (D.sourceFormCoords.symm z)).trans ?_
  exact congrArg R (D.sourceFormCoords.apply_symm_apply z)

/-- The intrinsic series on the rescaled skew datum equals the sum with conjugated
class centres. The cutoff on the rescaled datum may be any cutoff with orbit sum one. -/
theorem movedPoincareMap_eq_markedPoincareMap :
    let hΓ := D.Γ_eq_move_of_stringIsometry_and_rightMove lam h_star k V' hJ hx
    D.movedPoincareMap lam h_star k V' hJ hx β' hβ' =
      D.filling_fits.markedPoincareMap k⁻¹ (Filling.Fits.reverse_frame_Gamma k hΓ) := by
  intro hΓ
  apply LinearMap.ext
  intro z
  have hz : D.movedPoincareMap lam h_star k V' hJ hx β' hβ' z =
      D.conjPullbackPrincipalEquiv V' k hΓ (D.filling_fits.poincareMap z) :=
    Subtype.ext (Subtype.ext (funext fun g ↦
      D.filling_fits.poincareMapOn_rescaleSkew_apply_eq lam h_star k V' hJ hx hΓ β' hβ' z g))
  exact hz.trans (LinearMap.congr_fun (D.filling_fits.poincareMap_conj_eq_marked k hΓ) z)

/-- Compute the normalized determinant columns from the rescaled-skew series before
returning to the original frame and applying the residue projector. -/
theorem normalizedPoincare_eq_movedSeries (a : ℂ) (s : D.chosenGL) :
    let hΓ := D.Γ_eq_move_of_stringIsometry_and_rightMove lam h_star k V' hJ hx
    let J := D.conjPullbackPrincipalEquiv V' k hΓ
    let R := D.movedPoincareMap lam h_star k V' hJ hx β' hβ'
    D.normalizedPoincare D.besselPoint (a • D.besselForm) s = D.localMultiplier •
      (D.goodProjTranslate s ∘ₗ J.symm.toLinearEquiv.toLinearMap ∘ₗ (a • R) ∘ₗ
        D.sourceFormCoords.toLinearMap ∘ₗ D.scaledInclusion D.besselPoint (a • D.besselForm)) := by
  intro hΓ J R
  let col (Q : EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ] D.principalForms V') :=
    D.localMultiplier • (D.goodProjTranslate s ∘ₗ J.symm.toLinearEquiv.toLinearMap ∘ₗ (a • Q) ∘ₗ
      D.sourceFormCoords.toLinearMap ∘ₗ D.scaledInclusion D.besselPoint (a • D.besselForm))
  exact (D.normalizedPoincare_eq_markedSeries V' k hΓ a s).trans
    (congrArg col (D.movedPoincareMap_eq_markedPoincareMap lam h_star k V' hJ hx β' hβ').symm)

/-- Return the Riesz representative of the moved Bessel integral to the original frame
before applying the residue projector. -/
def physicalFrameColumn (a : ℂ) (s : D.chosenGL) : D.ramifiedSourceForms →ₗ[ℂ] D.targetForms :=
  let hΓ := D.Γ_eq_move_of_stringIsometry_and_rightMove lam h_star k V' hJ hx
  let J := D.conjPullbackPrincipalEquiv V' k hΓ
  let Q := D.physicalBesselRieszMap lam h_star V' hJ
  D.localMultiplier • (D.goodProjTranslate s ∘ₗ J.symm.toLinearEquiv.toLinearMap ∘ₗ (a • Q) ∘ₗ
    D.sourceFormCoords.toLinearMap ∘ₗ D.scaledInclusion D.besselPoint (a • D.besselForm))

theorem physicalFrameColumn_eq_normalizedPoincare (a : ℂ) (s : D.chosenGL) :
    D.physicalFrameColumn lam h_star k V' hJ hx a s =
      D.normalizedPoincare D.besselPoint (a • D.besselForm) s := by
  let hΓ := D.Γ_eq_move_of_stringIsometry_and_rightMove lam h_star k V' hJ hx
  let J := D.conjPullbackPrincipalEquiv V' k hΓ
  let column (Q : EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ] D.principalForms V') :=
    D.localMultiplier • (D.goodProjTranslate s ∘ₗ J.symm.toLinearEquiv.toLinearMap ∘ₗ (a • Q) ∘ₗ
      D.sourceFormCoords.toLinearMap ∘ₗ D.scaledInclusion D.besselPoint (a • D.besselForm))
  have hcut := D.filling.tsum_classCutoff_rescaleSkew_eq_one lam h_star
  exact (congrArg column (D.physicalBesselRieszMap_eq_movedPoincareMap lam h_star k V' hJ hx D.filling.classCutoff hcut)).trans
    (D.normalizedPoincare_eq_movedSeries lam h_star k V' hJ hx D.filling.classCutoff hcut a s).symm

end

private lemma move_x_eq_stringDiag_one (k : stdLevel D.E D.RowIndex) :
    ((D.spaceY 0).move (1, k.val)).x =
      (Filling.stringDiag D.shape (1 : D.Eˣ)).map toAdele * (D.spaceY 0).x *
        (G.toUnitary ((1, k.val) : New.G D.E (D.signsY 0))).val := by
  have h := D.spaceY_zero_x_eq_stringDiag_one
  have h1 : (((1 : GInf D.E (D.signsY 0)), (1 : stdLevel D.E D.RowIndex).val) :
      New.G D.E (D.signsY 0)) = 1 := Prod.mk_one_one
  rw [h1, map_one, Subgroup.coe_one, mul_one] at h
  exact congrArg (· * (G.toUnitary ((1, k.val) : New.G D.E (D.signsY 0))).val) h

/-- The determinant column indexed by a residue matrix. Form the physical Bessel integral
on the frame of its integral lift, pull its Riesz representative back, and apply the
original residue projector and source inclusion. -/
def residueFrameColumn (a : ℂ) (s : D.chosenGL) : D.ramifiedSourceForms →ₗ[ℂ] D.targetForms :=
  let k := liftResidue (w := D.chosenPlace) s
  D.physicalFrameColumn 1 (by simp) k ((D.spaceY 0).move (1, k.val)) rfl
    (D.move_x_eq_stringDiag_one k) a s

/-- At every residue lift the physical quotient integral gives the normalized determinant
column, through its identification with the intrinsic rescaled-skew series. -/
theorem residueFrameColumn_eq_normalizedPoincare (a : ℂ) (s : D.chosenGL) :
    D.residueFrameColumn a s = D.normalizedPoincare D.besselPoint (a • D.besselForm) s := by
  let k := liftResidue (w := D.chosenPlace) s
  exact D.physicalFrameColumn_eq_normalizedPoincare 1 (by simp) k ((D.spaceY 0).move (1, k.val))
    rfl (D.move_x_eq_stringDiag_one k) a s

lemma normalizedPoincare_eq_columnFamily (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (s : D.chosenGL) :
    D.normalizedPoincare g f s = D.columnFamily g f (D.seesawConst g f : ℂ) D.localMultiplier s := by
  ext φ : 1
  simp [normalizedPoincare, columnFamily, projectedPoincare, scaledInclusion]
  rfl

/-- **Literal terminal column identity & range preservation via `New.column_identity_of_common_scalar`
(T4, `same-period-map-identification.md` eq. (15), `physical-column-gauge-covariance.md` §1 eqs. (1)–(4),
LIVE ON `Main.lean`):**
for ONE nonzero common seesaw scalar `H`, ONE fixed twist-indexed supported tensor family `Ψ`, and
ONE local multiplier `c_loc`, the column family `N_s = D.columnFamily g f H c_loc s` cancels `H`
entrywise before any reading while retaining `#D.chosenGL`, `c_loc`, and `Ψ ϑ`, and preserves every
translate range `(N_s).range = (D.goodProjTranslate s ∘ₗ D.poincareAt g f) '' D.ramifiedSourceForms`
whenever `c_loc ≠ 0`. -/
theorem columnFamily_terminal_identity_and_range
    (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    {H : ℂ} (hH : H ≠ 0) (c_loc : ℂ)
    {Ψ : D.Twist → (D.Translations →₀ ℂ)}
    (h_seesaw : ∀ (ϑ : D.Twist) (φ : D.ramifiedSourceForms),
      D.lowerChain ϑ.toTameChar (D.poincareAt g f φ) = H • compositeLift ϑ.toTameChar (Ψ ϑ) φ) :
    (∀ (ϑ : D.MFoldTwist) (s : D.chosenGL) (φ : D.ramifiedSourceForms),
      ((D.Θ ϑ (D.columnFamily g f H c_loc s φ)).val :
        AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m)) =
        c_loc • ((Nat.card D.chosenGL : ℂ) •
          ∑ᶠ t : D.chosenGL, D.e₀.coeff t •
            algFormRep D.columnsY (D.lastEntry D.m) (firstBlockLift ϑ.toTameChar t)
              (algFormRep D.columnsY (D.lastEntry D.m) (firstBlockLift ϑ.toTameChar s)
                (compositeLift ϑ.toTameChar (Ψ ϑ.toTwist) φ)))) ∧
    (c_loc ≠ 0 → ∀ s : D.chosenGL,
      (D.columnFamily g f H c_loc s).range =
        D.ramifiedSourceForms.map (D.goodProjTranslate s ∘ₗ D.poincareAt g f)) := by
  let : Fintype D.chosenGL := Fintype.ofFinite D.chosenGL
  let P_map : D.ramifiedSourceForms →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
    D.poincareAt g f ∘ₗ D.ramifiedSourceForms.subtype
  let Q : D.Twist → D.ramifiedSourceForms →ₗ[ℂ]
      AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
    fun ϑ ↦ H⁻¹ • (D.lowerChain ϑ.toTameChar ∘ₗ P_map)
  have hQ_apply (ϑ : D.Twist) (φ : D.ramifiedSourceForms) :
      Q ϑ φ = compositeLift ϑ.toTameChar (Ψ ϑ) φ := by
    simp only [Q, P_map, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      h_seesaw ϑ φ, inv_smul_smul₀ hH]
  let ρ : D.chosenGL →
      D.principalForms (D.spaceY 0) →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
    fun s ↦ D.principalRep (D.spaceY 0) s
  let R : D.Twist → D.chosenGL →
      AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) →ₗ[ℂ]
        AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
    fun ϑ s ↦ algFormRep D.columnsY (D.lastEntry D.m) (firstBlockLift ϑ.toTameChar s)
  let e_proj : D.principalForms (D.spaceY 0) →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
    (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀
  let e_end : D.Twist →
      AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) →ₗ[ℂ]
        AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
    fun ϑ ↦ ∑ t : D.chosenGL, D.e₀.coeff t • R ϑ t
  have h_eq_ρ (ϑ : D.Twist) (s : D.chosenGL) :
      D.lowerChain ϑ.toTameChar ∘ₗ ρ s = R ϑ s ∘ₗ D.lowerChain ϑ.toTameChar := by
    ext y x a
    exact congrFun (congrArg (fun F ↦ F.val x) (D.lowerChain_principalRep ϑ.toTameChar s y)) a
  have h_eq_e (ϑ : D.Twist) :
      D.lowerChain ϑ.toTameChar ∘ₗ e_proj = e_end ϑ ∘ₗ D.lowerChain ϑ.toTameChar := by
    ext y x a
    have h_op : D.lowerChain ϑ.toTameChar (e_proj y) = e_end ϑ (D.lowerChain ϑ.toTameChar y) := by
      simp only [e_proj, e_end, asAlgebraHom_eq_sum, LinearMap.sum_apply, LinearMap.smul_apply,
        map_sum, map_smul, D.lowerChain_principalRep, R]
    exact congrFun (congrArg (fun F ↦ F.val x) h_op) a
  have h_common (ϑ : D.Twist) : D.lowerChain ϑ.toTameChar ∘ₗ P_map = H • Q ϑ := by
    ext φ x a
    have h_op : D.lowerChain ϑ.toTameChar (P_map φ) = H • Q ϑ φ := by
      rw [hQ_apply, ← h_seesaw ϑ φ]
      rfl
    exact congrFun (congrArg (fun F ↦ F.val x) h_op) a
  obtain ⟨h_col, h_rng⟩ := New.column_identity_of_common_scalar
    (T_lift := fun ϑ : D.Twist ↦ D.lowerChain ϑ.toTameChar)
    (P_map := P_map) (Q := Q) (A_glue := Q) (ρ := ρ) (R := R) (e_proj := e_proj) (e_end := e_end)
    h_eq_e h_eq_ρ hH h_common (fun _ ↦ (one_smul ℂ _).symm) c_loc
  have h_gp_val (s : D.chosenGL) (z : D.principalForms (D.spaceY 0)) :
      (D.goodProjTranslate s z).val = (Nat.card D.chosenGL : ℂ) • e_proj (ρ s z) := rfl
  have h_coe_col (s : D.chosenGL) :
      D.targetForms.subtype ∘ₗ D.columnFamily g f H c_loc s =
        c_loc • ((Fintype.card D.chosenGL : ℂ) • (e_proj ∘ₗ ρ s ∘ₗ ((1 / H) • P_map))) := by
    ext φ : 1
    change (c_loc • D.goodProjTranslate s (D.poincareAt g f (H⁻¹ • (φ : D.SourceForm)))).val = _
    rw [Submodule.coe_smul, h_gp_val, map_smul, map_smul, map_smul, Nat.card_eq_fintype_card]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, one_div, P_map, Submodule.coe_subtype,
      map_smul]
  refine ⟨fun ϑ s φ ↦ ?_, fun hc s ↦ ?_⟩
  · have h_ev := LinearMap.congr_fun (h_col ϑ.toTwist s) φ
    have h_lhs : ((D.Θ ϑ (D.columnFamily g f H c_loc s φ)).val :
        AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m)) =
        D.lowerChain ϑ.toTameChar ((D.targetForms.subtype ∘ₗ D.columnFamily g f H c_loc s) φ) := rfl
    rw [h_lhs, h_coe_col s]
    have h_lhs' :
        D.lowerChain ϑ.toTameChar
            ((c_loc • ((Fintype.card D.chosenGL : ℂ) • (e_proj ∘ₗ ρ s ∘ₗ ((1 / H) • P_map)))) φ) =
          (D.lowerChain ϑ.toTameChar ∘ₗ
            (c_loc • ((Fintype.card D.chosenGL : ℂ) • (e_proj ∘ₗ ρ s ∘ₗ ((1 / H) • P_map))))) φ := rfl
    rw [h_lhs', h_ev]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, e_end, LinearMap.sum_apply, hQ_apply,
      Nat.card_eq_fintype_card, R]
    rw [finsum_eq_sum_of_fintype]
  · have h_sub := h_rng hc one_ne_zero Fintype.card_ne_zero s
    rw [← h_coe_col s, LinearMap.range_comp] at h_sub
    have h_card : (Nat.card D.chosenGL : ℂ) ≠ 0 := by
      rw [Nat.card_eq_fintype_card]
      exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h_rhs_sub :
        (D.ramifiedSourceForms.map (D.goodProjTranslate s ∘ₗ D.poincareAt g f)).map
          D.targetForms.subtype =
          LinearMap.range (e_proj ∘ₗ ρ s ∘ₗ P_map) := by
      ext v
      simp only [LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
        refine ⟨(Nat.card D.chosenGL : ℂ) • ⟨φ, hφ⟩, ?_⟩
        change e_proj (ρ s (D.poincareAt g f ((Nat.card D.chosenGL : ℂ) • φ))) =
          (D.goodProjTranslate s (D.poincareAt g f φ)).val
        rw [h_gp_val, map_smul, map_smul, map_smul]
      · rintro ⟨φ, rfl⟩
        refine ⟨D.goodProjTranslate s (D.poincareAt g f ((Nat.card D.chosenGL : ℂ)⁻¹ • φ.val)),
          ⟨(Nat.card D.chosenGL : ℂ)⁻¹ • φ.val, D.ramifiedSourceForms.smul_mem _ φ.2, rfl⟩, ?_⟩
        change (D.goodProjTranslate s (D.poincareAt g f ((Nat.card D.chosenGL : ℂ)⁻¹ • φ.val))).val = _
        rw [h_gp_val, map_smul, map_smul, map_smul, smul_smul, mul_inv_cancel₀ h_card, one_smul]
        rfl
    exact Submodule.map_injective_of_injective D.targetForms.injective_subtype
      (h_sub.trans h_rhs_sub.symm)

/-- The map `normalizedPoincare g f s` is the translate by `s` of `𝔭 = normalizedPoincare g f 1`,
in the representation `D.principalRep` of the finite group `Ḡ = D.chosenGL` on the forms on
`Y₀`. -/
lemma coe_normalizedPoincare (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (s : D.chosenGL)
    (φ : D.ramifiedSourceForms) :
    (D.normalizedPoincare g f s φ : D.principalForms (D.spaceY 0)) =
      D.principalRep (D.spaceY 0) s (D.normalizedPoincare g f 1 φ) := by
  have h_comm : Commute (D.principalRep (D.spaceY 0) s)
      ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀) := by
    simpa using (D.isCentralProj_e₀.2.commute (.of ℂ D.chosenGL s)).map
      (D.principalRep (D.spaceY 0)).asAlgebraHom
  have h_translate (z : D.principalForms (D.spaceY 0)) :
      (D.goodProjTranslate s z : D.principalForms (D.spaceY 0)) =
        D.principalRep (D.spaceY 0) s (D.goodProjTranslate 1 z) := by
    -- Both sides are `#Ḡ` times the two sides of `h_comm` at `z`.
    simpa using congrArg ((Nat.card D.chosenGL : ℂ) • ·) (LinearMap.congr_fun h_comm.eq z).symm
  simp only [normalizedPoincare, LinearMap.smul_apply, Submodule.coe_smul, map_smul]
  exact congrArg _ (h_translate (D.poincareAt g f (D.scaledInclusion g f φ)))

/-- The ramified source forms that are integral at every `ι`, where `ι` runs over the pairs of a
prime `l` and an `l`-adic place of `ℂ` (`PrimePadicIso`). -/
def integralRamified : Set D.ramifiedSourceForms :=
  {φ : D.ramifiedSourceForms |
    ∀ ι : PrimePadicIso, letI := ι.place; (φ : D.SourceForm) ∈ D.integralSourceForms}

/-- The seesaw identity for `z = c_ss⁻¹ (D.poincareAt g f φ)` on the ONE fixed supported tensor
family `D.seesawTensor g f` (`New.Data.seesaw_identity_explicit`, unconditional without
`ERH.Target6_unfolding`). -/
lemma exists_lowerChain_poincare_eq (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (ϑ : D.Twist) :
    ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧ ∀ φ : D.ramifiedSourceForms,
      D.lowerChain ϑ.toTameChar (D.poincareAt g f (D.scaledInclusion g f φ)) =
        compositeLift ϑ.toTameChar Ψ φ :=
  ⟨D.seesawTensor g f ϑ, D.isChainDatum_seesawTensor g f ϑ, fun φ ↦ by
    simp [scaledInclusion, D.lowerChain_poincareAt_eq_seesawConst_smul g f ϑ φ]⟩

private lemma normSqAt_le_of_terminal_identity {c_loc : ℂ} {s : D.chosenGL} {σ : ℂ ≃+* ℂ} {B : ℝ}
    (y : (D.levelPlaces TameChar.one).LevelForm (lastResidueLevel TameChar.one)
      (lastLevelChar TameChar.one) D.columnsY (D.lastEntry D.m))
    (G : AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m))
    (h_id : (y.val : AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m)) =
      c_loc • ((Nat.card D.chosenGL : ℂ) •
        ∑ᶠ t : D.chosenGL, D.e₀.coeff t •
          algFormRep D.columnsY (D.lastEntry D.m) (firstBlockLift TameChar.one t)
            (algFormRep D.columnsY (D.lastEntry D.m) (firstBlockLift TameChar.one s) G)))
    (hB : ∀ x : Gf D.E (D.Y D.m), weylNormSq (σ ∘ G.val x) ≤ exp B) :
    y.normSqAt σ ≤ ‖σ c_loc‖ ^ 2 * exp (D.x ^ 99 + B) := by
  let : Fintype D.chosenGL := Fintype.ofFinite D.chosenGL
  have h_coeff (t : D.chosenGL) : ‖σ (D.e₀.coeff t)‖ ≤ 1 := by
    simpa using (D.isCentralProj_e₀.map σ).norm_coeff_le_one t
  have h_value (x : Gf D.E (D.Y D.m)) :
      √(weylNormSq (σ ∘ y x)) ≤
        ‖σ c_loc‖ * (Nat.card D.chosenGL * (Nat.card D.chosenGL * √(exp B))) := by
    have h_val : y x =
        c_loc • ∑ t : D.chosenGL, (Nat.card D.chosenGL * D.e₀.coeff t) •
          G.val (x * (firstBlockLift TameChar.one t).1 * (firstBlockLift TameChar.one s).1) := by
      have hx := congrFun (congrArg Subtype.val h_id) x
      change y.val.val x = _
      rw [hx, finsum_eq_sum_of_fintype]
      simp only [Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply,
        Finset.smul_sum, smoothFormRep_apply_apply_coe, rightRegular_apply_apply, mul_smul]
    rw [h_val, weylNormSq_comp_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    let v (t : D.chosenGL) : WeylIndex (D.Y D.m) D.columnsY → ℂ :=
      G.val (x * (firstBlockLift TameChar.one t).1 * (firstBlockLift TameChar.one s).1)
    have h_term (t : D.chosenGL) :
        √(weylNormSq (σ ∘ ((Nat.card D.chosenGL * D.e₀.coeff t) • v t))) ≤
          Nat.card D.chosenGL * √(exp B) := by
      calc _ = Nat.card D.chosenGL * ‖σ (D.e₀.coeff t)‖ * √(weylNormSq (σ ∘ v t)) := by
            simp [-Fintype.card_pi, sqrt_sq_eq_abs]
        _ ≤ Nat.card D.chosenGL * √(exp B) := by grw [hB, h_coeff, mul_one]
    grw [sqrt_weylNormSq_sum_le, sum_le_sum fun t _ ↦ h_term t]
    simp [← Nat.card_eq_fintype_card]
  have h_mem (i) : D.piM * D.piN ∈ ((D.levelPlaces TameChar.one).placeAt i).asIdeal := by
    obtain ⟨i, v, h_above, hv⟩ | ⟨v, hv⟩ := i
    exacts [Ideal.mul_mem_right _ _ h_above, nomatch hv]
  have h_card_std : (Nat.card (StdClasses (levelOf
      (D.levelPlaces TameChar.one).placeAt (lastResidueLevel TameChar.one))) : ℝ) ≤ exp (D.x ^ 30) :=
    D.card_stdClasses_le_exp (principalLevel_le_levelOf h_mem) (D.card_Y_le le_rfl)
  have h_card_le : exp (D.x ^ 30) * (Nat.card D.chosenGL : ℝ) ^ 4 ≤ exp (D.x ^ 99) := by
    grw [Nat.le_of_dvd Fin.pos' (D.card_GL_dvd_chosenGroupOrder D.nat_le_of_hasLogBound),
      le_exp_log D.chosenGroupOrder]
    exact D.le_of_hasLogBound D.lt_of_hasLogBound
  have h_norm : y.normSqAt σ ≤
      exp (D.x ^ 30) *
        (‖σ c_loc‖ * (Nat.card D.chosenGL * (Nat.card D.chosenGL * √(exp B)))) ^ 2 := by
    rw [normSqAt]
    exact (classSum_le_card_mul_sq h_value).trans
      (mul_le_mul_of_nonneg_right h_card_std (sq_nonneg _))
  calc y.normSqAt σ
      ≤ exp (D.x ^ 30) *
          (‖σ c_loc‖ * (Nat.card D.chosenGL * (Nat.card D.chosenGL * √(exp B)))) ^ 2 := h_norm
    _ = ‖σ c_loc‖ ^ 2 * ((exp (D.x ^ 30) * (Nat.card D.chosenGL : ℝ) ^ 4) * exp B) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (exp_nonneg B)]
        ring
    _ ≤ ‖σ c_loc‖ ^ 2 * (exp (D.x ^ 99) * exp B) := by gcongr
    _ = ‖σ c_loc‖ ^ 2 * exp (D.x ^ 99 + B) := by rw [exp_add]

private lemma mem_integralForms_of_terminal_identity {l : ℕ} [Fact l.Prime]
    (j : PadicPlace l) {ϑ : D.TameChar} {c_loc : ℂ} {s : D.chosenGL}
    (y : (D.levelPlaces ϑ).LevelForm (lastResidueLevel ϑ) (lastLevelChar ϑ)
      D.columnsY (D.lastEntry D.m))
    (G : AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m))
    (h_id : (y.val : AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m)) =
      c_loc • ((Nat.card D.chosenGL : ℂ) •
        ∑ᶠ t : D.chosenGL, D.e₀.coeff t •
          algFormRep D.columnsY (D.lastEntry D.m) (firstBlockLift ϑ t)
            (algFormRep D.columnsY (D.lastEntry D.m) (firstBlockLift ϑ s) G)))
    (hG : letI := j; GaugeLe 1 1 (c_loc • G)) :
    y ∈ integralForms j := by
  let : Fintype D.chosenGL := Fintype.ofFinite D.chosenGL
  let : PadicPlace l := j
  intro x
  have h_val : y x =
      ∑ t : D.chosenGL, (Nat.card D.chosenGL * D.e₀.coeff t) •
        (c_loc • G).val (x * (firstBlockLift ϑ t).1 * (firstBlockLift ϑ s).1) := by
    have hx := congrFun (congrArg Subtype.val h_id) x
    change y.val.val x = _
    rw [hx, finsum_eq_sum_of_fintype]
    simp only [Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply,
      Finset.smul_sum, smoothFormRep_apply_apply_coe, rightRegular_apply_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_smul, ← smul_comm c_loc, ← smul_comm c_loc]
  rw [h_val]
  refine weylGauge_sum_le _ zero_le_one fun t _ ↦ ?_
  have h_int : IsIntegral ℤ (Nat.card D.chosenGL * D.e₀.coeff t) :=
    D.isCentralProj_e₀.isIntegral_card_mul_coeff _
  rw [weylGauge_smul,
    ← weylGauge_mul_of_mem_integralAbove (hk := stdLevel_le_localLevel (firstBlockLift ϑ t).2),
    ← weylGauge_mul_of_mem_integralAbove (hk := stdLevel_le_localLevel (firstBlockLift ϑ s).2)]
  have h_g := hG (x * (firstBlockLift ϑ t).1 * (firstBlockLift ϑ s).1)
  rw [mul_one] at h_g
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_isIntegral _ h_int)).trans h_g

/-- **Estimate 1 (Conjugate-height / archimedean norm transfer directly via
`columnFamily_terminal_identity_and_range` / `New.column_identity_of_common_scalar`):**
from the common-scalar seesaw identity `h_seesaw` (cancelling `H` before any reading) and a
pointwise bound `weylNormSq (σ ∘ (compositeLift .one (Ψ 1) φ).val x) ≤ exp B`, the terminal lift
`D.Θ 1 (D.columnFamily g f H c_loc s φ)` satisfies
`(D.Θ 1 (D.columnFamily g f H c_loc s φ)).normSqAt σ ≤ ‖σ c_loc‖ ^ 2 * exp (D.x ^ 99 + B)`. -/
lemma columnFamily_normSqAt_le_of_compositeLift
    (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    {H : ℂ} (hH : H ≠ 0) (c_loc : ℂ) {Ψ : D.Twist → (D.Translations →₀ ℂ)}
    (h_seesaw : ∀ (ϑ : D.Twist) (φ : D.ramifiedSourceForms),
      D.lowerChain ϑ.toTameChar (D.poincareAt g f φ) = H • compositeLift ϑ.toTameChar (Ψ ϑ) φ)
    (s : D.chosenGL) {φ : D.ramifiedSourceForms} {σ : ℂ ≃+* ℂ} {B : ℝ}
    (hB : ∀ x : Gf D.E (D.Y D.m), weylNormSq (σ ∘ (compositeLift .one (Ψ 1) φ).val x) ≤ exp B) :
    (D.Θ 1 (D.columnFamily g f H c_loc s φ)).normSqAt σ ≤
      ‖σ c_loc‖ ^ 2 * exp (D.x ^ 99 + B) :=
  D.normSqAt_le_of_terminal_identity
    (D.Θ 1 (D.columnFamily g f H c_loc s φ))
    (compositeLift .one (Ψ 1) φ)
    ((D.columnFamily_terminal_identity_and_range g f hH c_loc h_seesaw).1 1 s φ)
    hB

/-- **Estimate 2 (Finite-index integrality transfer directly via
`columnFamily_terminal_identity_and_range` / `New.column_identity_of_common_scalar`):**
from the all-twist seesaw identity `h_seesaw` (cancelling `H` before any reading) and integrality
`GaugeLe 1 1 (c_loc • compositeLift ϑ (Ψ ϑ) φ)` for every allowed twist `ϑ`, every translate
`D.columnFamily g f H c_loc s φ` lies in `D.targetLattice.integralVectors ι`. -/
lemma columnFamily_mem_integralVectors_of_compositeLift
    (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    {H : ℂ} (hH : H ≠ 0) (c_loc : ℂ) {Ψ : D.Twist → (D.Translations →₀ ℂ)}
    (h_seesaw : ∀ (ϑ : D.Twist) (φ : D.ramifiedSourceForms),
      D.lowerChain ϑ.toTameChar (D.poincareAt g f φ) = H • compositeLift ϑ.toTameChar (Ψ ϑ) φ)
    {ι : PrimePadicIso} (s : D.chosenGL) {φ : D.ramifiedSourceForms}
    (hφ : ∀ ϑ : D.MFoldTwist, Nat.Coprime ι.prime ϑ.normQ →
      letI := ι.place
      GaugeLe 1 1 (c_loc • compositeLift ϑ.toTameChar (Ψ ϑ.toTwist) φ)) :
    D.columnFamily g f H c_loc s φ ∈ D.targetLattice.integralVectors ι :=
  mem_integralVectors_targetLattice.2 fun ϑ hϑ ↦
    D.mem_integralForms_of_terminal_identity ι.place
      (D.Θ ϑ (D.columnFamily g f H c_loc s φ))
      (compositeLift ϑ.toTameChar (Ψ ϑ.toTwist) φ)
      ((D.columnFamily_terminal_identity_and_range g f hH c_loc h_seesaw).1 ϑ s φ)
      (hφ ϑ hϑ)

/-- The map `D.normalizedPoincare g f s` is `c_B` times `D.projectedPoincare g f s`.
The nonzero scalar multiplies the squared norm `‖Θ₁ ·‖_σ²` by `exp (2 log ‖σ c_B‖)`,
for every automorphism `σ` of `ℂ`. -/
lemma normSqAt_normalizedPoincare (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (s : D.chosenGL)
    (φ : D.ramifiedSourceForms) (σ : ℂ ≃+* ℂ) :
    (D.Θ 1 (D.normalizedPoincare g f s φ)).normSqAt σ =
      exp (2 * log ‖σ ((realPlaceGaloisClosureC P.F).embedding D.invGainFactor)‖) *
        (D.Θ 1 (D.projectedPoincare g f s φ)).normSqAt σ := by
  have h_pos : 0 < ‖σ ((realPlaceGaloisClosureC P.F).embedding D.invGainFactor)‖ :=
    norm_pos_iff.2 (by simp [D.invGainFactor_ne_zero])
  have h_norm :
      ‖σ D.localMultiplier‖ ^ 2 =
        exp (2 * log ‖σ ((realPlaceGaloisClosureC P.F).embedding D.invGainFactor)‖) := by
    rw [localMultiplier, two_mul, exp_add, exp_log h_pos, sq]
  simp only [normalizedPoincare, LinearMap.smul_apply, map_smul, normSqAt, mul_classSum, ← h_norm]
  exact congrArg _ (funext fun x ↦ weylNormSq_comp_smul _ σ _)

/-! ### Theorem A (unconditional over every totally real `kBase`, zero `ERH.Target6_unfolding`) -/

/-- Archimedean / conjugate-height span bound (mean-over-embeddings form,
`archimedean-weighted-kernel.md` §§1–6) directly on the single local multiplier
`D.localMultiplier` and trivial-twist supported tensor `D.seesawTensor g f 1`, shared by
`span_short_integralRamified_eq_top` and `MainInequality.star_inequality_of_regularFamily`. -/
lemma span_archimedean_seesawTensor_eq_top (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasConjugateDatum P D.towerExp D.sourceProfile)
    (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (a : (F →ₐ[ℚ] ℂ) → ℝ),
      avgOverComplexEmbs F a ≤
        D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4 ∧
      span ℂ {φ ∈ D.integralRamified | ∀ σ : ℂ ≃+* ℂ, ∃ B : ℝ,
        (∀ x : Gf D.E (D.Y D.m),
          weylNormSq (σ ∘ (compositeLift .one (D.seesawTensor g f 1) φ).val x) ≤ exp B) ∧
        ‖σ D.localMultiplier‖ ^ 2 * exp (D.x ^ 99 + B) ≤
          exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)} = ⊤ := by
  obtain ⟨F, hF, μ_emb, M_emb, hμ_avg, hM_avg, h_at⟩ := h_conj
  let a (emb : F →ₐ[ℚ] ℂ) : ℝ :=
    D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4 +
      D.chainTotalDev μ_emb M_emb emb
  refine ⟨F, hF, a, ?_, ?_⟩
  · have h_avg : avgOverComplexEmbs F a =
        (D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4) +
          avgOverComplexEmbs F (D.chainTotalDev μ_emb M_emb) := by
      change avgOverComplexEmbs F
        ((fun _ ↦ D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4) +
          D.chainTotalDev μ_emb M_emb) = _
      rw [avgOverComplexEmbs_add, avgOverComplexEmbs_const]
    linarith [D.avgOverComplexEmbs_chainTotalDev_le_zero hμ_avg hM_avg]
  refine eq_top_mono (span_mono ?_) D.span_isShort_ramifiedSourceForms_eq_top
  rintro φ ⟨h_integral, h_size⟩
  refine ⟨fun ι ↦ ?_, fun σ ↦ ?_⟩
  · let : PadicPlace ι.1 := ι.place
    exact ⟨φ.val.prop, h_integral ι.1⟩
  set β : ℝ := D.mainAmount - D.m * D.totalRemainder +
    2 * ∑ l ∈ D.smallNonsplitPrimes, D.avgGain l * log l + D.errorUnit with β_def
  let dev : ℝ := D.chainTotalDev μ_emb M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom
  refine ⟨D.errorUnit + β + dev,
    fun x ↦ weylNormSq_compositeLift_le h_vac h_at (D.isChainDatum_seesawTensor g f 1) (h_size σ) x,
    ?_⟩
  have h_gain_le :
      gainScalarConst (NumberField.maximalRealSubfield (galoisClosureC P.F)) ≤
        2 * P.constantBound ^ 2 := by
    have h_discr_ne : (NumberField.discr kBase).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero kBase)
    have hc_ne : (NumberField.discr kBase).natAbs * P.d ≠ 0 :=
      mul_ne_zero h_discr_ne P.d_prime.ne_zero
    have h_diff_k : ((NumberField.discr kBase).natAbs : NumberField.RingOfIntegers kBase) ∈
        differentIdeal ℤ (NumberField.RingOfIntegers kBase) := by
      rw [← NumberField.absNorm_differentIdeal kBase (NumberField.RingOfIntegers kBase)]
      exact Ideal.absNorm_mem _
    have h_d_mem_F : (P.d : NumberField.RingOfIntegers P.F) ∈
        differentIdeal (NumberField.RingOfIntegers kBase) (NumberField.RingOfIntegers P.F) := by
      rw [P.differentIdeal_F_eq_span_rFInt, Ideal.mem_span_singleton]
      have hd_mem_k : (P.d : NumberField.RingOfIntegers kBase) ∈ Ideal.span {P.δ} := by
        simpa [Parameters.d] using Ideal.absNorm_mem (Ideal.span {P.δ})
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.1 hd_mem_k
      have hrF_sq : P.rFInt ^ 2 = -algebraMap (NumberField.RingOfIntegers kBase)
          (NumberField.RingOfIntegers P.F) P.δ := by
        apply Subtype.ext
        have hcoe : (P.rFInt : P.F) = P.rF := P.coe_rFInt
        change (P.rFInt : P.F) ^ 2 = -algebraMap kBase P.F (P.δ : kBase)
        rw [hcoe, P.rF_sq]
      refine ⟨-P.rFInt * algebraMap (NumberField.RingOfIntegers kBase)
          (NumberField.RingOfIntegers P.F) u, ?_⟩
      have hmap := congrArg (algebraMap (NumberField.RingOfIntegers kBase)
          (NumberField.RingOfIntegers P.F)) hu
      simp only [map_natCast, map_mul] at hmap
      rw [hmap]
      linear_combination (algebraMap (NumberField.RingOfIntegers kBase)
          (NumberField.RingOfIntegers P.F) u) * hrF_sq
    have h_diff_F : (((NumberField.discr kBase).natAbs * P.d : ℕ) : NumberField.RingOfIntegers P.F) ∈
        differentIdeal ℤ (NumberField.RingOfIntegers P.F) := by
      rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (NumberField.RingOfIntegers kBase)
        (NumberField.RingOfIntegers P.F), mul_comm, Nat.cast_mul]
      refine Ideal.mul_mem_mul ?_ h_d_mem_F
      simpa using Ideal.mem_map_of_mem
        (algebraMap (NumberField.RingOfIntegers kBase) (NumberField.RingOfIntegers P.F)) h_diff_k
    have h_bound := gainScalarConst_maximalRealSubfield_galoisClosureC_le hc_ne h_diff_F
    have h_fin : Module.finrank ℚ P.F = 2 * Module.finrank ℚ kBase := by
      rw [← Module.finrank_mul_finrank ℚ kBase P.F, P.finrank_k_F, mul_comm]
    have h_cb := Data.le_constantBound (P := P)
    have h_n_le : (Module.finrank ℚ kBase : ℝ) ≤ P.constantBound := h_cb.2.2.2.2.1
    have h_discr_le : ((NumberField.discr kBase).natAbs : ℝ) ≤ P.constantBound := h_cb.2.2.2.2.2.1
    have h_d_le : (P.d : ℝ) ≤ P.constantBound := h_cb.2.2.1
    have h_log_le : Real.log (((NumberField.discr kBase).natAbs * P.d : ℕ) : ℝ) ≤
        2 * P.constantBound := by
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 h_discr_ne) (Nat.cast_ne_zero.2 P.d_prime.ne_zero)]
      linarith [Real.log_le_self ((NumberField.discr kBase).natAbs.cast_nonneg (α := ℝ)),
        Real.log_le_self (P.d.cast_nonneg (α := ℝ))]
    calc gainScalarConst (NumberField.maximalRealSubfield (galoisClosureC P.F))
        ≤ (Module.finrank ℚ P.F : ℝ) / 2 *
            Real.log (((NumberField.discr kBase).natAbs * P.d : ℕ) : ℝ) := h_bound
      _ = (Module.finrank ℚ kBase : ℝ) *
            Real.log (((NumberField.discr kBase).natAbs * P.d : ℕ) : ℝ) := by
          rw [h_fin]; push_cast; ring
      _ ≤ P.constantBound * (2 * P.constantBound) := by
          refine mul_le_mul h_n_le h_log_le ?_ (by linarith)
          exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc_ne)
      _ = 2 * P.constantBound ^ 2 := by ring
  have h_error0 : D.x ^ 99 + 4 * D.errorUnit + 2 * D.b + 4 * P.constantBound ^ 2 + 1 ≤
      D.f * D.a * D.logB ^ 4 := D.le_of_hasLogBound
  have h_error : D.x ^ 99 + 4 * D.errorUnit + 2 * D.b +
      2 * gainScalarConst (NumberField.maximalRealSubfield (galoisClosureC P.F)) + 1 ≤
      D.f * D.a * D.logB ^ 4 := by linarith
  have h_pos : 0 < ‖σ ((realPlaceGaloisClosureC P.F).embedding D.invGainFactor)‖ :=
    norm_pos_iff.2 (by simp [D.invGainFactor_ne_zero])
  have h_norm :
      ‖σ D.localMultiplier‖ ^ 2 =
        exp (2 * log ‖σ ((realPlaceGaloisClosureC P.F).embedding D.invGainFactor)‖) := by
    rw [localMultiplier, two_mul, exp_add, exp_log h_pos, sq]
  rw [h_norm]
  grw [← exp_add, exp_le_exp, β_def]
  dsimp only [a, dev]
  linarith [D.log_norm_invGainFactor_le σ]

/-- **Theorem A (a) (unconditional, without `ERH.Target6_unfolding`, mean-over-embeddings form
`archimedean-weighted-kernel.md` §§1–6):** for any archimedean point `g` and linear form `f`,
there exist a number field `F ⊆ ℂ` and an all-extension profile `a : (F →ₐ[ℚ] ℂ) → ℝ` with
`avgOverComplexEmbs F a ≤ D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4` such that
the source is spanned by integral forms `φ` satisfying
`‖Θ₁ s 𝔭 φ‖_σ² ≤ exp (a (σ|_F))` for all `s` and `σ`. -/
theorem span_short_integralRamified_eq_top (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasConjugateDatum P D.towerExp D.sourceProfile) (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (a : (F →ₐ[ℚ] ℂ) → ℝ),
      avgOverComplexEmbs F a ≤
        D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4 ∧
      span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
        (D.Θ 1 (D.normalizedPoincare g f s φ)).normSqAt σ ≤
          exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)} = ⊤ := by
  obtain ⟨F, hF, a, ha_mean, h_span⟩ := D.span_archimedean_seesawTensor_eq_top h_vac h_conj g f
  refine ⟨F, hF, a, ha_mean, eq_top_mono (span_mono ?_) h_span⟩
  rintro φ ⟨h_int, h_arch⟩
  refine ⟨h_int, fun s σ ↦ ?_⟩
  obtain ⟨B, hB, h_le⟩ := h_arch σ
  rw [D.normalizedPoincare_eq_columnFamily g f s]
  exact (D.columnFamily_normSqAt_le_of_compositeLift g f (D.seesawConst g f).ne_zero
    D.localMultiplier (D.lowerChain_poincareAt_eq_seesawConst_smul g f) s hB).trans h_le

/-- The ramified source forms `D.ramifiedSourceForms` have at least half the dimension over `ℂ` of
all source forms `D.SourceForm`: `finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.ramifiedSourceForms`. -/
lemma finrank_sourceForm_le_two_mul :
    finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.ramifiedSourceForms := by
  have h_small : D.f / (D.N - 1 : ℝ) ≤ 2⁻¹ := D.f_div_N_sub_one_le.trans D.le_of_hasLogBound
  have h_half : (1 - 2⁻¹ : ℝ) * finrank ℂ D.SourceForm ≤ finrank ℂ D.ramifiedSourceForms := by
    grw [← h_small, D.le_finrank_ramifiedSourceForms]
  rify
  linarith

/-- Local clearing integrality directly on `D.localMultiplier • compositeLift ϑ Ψ φ`
(for `Ψ` any chain datum of `ϑ`). -/
lemma gaugeLe_one_localMultiplier_compositeLift {ι : PrimePadicIso}
    {ϑ : D.MFoldTwist} {Ψ : D.Translations →₀ ℂ} {φ : D.ramifiedSourceForms}
    (hφ : letI := ι.place
      GaugeLe 1 (((ι.1 : ℕ) : ℝ) ^ (D.divisibilityError ι.1 -
          D.gainAtReading ι.1 (primeBelow (realPlaceGaloisClosureC P.F) (p := ι.1))))
        (compositeLift ϑ.toTameChar Ψ φ)) :
    letI := ι.place
    GaugeLe 1 1 (D.localMultiplier • compositeLift ϑ.toTameChar Ψ φ) := by
  let : PadicPlace ι.1 := ι.place
  have h_gauge : GaugeLe 1 1
      (((ι.1 : ℕ) : ℂ) ^ (-D.gainExponent ι.1) • compositeLift ϑ.toTameChar Ψ φ) :=
    hφ.zpow_neg_smul ((Int.floor_le _).trans_eq (neg_sub _ _).symm)
  have h_norm : ‖ιₚ ((realPlaceGaloisClosureC P.F).embedding D.invGainFactor)‖ ≤
      ‖ιₚ (((ι.1 : ℕ) : ℂ) ^ (-D.gainExponent ι.1))‖ := by
    simpa [map_zpow₀, norm_zpow] using D.norm_invGainFactor_le ι.1
  intro x
  rw [mul_one, localMultiplier]
  change weylGauge D.columnsY (D.lastEntry D.m) x
      (((realPlaceGaloisClosureC P.F).embedding D.invGainFactor) •
        (compositeLift ϑ.toTameChar Ψ φ).val x) ≤ 1
  rw [weylGauge_smul]
  calc ‖ιₚ ((realPlaceGaloisClosureC P.F).embedding D.invGainFactor)‖ *
        weylGauge D.columnsY (D.lastEntry D.m) x ((compositeLift ϑ.toTameChar Ψ φ).val x)
      ≤ ‖ιₚ (((ι.1 : ℕ) : ℂ) ^ (-D.gainExponent ι.1))‖ *
        weylGauge D.columnsY (D.lastEntry D.m) x ((compositeLift ϑ.toTameChar Ψ φ).val x) :=
        mul_le_mul_of_nonneg_right h_norm (by unfold weylGauge; exact norm_nonneg _)
    _ = weylGauge D.columnsY (D.lastEntry D.m) x
        ((((ι.1 : ℕ) : ℂ) ^ (-D.gainExponent ι.1) • compositeLift ϑ.toTameChar Ψ φ).val x) := by
        rw [← weylGauge_smul]; rfl
    _ ≤ 1 := by simpa using h_gauge x

/-- Let `l = ι.1` be the prime below `ι`, let `gain_l = D.gain l` be the divisibility asked of the
chain of lifts at `l` and `err_l = D.divisibilityError l` the error allowed in it. Suppose that
`B_ϑ φ = compositeLift ϑ Ψ φ` has valuation at least
`gain_l - err_l` at `ι`, for every twist `ϑ` whose level `ϑ.normQ` is prime to `l` and every chain
datum `Ψ` of `ϑ`. Then the target form `y = s 𝔭 φ = D.normalizedPoincare g f s φ` is integral at
`ι` (unconditional, without `ERH.Target6_unfolding`). -/
lemma normalizedPoincare_mem_integralVectors (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) {ι : PrimePadicIso}
    (s : D.chosenGL) {φ : D.ramifiedSourceForms}
    (hφ : ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ →
      Nat.Coprime ι.1 ϑ.normQ → letI := ι.place
      GaugeLe 1 (((ι.1 : ℕ) : ℝ) ^ (D.divisibilityError ι.1 -
          D.gainAtReading ι.1 (primeBelow (realPlaceGaloisClosureC P.F) (p := ι.1))))
        (compositeLift ϑ Ψ φ)) :
    D.normalizedPoincare g f s φ ∈ D.targetLattice.integralVectors ι := by
  rw [D.normalizedPoincare_eq_columnFamily g f s]
  exact D.columnFamily_mem_integralVectors_of_compositeLift g f (D.seesawConst g f).ne_zero
    D.localMultiplier (D.lowerChain_poincareAt_eq_seesawConst_smul g f) s fun ϑ hϑ ↦
      D.gaugeLe_one_localMultiplier_compositeLift
        (hφ ϑ.toTwist (D.seesawTensor g f ϑ.toTwist)
          (D.isChainDatum_seesawTensor g f ϑ.toTwist) hϑ)

lemma avgOverPrimesAbove_sourceColengthCost_le (U : Finset ℕ) (hU : ∀ l ∈ U, l.Prime) :
    letI : NumberField (⊥ : IntermediateField ℚ ℂ) := numberField_bot
    ∑ l ∈ U,
        avgOverPrimesAbove (⊥ : IntermediateField ℚ ℂ) l
          (fun v ↦ finrank ℂ D.SourceForm *
            D.sourceColengthCost (Ideal.absNorm (v.asIdeal.comap (algebraMap ℤ _)))) *
          log l ≤
      finrank ℂ D.ramifiedSourceForms * (2 * D.sourceColengthBudget) := by
  let : NumberField (⊥ : IntermediateField ℚ ℂ) := numberField_bot
  let e : FinPlace (⊥ : IntermediateField ℚ ℂ) → ℝ := fun v ↦
    finrank ℂ D.SourceForm * D.sourceColengthCost (Ideal.absNorm (v.asIdeal.comap (algebraMap ℤ _)))
  have h_avg (l : ℕ) (hl : l.Prime) :
      avgOverPrimesAbove (⊥ : IntermediateField ℚ ℂ) l e =
        finrank ℂ D.SourceForm * D.sourceColengthCost l := by
    have h_congr : avgOverPrimesAbove (⊥ : IntermediateField ℚ ℂ) l e =
        avgOverPrimesAbove (⊥ : IntermediateField ℚ ℂ) l
          (fun _ ↦ finrank ℂ D.SourceForm * D.sourceColengthCost l) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      dsimp only [e]
      rw [absNorm_comap_of_mem_finPlacesAbove hl hv]
    rw [h_congr, avgOverPrimesAbove_const _ hl]
  have h_budget_nonneg : 0 ≤ D.sourceColengthBudget := by
    have : 0 ≤ D.logX₁ := (HasLogBound.pos D).le
    have : 0 ≤ D.logB := (HasLogBound.pos D).le
    positivity
  rw [Finset.sum_congr rfl fun l hl ↦ by rw [h_avg l (hU l hl)]]
  simp only [mul_assoc _ (D.sourceColengthCost _), ← mul_sum]
  grw [sum_sourceColengthCost_mul_log_le, finrank_sourceForm_le_two_mul]
  push_cast
  exact le_of_eq (by ring)

/-- Local clearing submodule witness directly on the single local multiplier `D.localMultiplier`
and fixed supported tensor family `D.seesawTensor g f` (shared by `indexLe_normalizedPoincare` and
`MainInequality.star_inequality_of_regularFamily`). -/
lemma exists_clearing_localMultiplier_seesawTensor (h_div : P.HasStandardDataDivisibility D.src)
    (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (ι : PrimePadicIso) :
    letI : NumberField (⊥ : IntermediateField ℚ ℂ) := numberField_bot
    ∃ (M S : Submodule ι.integers D.ramifiedSourceForms) (z : ι.integers),
      D.integralRamified ⊆ M ∧
      ((ι.prime : ℕ) : ℝ) ^
          (-(finrank ℂ D.SourceForm * D.sourceColengthCost
            (Ideal.absNorm ((ι.placeBelow ⊥).asIdeal.comap (algebraMap ℤ _))))) ≤
        ‖ι.iso (z : ℂ)‖ ∧
      ColengthDvd M S z ∧
      ∀ φ ∈ S, ∀ ϑ : D.MFoldTwist, Nat.Coprime ι.prime ϑ.normQ →
        letI := ι.place
        GaugeLe 1 1 (D.localMultiplier • compositeLift ϑ.toTameChar (D.seesawTensor g f ϑ.toTwist) φ) := by
  let : NumberField (⊥ : IntermediateField ℚ ℂ) := numberField_bot
  let : PadicPlace ι.1 := ι.place
  have : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
  obtain ⟨j, S, hj, h_index, h_gauge⟩ := D.exists_colengthDvd_gaugeLe_divisibilityError h_div ι.1
  let M : Submodule ι.integers D.ramifiedSourceForms :=
    D.integralSourceForms.comap (D.ramifiedSourceForms.subtype.restrictScalars _)
  let S_ram : Submodule ι.integers D.ramifiedSourceForms :=
    S.comap (D.ramifiedSourceForms.subtype.restrictScalars _)
  have h_abs : Ideal.absNorm ((ι.placeBelow ⊥).asIdeal.comap (algebraMap ℤ _)) = ι.prime := by
    rw [PrimePadicIso.placeBelow, absNorm_comap_placeOfEmb]
  refine ⟨M, S_ram, ((ι.prime : ℕ) : ι.integers) ^ j, fun φ hφ ↦ hφ ι, ?_,
    h_index.comap _ (fun φ hφ ↦ ⟨hφ, φ.prop⟩) fun _ _ hφ ↦ hφ, fun φ hφ ϑ hϑ ↦
      D.gaugeLe_one_localMultiplier_compositeLift
        (h_gauge ϑ.toTwist (D.seesawTensor g f ϑ.toTwist)
          (D.isChainDatum_seesawTensor g f ϑ.toTwist) hϑ φ hφ)⟩
  rw [h_abs]
  calc ((ι.prime : ℕ) : ℝ) ^ (-(finrank ℂ D.SourceForm * D.sourceColengthCost ι.prime))
      ≤ ((ι.prime : ℕ) : ℝ) ^ (-(j : ℝ)) :=
        rpow_le_rpow_of_exponent_le (mod_cast ι.prime.prop.one_le)
          (neg_le_neg (hj.trans_eq (mul_comm _ _)))
    _ = (((ι.prime : ℕ) : ℝ) ^ j)⁻¹ := by
        rw [rpow_neg (Nat.cast_nonneg _), rpow_natCast]
    _ ≤ ‖ι.iso ((((ι.prime : ℕ) : ι.integers) ^ j : ι.integers) : ℂ)‖ :=
        ι.inv_pow_le_norm_of_dvd dvd_rfl

private lemma exists_sufficientSource_normalizedPoincare (h_div : P.HasStandardDataDivisibility D.src)
    (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (s : D.chosenGL) (ι : PrimePadicIso) :
    letI : NumberField (⊥ : IntermediateField ℚ ℂ) := numberField_bot
    ∃ (M S : Submodule ι.integers D.ramifiedSourceForms) (z : ι.integers),
      D.integralRamified ⊆ M ∧
      ((ι.prime : ℕ) : ℝ) ^
          (-(finrank ℂ D.SourceForm * D.sourceColengthCost
            (Ideal.absNorm ((ι.placeBelow ⊥).asIdeal.comap (algebraMap ℤ _))))) ≤
        ‖ι.iso (z : ℂ)‖ ∧
      ColengthDvd M S z ∧
      ∀ φ ∈ S, D.normalizedPoincare g f s φ ∈ D.targetLattice.integralVectors ι := by
  obtain ⟨M, S, z, hM, hz, hcol, hclear⟩ :=
    D.exists_clearing_localMultiplier_seesawTensor h_div g f ι
  refine ⟨M, S, z, hM, hz, hcol, fun φ hφ ↦ ?_⟩
  rw [D.normalizedPoincare_eq_columnFamily g f s]
  exact D.columnFamily_mem_integralVectors_of_compositeLift g f (D.seesawConst g f).ne_zero
    D.localMultiplier (D.lowerChain_poincareAt_eq_seesawConst_smul g f) s (hclear φ hφ)

/-- Fix `s` in the finite group `D.chosenGL`. A finite family `y` of target forms
`s 𝔭 φ = D.normalizedPoincare g f s φ`, with each `φ` a ramified source form integral at every `ι`,
has logarithmic index at most `δ = dim src · 2 · D.sourceColengthBudget` in `D.targetLattice`
(PR `#1258` §§1, 5 eq. (10) & PR `#1401` §2 via `ModelField.indexLe_of_sufficientSource`,
unconditionally without `ERH.Target6_unfolding`). -/
lemma indexLe_of_mem_image_normalizedPoincare (h_div : P.HasStandardDataDivisibility D.src)
    (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (s : D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, y i ∈ D.normalizedPoincare g f s '' D.integralRamified) :
    D.targetLattice.IndexLe y (finrank ℂ D.ramifiedSourceForms * (2 * D.sourceColengthBudget)) := by
  let : NumberField (⊥ : IntermediateField ℚ ℂ) := numberField_bot
  exact ModelField.indexLe_of_sufficientSource D.targetLattice (⊥ : IntermediateField ℚ ℂ)
    (fun _ ↦ mul_nonneg (by positivity) (D.sourceColengthCost_nonneg _))
    (D.avgOverPrimesAbove_sourceColengthCost_le)
    (D.normalizedPoincare g f s)
    (D.exists_sufficientSource_normalizedPoincare h_div g f s) hy

/-- **Theorem A (b) (sharp exceptional-cycle & terminal colength budget, PR `#1258` §§1, 5 eq. (10)
& PR `#1401` §2 via `ModelField.indexLe_of_sufficientSource_translates`).**
A finite family `y` of target forms `s 𝔭 φ = D.normalizedPoincare g f s φ`, with `s` in a set `t` of
translates and `φ` in the source `src = D.ramifiedSourceForms` integral at every `ι`, has
logarithmic index at most `δ = #t · dim src · 2 · D.sourceColengthBudget` in the target lattice. -/
theorem indexLe_normalizedPoincare (h_div : P.HasStandardDataDivisibility D.src)
    (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, ∃ s ∈ t, y i ∈ D.normalizedPoincare g f s '' D.integralRamified) :
    D.targetLattice.IndexLe y (#t * finrank ℂ D.ramifiedSourceForms * (2 * D.sourceColengthBudget)) := by
  let : NumberField (⊥ : IntermediateField ℚ ℂ) := numberField_bot
  rw [mul_assoc]
  exact ModelField.indexLe_of_sufficientSource_translates D.targetLattice (⊥ : IntermediateField ℚ ℂ)
    (fun _ ↦ mul_nonneg (by positivity) (D.sourceColengthCost_nonneg _))
    (D.avgOverPrimesAbove_sourceColengthCost_le)
    t (D.normalizedPoincare g f)
    (fun s _ ↦ D.exists_sufficientSource_normalizedPoincare h_div g f s) hy

/-! ### Theorem B -/

/-- The range of `D.normalizedPoincare g f s` (the map `s 𝔭`) is the image of the ramified source
forms `D.ramifiedSourceForms` under `D.goodProjTranslate s ∘ₗ D.poincareAt g f`, proved directly
through `New.column_identity_of_common_scalar` (`columnFamily_terminal_identity_and_range`). -/
lemma range_normalizedPoincare (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (s : D.chosenGL) :
    (D.normalizedPoincare g f s).range =
      D.ramifiedSourceForms.map (D.goodProjTranslate s ∘ₗ D.poincareAt g f) := by
  rw [D.normalizedPoincare_eq_columnFamily g f s]
  exact (D.columnFamily_terminal_identity_and_range g f (D.seesawConst g f).ne_zero
    D.localMultiplier (D.lowerChain_poincareAt_eq_seesawConst_smul g f)).2
    D.localMultiplier_ne_zero s

/-- The factor `(5/2) (1 + log (1 / (16 ε)))` in the number of translates is at most
`5 log (1 + 2 b²)` for `ε = b⁻² / 8`. -/
lemma five_halves_mul_one_add_log_le :
    5 / 2 * (1 + log (16 * (8 * D.b ^ 2)⁻¹)⁻¹) ≤ 5 * log (1 + 2 * D.b ^ 2) := by
  have hb : 2 ≤ D.b ^ 2 := D.le_of_hasLogBound
  have h_one : 1 ≤ log (1 + 2 * D.b ^ 2) :=
    (le_log_iff_exp_le (by positivity)).2 (by linarith [exp_one_lt_three])
  have h_le : (16 * (8 * D.b ^ 2)⁻¹)⁻¹ ≤ 1 + 2 * D.b ^ 2 := by
    rw [mul_inv, inv_inv]
    linarith
  linarith [log_le_log (by positivity) h_le]

lemma targetDim_pos : 0 < D.targetDim :=
  D.finrank_targetForms_ne_zero.pos

/-- Given any `(g, f)` whose good Poincaré translates spread with error `(3 / 2) * (8 b²)⁻¹`,
there is a set `t` of elements of `D.chosenGL = ∏ GL_r(𝔽_w)` with
`#t · dim src ≤ 5 d_T log (1 + 2 b²)` such that the spaces `s 𝔭 src`, `s ∈ t`, span at least
`(1 - 4 / b²) d_T` dimensions. -/
theorem exists_le_finrank_iSup_range_normalizedPoincare (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (h_spread : IsSpread (fun s : D.chosenGL ↦ D.goodProjTranslate s ∘ₗ D.poincareAt g f)
      (3 / 2 * (8 * D.b ^ 2)⁻¹)) :
    ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤
        finrank ℂ ↥(⨆ s ∈ t, (D.normalizedPoincare g f s).range) := by
  have : Nontrivial D.SourceForm := D.nontrivial_sourceForm
  -- For `ε = (8 b²)⁻¹ < 1 / 16`, few translates of the image of all source forms span all but the
  -- share `16 ε = 2 / b²` of the target.
  obtain ⟨t, h_count, h_span⟩ : ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.SourceForm ≤ 5 / 2 * (1 + log (16 * (8 * D.b ^ 2)⁻¹)⁻¹) * D.targetDim ∧
      (1 - 16 * (8 * D.b ^ 2)⁻¹ : ℝ) * D.targetDim ≤
        finrank ℂ ↥(⨆ s ∈ t, (D.goodProjTranslate s ∘ₗ D.poincareAt g f).range) :=
    h_spread.exists_few_le_finrank_iSup_range D.targetDim_pos (HasLogBound.pos D) D.lt_of_hasLogBound
  have h_few : #t * finrank ℂ D.SourceForm ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) := by
    grw [h_count, D.five_halves_mul_one_add_log_le, mul_right_comm]
  refine ⟨t, by grw [D.ramifiedSourceForms.finrank_le, h_few], ?_⟩
  -- Passing to the ramified forms loses at most their codimension for each translate.
  have h_codim : (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ) ≤
      D.f / (D.N - 1) * finrank ℂ D.SourceForm := by linarith [D.le_finrank_ramifiedSourceForms]
  have h_small : (D.b ^ 8)⁻¹ * (5 * log (1 + 2 * D.b ^ 2)) ≤ 2 / D.b ^ 2 := D.le_of_hasLogBound
  have h_loss : #t * (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ) ≤
      2 / D.b ^ 2 * D.targetDim :=
    calc #t * (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ)
        ≤ #t * ((D.b ^ 8)⁻¹ * finrank ℂ D.SourceForm) := by grw [h_codim, D.f_div_N_sub_one_le]
      _ ≤ (D.b ^ 8)⁻¹ * (5 * D.targetDim * log (1 + 2 * D.b ^ 2)) := by grw [mul_left_comm, h_few]
      _ = (D.b ^ 8)⁻¹ * (5 * log (1 + 2 * D.b ^ 2)) * D.targetDim := by ring
      _ ≤ 2 / D.b ^ 2 * D.targetDim := by grw [h_small]
  rw [iSup_congr fun s ↦ iSup_congr fun _ ↦ D.range_normalizedPoincare g f s]
  calc (1 - 4 / D.b ^ 2) * D.targetDim
      = (1 - 16 * (8 * D.b ^ 2)⁻¹) * D.targetDim - 2 / D.b ^ 2 * D.targetDim := by ring
    _ ≤ (finrank ℂ ↥(⨆ s ∈ t,
          D.ramifiedSourceForms.map (D.goodProjTranslate s ∘ₗ D.poincareAt g f)) : ℝ) := by
        linarith [finrank_biSup_range_le
          (fun s : D.chosenGL ↦ D.goodProjTranslate s ∘ₗ D.poincareAt g f) t
          D.ramifiedSourceForms, h_span, h_loss]

/-- **Theorem B (sharp 5× translate budget, PR `#1401` `global-upper-span-audit.md` §§2–3 eq. (1)).**
Unconditionally over every totally real `kBase`, there exists a finite set `t : Finset D.chosenGL`
with `#t · dim(ramifiedSourceForms) ≤ D.targetDim · log (1 + 2 b²)` (5× sharper than
`5 d_T log (1 + 2 b²)`, with no `u / d → 0` assumption and no freeness of terminal scalar orbits
required) such that the translates `(D.normalizedPoincare D.besselPoint D.besselForm s).range`
(`s ∈ t`) span at least `(1 - 4 / b²) D.targetDim` dimensions of `D.targetForms`. -/
theorem enough_forms :
    0 < D.targetDim ∧
    ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ D.targetDim * log (1 + 2 * D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤
        finrank ℂ ↥(⨆ s ∈ t,
          (D.normalizedPoincare D.besselPoint D.besselForm s).range) := by
  refine ⟨D.targetDim_pos, ?_⟩
  obtain ⟨t, ht_cost, ht_span⟩ := D.exists_few_translates_goodPoincare_sharp
    D.ramifiedSourceForms (D.f_div_N_sub_one_le.trans_eq (one_div _).symm)
    D.le_finrank_ramifiedSourceForms
  refine ⟨t, ht_cost, ?_⟩
  have h_poin : D.poincare = D.poincareAt D.besselPoint D.besselForm := by
    have h1 := (D.conjPullback_comp_poincareScale_smul_poincare_eq 1 (by simp) 1 (D.spaceY 0)
      rfl D.spaceY_zero_x_eq_stringDiag_one D.filling.classCutoff
      (D.filling.tsum_classCutoff_rescaleSkew_eq_one 1 (by simp))).1
    rw [D.poincareAt_smul] at h1
    exact smul_right_injective _ (Complex.ofReal_ne_zero.2 D.poincareScale_pos.ne') h1
  have h_eq : (⨆ s ∈ t, D.ramifiedSourceForms.map (D.goodPoincare s)) =
      ⨆ s ∈ t, (D.normalizedPoincare D.besselPoint D.besselForm s).range :=
    iSup_congr fun s ↦ iSup_congr fun _ ↦ by
      rw [D.range_normalizedPoincare D.besselPoint D.besselForm s, ← h_poin]
      rfl
  rwa [← h_eq]

/-- The same sharp set of translates as in `enough_forms`, written in the projected
ramified source used by the nonvanishing and determinant arguments. -/
theorem exists_few_translates_ramifiedPeriod :
    ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ D.targetDim * log (1 + 2 * D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤ finrank ℂ ↥(⨆ s ∈ t, D.ramifiedSourceForms.map
        (D.goodProjTranslate s ∘ₗ D.poincareAt D.besselPoint D.besselForm)) := by
  obtain ⟨_, t, ht, hspan⟩ := D.enough_forms
  refine ⟨t, ht, ?_⟩
  have h_eq : (⨆ s ∈ t, (D.normalizedPoincare D.besselPoint D.besselForm s).range) =
      ⨆ s ∈ t, D.ramifiedSourceForms.map
        (D.goodProjTranslate s ∘ₗ D.poincareAt D.besselPoint D.besselForm) :=
    iSup_congr fun s ↦ iSup_congr fun _ ↦ D.range_normalizedPoincare D.besselPoint D.besselForm s
  rwa [← h_eq]

/-- **Unconditional nonvanishing of the raw seesaw scalar `H` for any spanning pair `(g, f)`
(PR `#1426` §6, `same-period-map-identification.md` §5, LIVE ON `Main.lean`):**
if `H = D.rawSeesawScalar g f = 0`, then `D.lowerChain .one` kills `D.poincareAt g f` on
`D.ramifiedSourceForms`, hence kills every projected translate
`D.goodProjTranslate s ∘ₗ D.poincareAt g f`, contradicting positive spanning rank in
`D.targetForms` together with `D.injective_lift_targetLattice 1`. -/
lemma rawSeesawScalar_ne_zero_of_fill (g : GInf D.E (D.signsY 0))
    (f : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (t : Finset D.chosenGL)
    (h_fill : (1 - 4 / D.b ^ 2) * D.targetDim ≤
      finrank ℂ ↥(⨆ s ∈ t, D.ramifiedSourceForms.map (D.goodProjTranslate s ∘ₗ D.poincareAt g f))) :
    D.rawSeesawScalar g f ≠ 0 := by
  intro hH0
  have h_share : 4 / D.b ^ 2 ≤ 2⁻¹ := D.le_of_hasLogBound
  have h_pos_rank : (0 : ℝ) < finrank ℂ ↥(⨆ s ∈ t,
      D.ramifiedSourceForms.map (D.goodProjTranslate s ∘ₗ D.poincareAt g f)) := by
    have hd_pos' : (0 : ℝ) < D.targetDim := Nat.cast_pos.2 D.targetDim_pos
    exact (mul_pos (by linarith) hd_pos').trans_le h_fill
  have h_ne_bot : (⨆ s ∈ t,
      D.ramifiedSourceForms.map (D.goodProjTranslate s ∘ₗ D.poincareAt g f)) ≠ ⊥ := by
    intro h_bot
    rw [h_bot, finrank_bot, Nat.cast_zero] at h_pos_rank
    exact lt_irrefl 0 h_pos_rank
  have h_exists : ∃ s ∈ t,
      D.ramifiedSourceForms.map (D.goodProjTranslate s ∘ₗ D.poincareAt g f) ≠ ⊥ := by
    by_contra h_all
    push Not at h_all
    apply h_ne_bot
    exact iSup_eq_bot.2 fun s ↦ iSup_eq_bot.2 fun hs ↦ h_all s hs
  obtain ⟨s, -, hs_ne⟩ := h_exists
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs_ne
  obtain ⟨φ, hφ_mem, rfl⟩ := Submodule.mem_map.1 hy_mem
  have h_theta_ne : D.Θ 1 ((D.goodProjTranslate s ∘ₗ D.poincareAt g f) φ) ≠ 0 := by
    intro h0
    exact hy_ne (D.injective_lift_targetLattice 1 (h0.trans (map_zero _).symm))
  apply h_theta_ne
  apply Subtype.ext
  ext x a
  have h_val : ((D.Θ 1 ((D.goodProjTranslate s ∘ₗ D.poincareAt g f) φ)).val).val x =
      (D.lowerChain .one (D.goodProjTranslate s (D.poincareAt g f φ)).val).val x := rfl
  rw [h_val, lowerChain_goodProjTranslate_apply]
  have h_zero : D.lowerChain .one (D.poincareAt g f φ) = 0 :=
    D.lowerChain_poincareAt_eq_zero_of_rawSeesawScalar_eq_zero g f hH0 1 ⟨φ, hφ_mem⟩
  simp [h_zero]
  rfl

/-- Unconditional nonvanishing of the raw seesaw scalar `H` on `(D.besselPoint, D.besselForm)`
(LIVE ON `Main.lean` via `MainInequality.star_inequality_of_regularFamily`). -/
lemma rawSeesawScalar_bessel_ne_zero :
    D.rawSeesawScalar D.besselPoint D.besselForm ≠ 0 := by
  obtain ⟨t, -, h_fill⟩ := D.exists_few_translates_ramifiedPeriod
  exact D.rawSeesawScalar_ne_zero_of_fill D.besselPoint D.besselForm t h_fill

/-- **Same-column extraction + Hadamard + same-index transfer for any column family `N`
(PR `#1401` §§4–5, eqs. (8)–(11), T4 general consumer helper).** -/
theorem exists_sameColumn_covolumeLe_and_indexLe_of_map
    (N : D.chosenGL → D.ramifiedSourceForms →ₗ[ℂ] D.targetForms)
    (t : Finset D.chosenGL)
    (h_fill : (1 - 4 / D.b ^ 2) * D.targetDim ≤ finrank ℂ ↥(⨆ s ∈ t, (N s).range))
    (F : IntermediateField ℚ ℂ) [NumberField F] {a : (F →ₐ[ℚ] ℂ) → ℝ} {H δ : ℝ}
    (ha_mean : avgOverComplexEmbs F a ≤ H)
    (h_span : span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (N s φ)).normSqAt σ ≤
        exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)} = ⊤)
    (h_idx : ∀ {n : ℕ} {y : Fin n → D.targetForms},
      (∀ i : Fin n, ∃ s ∈ t, y i ∈ N s '' D.integralRamified) →
      D.targetLattice.IndexLe y δ) :
    ∃ (p : ℕ) (y : Fin p → D.targetForms),
      LinearIndependent ℂ y ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤ p ∧
      D.targetLattice.CovolumeLe y (p * H) ∧
      D.targetLattice.IndexLe y δ := by
  let short : Set D.ramifiedSourceForms :=
    {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (N s φ)).normSqAt σ ≤
        exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)}
  let images : Set D.targetForms := ⋃ s ∈ t, N s '' short
  have span_eq : span ℂ images = ⨆ s ∈ t, (N s).range := by
    simp only [images, span_iUnion₂, span_image, short, h_span, Submodule.map_top]
  obtain ⟨y, hy_mem, -, h_indep⟩ := exists_fun_fin_finrank_span_eq ℂ images
  have hy : ∀ i : Fin (finrank ℂ (span ℂ images)),
      ∃ s ∈ t, y i ∈ N s '' short := fun i ↦ by
    simpa only [images, Set.mem_iUnion, exists_prop] using hy_mem i
  refine ⟨finrank ℂ (span ℂ images), y, h_indep, by rwa [span_eq], ?_, ?_⟩
  · refine TwistedLattice.covolumeLe_of_mean_normSqAt_le F ha_mean fun i σ ↦ ?_
    obtain ⟨s, -, φ, ⟨-, hφ_short⟩, hφ_eq⟩ := hy i
    rw [normSqAt_targetLattice, ← hφ_eq]
    exact hφ_short s σ
  · exact h_idx fun i ↦ by
      obtain ⟨s, hs, φ, ⟨hφ_int, -⟩, hφ_eq⟩ := hy i
      exact ⟨s, hs, φ, hφ_int, hφ_eq⟩

end New.Data

/-! ## Auxiliary-prime splitting mean, omission lower bound, and `k = ℚ` CM-curve discharge -/

namespace ERH

open Module Finset Submodule Real New New.Data LevelPlaces.LevelForm
open scoped NumberField

open scoped Classical in
/-- **PR `#1262` §2 eqs. (3)–(4) (`auxiliary-upper-assembly.md` & `auxiliary-prime-gain-mean-erh-21.md`
eq. (2)):** exact closed form and strictly positive lower bound for the all-reading auxiliary-prime
exit coefficient `C_P = ∑'_{t ≥ 1} β̄_t P^{-t}` on any unramified base prime `P ≥ 2` with degree-1
ramified place `w₀ ∈ W` (`f w₀ = 1`, `χ w₀ = 0`, `∑_{w ∈ W} f w = n`). -/
theorem auxPrimeSplittingMean_eq_and_ge {ι : Type*} [DecidableEq ι] (W : Finset ι)
    {P n : ℕ} (hP2 : 2 ≤ P) (hn : 0 < n) (f : ι → ℕ) (χ : ι → ℝ)
    (hf_pos : ∀ w ∈ W, 0 < f w) (hχ_le : ∀ w ∈ W, |χ w| ≤ 1)
    (h_deg_sum : ∑ w ∈ W, (f w : ℝ) = n)
    {w₀ : ι} (hw₀ : w₀ ∈ W) (hf₀ : f w₀ = 1) (hχ₀ : χ w₀ = 0) :
    let βbar : ℕ → ℝ := fun t ↦
      (1 / 2 : ℝ) - (1 / (2 * (n : ℝ))) *
        ∑ w ∈ W, if f w ∣ t then (f w : ℝ) * (χ w) ^ (t / f w) else 0
    (∑' t : ℕ, if 0 < t then βbar t / (P : ℝ) ^ t else 0) =
      (1 / 2 : ℝ) * (1 / ((P : ℝ) - 1) -
        (1 / (n : ℝ)) * ∑ w ∈ W, (f w : ℝ) * χ w / ((P : ℝ) ^ (f w) - χ w)) ∧
    1 / (2 * (n : ℝ) * ((P : ℝ) - 1)) ≤
      ∑' t : ℕ, if 0 < t then βbar t / (P : ℝ) ^ t else 0 := by
  intro βbar
  have hP1 : (1 : ℝ) < P := mod_cast (by omega : 1 < P)
  have hP_pos : (0 : ℝ) < P := by linarith
  have hP_sub : (0 : ℝ) < (P : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h_geom_pos :
      HasSum (fun t : ℕ ↦ if 0 < t then (1 / (P : ℝ) ^ t : ℝ) else 0) (1 / ((P : ℝ) - 1)) := by
    have h1 : HasSum (fun m : ℕ ↦ (P : ℝ)⁻¹ * ((P : ℝ)⁻¹) ^ m)
        ((P : ℝ)⁻¹ * (1 - (P : ℝ)⁻¹)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hP1)).mul_left _
    have h_val : (P : ℝ)⁻¹ * (1 - (P : ℝ)⁻¹)⁻¹ = 1 / ((P : ℝ) - 1) := by
      have hne : (P : ℝ) ≠ 0 := hP_pos.ne'
      have hne1 : (P : ℝ) - 1 ≠ 0 := hP_sub.ne'
      field_simp [hne, hne1]
    rw [h_val] at h1
    rw [← Nat.succ_injective.hasSum_iff (f := fun t : ℕ ↦ if 0 < t then (1 / (P : ℝ) ^ t : ℝ) else 0)
      (fun t ht ↦ by cases t with | zero => simp | succ m => exact absurd ⟨m, rfl⟩ ht)]
    convert h1 using 1
    ext m
    simp [_root_.pow_succ', inv_pow, div_eq_mul_inv, mul_comm]
  have h_place_sum (w : ι) (hw : w ∈ W) :
      HasSum (fun t : ℕ ↦
          if 0 < t then
            (if f w ∣ t then (f w : ℝ) * (χ w) ^ (t / f w) else 0) / (P : ℝ) ^ t
          else 0)
        ((f w : ℝ) * χ w / ((P : ℝ) ^ (f w) - χ w)) := by
    have hfw : 0 < f w := hf_pos w hw
    have hPfw_ge2 : (2 : ℝ) ≤ (P : ℝ) ^ (f w) := by
      exact_mod_cast (hP2.trans (Nat.le_self_pow hfw.ne' P))
    set r : ℝ := χ w / (P : ℝ) ^ (f w)
    have hr_norm : ‖r‖ < 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (P : ℝ) ^ (f w))]
      exact (div_lt_one (by linarith)).2 ((hχ_le w hw).trans_lt (by linarith))
    have h_geo : HasSum (fun m : ℕ ↦ (f w : ℝ) * (r * r ^ m))
        ((f w : ℝ) * (r * (1 - r)⁻¹)) :=
      ((hasSum_geometric_of_norm_lt_one hr_norm).mul_left r).mul_left (f w : ℝ)
    have h_val : (f w : ℝ) * (r * (1 - r)⁻¹) = (f w : ℝ) * χ w / ((P : ℝ) ^ (f w) - χ w) := by
      have hden1 : (P : ℝ) ^ (f w) ≠ 0 := by linarith
      have hden2 : (P : ℝ) ^ (f w) - χ w ≠ 0 := by
        have := (abs_le.1 (hχ_le w hw)).2; linarith
      dsimp only [r]
      field_simp [hden1, hden2]
    rw [h_val] at h_geo
    have h_inj : Function.Injective (fun m : ℕ ↦ f w * (m + 1)) := fun m₁ m₂ heq ↦ by
      have := Nat.eq_of_mul_eq_mul_left hfw heq; omega
    have h_supp : ∀ t ∉ Set.range (fun m : ℕ ↦ f w * (m + 1)),
        (if 0 < t then
          (if f w ∣ t then (f w : ℝ) * (χ w) ^ (t / f w) else 0) / (P : ℝ) ^ t
        else 0) = 0 := by
      intro t ht
      by_cases h0 : 0 < t
      · by_cases hd : f w ∣ t
        · exfalso
          obtain ⟨q, rfl⟩ := hd
          have hq : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at h0
          exact ht ⟨q - 1, by dsimp only; rw [Nat.sub_add_cancel hq]⟩
        · simp [h0, hd]
      · simp [h0]
    rw [← h_inj.hasSum_iff h_supp]
    convert h_geo using 1
    ext m
    dsimp only [Function.comp_apply]
    have hpos : 0 < f w * (m + 1) := mul_pos hfw (Nat.succ_pos m)
    have hdvd : f w ∣ f w * (m + 1) := dvd_mul_right _ _
    have hdiv : f w * (m + 1) / f w = m + 1 := Nat.mul_div_cancel_left (m + 1) hfw
    simp only [hpos, hdvd, hdiv, ite_true, r, div_pow, pow_mul, _root_.pow_succ']
    ring
  have h_sum_W :
      HasSum (fun t : ℕ ↦
          if 0 < t then
            (∑ w ∈ W, if f w ∣ t then (f w : ℝ) * (χ w) ^ (t / f w) else 0) / (P : ℝ) ^ t
          else 0)
        (∑ w ∈ W, (f w : ℝ) * χ w / ((P : ℝ) ^ (f w) - χ w)) := by
    have h := hasSum_sum fun w hw ↦ h_place_sum w hw
    convert h using 1
    ext t
    split_ifs <;> simp [sum_div]
  have h_full :
      HasSum (fun t : ℕ ↦ if 0 < t then βbar t / (P : ℝ) ^ t else 0)
        ((1 / 2 : ℝ) * (1 / ((P : ℝ) - 1)) -
          (1 / (2 * (n : ℝ))) * ∑ w ∈ W, (f w : ℝ) * χ w / ((P : ℝ) ^ (f w) - χ w)) := by
    have h := (h_geom_pos.mul_left (1 / 2 : ℝ)).sub (h_sum_W.mul_left (1 / (2 * (n : ℝ))))
    convert h using 1
    ext t
    split_ifs
    · dsimp only [βbar]; ring
    · simp
  have h_eq :
      (∑' t : ℕ, if 0 < t then βbar t / (P : ℝ) ^ t else 0) =
        (1 / 2 : ℝ) * (1 / ((P : ℝ) - 1) -
          (1 / (n : ℝ)) * ∑ w ∈ W, (f w : ℝ) * χ w / ((P : ℝ) ^ (f w) - χ w)) := by
    rw [h_full.tsum_eq]
    ring
  refine ⟨h_eq, ?_⟩
  rw [h_eq]
  -- Bound each `w ∈ W.erase w₀` by `f w / (P - 1)`, while `w₀` contributes `0`.
  have h_term_le (w : ι) (hw : w ∈ W) :
      (f w : ℝ) * χ w / ((P : ℝ) ^ (f w) - χ w) ≤ (f w : ℝ) / ((P : ℝ) - 1) := by
    have hfw : 0 < f w := hf_pos w hw
    have hPfw_geP : (P : ℝ) ≤ (P : ℝ) ^ (f w) := by
      exact_mod_cast Nat.le_self_pow hfw.ne' P
    have hχ_ub : χ w ≤ 1 := (abs_le.1 (hχ_le w hw)).2
    have hden_pos : (0 : ℝ) < (P : ℝ) ^ (f w) - χ w := by linarith
    rw [div_le_div_iff₀ hden_pos hP_sub]
    have h_inner : χ w * ((P : ℝ) - 1) ≤ (P : ℝ) ^ (f w) - χ w := by nlinarith
    have := mul_le_mul_of_nonneg_left h_inner (Nat.cast_nonneg (f w) : (0 : ℝ) ≤ _)
    linarith
  have h_sum_le :
      ∑ w ∈ W, (f w : ℝ) * χ w / ((P : ℝ) ^ (f w) - χ w) ≤ ((n : ℝ) - 1) / ((P : ℝ) - 1) := by
    rw [← add_sum_erase W _ hw₀, hχ₀, mul_zero, zero_div, zero_add]
    calc ∑ w ∈ W.erase w₀, (f w : ℝ) * χ w / ((P : ℝ) ^ (f w) - χ w)
        ≤ ∑ w ∈ W.erase w₀, (f w : ℝ) / ((P : ℝ) - 1) :=
          sum_le_sum fun w hw ↦ h_term_le w (mem_of_mem_erase hw)
      _ = (∑ w ∈ W.erase w₀, (f w : ℝ)) / ((P : ℝ) - 1) := by rw [sum_div]
      _ = ((n : ℝ) - 1) / ((P : ℝ) - 1) := by
          have h_sub : (f w₀ : ℝ) + ∑ w ∈ W.erase w₀, (f w : ℝ) = n := by
            rw [add_sum_erase W (fun w ↦ (f w : ℝ)) hw₀, h_deg_sum]
          rw [hf₀, Nat.cast_one] at h_sub
          congr 1; linarith
  have h_rhs :
      (1 / 2 : ℝ) * (1 / ((P : ℝ) - 1) - (1 / (n : ℝ)) * (((n : ℝ) - 1) / ((P : ℝ) - 1))) =
        1 / (2 * (n : ℝ) * ((P : ℝ) - 1)) := by
    field_simp [hn_pos.ne', hP_sub.ne']
    ring
  rw [← h_rhs]
  have h_mul : (1 / (n : ℝ)) * ∑ w ∈ W, (f w : ℝ) * χ w / ((P : ℝ) ^ (f w) - χ w) ≤
      (1 / (n : ℝ)) * (((n : ℝ) - 1) / ((P : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left h_sum_le (by positivity)
  linarith

/-- **PR `#1262` §2 eq. (6) (impossibility of omitting `P = Norm(δ)` at the UPPER allowance
`D.errorUnit = f · a · (log b)³`):**
For every totally real `k`, every datum `D : Data P`, and every fixed-host prime `P_aux` with
`(P_aux : ℝ) ≤ P.constantBound`, the single `t = 1` ramified-place contribution
`(m · |A| / (2 n_k)) · (a / P_aux - b)⁺ · log P_aux` strictly exceeds `D.errorUnit` — proving
that `P = Norm(δ)` cannot be omitted even against the upper allowance `f · a · (log b)³`. -/
theorem auxPrime_omission_exceeds_errorUnit
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P) {P_aux : ℕ} [hP : Fact P_aux.Prime]
    (hP_le : (P_aux : ℝ) ≤ P.constantBound) :
    D.errorUnit <
      ((D.m : ℝ) * #D.aPlaces / (2 * Module.finrank ℚ k)) *
        (D.a / (P_aux : ℝ) - D.b)⁺ * Real.log P_aux := by
  have hP_pos : (0 : ℝ) < P_aux := Nat.cast_pos.2 hP.out.pos
  have hn_pos : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have h_const_bounds := Data.le_constantBound (P := P)
  have h_c_pos : (0 : ℝ) < P.constantBound := by linarith [h_const_bounds.1]
  have h_n_le : (Module.finrank ℚ k : ℝ) ≤ P.constantBound := h_const_bounds.2.2.2.2.1
  have h_tot_le : (P.q₀.totient : ℝ) ≤ P.constantBound := h_const_bounds.2.2.2.1
  have h_card_a : (#D.aPlaces : ℝ) = (towerDeg D.towerExp : ℝ) := by
    exact_mod_cast P.card_row_placeClass_eq_one_eq_towerDeg (P.q₀.dvd_mul_right _)
  have h_f_le : (D.f : ℝ) ≤ P.constantBound ^ 2 * #D.aPlaces := by
    have h_ab_le : Module.finrank (abelianSubfield k) k ≤ Module.finrank ℚ k := by
      have h_mul := Module.finrank_mul_finrank ℚ (abelianSubfield k) k
      have h_pos : 0 < Module.finrank ℚ (abelianSubfield k) := Module.finrank_pos
      calc Module.finrank (abelianSubfield k) k
          = 1 * Module.finrank (abelianSubfield k) k := (one_mul _).symm
        _ ≤ Module.finrank ℚ (abelianSubfield k) * Module.finrank (abelianSubfield k) k :=
            Nat.mul_le_mul_right _ h_pos
        _ = Module.finrank ℚ k := h_mul
    have h_f_eq : (D.f : ℝ) = (Module.finrank (abelianSubfield k) k : ℝ) *
        ((towerDeg D.towerExp : ℝ) * (P.q₀.totient : ℝ)) := by
      rw [f, P.numInfPlaces_E]
      push_cast
      rfl
    rw [h_f_eq, h_card_a]
    have h1 : (Module.finrank (abelianSubfield k) k : ℝ) ≤ P.constantBound :=
      (Nat.cast_le.2 h_ab_le).trans h_n_le
    calc _ = ((Module.finrank (abelianSubfield k) k : ℝ) * (P.q₀.totient : ℝ)) *
              (towerDeg D.towerExp : ℝ) := by ring
      _ ≤ (P.constantBound * P.constantBound) * (towerDeg D.towerExp : ℝ) := by gcongr
      _ = P.constantBound ^ 2 * (towerDeg D.towerExp : ℝ) := by ring
  have h_2P_le_x : 2 * (P_aux : ℝ) ≤ D.x :=
    (mul_le_mul_of_nonneg_left hP_le zero_le_two).trans D.le_of_hasLogBound
  have h_gap : (D.a : ℝ) / (2 * P_aux) ≤ (D.a / (P_aux : ℝ) - D.b)⁺ := by
    have h_sub : (D.a : ℝ) / (2 * P_aux) ≤ D.a / (P_aux : ℝ) - D.b := by
      rw [D.cast_a, le_sub_iff_add_le]
      have h_b_nn : 0 ≤ D.b := (HasLogBound.pos D).le
      have h_lhs : D.x * D.b / (2 * (P_aux : ℝ)) + D.b =
          D.b * (D.x + 2 * (P_aux : ℝ)) / (2 * (P_aux : ℝ)) := by
        field_simp [hP_pos.ne']
      rw [h_lhs, div_le_div_iff₀ (by positivity) hP_pos]
      have h_nonneg : 0 ≤ D.b * (D.x - 2 * (P_aux : ℝ)) * (P_aux : ℝ) :=
        mul_nonneg (mul_nonneg h_b_nn (by linarith)) hP_pos.le
      linarith
    exact h_sub.trans (le_max_left _ 0)
  have h_logP : (1 / 2 : ℝ) ≤ Real.log P_aux := by
    grw [← hP.out.two_le]
    linarith [Real.log_two_gt_d9]
  have h_m_gt : 8 * P.constantBound ^ 4 * D.logB ^ 3 < (D.m : ℝ) := D.lt_of_hasLogBound
  have h_a_pos : (0 : ℝ) < D.a := HasLogBound.pos D
  have h_f_pos : (0 : ℝ) < D.f := HasLogBound.pos D
  have h_main_ineq :
      D.f * D.a * D.logB ^ 3 <
        ((D.m : ℝ) * #D.aPlaces / (2 * Module.finrank ℚ k)) *
          ((D.a : ℝ) / (2 * P_aux)) * (1 / 2) := by
    have h_step1 :
        D.f * D.a * D.logB ^ 3 <
          (D.f * D.a) * ((D.m : ℝ) / (8 * P.constantBound ^ 4)) := by
      have h_div : D.logB ^ 3 < (D.m : ℝ) / (8 * P.constantBound ^ 4) :=
        (lt_div_iff₀ (by positivity)).2 (by linarith)
      have := mul_lt_mul_of_pos_left h_div (mul_pos h_f_pos h_a_pos)
      linarith
    have h_step2 :
        (D.f * D.a) * ((D.m : ℝ) / (8 * P.constantBound ^ 4)) ≤
          ((D.m : ℝ) * #D.aPlaces / (2 * Module.finrank ℚ k)) *
            ((D.a : ℝ) / (2 * P_aux)) * (1 / 2) := by
      have h_lhs_eq :
          (D.f * D.a) * ((D.m : ℝ) / (8 * P.constantBound ^ 4)) =
            (D.m : ℝ) * D.a * (D.f / (8 * P.constantBound ^ 4)) := by ring
      have h_rhs_eq :
          ((D.m : ℝ) * #D.aPlaces / (2 * Module.finrank ℚ k)) *
            ((D.a : ℝ) / (2 * P_aux)) * (1 / 2) =
            (D.m : ℝ) * D.a * (#D.aPlaces / (8 * Module.finrank ℚ k * P_aux)) := by ring
      rw [h_lhs_eq, h_rhs_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (D.f : ℝ) * (8 * Module.finrank ℚ k * P_aux)
          ≤ (P.constantBound ^ 2 * #D.aPlaces) * (8 * P.constantBound * P.constantBound) := by
            gcongr
        _ = #D.aPlaces * (8 * P.constantBound ^ 4) := by ring
    exact h_step1.trans_le h_step2
  calc D.errorUnit = D.f * D.a * D.logB ^ 3 := rfl
    _ < ((D.m : ℝ) * #D.aPlaces / (2 * Module.finrank ℚ k)) *
          ((D.a : ℝ) / (2 * P_aux)) * (1 / 2) := h_main_ineq
    _ ≤ ((D.m : ℝ) * #D.aPlaces / (2 * Module.finrank ℚ k)) *
          (D.a / (P_aux : ℝ) - D.b)⁺ * Real.log P_aux := by
        gcongr

private lemma card_bPlaces_le_card_aPlaces {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : New.Parameters k} (D : New.Data P) :
    #D.bPlaces ≤ #D.aPlaces := by
  have h_dvd : P.q₀ ∣ P.q₁ D.towerExp := P.q₀.dvd_mul_right _
  let kerQ₀ : Subgroup (ZMod (P.q₁ D.towerExp))ˣ := (ZMod.unitsMap h_dvd).ker
  have h_index : kerQ₀.index = P.q₀.totient := by
    simp [kerQ₀, Subgroup.index_ker, ZMod.unitsMap_surjective]
  have hcard_ker : Fintype.card kerQ₀ = towerDeg D.towerExp := by
    have hmul := kerQ₀.card_mul_index
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      h_index, Parameters.totient_q₁_eq, mul_comm P.q₀.totient] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.2 (NeZero.pos P.q₀)) hmul
  have hcard_a : #D.aPlaces = towerDeg D.towerExp :=
    P.card_row_placeClass_eq_one_eq_towerDeg h_dvd
  rw [hcard_a, ← hcard_ker]
  have h_mem_ker (v : D.Φ) (hv : v ∈ D.bPlaces) :
      (-1 : (ZMod (P.q₁ D.towerExp))ˣ) * P.placeCoord D.towerExp v ∈ kerQ₀ := by
    change ZMod.unitsMap h_dvd ((-1 : (ZMod (P.q₁ D.towerExp))ˣ) * P.placeCoord D.towerExp v) = 1
    rw [map_mul]
    have h_neg1 : ZMod.unitsMap h_dvd (-1 : (ZMod (P.q₁ D.towerExp))ˣ) = -1 :=
      Units.ext (by simp [ZMod.unitsMap_val])
    rw [h_neg1]
    change (-1 : (ZMod P.q₀)ˣ) * P.placeClass h_dvd v = 1
    rw [D.placeClass_of_mem_bPlaces v hv]
    simp
  have h_le : D.bPlaces.card ≤ (Finset.univ : Finset kerQ₀).card := by
    refine Finset.card_le_card_of_injOn
      (fun v ↦ if hv : v ∈ D.bPlaces then
        ⟨(-1 : (ZMod (P.q₁ D.towerExp))ˣ) * P.placeCoord D.towerExp v, h_mem_ker v hv⟩
      else 1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun u hu v hv h_eq ↦ ?_)
    have hu' : u ∈ D.bPlaces := hu
    have hv' : v ∈ D.bPlaces := hv
    simp only [hu', hv', ↓reduceDIte, Subtype.mk.injEq, mul_right_inj] at h_eq
    exact P.placeRow_placeCoord_injective D.towerExp
      (Prod.ext ((D.placeRow_of_mem_bPlaces u hu').trans (D.placeRow_of_mem_bPlaces v hv').symm) h_eq)
  simpa using h_le

open scoped Classical in
/-- **PR `#1262` §2 eqs. (3)–(5):** explicit linear lower bound on the all-reading mean
`⟨g_P⟩ = avgOverPrimesAbove D_norm P_aux (auxPrimeClippedCharge D P_aux (β ·) (η ·))` in terms of
the splitting mean `C_P ≥ 1 / (2 n (P_aux - 1))` (`auxPrimeSplittingMean_eq_and_ge`). -/
theorem avgOverPrimesAbove_auxPrimeClippedCharge_ge_linear
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P)
    (D_norm : Type) [Field D_norm] [NumberField D_norm]
    {P_aux : ℕ} [hP : Fact P_aux.Prime]
    {ι : Type*} [DecidableEq ι] (W : Finset ι) {n : ℕ} (hn : 0 < n)
    (f : ι → ℕ) (χ : ι → ℝ)
    (hf_pos : ∀ w ∈ W, 0 < f w) (hχ_le : ∀ w ∈ W, |χ w| ≤ 1)
    (h_deg_sum : ∑ w ∈ W, (f w : ℝ) = n)
    {w₀ : ι} (hw₀ : w₀ ∈ W) (hf₀ : f w₀ = 1) (hχ₀ : χ w₀ = 0)
    (β η : New.FinPlace D_norm → ℕ → ℝ)
    (hβ0 : ∀ v t, 0 ≤ β v t) (hβ1 : ∀ v t, β v t ≤ 1) (hη1 : ∀ v t, η v t ≤ 1)
    (h_avg : ∀ t : ℕ, 0 < t →
      avgOverPrimesAbove D_norm P_aux (fun v ↦ β v t) =
        (1 / 2 : ℝ) - (1 / (2 * (n : ℝ))) *
          ∑ w ∈ W, if f w ∣ t then (f w : ℝ) * (χ w) ^ (t / f w) else 0) :
    let N : ℕ := Nat.clog P_aux ⌈D.x₁⌉₊
    D.m * (#D.aPlaces * D.a + D.k * (#D.bPlaces * D.b)) *
        (1 / (2 * (n : ℝ) * ((P_aux : ℝ) - 1))) -
      D.m * ((#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) * ((N : ℝ) + 2) +
        #D.bPlaces * D.b * (N : ℝ)) ≤
      avgOverPrimesAbove D_norm P_aux (fun v ↦ auxPrimeClippedCharge D P_aux (β v) (η v)) := by
  intro N
  have hP2 : 2 ≤ P_aux := hP.out.two_le
  have hP1 : (1 : ℝ) < P_aux := mod_cast hP.out.one_lt
  have hP_pos : (0 : ℝ) < P_aux := by linarith
  have h_o_le_b : (D.a / D.x₁ : ℝ) ≤ D.b := D.le_of_hasLogBound
  have h_b_le_a : (D.b : ℝ) ≤ D.a := by
    rw [D.cast_a]
    have hx1 : (1 : ℝ) ≤ D.x := D.le_of_hasLogBound
    have hb0 : (0 : ℝ) ≤ D.b := (HasLogBound.pos D).le
    nlinarith
  let C : ℝ := #D.aPlaces * D.a + D.k * (#D.bPlaces * D.b)
  have hC_nn : 0 ≤ C := by positivity
  -- Every summand of `auxPrimeClippedCharge` vanishes for `t ≥ N`, so `∑' t` is a finite sum on `Ico 1 N`.
  have h_vanish (v : New.FinPlace D_norm) (t : ℕ) (ht : t ∉ Finset.Ico 1 N) :
      (if 0 < t then
        β v t * (#D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ +
            D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺)) -
          (if (P_aux : ZMod P.q₀) ^ t = 1 then
            #D.bPlaces * η v t *
              ((D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺)
           else 0)
      else 0) = 0 := by
    by_cases h0 : 0 < t
    · have hN_le : N ≤ t := by
        simp only [Finset.mem_Ico, not_and, not_lt] at ht
        exact ht h0
      have h_pow : D.x₁ ≤ (P_aux : ℝ) ^ t := (Nat.le_ceil D.x₁).trans <| mod_cast
        (Nat.le_pow_clog hP.out.one_lt _).trans (Nat.pow_le_pow_right hP.out.pos hN_le)
      have hz1 : (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ = 0 :=
        posPart_eq_zero.2 <| sub_nonpos.2 <|
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (HasLogBound.pos D) h_pow
      have hz2 : (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ = 0 :=
        posPart_eq_zero.2 <| sub_nonpos.2 <|
          (div_le_div_of_nonneg_right h_b_le_a (by positivity)).trans
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (HasLogBound.pos D) h_pow)
      have hz3 : (D.a / (P_aux : ℝ) ^ t - D.b)⁺ = 0 :=
        posPart_eq_zero.2 <| sub_nonpos.2 <|
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (HasLogBound.pos D) h_pow).trans h_o_le_b
      simp [h0, hz1, hz2, hz3]
    · simp [h0]
  -- Pointwise lower bound on `auxPrimeClippedCharge` at each reading `v`.
  have h_ptwise (v : New.FinPlace D_norm) :
      D.m * (C * (∑ t ∈ Finset.Ico 1 N, β v t / (P_aux : ℝ) ^ t) -
          ((#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) * (N : ℝ) +
            #D.bPlaces * D.b * (N : ℝ))) ≤
        auxPrimeClippedCharge D P_aux (β v) (η v) := by
    rw [auxPrimeClippedCharge, tsum_eq_sum (s := Finset.Ico 1 N) (h_vanish v)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h_term (t : ℕ) (ht : t ∈ Finset.Ico 1 N) :
        C * (β v t / (P_aux : ℝ) ^ t) -
            ((#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) + #D.bPlaces * D.b) ≤
          (if 0 < t then
            β v t * (#D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ +
                D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺)) -
              (if (P_aux : ZMod P.q₀) ^ t = 1 then
                #D.bPlaces * η v t *
                  ((D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺)
               else 0)
          else 0) := by
      have h0 : 0 < t := (Finset.mem_Ico.1 ht).1
      rw [ite_eq_left h0]
      have h1 : D.a / (P_aux : ℝ) ^ t - D.a / D.x₁ ≤ (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ :=
        le_max_left _ 0
      have h2 : D.b / (P_aux : ℝ) ^ t - D.a / D.x₁ ≤ (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ :=
        le_max_left _ 0
      have h_lin :
          C / (P_aux : ℝ) ^ t - (#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) ≤
            #D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ +
              D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺) := by
        have h_eq :
            C / (P_aux : ℝ) ^ t - (#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) =
              #D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁) +
                D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)) := by
          dsimp only [C]; ring
        rw [h_eq]
        gcongr
      have h_mul_β :
          C * (β v t / (P_aux : ℝ) ^ t) - (#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) ≤
            β v t * (#D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ +
              D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺)) := by
        have h_b1 := mul_le_mul_of_nonneg_left h_lin (hβ0 v t)
        have h_err_nn : 0 ≤ (#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) := by positivity
        have h_β_err :
            β v t * ((#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁)) ≤
              (#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) := by
          nlinarith [hβ1 v t]
        have h_eq : β v t * (C / (P_aux : ℝ) ^ t) = C * (β v t / (P_aux : ℝ) ^ t) := by ring
        linarith
      have h_sub_le :
          (if (P_aux : ZMod P.q₀) ^ t = 1 then
            #D.bPlaces * η v t *
              ((D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺)
           else 0) ≤ #D.bPlaces * D.b := by
        split_ifs
        · have h_diff :
              (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺ ≤ D.b := by
            rw [posPart_def, posPart_def]
            have ho0 : (0 : ℝ) ≤ D.a / D.x₁ := by positivity
            have h1 := le_max_left (D.a / (P_aux : ℝ) ^ t - D.b) 0
            have h2 := le_max_right (D.a / (P_aux : ℝ) ^ t - D.b) 0
            have h_ub : max (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁) 0 ≤
                max (D.a / (P_aux : ℝ) ^ t - D.b) 0 + D.b :=
              max_le (by linarith) (by linarith)
            linarith
          have h_diff_nn :
              0 ≤ (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺ := by
            rw [posPart_def, posPart_def]
            have := max_le_max_right (0 : ℝ) (sub_le_sub_left h_o_le_b (D.a / (P_aux : ℝ) ^ t))
            linarith
          have h_ηb : η v t * ((D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ -
              (D.a / (P_aux : ℝ) ^ t - D.b)⁺) ≤ D.b :=
            (mul_le_of_le_one_left h_diff_nn (hη1 v t)).trans h_diff
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h_ηb (Nat.cast_nonneg _)
        · positivity
      linarith
    have h_sum_le := Finset.sum_le_sum h_term
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      at h_sum_le
    have h_sub_N : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have h_err_nn : 0 ≤ (#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) + #D.bPlaces * D.b := by
      positivity
    nlinarith
  -- Average over `v ∣ P_aux` in `D_norm` and bound the `t ≥ N` tail of `∑' βbar t / P_aux^t`.
  let βbar : ℕ → ℝ := fun t ↦
    (1 / 2 : ℝ) - (1 / (2 * (n : ℝ))) *
      ∑ w ∈ W, if f w ∣ t then (f w : ℝ) * (χ w) ^ (t / f w) else 0
  have h_avg_sum :
      avgOverPrimesAbove D_norm P_aux (fun v ↦ ∑ t ∈ Finset.Ico 1 N, β v t / (P_aux : ℝ) ^ t) =
        ∑ t ∈ Finset.Ico 1 N, βbar t / (P_aux : ℝ) ^ t := by
    have h_comm : ∀ s : Finset ℕ, (∀ t ∈ s, 0 < t) →
        avgOverPrimesAbove D_norm P_aux (fun v ↦ ∑ t ∈ s, β v t / (P_aux : ℝ) ^ t) =
          ∑ t ∈ s, βbar t / (P_aux : ℝ) ^ t := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp [avgOverPrimesAbove]
      | insert a s ha ih =>
        have ha0 : 0 < a := hs a (Finset.mem_insert_self a s)
        have hs0 : ∀ t ∈ s, 0 < t := fun t ht ↦ hs t (Finset.mem_insert_of_mem ht)
        simp_rw [Finset.sum_insert ha]
        rw [show (fun v ↦ β v a / (P_aux : ℝ) ^ a + ∑ t ∈ s, β v t / (P_aux : ℝ) ^ t) =
            (fun v ↦ ((P_aux : ℝ) ^ a)⁻¹ * β v a) +
              (fun v ↦ ∑ t ∈ s, β v t / (P_aux : ℝ) ^ t) by ext v; simp [div_eq_inv_mul]]
        rw [avgOverPrimesAbove_add, avgOverPrimesAbove_const_mul, ih hs0, h_avg a ha0]
        simp [βbar, div_eq_inv_mul]
    exact h_comm (Finset.Ico 1 N) fun t ht ↦ (Finset.mem_Ico.1 ht).1
  have h_avg_main :
      D.m * (C * (∑ t ∈ Finset.Ico 1 N, βbar t / (P_aux : ℝ) ^ t) -
          ((#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) * (N : ℝ) +
            #D.bPlaces * D.b * (N : ℝ))) ≤
        avgOverPrimesAbove D_norm P_aux (fun v ↦ auxPrimeClippedCharge D P_aux (β v) (η v)) := by
    have h_mono := avgOverPrimesAbove_mono D_norm P_aux fun v _ ↦ h_ptwise v
    rw [avgOverPrimesAbove_const_mul, avgOverPrimesAbove_sub, avgOverPrimesAbove_const_mul,
      avgOverPrimesAbove_const D_norm hP.out, h_avg_sum] at h_mono
    exact h_mono
  -- Bound the tail `∑'_{t ≥ N} βbar t / P_aux^t ≤ 2 / D.x₁`.
  have hβbar_le (t : ℕ) (ht : 0 < t) : βbar t ≤ 1 := by
    dsimp only [βbar]
    rw [← h_avg t ht]
    exact (avgOverPrimesAbove_mono D_norm P_aux fun v _ ↦ hβ1 v t).trans_eq
      (avgOverPrimesAbove_const D_norm hP.out 1)
  have hβbar_nn (t : ℕ) (ht : 0 < t) : 0 ≤ βbar t := by
    dsimp only [βbar]
    rw [← h_avg t ht]
    exact avgOverPrimesAbove_nonneg D_norm P_aux fun v ↦ hβ0 v t
  have h_geom : Summable fun t : ℕ ↦ ((P_aux : ℝ)⁻¹) ^ t :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hP1)
  have h_summ_βbar : Summable fun t : ℕ ↦ if 0 < t then βbar t / (P_aux : ℝ) ^ t else 0 := by
    refine h_geom.of_nonneg_of_le (fun t ↦ by split_ifs with ht; exact div_nonneg (hβbar_nn t ht) (by positivity); exact le_rfl) fun t ↦ ?_
    split_ifs with ht
    · rw [inv_pow, ← one_div]
      exact div_le_div_of_nonneg_right (hβbar_le t ht) (by positivity)
    · positivity
  have h_tail_le :
      (∑' t : ℕ, if 0 < t then βbar t / (P_aux : ℝ) ^ t else 0) -
          ∑ t ∈ Finset.Ico 1 N, βbar t / (P_aux : ℝ) ^ t ≤
        2 / D.x₁ := by
    have h_split :
        (∑' t : ℕ, if 0 < t then βbar t / (P_aux : ℝ) ^ t else 0) -
            ∑ t ∈ Finset.Ico 1 N, βbar t / (P_aux : ℝ) ^ t =
          ∑' t : ℕ, if N ≤ t then (if 0 < t then βbar t / (P_aux : ℝ) ^ t else 0) else 0 := by
      have h_fin_eq : ∑ t ∈ Finset.range N, (if 0 < t then βbar t / (P_aux : ℝ) ^ t else 0) =
          ∑ t ∈ Finset.Ico 1 N, βbar t / (P_aux : ℝ) ^ t := by
        cases N with
        | zero => simp
        | succ k =>
          rw [Finset.sum_range_succ']
          simp only [lt_self_iff_false, ↓reduceIte, add_zero]
          refine Finset.sum_bij (fun i _ ↦ i + 1)
            (fun i hi ↦ Finset.mem_Ico.2 ⟨Nat.succ_pos _, Nat.succ_lt_succ (Finset.mem_range.1 hi)⟩)
            (fun _ _ _ _ h ↦ Nat.succ.inj h)
            (fun j hj ↦ ⟨j - 1, Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega),
              by have := Finset.mem_Ico.1 hj; omega⟩)
            (fun i _ ↦ by simp)
      rw [← h_fin_eq]
      have h_add := h_summ_βbar.sum_add_tsum_nat_add N
      have h_shift :
          (∑' k : ℕ, if 0 < k + N then βbar (k + N) / (P_aux : ℝ) ^ (k + N) else 0) =
            ∑' t : ℕ, if N ≤ t then (if 0 < t then βbar t / (P_aux : ℝ) ^ t else 0) else 0 := by
        have h_eq := (add_left_injective N).tsum_eq
          (f := fun t : ℕ ↦ if N ≤ t then (if 0 < t then βbar t / (P_aux : ℝ) ^ t else 0) else 0)
          (fun t ht ↦ by
            have hge : N ≤ t := by
              by_contra hlt
              exact ht (by simp [not_le.2 (not_le.1 hlt)])
            exact ⟨t - N, Nat.sub_add_cancel hge⟩)
        simpa [Nat.le_add_left] using h_eq
      linarith
    rw [h_split]
    have h_tail_geom :
        HasSum (fun k : ℕ ↦ ((P_aux : ℝ)⁻¹) ^ N * ((P_aux : ℝ)⁻¹) ^ k)
          (((P_aux : ℝ)⁻¹) ^ N * (1 - (P_aux : ℝ)⁻¹)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hP1)).mul_left _
    have h_shift_geom :
        HasSum (fun t : ℕ ↦ if N ≤ t then ((P_aux : ℝ)⁻¹) ^ t else 0)
          (((P_aux : ℝ)⁻¹) ^ N * (1 - (P_aux : ℝ)⁻¹)⁻¹) := by
      have h_inj : Function.Injective (fun k : ℕ ↦ k + N) := add_left_injective N
      rw [← h_inj.hasSum_iff (f := fun t : ℕ ↦ if N ≤ t then ((P_aux : ℝ)⁻¹) ^ t else 0)
        (fun t ht ↦ by
          have hlt : t < N := by
            by_contra hge; push Not at hge; exact ht ⟨t - N, Nat.sub_add_cancel hge⟩
          simp [not_le.2 hlt])]
      convert h_tail_geom using 1
      ext k
      simp [pow_add, mul_comm]
    have h_summ_lhs :
        Summable fun t : ℕ ↦
          if N ≤ t then (if 0 < t then βbar t / (P_aux : ℝ) ^ t else 0) else 0 :=
      h_shift_geom.summable.of_nonneg_of_le
        (fun t ↦ by split_ifs with h1 h2; exact div_nonneg (hβbar_nn t h2) (by positivity); exact le_rfl; exact le_rfl)
        (fun t ↦ by
          split_ifs with h1 h2
          · rw [inv_pow, ← one_div]
            exact div_le_div_of_nonneg_right (hβbar_le t h2) (by positivity)
          · positivity
          · exact le_rfl)
    have h_le_geom :
        (∑' t : ℕ, if N ≤ t then (if 0 < t then βbar t / (P_aux : ℝ) ^ t else 0) else 0) ≤
          ((P_aux : ℝ)⁻¹) ^ N * (1 - (P_aux : ℝ)⁻¹)⁻¹ := by
      rw [← h_shift_geom.tsum_eq]
      refine h_summ_lhs.tsum_le_tsum (fun t ↦ ?_) h_shift_geom.summable
      split_ifs with h1 h2
      · rw [inv_pow, ← one_div]
        exact div_le_div_of_nonneg_right (hβbar_le t h2) (by positivity)
      · positivity
      · exact le_rfl
    have h_pow_N : D.x₁ ≤ (P_aux : ℝ) ^ N :=
      (Nat.le_ceil D.x₁).trans (mod_cast Nat.le_pow_clog hP.out.one_lt ⌈D.x₁⌉₊)
    have h_inv_N : ((P_aux : ℝ)⁻¹) ^ N ≤ 1 / D.x₁ := by
      rw [inv_pow, one_div]
      exact inv_anti₀ (HasLogBound.pos D) h_pow_N
    have h_fac : (1 - (P_aux : ℝ)⁻¹)⁻¹ ≤ 2 := by
      have hP_ge2 : (2 : ℝ) ≤ P_aux := mod_cast hP2
      have h_inv_le : (P_aux : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ hP_pos (by positivity)]; linarith
      have h_ge : (1 / 2 : ℝ) ≤ 1 - (P_aux : ℝ)⁻¹ := by linarith
      calc (1 - (P_aux : ℝ)⁻¹)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by positivity) h_ge
        _ = 2 := by norm_num
    have h_fac_nn : 0 ≤ (1 - (P_aux : ℝ)⁻¹)⁻¹ :=
      inv_nonneg.2 (sub_nonneg.2 (inv_le_one_of_one_le₀ hP1.le))
    calc _ ≤ ((P_aux : ℝ)⁻¹) ^ N * (1 - (P_aux : ℝ)⁻¹)⁻¹ := h_le_geom
      _ ≤ (1 / D.x₁) * 2 :=
          mul_le_mul h_inv_N h_fac h_fac_nn (div_nonneg zero_le_one (HasLogBound.pos D).le)
      _ = 2 / D.x₁ := by ring
  have h_cp_ge : 1 / (2 * (n : ℝ) * ((P_aux : ℝ) - 1)) ≤
      ∑' t : ℕ, if 0 < t then βbar t / (P_aux : ℝ) ^ t else 0 :=
    (auxPrimeSplittingMean_eq_and_ge W hP2 hn f χ hf_pos hχ_le h_deg_sum hw₀ hf₀ hχ₀).2
  have h_C_tail : C * (2 / D.x₁) ≤ (#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) * 2 := by
    have h_C_le : C ≤ (#D.aPlaces + D.k * #D.bPlaces) * D.a := by
      dsimp only [C]
      have : (D.k : ℝ) * (#D.bPlaces * D.b) ≤ (D.k : ℝ) * (#D.bPlaces * D.a) := by gcongr
      linarith
    have h_x1_pos : (0 : ℝ) < D.x₁ := HasLogBound.pos D
    calc C * (2 / D.x₁) ≤ ((#D.aPlaces + D.k * #D.bPlaces) * D.a) * (2 / D.x₁) :=
          mul_le_mul_of_nonneg_right h_C_le (div_nonneg (by norm_num) h_x1_pos.le)
      _ = (#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) * 2 := by ring
  have h_sum_ge :
      C * (1 / (2 * (n : ℝ) * ((P_aux : ℝ) - 1))) -
          (#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) * 2 ≤
        C * (∑ t ∈ Finset.Ico 1 N, βbar t / (P_aux : ℝ) ^ t) := by
    have h1 : 1 / (2 * (n : ℝ) * ((P_aux : ℝ) - 1)) - 2 / D.x₁ ≤
        ∑ t ∈ Finset.Ico 1 N, βbar t / (P_aux : ℝ) ^ t := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hC_nn
    linarith
  have h_mul_m :
      D.m * (C * (1 / (2 * (n : ℝ) * ((P_aux : ℝ) - 1))) -
          ((#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) * ((N : ℝ) + 2) +
            #D.bPlaces * D.b * (N : ℝ))) ≤
        D.m * (C * (∑ t ∈ Finset.Ico 1 N, βbar t / (P_aux : ℝ) ^ t) -
          ((#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) * (N : ℝ) +
            #D.bPlaces * D.b * (N : ℝ))) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    linarith
  have h_lhs_eq :
      D.m * (#D.aPlaces * D.a + D.k * (#D.bPlaces * D.b)) *
          (1 / (2 * (n : ℝ) * ((P_aux : ℝ) - 1))) -
        D.m * ((#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) * ((N : ℝ) + 2) +
          #D.bPlaces * D.b * (N : ℝ)) =
      D.m * (C * (1 / (2 * (n : ℝ) * ((P_aux : ℝ) - 1))) -
          ((#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) * ((N : ℝ) + 2) +
            #D.bPlaces * D.b * (N : ℝ))) := by
    dsimp only [C]; ring
  rw [h_lhs_eq]
  exact h_mul_m.trans h_avg_main

open scoped Classical in
/-- **PR `#1262` §2 eqs. (3)–(5) instantiated directly on `P : New.Parameters k` at
`P.d = Norm_{k/ℚ}(P.δ)` with the intrinsic quadratic character `P.quadChar` of `P.F / k`:**
using the actual places `finPlacesAbove k P.d`, actual residue degrees `w.asIdeal.inertiaDeg ℤ`
summing to `[k : ℚ]` (`sum_inertiaDeg_finPlacesAbove_eq_finrank`), actual splitting character
`w ↦ (P.quadChar w.asIdeal).re` (`|(P.quadChar w.asIdeal).re| ≤ 1` and vanishing at `(P.δ)` proved
unconditionally from `P.quadChar_prime_values` & `P.quadChar_prime_eq_zero_iff`), and actual
degree-1 ramified place `w₀ = ramifiedPlaceOfDelta`. -/
theorem avgOverPrimesAbove_auxPrimeClippedCharge_ge_linear_at_normDelta
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P)
    (D_norm : Type) [Field D_norm] [NumberField D_norm]
    (β η : New.FinPlace D_norm → ℕ → ℝ)
    (hβ0 : ∀ v t, 0 ≤ β v t) (hβ1 : ∀ v t, β v t ≤ 1) (hη1 : ∀ v t, η v t ≤ 1)
    (h_avg : ∀ t : ℕ, 0 < t →
      avgOverPrimesAbove D_norm P.d (fun v ↦ β v t) =
        (1 / 2 : ℝ) - (1 / (2 * (Module.finrank ℚ k : ℝ))) *
          ∑ w ∈ finPlacesAbove k P.d,
            if w.asIdeal.inertiaDeg ℤ ∣ t then
              (w.asIdeal.inertiaDeg ℤ : ℝ) *
                ((P.quadChar w.asIdeal).re) ^ (t / w.asIdeal.inertiaDeg ℤ)
            else 0) :
    let N : ℕ := Nat.clog P.d ⌈D.x₁⌉₊
    D.m * (#D.aPlaces * D.a + D.k * (#D.bPlaces * D.b)) *
        (1 / (2 * (Module.finrank ℚ k : ℝ) * ((P.d : ℝ) - 1))) -
      D.m * ((#D.aPlaces + D.k * #D.bPlaces) * (D.a / D.x₁) * ((N : ℝ) + 2) +
        #D.bPlaces * D.b * (N : ℝ)) ≤
      avgOverPrimesAbove D_norm P.d (fun v ↦ auxPrimeClippedCharge D P.d (β v) (η v)) := by
  have hP_eq : P.d = (Algebra.norm ℤ P.δ).natAbs := by
    rw [Parameters.d, Ideal.absNorm_span_singleton]
  have hP_cop : P.d.Coprime P.q₀ := (parameters_d_sq_eq_one_and_pow_ne_neg_one P).2.2
  have hnot_discr : ¬(P.d : ℤ) ∣ NumberField.discr k :=
    auxPrime_not_dvd_discr_k_of_coprime_q₀ P hP_cop
  have hχ_le : ∀ w ∈ finPlacesAbove k P.d, |(P.quadChar w.asIdeal).re| ≤ 1 := fun w _ ↦ by
    rcases P.quadChar_prime_values w with h | h | h <;> simp [h]
  have hχ₀ : (P.quadChar (ramifiedPlaceOfDelta hP_eq).asIdeal).re = 0 := by
    have h0 : P.quadChar (ramifiedPlaceOfDelta hP_eq).asIdeal = 0 :=
      (P.quadChar_prime_eq_zero_iff (ramifiedPlaceOfDelta hP_eq)).2 rfl
    rw [h0, Complex.zero_re]
  refine avgOverPrimesAbove_auxPrimeClippedCharge_ge_linear D D_norm (finPlacesAbove k P.d)
    Module.finrank_pos (fun w ↦ w.asIdeal.inertiaDeg ℤ) (fun w ↦ (P.quadChar w.asIdeal).re)
    (fun w _ ↦ Ideal.inertiaDeg_pos (R := ℤ) (q := w.asIdeal))
    hχ_le (sum_inertiaDeg_finPlacesAbove_eq_finrank hnot_discr)
    (ramifiedPlaceOfDelta_mem_finPlacesAbove hP_eq) (inertiaDeg_ramifiedPlaceOfDelta hP_eq) hχ₀
    β η hβ0 hβ1 hη1 h_avg

open scoped Classical in
/-- **PR `#1262` §2 eq. (6) directly on `⟨g_P⟩`:** for any reading profiles `0 ≤ η v t ≤ β v t ≤ 1`
whose `t = 1` mean satisfies `avgOverPrimesAbove D_norm P_aux (β · 1) ≥ 1 / (2 [k : ℚ])`
(e.g. from the degree-1 ramified place `(δ)`), the all-reading mean clipped charge
`⟨g_P⟩ * log P_aux` strictly exceeds the entire UPPER allowance `D.errorUnit = f · a · (log b)³`. -/
theorem avgOverPrimesAbove_auxPrimeClippedCharge_mul_log_gt_errorUnit
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P)
    (D_norm : Type) [Field D_norm] [NumberField D_norm]
    {P_aux : ℕ} [hP : Fact P_aux.Prime]
    (hP_le : (P_aux : ℝ) ≤ P.constantBound)
    (β η : New.FinPlace D_norm → ℕ → ℝ)
    (hβ0 : ∀ v t, 0 ≤ β v t) (hη0 : ∀ v t, 0 ≤ η v t) (hη_le_β : ∀ v t, η v t ≤ β v t)
    (h_avg1 : 1 / (2 * (Module.finrank ℚ k : ℝ)) ≤
      avgOverPrimesAbove D_norm P_aux (fun v ↦ β v 1)) :
    D.errorUnit <
      avgOverPrimesAbove D_norm P_aux (fun v ↦ auxPrimeClippedCharge D P_aux (β v) (η v)) *
        Real.log P_aux := by
  have h_o_le_b : (D.a / D.x₁ : ℝ) ≤ D.b := D.le_of_hasLogBound
  have h_b_le_a : (D.b : ℝ) ≤ D.a := by
    rw [D.cast_a]
    have hx1 : (1 : ℝ) ≤ D.x := D.le_of_hasLogBound
    have hb0 : (0 : ℝ) ≤ D.b := (HasLogBound.pos D).le
    nlinarith
  have h_card_le : (#D.bPlaces : ℝ) ≤ (#D.aPlaces : ℝ) := mod_cast card_bPlaces_le_card_aPlaces D
  let N : ℕ := max 2 (Nat.clog P_aux ⌈D.x₁⌉₊)
  have h1_mem : (1 : ℕ) ∈ Finset.Ico 1 N := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  have h_ptwise (v : New.FinPlace D_norm) :
      D.m * (β v 1 * (#D.aPlaces * (D.a / (P_aux : ℝ) - D.b)⁺)) ≤
        auxPrimeClippedCharge D P_aux (β v) (η v) := by
    have h_vanish (t : ℕ) (ht : t ∉ Finset.Ico 1 N) :
        (if 0 < t then
          β v t * (#D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ +
              D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺)) -
            (if (P_aux : ZMod P.q₀) ^ t = 1 then
              #D.bPlaces * η v t *
                ((D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺)
             else 0)
        else 0) = 0 := by
      by_cases h0 : 0 < t
      · have hN_le : Nat.clog P_aux ⌈D.x₁⌉₊ ≤ t := by
          simp only [Finset.mem_Ico, not_and, not_lt] at ht
          exact (le_max_right 2 _).trans (ht h0)
        have h_pow : D.x₁ ≤ (P_aux : ℝ) ^ t := (Nat.le_ceil D.x₁).trans <| mod_cast
          (Nat.le_pow_clog hP.out.one_lt _).trans (Nat.pow_le_pow_right hP.out.pos hN_le)
        have hz1 : (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ = 0 :=
          posPart_eq_zero.2 <| sub_nonpos.2 <|
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (HasLogBound.pos D) h_pow
        have hz2 : (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ = 0 :=
          posPart_eq_zero.2 <| sub_nonpos.2 <|
            (div_le_div_of_nonneg_right h_b_le_a (by positivity)).trans
              (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (HasLogBound.pos D) h_pow)
        have hz3 : (D.a / (P_aux : ℝ) ^ t - D.b)⁺ = 0 :=
          posPart_eq_zero.2 <| sub_nonpos.2 <|
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (HasLogBound.pos D) h_pow).trans h_o_le_b
        simp [h0, hz1, hz2, hz3]
      · simp [h0]
    have h_term_ge (t : ℕ) (ht : 0 < t) :
        β v t * (#D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.b)⁺) ≤
          (if 0 < t then
            β v t * (#D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ +
                D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺)) -
              (if (P_aux : ZMod P.q₀) ^ t = 1 then
                #D.bPlaces * η v t *
                  ((D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺)
               else 0)
          else 0) := by
      rw [ite_eq_left ht]
      have h_pos_le : (D.a / (P_aux : ℝ) ^ t - D.b)⁺ ≤ (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ := by
        rw [posPart_def, posPart_def]
        exact max_le_max_right 0 (sub_le_sub_left h_o_le_b _)
      have h_diff_nn : 0 ≤ (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺ := by
        linarith
      have h_kB_nn : 0 ≤ β v t * (D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺)) := by
        exact mul_nonneg (hβ0 v t) (by positivity)
      have h_sub_le :
          (if (P_aux : ZMod P.q₀) ^ t = 1 then
            #D.bPlaces * η v t *
              ((D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺)
           else 0) ≤
            #D.aPlaces * β v t *
              ((D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺) := by
        split_ifs
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul h_card_le (hη_le_β v t) (hη0 v t) (Nat.cast_nonneg _)) h_diff_nn
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hβ0 v t)) h_diff_nn
      linarith
    rw [auxPrimeClippedCharge, tsum_eq_sum (s := Finset.Ico 1 N) h_vanish]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h_single := Finset.single_le_sum
      (f := fun t : ℕ ↦
        if 0 < t then
          β v t * (#D.aPlaces * (D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ +
              D.k * (#D.bPlaces * (D.b / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺)) -
            (if (P_aux : ZMod P.q₀) ^ t = 1 then
              #D.bPlaces * η v t *
                ((D.a / (P_aux : ℝ) ^ t - D.a / D.x₁)⁺ - (D.a / (P_aux : ℝ) ^ t - D.b)⁺)
             else 0)
        else 0)
      (fun t ht ↦ le_trans (mul_nonneg (hβ0 v t) (by positivity))
        (h_term_ge t (Finset.mem_Ico.1 ht).1)) h1_mem
    simpa only [pow_one] using (h_term_ge 1 one_pos).trans h_single
  have h_avg_ge :
      ((D.m : ℝ) * #D.aPlaces / (2 * Module.finrank ℚ k)) * (D.a / (P_aux : ℝ) - D.b)⁺ ≤
        avgOverPrimesAbove D_norm P_aux (fun v ↦ auxPrimeClippedCharge D P_aux (β v) (η v)) := by
    have h_mono := avgOverPrimesAbove_mono D_norm P_aux fun v _ ↦ h_ptwise v
    have h_eq :
        (fun v ↦ (D.m : ℝ) * (β v 1 * (#D.aPlaces * (D.a / (P_aux : ℝ) - D.b)⁺))) =
          fun v ↦ ((D.m : ℝ) * (#D.aPlaces * (D.a / (P_aux : ℝ) - D.b)⁺)) * β v 1 := by
      ext v; ring
    rw [h_eq, avgOverPrimesAbove_const_mul] at h_mono
    have h_fac_nn : 0 ≤ (D.m : ℝ) * (#D.aPlaces * (D.a / (P_aux : ℝ) - D.b)⁺) := by positivity
    calc ((D.m : ℝ) * #D.aPlaces / (2 * Module.finrank ℚ k)) * (D.a / (P_aux : ℝ) - D.b)⁺
        = ((D.m : ℝ) * (#D.aPlaces * (D.a / (P_aux : ℝ) - D.b)⁺)) *
            (1 / (2 * (Module.finrank ℚ k : ℝ))) := by ring
      _ ≤ ((D.m : ℝ) * (#D.aPlaces * (D.a / (P_aux : ℝ) - D.b)⁺)) *
            avgOverPrimesAbove D_norm P_aux (fun v ↦ β v 1) :=
          mul_le_mul_of_nonneg_left h_avg1 h_fac_nn
      _ ≤ avgOverPrimesAbove D_norm P_aux (fun v ↦ auxPrimeClippedCharge D P_aux (β v) (η v)) :=
          h_mono
  have h_log_nn : 0 ≤ Real.log P_aux := Real.log_nonneg (mod_cast hP.out.one_le)
  exact (auxPrime_omission_exceeds_errorUnit D hP_le).trans_le
    (mul_le_mul_of_nonneg_right h_avg_ge h_log_nn)

open scoped Classical in
/-- **Unconditional, non-trivial CM-elliptic-curve instance of `HasAuxPrimeGeometricData` for
`k = ℚ` at `P.d` with intrinsic Cartier rate `auxPrimeLocalWeightRate P`** (realizing
`AuxPrimeGeometricData` directly on `P.cmCurve.θ`, zero `HasStandardDataDivisibility` hypothesis,
zero stubs): constructs the ramified `e_w = 2` Appell–Humbert Hessian factorization via
`auxPrime_cmCurve_ramified_hessian`, the per-datum integral resolutions via
`P.exists_jetSeries_map_eq_thetaProd_pow_mul`, and the Frobenius-twisted Gram matrix congruence via
`Parameters.norm_conj_pow_sub_partner_le_of_isConjugatePartner`. -/
theorem hasAuxPrimeGeometricData_rat (P : New.Parameters ℚ) (D : New.Data P)
    (hsrc : D.src = P.ratSourceProfile) :
    HasAuxPrimeGeometricData D ℚ P.basePlace P.d
      (fun _ ↦ (star (D.piMBar : ℂ) * P.periodFactor D.towerExp)⁻¹)
      (auxPrimeLocalWeightRate P) := by
  intro _
  obtain ⟨-, -, hP_cop_q₀⟩ := parameters_d_sq_eq_one_and_pow_ne_neg_one P
  have hP_not_q₁ : ¬P.d ∣ P.q₁ D.towerExp :=
    auxPrime_not_dvd_q₁_of_coprime_q₀ P D.towerExp hP_cop_q₀
  have hP_prime : P.d.Prime := P.d_prime
  have hPm1_pos : (0 : ℝ) < (P.d : ℝ) - 1 := sub_pos.2 (mod_cast hP_prime.one_lt)
  have hP_eq : P.d = (Algebra.norm ℤ P.δ).natAbs := by
    rw [Parameters.d, Ideal.absNorm_span_singleton]
  have hq_eq : primeBelow P.basePlace (p := P.d) = ramifiedPlaceOfDelta hP_eq := by
    have hnot_discr : ¬(P.d : ℤ) ∣ NumberField.discr ℚ :=
      auxPrime_not_dvd_discr_k_of_coprime_q₀ P hP_cop_q₀
    have h_sum : ∑ q ∈ finPlacesAbove ℚ P.d, (q.asIdeal.inertiaDeg ℤ : ℝ) = 1 := by
      simpa [Module.finrank_self] using sum_inertiaDeg_finPlacesAbove_eq_finrank hnot_discr
    have hq_mem : primeBelow P.basePlace (p := P.d) ∈ finPlacesAbove ℚ P.d :=
      (mem_finPlacesAbove_iff hP_prime).2 (natCast_mem_primeBelow P.basePlace)
    have hq₀_mem : ramifiedPlaceOfDelta hP_eq ∈ finPlacesAbove ℚ P.d :=
      ramifiedPlaceOfDelta_mem_finPlacesAbove hP_eq
    by_contra hne
    have h_sub : ({primeBelow P.basePlace (p := P.d), ramifiedPlaceOfDelta hP_eq} :
        Finset (FinPlace ℚ)) ⊆ finPlacesAbove ℚ P.d := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h_ge2 : (2 : ℝ) ≤ ∑ q ∈ finPlacesAbove ℚ P.d, (q.asIdeal.inertiaDeg ℤ : ℝ) := by
      calc (2 : ℝ) = (1 : ℝ) + 1 := by norm_num
        _ ≤ ((primeBelow P.basePlace (p := P.d)).asIdeal.inertiaDeg ℤ : ℝ) +
              ((ramifiedPlaceOfDelta hP_eq).asIdeal.inertiaDeg ℤ : ℝ) := by
            have h1 : 1 ≤ (primeBelow P.basePlace (p := P.d)).asIdeal.inertiaDeg ℤ :=
              Ideal.inertiaDeg_pos (R := ℤ) (q := (primeBelow P.basePlace (p := P.d)).asIdeal)
            have h2 : 1 ≤ (ramifiedPlaceOfDelta hP_eq).asIdeal.inertiaDeg ℤ :=
              Ideal.inertiaDeg_pos (R := ℤ) (q := (ramifiedPlaceOfDelta hP_eq).asIdeal)
            exact add_le_add (mod_cast h1) (mod_cast h2)
        _ = ∑ q ∈ ({primeBelow P.basePlace (p := P.d), ramifiedPlaceOfDelta hP_eq} :
              Finset (FinPlace ℚ)), (q.asIdeal.inertiaDeg ℤ : ℝ) := by
            rw [Finset.sum_pair hne]
        _ ≤ ∑ q ∈ finPlacesAbove ℚ P.d, (q.asIdeal.inertiaDeg ℤ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg h_sub fun _ _ _ ↦ Nat.cast_nonneg _
    linarith
  have hrate_eq : auxPrimeLocalWeightRate P (primeBelow P.basePlace (p := P.d)) =
      1 / (2 * ((P.d : ℝ) - 1)) := by
    rw [hq_eq]
    exact auxPrimeLocalWeightRate_ramifiedPlaceOfDelta P
  obtain ⟨ϖ, c_ram, W, Ξ, hϖ_norm, hΞ_zero, h_theta, hΞ_ram⟩ :=
    auxPrime_cmCurve_ramified_hessian P.cmCurve
  have hpf_ne : P.periodFactor D.towerExp ≠ 0 := by
    intro h0
    have h1 := P.norm_iota_periodFactor_eq_one D.towerExp hP_not_q₁
    rw [h0, map_zero, norm_zero] at h1
    exact zero_ne_one h1
  have hpiM_ne : star (D.piMBar : ℂ) ≠ 0 := by
    have hsq := D.norm_map_star_piMBar_sq (RingEquiv.refl ℂ)
    simp only [RingEquiv.refl_apply] at hsq
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    have hM_pos : (0 : ℝ) < D.M := Nat.cast_pos.2 <|
      Nat.mul_pos (D.levelPrime_prime 0).pos (D.levelPrime_prime 1).pos
    linarith
  have h_scale_eq :
      (fun τ : D.Φ ↦ (star (D.piMBar : ℂ) * P.periodFactor D.towerExp)⁻¹ *
          D.periodProfile τ) =
        fun _ : D.Φ ↦ (P.areaScale / P.cmPeriod : ℂ) := by
    ext τ
    rw [D.periodProfile_eq_rat hsrc τ, P.jetScale_eq_div D.towerExp (Module.finrank_self ℚ)]
    field_simp [hpiM_ne, hpf_ne]
  refine ⟨{
    Block := Unit
    fintypeBlock := inferInstance
    blockOf := fun _ ↦ ()
    isRamified := fun _ ↦ true
    Row := fun _ ↦ Unit
    fintypeRow := fun _ ↦ inferInstance
    decEqRow := fun _ ↦ inferInstance
    row := fun _ _ ↦ ()
    ϖ := fun _ ↦ ϖ
    ϖ₀ := fun _ _ ↦ ϖ
    hϖ_row := fun _ _ ↦ rfl
    ρ := fun _ ↦ 1 / (2 * ((P.d : ℝ) - 1))
    hϖ := fun _ ↦ hϖ_norm
    hρ_nn := fun _ ↦ by
      have h_eq : 1 / ((P.d : ℝ) - 1) - 1 / (2 * ((P.d : ℝ) - 1)) = 1 / (2 * ((P.d : ℝ) - 1)) := by
        field_simp [hPm1_pos.ne']; ring
      rw [h_eq]; positivity
    hρ_ge := fun _ _ ↦ by
      have h_eq : 1 / ((P.d : ℝ) - 1) - 1 / (2 * ((P.d : ℝ) - 1)) = 1 / (2 * ((P.d : ℝ) - 1)) := by
        field_simp [hPm1_pos.ne']; ring
      rw [h_eq, hrate_eq]
    c_ram := c_ram
    l_unram := fun _ _ ↦ 0
    θ := fun _ ↦ (taylorVia ιₚ P.cmCurve.θ : MvPowerSeries Unit ℂ_[P.d])
    W := fun _ ↦ W
    Ξ := fun _ ↦ Ξ
    ptn := fun _ _ _ ↦ ()
    hΞ_zero := fun _ ↦ hΞ_zero
    h_theta := fun _ ↦ h_theta
    hΞ_ram := fun _ _ ↦ ⟨1, 1, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, hΞ_ram⟩
    hΞ_unram := fun _ hr ↦ by cases hr
    U := fun _ _ e z ↦ if z.2 = P.partner D.towerExp P.d e z.1 then 1 else 0
    h_supp := fun _ _ t z _ _ hU ↦ by
      have hσ : z.2 = P.partner D.towerExp P.d t z.1 := by
        by_contra hne
        exact hU (ite_eq_right hne)
      refine ⟨rfl, ?_, ?_⟩
      · rw [hσ]
        have hcp : P.IsConjugatePartner D.towerExp P.d t z.1 :=
          P.isConjugatePartner_rat (mem_partnerExponents.2 (.inl rfl)) z.1
        have hζ_int : IsIntegralAbove P.d (P.ζ D.towerExp) := fun w _ ↦
          w.valuation_le_one
            ⟨P.ζ D.towerExp, (P.isPrimitiveRoot_zeta).isIntegral
              (Nat.pos_of_ne_zero fun h0 ↦ hP_not_q₁ (h0 ▸ dvd_zero P.d))⟩
        exact (Parameters.norm_conj_pow_sub_partner_le_of_isConjugatePartner hcp hζ_int).trans_lt
          (norm_piPrime_lt_one P.d)
      · intro x
        obtain ⟨n, hn⟩ : ∃ n : ℤ, (x : ℚ) = (n : ℚ) := by
          obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 x.prop
          exact ⟨n, hn.symm⟩
        simp only [hn, map_intCast]
        have h_mod : (P.d : ℤ) ∣ n ^ P.d ^ t - n :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ P.d).1 (by simp [ZMod.pow_card_pow])
        obtain ⟨q, hq⟩ := h_mod
        have h_sub : (n : ℂ_[P.d]) ^ P.d ^ t - (n : ℂ_[P.d]) = (P.d : ℂ_[P.d]) * (q : ℂ_[P.d]) := by
          exact_mod_cast hq
        rw [h_sub, norm_mul, norm_p_eq_inv]
        have hq_le : ‖(q : ℂ_[P.d])‖ ≤ 1 := by
          have : IsIntegral ℤ (q : ℂ) := isIntegral_intCast q
          simpa using norm_le_one_of_isIntegral ιₚ this
        have h_inv_lt : ((P.d : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (mod_cast hP_prime.one_lt)
        exact (mul_le_of_le_one_right (by positivity) hq_le).trans_lt h_inv_lt
    h_rep := fun j _ f hf ↦ by
      obtain ⟨J, _, u, m, h_res, hu_fin, H, hH_mem, h_eq⟩ :=
        P.exists_jetSeries_map_eq_thetaProd_pow_mul (V := D.homX j) (δ := 1) (δc := 1) (N := 1)
          (one_mem _) (fun _ ↦ by simp) one_ne_zero (by simp) hf
      have hu (i : J) (c : D.X (j + 1) × D.X j) : IsIntegralAbove P.d (u i c) :=
        P.isIntegralAbove_of_finiteImage_mem hP_not_q₁ (hu_fin i) c
      let μ (i : J) (x : D.Φ × (D.X (j + 1) × D.X j)) : valRingCp P.d :=
        ⟨daggerForms u i x, P.norm_daggerForms_le_one D.towerExp hu i x⟩
      have hH_int : H.rescale (fun _ : D.Φ × (D.X (j + 1) × D.X j) ↦ ϖ) ∈ seriesToCp.range :=
        P.cmCurve.rescale_mem_range_of_mem_multiSeriesRing (μ := μ)
          (le_of_eq (by rw [hϖ_norm, varpiValuation_self]; congr 1; ring)) hH_mem
      refine ⟨fun _ ↦ J, fun _ ↦ inferInstance, fun _ ↦ μ, fun _ ↦ m, 1, H, ?_, hH_int, ?_⟩
      · intro _ _ e _ _ x y _ _
        change auxPrimePiRam P.d ∣
          ∑ i : J, m i * (μ i x ^ P.d ^ e * μ i y) -
            if x.2 = y.2 then (if y.1 = P.partner D.towerExp P.d e x.1 then 1 else 0) else 0
        refine (auxPrimePiRam_dvd_piPrimeInt P.d).trans ?_
        let ν (i : J) : valRingCp P.d :=
          ⟨ιₚ (Φ (P.partner D.towerExp P.d e x.1) (u i x.2)),
            (hu i x.2).norm_le_one (ιₚ.comp _)⟩
        have h_res_val : ∑ i : J, (m i : valRingCp P.d) * (ν i * μ i y) =
            if x.2 = y.2 then (if y.1 = P.partner D.towerExp P.d e x.1 then 1 else 0) else 0 := by
          apply Subtype.ext
          push_cast
          have hr := congrArg ιₚ (h_res (P.partner D.towerExp P.d e x.1, x.2) y)
          simp only [map_sum, map_mul, map_natCast, apply_ite ιₚ, map_one, map_zero] at hr
          have h_ite : (if (P.partner D.towerExp P.d e x.1, x.2) = y then (1 : ℂ_[P.d]) else 0) =
              ((if x.2 = y.2 then (if y.1 = P.partner D.towerExp P.d e x.1 then
                (1 : valRingCp P.d) else 0) else 0 : valRingCp P.d) : ℂ_[P.d]) := by
            rcases y with ⟨y1, y2⟩
            by_cases h1 : x.2 = y2 <;> by_cases h2 : y1 = P.partner D.towerExp P.d e x.1
            · subst h1; subst h2; simp
            · subst h1; simp only [Prod.mk.injEq, and_true, Ne.symm h2, ↓reduceIte, h2, ZeroMemClass.coe_zero]
            · simp only [Prod.mk.injEq, h1, and_false, ↓reduceIte, ZeroMemClass.coe_zero]
            · simp only [Prod.mk.injEq, h1, and_false, ↓reduceIte, ZeroMemClass.coe_zero]
          simpa only [ν, μ, daggerForms, h_ite] using hr
        rw [← h_res_val, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ ↦ ?_
        have h_step : (m i : valRingCp P.d) * (μ i x ^ P.d ^ e * μ i y) -
            (m i : valRingCp P.d) * (ν i * μ i y) =
            (m i : valRingCp P.d) * (μ i x ^ P.d ^ e - ν i) * μ i y := by ring
        rw [h_step]
        have hcp : P.IsConjugatePartner D.towerExp P.d e x.1 :=
          P.isConjugatePartner_rat (mem_partnerExponents.2 (.inl rfl)) x.1
        have h_congr : piPrimeInt P.d ∣ μ i x ^ P.d ^ e - ν i := by
          rw [piPrimeInt_dvd_iff, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow]
          exact Parameters.norm_conj_pow_sub_partner_le_of_isConjugatePartner hcp (hu i x.2)
        exact (h_congr.mul_left _).mul_right _
      · have h_theta_eq : P.cmCurve.thetaProd (daggerForms u) m =
            ∏ b : Unit, ∏ i : J,
              MvPowerSeries.subst
                (fun _ : Unit ↦ seriesToCp (rowForm (fun _ : D.Φ ↦ ()) (μ i) ()))
                (taylorVia ιₚ P.cmCurve.θ : MvPowerSeries Unit ℂ_[P.d]) ^ m i := by
          rw [Finset.univ_unique, Finset.prod_singleton, CMLattice.thetaProd]
          refine Finset.prod_congr rfl fun i _ ↦ congrArg (· ^ m i) ?_
          have h_rf : seriesToCp (rowForm (fun _ : D.Φ ↦ ()) (μ i) ()) =
              linearSeries (daggerForms u i) := by
            simp only [rowForm, linearSeries, ↓reduceIte, map_sum, seriesToCp_smul,
              MvPowerSeries.map_X, μ]
          rw [PowerSeries.subst, h_rf]
        rw [h_scale_eq, ← Space.jetSeries_eq_jetSeriesPi]
        simp only [map_one, one_mul, pow_one] at h_eq
        rw [h_eq, h_theta_eq, pow_one]
  }⟩

open scoped Pointwise in
/-- **Unconditional `k = ℚ` discharge of `ERH.auxPrimeUpperContract_at_normDelta`** directly from
`P.cmCurve` and `P.localWeight` (ZERO `HasStandardDataDivisibility` hypothesis, ZERO stubs,
exercising the full PR `#1262` ramified Hessian + `HasPairForm` + `AuxPrimeUpperContract` + global
scalar/colength engine end-to-end on `P : New.Parameters ℚ`, together with the direct
`AuxPrimeUpperContract D ℚ P.basePlace P.d (fun q ↦ D.gainAtPlace P.d q)` live-path discharge). -/
theorem auxPrimeUpperContract_at_normDelta_rat (P : New.Parameters ℚ) (D : New.Data P)
    (hsrc : D.src = P.ratSourceProfile) :
    let g_P : New.FinPlace ℚ → ℝ :=
      fun q ↦ auxPrimeClippedCharge D P.d (P.localWeight q) (fun _ ↦ 0)
    (∀ [New.PadicPlace P.d] (τ : D.Φ),
      star (placeOfEmb (ιₚ.comp (Φ τ))) ≠ placeOfEmb (ιₚ.comp (Φ τ))) ∧
    (((⌈auxPrimeCoarseError D + 1⌉₊ : ℕ) : ℝ) * Real.log P.d ≤ D.f * D.a ∧
      (D.f : ℝ) * D.a ≤ D.errorUnit / 2) ∧
    (∀ [New.PadicPlace P.d] (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ),
      IsChainDatum ϑ Ψ → P.d.Coprime ϑ.normQ →
      ∀ φ : D.SourceForm, φ ∈ D.integralSourceForms → φ ∈ D.ramifiedSourceForms →
        GaugeLe 1 ((P.d : ℝ) ^ (auxPrimeCoarseError D - g_P (primeBelow P.basePlace (p := P.d))))
          (compositeLift ϑ Ψ φ)) ∧
    AuxPrimeUpperContract D ℚ P.basePlace P.d g_P ∧
    AuxPrimeUpperContract D ℚ P.basePlace P.d (fun q ↦ D.gainAtPlace P.d q) ∧
    ∃ (c : ℚ) (l : ℕ), c ≠ 0 ∧
      (l : ℝ) * Real.log P.d ≤ (D.errorUnit / 2) * finrank ℂ D.ramifiedSourceForms ∧
      (∀ (y : D.targetForms) (σ : ℂ ≃+* ℂ),
        (D.Θ 1 ((P.basePlace.embedding c) • y)).normSqAt σ ≤
          Real.exp (-2 * avgOverPrimesAbove ℚ P.d g_P * Real.log P.d +
            Real.log |(NumberField.discr ℚ : ℝ)| / finrank ℚ ℚ) *
            (D.Θ 1 y).normSqAt σ) ∧
      (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q], q ≠ P.d → ‖ιₚ (P.basePlace.embedding c)‖ ≤ 1) ∧
      ∀ [PadicPlace P.d],
        let O := ((NormedField.valuation (K := ℂ_[P.d])).comap ιₚ).valuationSubring
        let M : Submodule O D.ramifiedSourceForms :=
          D.integralSourceForms.comap (D.ramifiedSourceForms.subtype.restrictScalars O)
        ∃ S : Submodule O D.ramifiedSourceForms,
          S ≤ M ∧
          ColengthDvd M S ((P.d : O) ^ l) ∧
          ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ),
            IsChainDatum ϑ Ψ → P.d.Coprime ϑ.normQ →
            ∀ φ ∈ S,
              GaugeLe 1 1 ((P.basePlace.embedding c) • compositeLift ϑ Ψ φ.val) := by
  intro g_P
  obtain ⟨-, -, hP_cop_q₀⟩ := parameters_d_sq_eq_one_and_pow_ne_neg_one P
  have hP_prime : P.d.Prime := P.d_prime
  have hP_not_q₁ : ¬P.d ∣ P.q₁ D.towerExp :=
    auxPrime_not_dvd_q₁_of_coprime_q₀ P D.towerExp hP_cop_q₀
  have hd_lt_x₁ : (P.d : ℝ) < D.x₁ := D.lt_of_hasLogBound
  have h_x₁_lt_b2 : D.x₁ < D.b ^ 2 := D.lt_of_hasLogBound
  have hP_not_M : ¬P.d ∣ D.M := by
    intro h
    have hM_eq : D.M = D.levelPrime 0 * D.levelPrime 1 := rfl
    rw [hM_eq] at h
    rcases hP_prime.dvd_mul.1 h with h0 | h1
    · have heq : P.d = D.levelPrime 0 :=
        (Nat.prime_dvd_prime_iff_eq hP_prime (D.levelPrime_prime 0)).1 h0
      have hgt : D.b ^ 2 < (D.levelPrime 0 : ℝ) := (D.levelPrime_mem_Ioo 0).1
      rw [heq] at hd_lt_x₁
      linarith
    · have heq : P.d = D.levelPrime 1 :=
        (Nat.prime_dvd_prime_iff_eq hP_prime (D.levelPrime_prime 1)).1 h1
      have hgt : D.b ^ 2 < (D.levelPrime 1 : ℝ) := (D.levelPrime_mem_Ioo 1).1
      rw [heq] at hd_lt_x₁
      linarith
  have hs_unit : ∀ [New.PadicPlace P.d] (_ : D.Φ),
      ‖ιₚ ((star (D.piMBar : ℂ) * P.periodFactor D.towerExp)⁻¹)‖ = 1 := by
    intro _ _
    rw [map_inv₀, norm_inv, map_mul, norm_mul, P.norm_iota_periodFactor_eq_one D.towerExp hP_not_q₁,
      mul_one]
    have hM_cop : P.d.Coprime D.M := hP_prime.coprime_iff_not_dvd.2 hP_not_M
    have hM_norm : ‖ιₚ (D.M : ℂ)‖ = 1 := by
      simpa only [map_natCast] using hM_cop.norm_natCast_eq_one ℂ_[P.d]
    have hprod : (D.piMBar : ℂ) * star (D.piMBar : ℂ) = (D.M : ℂ) := by
      have hF : (D.piMBar : P.F) * star (D.piMBar : P.F) = (D.M : P.F) := by
        simpa [Data.M, ← coe_star_ringOfIntegers] using
          congrArg ((↑) : 𝓞 P.F → P.F) D.piMBar_mul_star
      have h_st : ((star (D.piMBar : P.F) : P.F) : ℂ) = star (D.piMBar : ℂ) :=
        map_star_complex P.F.val.toRingHom (D.piMBar : P.F)
      have := congrArg (algebraMap P.F ℂ) hF
      simpa [h_st] using this
    have h1 : ‖ιₚ (D.piMBar : ℂ)‖ ≤ 1 :=
      norm_le_one_of_isIntegral ιₚ D.piMBar.prop.algebraMap
    have h2 : ‖ιₚ (star (D.piMBar : ℂ))‖ ≤ 1 := D.norm_star_piMBar_le_one
    have hmul : ‖ιₚ (D.piMBar : ℂ)‖ * ‖ιₚ (star (D.piMBar : ℂ))‖ = 1 := by
      rw [← norm_mul, ← map_mul, hprod, hM_norm]
    have h_eq1 : ‖ιₚ (star (D.piMBar : ℂ))‖ = 1 :=
      le_antisymm h2 (by nlinarith [norm_nonneg (ιₚ (D.piMBar : ℂ)), norm_nonneg (ιₚ (star (D.piMBar : ℂ)))])
    rw [h_eq1, inv_one]
  obtain ⟨h0, h1, h2, h3, h4⟩ :=
    auxPrimeUpperContract_at_normDelta D ℚ P.basePlace
      (fun _ ↦ (star (D.piMBar : ℂ) * P.periodFactor D.towerExp)⁻¹) hs_unit
      (fun q e ↦ P.localWeight q e) (fun _ _ ↦ 0)
      (fun q e ↦ P.localWeight_nonneg q e) (fun q e ↦ P.localWeight_le_one q e)
      (fun _ _ ↦ le_rfl) (auxPrimeLocalWeightRate P)
      (fun q ↦ (auxPrimeLocalWeightRate_eq_tsum_pos P q).le) (hasAuxPrimeGeometricData_rat P D hsrc)
  exact ⟨h0, h1, h2, h3,
    auxPrimeUpperContract_gainAtPlace_of_geometricData D _ hs_unit
      (hasAuxPrimeGeometricData_rat P D hsrc), h4⟩

end ERH

end
