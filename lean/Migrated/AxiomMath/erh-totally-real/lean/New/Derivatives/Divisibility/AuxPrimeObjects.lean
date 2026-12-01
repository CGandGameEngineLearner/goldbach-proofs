import Lib.ClassField.Places.DecompositionCompletion
import Lib.General.NumberTheory.TotallyRealBase
import Lib.Weil.Construction.ThetaJets
import New.Derivatives.Divisibility.Count
import New.Reduction.Data.FieldsAndPlaces

/-!
# Native Tree-Object Constructions for the Auxiliary Prime `P = Norm_{k/ℚ}(δ)` (PR `#1262`)

Constructs all algebraic, `ℂ_P`-scale, Galois, Frobenius, cyclotomic-label, partner-degree,
non-self-conjugacy, block-partition, and splitting-mean inputs of PR `#1262`
(`auxiliary-upper-assembly.md`) directly on the tree's own objects (`Parameters k`, `D.Φ`,
`δ : 𝓞 k`, `finPlacesAbove k P_aux`, `ℂ_[P_aux]`):

1. **Unconditional `ℂ_[P_aux]` common-modulus scales:** `auxPrimePiRam`, `auxPrimeCommonKappa`,
   `auxPrimeClassScale`, `auxPrimeLocalMod`, satisfying
   `‖κ * P_aux‖ = P_aux ^ (-1 / (P_aux - 1))` and
   `‖(c_cls r * κ) * piMod r‖ = P_aux ^ (-1 / (P_aux - 1))` unconditionally for every prime `P_aux`.
2. **Norm congruence at `P = Norm_{k/ℚ}(δ)` (PR `#1262` §1 eq. (1)):**
   `norm_natAbs_eq_pow_zmod_of_dvd_sub`, `norm_pow_ne_neg_one_zmod_of_dvd_sub`,
   `auxPrime_not_dvd_q₁_of_coprime_q₀`, `auxPrime_not_dvd_discr_k_of_coprime_q₀`.
3. **Unconditional cyclotomic-label, Frobenius-partner, non-self-conjugacy, and block-partition
   theorems on `Parameters k`:**
   `auxPrime_placeClass_eq_of_frobCongr` (derives `placeClass σ = -P^t * placeClass τ` from the
   mod-`m_{ℂ_P}` Frobenius congruence on `P.ζ s`), `auxPrime_placeRow_eq_of_frobCongr` (derives
   uniqueness of `placeRow σ` from `P_aux ∤ discr k` via
   `ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr`), `auxPrime_card_frobPartners_le_two`
   (proves `≤ 2` Frobenius partners per `(τ, t)`), `auxPrime_star_placeOfEmb_ne` (proves
   `star v ≠ v` for every `v ∣ P_aux` of `P.E s`), and `auxPrimeBlockOf` (canonical conjugate-pair
   block partition giving disjoint first coordinates).
4. **Unconditional splitting-mean place data on `W = finPlacesAbove k P_aux`:**
   `ramifiedPlaceOfDelta` (the actual degree-1 prime `(δ)` of `k`),
   `ramifiedPlaceOfDelta_mem_finPlacesAbove`, `inertiaDeg_ramifiedPlaceOfDelta`, and
   `sum_inertiaDeg_finPlacesAbove_eq_finrank`.
5. **Ramified `e_w = 2` Appell–Humbert Hessian expansion, `embValRing`-span closure, CM elliptic
   curve discharge, and intrinsic local Cartier rate:** `frobeniusArtinSeries`,
   `ramifiedHessianCoeff`, `dvd_sub_varietySum_of_ramifiedHessian`, `auxPrime_rep_of_span_embValRing`,
   `auxPrime_cmCurve_ramified_hessian`, and `auxPrimeLocalWeightRate`.

### Superseded transitional declarations (`lead-c` 2026-11-26 21:27 UTC #2)
All six transitional auxiliary-prime block declarations removed in `8858e76ef76` / `762562fb12f`
are strictly superseded on `Main.lean`'s live proof path as follows:
* `ERH.AuxPrimeTameBlockData`, `ERH.AuxPrimeNativeBlockData`, `ERH.HasAuxPrimeTameBlocks`, and
  `ERH.HasAuxPrimeNativeBlocks` → strictly superseded by ONE unified `ERH.AuxPrimeGeometricData` /
  `ERH.HasAuxPrimeGeometricData` (`New/Reduction/ShortAndEnough.lean`), its principal-line
  constructor `ERH.AuxPrimeGeometricData.of_principalLine_generators`, and this module's
  unconditional scale/Frobenius/block constructions (`auxPrimeCommonKappa`, `auxPrimeClassScale`,
  `auxPrimeLocalMod`, `auxPrime_placeClass_eq_of_frobCongr`, `auxPrime_card_frobPartners_le_two`,
  `auxPrimeBlockOf`, `dvd_sub_varietySum_of_ramifiedHessian`, `auxPrime_rep_of_span_embValRing`),
  which also allow per-datum frames `(J_f, μ_f, m_f)` rather than forcing an `f`-independent
  principal-line frame;
* `ERH.auxPrimeCoarseError_gaugeLe_of_principalLine_pairPattern` → strictly superseded by
  `ERH.auxPrimeCoarseError_gaugeLe_of_hasPairForm`
  (`New/UpperBound/Divisibility/LocalDivisibility.lean`, accepting arbitrary per-datum `HasPairForm`
  directly, with the principal-line special case recovered in one line via
  `HasPairForm.of_prod_pow_mul`);
* `ERH.auxPrimeUpperContract_of_tameBlocks` → strictly superseded by
  `ERH.auxPrimeCoarseError_gaugeLe_of_geometricData` (`ShortAndEnough.lean`) +
  `ERH.auxPrimeUpperContract_of_coarse_bound` (`LocalDivisibility.lean`) +
  `ERH.auxPrimeUpperContract_at_normDelta` (`ShortAndEnough.lean`, consumed live on `Main.lean`
  through `New.Data.auxPrimeUpperContract_main` → `New.Data.divisibilityError`).
-/

noncomputable section

namespace ERH

open Finset Module NumberField New New.Parameters
open scoped Classical NumberField

/-! ## 1. Unconditional `ℂ_[P_aux]` common-modulus scales -/

section PadicScales

variable (P_aux : ℕ) [hP : Fact P_aux.Prime]

/-- Unconditional square root `π_ram ∈ valRingCp P_aux` of `P_aux` (`π_ram ^ 2 = P_aux`,
`v(π_ram) = 1 / 2`) for `e_w = 2` ramified blocks above `(δ)`. -/
def auxPrimePiRam : valRingCp P_aux :=
  ((Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ_[P_aux]).exists_pow_eq 2
    (P_aux : valRingCp P_aux)).choose

lemma auxPrimePiRam_sq : auxPrimePiRam P_aux ^ 2 = (P_aux : valRingCp P_aux) :=
  ((Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ_[P_aux]).exists_pow_eq 2
    (P_aux : valRingCp P_aux)).choose_spec

lemma auxPrimePiRam_dvd : auxPrimePiRam P_aux ∣ (P_aux : valRingCp P_aux) :=
  ⟨auxPrimePiRam P_aux, by rw [← sq, auxPrimePiRam_sq]⟩

private def auxPrimeThetaRoot : valRingCp P_aux :=
  haveI : NeZero (P_aux - 1) := ⟨(Nat.sub_pos_of_lt hP.out.one_lt).ne'⟩
  ((Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ_[P_aux]).exists_pow_eq (P_aux - 1)
    (P_aux : valRingCp P_aux)).choose

private lemma auxPrimeThetaRoot_pow :
    auxPrimeThetaRoot P_aux ^ (P_aux - 1) = (P_aux : valRingCp P_aux) := by
  have : NeZero (P_aux - 1) := ⟨(Nat.sub_pos_of_lt hP.out.one_lt).ne'⟩
  exact ((Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ_[P_aux]).exists_pow_eq (P_aux - 1)
    (P_aux : valRingCp P_aux)).choose_spec

private lemma norm_auxPrimeThetaRoot :
    ‖(auxPrimeThetaRoot P_aux : ℂ_[P_aux])‖ =
      (P_aux : ℝ) ^ (-(1 / ((P_aux : ℝ) - 1)) : ℝ) := by
  have hP_pos : (0 : ℝ) < P_aux := Nat.cast_pos.2 hP.out.pos
  have hPm1_pos : 0 < P_aux - 1 := Nat.sub_pos_of_lt hP.out.one_lt
  have hPm1_ne : (P_aux - 1 : ℕ) ≠ 0 := hPm1_pos.ne'
  have h_pow : ‖(auxPrimeThetaRoot P_aux : ℂ_[P_aux])‖ ^ (P_aux - 1) = (P_aux : ℝ)⁻¹ := by
    rw [← norm_pow, ← Subring.coe_pow, auxPrimeThetaRoot_pow, Subring.coe_natCast, norm_p_eq_inv]
  have h_rhs_pow : ((P_aux : ℝ) ^ (-(1 / ((P_aux : ℝ) - 1)) : ℝ)) ^ (P_aux - 1) = (P_aux : ℝ)⁻¹ := by
    rw [← Real.rpow_mul_natCast hP_pos.le, Nat.cast_sub hP.out.one_le, Nat.cast_one]
    have h_ne : (P_aux : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (mod_cast hP.out.ne_one)
    rw [show -(1 / ((P_aux : ℝ) - 1)) * ((P_aux : ℝ) - 1) = -1 by field_simp [h_ne],
      Real.rpow_neg_one]
  exact pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hP_pos.le _) hPm1_ne |>.1
    (h_pow.trans h_rhs_pow.symm)

/-- Unconditional common-modulus exponent scale `κ ∈ ℂ_[P_aux]` with `v(κ) = 1 / (P_aux - 1) - 1`,
so `‖κ * P_aux‖ = P_aux ^ (-1 / (P_aux - 1))` (PR `#1262` §3). -/
def auxPrimeCommonKappa : ℂ_[P_aux] :=
  (auxPrimeThetaRoot P_aux : ℂ_[P_aux]) / (P_aux : ℂ_[P_aux])

/-- Unconditional ramification-class scaling factor `c_cls : Bool → valRingCp P_aux`
(`true ↦ π_ram` for `e_w = 2`, `false ↦ 1` for `e_w = 1`). -/
def auxPrimeClassScale : Bool → valRingCp P_aux
  | true => auxPrimePiRam P_aux
  | false => 1

/-- Unconditional per-class local uniformizer modulus `piMod : Bool → valRingCp P_aux`
(`true ↦ π_ram` for `e_w = 2`, `false ↦ P_aux` for `e_w = 1`). -/
def auxPrimeLocalMod : Bool → valRingCp P_aux
  | true => auxPrimePiRam P_aux
  | false => (P_aux : valRingCp P_aux)

lemma auxPrimeLocalMod_dvd (r : Bool) : auxPrimeLocalMod P_aux r ∣ (P_aux : valRingCp P_aux) := by
  cases r with
  | true => exact auxPrimePiRam_dvd P_aux
  | false => exact dvd_refl _

lemma norm_auxPrimeCommonKappa_mul_p :
    ‖auxPrimeCommonKappa P_aux * (P_aux : valRingCp P_aux)‖ =
      (P_aux : ℝ) ^ (-(1 / ((P_aux : ℝ) - 1)) : ℝ) := by
  have hP_ne : (P_aux : ℂ_[P_aux]) ≠ 0 := Nat.cast_ne_zero.2 hP.out.ne_zero
  rw [auxPrimeCommonKappa, Subring.coe_natCast, div_mul_cancel₀ _ hP_ne]
  exact norm_auxPrimeThetaRoot P_aux

lemma norm_auxPrimeClassScale_mul_kappa_mul_localMod (r : Bool) :
    ‖((auxPrimeClassScale P_aux r : ℂ_[P_aux]) * auxPrimeCommonKappa P_aux) *
        (auxPrimeLocalMod P_aux r : ℂ_[P_aux])‖ =
      (P_aux : ℝ) ^ (-(1 / ((P_aux : ℝ) - 1)) : ℝ) := by
  cases r with
  | true =>
    have h_eq :
        ((auxPrimePiRam P_aux : ℂ_[P_aux]) * auxPrimeCommonKappa P_aux) *
            (auxPrimePiRam P_aux : ℂ_[P_aux]) =
          auxPrimeCommonKappa P_aux * (P_aux : valRingCp P_aux) := by
      have hsq : ((auxPrimePiRam P_aux : ℂ_[P_aux]) * (auxPrimePiRam P_aux : ℂ_[P_aux])) =
          ((P_aux : valRingCp P_aux) : ℂ_[P_aux]) := by
        rw [← sq, ← Subring.coe_pow, auxPrimePiRam_sq]
      calc _ = auxPrimeCommonKappa P_aux *
              ((auxPrimePiRam P_aux : ℂ_[P_aux]) * (auxPrimePiRam P_aux : ℂ_[P_aux])) := by ring
        _ = auxPrimeCommonKappa P_aux * (P_aux : valRingCp P_aux) := by rw [hsq]
    simpa only [auxPrimeClassScale, auxPrimeLocalMod, h_eq] using
      norm_auxPrimeCommonKappa_mul_p P_aux
  | false =>
    simpa [auxPrimeClassScale, auxPrimeLocalMod] using norm_auxPrimeCommonKappa_mul_p P_aux

end PadicScales

/-! ## 2. Norm congruence, coprimality, and unramifiedness at `P = Norm_{k/ℚ}(δ)` -/

section NormCongruence

/-- **Norm congruence for `δ ≡ c (mod q₀ 𝓞_k)` (PR `#1262` §1 eq. (1)).**
If `δ : 𝓞 k` satisfies `0 < Algebra.norm ℤ δ` and `(q₀ : 𝓞 k) ∣ δ - (c : 𝓞 k)`, then
`((Algebra.norm ℤ δ).natAbs : ZMod q₀) = (c : ZMod q₀) ^ Module.finrank ℚ k`. -/
lemma norm_natAbs_eq_pow_zmod_of_dvd_sub
    {k : Type} [Field k] [NumberField k] {q₀ c : ℕ} {δ : 𝓞 k}
    (h_pos : 0 < Algebra.norm ℤ δ) (h_dvd : (q₀ : 𝓞 k) ∣ δ - (c : 𝓞 k)) :
    ((Algebra.norm ℤ δ).natAbs : ZMod q₀) = (c : ZMod q₀) ^ Module.finrank ℚ k := by
  obtain ⟨η, hη⟩ := h_dvd
  have hδ : δ = (c : 𝓞 k) + (q₀ : 𝓞 k) * η := eq_add_of_sub_eq' hη
  have h_abs : ((Algebra.norm ℤ δ).natAbs : ℤ) = Algebra.norm ℤ δ := Int.natAbs_of_nonneg h_pos.le
  rw [show ((Algebra.norm ℤ δ).natAbs : ZMod q₀) = (Algebra.norm ℤ δ : ZMod q₀) by
    rw [← Int.cast_natCast, h_abs]]
  let b := NumberField.RingOfIntegers.basis k
  rw [Algebra.norm_eq_matrix_det b δ]
  change (Int.castRingHom (ZMod q₀)) (Algebra.leftMulMatrix b δ).det = _
  rw [RingHom.map_det]
  have h_mat : (Int.castRingHom (ZMod q₀)).mapMatrix (Algebra.leftMulMatrix b δ) =
      Matrix.diagonal (fun _ ↦ (c : ZMod q₀)) := by
    have h_lin : Algebra.leftMulMatrix b δ =
        (c : Matrix _ _ ℤ) + (q₀ : Matrix _ _ ℤ) * Algebra.leftMulMatrix b η := by
      rw [hδ, map_add, map_mul, map_natCast, map_natCast]
    rw [h_lin, map_add, map_mul, map_natCast, map_natCast]
    have hq0 : (q₀ : Matrix (Free.ChooseBasisIndex ℤ (𝓞 k)) (Free.ChooseBasisIndex ℤ (𝓞 k))
        (ZMod q₀)) = 0 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.natCast_apply, hij, ZMod.natCast_self]
    rw [hq0, zero_mul, add_zero]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.natCast_apply, hij]
  rw [h_mat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    ← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank k]

/-- **PR `#1262` §1 eq. (1) directly on `P : New.Parameters k` (`P.d = Nm(P.δ)`):**
From `P.q₀_dvd_and_not_dvd` (`q₀ ∣ 2 (δ + 1)` in `𝓞 k` and `¬q₀ ∣ P.d + 1`) and
`P.eight_dvd_δ_add_one`, we get `(P.q₀ : 𝓞 k) ∣ P.δ ^ 2 - 1`, hence by
`norm_natAbs_eq_pow_zmod_of_dvd_sub`:
1. `(P.d : ZMod P.q₀) ^ 2 = 1`,
2. `(P.d : ZMod P.q₀) ^ t ≠ -1` for EVERY `t : ℕ` (including `t = 0`), and
3. `P.d.Coprime P.q₀`. -/
lemma parameters_d_sq_eq_one_and_pow_ne_neg_one
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) :
    (P.d : ZMod P.q₀) ^ 2 = 1 ∧
      (∀ t : ℕ, (P.d : ZMod P.q₀) ^ t ≠ -1) ∧
      P.d.Coprime P.q₀ := by
  have hq₀_pos : 0 < P.q₀ := NeZero.pos P.q₀
  have h4 : 4 ∣ P.q₀ := (by norm_num : 4 ∣ 18480).trans P.dvd_18480
  have hd_eq : P.d = (Algebra.norm ℤ P.δ).natAbs := by
    rw [Parameters.d, Ideal.absNorm_span_singleton]
  have h_norm_ne : Algebra.norm ℤ P.δ ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero] at hd_eq
    exact P.d_prime.ne_zero hd_eq
  have h_sq_pos : 0 < Algebra.norm ℤ (P.δ ^ 2) := by
    rw [map_pow]
    exact sq_pos_of_ne_zero h_norm_ne
  have h_two_sub : (2 : 𝓞 k) ∣ P.δ - 1 := by
    obtain ⟨c, hc⟩ := P.eight_dvd_δ_add_one
    refine ⟨4 * c - 1, ?_⟩
    have h1 : P.δ + 1 = 8 * c := hc
    have h2 : P.δ - 1 = (P.δ + 1) - 2 := by ring
    rw [h2, h1]
    ring
  have h_q₀_sq : (P.q₀ : 𝓞 k) ∣ P.δ ^ 2 - (1 : ℕ) := by
    obtain ⟨a, ha⟩ := P.q₀_dvd_and_not_dvd.1
    obtain ⟨b, hb⟩ := h_two_sub
    refine ⟨a * b, ?_⟩
    have h1 : P.δ ^ 2 - (1 : ℕ) = (P.δ + 1) * (P.δ - 1) := by push_cast; ring
    rw [h1, hb]
    calc (P.δ + 1) * (2 * b) = (2 * (P.δ + 1)) * b := by ring
      _ = (P.q₀ * a) * b := by rw [ha]
      _ = P.q₀ * (a * b) := by ring
  have h_sq_mod : (P.d : ZMod P.q₀) ^ 2 = 1 := by
    have h1 := norm_natAbs_eq_pow_zmod_of_dvd_sub (q₀ := P.q₀) (c := 1) h_sq_pos h_q₀_sq
    have h2 : (Algebra.norm ℤ (P.δ ^ 2)).natAbs = P.d ^ 2 := by
      rw [map_pow, Int.natAbs_pow, ← hd_eq]
    rw [h2, Nat.cast_pow, Nat.cast_one, one_pow] at h1
    exact h1
  have h1_ne : (1 : ZMod P.q₀) ≠ -1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod P.q₀) = 0 := by
      have : (1 : ZMod P.q₀) + 1 = 0 := by rw [← sub_neg_eq_add, ← h, sub_self]
      simpa [one_add_one_eq_two] using this
    have hdvd : P.q₀ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P.q₀).1 h2
    have hle : P.q₀ ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have h4le : 4 ≤ P.q₀ := Nat.le_of_dvd hq₀_pos h4
    omega
  have hd_ne : (P.d : ZMod P.q₀) ≠ -1 := by
    intro h
    have h0 : ((P.d + 1 : ℕ) : ZMod P.q₀) = 0 := by
      push_cast; rw [h, neg_add_cancel]
    exact P.q₀_dvd_and_not_dvd.2 ((ZMod.natCast_eq_zero_iff (P.d + 1) P.q₀).1 h0)
  refine ⟨h_sq_mod, fun t ↦ ?_, (ZMod.isUnit_iff_coprime P.d P.q₀).1
    (IsUnit.of_mul_eq_one _ (by rw [← sq, h_sq_mod]))⟩
  rcases Nat.even_or_odd t with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, pow_mul, h_sq_mod, one_pow]
    exact h1_ne
  · rw [pow_succ, pow_mul, h_sq_mod, one_pow, one_mul]
    exact hd_ne

/-- Automatic `¬P_aux ∣ P.q₁ s` from `P_aux.Coprime P.q₀`. -/
lemma auxPrime_not_dvd_q₁_of_coprime_q₀
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) {P_aux : ℕ} [hP : Fact P_aux.Prime]
    (hcop : P_aux.Coprime P.q₀) : ¬P_aux ∣ P.q₁ s := by
  intro h_dvd
  have h_dvd_q₀ : P_aux ∣ P.q₀ := by
    rw [Parameters.q₁] at h_dvd
    rcases hP.out.dvd_mul.1 h_dvd with h | h
    · exact h
    · rw [towerDeg] at h
      rcases hP.out.dvd_mul.1 h with h23 | h2
      · rcases hP.out.dvd_mul.1 h23 with h3a | h3b
        · exact (hP.out.dvd_of_dvd_pow h3a).trans P.three_dvd_q₀
        · exact h3b.trans P.three_dvd_q₀
      · exact (hP.out.dvd_of_dvd_pow h2).trans P.two_dvd_q₀
  exact hP.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl P_aux) h_dvd_q₀)

/-- Automatic `¬(P_aux : ℤ) ∣ NumberField.discr k` from `P_aux.Coprime P.q₀`. -/
lemma auxPrime_not_dvd_discr_k_of_coprime_q₀
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) {P_aux : ℕ} [hP : Fact P_aux.Prime]
    (hcop : P_aux.Coprime P.q₀) : ¬(P_aux : ℤ) ∣ NumberField.discr k := by
  intro h_dvd
  have h_rad : P_aux ∣ discrRad k := (prime_dvd_discrRad_iff k hP.out).2 h_dvd
  have h_q₀ : P_aux ∣ P.q₀ := h_rad.trans P.discrRad_dvd_q₀
  exact hP.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl P_aux) h_q₀)

end NormCongruence

/-! ## 3. Unconditional cyclotomic-label, Frobenius-partner, non-self-conjugacy, & block partition -/

section TreeFrobeniusObjects

/-- Two `q₁`-th roots of unity in `ℂ` whose images under `ιₚ : ℂ →+* ℂ_[P_aux]` are strictly closer
than `1` must be equal whenever `¬P_aux ∣ q₁`. -/
lemma pow_eq_pow_of_norm_sub_lt_one {P_aux q₁ : ℕ} [hP : Fact P_aux.Prime] [PadicPlace P_aux]
    (hq₁_pos : 0 < q₁) (hnot : ¬P_aux ∣ q₁) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q₁)
    {a b : ℕ} (h_lt : ‖ιₚ (ζ ^ a) - ιₚ (ζ ^ b)‖ < 1) :
    ζ ^ a = ζ ^ b := by
  by_contra hne
  have h_prim_cp : IsPrimitiveRoot (ιₚ ζ) q₁ := hζ.map_of_injective ιₚ.injective
  have h_ne_cp : ιₚ ζ ^ a ≠ ιₚ ζ ^ b := fun h ↦
    hne (ιₚ.injective (by simpa only [map_pow] using h))
  let w : ℂ_[P_aux] := ιₚ ζ ^ a * (ιₚ ζ ^ b)⁻¹
  have h_unit_pow (k : ℕ) : ‖ιₚ ζ ^ k‖ = 1 := by
    have hpow : ‖ιₚ ζ ^ k‖ ^ q₁ = 1 := by
      rw [← norm_pow, ← pow_mul, mul_comm, pow_mul, h_prim_cp.pow_eq_one, one_pow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq₁_pos.ne').1 hpow
  have hb_ne : ιₚ ζ ^ b ≠ 0 := norm_ne_zero_iff.1 (by rw [h_unit_pow]; exact one_ne_zero)
  have hw_ne : w ≠ 1 := fun hw1 ↦ h_ne_cp (by
    have := congrArg (· * ιₚ ζ ^ b) hw1
    simpa [w, inv_mul_cancel_right₀ hb_ne] using this)
  have hw_pow : w ^ q₁ = 1 := by
    dsimp only [w]
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a q₁, mul_comm b q₁, pow_mul, pow_mul,
      h_prim_cp.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_mul, norm_inv, h_unit_pow, h_unit_pow, inv_one, mul_one]
  have hw_sub_lt : ‖w - 1‖ < 1 := by
    have h_eq : w - 1 = (ιₚ (ζ ^ a) - ιₚ (ζ ^ b)) * (ιₚ ζ ^ b)⁻¹ := by
      rw [map_pow, map_pow, sub_mul, mul_inv_cancel₀ hb_ne]
    rw [h_eq, norm_mul, norm_inv, h_unit_pow, inv_one, mul_one]
    exact h_lt
  -- `∑_{j < q₁} w^j = 0`, so `-(q₁ : ℂ_[P_aux]) = ∑_{j < q₁} (w^j - 1)` has norm `< 1`.
  have h_geom_zero : ∑ j ∈ Finset.range q₁, w ^ j = 0 := by
    have h1 := geom_sum_mul w q₁
    rw [hw_pow, sub_self] at h1
    exact (mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hw_ne)
  have h_neg_q₁ : -(q₁ : ℂ_[P_aux]) = ∑ j ∈ Finset.range q₁, (w ^ j - 1) := by
    rw [Finset.sum_sub_distrib, h_geom_zero, zero_sub, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  have h_sum_le_of {s : Finset ℕ} {f : ℕ → ℂ_[P_aux]} {B : ℝ} (hB : 0 ≤ B)
      (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
    induction s using Finset.induction_on with
    | empty => simpa using hB
    | insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hf x (Finset.mem_insert_self x s))
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
  have h_term_le (j : ℕ) : ‖w ^ j - 1‖ ≤ ‖w - 1‖ := by
    rw [← geom_sum_mul w j, norm_mul]
    have h_sum_le : ‖∑ i ∈ Finset.range j, w ^ i‖ ≤ 1 :=
      h_sum_le_of zero_le_one fun i _ ↦ by rw [norm_pow, hw_norm, one_pow]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h_sum_le (norm_nonneg (w - 1))
  have h_norm_q₁_lt : ‖(q₁ : ℂ_[P_aux])‖ < 1 := by
    rw [← norm_neg, h_neg_q₁]
    exact (h_sum_le_of (norm_nonneg (w - 1)) fun j _ ↦ h_term_le j).trans_lt hw_sub_lt
  have h_norm_q₁_eq : ‖(q₁ : ℂ_[P_aux])‖ = 1 :=
    (hP.out.coprime_iff_not_dvd.2 hnot).norm_natCast_eq_one ℂ_[P_aux]
  linarith

/-- **Unconditional cyclotomic-label law (`h_cls_rel`) on `Parameters k`:**
if two infinite places `τ, σ : P.Φ s` satisfy the mod-`m_{ℂ_P}` Frobenius congruence
`‖ιₚ (conj (Φ τ (P.ζ s))) ^ P_aux ^ t - ιₚ (Φ σ (P.ζ s))‖ < 1` at a prime `P_aux ∤ P.q₁ s`, then
`(P.placeClass h_dvd σ : ZMod P.q₀) = -(P_aux : ZMod P.q₀) ^ t * P.placeClass h_dvd τ`
(and `P.placeCoord s σ = -(P_aux : ZMod (P.q₁ s)) ^ t * P.placeCoord s τ`). -/
lemma auxPrime_placeClass_eq_of_frobCongr
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) {P_aux : ℕ} [hP : Fact P_aux.Prime] [PadicPlace P_aux]
    (hnot : ¬P_aux ∣ P.q₁ s) {τ σ : P.Φ s} {t : ℕ}
    (h_cong : ‖ιₚ (starRingEnd ℂ (Φ τ (P.ζ s))) ^ P_aux ^ t - ιₚ (Φ σ (P.ζ s))‖ < 1) :
    ((P.placeCoord s σ : ZMod (P.q₁ s)) =
        -((P_aux : ZMod (P.q₁ s)) ^ t) * (P.placeCoord s τ : ZMod (P.q₁ s))) ∧
      (P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ : ZMod P.q₀) =
        -((P_aux : ZMod P.q₀) ^ t) *
          (P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) τ : ZMod P.q₀) := by
  have hq₁_pos : 0 < P.q₁ s := NeZero.pos (P.q₁ s)
  have hζ : IsPrimitiveRoot (P.zetaC s) (P.q₁ s) := P.isPrimitiveRoot_zetaC s
  let cτ : ZMod (P.q₁ s) := (P.placeCoord s τ : ZMod (P.q₁ s))
  let cσ : ZMod (P.q₁ s) := (P.placeCoord s σ : ZMod (P.q₁ s))
  let a : ℕ := (-(P_aux : ZMod (P.q₁ s)) ^ t * cτ).val
  let b : ℕ := cσ.val
  have h_pow_iff (u v : ℕ) : P.zetaC s ^ u = P.zetaC s ^ v ↔ u ≡ v [MOD P.q₁ s] := by
    rw [(hζ.isOfFinOrder hq₁_pos.ne').pow_eq_pow_iff_modEq, ← hζ.eq_orderOf]
  have h_lhs : starRingEnd ℂ (Φ τ (P.ζ s)) ^ P_aux ^ t = P.zetaC s ^ a := by
    rw [P.phi_zeta_eq_zetaC_pow s τ, map_pow]
    have h_conj : starRingEnd ℂ (P.zetaC s) = P.zetaC s ^ (P.q₁ s - 1) := by
      have h_mul : starRingEnd ℂ (P.zetaC s) * P.zetaC s = 1 := by
        have h_n : ‖P.zetaC s‖ = 1 := hζ.norm'_eq_one hq₁_pos.ne'
        rw [Complex.conj_mul', h_n]
        simp
      have h_mul2 : P.zetaC s ^ (P.q₁ s - 1) * P.zetaC s = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hq₁_pos, hζ.pow_eq_one]
      exact mul_right_cancel₀ (hζ.ne_zero hq₁_pos.ne') (h_mul.trans h_mul2.symm)
    rw [h_conj, ← pow_mul, ← pow_mul, h_pow_iff, ← ZMod.natCast_eq_natCast_iff]
    push_cast
    have h_m1 : ((P.q₁ s - 1 : ℕ) : ZMod (P.q₁ s)) = -1 := by
      rw [Nat.cast_sub hq₁_pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [h_m1, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have h_rhs : Φ σ (P.ζ s) = P.zetaC s ^ b := P.phi_zeta_eq_zetaC_pow s σ
  have h_lt' : ‖ιₚ (P.zetaC s ^ a) - ιₚ (P.zetaC s ^ b)‖ < 1 := by
    rw [← h_lhs, ← h_rhs, map_pow]
    exact h_cong
  have h_eq_pow : P.zetaC s ^ a = P.zetaC s ^ b :=
    pow_eq_pow_of_norm_sub_lt_one hq₁_pos hnot hζ h_lt'
  have h_mod : a ≡ b [MOD P.q₁ s] := (h_pow_iff a b).1 h_eq_pow
  have h_coord : cσ = -((P_aux : ZMod (P.q₁ s)) ^ t) * cτ := by
    have h_z : (a : ZMod (P.q₁ s)) = (b : ZMod (P.q₁ s)) :=
      (ZMod.natCast_eq_natCast_iff a b (P.q₁ s)).2 h_mod
    simpa only [a, b, ZMod.natCast_zmod_val] using h_z.symm
  refine ⟨h_coord, ?_⟩
  have h_cast := congrArg (ZMod.castHom (P.q₀.dvd_mul_right (towerDeg s)) (ZMod P.q₀)) h_coord
  rw [map_mul, map_neg, map_pow, map_natCast, ZMod.castHom_apply, ZMod.castHom_apply] at h_cast
  simpa only [Parameters.placeClass, ZMod.unitsMap_val, cσ, cτ] using h_cast

/-- **Unconditional row uniqueness on `Parameters k` (`P_aux ∤ discr k`):**
if two places `σ₁, σ₂ : P.Φ s` both satisfy the mod-`m_{ℂ_P}` Frobenius congruence at `(τ, t)` on
`𝓞 k`, then `P.placeRow s σ₁ = P.placeRow s σ₂`. -/
lemma auxPrime_placeRow_eq_of_frobCongr
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) {P_aux : ℕ} [hP : Fact P_aux.Prime] [PadicPlace P_aux]
    (hnot_discr : ¬(P_aux : ℤ) ∣ NumberField.discr k) {τ σ₁ σ₂ : P.Φ s} {t : ℕ}
    (h₁ : ∀ x : 𝓞 k,
      ‖ιₚ (Φ τ (algebraMap k (P.E s) x)) ^ P_aux ^ t -
        ιₚ (Φ σ₁ (algebraMap k (P.E s) x))‖ < 1)
    (h₂ : ∀ x : 𝓞 k,
      ‖ιₚ (Φ τ (algebraMap k (P.E s) x)) ^ P_aux ^ t -
        ιₚ (Φ σ₂ (algebraMap k (P.E s) x))‖ < 1) :
    P.placeRow s σ₁ = P.placeRow s σ₂ := by
  let A : ValuationSubring ℂ_[P_aux] := (NormedField.valuation (K := ℂ_[P_aux])).valuationSubring
  have hA_iff (z : ℂ_[P_aux]) : A.valuation z < 1 ↔ ‖z‖ < 1 := by
    have h_eqv := (NormedField.valuation (K := ℂ_[P_aux])).isEquiv_valuation_valuationSubring
    rw [← not_le, ← map_one A.valuation, ← h_eqv 1 z, map_one, not_le, NormedField.valuation_apply]
    exact Iff.rfl
  have hA : A.valuation (P_aux : ℂ_[P_aux]) < 1 := by
    rw [hA_iff, norm_p_eq_inv]
    exact inv_lt_one_of_one_lt₀ (mod_cast hP.out.one_lt)
  let e₁ : k →+* ℂ_[P_aux] := ιₚ.comp ((Φ σ₁).comp (algebraMap k (P.E s)))
  let e₂ : k →+* ℂ_[P_aux] := ιₚ.comp ((Φ σ₂).comp (algebraMap k (P.E s)))
  have h_eq_emb : e₁ = e₂ :=
    ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr hA hnot_discr fun x ↦ by
      rw [hA_iff]
      have h_split : e₁ x - e₂ x =
          (ιₚ (Φ τ (algebraMap k (P.E s) x)) ^ P_aux ^ t - e₂ x) -
            (ιₚ (Φ τ (algebraMap k (P.E s) x)) ^ P_aux ^ t - e₁ x) := by ring
      rw [h_split, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (h₂ x) (by rw [norm_neg]; exact h₁ x))
  have h_eq_C : (Φ σ₁).comp (algebraMap k (P.E s)) = (Φ σ₂).comp (algebraMap k (P.E s)) := by
    ext x
    exact ιₚ.injective (RingHom.congr_fun h_eq_emb x)
  rw [Parameters.placeRow, Parameters.placeRow, ← PlaceEmbedding.mk_Φ σ₁,
    ← PlaceEmbedding.mk_Φ σ₂, InfinitePlace.comap_mk, InfinitePlace.comap_mk, h_eq_C]

/-- **Unconditional partner-degree bound (`≤ 1 ≤ 2`, discharging `h_deg` on `Parameters k`):**
for fixed `(τ, t)` and `P_aux` coprime to `P.q₀` (hence `P_aux ∤ P.q₁ s` and `P_aux ∤ discr k`), at
most `1` (hence `≤ 2`) place `σ : P.Φ s` satisfies the mod-`m_{ℂ_P}` Frobenius congruence on `P.ζ s`
and `𝓞 k`. -/
lemma auxPrime_card_frobPartners_le_two
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) {P_aux : ℕ} [hP : Fact P_aux.Prime] [PadicPlace P_aux]
    (hcop : P_aux.Coprime P.q₀) (τ : P.Φ s) (t : ℕ) :
    (Finset.univ.filter fun σ : P.Φ s ↦
      ‖ιₚ (starRingEnd ℂ (Φ τ (P.ζ s))) ^ P_aux ^ t - ιₚ (Φ σ (P.ζ s))‖ < 1 ∧
      ∀ x : 𝓞 k,
        ‖ιₚ (Φ τ (algebraMap k (P.E s) x)) ^ P_aux ^ t -
          ιₚ (Φ σ (algebraMap k (P.E s) x))‖ < 1).card ≤ 2 := by
  have hnot_q₁ := auxPrime_not_dvd_q₁_of_coprime_q₀ P s hcop
  have hnot_discr := auxPrime_not_dvd_discr_k_of_coprime_q₀ P hcop
  have h_sub :
      (Finset.univ.filter fun σ : P.Φ s ↦
        ‖ιₚ (starRingEnd ℂ (Φ τ (P.ζ s))) ^ P_aux ^ t - ιₚ (Φ σ (P.ζ s))‖ < 1 ∧
        ∀ x : 𝓞 k,
          ‖ιₚ (Φ τ (algebraMap k (P.E s) x)) ^ P_aux ^ t -
            ιₚ (Φ σ (algebraMap k (P.E s) x))‖ < 1).card ≤ 1 := by
    refine Finset.card_le_one.2 fun σ₁ h₁ σ₂ h₂ ↦ ?_
    obtain ⟨hζ₁, hk₁⟩ := (Finset.mem_filter.1 h₁).2
    obtain ⟨hζ₂, hk₂⟩ := (Finset.mem_filter.1 h₂).2
    have h_row : P.placeRow s σ₁ = P.placeRow s σ₂ :=
      auxPrime_placeRow_eq_of_frobCongr P s hnot_discr hk₁ hk₂
    have hc₁ := (auxPrime_placeClass_eq_of_frobCongr P s hnot_q₁ hζ₁).1
    have hc₂ := (auxPrime_placeClass_eq_of_frobCongr P s hnot_q₁ hζ₂).1
    have h_coord : P.placeCoord s σ₁ = P.placeCoord s σ₂ :=
      Units.ext (hc₁.trans hc₂.symm)
    exact P.placeRow_placeCoord_injective s (Prod.ext h_row h_coord)
  exact h_sub.trans (by norm_num)

/-- **Unconditional non-self-conjugacy at `P_aux` (PR `#1262` §1):**
if `P_aux.Coprime P.q₀` and `∀ t, (P_aux : ZMod P.q₀) ^ t ≠ -1`, then EVERY finite place of `P.E s`
above `P_aux` is distinct from its complex conjugate
(`star (placeOfEmb (ιₚ ∘ Φ τ)) ≠ placeOfEmb (ιₚ ∘ Φ τ)`). -/
lemma auxPrime_star_placeOfEmb_ne
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) {P_aux : ℕ} [hP : Fact P_aux.Prime] [PadicPlace P_aux]
    (hcop : P_aux.Coprime P.q₀) (hP_pow_ne : ∀ t : ℕ, (P_aux : ZMod P.q₀) ^ t ≠ -1)
    (τ : P.Φ s) :
    star (placeOfEmb (ιₚ.comp (Φ τ))) ≠ placeOfEmb (ιₚ.comp (Φ τ)) := by
  intro h_eq
  set l : FinPlace (P.E s) := placeOfEmb (ιₚ.comp (Φ τ))
  have h_star_mem : ∀ x : 𝓞 (P.E s), x ∈ l.asIdeal → star x ∈ l.asIdeal := fun x hx ↦ by
    have : star x ∈ (star l).asIdeal := mem_star_place.2 (by simpa using hx)
    rwa [h_eq] at this
  -- Lift `P.ζ s ^ towerDeg s` (a primitive `q₀`-th root of unity) to `𝓞 (P.E s)`.
  have hq₁_pos : 0 < P.q₁ s := NeZero.pos (P.q₁ s)
  let ζ₀ : 𝓞 (P.E s) :=
    ⟨P.ζ s ^ towerDeg s, (P.isPrimitiveRoot_zeta (s := s)).isIntegral hq₁_pos |>.pow _⟩
  have hζ₀_prim : IsPrimitiveRoot (ζ₀ : P.E s) P.q₀ := by
    have h1 := P.isPrimitiveRoot_zeta (s := s)
    have h_pos : 0 < towerDeg s := by rw [towerDeg]; positivity
    have h' := h1.pow_of_dvd h_pos.ne' (dvd_mul_left (towerDeg s) P.q₀)
    rwa [show P.q₁ s / towerDeg s = P.q₀ from Nat.mul_div_cancel P.q₀ h_pos] at h'
  -- The residue field `K_l := 𝓞 (P.E s) ⧸ l.asIdeal` is a field of characteristic `P_aux`.
  let K_l := 𝓞 (P.E s) ⧸ l.asIdeal
  have : l.asIdeal.IsMaximal := l.isMaximal
  have h_p_mem : (P_aux : 𝓞 (P.E s)) ∈ l.asIdeal := natCast_mem_placeOfEmb (ιₚ.comp (Φ τ))
  have h_char : CharP K_l P_aux := by
    refine ⟨fun n ↦ ?_⟩
    change Ideal.Quotient.mk l.asIdeal (n : 𝓞 (P.E s)) = 0 ↔ P_aux ∣ n
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hn
      by_contra hnot
      have hcop_n : Nat.Coprime P_aux n := hP.out.coprime_iff_not_dvd.2 hnot
      have hab : (1 : ℤ) = (P_aux : ℤ) * Nat.gcdA P_aux n + (n : ℤ) * Nat.gcdB P_aux n := by
        simpa [hcop_n.gcd_eq_one] using Nat.gcd_eq_gcd_ab P_aux n
      have h1 : (1 : 𝓞 (P.E s)) ∈ l.asIdeal := by
        have h_cast : (1 : 𝓞 (P.E s)) =
            (P_aux : 𝓞 (P.E s)) * (Nat.gcdA P_aux n : 𝓞 (P.E s)) +
              (n : 𝓞 (P.E s)) * (Nat.gcdB P_aux n : 𝓞 (P.E s)) := by
          have := congrArg (Int.cast (R := 𝓞 (P.E s))) hab
          simpa using this
        rw [h_cast]
        exact l.asIdeal.add_mem (l.asIdeal.mul_mem_right _ h_p_mem) (l.asIdeal.mul_mem_right _ hn)
      exact l.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    · rintro ⟨m, rfl⟩
      rw [Nat.cast_mul]
      exact l.asIdeal.mul_mem_right _ h_p_mem
  have : CharP K_l P_aux := h_char
  let starQ : K_l →+* K_l :=
    Ideal.Quotient.lift l.asIdeal ((Ideal.Quotient.mk l.asIdeal).comp (starRingEnd (𝓞 (P.E s))))
      fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.2 (h_star_mem x hx)
  -- Consider `y = mk l ζ₀ ∈ K_l` and `g(X) = ∏_{j < d} (X - y^(P_aux^j))`, where
  -- `d = orderOf (ZMod.unitOfCoprime P_aux hcop)`. Its coefficients are fixed by Frobenius `x ↦ x^P_aux`,
  -- hence lie in the prime subfield `range (Nat.cast : ℕ → K_l)`, so `starQ` fixes `g`.
  let y : K_l := Ideal.Quotient.mk l.asIdeal ζ₀
  have hy_pow : y ^ P.q₀ = 1 := by
    change Ideal.Quotient.mk l.asIdeal (ζ₀ ^ P.q₀) = Ideal.Quotient.mk l.asIdeal 1
    congr 1
    ext
    push_cast
    exact hζ₀_prim.pow_eq_one
  let uP : (ZMod P.q₀)ˣ := ZMod.unitOfCoprime P_aux hcop
  let d : ℕ := orderOf uP
  have hd_pos : 0 < d := orderOf_pos uP
  have h_pow_d : y ^ (P_aux ^ d) = y := by
    have h_mod : P_aux ^ d ≡ 1 [MOD P.q₀] := by
      have h1 : (uP ^ d : (ZMod P.q₀)ˣ) = 1 := pow_orderOf_eq_one uP
      have h2 := congrArg Units.val h1
      rw [Units.val_pow_eq_pow_val, Units.val_one] at h2
      have h3 : ((P_aux ^ d : ℕ) : ZMod P.q₀) = ((1 : ℕ) : ZMod P.q₀) := by
        simpa [uP, ZMod.coe_unitOfCoprime] using h2
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 h3
    obtain ⟨k, hk⟩ : P.q₀ ∣ P_aux ^ d - 1 := by
      have hge : 1 ≤ P_aux ^ d := Nat.one_le_pow _ _ hP.out.pos
      have h_z : ((P_aux ^ d - 1 : ℕ) : ZMod P.q₀) = 0 := by
        rw [Nat.cast_sub hge, Nat.cast_one]
        have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h_mod
        rw [Nat.cast_one] at this
        rw [this, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).1 h_z
    have hge : 1 ≤ P_aux ^ d := Nat.one_le_pow _ _ hP.out.pos
    have h_eq : P_aux ^ d = P.q₀ * k + 1 := by omega
    rw [h_eq, pow_succ, pow_mul, hy_pow, one_pow, one_mul]
  let g : Polynomial K_l := ∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (y ^ P_aux ^ j))
  have hg_frob : g.map (frobenius K_l P_aux) = g := by
    dsimp only [g]
    rw [Polynomial.map_prod]
    have h_term (j : ℕ) :
        (Polynomial.X - Polynomial.C (y ^ P_aux ^ j)).map (frobenius K_l P_aux) =
          Polynomial.X - Polynomial.C (y ^ P_aux ^ (j + 1)) := by
      simp [frobenius_def, ← pow_mul, pow_succ']
    simp_rw [h_term]
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
    have h_pow_d' : y ^ P_aux ^ (d' + 1) = y := by simpa [hd'] using h_pow_d
    rw [hd', Finset.prod_range_succ, Finset.prod_range_succ', pow_zero, pow_one, h_pow_d',
      mul_comm]
  -- Every root of `X^P_aux - X` in `K_l` is a `Nat.cast` (since `range P_aux` already gives `P_aux` distinct roots).
  have h_fixed_by_star (c : K_l) (hc : c ^ P_aux = c) : starQ c = c := by
    let p_poly : Polynomial K_l := Polynomial.X ^ P_aux - Polynomial.X
    have hp_ne : p_poly ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      have h_lt : (Polynomial.X : Polynomial K_l).natDegree < (Polynomial.X ^ P_aux : Polynomial K_l).natDegree := by
        simp [hP.out.one_lt]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h_lt, Polynomial.natDegree_X_pow,
        Polynomial.natDegree_zero] at hdeg
      exact hP.out.ne_zero hdeg
    let S : Finset K_l := (Finset.range P_aux).image (Nat.cast : ℕ → K_l)
    have hS_card : S.card = P_aux := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb h_ab
      have ha_lt : a < P_aux := Finset.mem_range.1 ha
      have hb_lt : b < P_aux := Finset.mem_range.1 hb
      rcases le_total a b with hle | hle
      · have h0 : ((b - a : ℕ) : K_l) = 0 := by rw [Nat.cast_sub hle, h_ab, sub_self]
        have hdvd : P_aux ∣ b - a := (CharP.cast_eq_zero_iff K_l P_aux (b - a)).1 h0
        have hba : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
      · have h0 : ((a - b : ℕ) : K_l) = 0 := by rw [Nat.cast_sub hle, h_ab, sub_self]
        have hdvd : P_aux ∣ a - b := (CharP.cast_eq_zero_iff K_l P_aux (a - b)).1 h0
        have hab : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
    have hS_sub : S.val ⊆ p_poly.roots := by
      intro r hr
      rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
      have hr' : r ∈ S := hr
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hr'
      have h_f : ((m : K_l) ^ P_aux) = (m : K_l) := by
        have h_z : ((m ^ P_aux : ℕ) : ZMod P_aux) = (m : ZMod P_aux) := by
          simp [ZMod.pow_card]
        have h_mod : m ^ P_aux ≡ m [MOD P_aux] := (ZMod.natCast_eq_natCast_iff _ _ _).1 h_z
        have h_le : m ≤ m ^ P_aux := Nat.le_self_pow hP.out.ne_zero m
        have h_dvd : P_aux ∣ m ^ P_aux - m :=
          (Nat.modEq_iff_dvd' h_le).1 h_mod.symm
        have h0 : ((m ^ P_aux - m : ℕ) : K_l) = 0 :=
          (CharP.cast_eq_zero_iff K_l P_aux _).2 h_dvd
        rw [Nat.cast_sub h_le, Nat.cast_pow] at h0
        exact sub_eq_zero.1 h0
      simp [p_poly, h_f]
    have h_card_le : p_poly.roots.card ≤ P_aux := by
      have h_lt : (Polynomial.X : Polynomial K_l).natDegree < (Polynomial.X ^ P_aux : Polynomial K_l).natDegree := by
        simp [hP.out.one_lt]
      calc p_poly.roots.card ≤ p_poly.natDegree := Polynomial.card_roots' p_poly
        _ = P_aux := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h_lt, Polynomial.natDegree_X_pow]
    have h_roots_eq : S.val = p_poly.roots :=
      Multiset.eq_of_le_of_card_le
        ((Multiset.le_iff_subset S.nodup).2 hS_sub) (by simpa [hS_card] using h_card_le)
    have hc_mem : c ∈ S := by
      have : c ∈ p_poly.roots := by
        rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
        simp [p_poly, hc]
      rw [← h_roots_eq] at this
      exact this
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hc_mem
    exact map_natCast starQ m
  have hg_star : g.map starQ = g := by
    ext n
    rw [Polynomial.coeff_map]
    have h_cf := congrArg (fun q ↦ q.coeff n) hg_frob
    rw [Polynomial.coeff_map, frobenius_def] at h_cf
    exact h_fixed_by_star (g.coeff n) h_cf
  have hg_y_zero : g.eval y = 0 := by
    dsimp only [g]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.2 hd_pos) (by simp)
  have hg_stary_zero : g.eval (starQ y) = 0 := by
    have h1 := Polynomial.eval_map_apply starQ y (p := g)
    rw [hg_star, hg_y_zero, map_zero] at h1
    exact h1
  dsimp only [g] at hg_stary_zero
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hg_stary_zero
  obtain ⟨t, _, ht⟩ := hg_stary_zero
  have ht_eq : starQ y = y ^ P_aux ^ t := sub_eq_zero.1 (by simpa using ht)
  -- Now `star ζ₀ * ζ₀ = 1` gives `ζ₀ ^ (P_aux ^ t + 1) - 1 ∈ l.asIdeal`, contradicting `hP_pow_ne t`.
  have h_star_ζ₀ : starRingEnd (𝓞 (P.E s)) ζ₀ * ζ₀ = 1 := by
    ext
    change star (ζ₀ : P.E s) * (ζ₀ : P.E s) = 1
    apply (Φ τ).injective
    rw [map_mul, map_one, map_star_complex]
    have h_prim_C : IsPrimitiveRoot (Φ τ (ζ₀ : P.E s)) P.q₀ :=
      hζ₀_prim.map_of_injective (Φ τ).injective
    have h_n : ‖Φ τ (ζ₀ : P.E s)‖ = 1 := h_prim_C.norm'_eq_one (NeZero.pos P.q₀).ne'
    rw [Complex.star_def, Complex.conj_mul', h_n]
    simp
  have h_mod_eq : Ideal.Quotient.mk l.asIdeal (ζ₀ ^ (P_aux ^ t + 1) - 1) = 0 := by
    have h2 : starQ y * y = 1 := by
      change Ideal.Quotient.mk l.asIdeal (starRingEnd (𝓞 (P.E s)) ζ₀) *
          Ideal.Quotient.mk l.asIdeal ζ₀ = 1
      rw [← map_mul, h_star_ζ₀, map_one]
    rw [ht_eq, ← pow_succ, ← map_pow] at h2
    rw [map_sub, map_one, h2, sub_self]
  have h_mem_l : ζ₀ ^ (P_aux ^ t + 1) - 1 ∈ l.asIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.1 h_mod_eq
  have h_lt : ‖ιₚ (Φ τ (ζ₀ : P.E s) ^ (P_aux ^ t + 1)) - ιₚ (Φ τ (ζ₀ : P.E s) ^ 0)‖ < 1 := by
    have h_val : ‖(ιₚ.comp (Φ τ)) ((ζ₀ ^ (P_aux ^ t + 1) - 1 : 𝓞 (P.E s)) : P.E s)‖ < 1 :=
      (mem_placeOfEmb (ιₚ.comp (Φ τ)) _).1 h_mem_l
    simpa only [RingHom.comp_apply, map_sub, map_pow, map_one, pow_zero] using h_val
  have h_prim_C : IsPrimitiveRoot (Φ τ (ζ₀ : P.E s)) P.q₀ :=
    hζ₀_prim.map_of_injective (Φ τ).injective
  have h_not_q₀ : ¬P_aux ∣ P.q₀ := fun hd ↦
    hP.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl P_aux) hd)
  have h_pow_one : Φ τ (ζ₀ : P.E s) ^ (P_aux ^ t + 1) = 1 := by
    simpa only [pow_zero] using
      pow_eq_pow_of_norm_sub_lt_one (NeZero.pos P.q₀) h_not_q₀ h_prim_C h_lt
  have h_dvd_q₀ : P.q₀ ∣ P_aux ^ t + 1 := h_prim_C.dvd_of_pow_eq_one _ h_pow_one
  have h_zmod : ((P_aux ^ t + 1 : ℕ) : ZMod P.q₀) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 h_dvd_q₀
  push_cast at h_zmod
  exact hP_pow_ne t (eq_neg_of_add_eq_zero_left h_zmod)

/-- Canonical conjugate-pair block assignment `τ ↦ {v(τ), star v(τ)}` on `P.Φ s` above `P_aux`.
Two infinite places in distinct blocks are automatically distinct (`h_disj_fst`). -/
def auxPrimeBlockOf {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) {P_aux : ℕ} [Fact P_aux.Prime] [PadicPlace P_aux]
    (τ : P.Φ s) : Sym2 (FinPlace (P.E s)) :=
  s(placeOfEmb (ιₚ.comp (Φ τ)), star (placeOfEmb (ιₚ.comp (Φ τ))))

end TreeFrobeniusObjects

/-! ## 4. Unconditional splitting-mean place data on `W = finPlacesAbove k P_aux` & `w₀ = (δ)` -/

section SplittingMeanObjects

/-- The degree-1 prime `w₀ = (δ)` of `k` above `P_aux = (Algebra.norm ℤ δ).natAbs` (PR `#1262` §1). -/
def ramifiedPlaceOfDelta {k : Type} [Field k] [NumberField k] {δ : 𝓞 k}
    {P_aux : ℕ} [hP : Fact P_aux.Prime] (hP_eq : P_aux = (Algebra.norm ℤ δ).natAbs) :
    FinPlace k where
  asIdeal := Ideal.span {δ}
  isPrime := by
    have h_abs : Ideal.absNorm (Ideal.span {δ}) = P_aux := by
      rw [Ideal.absNorm_span_singleton, ← hP_eq]
    have h_irr : Irreducible (Ideal.span {δ}) :=
      Ideal.irreducible_of_irreducible_absNorm (Nat.prime_iff.1 (h_abs ▸ hP.out)).irreducible
    exact Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.1 h_irr)
  ne_bot := by
    intro h_bot
    have h_abs : Ideal.absNorm (Ideal.span {δ}) = P_aux := by
      rw [Ideal.absNorm_span_singleton, ← hP_eq]
    rw [h_bot, Ideal.absNorm_bot] at h_abs
    exact hP.out.ne_zero h_abs.symm

lemma absNorm_ramifiedPlaceOfDelta {k : Type} [Field k] [NumberField k] {δ : 𝓞 k}
    {P_aux : ℕ} [Fact P_aux.Prime] (hP_eq : P_aux = (Algebra.norm ℤ δ).natAbs) :
    Ideal.absNorm (ramifiedPlaceOfDelta hP_eq).asIdeal = P_aux := by
  rw [ramifiedPlaceOfDelta, Ideal.absNorm_span_singleton, ← hP_eq]

lemma ramifiedPlaceOfDelta_mem_finPlacesAbove {k : Type} [Field k] [NumberField k] {δ : 𝓞 k}
    {P_aux : ℕ} [hP : Fact P_aux.Prime] (hP_eq : P_aux = (Algebra.norm ℤ δ).natAbs) :
    ramifiedPlaceOfDelta hP_eq ∈ finPlacesAbove k P_aux := by
  rw [mem_finPlacesAbove_iff hP.out]
  have h_mem := Ideal.absNorm_mem (ramifiedPlaceOfDelta hP_eq).asIdeal
  rwa [absNorm_ramifiedPlaceOfDelta hP_eq] at h_mem

lemma inertiaDeg_ramifiedPlaceOfDelta {k : Type} [Field k] [NumberField k] {δ : 𝓞 k}
    {P_aux : ℕ} [hP : Fact P_aux.Prime] (hP_eq : P_aux = (Algebra.norm ℤ δ).natAbs) :
    (ramifiedPlaceOfDelta hP_eq).asIdeal.inertiaDeg ℤ = 1 := by
  have h_abs := absNorm_ramifiedPlaceOfDelta hP_eq
  have h_mem : (P_aux : 𝓞 k) ∈ (ramifiedPlaceOfDelta hP_eq).asIdeal :=
    (mem_finPlacesAbove_iff hP.out).1 (ramifiedPlaceOfDelta_mem_finPlacesAbove hP_eq)
  have h_q : (ramifiedPlaceOfDelta hP_eq).q = P_aux ^ (ramifiedPlaceOfDelta hP_eq).asIdeal.inertiaDeg ℤ :=
    (ramifiedPlaceOfDelta hP_eq).q_eq_pow_inertiaDeg h_mem
  have h_pow : P_aux ^ (ramifiedPlaceOfDelta hP_eq).asIdeal.inertiaDeg ℤ = P_aux ^ 1 := by
    rw [pow_one, ← h_q]
    exact h_abs
  exact Nat.pow_right_injective hP.out.two_le h_pow

/-- For any unramified prime `P_aux ∤ NumberField.discr k`, the residue degrees over `P_aux` sum
to `[k : ℚ]`: `∑ w ∈ finPlacesAbove k P_aux, (w.asIdeal.inertiaDeg ℤ : ℝ) = Module.finrank ℚ k`. -/
lemma sum_inertiaDeg_finPlacesAbove_eq_finrank {k : Type} [Field k] [NumberField k]
    {P_aux : ℕ} [hP : Fact P_aux.Prime] (hnot_discr : ¬(P_aux : ℤ) ∣ NumberField.discr k) :
    ∑ w ∈ finPlacesAbove k P_aux, (w.asIdeal.inertiaDeg ℤ : ℝ) = Module.finrank ℚ k := by
  have h_nat : ∑ w ∈ finPlacesAbove k P_aux, w.asIdeal.inertiaDeg ℤ = Module.finrank ℚ k := by
    rw [← sum_localDeg_eq_finrank k hP.out]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have h_mem : (P_aux : 𝓞 k) ∈ w.asIdeal := (mem_finPlacesAbove_iff hP.out).1 hw
    have he := ramificationIdx_eq_one_of_not_dvd_discr hnot_discr h_mem
    rw [FinPlace.localDeg, he, one_mul]
  exact_mod_cast h_nat

end SplittingMeanObjects

/-! ## 5. Exact ramified `e_w = 2` Appell–Humbert Hessian → `varietySum` identity (`auxiliary-upper-local-audit.md` §2 eqs. (2)–(3)) -/

section RamifiedHessian

open MvPowerSeries WithPiTopology

variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [Fintype R]

/-- The Frobenius Artin–Hasse-type coordinate series `A_i(Z) = ∑_{r ≥ 0} Z_{g^{-r} i}^{p^r}`
on a residue-row set `R` with Frobenius permutation `g : Equiv.Perm R`
(`auxiliary-upper-local-audit.md` §2 eq. (2), `v5-M9-erh-2.md` eq. (33)). -/
def frobeniusArtinSeries (g : Equiv.Perm R) (i : R) : MvPowerSeries R (valRingCp p) :=
  ∑' r : ℕ, X (g.symm^[r] i) ^ p ^ r

/-- The universal integral coefficients in the expansion of `∑_i (2 A_i(Z) A_{m i}(Z) - Z_i Z_{m i})`
into `varietySum`: `1` at `(e = 0, j = 0)` (the surviving bilinear Hessian term), `2` at
`(e = 0, j ≥ 1)`, and `4` at `e ≥ 1` (combining both directed orientations `Z_i^{p^e} W_j` and
`Z_i W_j^{p^e}`). -/
def ramifiedHessianCoeff (e j : ℕ) : valRingCp p :=
  if e = 0 then (if j = 0 then 1 else 2) else 4

omit [Fintype R] in
private lemma hasSum_frobeniusArtinSeries (g : Equiv.Perm R) (i : R) :
    HasSum (fun r : ℕ ↦ (X (g.symm^[r] i) : MvPowerSeries R (valRingCp p)) ^ p ^ r)
      (frobeniusArtinSeries (p := p) g i) := by
  have h_ord (r : ℕ) : ((p ^ r : ℕ) : ℕ∞) ≤
      ((X (g.symm^[r] i) : MvPowerSeries R (valRingCp p)) ^ p ^ r).order := by
    grw [← le_order_pow_of_constantCoeff_eq_zero _ (constantCoeff_X _)]
  have h_ex : ∃ S : MvPowerSeries R (valRingCp p),
      HasSum (fun r : ℕ ↦ (X (g.symm^[r] i) : MvPowerSeries R (valRingCp p)) ^ p ^ r) S := by
    let S : MvPowerSeries R (valRingCp p) := fun d ↦ ∑ r ∈ Finset.range (d.degree + 1),
        coeff d ((X (g.symm^[r] i) : MvPowerSeries R (valRingCp p)) ^ p ^ r)
    refine ⟨S, ?_⟩
    rw [hasSum_iff_hasSum_coeff]
    intro d
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range (d.degree + 1)) fun r hr ↦ ?_
    have hgt : d.degree < p ^ r := by
      have h1 : d.degree + 1 ≤ r := by simpa [Finset.mem_range] using hr
      exact lt_of_lt_of_le (Nat.lt_succ_self d.degree)
        (h1.trans (Nat.lt_pow_self hp.out.one_lt).le)
    exact coeff_of_lt_order ((Nat.cast_lt.2 hgt).trans_le (h_ord r))
  obtain ⟨S, hS⟩ := h_ex
  simpa [frobeniusArtinSeries, hS.tsum_eq] using hS

omit [Fintype R] in
private lemma coeff_frobeniusArtinSeries_mul (g : Equiv.Perm R) (i j : R) (d : R →₀ ℕ) :
    coeff d (frobeniusArtinSeries (p := p) g i * frobeniusArtinSeries (p := p) g j) =
      ∑ r ∈ Finset.range (d.degree + 1), ∑ s ∈ Finset.range (d.degree + 1),
        coeff d ((X (g.symm^[r] i) : MvPowerSeries R (valRingCp p)) ^ p ^ r *
          (X (g.symm^[s] j) : MvPowerSeries R (valRingCp p)) ^ p ^ s) := by
  have h_ord (u : R) (r : ℕ) : ((p ^ r : ℕ) : ℕ∞) ≤
      ((X u : MvPowerSeries R (valRingCp p)) ^ p ^ r).order := by
    grw [← le_order_pow_of_constantCoeff_eq_zero _ (constantCoeff_X _)]
  have h_coeff_A (u : R) (e : R →₀ ℕ) (he : e.degree ≤ d.degree) :
      coeff e (frobeniusArtinSeries (p := p) g u) =
        ∑ r ∈ Finset.range (d.degree + 1),
          coeff e ((X (g.symm^[r] u) : MvPowerSeries R (valRingCp p)) ^ p ^ r) := by
    have h_hs := (hasSum_iff_hasSum_coeff.1 (hasSum_frobeniusArtinSeries (p := p) g u)) e
    rw [← h_hs.tsum_eq]
    refine tsum_eq_sum fun r hr ↦ ?_
    have hgt : e.degree < p ^ r := by
      have h1 : d.degree + 1 ≤ r := by simpa [Finset.mem_range] using hr
      exact lt_of_le_of_lt he (lt_of_lt_of_le (Nat.lt_succ_self d.degree)
        (h1.trans (Nat.lt_pow_self hp.out.one_lt).le))
    exact coeff_of_lt_order ((Nat.cast_lt.2 hgt).trans_le (h_ord _ r))
  rw [coeff_mul]
  have h_term (x : (R →₀ ℕ) × (R →₀ ℕ)) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal d) :
      coeff x.1 (frobeniusArtinSeries (p := p) g i) * coeff x.2 (frobeniusArtinSeries (p := p) g j) =
        ∑ r ∈ Finset.range (d.degree + 1), ∑ s ∈ Finset.range (d.degree + 1),
          coeff x.1 ((X (g.symm^[r] i) : MvPowerSeries R (valRingCp p)) ^ p ^ r) *
            coeff x.2 ((X (g.symm^[s] j) : MvPowerSeries R (valRingCp p)) ^ p ^ s) := by
    have h1 : x.1.degree ≤ d.degree :=
      Finsupp.degree_mono (le_of_add_le_left (Finset.HasAntidiagonal.mem_antidiagonal.1 hx).le)
    have h2 : x.2.degree ≤ d.degree :=
      Finsupp.degree_mono (le_of_add_le_right (Finset.HasAntidiagonal.mem_antidiagonal.1 hx).le)
    rw [h_coeff_A i x.1 h1, h_coeff_A j x.2 h2, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl h_term, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [coeff_mul]

/-- Per-row weighted ramified `e_w = 2` Appell–Humbert Hessian coefficient in `varietySum`:
for any per-row weight `c : R → valRingCp p`, Frobenius permutation `g`, and commuting involution `m`,
the `(u, e, j)` coefficient of `∑ i, c i • (2 • (A_i * A_{m i}) - X_i * X_{m i})`. -/
def weightedRamifiedHessianCoeff (g m : Equiv.Perm R) (c : R → valRingCp p)
    (u : R) (e j : ℕ) : valRingCp p :=
  if e = 0 then (if j = 0 then (1 : valRingCp p) else 2) * c (g^[j] u)
  else 2 * (c (g^[j + e] u) + c (g^[j + e] (m u)))

/-- **Exact per-row weighted ramified `e_w = 2` Appell–Humbert Hessian expansion into `varietySum`:**
for any finite residue-row set `R`, Frobenius permutation `g : Equiv.Perm R`, commuting involution
`m : Equiv.Perm R` (`m (m r) = r`, `m (g r) = g (m r)`), and arbitrary per-row weight
`c : R → valRingCp p`,
`∑ i : R, c i • (2 • (A_i * A_{m i}) - X i * X (m i)) = varietySum (fun r e ↦ m (g^[e] r)) (weightedRamifiedHessianCoeff g m c)`. -/
theorem sum_weightedRamifiedHessian_eq_varietySum (g m : Equiv.Perm R)
    (hm_inv : ∀ r : R, m (m r) = r) (hmg : ∀ r : R, m (g r) = g (m r))
    (c : R → valRingCp p) :
    ∑ i : R, c i • (2 • (frobeniusArtinSeries (p := p) g i * frobeniusArtinSeries (p := p) g (m i)) -
        (X i : MvPowerSeries R (valRingCp p)) * X (m i)) =
      varietySum (p := p) (fun r e ↦ m (g^[e] r)) (weightedRamifiedHessianCoeff g m c) := by
  have hm_gsymm (r : R) : m (g.symm r) = g.symm (m r) := by
    apply g.injective
    rw [← hmg, g.apply_symm_apply, g.apply_symm_apply]
  have hm_gsymm_iter (n : ℕ) (r : R) : m (g.symm^[n] r) = g.symm^[n] (m r) := by
    induction n generalizing r with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', hm_gsymm, ih]
  have hg_gsymm_cancel (n : ℕ) (r : R) : g^[n] (g.symm^[n] r) = r := by
    induction n generalizing r with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', g.apply_symm_apply, ih]
  have hm_g_iter (n : ℕ) (r : R) : m (g^[n] r) = g^[n] (m r) := by
    induction n generalizing r with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', hmg, ih]
  refine MvPowerSeries.ext fun d ↦ ?_
  set N : ℕ := d.degree + 1
  have h_ord_gt (r : R) (e j : ℕ) (hgt : d.degree < p ^ j * (p ^ e + 1)) :
      coeff d (((X r : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] r))) ^ p ^ j) = 0 := by
    have h_ord1 : ((p ^ e + 1 : ℕ) : ℕ∞) ≤
        ((X r : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] r))).order := by
      grw [← le_order_mul, ← le_order_pow_of_constantCoeff_eq_zero _ (constantCoeff_X r),
        ← one_le_order_iff_constCoeff_eq_zero.2 (constantCoeff_X _), Nat.cast_succ]
    have h_ord : ((p ^ j * (p ^ e + 1) : ℕ) : ℕ∞) ≤
        (((X r : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] r))) ^ p ^ j).order := by
      rw [Nat.cast_mul, ← nsmul_eq_mul]
      exact (nsmul_le_nsmul_right h_ord1 (p ^ j)).trans (le_order_pow (p ^ j))
    exact coeff_of_lt_order ((Nat.cast_lt.2 hgt).trans_le h_ord)
  -- Express RHS `coeff d` as a finite sum over `u : R`, `e < N`, `j < N`.
  have h_rhs :
      coeff d (varietySum (p := p) (fun r e ↦ m (g^[e] r)) (weightedRamifiedHessianCoeff g m c)) =
        ∑ u : R, ∑ e ∈ Finset.range N, ∑ j ∈ Finset.range N,
          weightedRamifiedHessianCoeff g m c u e j *
            coeff d (((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] u))) ^ p ^ j) := by
    rw [varietySum, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have h_hs := (hasSum_iff_hasSum_coeff.1
      (hasSum_varietyLabelSum (p := p) (fun r e ↦ m (g^[e] r)) (weightedRamifiedHessianCoeff g m c) u)) d
    rw [← h_hs.tsum_eq]
    have h_fin :
        (∑' x : ℕ × ℕ, coeff d (weightedRamifiedHessianCoeff g m c u x.1 x.2 •
            ((X u : MvPowerSeries R (valRingCp p)) ^ p ^ x.1 * X (m (g^[x.1] u))) ^ p ^ x.2)) =
          ∑ x ∈ Finset.range N ×ˢ Finset.range N,
            coeff d (weightedRamifiedHessianCoeff g m c u x.1 x.2 •
              ((X u : MvPowerSeries R (valRingCp p)) ^ p ^ x.1 * X (m (g^[x.1] u))) ^ p ^ x.2) := by
      refine tsum_eq_sum fun x hx ↦ ?_
      rw [coeff_smul]
      have hgt : d.degree < p ^ x.2 * (p ^ x.1 + 1) := by
        simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hx
        rcases hx with hx1 | hx2
        · have h1 : d.degree < p ^ x.1 :=
            lt_of_lt_of_le (Nat.lt_succ_self d.degree)
              (hx1.trans (Nat.lt_pow_self hp.out.one_lt).le)
          have h2 : 1 ≤ p ^ x.2 := Nat.one_le_pow _ _ hp.out.pos
          nlinarith
        · have h2 : d.degree < p ^ x.2 :=
            lt_of_lt_of_le (Nat.lt_succ_self d.degree)
              (hx2.trans (Nat.lt_pow_self hp.out.one_lt).le)
          have h1 : 1 ≤ p ^ x.1 + 1 := Nat.succ_pos _
          nlinarith
      rw [h_ord_gt u x.1 x.2 hgt, mul_zero]
    rw [h_fin, Finset.sum_product]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_smul]
  -- Express LHS `coeff d` by splitting `(r, s) ∈ range N × range N` into `r = s`, `r > s`, `r < s`.
  have h_lhs :
      coeff d (∑ i : R, c i • (2 • (frobeniusArtinSeries (p := p) g i * frobeniusArtinSeries (p := p) g (m i)) -
          (X i : MvPowerSeries R (valRingCp p)) * X (m i))) =
        ∑ u : R, ∑ j ∈ Finset.range N,
            ((if j = 0 then (1 : valRingCp p) else 2) * c (g^[j] u)) *
              coeff d (((X u : MvPowerSeries R (valRingCp p)) * X (m u)) ^ p ^ j) +
          ∑ u : R, ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range N,
            ((2 : valRingCp p) * (c (g^[j + e] u) + c (g^[j + e] (m u)))) *
              coeff d (((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] u))) ^ p ^ j) := by
    rw [map_sum]
    simp_rw [coeff_smul, map_sub, map_nsmul, coeff_frobeniusArtinSeries_mul, mul_sub]
    rw [Finset.sum_sub_distrib]
    let T (i : R) (r s : ℕ) : valRingCp p :=
      coeff d ((X (g.symm^[r] i) : MvPowerSeries R (valRingCp p)) ^ p ^ r *
        (X (g.symm^[s] (m i)) : MvPowerSeries R (valRingCp p)) ^ p ^ s)
    have h_split_i (i : R) :
        ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, T i r s =
          (∑ j ∈ Finset.range N, T i j j) +
          (∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range (N - e), T i (j + e) j) +
          (∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range (N - e), T i j (j + e)) := by
      have h_tri :
          ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, T i r s =
            (∑ r ∈ Finset.range N, T i r r) +
            (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range r, T i r s) +
            (∑ s ∈ Finset.range N, ∑ r ∈ Finset.range s, T i r s) := by
        have h_row (r : ℕ) (hr : r ∈ Finset.range N) :
            ∑ s ∈ Finset.range N, T i r s =
              T i r r + (∑ s ∈ Finset.range r, T i r s) +
                (∑ s ∈ Finset.Ico (r + 1) N, T i r s) := by
          have hrN : r < N := Finset.mem_range.1 hr
          have h1 := (Finset.sum_range_add_sum_Ico (fun s ↦ T i r s) (Nat.le_of_lt hrN)).symm
          have h2 : ∑ s ∈ Finset.Ico r N, T i r s =
              T i r r + ∑ s ∈ Finset.Ico (r + 1) N, T i r s :=
            Finset.sum_eq_sum_Ico_succ_bot hrN _
          rw [h1, h2]
          ring
        rw [Finset.sum_congr rfl h_row, Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1
        have h_swap :
            ∑ r ∈ Finset.range N, ∑ s ∈ Finset.Ico (r + 1) N, T i r s =
              ∑ s ∈ Finset.range N, ∑ r ∈ Finset.range s, T i r s := by
          rw [Finset.sum_sigma' (Finset.range N) (fun r ↦ Finset.Ico (r + 1) N)
                (fun r s ↦ T i r s),
              Finset.sum_sigma' (Finset.range N) (fun s ↦ Finset.range s)
                (fun s r ↦ T i r s)]
          refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩)
            (fun x hx ↦ by
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx ⊢
              exact ⟨hx.2.2, hx.2.1⟩)
            (fun x₁ _ x₂ _ h ↦ by
              rcases x₁ with ⟨a₁, b₁⟩
              rcases x₂ with ⟨a₂, b₂⟩
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
              exact Sigma.ext h.2 (heq_of_eq h.1))
            (fun y hy ↦ by
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hy ⊢
              exact ⟨⟨y.2, y.1⟩, ⟨lt_trans hy.2 hy.1, hy.2, hy.1⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        exact h_swap
      have h_gt :
          ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range r, T i r s =
            ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range (N - e), T i (j + e) j := by
        rw [Finset.sum_sigma' (Finset.range N) (fun r ↦ Finset.range r) (fun r s ↦ T i r s),
            Finset.sum_sigma' (Finset.Ico 1 N) (fun e ↦ Finset.range (N - e))
              (fun e j ↦ T i (j + e) j)]
        refine Finset.sum_bij (fun x _ ↦ ⟨x.1 - x.2, x.2⟩)
          (fun x hx ↦ by
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx ⊢
            omega)
          (fun x₁ hx₁ x₂ hx₂ h ↦ by
            rcases x₁ with ⟨a₁, b₁⟩
            rcases x₂ with ⟨a₂, b₂⟩
            simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
            exact Sigma.ext (by dsimp only; omega) (heq_of_eq h.2))
          (fun y hy ↦ by
            rcases y with ⟨e, j⟩
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hy ⊢
            exact ⟨⟨j + e, j⟩, ⟨by dsimp; omega, by dsimp; omega⟩,
              Sigma.ext (by dsimp; omega) HEq.rfl⟩)
          (fun x hx ↦ by
            rcases x with ⟨a, b⟩
            simp only [Finset.mem_sigma, Finset.mem_range] at hx
            dsimp only
            congr 1; omega)
      have h_lt :
          ∑ s ∈ Finset.range N, ∑ r ∈ Finset.range s, T i r s =
            ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range (N - e), T i j (j + e) := by
        rw [Finset.sum_sigma' (Finset.range N) (fun s ↦ Finset.range s) (fun s r ↦ T i r s),
            Finset.sum_sigma' (Finset.Ico 1 N) (fun e ↦ Finset.range (N - e))
              (fun e j ↦ T i j (j + e))]
        refine Finset.sum_bij (fun x _ ↦ ⟨x.1 - x.2, x.2⟩)
          (fun x hx ↦ by
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx ⊢
            omega)
          (fun x₁ hx₁ x₂ hx₂ h ↦ by
            rcases x₁ with ⟨a₁, b₁⟩
            rcases x₂ with ⟨a₂, b₂⟩
            simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
            exact Sigma.ext (by dsimp only; omega) (heq_of_eq h.2))
          (fun y hy ↦ by
            rcases y with ⟨e, j⟩
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hy ⊢
            exact ⟨⟨j + e, j⟩, ⟨by dsimp; omega, by dsimp; omega⟩,
              Sigma.ext (by dsimp; omega) HEq.rfl⟩)
          (fun x hx ↦ by
            rcases x with ⟨a, b⟩
            simp only [Finset.mem_sigma, Finset.mem_range] at hx
            dsimp only
            congr 1; omega)
      rw [h_tri, h_gt, h_lt]
    -- Reindex `i ↦ u` for each of the three parts.
    have h_diag :
        (∑ i : R, c i * (2 • ∑ j ∈ Finset.range N, T i j j)) -
            ∑ i : R, c i * coeff d ((X i : MvPowerSeries R (valRingCp p)) * X (m i)) =
          ∑ u : R, ∑ j ∈ Finset.range N,
            ((if j = 0 then (1 : valRingCp p) else 2) * c (g^[j] u)) *
              coeff d (((X u : MvPowerSeries R (valRingCp p)) * X (m u)) ^ p ^ j) := by
      have h_d1 :
          ∑ i : R, c i * (2 • ∑ j ∈ Finset.range N, T i j j) =
            ∑ u : R, ∑ j ∈ Finset.range N,
              ((2 : valRingCp p) * c (g^[j] u)) *
                coeff d (((X u : MvPowerSeries R (valRingCp p)) * X (m u)) ^ p ^ j) := by
        simp_rw [Finset.smul_sum, nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Fintype.sum_equiv (g.symm ^ j) _ _ fun i ↦ ?_
        have h_pow : (g.symm ^ j : Equiv.Perm R) i = g.symm^[j] i :=
          Equiv.Perm.coe_pow g.symm j ▸ rfl
        rw [h_pow, hg_gsymm_cancel]
        dsimp only [T]
        rw [← hm_gsymm_iter j i, ← mul_pow]
        ring
      rw [h_d1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [show Finset.range N = insert 0 (Finset.Ico 1 N) by
            ext j; simp [Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [↓reduceIte, Function.iterate_zero_apply, pow_zero, pow_one]
      have h_rest :
          ∑ j ∈ Finset.Ico 1 N, ((2 : valRingCp p) * c (g^[j] u)) *
              coeff d (((X u : MvPowerSeries R (valRingCp p)) * X (m u)) ^ p ^ j) =
            ∑ j ∈ Finset.Ico 1 N, ((if j = 0 then (1 : valRingCp p) else 2) * c (g^[j] u)) *
              coeff d (((X u : MvPowerSeries R (valRingCp p)) * X (m u)) ^ p ^ j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.1 hj).1; omega
          simp [hj0]
      rw [h_rest]
      ring
    have h_gt_sum :
        ∑ i : R, c i * (2 • ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range (N - e), T i (j + e) j) =
          ∑ u : R, ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range N,
            ((2 : valRingCp p) * c (g^[j + e] u)) *
              coeff d (((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] u))) ^ p ^ j) := by
      simp_rw [Finset.smul_sum, nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      have h_sub_le : N - e ≤ N := Nat.sub_le N e
      rw [← Finset.sum_subset (Finset.range_mono h_sub_le) (fun j _ hj_not ↦ ?_)]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Fintype.sum_equiv (g.symm ^ (j + e)) _ _ fun i ↦ ?_
        have h_pow : (g.symm ^ (j + e) : Equiv.Perm R) i = g.symm^[j + e] i :=
          Equiv.Perm.coe_pow g.symm (j + e) ▸ rfl
        rw [h_pow, hg_gsymm_cancel]
        dsimp only [T]
        have h_shift : g^[e] (g.symm^[j + e] i) = g.symm^[j] i := by
          rw [add_comm, Function.iterate_add_apply, hg_gsymm_cancel]
        rw [h_shift, hm_gsymm_iter j i, mul_pow, ← pow_mul, ← pow_add, add_comm]
        ring
      · refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hge : N ≤ j + e := by
          simp only [Finset.mem_range, not_lt] at hj_not
          have heN : e < N := (Finset.mem_Ico.1 he).2
          omega
        have hgt : d.degree < p ^ j * (p ^ e + 1) := by
          have h1 : d.degree < p ^ (j + e) :=
            lt_of_lt_of_le (Nat.lt_succ_self d.degree)
              (hge.trans (Nat.lt_pow_self hp.out.one_lt).le)
          rw [pow_add] at h1
          have hpos : 0 < p ^ j := Nat.pow_pos hp.out.pos
          nlinarith
        rw [h_ord_gt u e j hgt, mul_zero]
    have h_lt_sum :
        ∑ i : R, c i * (2 • ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range (N - e), T i j (j + e)) =
          ∑ u : R, ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range N,
            ((2 : valRingCp p) * c (g^[j + e] (m u))) *
              coeff d (((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] u))) ^ p ^ j) := by
      simp_rw [Finset.smul_sum, nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      have h_sub_le : N - e ≤ N := Nat.sub_le N e
      rw [← Finset.sum_subset (Finset.range_mono h_sub_le) (fun j _ hj_not ↦ ?_)]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Fintype.sum_equiv ((g.symm ^ (j + e)).trans m) _ _ fun i ↦ ?_
        have h_eqv : ((g.symm ^ (j + e)).trans m) i = g.symm^[j + e] (m i) := by
          simp only [Equiv.trans_apply, Equiv.Perm.coe_pow]
          exact hm_gsymm_iter (j + e) i
        rw [h_eqv]
        have hc_eq : g^[j + e] (m (g.symm^[j + e] (m i))) = i := by
          rw [← hm_gsymm_iter, hm_inv, hg_gsymm_cancel]
        rw [hc_eq]
        dsimp only [T]
        have h_shift : m (g^[e] (g.symm^[j + e] (m i))) = g.symm^[j] i := by
          rw [add_comm, Function.iterate_add_apply, hg_gsymm_cancel, ← hm_gsymm_iter, hm_inv]
        rw [h_shift, mul_comm ((X (g.symm^[j] i) : MvPowerSeries R (valRingCp p)) ^ p ^ j),
          mul_pow, ← pow_mul, ← pow_add, add_comm]
        ring
      · refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hge : N ≤ j + e := by
          simp only [Finset.mem_range, not_lt] at hj_not
          have heN : e < N := (Finset.mem_Ico.1 he).2
          omega
        have hgt : d.degree < p ^ j * (p ^ e + 1) := by
          have h1 : d.degree < p ^ (j + e) :=
            lt_of_lt_of_le (Nat.lt_succ_self d.degree)
              (hge.trans (Nat.lt_pow_self hp.out.one_lt).le)
          rw [pow_add] at h1
          have hpos : 0 < p ^ j := Nat.pow_pos hp.out.pos
          nlinarith
        rw [h_ord_gt u e j hgt, mul_zero]
    have h_all :
        ∑ i : R, c i * (2 • ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, T i r s) =
          (∑ i : R, c i * (2 • ∑ j ∈ Finset.range N, T i j j)) +
          (∑ i : R, c i * (2 • ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range (N - e), T i (j + e) j)) +
          (∑ i : R, c i * (2 • ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range (N - e), T i j (j + e))) := by
      simp_rw [h_split_i, smul_add, mul_add, Finset.sum_add_distrib]
    change (∑ i : R, c i * (2 • ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, T i r s)) -
        ∑ i : R, c i * coeff d ((X i : MvPowerSeries R (valRingCp p)) * X (m i)) = _
    rw [h_all]
    have h_comb :
        (∑ u : R, ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range N,
            ((2 : valRingCp p) * c (g^[j + e] u)) *
              coeff d (((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] u))) ^ p ^ j)) +
          (∑ u : R, ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range N,
            ((2 : valRingCp p) * c (g^[j + e] (m u))) *
              coeff d (((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] u))) ^ p ^ j)) =
          ∑ u : R, ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range N,
            ((2 : valRingCp p) * (c (g^[j + e] u) + c (g^[j + e] (m u)))) *
              coeff d (((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] u))) ^ p ^ j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h_gt_sum, h_lt_sum]
    have h_assoc :
        (∑ i : R, c i * (2 • ∑ j ∈ Finset.range N, T i j j)) +
            (∑ u : R, ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range N,
              ((2 : valRingCp p) * c (g^[j + e] u)) *
                coeff d (((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] u))) ^ p ^ j)) +
            (∑ u : R, ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range N,
              ((2 : valRingCp p) * c (g^[j + e] (m u))) *
                coeff d (((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] u))) ^ p ^ j)) -
            ∑ i : R, c i * coeff d ((X i : MvPowerSeries R (valRingCp p)) * X (m i)) =
          ((∑ i : R, c i * (2 • ∑ j ∈ Finset.range N, T i j j)) -
            ∑ i : R, c i * coeff d ((X i : MvPowerSeries R (valRingCp p)) * X (m i))) +
          ((∑ u : R, ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range N,
              ((2 : valRingCp p) * c (g^[j + e] u)) *
                coeff d (((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] u))) ^ p ^ j)) +
            (∑ u : R, ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range N,
              ((2 : valRingCp p) * c (g^[j + e] (m u))) *
                coeff d (((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] u))) ^ p ^ j))) := by
      ring
    rw [h_assoc, h_diag, h_comb]
  -- Match LHS with RHS by splitting `Finset.range N = insert 0 (Finset.Ico 1 N)` in `h_rhs`.
  rw [h_lhs, h_rhs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h_split_r :
      ∑ e ∈ Finset.range N, ∑ j ∈ Finset.range N,
          weightedRamifiedHessianCoeff g m c u e j *
            coeff d (((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] u))) ^ p ^ j) =
        (∑ j ∈ Finset.range N,
          weightedRamifiedHessianCoeff g m c u 0 j *
            coeff d (((X u : MvPowerSeries R (valRingCp p)) ^ p ^ 0 * X (m (g^[0] u))) ^ p ^ j)) +
        ∑ e ∈ Finset.Ico 1 N, ∑ j ∈ Finset.range N,
          weightedRamifiedHessianCoeff g m c u e j *
            coeff d (((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] u))) ^ p ^ j) := by
    rw [show Finset.range N = insert 0 (Finset.Ico 1 N) by
          ext e; simp [Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
  rw [h_split_r]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [weightedRamifiedHessianCoeff]
  · refine Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have he0 : e ≠ 0 := by have := (Finset.mem_Ico.1 he).1; omega
    simp [weightedRamifiedHessianCoeff, he0]

/-- **Per-row weighted ramified `e_w = 2` Appell–Humbert congruence → `varietySum` congruence:**
any exponent `Ξ` congruent modulo `π` to `∑ i, c_h i • (2 A_i A_{m i} - X_i X_{m i})` satisfies
`C π ∣ Ξ - varietySum (fun r e ↦ m (g^[e] r)) (weightedRamifiedHessianCoeff g m c_h)`. -/
lemma dvd_sub_varietySum_of_weightedRamifiedHessian {π : valRingCp p} (c_h : R → valRingCp p)
    (g m : Equiv.Perm R) (hm_inv : ∀ r : R, m (m r) = r) (hmg : ∀ r : R, m (g r) = g (m r))
    {Ξ : MvPowerSeries R (valRingCp p)}
    (hΞ : C π ∣ Ξ - ∑ i : R, c_h i •
      (2 • (frobeniusArtinSeries (p := p) g i * frobeniusArtinSeries (p := p) g (m i)) -
        (X i : MvPowerSeries R (valRingCp p)) * X (m i))) :
    C π ∣ Ξ - varietySum (p := p) (fun r e ↦ m (g^[e] r))
      (weightedRamifiedHessianCoeff g m c_h) := by
  rwa [sum_weightedRamifiedHessian_eq_varietySum g m hm_inv hmg c_h] at hΞ

omit [Fintype R] in
/-- Modulo any `π ∣ p`, `(frobeniusArtinSeries g (g.symm u)) ^ p ≡ frobeniusArtinSeries g u - X u`. -/
lemma C_dvd_frobeniusArtinSeries_pow_sub {π : valRingCp p} (hπ : π ∣ (p : valRingCp p))
    (g : Equiv.Perm R) (u : R) :
    C π ∣ frobeniusArtinSeries (p := p) g (g.symm u) ^ p -
      (frobeniusArtinSeries (p := p) g u - X u) := by
  let I : Ideal (valRingCp p) := Ideal.span {π}
  let q : valRingCp p →+* valRingCp p ⧸ I := Ideal.Quotient.mk I
  have hq_p : q (p : valRingCp p) = 0 := by
    change Ideal.Quotient.mk I (p : valRingCp p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.2 hπ
  have hq_iff (a b : valRingCp p) : q a = q b ↔ π ∣ a - b := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hcoeff_A (v : R) (k : R →₀ ℕ) (N : ℕ) (hN : k.degree < N) :
      coeff k (frobeniusArtinSeries (p := p) g v) =
        coeff k (∑ r ∈ Finset.range N, (X (g.symm^[r] v) : MvPowerSeries R (valRingCp p)) ^ p ^ r) := by
    have hhs := (hasSum_iff_hasSum_coeff.1 (hasSum_frobeniusArtinSeries (p := p) g v)) k
    rw [map_sum, ← hhs.tsum_eq, tsum_eq_sum (s := Finset.range N)]
    intro r hr
    have hge : N ≤ r := by simpa [Finset.mem_range] using hr
    have hlt : (k.degree : ℕ∞) < ((X (g.symm^[r] v) : MvPowerSeries R (valRingCp p)) ^ p ^ r).order := by
      have hord : ((p ^ r : ℕ) : ℕ∞) ≤ ((X (g.symm^[r] v) : MvPowerSeries R (valRingCp p)) ^ p ^ r).order := by
        grw [← le_order_pow_of_constantCoeff_eq_zero _ (constantCoeff_X _)]
      exact (Nat.cast_lt.2 (lt_of_lt_of_le hN (hge.trans (Nat.lt_pow_self hp.out.one_lt).le))).trans_le hord
    exact coeff_of_lt_order hlt
  have hpow_agree : ∀ (n : ℕ) (A B : MvPowerSeries R (valRingCp p)) (N : ℕ),
      (∀ e : R →₀ ℕ, e.degree < N → coeff e A = coeff e B) →
      ∀ e : R →₀ ℕ, e.degree < N → coeff e (A ^ n) = coeff e (B ^ n) := by
    intro n
    induction n with
    | zero => intro A B N _ e _; simp
    | succ n ih =>
      intro A B N hAB e he
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have h1 : x.1.degree < N := lt_of_le_of_lt
        (Finsupp.degree_mono (le_of_add_le_left (Finset.HasAntidiagonal.mem_antidiagonal.1 hx).le)) he
      have h2 : x.2.degree < N := lt_of_le_of_lt
        (Finsupp.degree_mono (le_of_add_le_right (Finset.HasAntidiagonal.mem_antidiagonal.1 hx).le)) he
      rw [ih A B N hAB x.1 h1, hAB x.2 h2]
  rw [C_dvd_iff_forall_dvd_coeff]
  intro d
  by_cases htop : I = ⊤
  · have hunit : IsUnit π := by
      rw [← Ideal.span_singleton_eq_top]; exact htop
    exact hunit.dvd
  · have : Nontrivial (valRingCp p ⧸ I) := Ideal.Quotient.nontrivial_iff.2 htop
    have : CharP (valRingCp p ⧸ I) p := by
      rw [CharP.charP_iff_prime_eq_zero hp.out]
      simpa only [map_natCast] using hq_p
    have : CharP (MvPowerSeries R (valRingCp p ⧸ I)) p := by
      refine ⟨fun n ↦ ?_⟩
      constructor
      · intro h0
        have hc := congrArg constantCoeff h0
        rw [map_natCast, map_zero] at hc
        exact (CharP.cast_eq_zero_iff (valRingCp p ⧸ I) p n).1 hc
      · intro hdvd
        ext e
        have hcast : (n : MvPowerSeries R (valRingCp p ⧸ I)) = C (n : valRingCp p ⧸ I) := by simp
        rw [hcast, coeff_C, map_zero]
        split_ifs
        · exact (CharP.cast_eq_zero_iff (valRingCp p ⧸ I) p n).2 hdvd
        · rfl
    have hsum_pow_map (s : Finset ℕ) (f : ℕ → MvPowerSeries R (valRingCp p ⧸ I)) :
        (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
      induction s using Finset.induction_on with
      | empty => simp [zero_pow hp.out.ne_zero]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]
    rw [map_sub, ← hq_iff]
    let N := d.degree + 1
    let P_N : MvPowerSeries R (valRingCp p) :=
      ∑ r ∈ Finset.range N, (X (g.symm^[r] (g.symm u)) : MvPowerSeries R (valRingCp p)) ^ p ^ r
    have hP_agree : coeff d (frobeniusArtinSeries (p := p) g (g.symm u) ^ p) = coeff d (P_N ^ p) :=
      hpow_agree p _ P_N N (fun e he ↦ hcoeff_A (g.symm u) e N he) d (Nat.lt_succ_self _)
    have hAu_eq : coeff d (frobeniusArtinSeries (p := p) g u - X u) =
        coeff d (∑ r ∈ Finset.range N, (X (g.symm^[r + 1] u) : MvPowerSeries R (valRingCp p)) ^ p ^ (r + 1)) := by
      rw [map_sub, hcoeff_A u d (N + 1) (by omega), Finset.sum_range_succ']
      simp only [Function.iterate_zero_apply, pow_zero, pow_one, map_add, add_sub_cancel_right]
    rw [hP_agree, hAu_eq, ← coeff_map, ← coeff_map, map_pow]
    congr 1
    dsimp only [P_N]
    rw [map_sum, hsum_pow_map, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Function.iterate_succ_apply, map_pow, map_X, ← pow_mul, ← pow_succ]

/-- Per-row weighted degree-`(p + 1)` Frobenius term `∑ i, d i • (A_i * (A_{m i} - X_{m i}))`
expanded into `varietySum` (valid for any odd prime `p`, with `2 * half = 1`). -/
def weightedRamifiedFrobCoeff (g m : Equiv.Perm R) (half : valRingCp p) (d : R → valRingCp p)
    (u : R) (e j : ℕ) : valRingCp p :=
  weightedRamifiedHessianCoeff g m (fun i ↦ half * d i) u e j +
    (if e = 0 ∧ j = 0 then half * d u else 0) -
    (if j = 0 then d (g^[e] u) else 0)

theorem sum_weightedRamifiedFrob_eq_varietySum (g m : Equiv.Perm R)
    (hm_inv : ∀ r : R, m (m r) = r) (hmg : ∀ r : R, m (g r) = g (m r))
    {half : valRingCp p} (hhalf : 2 * half = 1) (d : R → valRingCp p) :
    ∑ i : R, d i • (frobeniusArtinSeries (p := p) g i *
        (frobeniusArtinSeries (p := p) g (m i) - X (m i))) =
      varietySum (p := p) (fun r e ↦ m (g^[e] r)) (weightedRamifiedFrobCoeff g m half d) := by
  have h1 := sum_weightedRamifiedHessian_eq_varietySum (p := p) g m hm_inv hmg (fun i ↦ half * d i)
  have h2 : ∑ i : R, (half * d i) • ((X i : MvPowerSeries R (valRingCp p)) * X (m i)) =
      varietySum (p := p) (fun r e ↦ m (g^[e] r))
        (fun u e j ↦ if e = 0 ∧ j = 0 then half * d u else 0) := by
    simp only [varietySum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hhs := hasSum_varietyLabelSum (p := p) (fun r e ↦ m (g^[e] r))
      (fun u e j ↦ if e = 0 ∧ j = 0 then half * d u else 0) u
    have hsingle : HasSum (fun x : ℕ × ℕ ↦ (if x.1 = 0 ∧ x.2 = 0 then half * d u else 0) •
        (((X u : MvPowerSeries R (valRingCp p)) ^ p ^ x.1 * X (m (g^[x.1] u))) ^ p ^ x.2))
        ((half * d u) • ((X u : MvPowerSeries R (valRingCp p)) * X (m u))) := by
      have hs := hasSum_single (0, 0) (f := fun x : ℕ × ℕ ↦ (if x.1 = 0 ∧ x.2 = 0 then half * d u else 0) •
        (((X u : MvPowerSeries R (valRingCp p)) ^ p ^ x.1 * X (m (g^[x.1] u))) ^ p ^ x.2)) (fun x hx ↦ by
        have hnot : ¬(x.1 = 0 ∧ x.2 = 0) := fun ⟨h1, h2⟩ ↦ hx (Prod.ext h1 h2)
        simp [hnot])
      simpa using hs
    exact hsingle.unique hhs
  have h3 : ∑ i : R, d i • (frobeniusArtinSeries (p := p) g i * (X (m i) : MvPowerSeries R (valRingCp p))) =
      varietySum (p := p) (fun r e ↦ m (g^[e] r))
        (fun u e j ↦ if j = 0 then d (g^[e] u) else 0) := by
    ext k
    rw [map_sum]
    have hhs_var (u : R) := (hasSum_iff_hasSum_coeff.1 (hasSum_varietyLabelSum (p := p)
      (fun r e ↦ m (g^[e] r)) (fun u e j ↦ if j = 0 then d (g^[e] u) else 0) u)) k
    have hvar_eq : coeff k (varietySum (p := p) (fun r e ↦ m (g^[e] r))
        (fun u e j ↦ if j = 0 then d (g^[e] u) else 0)) =
        ∑ u : R, ∑ e ∈ Finset.range (k.degree + 1),
          d (g^[e] u) * coeff k ((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m (g^[e] u))) := by
      rw [varietySum, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← (hhs_var u).tsum_eq]
      rw [tsum_eq_sum (s := Finset.range (k.degree + 1) ×ˢ ({0} : Finset ℕ))]
      · simp only [Finset.sum_product, Finset.sum_singleton, ↓reduceIte, pow_zero, pow_one,
          coeff_smul]
      · rintro ⟨e, j⟩ hmem
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton, not_and] at hmem
        by_cases hj : j = 0
        · subst hj
          have hge : k.degree + 1 ≤ e := by have := hmem; omega
          have hlt : (k.degree : ℕ∞) < ((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e *
              X (m (g^[e] u))).order := by
            have h1 : ((p ^ e : ℕ) : ℕ∞) ≤ ((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e).order := by
              grw [← le_order_pow_of_constantCoeff_eq_zero _ (constantCoeff_X _)]
            have hlt_e : k.degree < p ^ e :=
              lt_of_lt_of_le (Nat.lt_succ_self k.degree) (hge.trans (Nat.lt_pow_self hp.out.one_lt).le)
            calc (k.degree : ℕ∞) < ((p ^ e : ℕ) : ℕ∞) := Nat.cast_lt.2 hlt_e
              _ ≤ ((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e).order := h1
              _ ≤ ((X u : MvPowerSeries R (valRingCp p)) ^ p ^ e).order +
                  (X (m (g^[e] u)) : MvPowerSeries R (valRingCp p)).order := le_self_add
              _ ≤ _ := le_order_mul
          simp only [↓reduceIte, pow_zero, pow_one, coeff_smul, coeff_of_lt_order hlt, mul_zero]
        · simp [hj]
    rw [hvar_eq]
    have hlhs_term (i : R) :
        coeff k (d i • (frobeniusArtinSeries (p := p) g i * (X (m i) : MvPowerSeries R (valRingCp p)))) =
          ∑ e ∈ Finset.range (k.degree + 1),
            d i * coeff k ((X (g.symm^[e] i) : MvPowerSeries R (valRingCp p)) ^ p ^ e * X (m i)) := by
      have hhs_i := ((hasSum_frobeniusArtinSeries (p := p) g i).mul_right
        (X (m i) : MvPowerSeries R (valRingCp p))).const_smul (d i)
      have hhs_c := (hasSum_iff_hasSum_coeff.1 hhs_i) k
      rw [← hhs_c.tsum_eq, tsum_eq_sum (s := Finset.range (k.degree + 1))]
      · refine Finset.sum_congr rfl fun e _ ↦ by rw [coeff_smul]
      · intro e he
        have hge : k.degree + 1 ≤ e := by simpa [Finset.mem_range] using he
        have hlt : (k.degree : ℕ∞) < ((X (g.symm^[e] i) : MvPowerSeries R (valRingCp p)) ^ p ^ e *
            X (m i)).order := by
          have h1 : ((p ^ e : ℕ) : ℕ∞) ≤ ((X (g.symm^[e] i) : MvPowerSeries R (valRingCp p)) ^ p ^ e).order := by
            grw [← le_order_pow_of_constantCoeff_eq_zero _ (constantCoeff_X _)]
          have hlt_e : k.degree < p ^ e :=
            lt_of_lt_of_le (Nat.lt_succ_self k.degree) (hge.trans (Nat.lt_pow_self hp.out.one_lt).le)
          exact (Nat.cast_lt.2 hlt_e).trans_le (h1.trans (le_self_add.trans le_order_mul))
        rw [coeff_smul, coeff_of_lt_order hlt, mul_zero]
    simp_rw [hlhs_term]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    refine (Fintype.sum_equiv (g ^ e) _ _ fun u ↦ ?_).symm
    have hpow_g : (g ^ e) u = g^[e] u := rfl
    have hinv_g : ∀ n (v : R), g.symm^[n] (g^[n] v) = v := fun n ↦ by
      induction n with
      | zero => intro v; rfl
      | succ n ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, g.symm_apply_apply]
    rw [hpow_g, hinv_g e u]
  have hcomb :
      ∑ i : R, d i • (frobeniusArtinSeries (p := p) g i *
          (frobeniusArtinSeries (p := p) g (m i) - X (m i))) =
        (∑ i : R, (half * d i) • (2 • (frobeniusArtinSeries (p := p) g i *
            frobeniusArtinSeries (p := p) g (m i)) - (X i : MvPowerSeries R (valRingCp p)) * X (m i))) +
        (∑ i : R, (half * d i) • ((X i : MvPowerSeries R (valRingCp p)) * X (m i))) -
        (∑ i : R, d i • (frobeniusArtinSeries (p := p) g i * (X (m i) : MvPowerSeries R (valRingCp p)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_sub, smul_sub, smul_sub, two_nsmul, smul_add]
    have h2h : (half * d i) • (frobeniusArtinSeries (p := p) g i * frobeniusArtinSeries (p := p) g (m i)) +
        (half * d i) • (frobeniusArtinSeries (p := p) g i * frobeniusArtinSeries (p := p) g (m i)) =
        d i • (frobeniusArtinSeries (p := p) g i * frobeniusArtinSeries (p := p) g (m i)) := by
      rw [← add_smul, show half * d i + half * d i = (2 * half) * d i by ring, hhalf, one_mul]
    rw [h2h]
    abel
  rw [hcomb, h1, h2, h3]
  ext k
  simp only [map_add, map_sub, varietySum, map_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hs1 := (hasSum_iff_hasSum_coeff.1 (hasSum_varietyLabelSum (p := p) (fun r e ↦ m (g^[e] r))
    (weightedRamifiedHessianCoeff g m (fun i ↦ half * d i)) u)) k
  have hs2 := (hasSum_iff_hasSum_coeff.1 (hasSum_varietyLabelSum (p := p) (fun r e ↦ m (g^[e] r))
    (fun u e j ↦ if e = 0 ∧ j = 0 then half * d u else 0) u)) k
  have hs3 := (hasSum_iff_hasSum_coeff.1 (hasSum_varietyLabelSum (p := p) (fun r e ↦ m (g^[e] r))
    (fun u e j ↦ if j = 0 then d (g^[e] u) else 0) u)) k
  have hs4 := (hasSum_iff_hasSum_coeff.1 (hasSum_varietyLabelSum (p := p) (fun r e ↦ m (g^[e] r))
    (weightedRamifiedFrobCoeff g m half d) u)) k
  have hsum := (hs1.add hs2).sub hs3
  exact hsum.unique (hs4.congr_fun fun x ↦ by
    simp only [weightedRamifiedFrobCoeff, coeff_smul]; ring)

/-- Combined per-row weighted ramified Hessian + degree-`(p + 1)` Frobenius congruence → `varietySum`. -/
lemma dvd_sub_varietySum_of_weightedRamifiedHessian_and_frob
    {π : valRingCp p} (hπ : π ∣ (p : valRingCp p)) {half : valRingCp p} (hhalf : 2 * half = 1)
    (c_h d_h : R → valRingCp p) (g m : Equiv.Perm R)
    (hm_inv : ∀ r : R, m (m r) = r) (hmg : ∀ r : R, m (g r) = g (m r))
    {Ξ : MvPowerSeries R (valRingCp p)}
    (hΞ : C π ∣ Ξ - (∑ i : R, c_h i •
        (2 • (frobeniusArtinSeries (p := p) g i * frobeniusArtinSeries (p := p) g (m i)) -
          (X i : MvPowerSeries R (valRingCp p)) * X (m i)) +
      ∑ i : R, d_h i •
        (frobeniusArtinSeries (p := p) g i * frobeniusArtinSeries (p := p) g (g.symm (m i)) ^ p))) :
    C π ∣ Ξ - varietySum (p := p) (fun r e ↦ m (g^[e] r))
      (fun u e j ↦ weightedRamifiedHessianCoeff g m c_h u e j +
        weightedRamifiedFrobCoeff g m half d_h u e j) := by
  have hfrob_dvd : C π ∣
      (∑ i : R, d_h i • (frobeniusArtinSeries (p := p) g i * frobeniusArtinSeries (p := p) g (g.symm (m i)) ^ p)) -
      (∑ i : R, d_h i • (frobeniusArtinSeries (p := p) g i * (frobeniusArtinSeries (p := p) g (m i) - X (m i)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [← smul_sub, ← mul_sub, smul_eq_C_mul]
    exact ((C_dvd_frobeniusArtinSeries_pow_sub hπ g (m i)).mul_left _).mul_left _
  have hsum_var :
      varietySum (p := p) (fun r e ↦ m (g^[e] r)) (weightedRamifiedHessianCoeff g m c_h) +
      varietySum (p := p) (fun r e ↦ m (g^[e] r)) (weightedRamifiedFrobCoeff g m half d_h) =
      varietySum (p := p) (fun r e ↦ m (g^[e] r))
        (fun u e j ↦ weightedRamifiedHessianCoeff g m c_h u e j +
          weightedRamifiedFrobCoeff g m half d_h u e j) := by
    ext k
    simp only [map_add, varietySum, map_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hs1 := (hasSum_iff_hasSum_coeff.1 (hasSum_varietyLabelSum (p := p) (fun r e ↦ m (g^[e] r))
      (weightedRamifiedHessianCoeff g m c_h) u)) k
    have hs2 := (hasSum_iff_hasSum_coeff.1 (hasSum_varietyLabelSum (p := p) (fun r e ↦ m (g^[e] r))
      (weightedRamifiedFrobCoeff g m half d_h) u)) k
    have hs3 := (hasSum_iff_hasSum_coeff.1 (hasSum_varietyLabelSum (p := p) (fun r e ↦ m (g^[e] r))
      (fun u e j ↦ weightedRamifiedHessianCoeff g m c_h u e j +
        weightedRamifiedFrobCoeff g m half d_h u e j) u)) k
    exact (hs1.add hs2).unique (hs3.congr_fun fun x ↦ by
      simp only [coeff_smul, add_mul])
  rw [← hsum_var, ← sum_weightedRamifiedHessian_eq_varietySum g m hm_inv hmg c_h,
    ← sum_weightedRamifiedFrob_eq_varietySum g m hm_inv hmg hhalf d_h]
  have hsplit : Ξ - (∑ i : R, c_h i • (2 • (frobeniusArtinSeries (p := p) g i * frobeniusArtinSeries (p := p) g (m i)) -
        (X i : MvPowerSeries R (valRingCp p)) * X (m i)) +
      ∑ i : R, d_h i • (frobeniusArtinSeries (p := p) g i * (frobeniusArtinSeries (p := p) g (m i) - X (m i)))) =
      (Ξ - (∑ i : R, c_h i • (2 • (frobeniusArtinSeries (p := p) g i * frobeniusArtinSeries (p := p) g (m i)) -
        (X i : MvPowerSeries R (valRingCp p)) * X (m i)) +
      ∑ i : R, d_h i • (frobeniusArtinSeries (p := p) g i * frobeniusArtinSeries (p := p) g (g.symm (m i)) ^ p))) +
      ((∑ i : R, d_h i • (frobeniusArtinSeries (p := p) g i * frobeniusArtinSeries (p := p) g (g.symm (m i)) ^ p)) -
      (∑ i : R, d_h i • (frobeniusArtinSeries (p := p) g i * (frobeniusArtinSeries (p := p) g (m i) - X (m i))))) := by
    ring
  rw [hsplit]
  exact dvd_add hΞ hfrob_dvd

/-- **Exact ramified `e_w = 2` Appell–Humbert Hessian expansion into `varietySum`**
(`auxiliary-upper-local-audit.md` §2 eqs. (2)–(3), `v5-M9-erh-2.md` eq. (33)):
for any finite residue-row set `R`, Frobenius permutation `g : Equiv.Perm R`, and commuting
involution `m : Equiv.Perm R` (`m (m r) = r`, `m (g r) = g (m r)`, e.g. complex conjugation on a
conjugate pair of ramified factors above `(δ)`),
`∑ i : R, (2 • (A_i * A_{m i}) - X i * X (m i)) = varietySum (fun r e ↦ m (g^[e] r)) (fun _ ↦ ramifiedHessianCoeff)`.
In particular, the `e = 0` bilinear Hessian term survives with coefficient `1`. -/
theorem sum_ramifiedHessian_eq_varietySum (g m : Equiv.Perm R)
    (hm_inv : ∀ r : R, m (m r) = r) (hmg : ∀ r : R, m (g r) = g (m r)) :
    ∑ i : R, (2 • (frobeniusArtinSeries (p := p) g i * frobeniusArtinSeries (p := p) g (m i)) -
        (X i : MvPowerSeries R (valRingCp p)) * X (m i)) =
      varietySum (p := p) (fun r e ↦ m (g^[e] r)) (fun _ ↦ ramifiedHessianCoeff) := by
  have h := sum_weightedRamifiedHessian_eq_varietySum (p := p) g m hm_inv hmg (fun _ ↦ (1 : valRingCp p))
  simp only [one_smul] at h
  refine h.trans ?_
  congr 1; funext u e j
  simp only [weightedRamifiedHessianCoeff, ramifiedHessianCoeff]
  split_ifs <;> ring

/-- **Ramified `e_w = 2` Appell–Humbert congruence → `varietySum` congruence (`auxiliary-upper-local-audit.md`
§2 eq. (2)):** any exponent `Ξ` congruent modulo `π` to `c_h • ∑_i (2 A_i A_{m i} - X_i X_{m i})`
satisfies `C π ∣ Ξ - varietySum (fun r e ↦ m (g^[e] r)) (fun _ e j ↦ c_h * ramifiedHessianCoeff e j)`. -/
lemma dvd_sub_varietySum_of_ramifiedHessian {π c_h : valRingCp p} (g m : Equiv.Perm R)
    (hm_inv : ∀ r : R, m (m r) = r) (hmg : ∀ r : R, m (g r) = g (m r))
    {Ξ : MvPowerSeries R (valRingCp p)}
    (hΞ : C π ∣ Ξ - c_h • ∑ i : R,
      (2 • (frobeniusArtinSeries (p := p) g i * frobeniusArtinSeries (p := p) g (m i)) -
        (X i : MvPowerSeries R (valRingCp p)) * X (m i))) :
    C π ∣ Ξ - varietySum (p := p) (fun r e ↦ m (g^[e] r))
      (fun _ e j ↦ c_h * ramifiedHessianCoeff (p := p) e j) := by
  have h_scale :
      c_h • varietySum (p := p) (fun r e ↦ m (g^[e] r)) (fun _ ↦ ramifiedHessianCoeff (p := p)) =
        varietySum (p := p) (fun r e ↦ m (g^[e] r))
          (fun _ e j ↦ c_h * ramifiedHessianCoeff (p := p) e j) := by
    simp only [varietySum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 := (hasSum_varietyLabelSum (p := p) (fun r e ↦ m (g^[e] r))
      (fun _ ↦ ramifiedHessianCoeff (p := p)) r).const_smul c_h
    have h2 : HasSum (fun x : ℕ × ℕ ↦ (c_h * ramifiedHessianCoeff (p := p) x.1 x.2) •
          ((X r : MvPowerSeries R (valRingCp p)) ^ p ^ x.1 * X (m (g^[x.1] r))) ^ p ^ x.2)
        (c_h • varietyLabelSum (p := p) (fun r e ↦ m (g^[e] r))
          (fun _ ↦ ramifiedHessianCoeff (p := p)) r) := by
      simpa only [mul_smul] using h1
    exact h2.unique (hasSum_varietyLabelSum (p := p) (fun r e ↦ m (g^[e] r))
      (fun _ e j ↦ c_h * ramifiedHessianCoeff (p := p) e j) r)
  rwa [sum_ramifiedHessian_eq_varietySum g m hm_inv hmg, h_scale] at hΞ

end RamifiedHessian

/-! ## 6. `embValRing`-span closure for common-frame product representations (`erh-17`) -/

section SpanClosure

/-- **`embValRing`-span closure for the common-frame product representation (`erh-17` eq. (7)):**
if every generator `f ∈ S_gen` has `((J f).map ιₚ) = U * H_f` with `H_f(ϖ z) ∈ seriesToCp.range`
for a fixed `U : MvPowerSeries (Φ × c) ℂ_[P_aux]`, then EVERY element of
`Submodule.span embValRing S_gen` has the same representation with the same `U`. -/
lemma auxPrime_rep_of_span_embValRing {P_aux : ℕ} [Fact P_aux.Prime] [PadicPlace P_aux]
    {Φ c M : Type} [AddCommGroup M] [Module ℂ M]
    (J : M →ₗ[ℂ] MvPowerSeries (Φ × c) ℂ)
    (ϖ : Φ → ℂ_[P_aux]) (U : MvPowerSeries (Φ × c) ℂ_[P_aux])
    (S_gen : Set M)
    (h_gen : ∀ f ∈ S_gen, ∃ H_f : MvPowerSeries (Φ × c) ℂ_[P_aux],
      H_f.rescale (fun z : Φ × c ↦ ϖ z.1) ∈ seriesToCp.range ∧
      (J f).map ιₚ = U * H_f)
    {f : M} (hf : f ∈ Submodule.span embValRing S_gen) :
    ∃ H_f : MvPowerSeries (Φ × c) ℂ_[P_aux],
      H_f.rescale (fun z : Φ × c ↦ ϖ z.1) ∈ seriesToCp.range ∧
      (J f).map ιₚ = U * H_f := by
  refine Submodule.span_induction (fun x hx ↦ h_gen x hx)
    ⟨0, ⟨0, by simp⟩, by simp⟩
    (fun x y _ _ ⟨Hx, hHx_int, hHx_eq⟩ ⟨Hy, hHy_int, hHy_eq⟩ ↦ ?_)
    (fun a x _ ⟨Hx, hHx_int, hHx_eq⟩ ↦ ?_) hf
  · obtain ⟨Wx, hWx⟩ := hHx_int
    obtain ⟨Wy, hWy⟩ := hHy_int
    refine ⟨Hx + Hy, ⟨Wx + Wy, by rw [map_add, map_add, hWx, hWy]⟩, ?_⟩
    rw [map_add, map_add, hHx_eq, hHy_eq, mul_add]
  · obtain ⟨Wx, hWx⟩ := hHx_int
    have ha_norm : ‖ιₚ (a : ℂ)‖ ≤ 1 := a.property
    let aO : valRingCp P_aux := ⟨ιₚ (a : ℂ), ha_norm⟩
    refine ⟨(aO : ℂ_[P_aux]) • Hx, ⟨aO • Wx, ?_⟩, ?_⟩
    · rw [seriesToCp_smul, hWx]
      ext α
      simp [MvPowerSeries.coeff_rescale, mul_left_comm]
    · have h_smul : (a • x : M) = (a : ℂ) • x := rfl
      rw [h_smul, map_smul, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C,
        ← MvPowerSeries.smul_eq_C_mul, hHx_eq, mul_smul_comm]

end SpanClosure

/-! ### §7. Concrete ramified `e_w = 2` Appell–Humbert Hessian from `CMLattice` (`k = ℚ` curve) -/

section RamifiedCMLattice

open MvPowerSeries WithPiTopology

/-- Exact `P_aux`-adic norm of `auxPrimePiRam`: `‖π_ram‖ = P_aux ^ (-1 / 2)`. -/
lemma norm_auxPrimePiRam (P_aux : ℕ) [hP : Fact P_aux.Prime] :
    ‖(auxPrimePiRam P_aux : ℂ_[P_aux])‖ = (P_aux : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hP_pos : (0 : ℝ) < P_aux := Nat.cast_pos.2 hP.out.pos
  have h_sq : ‖(auxPrimePiRam P_aux : ℂ_[P_aux])‖ ^ 2 = (P_aux : ℝ)⁻¹ := by
    rw [← norm_pow, ← Subring.coe_pow, auxPrimePiRam_sq, Subring.coe_natCast, norm_p_eq_inv]
  have h_rhs : ((P_aux : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (P_aux : ℝ)⁻¹ := by
    rw [← Real.rpow_mul_natCast hP_pos.le]
    norm_num
    exact Real.rpow_neg_one _
  exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hP_pos.le _) two_ne_zero).1
    (h_sq.trans h_rhs.symm)

/-- In `valRingCp P_aux`, `auxPrimePiRam P_aux` divides `piPrimeInt P_aux` (both have norm
`P_aux ^ (-1 / 2)`). -/
lemma auxPrimePiRam_dvd_piPrimeInt (P_aux : ℕ) [hP : Fact P_aux.Prime] [PadicPlace P_aux] :
    auxPrimePiRam P_aux ∣ piPrimeInt (p := P_aux) P_aux := by
  rw [dvd_iff_norm_le, norm_piPrimeInt, norm_auxPrimePiRam, piPrimeValuation, ite_eq_left rfl]

/-- **Concrete ramified `e_w = 2` Appell–Humbert Hessian factorization on `C : CMLattice P_aux`:**
packages `C.exists_scaled_formalParam`, `C.exists_rescale_theta_eq_mul_expSubst`, and
`C.exists_seriesToCp_eq_exponentSeries_of_ramified` into the exact `AuxPrimeGeometricData`
normal-form & Hessian congruence modulo `auxPrimePiRam P_aux` with scale
`auxPrimeClassScale P_aux true * auxPrimeCommonKappa P_aux`. -/
theorem auxPrime_cmCurve_ramified_hessian {P_aux : ℕ}
    [PrimeSevenModEight P_aux] [PadicPlace P_aux] (C : CMLattice P_aux) :
    ∃ (ϖ : ℂ_[P_aux]) (c_ram : valRingCp P_aux) (W Ξ : MvPowerSeries Unit (valRingCp P_aux)),
      ‖ϖ‖ = (P_aux : ℝ) ^ (-(1 / (2 * ((P_aux : ℝ) - 1)))) ∧
      MvPowerSeries.constantCoeff Ξ = 0 ∧
      MvPowerSeries.rescale (fun _ : Unit ↦ ϖ) (taylorVia ιₚ C.θ : MvPowerSeries Unit ℂ_[P_aux]) =
        seriesToCp W * expSubst (((auxPrimeClassScale P_aux true : ℂ_[P_aux]) *
          auxPrimeCommonKappa P_aux) • seriesToCp Ξ) ∧
      MvPowerSeries.C (auxPrimePiRam P_aux) ∣
        Ξ - c_ram • ∑ i : Unit,
          (2 • (frobeniusArtinSeries (p := P_aux) (1 : Equiv.Perm Unit) i *
            frobeniusArtinSeries (p := P_aux) (1 : Equiv.Perm Unit) ((1 : Equiv.Perm Unit) i)) -
            (MvPowerSeries.X i : MvPowerSeries Unit (valRingCp P_aux)) *
              MvPowerSeries.X ((1 : Equiv.Perm Unit) i)) := by
  have hP : P_aux.Prime := Fact.out
  have hP_pos : (0 : ℝ) < P_aux := Nat.cast_pos.2 hP.pos
  have hPm1_ne : (P_aux : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (mod_cast hP.ne_one)
  have h_chi : chiK P_aux P_aux = 0 := chiK_eq_zero_of_ramified rfl
  have hp_ns : chiK P_aux P_aux ≠ 1 := by simp [h_chi]
  have hq : primeNorm P_aux P_aux = P_aux := by simp [primeNorm, h_chi]
  have hp_ne_two : P_aux ≠ 2 := ne_two_of_chiK_ne_one hp_ns
  obtain ⟨ϖ, Y, hϖ, hTY, -, hY⟩ := C.exists_scaled_formalParam (p := P_aux)
  obtain ⟨W, hW⟩ :=
    C.exists_rescale_theta_eq_mul_expSubst (ne_zero_of_norm_eq_rpow hϖ) hϖ.le
  have h_cop2 : P_aux.Coprime 2 := (Nat.coprime_primes hP Nat.prime_two).2 hp_ne_two
  have h_two_unit : IsUnit ((2 : ℕ) : valRingCp P_aux) :=
    isUnit_integer_iff_norm_eq_one.2 (h_cop2.norm_natCast_eq_one ℂ_[P_aux])
  obtain ⟨half, h_half⟩ : ∃ half : valRingCp P_aux, 2 * half = 1 := h_two_unit.exists_right_inv
  set Pser : PowerSeries (valRingCp P_aux) := primePowerSeries (valRingCp P_aux) P_aux Set.univ
  have hY_sq_congr : PowerSeries.C (piPrimeInt P_aux) ∣ Y ^ 2 - Pser ^ 2 :=
    C_dvd_sq_sub_primePowerSeries_univ_sq hY hq
  have h_coeff2 : PowerSeries.coeff 2 (Pser ^ 2) = 1 := by
    simpa using coeff_primePowerSeries_univ_sq (R := valRingCp P_aux) hp_ne_two 0 0
  have hY_two : piPrimeInt P_aux ∣ 1 - PowerSeries.coeff 2 (Y ^ 2) := by
    rw [dvd_sub_comm, ← h_coeff2, ← map_sub]
    obtain ⟨Q, hQ⟩ := hY_sq_congr
    exact ⟨PowerSeries.coeff 2 Q, by simpa [PowerSeries.coeff_C_mul] using congrArg (PowerSeries.coeff 2) hQ⟩
  obtain ⟨Ξ₀, l, hΞ₀, hΞ₀_congr⟩ :=
    C.exists_seriesToCp_eq_exponentSeries_of_ramified rfl hϖ hTY hY_two h_half
  have hΞ₀_zero : MvPowerSeries.constantCoeff Ξ₀ = 0 := by
    change PowerSeries.constantCoeff Ξ₀ = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← ZeroMemClass.coe_eq_zero,
      ← coeff_seriesToCp, hΞ₀, C.coeff_exponentSeries_eq_zero_of_lt hp_ns (leastFlatDegree_pos _ _)]
  have hϖ_norm : ‖ϖ‖ = (P_aux : ℝ) ^ (-(1 / (2 * ((P_aux : ℝ) - 1)))) := by
    rw [hϖ, varpiValuation_self]
    congr 1; ring
  -- Compare `ϖ ^ (P_aux + 1) / P_aux` with `auxPrimeClassScale true * auxPrimeCommonKappa`: same norm.
  set κ_ram : ℂ_[P_aux] :=
    (auxPrimeClassScale P_aux true : ℂ_[P_aux]) * auxPrimeCommonKappa P_aux
  have hκ_ram_norm : ‖κ_ram‖ = (P_aux : ℝ) ^ (1 / 2 - 1 / ((P_aux : ℝ) - 1)) := by
    have hmul := norm_auxPrimeClassScale_mul_kappa_mul_localMod P_aux true
    rw [norm_mul] at hmul
    have hpi : ‖(auxPrimeLocalMod P_aux true : ℂ_[P_aux])‖ = (P_aux : ℝ) ^ (-(1 / 2 : ℝ)) :=
      norm_auxPrimePiRam P_aux
    rw [hpi] at hmul
    have hpi_pos : (0 : ℝ) < (P_aux : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hP_pos _
    have hdiv : ‖κ_ram‖ = (P_aux : ℝ) ^ (-(1 / ((P_aux : ℝ) - 1)) : ℝ) /
        (P_aux : ℝ) ^ (-(1 / 2 : ℝ)) := eq_div_of_mul_eq hpi_pos.ne' hmul
    rw [hdiv, ← Real.rpow_sub hP_pos]
    congr 1; ring
  have h_cϖ_norm : ‖ϖ ^ (P_aux + 1) / (P_aux : ℂ_[P_aux])‖ = ‖κ_ram‖ := by
    rw [norm_div, norm_pow, hϖ_norm, norm_p_eq_inv, div_inv_eq_mul,
      ← Real.rpow_mul_natCast hP_pos.le, ← Real.rpow_add_one hP_pos.ne', hκ_ram_norm]
    congr 1
    push_cast
    field_simp [hPm1_ne]
    ring
  have hκ_ram_ne : κ_ram ≠ 0 := by
    rw [← norm_ne_zero_iff, hκ_ram_norm]
    exact (Real.rpow_pos_of_pos hP_pos _).ne'
  let u_κ : valRingCp P_aux :=
    ⟨(ϖ ^ (P_aux + 1) / (P_aux : ℂ_[P_aux])) / κ_ram, by
      show ‖(ϖ ^ (P_aux + 1) / (P_aux : ℂ_[P_aux])) / κ_ram‖ ≤ 1
      rw [norm_div, h_cϖ_norm, div_self (norm_ne_zero_iff.2 hκ_ram_ne)]⟩
  have h_cϖ_eq : ϖ ^ (P_aux + 1) / (P_aux : ℂ_[P_aux]) = κ_ram * (u_κ : ℂ_[P_aux]) := by
    dsimp only [u_κ]
    exact (mul_div_cancel₀ _ hκ_ram_ne).symm
  -- Identify `primePowerSeries (valRingCp P_aux) P_aux Set.univ` with `frobeniusArtinSeries 1 ()`.
  have hPser_eq : (Pser : MvPowerSeries Unit (valRingCp P_aux)) =
      frobeniusArtinSeries (p := P_aux) (1 : Equiv.Perm Unit) () := by
    have hsum : HasSum (fun j : ℕ ↦
        (MvPowerSeries.X () : MvPowerSeries Unit (valRingCp P_aux)) ^ P_aux ^ j)
        (frobeniusArtinSeries (p := P_aux) (1 : Equiv.Perm Unit) ()) := by
      simpa only [Equiv.Perm.one_apply] using
        hasSum_frobeniusArtinSeries (p := P_aux) (1 : Equiv.Perm Unit) ()
    refine PowerSeries.ext fun n ↦ ?_
    have h_app := (hasSum_iff_hasSum_coeff.1 hsum (Finsupp.single () n)).tsum_eq
    have hcoeff_frob :
        PowerSeries.coeff n (frobeniusArtinSeries (p := P_aux) (1 : Equiv.Perm Unit) ()) =
          if ∃ j : ℕ, n = P_aux ^ j then 1 else 0 := by
      change MvPowerSeries.coeff (Finsupp.single () n)
          (frobeniusArtinSeries (p := P_aux) (1 : Equiv.Perm Unit) ()) = _
      rw [← h_app]
      by_cases h_ex : ∃ j : ℕ, n = P_aux ^ j
      · obtain ⟨j₀, hj₀⟩ := h_ex
        rw [ite_eq_left ⟨j₀, hj₀⟩, tsum_eq_single j₀]
        · change PowerSeries.coeff n (PowerSeries.X ^ P_aux ^ j₀) = 1
          rw [PowerSeries.coeff_X_pow, ite_eq_left hj₀]
        · intro j hj
          change PowerSeries.coeff n (PowerSeries.X ^ P_aux ^ j) = 0
          rw [PowerSeries.coeff_X_pow, ite_eq_right]
          intro h_eq
          exact hj ((Nat.pow_right_injective hP.one_lt) (h_eq.symm.trans hj₀))
      · rw [ite_eq_right h_ex]
        rw [tsum_eq_sum (s := (∅ : Finset ℕ))]
        · exact Finset.sum_empty
        · intro j _
          change PowerSeries.coeff n (PowerSeries.X ^ P_aux ^ j) = 0
          rw [PowerSeries.coeff_X_pow, ite_eq_right]
          intro h_eq
          exact h_ex ⟨j, h_eq⟩
    rw [hcoeff_frob]
    simp [Pser, primePowerSeries]
  refine ⟨ϖ, u_κ * l * half, W, u_κ • Ξ₀, hϖ_norm, by simp [hΞ₀_zero], ?_, ?_⟩
  · -- Rescaling of `C.θ` with `κ_ram • (u_κ • Ξ₀)`.
    have h_res :
        MvPowerSeries.rescale (fun _ : Unit ↦ ϖ) (taylorVia ιₚ C.θ : MvPowerSeries Unit ℂ_[P_aux]) =
          PowerSeries.rescale ϖ (taylorVia ιₚ C.θ) := by
      refine PowerSeries.ext fun n ↦ ?_
      change MvPowerSeries.coeff (Finsupp.single () n)
          (MvPowerSeries.rescale (fun _ : Unit ↦ ϖ)
            (taylorVia ιₚ C.θ : MvPowerSeries Unit ℂ_[P_aux])) = _
      rw [MvPowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
      simp [Finsupp.prod_single_index]
    rw [h_res, hW, ← hΞ₀, h_cϖ_eq, seriesToCp_smul, smul_smul]
  · -- Ramified Hessian congruence modulo `auxPrimePiRam P_aux`.
    have h_dvd_raw : PowerSeries.C (piPrimeInt P_aux) ∣
        Ξ₀ - l • (Pser ^ 2 - half • PowerSeries.X ^ 2) :=
      dvd_sub_smul_of_dvd_sub hΞ₀_congr (by rwa [sub_sub_sub_cancel_right])
    have h_dvd_pi : MvPowerSeries.C (auxPrimePiRam P_aux) ∣
        Ξ₀ - l • (Pser ^ 2 - half • PowerSeries.X ^ 2) :=
      (map_dvd MvPowerSeries.C (auxPrimePiRam_dvd_piPrimeInt P_aux)).trans h_dvd_raw
    have h_dvd_scaled : MvPowerSeries.C (auxPrimePiRam P_aux) ∣
        u_κ • Ξ₀ - (u_κ * l) • (Pser ^ 2 - half • PowerSeries.X ^ 2) := by
      have h_eq : u_κ • Ξ₀ - (u_κ * l) • (Pser ^ 2 - half • PowerSeries.X ^ 2) =
          MvPowerSeries.C u_κ * (Ξ₀ - l • (Pser ^ 2 - half • PowerSeries.X ^ 2)) := by
        rw [mul_sub, ← MvPowerSeries.smul_eq_C_mul, ← MvPowerSeries.smul_eq_C_mul, mul_smul]
      rw [h_eq]
      exact h_dvd_pi.mul_left _
    have h_target :
        (u_κ * l * half) • ∑ i : Unit,
            (2 • (frobeniusArtinSeries (p := P_aux) (1 : Equiv.Perm Unit) i *
              frobeniusArtinSeries (p := P_aux) (1 : Equiv.Perm Unit) ((1 : Equiv.Perm Unit) i)) -
              (MvPowerSeries.X i : MvPowerSeries Unit (valRingCp P_aux)) *
                MvPowerSeries.X ((1 : Equiv.Perm Unit) i)) =
          (u_κ * l) • ((Pser : MvPowerSeries Unit (valRingCp P_aux)) ^ 2 -
            half • (PowerSeries.X : MvPowerSeries Unit (valRingCp P_aux)) ^ 2) := by
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Equiv.Perm.one_apply, ← hPser_eq]
      have hX : (PowerSeries.X : MvPowerSeries Unit (valRingCp P_aux)) = MvPowerSeries.X () := rfl
      have h2smul : (2 : ℕ) • ((Pser : MvPowerSeries Unit (valRingCp P_aux)) * Pser) =
          (2 : valRingCp P_aux) • (Pser * Pser) := by
        rw [two_nsmul, two_smul]
      rw [hX, smul_sub, smul_sub, sq, sq, h2smul, smul_smul, smul_smul]
      have h2 : u_κ * l * half * 2 = u_κ * l := by
        calc u_κ * l * half * 2 = u_κ * l * (2 * half) := by ring
          _ = u_κ * l := by rw [h_half, mul_one]
      rw [h2]
    rw [h_target]
    exact h_dvd_scaled

end RamifiedCMLattice

/-! ### §8. Exact intrinsic `P.localWeight` Cartier rate at `P.d = Norm_{k/ℚ}(P.δ)` -/

section IntrinsicLocalWeightRate

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The intrinsic local Cartier rate at `P.d = Norm_{k/ℚ}(P.δ)` and a finite place `q : FinPlace k`,
defined directly from the tree's `P.localWeight`:
`auxPrimeLocalWeightRate P q = ∑' e : ℕ, P.localWeight q e / P.d ^ e`. -/
def auxPrimeLocalWeightRate (P : New.Parameters k) (q : FinPlace k) : ℝ :=
  ∑' e : ℕ, P.localWeight q e / (P.d : ℝ) ^ e

/-- Since `P.localWeight q 0 = 0`, `auxPrimeLocalWeightRate P q` equals the positive-exponent sum
`∑' t : ℕ, if 0 < t then P.localWeight q t / P.d ^ t else 0`. -/
lemma auxPrimeLocalWeightRate_eq_tsum_pos (P : New.Parameters k) (q : FinPlace k) :
    (∑' t : ℕ, if 0 < t then P.localWeight q t / (P.d : ℝ) ^ t else 0) =
      auxPrimeLocalWeightRate P q := by
  rw [auxPrimeLocalWeightRate]
  refine tsum_congr fun t ↦ ?_
  rcases t.eq_zero_or_pos with rfl | ht
  · simp [P.localWeight_zero]
  · simp [ht]

/-- **Exact closed form of `auxPrimeLocalWeightRate` at every prime `q ∣ P.d` of `k`:**
for every `q ∈ finPlacesAbove k P.d` (covering `(P.δ)` ramified `χ_q = 0`, unramified split
`χ_q = 1`, and unramified inert `χ_q = -1` uniformly),
`∑' e, P.localWeight q e / P.d ^ e = (1 / 2) * (1 / (P.d - 1) - χ_q / (P.d ^ f_q - χ_q))`. -/
theorem auxPrimeLocalWeightRate_eq (P : New.Parameters k) {q : FinPlace k}
    (hq : q ∈ finPlacesAbove k P.d) :
    auxPrimeLocalWeightRate P q =
      (1 / 2 : ℝ) * (1 / ((P.d : ℝ) - 1) -
        (P.quadChar q.asIdeal).re /
          ((P.d : ℝ) ^ q.asIdeal.inertiaDeg ℤ - (P.quadChar q.asIdeal).re)) := by
  have hP_prime : P.d.Prime := P.d_prime
  have hP_gt1 : (1 : ℝ) < P.d := mod_cast hP_prime.one_lt
  have hP_pos : (0 : ℝ) < P.d := by linarith
  have hP_ne : (P.d : ℝ) ≠ 0 := hP_pos.ne'
  have hPm1_ne : (P.d : ℝ) - 1 ≠ 0 := sub_ne_zero.2 hP_gt1.ne'
  have hP_cop : P.d.Coprime P.q₀ := (parameters_d_sq_eq_one_and_pow_ne_neg_one P).2.2
  have hnot_discr : ¬(P.d : ℤ) ∣ NumberField.discr k :=
    auxPrime_not_dvd_discr_k_of_coprime_q₀ P hP_cop
  have h_mem : (P.d : 𝓞 k) ∈ q.asIdeal := (mem_finPlacesAbove_iff hP_prime).1 hq
  have he1 : q.asIdeal.ramificationIdx ℤ = 1 :=
    ramificationIdx_eq_one_of_not_dvd_discr hnot_discr h_mem
  set f : ℕ := q.asIdeal.inertiaDeg ℤ
  have hf_pos : 0 < f := Ideal.inertiaDeg_pos (R := ℤ) (q := q.asIdeal)
  set χ : ℝ := (P.quadChar q.asIdeal).re
  have hχ_pow (m : ℕ) : (P.quadChar q.asIdeal ^ m).re = χ ^ m := by
    rcases P.quadChar_prime_values q with h | h | h
    · rw [h]
      simp only [χ, h, Complex.zero_re]
      cases m with
      | zero => simp
      | succ m => simp
    · simp [χ, h]
    · simp only [χ, h, Complex.neg_re, Complex.one_re]
      have hcast : ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by norm_cast
      rw [hcast, Complex.ofReal_re]
  have hχ_abs : |χ| ≤ 1 := by
    rcases P.quadChar_prime_values q with h | h | h <;> simp [χ, h]
  have hPf_ge : (P.d : ℝ) ≤ (P.d : ℝ) ^ f :=
    le_self_pow₀ hP_gt1.le hf_pos.ne'
  have hPf_pos : (0 : ℝ) < (P.d : ℝ) ^ f := pow_pos hP_pos f
  have hPf_sub_pos : 0 < (P.d : ℝ) ^ f - χ := by
    have : χ ≤ 1 := (abs_le.1 hχ_abs).2
    linarith
  have h_r_abs : |χ / (P.d : ℝ) ^ f| < 1 := by
    rw [abs_div, abs_of_pos hPf_pos, div_lt_one hPf_pos]
    linarith
  have h_inv_lt : (P.d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hP_gt1
  let a : ℕ → ℝ := fun e ↦ if e = 0 then 0 else (1 / 2 : ℝ) * ((P.d : ℝ)⁻¹) ^ e
  let b : ℕ → ℝ := fun e ↦
    if e = 0 then 0 else if f ∣ e then (1 / 2 : ℝ) * χ ^ (e / f) / (P.d : ℝ) ^ e else 0
  have h_term (e : ℕ) : P.localWeight q e / (P.d : ℝ) ^ e = a e - b e := by
    dsimp only [a, b]
    rw [Parameters.localWeight]
    split_ifs with he hdvd
    · simp
    · rw [he1, Nat.cast_one, div_one, hχ_pow, div_eq_mul_inv, inv_pow]
      ring
    · rw [div_eq_mul_inv, inv_pow]
      ring
  have ha_summ : Summable a := by
    refine ((summable_geometric_of_lt_one (by positivity) h_inv_lt).mul_left (1 / 2 : ℝ)).of_nonneg_of_le
      (fun e ↦ by dsimp only [a]; split_ifs <;> positivity) fun e ↦ ?_
    dsimp only [a]
    split_ifs
    · positivity
    · exact le_rfl
  have hb_summ : Summable b := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) h_inv_lt).mul_left (1 / 2 : ℝ)) fun e ↦ ?_
    dsimp only [b]
    split_ifs with he hdvd
    · simp
    · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
        abs_pow, abs_of_pos (pow_pos hP_pos e), div_eq_mul_inv, inv_pow]
      have hpow_le : |χ| ^ (e / f) ≤ 1 := pow_le_one₀ (abs_nonneg _) hχ_abs
      have hmul : (1 / 2 : ℝ) * |χ| ^ (e / f) ≤ 1 / 2 := mul_le_of_le_one_right (by positivity) hpow_le
      exact mul_le_mul_of_nonneg_right hmul (by positivity)
    · simp
  have ha_sum : ∑' e : ℕ, a e = (1 / 2 : ℝ) * (1 / ((P.d : ℝ) - 1)) := by
    rw [ha_summ.tsum_eq_zero_add]
    have h0 : a 0 = 0 := by simp [a]
    rw [h0, zero_add]
    have h_shift : (fun e : ℕ ↦ a (e + 1)) =
        fun e : ℕ ↦ ((1 / 2 : ℝ) * (P.d : ℝ)⁻¹) * ((P.d : ℝ)⁻¹) ^ e := by
      ext e
      simp only [a, Nat.succ_ne_zero, ↓reduceIte, pow_succ']
      ring
    rw [h_shift, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h_inv_lt]
    field_simp [hP_ne, hPm1_ne]
  have hb_sum : ∑' e : ℕ, b e = (1 / 2 : ℝ) * (χ / ((P.d : ℝ) ^ f - χ)) := by
    let φ : ℕ → ℕ := fun m ↦ f * (m + 1)
    have hφ_inj : Function.Injective φ := fun m₁ m₂ h ↦ by
      dsimp only [φ] at h
      exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left hf_pos h)
    have hφ_supp : Function.support b ⊆ Set.range φ := by
      intro e he
      by_contra hnot
      apply he
      dsimp only [b]
      split_ifs with he0 hdvd
      · rfl
      · exfalso
        obtain ⟨k, rfl⟩ := hdvd
        cases k with
        | zero => exact he0 (mul_zero f)
        | succ m => exact hnot ⟨m, rfl⟩
      · rfl
    rw [← hφ_inj.tsum_eq hφ_supp]
    have h_comp : (fun m : ℕ ↦ b (φ m)) =
        fun m : ℕ ↦ ((1 / 2 : ℝ) * (χ / (P.d : ℝ) ^ f)) * (χ / (P.d : ℝ) ^ f) ^ m := by
      ext m
      have hne : f * (m + 1) ≠ 0 := mul_ne_zero hf_pos.ne' (Nat.succ_ne_zero m)
      have hdvd : f ∣ f * (m + 1) := dvd_mul_right f (m + 1)
      simp only [b, φ, hne, hdvd, ↓reduceIte, Nat.mul_div_cancel_left _ hf_pos]
      rw [pow_mul, mul_div_assoc, ← div_pow, pow_succ']
      ring
    rw [h_comp, tsum_mul_left, tsum_geometric_of_abs_lt_one h_r_abs]
    have h1_sub : 1 - χ / (P.d : ℝ) ^ f ≠ 0 := by
      intro h0
      have h_eq : χ / (P.d : ℝ) ^ f = 1 := by linarith
      have : χ = (P.d : ℝ) ^ f := (div_eq_one_iff_eq hPf_pos.ne').1 h_eq
      linarith
    field_simp [hPf_pos.ne', hPf_sub_pos.ne', h1_sub]
  rw [auxPrimeLocalWeightRate, show (fun e : ℕ ↦ P.localWeight q e / (P.d : ℝ) ^ e) =
      fun e ↦ a e - b e from funext h_term, ha_summ.tsum_sub hb_summ, ha_sum, hb_sum]
  ring

/-- At the unique ramified degree-1 prime `(P.δ)` above `P.d`, `auxPrimeLocalWeightRate` equals
`1 / (2 * (P.d - 1))` unconditionally for every totally real `k`. -/
lemma auxPrimeLocalWeightRate_ramifiedPlaceOfDelta (P : New.Parameters k) :
    auxPrimeLocalWeightRate P
        (ramifiedPlaceOfDelta (P_aux := P.d)
          (by rw [Parameters.d, Ideal.absNorm_span_singleton])) =
      1 / (2 * ((P.d : ℝ) - 1)) := by
  have hP_eq : P.d = (Algebra.norm ℤ P.δ).natAbs := by
    rw [Parameters.d, Ideal.absNorm_span_singleton]
  have h_mem := ramifiedPlaceOfDelta_mem_finPlacesAbove hP_eq
  have h0 : P.quadChar (ramifiedPlaceOfDelta hP_eq).asIdeal = 0 :=
    (P.quadChar_prime_eq_zero_iff (ramifiedPlaceOfDelta hP_eq)).2 rfl
  have hPm1_ne : (P.d : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (mod_cast P.d_prime.ne_one)
  rw [auxPrimeLocalWeightRate_eq P h_mem, h0, Complex.zero_re, zero_div, sub_zero]
  field_simp [hPm1_ne]

end IntrinsicLocalWeightRate

end ERH

end
