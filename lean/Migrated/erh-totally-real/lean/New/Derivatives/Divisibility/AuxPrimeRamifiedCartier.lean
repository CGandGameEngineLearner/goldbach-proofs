import Lib.CM.Integrality.ThetaExponentNormalForm
import Lib.CM.Integrality.WildThetaDisc
import New.Derivatives.Divisibility.AuxPrimeMarkedRadii
import New.Derivatives.Divisibility.AuxPrimeObjects
import New.Derivatives.Divisibility.PatternCountObjects

/-!
# Multivariate Ramified-Block Multiplication-to-Hessian Theorem at `P.d = Norm(P.δ)`

Proves the general-`k` ramified-block arithmetic and formal-group multiplication-to-Hessian
reduction for `ERH.AuxPrimeRankOneForm` (`rankOneForm_at_d` of
`ERH.ThetaModelEndpointDivisibilityInputs`):

1. **Unconditional ramified-block arithmetic on `Parameters k` (all totally real `k`, all `s : ℕ`):**
   - `ERH.AuxPrimeRamified.digit_eq_one_of_ram` and `ERH.AuxPrimeRamified.radius_eq_of_ram`:
     at every mark `τ : P.Φ s` above `(P.δ)` (`‖ιₚ (Φ τ (P.rE s))‖ < 1`), the marked Cartier
     radius `(AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s` equals the constant
     `1 / (2 * (P.d - 1))`.
   - `ERH.AuxPrimeRamified.placeRow_eq_of_ram` and `ERH.AuxPrimeRamified.phi_rE_eq_of_ram`:
     all ramified marks lie above the **unique** real embedding `ς₀ : InfinitePlace k` with
     `primeBelow ς₀ = ramifiedPlaceOfDelta`, so `Φ τ (P.rE s)` is constant across the entire
     ramified block.
   - `ERH.AuxPrimeRamified.norm_delta_eq_inv_d_of_ram` and `ERH.AuxPrimeRamified.norm_rE_eq_rpow_of_ram`:
     `‖ιₚ (ς₀ P.δ)‖ = P.d⁻¹` and `‖ιₚ (Φ τ (P.rE s))‖ = P.d ^ (-1/2)`.
2. **Frobenius–Artin recurrence congruence (`C_dvd_sub_frobeniusArtinSeries`):**
   any integral chart `Y` with `constantCoeff (Y r) = 0` and
   `C π ∣ Y r - (X r + Y (g.symm r) ^ p)` (for `π ∣ p`) automatically satisfies
   `C π ∣ Y r - frobeniusArtinSeries g r`.
3. **General multivariate ramified multiplication-to-Hessian theorem
   (`exists_ramified_hessian_of_multiplication` and `exists_ramified_block_of_multiplication`):**
   eliminates the exponential normal form `(W_ram, Ξ_ram, c_ram)` and the Frobenius–Artin Hessian
   congruence `C (auxPrimePiRam P.d) ∣ Ξ_ram - c_ram • ∑ (2 • A_r A_{m r} - X_r X_{m r})`
   completely for every totally real `k` and every stage `s : ℕ`, deriving them directly from:
   - the canonical `(ZMod P.d)ˣ`-similitude / off-character radius bound,
   - the ramified formal-group Frobenius congruence `Y r ≡ X r + Y (g.symm r) ^ P.d (mod π_ram)`,
   - the multivariate `[P.rF]`-multiplication congruence
     `ramQ • mvLogOf Θ - rescale ramPi (mvLogOf Θ) = ramPi • G(t • Y)`
     with degree-2 character-`ν` leading form proportional to `∑ r, X r * X (m r)`.

## Next consumer
* `ERH.AuxPrimeUnramified` (`New/Derivatives/Divisibility/AuxPrimeUnramifiedCartier.lean`) and
  `ERH.AuxPrimeMarked.BlockFactors.ofCanonicalTwoBlocks` /
  `ERH.VacuumDescent.CubicalFibreModel.SignedCharts.HasCanonicalAuxBasis`
  (`New/Derivatives/Divisibility/AuxPrimeCanonicalBlocks.lean` → `EndpointInputs.lean`
  `rankOneForm_at_d`).
-/

noncomputable section

open Finset MvPowerSeries New New.Raynaud NumberField WithPiTopology
open scoped Classical NumberField

namespace ERH.AuxPrimeRamified

/-! ## 1. Unconditional Ramified-Block Arithmetic on `Parameters k` -/

section RamifiedBlockArithmetic

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable (P : Parameters k) (s : ℕ) [PadicPlace P.d]

/-- The ramified row block above `(P.δ)` at prime `p = P.d` and stage `s`. -/
abbrev RamRow : Type :=
  {τ : P.Φ s // ‖ιₚ (Φ τ (P.rE s))‖ < 1}

omit [PadicPlace P.d] in
/-- The prime `P.d` is always at least `3` (coprime to `P.q₀`, which is even). -/
theorem three_le_d : 3 ≤ P.d := by
  have h2 : ¬P.d ∣ 2 := fun h ↦ by
    have hd2 : P.d = 2 := (Nat.prime_dvd_prime_iff_eq P.d_prime Nat.prime_two).1 h
    have hcop := (P.coprime_q₁_d 0).symm
    have h2_q0 : 2 ∣ P.q₀ := P.two_dvd_q₀
    have h2_q1 : 2 ∣ P.q₁ 0 := dvd_trans h2_q0 (P.q₀.dvd_mul_right _)
    rw [hd2] at hcop
    exact Nat.prime_two.ne_one (Nat.dvd_one.1 (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h2_q1))
  have hge2 := P.d_prime.two_le
  have hne2 : P.d ≠ 2 := fun h ↦ h2 (h ▸ dvd_rfl)
  omega

omit [PadicPlace P.d] in
/-- The prime `P.d` is always at least `5` (coprime to `P.q₀`, which is divisible by `6`). -/
theorem five_le_d : 5 ≤ P.d := by
  have h3_le := three_le_d P
  have hne3 : P.d ≠ 3 := fun hd3 ↦ by
    have hcop := (P.coprime_q₁_d 0).symm
    have h3_q1 : 3 ∣ P.q₁ 0 := dvd_trans P.three_dvd_q₀ (P.q₀.dvd_mul_right _)
    rw [hd3] at hcop
    exact (by decide : 3 ≠ 1) (Nat.dvd_one.1 (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h3_q1))
  have hne4 : P.d ≠ 4 := fun hd4 ↦ by
    have := P.d_prime
    rw [hd4] at this
    exact (by decide : ¬Nat.Prime 4) this
  omega

/-- Every mark in the ramified block above `(P.δ)` has `AuxPrimeMarked.digit P s τ e = 1` for
every `e : ℕ`, unconditionally for every totally real `k`. -/
theorem digit_eq_one_of_ram {τ : P.Φ s} (hram : ‖ιₚ (Φ τ (P.rE s))‖ < 1) (e : ℕ) :
    AuxPrimeMarked.digit P s τ e = 1 := by
  have hcop := (P.coprime_q₁_d s).symm
  have hnot_q1 : ¬P.d ∣ P.q₁ s := fun h ↦
    P.d_prime.ne_one (Nat.dvd_one.1 (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h))
  have hcp : P.IsConjugatePartner s P.d e τ :=
    ⟨hnot_q1, P.d_not_dvd_discr, Or.inl ⟨rfl, hram⟩⟩
  simp [AuxPrimeMarked.digit, hcp, hram]

/-- **Constant Cartier radius across the entire ramified block (all totally real `k`):**
for every `τ : P.Φ s` with `‖ιₚ (Φ τ (P.rE s))‖ < 1`,
`(AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s = 1 / (2 * (P.d - 1))`. -/
theorem radius_eq_of_ram {τ : P.Φ s} (hram : ‖ιₚ (Φ τ (P.rE s))‖ < 1) :
    (AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s =
      1 / (2 * ((P.d : ℝ) - 1)) := by
  have hL : 0 < AuxPrimeMarked.period P s := orderOf_pos _
  have hp1 : (1 : ℝ) < P.d := mod_cast P.d_prime.one_lt
  have hPm1 : (P.d : ℝ) - 1 ≠ 0 := sub_ne_zero.2 hp1.ne'
  have hpL_gt : (1 : ℝ) < (P.d : ℝ) ^ AuxPrimeMarked.period P s :=
    one_lt_pow₀ hp1 hL.ne'
  have hpL_sub_ne : (P.d : ℝ) ^ AuxPrimeMarked.period P s - 1 ≠ 0 := sub_ne_zero.2 hpL_gt.ne'
  have hnum : (AuxPrimeMarked.numer P s τ : ℝ) =
      ((P.d : ℝ) ^ AuxPrimeMarked.period P s - 1) / ((P.d : ℝ) - 1) := by
    rw [AuxPrimeMarked.numer]
    have h1 :
        ∑ j ∈ range (AuxPrimeMarked.period P s),
            P.d ^ (AuxPrimeMarked.period P s - 1 - j) * AuxPrimeMarked.digit P s τ (j + 1) =
          ∑ j ∈ range (AuxPrimeMarked.period P s), P.d ^ j := by
      have h_d1 :
          ∑ j ∈ range (AuxPrimeMarked.period P s),
              P.d ^ (AuxPrimeMarked.period P s - 1 - j) * AuxPrimeMarked.digit P s τ (j + 1) =
            ∑ j ∈ range (AuxPrimeMarked.period P s), P.d ^ (AuxPrimeMarked.period P s - 1 - j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [digit_eq_one_of_ram P s hram, mul_one]
      rw [h_d1]
      exact Finset.sum_range_reflect (fun j ↦ P.d ^ j) (AuxPrimeMarked.period P s)
    rw [h1]
    push_cast
    exact geom_sum_eq hp1.ne' (AuxPrimeMarked.period P s)
  have hden : (AuxPrimeMarked.denom P s : ℝ) =
      2 * ((P.d : ℝ) ^ AuxPrimeMarked.period P s - 1) := by
    have hpow_ge : 1 ≤ P.d ^ AuxPrimeMarked.period P s :=
      Nat.one_le_pow _ _ P.d_prime.pos
    simp [AuxPrimeMarked.denom, Nat.cast_sub hpow_ge]
  rw [hnum, hden]
  field_simp [hPm1, hpL_sub_ne]

omit [PadicPlace P.d] in
private lemma d_eq_norm_natAbs : P.d = (Algebra.norm ℤ P.δ).natAbs :=
  Ideal.absNorm_span_singleton P.δ

/-- If `ς : InfinitePlace k` satisfies `‖ιₚ (ς.embedding (P.δ : k))‖ < 1`, then
`primeBelow ς = ramifiedPlaceOfDelta (d_eq_norm_natAbs P)`. -/
theorem primeBelow_eq_ramifiedPlaceOfDelta_of_norm_lt {ς : InfinitePlace k}
    (hlt : ‖ιₚ (ς.embedding (P.δ : k))‖ < 1) :
    primeBelow ς (p := P.d) = ramifiedPlaceOfDelta (d_eq_norm_natAbs P) := by
  have hmem : P.δ ∈ (primeBelow ς (p := P.d)).asIdeal := by
    rw [primeBelow_eq_placeOfEmb, mem_placeOfEmb]
    exact hlt
  have hle : Ideal.span {P.δ} ≤ (primeBelow ς (p := P.d)).asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).2 hmem
  have hmax : (Ideal.span {P.δ}).IsMaximal :=
    P.isPrime_span_δ.1.isMaximal P.isPrime_span_δ.2.1
  exact IsDedekindDomain.HeightOneSpectrum.ext
    ((hmax.eq_of_le (primeBelow ς (p := P.d)).isPrime.ne_top hle).symm)

/-- For every `τ : P.Φ s` with `‖ιₚ (Φ τ (P.rE s))‖ < 1`,
`primeBelow (P.placeRow s τ) = ramifiedPlaceOfDelta (d_eq_norm_natAbs P)`. -/
theorem primeBelow_placeRow_eq_ramifiedPlaceOfDelta {τ : P.Φ s}
    (hram : ‖ιₚ (Φ τ (P.rE s))‖ < 1) :
    primeBelow (P.placeRow s τ) (p := P.d) = ramifiedPlaceOfDelta (d_eq_norm_natAbs P) := by
  have hq0 : P.quadChar (primeBelow (P.placeRow s τ) (p := P.d)).asIdeal = 0 :=
    (P.norm_phi_rE_lt_one_iff_quadChar_eq_zero τ).1 hram
  exact IsDedekindDomain.HeightOneSpectrum.ext ((P.quadChar_prime_eq_zero_iff _).1 hq0)

/-- Any two real places `ς₁, ς₂ : InfinitePlace k` lying over the degree-1 prime `(P.δ)` are equal. -/
theorem infPlace_eq_of_primeBelow_eq_ramifiedPlaceOfDelta {ς₁ ς₂ : InfinitePlace k}
    (h₁ : primeBelow ς₁ (p := P.d) = ramifiedPlaceOfDelta (d_eq_norm_natAbs P))
    (h₂ : primeBelow ς₂ (p := P.d) = ramifiedPlaceOfDelta (d_eq_norm_natAbs P)) :
    ς₁ = ς₂ := by
  let w₀ : FinPlace k := ramifiedPlaceOfDelta (d_eq_norm_natAbs P)
  have : Finite (𝓞 k ⧸ w₀.asIdeal) := w₀.asIdeal.finiteQuotientOfFreeOfNeBot w₀.ne_bot
  let _ : Fintype (𝓞 k ⧸ w₀.asIdeal) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 k ⧸ w₀.asIdeal) = P.d := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply]
    exact (Ideal.absNorm_apply w₀.asIdeal).symm.trans (absNorm_ramifiedPlaceOfDelta (d_eq_norm_natAbs P))
  let _ : Field (𝓞 k ⧸ w₀.asIdeal) := Ideal.Quotient.field w₀.asIdeal
  have hchar : CharP (𝓞 k ⧸ w₀.asIdeal) P.d := by
    have hmem_d : (P.d : 𝓞 k) ∈ w₀.asIdeal :=
      (mem_finPlacesAbove_iff P.d_prime).1 (ramifiedPlaceOfDelta_mem_finPlacesAbove (d_eq_norm_natAbs P))
    have h0 : ((P.d : ℕ) : 𝓞 k ⧸ w₀.asIdeal) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk w₀.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
      exact hmem_d
    exact (CharP.charP_iff_prime_eq_zero P.d_prime).2 h0
  let φ : ZMod P.d →+* 𝓞 k ⧸ w₀.asIdeal := ZMod.castHom dvd_rfl (𝓞 k ⧸ w₀.asIdeal)
  have hsurj : Function.Surjective φ :=
    (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq (by rw [ZMod.card, hcard]))).1 φ.injective
  let A : ValuationSubring ℂ_[P.d] := (NormedField.valuation (K := ℂ_[P.d])).valuationSubring
  have hA_iff (z : ℂ_[P.d]) : A.valuation z < 1 ↔ ‖z‖ < 1 := by
    have h_eqv := (NormedField.valuation (K := ℂ_[P.d])).isEquiv_valuation_valuationSubring
    rw [← not_le, ← map_one A.valuation, ← h_eqv 1 z, map_one, not_le, NormedField.valuation_apply]
    exact Iff.rfl
  have hA : A.valuation (P.d : ℂ_[P.d]) < 1 := by
    rw [hA_iff, norm_p_eq_inv]
    exact inv_lt_one_of_one_lt₀ (mod_cast P.d_prime.one_lt)
  have h_emb_eq : ιₚ.comp ς₁.embedding = ιₚ.comp ς₂.embedding := by
    refine ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr hA P.d_not_dvd_discr fun x ↦ ?_
    rw [hA_iff]
    obtain ⟨n, hn⟩ := hsurj (Ideal.Quotient.mk w₀.asIdeal x)
    have hmem_sub : x - (n.val : 𝓞 k) ∈ w₀.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast, ← hn]
      have hφ : φ n = (n.val : 𝓞 k ⧸ w₀.asIdeal) := by
        have h1 : φ (n.val : ZMod P.d) = (n.val : 𝓞 k ⧸ w₀.asIdeal) := map_natCast φ n.val
        rwa [ZMod.natCast_zmod_val] at h1
      rw [hφ, sub_self]
    have hlt₁ : ‖ιₚ (ς₁.embedding x) - (n.val : ℂ_[P.d])‖ < 1 := by
      have h1 : x - (n.val : 𝓞 k) ∈ (primeBelow ς₁ (p := P.d)).asIdeal := h₁ ▸ hmem_sub
      rw [primeBelow_eq_placeOfEmb, mem_placeOfEmb] at h1
      have hsub : (ιₚ.comp ς₁.embedding) (algebraMap (𝓞 k) k (x - (n.val : 𝓞 k))) =
          ιₚ (ς₁.embedding x) - (n.val : ℂ_[P.d]) := by
        rw [map_sub, map_natCast, RingHom.comp_apply, map_sub, map_natCast, map_sub, map_natCast]
      rwa [hsub] at h1
    have hlt₂ : ‖ιₚ (ς₂.embedding x) - (n.val : ℂ_[P.d])‖ < 1 := by
      have h2 : x - (n.val : 𝓞 k) ∈ (primeBelow ς₂ (p := P.d)).asIdeal := h₂ ▸ hmem_sub
      rw [primeBelow_eq_placeOfEmb, mem_placeOfEmb] at h2
      have hsub : (ιₚ.comp ς₂.embedding) (algebraMap (𝓞 k) k (x - (n.val : 𝓞 k))) =
          ιₚ (ς₂.embedding x) - (n.val : ℂ_[P.d]) := by
        rw [map_sub, map_natCast, RingHom.comp_apply, map_sub, map_natCast, map_sub, map_natCast]
      rwa [hsub] at h2
    have hsplit : (ιₚ.comp ς₁.embedding) x - (ιₚ.comp ς₂.embedding) x =
        (ιₚ (ς₁.embedding x) - (n.val : ℂ_[P.d])) - (ιₚ (ς₂.embedding x) - (n.val : ℂ_[P.d])) := by
      simp [RingHom.comp_apply]
    rw [hsplit, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt hlt₁ (by rw [norm_neg]; exact hlt₂))
  have h_C_eq : ς₁.embedding = ς₂.embedding :=
    RingHom.ext fun x ↦ ιₚ.injective (RingHom.congr_fun h_emb_eq x)
  rw [← InfinitePlace.mk_embedding ς₁, ← InfinitePlace.mk_embedding ς₂, h_C_eq]

/-- **Uniqueness of the ramified base row (all totally real `k`):**
all marks `τ₁, τ₂ : P.Φ s` lying above `(P.δ)` share the exact same real embedding
`P.placeRow s τ₁ = P.placeRow s τ₂`. -/
theorem placeRow_eq_of_ram {τ₁ τ₂ : P.Φ s}
    (h₁ : ‖ιₚ (Φ τ₁ (P.rE s))‖ < 1) (h₂ : ‖ιₚ (Φ τ₂ (P.rE s))‖ < 1) :
    P.placeRow s τ₁ = P.placeRow s τ₂ :=
  infPlace_eq_of_primeBelow_eq_ramifiedPlaceOfDelta P
    (primeBelow_placeRow_eq_ramifiedPlaceOfDelta P s h₁)
    (primeBelow_placeRow_eq_ramifiedPlaceOfDelta P s h₂)

/-- **Constancy of `Φ τ (P.rE s)` across the entire ramified block (all totally real `k`):**
every `τ₁, τ₂ : P.Φ s` lying above `(P.δ)` evaluates `P.rE s = √(−P.δ)` to the exact same
complex number. -/
theorem phi_rE_eq_of_ram {τ₁ τ₂ : P.Φ s}
    (h₁ : ‖ιₚ (Φ τ₁ (P.rE s))‖ < 1) (h₂ : ‖ιₚ (Φ τ₂ (P.rE s))‖ < 1) :
    Φ τ₁ (P.rE s) = Φ τ₂ (P.rE s) := by
  rw [P.phi_rE s τ₁, P.phi_rE s τ₂, placeRow_eq_of_ram P s h₁ h₂]

private lemma prod_norm_delta_eq_inv_d :
    ∏ ς : InfinitePlace k, ‖ιₚ (ς.embedding (P.δ : k))‖ = (P.d : ℝ)⁻¹ := by
  have hprod_emb : ∏ φ : k →+* ℂ, φ (P.δ : k) = ((Algebra.norm ℚ (P.δ : k) : ℚ) : ℂ) := by
    have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ (P.δ : k)
    have h_eq : (∏ φ : k →ₐ[ℚ] ℂ, φ (P.δ : k)) = ∏ φ : k →+* ℂ, φ (P.δ : k) :=
      Fintype.prod_equiv
        { toFun := AlgHom.toRingHom, invFun := RingHom.toRatAlgHom
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
    simpa only [← h_eq, eq_ratCast] using h1.symm
  let hreal_equiv : InfinitePlace k ≃ (k →+* ℂ) :=
    { toFun := InfinitePlace.embedding
      invFun := InfinitePlace.mk
      left_inv := InfinitePlace.mk_embedding
      right_inv := fun φ ↦ by
        have hmk := InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (InfinitePlace.mk φ))
        rcases hmk with h | h
        · exact h
        · ext x
          have hx : starRingEnd ℂ ((InfinitePlace.mk φ).embedding x) = φ x :=
            RingHom.congr_fun h x
          have hreal : starRingEnd ℂ (φ x) = φ x :=
            RingHom.congr_fun (ComplexEmbedding.isReal_iff.1
              (InfinitePlace.isReal_mk_iff.1 (NumberField.IsTotallyReal.isReal (InfinitePlace.mk φ)))) x
          have hconj_eq := congrArg (starRingEnd ℂ) hx
          rw [starRingEnd_self_apply] at hconj_eq
          exact hconj_eq.trans hreal }
  have hprod_inf : ∏ ς : InfinitePlace k, ς.embedding (P.δ : k) =
      ((Algebra.norm ℚ (P.δ : k) : ℚ) : ℂ) := by
    rw [← hprod_emb]
    exact Fintype.prod_equiv hreal_equiv (fun ς ↦ ς.embedding (P.δ : k))
      (fun φ ↦ φ (P.δ : k)) fun _ ↦ rfl
  have hnorm_Z : (Algebra.norm ℚ (P.δ : k) : ℚ) = (Algebra.norm ℤ P.δ : ℤ) := by
    exact_mod_cast (Algebra.coe_norm_int P.δ).symm
  have habs : (Algebra.norm ℤ P.δ).natAbs = P.d := (d_eq_norm_natAbs P).symm
  have hnorm_prod : ‖ιₚ (∏ ς : InfinitePlace k, ς.embedding (P.δ : k))‖ = (P.d : ℝ)⁻¹ := by
    rw [hprod_inf, hnorm_Z, Rat.cast_intCast, map_intCast]
    have hcast : ‖((Algebra.norm ℤ P.δ : ℤ) : ℂ_[P.d])‖ = ‖((Algebra.norm ℤ P.δ).natAbs : ℂ_[P.d])‖ := by
      rcases Int.natAbs_eq (Algebra.norm ℤ P.δ) with h | h
      · conv_lhs => rw [h]
        simp
      · conv_lhs => rw [h]
        simp
    rw [hcast, habs, norm_p_eq_inv]
  rwa [map_prod, norm_prod] at hnorm_prod

/-- **Exact `P.d`-adic norm of `P.δ` at the unique ramified real place (`‖ιₚ (ς₀ P.δ)‖ = P.d⁻¹`):**
holds unconditionally for every totally real `k`. -/
theorem norm_delta_eq_inv_d_of_ram {τ : P.Φ s} (hram : ‖ιₚ (Φ τ (P.rE s))‖ < 1) :
    ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ = (P.d : ℝ)⁻¹ := by
  set ς₀ : InfinitePlace k := P.placeRow s τ
  have hς₀ : primeBelow ς₀ (p := P.d) = ramifiedPlaceOfDelta (d_eq_norm_natAbs P) :=
    primeBelow_placeRow_eq_ramifiedPlaceOfDelta P s hram
  have hother : ∀ ς : InfinitePlace k, ς ≠ ς₀ → ‖ιₚ (ς.embedding (P.δ : k))‖ = 1 := by
    intro ς hne
    have hle : ‖ιₚ (ς.embedding (P.δ : k))‖ ≤ 1 :=
      norm_le_one_of_isIntegral (ιₚ.comp ς.embedding) P.δ.2
    refine le_antisymm hle (not_lt.1 fun hlt ↦ hne ?_)
    exact infPlace_eq_of_primeBelow_eq_ramifiedPlaceOfDelta P
      (primeBelow_eq_ramifiedPlaceOfDelta_of_norm_lt P hlt) hς₀
  have hnorm_prod := prod_norm_delta_eq_inv_d P
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ς₀)] at hnorm_prod
  have hrest : ∏ ς ∈ Finset.univ.erase ς₀, ‖ιₚ (ς.embedding (P.δ : k))‖ = 1 :=
    Finset.prod_eq_one fun ς hς ↦ hother ς (Finset.mem_erase.1 hς).1
  rwa [hrest, mul_one] at hnorm_prod

/-- **Exact `P.d`-adic norm of `P.rE s` on the ramified block (`‖ιₚ (Φ τ (P.rE s))‖ = P.d ^ (-1/2)`):**
holds unconditionally for every totally real `k`. -/
theorem norm_rE_eq_rpow_of_ram {τ : P.Φ s} (hram : ‖ιₚ (Φ τ (P.rE s))‖ < 1) :
    ‖ιₚ (Φ τ (P.rE s))‖ = (P.d : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hP_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
  have hsq : ‖ιₚ (Φ τ (P.rE s))‖ ^ 2 = (P.d : ℝ)⁻¹ := by
    rw [← norm_pow, ← map_pow, ← map_pow]
    have hrE_sq : (P.rE s) ^ 2 = -algebraMap k (P.E s) (P.δ : k) := by
      rw [Parameters.rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)]
    have hrow_δ : Φ τ (algebraMap k (P.E s) (P.δ : k)) = (P.placeRow s τ).embedding (P.δ : k) :=
      RingHom.congr_fun (P.placeRow_embedding s τ).symm (P.δ : k)
    rw [hrE_sq, map_neg, map_neg, norm_neg, hrow_δ]
    exact norm_delta_eq_inv_d_of_ram P s hram
  have hrhs : ((P.d : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (P.d : ℝ)⁻¹ := by
    rw [← Real.rpow_mul_natCast hP_pos.le]
    norm_num
    exact Real.rpow_neg_one _
  exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hP_pos.le _) two_ne_zero).1
    (hsq.trans hrhs.symm)

/-- The ramified block `RamRow P s` is nonempty for every totally real `k` and every stage `s`. -/
theorem nonempty_ramRow : Nonempty (RamRow P s) := by
  have hprod := prod_norm_delta_eq_inv_d P
  have hlt1 : (P.d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast P.d_prime.one_lt)
  have hex : ∃ ς₀ : InfinitePlace k, ‖ιₚ (ς₀.embedding (P.δ : k))‖ < 1 := by
    by_contra hall
    push Not at hall
    have hge1 : (1 : ℝ) ≤ ∏ ς : InfinitePlace k, ‖ιₚ (ς.embedding (P.δ : k))‖ := by
      have hsub : ∀ s : Finset (InfinitePlace k),
          (1 : ℝ) ≤ ∏ ς ∈ s, ‖ιₚ (ς.embedding (P.δ : k))‖ := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact one_le_mul_of_one_le_of_one_le (hall a) ih
      exact hsub Finset.univ
    linarith
  obtain ⟨ς₀, hς₀_lt⟩ := hex
  have hς₀ : primeBelow ς₀ (p := P.d) = ramifiedPlaceOfDelta (d_eq_norm_natAbs P) :=
    primeBelow_eq_ramifiedPlaceOfDelta_of_norm_lt P hς₀_lt
  -- Lift `ς₀ : InfinitePlace k` to a complex embedding of `P.E s`, then to a CM-type mark `τ : P.Φ s`.
  let e_k : k →+* ℂ := ς₀.embedding
  let _ : Algebra k ℂ := e_k.toAlgebra
  let ψ : P.E s →ₐ[k] ℂ := IsAlgClosed.lift
  let τ : P.Φ s := InfinitePlace.mk ψ.toRingHom
  have hrow : P.placeRow s τ = ς₀ := by
    have hcomp : (Φ τ).comp (algebraMap k (P.E s)) = e_k := by
      have hmk := InfinitePlace.mk_eq_iff.1 (PlaceEmbedding.mk_Φ τ)
      rcases hmk with h | h
      · ext x
        rw [RingHom.comp_apply, RingHom.congr_fun h _]
        exact ψ.commutes x
      · ext x
        rw [RingHom.comp_apply]
        have hx : starRingEnd ℂ (Φ τ (algebraMap k (P.E s) x)) = e_k x := by
          have h1 : starRingEnd ℂ (Φ τ (algebraMap k (P.E s) x)) = ψ (algebraMap k (P.E s) x) :=
            RingHom.congr_fun h _
          exact h1.trans (ψ.commutes x)
        have hreal : starRingEnd ℂ (e_k x) = e_k x :=
          RingHom.congr_fun (ComplexEmbedding.isReal_iff.1
            (InfinitePlace.isReal_iff.1 (NumberField.IsTotallyReal.isReal ς₀))) x
        have hconj_eq := congrArg (starRingEnd ℂ) hx
        rw [starRingEnd_self_apply] at hconj_eq
        exact hconj_eq.trans hreal
    rw [Parameters.placeRow, ← PlaceEmbedding.mk_Φ τ, InfinitePlace.comap_mk, hcomp]
    exact InfinitePlace.mk_embedding ς₀
  refine ⟨⟨τ, ?_⟩⟩
  rw [P.norm_phi_rE_lt_one_iff_quadChar_eq_zero, hrow, hς₀, P.quadChar_prime_eq_zero_iff]
  rfl

/-- Canonical ramified uniformizer `π₀ = ιₚ (Φ τ₀ (P.rE s)) ∈ ℂ_[P.d]`, constant across the
entire ramified block `RamRow P s`. -/
def ramPi : ℂ_[P.d] :=
  ιₚ (Φ (nonempty_ramRow P s).some.val (P.rE s))

/-- Canonical ramified base norm `q₀ = ιₚ ((P.placeRow s τ₀).embedding P.δ) ∈ ℂ_[P.d]`,
satisfying `ramPi ^ 2 = -ramQ` and `‖ramQ‖ = P.d⁻¹`. -/
def ramQ : ℂ_[P.d] :=
  ιₚ ((P.placeRow s (nonempty_ramRow P s).some.val).embedding (P.δ : k))

theorem ramPi_eq (r : RamRow P s) : ramPi P s = ιₚ (Φ r.val (P.rE s)) :=
  congrArg ιₚ (phi_rE_eq_of_ram P s (nonempty_ramRow P s).some.property r.property)

theorem ramQ_eq (r : RamRow P s) : ramQ P s = ιₚ ((P.placeRow s r.val).embedding (P.δ : k)) := by
  rw [ramQ, placeRow_eq_of_ram P s (nonempty_ramRow P s).some.property r.property]

theorem ramPi_sq : (ramPi P s) ^ 2 = -ramQ P s := by
  rw [ramPi, ramQ, ← map_pow, ← map_neg]
  congr 1
  have hrE_sq : (P.rE s) ^ 2 = -algebraMap k (P.E s) (P.δ : k) := by
    rw [Parameters.rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)]
  have hrow_δ : Φ (nonempty_ramRow P s).some.val (algebraMap k (P.E s) (P.δ : k)) =
      (P.placeRow s (nonempty_ramRow P s).some.val).embedding (P.δ : k) :=
    RingHom.congr_fun (P.placeRow_embedding s _).symm (P.δ : k)
  rw [← map_pow, hrE_sq, map_neg, hrow_δ]

theorem norm_ramPi : ‖ramPi P s‖ = (P.d : ℝ) ^ (-(1 / 2 : ℝ)) :=
  norm_rE_eq_rpow_of_ram P s (nonempty_ramRow P s).some.property

theorem norm_ramQ : ‖ramQ P s‖ = (P.d : ℝ)⁻¹ :=
  norm_delta_eq_inv_d_of_ram P s (nonempty_ramRow P s).some.property

end RamifiedBlockArithmetic

/-! ## 2. Frobenius–Artin Recurrence Congruence in Arbitrary Dimension -/

section FrobeniusArtinRecurrence

variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [Fintype R] [DecidableEq R]

private lemma dvd_add_pow_sub_add_pow {A : Type*} [CommRing A] {π : A}
    (hπ : π ∣ (p : A)) (a b : A) :
    π ∣ (a + b) ^ p - (a ^ p + b ^ p) := by
  rw [add_pow]
  have hsplit :
      ∑ m ∈ range (p + 1), a ^ m * b ^ (p - m) * (p.choose m : A) =
        b ^ p + (∑ m ∈ Ioo 0 p, a ^ m * b ^ (p - m) * (p.choose m : A)) + a ^ p := by
    rw [range_add_one, sum_insert (by simp)]
    have hr : range p = insert 0 (Ioo 0 p) := by
      ext m
      simp only [mem_range, mem_insert, mem_Ioo]
      have := hp.out.pos
      omega
    rw [hr, sum_insert (by simp)]
    simp [add_comm]
  rw [hsplit]
  have hsub :
      b ^ p + (∑ m ∈ Ioo 0 p, a ^ m * b ^ (p - m) * (p.choose m : A)) + a ^ p - (a ^ p + b ^ p) =
        ∑ m ∈ Ioo 0 p, a ^ m * b ^ (p - m) * (p.choose m : A) := by ring
  rw [hsub]
  refine Finset.dvd_sum fun m hm ↦ ?_
  obtain ⟨h0, hlt⟩ := mem_Ioo.1 hm
  obtain ⟨k, hk⟩ := hp.out.dvd_choose_self h0.ne' hlt
  have hdvd : π ∣ (p.choose m : A) := by
    rw [hk, Nat.cast_mul]
    exact dvd_mul_of_dvd_left hπ _
  exact dvd_mul_of_dvd_right hdvd _

omit [Fintype R] [DecidableEq R] in
private lemma hasSum_frobArtin (g : Equiv.Perm R) (r : R) :
    HasSum (fun k : ℕ ↦ (X (g.symm^[k] r) : MvPowerSeries R (valRingCp p)) ^ p ^ k)
      (frobeniusArtinSeries (p := p) g r) := by
  have h_ord (k : ℕ) : ((p ^ k : ℕ) : ℕ∞) ≤
      ((X (g.symm^[k] r) : MvPowerSeries R (valRingCp p)) ^ p ^ k).order := by
    grw [← le_order_pow_of_constantCoeff_eq_zero _ (constantCoeff_X _)]
  have h_ex : ∃ S : MvPowerSeries R (valRingCp p),
      HasSum (fun k : ℕ ↦ (X (g.symm^[k] r) : MvPowerSeries R (valRingCp p)) ^ p ^ k) S := by
    let S : MvPowerSeries R (valRingCp p) := fun d ↦ ∑ k ∈ Finset.range (d.degree + 1),
        coeff d ((X (g.symm^[k] r) : MvPowerSeries R (valRingCp p)) ^ p ^ k)
    refine ⟨S, ?_⟩
    rw [hasSum_iff_hasSum_coeff]
    intro d
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range (d.degree + 1)) fun k hk ↦ ?_
    have hgt : d.degree < p ^ k := by
      have h1 : d.degree + 1 ≤ k := by simpa [Finset.mem_range] using hk
      exact lt_of_lt_of_le (Nat.lt_succ_self d.degree)
        (h1.trans (Nat.lt_pow_self hp.out.one_lt).le)
    exact coeff_of_lt_order ((Nat.cast_lt.2 hgt).trans_le (h_ord k))
  obtain ⟨S, hS⟩ := h_ex
  simpa [frobeniusArtinSeries, hS.tsum_eq] using hS

omit [Fintype R] in
private lemma C_dvd_frobeniusArtinSeries_sub_add_pow {π : valRingCp p} (hπ : π ∣ (p : valRingCp p))
    (g : Equiv.Perm R) (r : R) :
    C π ∣ frobeniusArtinSeries (p := p) g r -
      (X r + frobeniusArtinSeries (p := p) g (g.symm r) ^ p) := by
  rw [C_dvd_iff_forall_dvd_coeff]
  intro d
  set N : ℕ := d.degree + 1
  let A_trunc (r' : R) (M : ℕ) : MvPowerSeries R (valRingCp p) :=
    ∑ k ∈ range M, (X (g.symm^[k] r') : MvPowerSeries R (valRingCp p)) ^ p ^ k
  have hA_eq (r' : R) (M : ℕ) (hM : N ≤ M) (e : R →₀ ℕ) (he : e.degree ≤ d.degree) :
      coeff e (frobeniusArtinSeries (p := p) g r') = coeff e (A_trunc r' M) := by
    have hhs := (hasSum_iff_hasSum_coeff.1 (hasSum_frobArtin (p := p) g r')) e
    dsimp only [A_trunc]
    rw [← hhs.tsum_eq, map_sum]
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [mem_range, not_lt] at hk
    rw [coeff_X_pow]
    refine ite_eq_right fun h_eq ↦ ?_
    have hdeg := congrArg Finsupp.degree h_eq
    rw [Finsupp.degree_single] at hdeg
    have hlt : e.degree < p ^ k :=
      lt_of_le_of_lt he (lt_of_lt_of_le (Nat.lt_succ_self d.degree)
        ((hM.trans hk).trans (Nat.lt_pow_self hp.out.one_lt).le))
    omega
  have hpow_eq :
      coeff d (frobeniusArtinSeries (p := p) g (g.symm r) ^ p) =
        coeff d (A_trunc (g.symm r) N ^ p) := by
    rw [coeff_pow, coeff_pow]
    refine Finset.sum_congr rfl fun l hl ↦ Finset.prod_congr rfl fun i hi ↦ ?_
    have hle : (l i).degree ≤ d.degree := by
      have hsum := congrArg Finsupp.degree (Finset.mem_finsuppAntidiag.1 hl).1
      rw [map_sum] at hsum
      rw [← hsum]
      exact Finset.single_le_sum (f := fun x ↦ (l x).degree) (fun _ _ ↦ Nat.zero_le _) hi
    exact hA_eq (g.symm r) N le_rfl (l i) hle
  rw [map_sub, map_add, hA_eq r (N + 1) (Nat.le_succ N) d le_rfl, hpow_eq]
  have hA_split : A_trunc r (N + 1) =
      X r + ∑ k ∈ range N, (X (g.symm^[k] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ (k + 1) := by
    dsimp only [A_trunc]
    rw [Finset.sum_range_succ', Function.iterate_zero_apply, pow_zero, pow_one, add_comm]
    congr 1
  rw [hA_split]
  have hdiff :
      coeff d (X r + ∑ k ∈ range N, (X (g.symm^[k] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ (k + 1)) -
        (coeff d (X r) + coeff d (A_trunc (g.symm r) N ^ p)) =
      -coeff d (A_trunc (g.symm r) N ^ p -
        ∑ k ∈ range N, ((X (g.symm^[k] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ k) ^ p) := by
    simp only [map_add, map_sub, ← pow_mul, ← pow_succ]
    ring
  rw [hdiff]
  refine dvd_neg.2 ?_
  have hdvd_sum :
      C π ∣ (∑ k ∈ range N, (X (g.symm^[k] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ k) ^ p -
        ∑ k ∈ range N, ((X (g.symm^[k] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ k) ^ p := by
    have hπC : C π ∣ (p : MvPowerSeries R (valRingCp p)) := by
      simpa [map_natCast] using map_dvd (C : valRingCp p →+* MvPowerSeries R (valRingCp p)) hπ
    clear hdiff hA_split hpow_eq hA_eq
    induction N with
    | zero => simp [zero_pow hp.out.ne_zero]
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 := dvd_add_pow_sub_add_pow hπC
        (∑ k ∈ range M, (X (g.symm^[k] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ k)
        ((X (g.symm^[M] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ M)
      have heq :
          (∑ k ∈ range M, (X (g.symm^[k] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ k +
            (X (g.symm^[M] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ M) ^ p -
          (∑ k ∈ range M, ((X (g.symm^[k] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ k) ^ p +
            ((X (g.symm^[M] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ M) ^ p) =
          ((∑ k ∈ range M, (X (g.symm^[k] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ k +
            (X (g.symm^[M] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ M) ^ p -
            ((∑ k ∈ range M, (X (g.symm^[k] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ k) ^ p +
              ((X (g.symm^[M] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ M) ^ p)) +
          ((∑ k ∈ range M, (X (g.symm^[k] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ k) ^ p -
            ∑ k ∈ range M, ((X (g.symm^[k] (g.symm r)) : MvPowerSeries R (valRingCp p)) ^ p ^ k) ^ p) := by
        ring
      rw [heq]
      exact dvd_add h1 ih
  exact C_dvd_iff_forall_dvd_coeff.1 hdvd_sum d

omit [Fintype R] in
/-- **Unconditional Frobenius–Artin recurrence congruence:**
if `Y : R → MvPowerSeries R (valRingCp p)` has zero constant terms and satisfies
`Y r ≡ X r + Y (g.symm r) ^ p (mod π)` for `π ∣ p`, then `Y r ≡ frobeniusArtinSeries g r (mod π)`
for every `r : R`. -/
theorem C_dvd_sub_frobeniusArtinSeries {π : valRingCp p} (hπ : π ∣ (p : valRingCp p))
    (g : Equiv.Perm R) (Y : R → MvPowerSeries R (valRingCp p))
    (hY0 : ∀ r, constantCoeff (Y r) = 0)
    (hrec : ∀ r, C π ∣ Y r - (X r + Y (g.symm r) ^ p)) (r : R) :
    C π ∣ Y r - frobeniusArtinSeries (p := p) g r := by
  rw [C_dvd_iff_forall_dvd_coeff]
  suffices h : ∀ n : ℕ, ∀ (r' : R) (d : R →₀ ℕ), d.degree = n →
      π ∣ coeff d (Y r' - frobeniusArtinSeries (p := p) g r') from
    fun d ↦ h d.degree r d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r' d hd
    have hA0 (u : R) : constantCoeff (frobeniusArtinSeries (p := p) g u) = 0 := by
      have hhs := (hasSum_iff_hasSum_coeff.1 (hasSum_frobArtin (p := p) g u)) 0
      rw [← coeff_zero_eq_constantCoeff_apply]
      have hhs0 : HasSum (fun _ : ℕ ↦ (0 : valRingCp p)) (coeff 0 (frobeniusArtinSeries (p := p) g u)) := by
        refine hhs.congr_fun fun k ↦ ?_
        rw [coeff_X_pow, ite_eq_right]
        intro h0
        exact (pow_ne_zero k hp.out.ne_zero)
          (by simpa using congrArg (fun f : R →₀ ℕ ↦ f (g.symm^[k] u)) h0.symm)
      exact hhs0.unique hasSum_zero
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).1 hd
      subst hd0
      rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        hY0, hA0, sub_self]
      exact dvd_zero _
    · set A := frobeniusArtinSeries (p := p) g
      set E := fun u : R ↦ Y u - A u
      have hE0 (u : R) : constantCoeff (E u) = 0 := by
        simp [E, hY0 u, hA0 u]
      have h_step1 : π ∣ coeff d (Y r' - (X r' + Y (g.symm r') ^ p)) :=
        C_dvd_iff_forall_dvd_coeff.1 (hrec r') d
      have h_step2 : π ∣ coeff d (A r' - (X r' + A (g.symm r') ^ p)) :=
        C_dvd_iff_forall_dvd_coeff.1 (C_dvd_frobeniusArtinSeries_sub_add_pow hπ g r') d
      have h_pow_diff : π ∣ coeff d (Y (g.symm r') ^ p - A (g.symm r') ^ p) := by
        have hYA : Y (g.symm r') = A (g.symm r') + E (g.symm r') := by
          dsimp [E]; abel
        rw [hYA]
        have hπC : C π ∣ (p : MvPowerSeries R (valRingCp p)) := by
          simpa [map_natCast] using map_dvd (C : valRingCp p →+* MvPowerSeries R (valRingCp p)) hπ
        have hbin : π ∣ coeff d ((A (g.symm r') + E (g.symm r')) ^ p -
            (A (g.symm r') ^ p + E (g.symm r') ^ p)) :=
          C_dvd_iff_forall_dvd_coeff.1
            (dvd_add_pow_sub_add_pow hπC (A (g.symm r')) (E (g.symm r'))) d
        have hEp : π ∣ coeff d (E (g.symm r') ^ p) := by
          rw [coeff_pow]
          refine Finset.dvd_sum fun l hl ↦ ?_
          have hsum_deg : ∑ i ∈ range p, (l i).degree = n := by
            have h1 := congrArg Finsupp.degree (Finset.mem_finsuppAntidiag.1 hl).1
            rw [map_sum, hd] at h1
            exact h1
          by_cases hzero : ∃ i ∈ range p, l i = 0
          · obtain ⟨i, hi, hi0⟩ := hzero
            have h0 : coeff (l i) (E (g.symm r')) = 0 := by
              rw [hi0, coeff_zero_eq_constantCoeff_apply, hE0]
            rw [Finset.prod_eq_zero hi h0]
            exact dvd_zero _
          · push Not at hzero
            have h0_mem : 0 ∈ range p := Finset.mem_range.2 hp.out.pos
            have h1_mem : 1 ∈ range p := Finset.mem_range.2 hp.out.one_lt
            have hpos (i : ℕ) (hi : i ∈ range p) : 1 ≤ (l i).degree := by
              have hne : l i ≠ 0 := hzero i hi
              exact Nat.pos_of_ne_zero fun hd0 ↦ hne ((Finsupp.degree_eq_zero_iff (l i)).1 hd0)
            have hlt : (l 0).degree < n := by
              have h2 : (l 0).degree + (l 1).degree ≤ ∑ i ∈ range p, (l i).degree := by
                have hsub : ({0, 1} : Finset ℕ) ⊆ range p := by
                  intro x hx
                  rcases Finset.mem_insert.1 hx with rfl | hx1
                  · exact h0_mem
                  · rw [Finset.mem_singleton.1 hx1]; exact h1_mem
                have := Finset.sum_le_sum_of_subset (f := fun i ↦ (l i).degree) hsub
                simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] using this
              have := hpos 1 h1_mem
              omega
            have hdvd0 : π ∣ coeff (l 0) (E (g.symm r')) := ih (l 0).degree hlt (g.symm r') (l 0) rfl
            rw [← Finset.mul_prod_erase _ _ h0_mem]
            exact dvd_mul_of_dvd_left hdvd0 _
        have hdecomp :
            coeff d ((A (g.symm r') + E (g.symm r')) ^ p - A (g.symm r') ^ p) =
              coeff d ((A (g.symm r') + E (g.symm r')) ^ p - (A (g.symm r') ^ p + E (g.symm r') ^ p)) +
                coeff d (E (g.symm r') ^ p) := by
          simp only [map_sub, map_add]
          ring
        rw [hdecomp]
        exact dvd_add hbin hEp
      have htotal :
          coeff d (Y r' - A r') =
            coeff d (Y r' - (X r' + Y (g.symm r') ^ p)) -
              coeff d (A r' - (X r' + A (g.symm r') ^ p)) +
              coeff d (Y (g.symm r') ^ p - A (g.symm r') ^ p) := by
        simp only [map_sub, map_add]
        ring
      rw [htotal]
      exact dvd_add (dvd_sub h_step1 h_step2) h_pow_diff

end FrobeniusArtinRecurrence

/-! ## 3. Canonical Diagonal Similitude Group `(ZMod p)ˣ` for Ramified Blocks -/

section RamifiedSimilitudeGroup

variable (p : ℕ) [hp : Fact p.Prime] {R : Type}

/-- Canonical scalar Teichmüller weight `w r a = teichmullerZMod p a` on `(ZMod p)ˣ`. -/
def ramDiagWeight (_ : R) : (ZMod p)ˣ →* ℂ_[p]ˣ :=
  teichmullerZMod p

/-- Canonical squared Teichmüller norm `ν a = (teichmullerZMod p a) ^ 2` on `(ZMod p)ˣ`. -/
def ramDiagNorm : (ZMod p)ˣ →* ℂ_[p]ˣ where
  toFun a := teichmullerZMod p a ^ 2
  map_one' := by simp
  map_mul' a b := by simp [mul_pow]

theorem card_ramDiagGroup_coprime : (Nat.card (ZMod p)ˣ).Coprime p := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  exact (hp.out.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.out.one_lt)
    (Nat.sub_lt hp.out.pos Nat.one_pos))).symm

/-- For every odd prime `p ≥ 3`, every nonzero monomial matching the diagonal similitude character
`ramDiagNorm p` has degree `2` or degree `≥ p + 1` (since `d.degree ≡ 2 [MOD p - 1]`). -/
theorem ramDiag_degree_eq_two_or_ge (hp3 : 3 ≤ p) (d : R →₀ ℕ) (hd0 : d ≠ 0)
    (hchar : monomialCharacter (ramDiagWeight p (R := R)) d = ramDiagNorm p) :
    d.degree = 2 ∨ p + 1 ≤ d.degree := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hval := congrArg (fun χ : (ZMod p)ˣ →* ℂ_[p]ˣ ↦ χ g) hchar
  have hlhs : monomialCharacter (ramDiagWeight p (R := R)) d g = teichmullerZMod p g ^ d.degree := by
    simp only [monomialCharacter, ramDiagWeight, Finsupp.prod,
      MonoidHom.pow_apply, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  have hval' : teichmullerZMod p g ^ d.degree = teichmullerZMod p g ^ 2 := by
    rw [← hlhs]
    exact hval
  have hpow_eq : g ^ d.degree = g ^ 2 :=
    teichmullerZMod_injective p (by simpa only [map_pow] using hval')
  have hmod : d.degree ≡ 2 [MOD p - 1] := by
    rw [← hord]
    exact pow_eq_pow_iff_modEq.1 hpow_eq
  have hd_pos : 0 < d.degree := Nat.pos_of_ne_zero (fun h ↦ hd0 ((Finsupp.degree_eq_zero_iff d).1 h))
  have hpm1 : 2 ≤ p - 1 := by omega
  by_cases hd2 : d.degree = 2
  · exact Or.inl hd2
  · right
    have hd_ge2 : 2 ≤ d.degree := by
      by_contra hlt2
      have hd1 : d.degree = 1 := by omega
      rw [hd1] at hmod
      have hne : (1 : ℕ) % (p - 1) ≠ 2 % (p - 1) := by
        rcases Nat.eq_or_lt_of_le hpm1 with h2 | hgt
        · rw [← h2]; decide
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hgt]; decide
      exact hne hmod
    have hdvd : (p - 1) ∣ (d.degree - 2) := (Nat.modEq_iff_dvd' hd_ge2).1 hmod.symm
    obtain ⟨m, hm⟩ := hdvd
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · omega
    · have : p - 1 ≤ d.degree - 2 := by nlinarith
      omega

/-- Every negative value of `ramDiagNorm p` lies in the closure of `ℕ` in `ℂ_[p]` (so
`New.Raynaud.similitude_integral_iff_offCharacter` applies directly to `ramDiagWeight` /
`ramDiagNorm`). -/
theorem neg_ramDiagNorm_mem_closure_nat (hp3 : 3 ≤ p) (z : (ZMod p)ˣ) :
    -(ramDiagNorm p z : ℂ_[p]) ∈ closure (Set.range (Nat.cast : ℕ → ℂ_[p])) := by
  have hz_eq : ramDiagNorm p z = teichmullerZMod p (z ^ 2) := by
    simp [ramDiagNorm, map_pow]
  rw [hz_eq]
  let z2 : (ZMod p)ˣ := z ^ 2
  let φ := ZMod.castHom dvd_rfl (IsLocalRing.ResidueField (valRingCp p))
  let v : valRingCp p := ⟨(teichmullerZMod p z2 : ℂ_[p]), teichmullerLift_mem φ z2⟩
  let n := (-(z2 : ZMod p)).val
  have hred : IsLocalRing.residue (valRingCp p) (n : valRingCp p) =
      IsLocalRing.residue (valRingCp p) (-v) := by
    rw [map_natCast, map_neg, show IsLocalRing.residue (valRingCp p) v = φ (z2 : ZMod p) from
      teichmullerLift_residue φ z2, ← map_neg, ← ZMod.natCast_zmod_val (-(z2 : ZMod p)), map_natCast]
  have hpow : (v : ℂ_[p]) ^ (p - 1) = 1 := by
    simpa only [v, teichmullerZMod, ZMod.card, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg Units.val (teichmullerLift_pow_card_sub_one φ z2)
  have hunit : ‖(v : ℂ_[p])‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega : p - 1 ≠ 0)).1
      ((norm_pow _ _).symm.trans (by rw [hpow, norm_one]))
  have hfixed : (-v : ℂ_[p]) ^ p = -v := by
    rw [(hp.out.odd_of_ne_two (by omega)).neg_pow]
    apply congrArg Neg.neg
    calc
      (v : ℂ_[p]) ^ p = v ^ ((p - 1) + 1) := congrArg ((v : ℂ_[p]) ^ ·) (by omega)
      _ = v := by rw [pow_succ, hpow, one_mul]
  have hlim := New.tendsto_pow_pow_of_residue_eq (x := (n : valRingCp p)) (y := -v)
    (dvd_refl p) hred (by simpa using hunit)
    (fun i ↦ by simpa using Function.iterate_fixed (f := fun w : ℂ_[p] ↦ w ^ p) hfixed i)
  apply mem_closure_iff_seq_limit.2
  refine ⟨fun i ↦ ((n ^ p ^ i : ℕ) : ℂ_[p]), fun i ↦ ⟨_, rfl⟩, ?_⟩
  simpa [v, z2, map_pow] using hlim

end RamifiedSimilitudeGroup

/-! ## 4. General Multivariate Ramified Multiplication-to-Hessian Theorem -/

section MultivariateRamifiedHessian

variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [Fintype R] [DecidableEq R]

omit [Fintype R] [DecidableEq R] in
private lemma characterProjection_subst_eq {Γ : Type} [Group Γ] [Fintype Γ]
    (w : R → Γ →* ℂ_[p]ˣ) (ν : Γ →* ℂ_[p]ˣ)
    {Z : R → MvPowerSeries R ℂ_[p]} (hZ : HasSubst Z)
    (hZeq : ∀ γ r, rescale (fun j ↦ (w j γ : ℂ_[p])) (Z r) = (w r γ : ℂ_[p]) • Z r)
    (Q : MvPowerSeries R ℂ_[p]) :
    characterProjection w ν (Q.subst Z) = (characterProjection w ν Q).subst Z := by
  unfold characterProjection
  rw [subst_smul hZ, ← coe_substAlgHom hZ, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [coe_substAlgHom hZ, subst_smul hZ, rescale_subst_of_equivariant _ hZ (hZeq γ)]

omit [Fintype R] [DecidableEq R] in
private lemma X_mul_X_eq_monomial {A : Type*} [CommSemiring A] (r₁ r₂ : R) :
    (X r₁ : MvPowerSeries R A) * X r₂ =
      monomial (Finsupp.single r₁ 1 + Finsupp.single r₂ 1) 1 := by
  rw [X, X, monomial_mul_monomial, mul_one]

private lemma norm_sub_le_of_one_sub_mul_sub_le {π x y a : ℂ_[p]}
    (hπ : ‖π‖ < 1) (hx : ‖x‖ ≤ ‖π‖) (ha : ‖a‖ ≤ 1) (h : ‖(1 - x) * y - a‖ ≤ ‖π‖) :
    ‖y - a‖ ≤ ‖π‖ := by
  have h1x : ‖1 - x‖ = 1 := by
    have hlt : ‖x‖ < ‖(1 : ℂ_[p])‖ := by simpa using hx.trans_lt hπ
    have h1 : ‖1 - x‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) (by simpa using hlt.le))
    have h2 : 1 ≤ ‖1 - x‖ := by
      have htri : (1 : ℝ) ≤ max ‖1 - x‖ ‖x‖ := by
        simpa [sub_add_cancel] using IsUltrametricDist.norm_add_le_max (1 - x) x
      rcases le_max_iff.1 htri with h' | h'
      · exact h'
      · linarith
    exact le_antisymm h1 h2
  have h1xy : ‖(1 - x) * y‖ ≤ 1 := by
    have htri : ‖(1 - x) * y‖ ≤ max ‖(1 - x) * y - a‖ ‖a‖ := by
      simpa using IsUltrametricDist.norm_add_le_max ((1 - x) * y - a) a
    exact htri.trans (max_le (h.trans hπ.le) ha)
  have hy : ‖y‖ ≤ 1 := by
    rwa [norm_mul, h1x, one_mul] at h1xy
  have hsplit : y - a = ((1 - x) * y - a) + x * y := by ring
  rw [hsplit]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg x) hy).trans hx

omit [Fintype R] [DecidableEq R] in
private lemma coeff_frobeniusArtinSeries_eq_X_of_degree_le_one (g : Equiv.Perm R) (r : R)
    {d : R →₀ ℕ} (hd : d.degree ≤ 1) :
    coeff d (frobeniusArtinSeries (p := p) g r) = coeff d (X r : MvPowerSeries R (valRingCp p)) := by
  have hhs := (hasSum_iff_hasSum_coeff.1 (hasSum_frobArtin (p := p) g r)) d
  rw [← hhs.tsum_eq]
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    rw [coeff_X_pow]
    refine ite_eq_right fun h_eq ↦ ?_
    have hdeg := congrArg Finsupp.degree h_eq
    rw [Finsupp.degree_single] at hdeg
    have hge : 2 ≤ p ^ k :=
      hp.out.two_le.trans (Nat.le_self_pow hk p)
    omega

omit [Fintype R] in
private lemma coeff_frobeniusArtinSeries_mul_eq_X_mul_of_degree_eq_two (g : Equiv.Perm R)
    (r₁ r₂ : R) {d : R →₀ ℕ} (hd : d.degree = 2) :
    coeff d (frobeniusArtinSeries (p := p) g r₁ * frobeniusArtinSeries (p := p) g r₂) =
      coeff d ((X r₁ : MvPowerSeries R (valRingCp p)) * X r₂) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  have hsum_deg : pq.1.degree + pq.2.degree = 2 := by
    have hadd : pq.1 + pq.2 = d := by simpa using hpq
    have h1 := congrArg Finsupp.degree hadd
    rw [map_add, hd] at h1
    exact h1
  by_cases h1 : pq.1 = 0
  · have hA0 : coeff 0 (frobeniusArtinSeries (p := p) g r₁) = 0 := by
      have h := coeff_frobeniusArtinSeries_eq_X_of_degree_le_one (p := p) g r₁ (d := 0) (by simp)
      simpa using h
    simp [h1, hA0]
  · by_cases h2 : pq.2 = 0
    · have hA0 : coeff 0 (frobeniusArtinSeries (p := p) g r₂) = 0 := by
        have h := coeff_frobeniusArtinSeries_eq_X_of_degree_le_one (p := p) g r₂ (d := 0) (by simp)
        simpa using h
      simp [h2, hA0]
    · have hpos1 : 1 ≤ pq.1.degree := Nat.pos_of_ne_zero fun h ↦ h1 ((Finsupp.degree_eq_zero_iff pq.1).1 h)
      have hpos2 : 1 ≤ pq.2.degree := Nat.pos_of_ne_zero fun h ↦ h2 ((Finsupp.degree_eq_zero_iff pq.2).1 h)
      rw [coeff_frobeniusArtinSeries_eq_X_of_degree_le_one (p := p) g r₁ (by omega),
        coeff_frobeniusArtinSeries_eq_X_of_degree_le_one (p := p) g r₂ (by omega)]

omit [Fintype R] in
private lemma coeff_frobeniusArtinSeries_mul_eq_zero_of_degree_lt_two (g : Equiv.Perm R)
    (r₁ r₂ : R) {d : R →₀ ℕ} (hd : d.degree < 2) :
    coeff d (frobeniusArtinSeries (p := p) g r₁ * frobeniusArtinSeries (p := p) g r₂) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have hsum_deg : pq.1.degree + pq.2.degree = d.degree := by
    have hadd : pq.1 + pq.2 = d := by simpa using hpq
    have h1 := congrArg Finsupp.degree hadd
    rw [map_add] at h1
    exact h1
  by_cases h1 : pq.1 = 0
  · have hA0 : coeff 0 (frobeniusArtinSeries (p := p) g r₁) = 0 := by
      have h := coeff_frobeniusArtinSeries_eq_X_of_degree_le_one (p := p) g r₁ (d := 0) (by simp)
      simpa using h
    simp [h1, hA0]
  · have hpos1 : 1 ≤ pq.1.degree := Nat.pos_of_ne_zero fun h ↦ h1 ((Finsupp.degree_eq_zero_iff pq.1).1 h)
    have h2 : pq.2 = 0 := (Finsupp.degree_eq_zero_iff pq.2).1 (by omega)
    have hA0 : coeff 0 (frobeniusArtinSeries (p := p) g r₂) = 0 := by
      have h := coeff_frobeniusArtinSeries_eq_X_of_degree_le_one (p := p) g r₂ (d := 0) (by simp)
      simpa using h
    simp [h2, hA0]

omit [Fintype R] [DecidableEq R] in
private lemma coeff_X_mul_X_eq_zero_of_degree_ne_two (r₁ r₂ : R) {d : R →₀ ℕ} (hd : d.degree ≠ 2) :
    coeff d ((X r₁ : MvPowerSeries R (valRingCp p)) * X r₂) = 0 := by
  rw [X_mul_X_eq_monomial, coeff_monomial]
  refine ite_eq_right fun h_eq ↦ ?_
  have hdeg := congrArg Finsupp.degree h_eq
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hdeg
  omega

/-- **General Multivariate Ramified Multiplication-to-Hessian Theorem:**
for any odd prime `p ≥ 3`, any finite index type `R`, any permutations `g m : Equiv.Perm R`,
ramified uniformizer `π₀` with `π₀ ^ 2 = -q₀` (`‖q₀‖ = p⁻¹`), marked scales `t` of valuation
`1 / (2 (p - 1))`, similitude group `Γ` (`hdeg`, `hpair`), integral Frobenius chart `Y`
(`Y r ≡ X r + Y (g.symm r) ^ p mod π_ram`), off-character integrality of `θ.rescale t`, and
the multivariate `[π₀]`-multiplication congruence
`q₀ • mvLogOf Θ - rescale π₀ (mvLogOf Θ) = π₀ • G(t • Y)` with degree-2 leading form
`l₀ • ∑ r, X r * X (m r)` mod `π_ram`, **automatically constructs `(W, Ξ, c_ram)`** satisfying
BOTH:
1. `θ.rescale t = seriesToCp W * expSubst (((auxPrimeClassScale p true : ℂ_[p]) * auxPrimeCommonKappa p) • seriesToCp Ξ)`,
2. `C (auxPrimePiRam p) ∣ Ξ - c_ram • ∑ r, (2 • (frobeniusArtinSeries g r * frobeniusArtinSeries g (m r)) - X r * X (m r))`. -/
theorem exists_ramified_hessian_of_multiplication (hp3 : 3 ≤ p)
    (g m : Equiv.Perm R)
    {π₀ q₀ : ℂ_[p]} (hsq : π₀ ^ 2 = -q₀) (hq₀_norm : ‖q₀‖ = (p : ℝ)⁻¹)
    {t : R → ℂ_[p]} (ht : ∀ r, ‖t r‖ = (p : ℝ) ^ (-(1 / (2 * ((p : ℝ) - 1)))))
    {Γ : Type} [Group Γ] [Fintype Γ]
    (w : R → Γ →* ℂ_[p]ˣ) (ν : Γ →* ℂ_[p]ˣ)
    (hdeg : ∀ d : R →₀ ℕ, d ≠ 0 → monomialCharacter w d = ν → d.degree = 2 ∨ p + 1 ≤ d.degree)
    (hpair : ∀ r : R, w r * w (m r) = ν)
    {θ : MvPowerSeries R ℂ_[p]} (hθ : constantCoeff θ = 1)
    (hoff : expSubst (mvLogOf (θ.rescale t) - characterProjection w ν (mvLogOf (θ.rescale t))) ∈
      (seriesToCp (p := p) (σ := R)).range)
    (Y : R → MvPowerSeries R (valRingCp p))
    (hY0 : ∀ r, constantCoeff (Y r) = 0)
    (hYfrob : ∀ r, C (auxPrimePiRam p) ∣ Y r - (X r + Y (g.symm r) ^ p))
    (hYeq : ∀ γ r, rescale (fun j ↦ (w j γ : ℂ_[p])) (seriesToCp (Y r)) =
      (w r γ : ℂ_[p]) • seriesToCp (Y r))
    (G : MvPowerSeries R (valRingCp p)) (l₀ : valRingCp p)
    (hmul : q₀ • mvLogOf (θ.rescale t) - rescale (fun _ ↦ π₀) (mvLogOf (θ.rescale t)) =
      π₀ • (seriesToCp G).subst (fun r ↦ t r • seriesToCp (Y r)))
    (hquad_G : ∀ d : R →₀ ℕ, d.degree = 2 → monomialCharacter w d = ν →
      ‖((coeff d G : valRingCp p) : ℂ_[p]) * d.prod (fun r e ↦ t r ^ e) -
        (l₀ : ℂ_[p]) * ((p : ℂ_[p]) * auxPrimeCommonKappa p) *
          coeff d (∑ r : R, (X r * X (m r) : MvPowerSeries R ℂ_[p]))‖ ≤
        ‖((p : ℂ_[p]) * auxPrimeCommonKappa p) * (auxPrimePiRam p : ℂ_[p])‖) :
    ∃ (W Ξ : MvPowerSeries R (valRingCp p)) (c_ram : valRingCp p),
      constantCoeff W = 1 ∧
      constantCoeff Ξ = 0 ∧
      θ.rescale t = seriesToCp W *
        expSubst (((auxPrimeClassScale p true : ℂ_[p]) * auxPrimeCommonKappa p) • seriesToCp Ξ) ∧
      C (auxPrimePiRam p) ∣ Ξ - c_ram • ∑ r : R,
        (2 • (frobeniusArtinSeries g r * frobeniusArtinSeries g (m r)) - X r * X (m r)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 hp1
  have hpi_norm : ‖(auxPrimePiRam p : ℂ_[p])‖ = (p : ℝ) ^ (-(1 / 2 : ℝ)) := norm_auxPrimePiRam p
  have hpi_lt_one : ‖(auxPrimePiRam p : ℂ_[p])‖ < 1 := by
    rw [hpi_norm]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
  have hπ₀_norm : ‖π₀‖ = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : ‖π₀‖ ^ 2 = (p : ℝ)⁻¹ := by
      rw [← norm_pow, hsq, norm_neg, hq₀_norm]
    have h2 : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (p : ℝ)⁻¹ := by
      rw [← Real.rpow_mul_natCast hp_pos.le]
      norm_num
      exact Real.rpow_neg_one _
    exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _) two_ne_zero).1
      (h1.trans h2.symm)
  have hq₀_ne : q₀ ≠ 0 := norm_pos_iff.1 (hq₀_norm.symm ▸ inv_pos.2 hp_pos)
  have hπ₀_ne : π₀ ≠ 0 := norm_pos_iff.1 (hπ₀_norm.symm ▸ Real.rpow_pos_of_pos hp_pos _)
  set Θ : MvPowerSeries R ℂ_[p] := θ.rescale t
  have hΘ1 : constantCoeff Θ = 1 := (constantCoeff_rescale_mv t θ).trans hθ
  set gL : MvPowerSeries R ℂ_[p] := mvLogOf Θ
  have hgL0 : constantCoeff gL = 0 := constantCoeff_mvLogOf hΘ1
  set B : MvPowerSeries R ℂ_[p] := characterProjection w ν gL
  have hB0 : constantCoeff B = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_characterProjection,
      coeff_zero_eq_constantCoeff_apply, hgL0]
    simp
  set κ_ram : ℂ_[p] := (auxPrimeClassScale p true : ℂ_[p]) * auxPrimeCommonKappa p
  set θ_root : ℂ_[p] := (p : ℂ_[p]) * auxPrimeCommonKappa p
  have hθ_root_norm : ‖θ_root‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
    simpa [θ_root, mul_comm] using norm_auxPrimeCommonKappa_mul_p p
  have hκ_ram_norm : ‖κ_ram‖ = (p : ℝ) ^ (1 / 2 - 1 / ((p : ℝ) - 1)) := by
    have hmul_k := norm_auxPrimeClassScale_mul_kappa_mul_localMod p true
    rw [norm_mul] at hmul_k
    have hpi : ‖(auxPrimeLocalMod p true : ℂ_[p])‖ = (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      norm_auxPrimePiRam p
    change ‖κ_ram‖ * ‖(auxPrimeLocalMod p true : ℂ_[p])‖ = _ at hmul_k
    rw [hpi] at hmul_k
    have hpi_pos : (0 : ℝ) < (p : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hp_pos _
    have hdiv : ‖κ_ram‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ) / (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      eq_div_of_mul_eq hpi_pos.ne' hmul_k
    rw [hdiv, ← Real.rpow_sub hp_pos]
    congr 1; ring
  have hκ_ram_ne : κ_ram ≠ 0 := norm_pos_iff.1 (hκ_ram_norm.symm ▸ Real.rpow_pos_of_pos hp_pos _)
  have hθ_root_ne : θ_root ≠ 0 := norm_pos_iff.1 (hθ_root_norm.symm ▸ Real.rpow_pos_of_pos hp_pos _)
  -- Step 1: Extract the integral unit `W` from off-character integrality.
  obtain ⟨W, hW⟩ := hoff
  have hW1 : constantCoeff W = 1 := by
    apply Subtype.ext
    change constantCoeff (seriesToCp W) = 1
    rw [hW]
    have hsub0 : constantCoeff (gL - B) = 0 := by rw [map_sub, hgL0, hB0, sub_zero]
    rw [expSubst, constantCoeff_subst_of_constantCoeff_eq_zero _ hsub0]
    simp
  -- Step 2: Show `constantCoeff G = 0` from `hmul`.
  let tY : R → MvPowerSeries R ℂ_[p] := fun r ↦ t r • seriesToCp (Y r)
  have htY0 : ∀ r, constantCoeff (tY r) = 0 := fun r ↦ by simp [tY, hY0 r]
  have htYs : HasSubst tY := hasSubst_of_constantCoeff_zero htY0
  have hG0 : constantCoeff G = 0 := by
    have hc := congrArg constantCoeff hmul
    have hconst_subst : constantCoeff ((seriesToCp G).subst tY) = constantCoeff (seriesToCp G) := by
      have hsplit : seriesToCp G = (seriesToCp G - C (constantCoeff (seriesToCp G))) +
          C (constantCoeff (seriesToCp G)) := by ring
      conv_lhs => rw [hsplit]
      rw [← coe_substAlgHom htYs, map_add, coe_substAlgHom htYs, map_add,
        subst_C, constantCoeff_subst_eq_zero htYs htY0 (by simp), zero_add, constantCoeff_C]
    rw [map_sub, constantCoeff_smul, constantCoeff_rescale_mv, hgL0, smul_zero, sub_self,
      constantCoeff_smul] at hc
    change 0 = π₀ • constantCoeff ((seriesToCp G).subst tY) at hc
    rw [hconst_subst] at hc
    have h0 : constantCoeff (seriesToCp G) = 0 :=
      (smul_eq_zero.1 hc.symm).resolve_left hπ₀_ne
    exact Subtype.ext h0
  -- Step 3: Project `hmul` onto the `ν`-isotypic component.
  have htYeq : ∀ γ r, rescale (fun j ↦ (w j γ : ℂ_[p])) (tY r) = (w r γ : ℂ_[p]) • tY r := by
    intro γ r
    ext d
    have hy := congrArg (coeff d) (hYeq γ r)
    simp only [tY, coeff_rescale, coeff_smul] at hy ⊢
    linear_combination t r * hy
  have hproj_mul :
      q₀ • B - rescale (fun _ ↦ π₀) B =
        π₀ • (characterProjection w ν (seriesToCp G)).subst tY := by
    have h1 := congrArg (characterProjection w ν) hmul
    have hlhs : characterProjection w ν (q₀ • gL - rescale (fun _ ↦ π₀) gL) =
        q₀ • B - rescale (fun _ ↦ π₀) B := by
      ext d
      simp only [B, map_sub, coeff_characterProjection, coeff_smul, coeff_rescale]
      split_ifs <;> ring
    have hrhs : characterProjection w ν (π₀ • (seriesToCp G).subst tY) =
        π₀ • (characterProjection w ν (seriesToCp G)).subst tY := by
      have hsmul : ∀ Q : MvPowerSeries R ℂ_[p],
          characterProjection w ν (π₀ • Q) = π₀ • characterProjection w ν Q := fun Q ↦ by
        ext d
        simp only [coeff_characterProjection, coeff_smul]
        split_ifs <;> simp
      rw [hsmul, characterProjection_subst_eq w ν htYs htYeq]
    rw [← hlhs, ← hrhs]
    exact h1
  -- Step 4: Bound the difference between `(characterProjection w ν (seriesToCp G)).subst tY` and
  -- `(l₀ * θ_root) • ∑ r, seriesToCp (Y r * Y (m r))`.
  set Q_pair : MvPowerSeries R ℂ_[p] := ∑ r : R, (X r * X (m r) : MvPowerSeries R ℂ_[p])
  set G_res : MvPowerSeries R ℂ_[p] :=
    rescale t (characterProjection w ν (seriesToCp G)) - (l₀ * θ_root) • Q_pair
  have h_G_res_bound : ∀ e : R →₀ ℕ,
      ‖coeff e G_res‖ ≤ ‖θ_root * (auxPrimePiRam p : ℂ_[p])‖ := by
    intro e
    have hQ_char : monomialCharacter w e ≠ ν → coeff e Q_pair = 0 := by
      intro hne
      dsimp only [Q_pair]
      rw [map_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [X_mul_X_eq_monomial, coeff_monomial]
      refine ite_eq_right fun heq ↦ ?_
      subst heq
      apply hne
      ext γ
      have hp_r := congrArg (fun χ : Γ →* ℂ_[p]ˣ ↦ χ γ) (hpair r)
      have hm_eq : monomialCharacter w (Finsupp.single r 1 + Finsupp.single (m r) 1) γ =
          w r γ * w (m r) γ := by
        simp [monomialCharacter, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      exact congrArg Units.val (hm_eq.trans hp_r)
    dsimp only [G_res]
    rw [map_sub, coeff_rescale, coeff_characterProjection, coeff_smul]
    by_cases hchar : monomialCharacter w e = ν
    · rw [ite_eq_left hchar]
      by_cases he0 : e = 0
      · subst he0
        have hQ0 : coeff 0 Q_pair = 0 := by
          dsimp only [Q_pair]
          rw [map_sum]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [X_mul_X_eq_monomial, coeff_monomial, ite_eq_right]
          intro h
          have := congrArg Finsupp.degree h
          simp at this
        have hGc0 : coeff 0 (seriesToCp G) = 0 := by
          rw [coeff_zero_eq_constantCoeff_apply]
          exact congrArg Subtype.val hG0
        simp [hGc0, hQ0]
        positivity
      · rcases hdeg e he0 hchar with hdeg2 | hdeg_hi
        · have h := hquad_G e hdeg2 hchar
          have hcomm : e.prod (fun r n ↦ t r ^ n) * ((coeff e G : valRingCp p) : ℂ_[p]) =
              ((coeff e G : valRingCp p) : ℂ_[p]) * e.prod (fun r n ↦ t r ^ n) := mul_comm _ _
          change ‖e.prod (fun r n ↦ t r ^ n) * ((coeff e G : valRingCp p) : ℂ_[p]) -
              ((l₀ : ℂ_[p]) * θ_root) * coeff e Q_pair‖ ≤ _
          rw [hcomm]
          exact h
        · have hQ_hi : coeff e Q_pair = 0 := by
            dsimp only [Q_pair]
            rw [map_sum]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            rw [X_mul_X_eq_monomial, coeff_monomial, ite_eq_right]
            intro h
            have h1 := congrArg Finsupp.degree h
            rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at h1
            omega
          rw [hQ_hi, mul_zero, sub_zero, norm_mul]
          have hprod_norm : ‖e.prod (fun r n ↦ t r ^ n)‖ =
              (p : ℝ) ^ (-(e.degree : ℝ) / (2 * ((p : ℝ) - 1))) := by
            rw [Finsupp.prod, norm_prod]
            simp_rw [norm_pow, ht, ← Real.rpow_mul_natCast hp_pos.le]
            rw [← Real.rpow_sum_of_pos hp_pos, Finsupp.degree_apply]
            congr 1
            rw [← Finset.mul_sum]
            push_cast
            ring
          rw [hprod_norm, norm_mul, hθ_root_norm, hpi_norm, ← Real.rpow_add hp_pos]
          refine (mul_le_of_le_one_right (Real.rpow_nonneg hp_pos.le _) (coeff e G).property).trans ?_
          refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
          have hle_real : ((p : ℝ) + 1) ≤ (e.degree : ℝ) := by exact_mod_cast hdeg_hi
          have hden_pos : (0 : ℝ) < 2 * ((p : ℝ) - 1) := by linarith
          have h_target : -(1 / ((p : ℝ) - 1)) + -(1 / 2 : ℝ) = -((p : ℝ) + 1) / (2 * ((p : ℝ) - 1)) := by
            field_simp [hpm1_pos.ne']
            ring
          rw [h_target]
          exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    · rw [ite_eq_right hchar, hQ_char hchar, mul_zero, mul_zero, sub_zero, norm_zero]
      exact norm_nonneg _
  -- Package `G_res = (θ_root * auxPrimePiRam p) • seriesToCp E_G` for an integral `E_G`.
  have hθpi_ne : θ_root * (auxPrimePiRam p : ℂ_[p]) ≠ 0 :=
    mul_ne_zero hθ_root_ne (norm_pos_iff.1 (hpi_norm.symm ▸ Real.rpow_pos_of_pos hp_pos _))
  obtain ⟨E_G, hE_G⟩ :
      ((θ_root * (auxPrimePiRam p : ℂ_[p]))⁻¹ • G_res) ∈ (seriesToCp (p := p) (σ := R)).range := by
    rw [mem_range_seriesToCp_iff]
    intro e
    rw [coeff_smul, norm_mul, norm_inv]
    exact (inv_mul_le_iff₀ (norm_pos_iff.2 hθpi_ne)).2 (by simpa using h_G_res_bound e)
  have hG_subst_eq :
      (characterProjection w ν (seriesToCp G)).subst tY =
        (l₀ * θ_root) • seriesToCp (∑ r : R, Y r * Y (m r)) +
          (θ_root * (auxPrimePiRam p : ℂ_[p])) • seriesToCp (E_G.subst Y) := by
    have hYs : HasSubst (fun r ↦ seriesToCp (Y r)) :=
      hasSubst_of_constantCoeff_zero fun r ↦ congrArg Subtype.val (hY0 r)
    have hYsO : HasSubst Y := hasSubst_of_constantCoeff_zero hY0
    have h_tY_eq :
        (characterProjection w ν (seriesToCp G)).subst tY =
          (rescale t (characterProjection w ν (seriesToCp G))).subst (fun r ↦ seriesToCp (Y r)) := by
      rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X t) hYs]
      congr 1
      funext r
      simp [tY, subst_smul hYs, subst_X hYs]
    have h_split :
        rescale t (characterProjection w ν (seriesToCp G)) =
          (l₀ * θ_root) • Q_pair + (θ_root * (auxPrimePiRam p : ℂ_[p])) • seriesToCp E_G := by
      rw [hE_G, smul_smul, mul_inv_cancel₀ hθpi_ne, one_smul]
      dsimp [G_res]
      abel
    have hQ_subst : Q_pair.subst (fun r ↦ seriesToCp (Y r)) = seriesToCp (∑ r : R, Y r * Y (m r)) := by
      dsimp only [Q_pair]
      rw [← coe_substAlgHom hYs, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, coe_substAlgHom hYs, subst_X hYs, subst_X hYs, map_mul]
    rw [h_tY_eq, h_split, ← coe_substAlgHom hYs, map_add, coe_substAlgHom hYs,
      subst_smul hYs, subst_smul hYs, hQ_subst, ← map_subst hYsO]
  -- Step 5: Divide by `q₀ * κ_ram` and extract the exact functional equation for `X₀ = κ_ram⁻¹ • B`.
  set X₀ : MvPowerSeries R ℂ_[p] := κ_ram⁻¹ • B
  set u₀ : ℂ_[p] := (π₀ * θ_root) / (q₀ * κ_ram)
  have hu₀_norm : ‖u₀‖ = 1 := by
    change ‖(π₀ * θ_root) / (q₀ * κ_ram)‖ = 1
    rw [norm_div, norm_mul, hπ₀_norm, hθ_root_norm, norm_mul, hq₀_norm, hκ_ram_norm,
      ← Real.rpow_add hp_pos, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]
    have hexp : -(1 / 2 : ℝ) + -(1 / ((p : ℝ) - 1)) = -1 + (1 / 2 - 1 / ((p : ℝ) - 1)) := by ring
    rw [hexp, div_self (Real.rpow_pos_of_pos hp_pos _).ne']
  let u₀' : valRingCp p := ⟨u₀, hu₀_norm.le⟩
  set l_eff : valRingCp p := u₀' * l₀
  have hX₀_frob : ∀ d : R →₀ ℕ,
      ‖(1 - π₀ ^ d.degree / q₀) * coeff d X₀ -
        ((coeff d (l_eff • ∑ r : R, Y r * Y (m r)) : valRingCp p) : ℂ_[p])‖ ≤
        ‖(auxPrimePiRam p : ℂ_[p])‖ := by
    intro d
    have hcoeff := congrArg (coeff d) (hproj_mul.trans (congrArg (π₀ • ·) hG_subst_eq))
    have hdeg_prod : d.prod (fun _ k ↦ π₀ ^ k) = π₀ ^ d.degree := by
      rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
    simp only [map_sub, map_add, coeff_smul, coeff_rescale, hdeg_prod] at hcoeff
    have hB_eq : coeff d B = κ_ram * coeff d X₀ := by
      simp [X₀, mul_inv_cancel_left₀ hκ_ram_ne]
    rw [hB_eq] at hcoeff
    have hdiff :
        (1 - π₀ ^ d.degree / q₀) * coeff d X₀ -
          ((coeff d (l_eff • ∑ r : R, Y r * Y (m r)) : valRingCp p) : ℂ_[p]) =
          u₀ * (auxPrimePiRam p : ℂ_[p]) * ((coeff d (E_G.subst Y) : valRingCp p) : ℂ_[p]) := by
      have hl_coe : ((coeff d (l_eff • ∑ r : R, Y r * Y (m r)) : valRingCp p) : ℂ_[p]) =
          u₀ * (l₀ : ℂ_[p]) * coeff d (seriesToCp (∑ r : R, Y r * Y (m r))) := by
        rw [coeff_smul]
        rfl
      rw [hl_coe]
      change _ = u₀ * (auxPrimePiRam p : ℂ_[p]) * coeff d (seriesToCp (E_G.subst Y))
      have hqk_ne : q₀ * κ_ram ≠ 0 := mul_ne_zero hq₀_ne hκ_ram_ne
      dsimp only [u₀]
      field_simp [hq₀_ne, hκ_ram_ne]
      linear_combination hcoeff
    rw [hdiff, norm_mul, norm_mul, hu₀_norm, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (coeff d (E_G.subst Y)).property
  -- Step 6: Replace `Y r` by `A r = frobeniusArtinSeries g r` mod `auxPrimePiRam p` and solve
  -- for every multi-index `d` (degree < 2, degree = 2, degree ≥ 3).
  have hY_A : ∀ r : R, C (auxPrimePiRam p) ∣ Y r - frobeniusArtinSeries (p := p) g r :=
    C_dvd_sub_frobeniusArtinSeries (auxPrimePiRam_dvd p) g Y hY0 hYfrob
  have hsum_YA :
      C (auxPrimePiRam p) ∣
        l_eff • ∑ r : R, Y r * Y (m r) -
          l_eff • ∑ r : R, frobeniusArtinSeries (p := p) g r * frobeniusArtinSeries (p := p) g (m r) := by
    rw [← smul_sub, smul_eq_C_mul, ← Finset.sum_sub_distrib]
    refine dvd_mul_of_dvd_right (Finset.dvd_sum fun r _ ↦ ?_) _
    have hsplit :
        Y r * Y (m r) - frobeniusArtinSeries (p := p) g r * frobeniusArtinSeries (p := p) g (m r) =
          (Y r - frobeniusArtinSeries (p := p) g r) * Y (m r) +
            frobeniusArtinSeries (p := p) g r * (Y (m r) - frobeniusArtinSeries (p := p) g (m r)) := by
      ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left (hY_A r) _) (dvd_mul_of_dvd_right (hY_A (m r)) _)
  have hcop2 : p.Coprime 2 := (Nat.coprime_primes hp.out Nat.prime_two).2 (by omega)
  have h2_unit : IsUnit ((2 : ℕ) : valRingCp p) :=
    isUnit_integer_iff_norm_eq_one.2 (hcop2.norm_natCast_eq_one ℂ_[p])
  obtain ⟨half, hhalf⟩ : ∃ half : valRingCp p, 2 * half = 1 := h2_unit.exists_right_inv
  set c_ram : valRingCp p := half * l_eff
  set H_target : MvPowerSeries R (valRingCp p) :=
    c_ram • ∑ r : R,
      (2 • (frobeniusArtinSeries (p := p) g r * frobeniusArtinSeries (p := p) g (m r)) -
        X r * X (m r))
  have hX₀_target : ∀ d : R →₀ ℕ,
      ‖coeff d X₀ - ((coeff d H_target : valRingCp p) : ℂ_[p])‖ ≤ ‖(auxPrimePiRam p : ℂ_[p])‖ := by
    intro d
    have hYA_d :
        ‖((coeff d (l_eff • ∑ r : R, Y r * Y (m r)) : valRingCp p) : ℂ_[p]) -
          ((coeff d (l_eff • ∑ r : R, frobeniusArtinSeries (p := p) g r *
            frobeniusArtinSeries (p := p) g (m r)) : valRingCp p) : ℂ_[p])‖ ≤
          ‖(auxPrimePiRam p : ℂ_[p])‖ := by
      have hdvd := C_dvd_iff_forall_dvd_coeff.1 hsum_YA d
      rw [map_sub] at hdvd
      exact (valRingCp.dvd_iff_norm_le _ _).1 hdvd
    have hX₀_A :
        ‖(1 - π₀ ^ d.degree / q₀) * coeff d X₀ -
          ((coeff d (l_eff • ∑ r : R, frobeniusArtinSeries (p := p) g r *
            frobeniusArtinSeries (p := p) g (m r)) : valRingCp p) : ℂ_[p])‖ ≤
          ‖(auxPrimePiRam p : ℂ_[p])‖ := by
      have htri :
          (1 - π₀ ^ d.degree / q₀) * coeff d X₀ -
            ((coeff d (l_eff • ∑ r : R, frobeniusArtinSeries (p := p) g r *
              frobeniusArtinSeries (p := p) g (m r)) : valRingCp p) : ℂ_[p]) =
            ((1 - π₀ ^ d.degree / q₀) * coeff d X₀ -
              ((coeff d (l_eff • ∑ r : R, Y r * Y (m r)) : valRingCp p) : ℂ_[p])) +
            (((coeff d (l_eff • ∑ r : R, Y r * Y (m r)) : valRingCp p) : ℂ_[p]) -
              ((coeff d (l_eff • ∑ r : R, frobeniusArtinSeries (p := p) g r *
                frobeniusArtinSeries (p := p) g (m r)) : valRingCp p) : ℂ_[p])) := by
        ring
      rw [htri]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hX₀_frob d) hYA_d)
    by_cases hlt2 : d.degree < 2
    · have hX₀_zero : coeff d X₀ = 0 := by
        rw [coeff_smul, coeff_characterProjection]
        by_cases hd0 : d = 0
        · subst hd0
          simp [coeff_zero_eq_constantCoeff_apply, hgL0]
        · have hnot : monomialCharacter w d ≠ ν := fun hchar ↦ by
            rcases hdeg d hd0 hchar with h2 | hhi <;> omega
          simp [hnot]
      have hH_zero : coeff d H_target = 0 := by
        dsimp only [H_target]
        rw [coeff_smul, map_sum]
        refine mul_eq_zero.2 (Or.inr (Finset.sum_eq_zero fun r _ ↦ ?_))
        rw [map_sub, map_nsmul,
          coeff_frobeniusArtinSeries_mul_eq_zero_of_degree_lt_two (p := p) g r (m r) hlt2,
          coeff_X_mul_X_eq_zero_of_degree_ne_two (p := p) r (m r) (by omega)]
        simp
      rw [hX₀_zero, hH_zero, ZeroMemClass.coe_zero, sub_zero, norm_zero]
      exact norm_nonneg _
    · push Not at hlt2
      rcases eq_or_lt_of_le hlt2 with hdeg2 | hdeg3
      · have hdeg2' : d.degree = 2 := hdeg2.symm
        have hfac2 : 1 - π₀ ^ d.degree / q₀ = 2 := by
          rw [hdeg2', hsq, neg_div, div_self hq₀_ne, sub_neg_eq_add, one_add_one_eq_two]
        rw [hfac2] at hX₀_A
        have hH_deg2 :
            coeff d H_target =
              half * coeff d (l_eff • ∑ r : R, frobeniusArtinSeries (p := p) g r *
                frobeniusArtinSeries (p := p) g (m r)) := by
          dsimp only [H_target, c_ram]
          rw [coeff_smul, coeff_smul, map_sum, map_sum, mul_assoc]
          congr 2
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_sub, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
            coeff_frobeniusArtinSeries_mul_eq_X_mul_of_degree_eq_two (p := p) g r (m r) hdeg2']
          ring
        rw [hH_deg2]
        have h_half_coe : (2 : ℂ_[p]) * (half : ℂ_[p]) = 1 := by
          have h1 := congrArg (valRingCp p).subtype hhalf
          rw [map_mul, map_ofNat, map_one] at h1
          exact h1
        have heq :
            coeff d X₀ - ((half * coeff d (l_eff • ∑ r : R, frobeniusArtinSeries (p := p) g r *
                frobeniusArtinSeries (p := p) g (m r)) : valRingCp p) : ℂ_[p]) =
              (half : ℂ_[p]) * (2 * coeff d X₀ -
                ((coeff d (l_eff • ∑ r : R, frobeniusArtinSeries (p := p) g r *
                  frobeniusArtinSeries (p := p) g (m r)) : valRingCp p) : ℂ_[p])) := by
          push_cast
          linear_combination -(coeff d X₀) * h_half_coe
        rw [heq, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) half.property).trans hX₀_A
      · have hH_deg3 :
            coeff d H_target =
              coeff d (l_eff • ∑ r : R, frobeniusArtinSeries (p := p) g r *
                frobeniusArtinSeries (p := p) g (m r)) := by
          dsimp only [H_target, c_ram]
          rw [coeff_smul, coeff_smul, map_sum, map_sum]
          have hzero_X :
              ∑ r : R, coeff d (2 • (frobeniusArtinSeries (p := p) g r *
                  frobeniusArtinSeries (p := p) g (m r)) -
                (X r : MvPowerSeries R (valRingCp p)) * X (m r)) =
              2 * ∑ r : R, coeff d (frobeniusArtinSeries (p := p) g r *
                  frobeniusArtinSeries (p := p) g (m r)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [map_sub, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
              coeff_X_mul_X_eq_zero_of_degree_ne_two (p := p) r (m r) (by omega), sub_zero]
          rw [hzero_X]
          linear_combination (l_eff * ∑ r : R, coeff d (frobeniusArtinSeries (p := p) g r *
            frobeniusArtinSeries (p := p) g (m r))) * hhalf
        rw [hH_deg3]
        have h_pow_le : ‖π₀ ^ d.degree / q₀‖ ≤ ‖(auxPrimePiRam p : ℂ_[p])‖ := by
          have hk : d.degree = (d.degree - 2) + 2 := by omega
          have hpow_eq : π₀ ^ d.degree / q₀ = -(π₀ ^ (d.degree - 2)) := by
            conv_lhs => rw [hk, pow_add, hsq]
            field_simp [hq₀_ne]
          rw [hpow_eq, norm_neg, norm_pow, hπ₀_norm, hpi_norm, ← Real.rpow_mul_natCast hp_pos.le]
          refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
          have h1 : (1 : ℝ) ≤ (d.degree - 2 : ℕ) := by exact_mod_cast (show 1 ≤ d.degree - 2 by omega)
          nlinarith
        exact norm_sub_le_of_one_sub_mul_sub_le hpi_lt_one h_pow_le
          (coeff d (l_eff • ∑ r : R, frobeniusArtinSeries (p := p) g r *
            frobeniusArtinSeries (p := p) g (m r))).property hX₀_A
  -- Step 7: Package `Ξ` from `hX₀_target` and conclude.
  have hX₀_int : ∀ d : R →₀ ℕ, ‖coeff d X₀‖ ≤ 1 := fun d ↦ by
    have htri : ‖coeff d X₀‖ ≤ max ‖coeff d X₀ - ((coeff d H_target : valRingCp p) : ℂ_[p])‖
        ‖((coeff d H_target : valRingCp p) : ℂ_[p])‖ := by
      simpa using IsUltrametricDist.norm_add_le_max
        (coeff d X₀ - ((coeff d H_target : valRingCp p) : ℂ_[p]))
        ((coeff d H_target : valRingCp p) : ℂ_[p])
    exact htri.trans (max_le ((hX₀_target d).trans hpi_lt_one.le) (coeff d H_target).property)
  obtain ⟨Ξ, hΞ⟩ := mem_range_seriesToCp_iff.2 hX₀_int
  have hΞ0 : constantCoeff Ξ = 0 := by
    apply Subtype.ext
    change constantCoeff (seriesToCp Ξ) = 0
    rw [hΞ, constantCoeff_smul, hB0, smul_zero]
  have hfac : Θ = seriesToCp W * expSubst (κ_ram • seriesToCp Ξ) := by
    have hsub0 : constantCoeff (gL - B) = 0 := by rw [map_sub, hgL0, hB0, sub_zero]
    have hκΞ : κ_ram • seriesToCp Ξ = B := by
      rw [hΞ, smul_smul, mul_inv_cancel₀ hκ_ram_ne, one_smul]
    rw [hW, hκΞ, ← expSubst_add _ hsub0 hB0, sub_add_cancel, expSubst_mvLogOf hΘ1]
  have hdvd_H : C (auxPrimePiRam p) ∣ Ξ - H_target := by
    rw [C_dvd_iff_forall_dvd_coeff]
    intro d
    rw [valRingCp.dvd_iff_norm_le]
    have hcoe : ((coeff d (Ξ - H_target) : valRingCp p) : ℂ_[p]) =
        coeff d X₀ - ((coeff d H_target : valRingCp p) : ℂ_[p]) := by
      rw [map_sub, AddSubgroupClass.coe_sub]
      congr 1
      change coeff d (seriesToCp Ξ) = coeff d X₀
      rw [hΞ]
    rw [hcoe]
    exact hX₀_target d
  exact ⟨W, Ξ, c_ram, hW1, hΞ0, hfac, hdvd_H⟩

/-- **Constant-scale corollary on `Parameters k` (all totally real `k`, all `s : ℕ`):**
instantiates `exists_ramified_hessian_of_multiplication` directly on `RamRow P s` with the
canonical ramified uniformizer `ramPi P s`, norm `ramQ P s`, diagonal similitude group
`(ZMod P.d)ˣ`, and ANY constant scale `ϖ` of norm `P.d ^ (-1 / (2 (P.d - 1)))` (discharging
`3 ≤ P.d`, `ramPi_sq`, `norm_ramQ`, `ramDiag_degree_eq_two_or_ge`, `hpair`, and `hquad_G`
automatically from a plain mod-`π_ram` degree-2 congruence `c_G • ∑ r, X r * X (m r)`!). -/
theorem exists_ramified_block_of_multiplication
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (g m : Equiv.Perm (RamRow P s))
    {ϖ : ℂ_[P.d]} (hϖ : ‖ϖ‖ = (P.d : ℝ) ^ (-(1 / (2 * ((P.d : ℝ) - 1)))))
    {θ : MvPowerSeries (RamRow P s) ℂ_[P.d]} (hθ : constantCoeff θ = 1)
    (hoff : expSubst (mvLogOf (θ.rescale (fun _ ↦ ϖ)) -
        characterProjection (ramDiagWeight P.d) (ramDiagNorm P.d) (mvLogOf (θ.rescale (fun _ ↦ ϖ)))) ∈
      (seriesToCp (p := P.d) (σ := RamRow P s)).range)
    (Y : RamRow P s → MvPowerSeries (RamRow P s) (valRingCp P.d))
    (hY0 : ∀ r, constantCoeff (Y r) = 0)
    (hYfrob : ∀ r, C (auxPrimePiRam P.d) ∣ Y r - (X r + Y (g.symm r) ^ P.d))
    (hYeq : ∀ (a : (ZMod P.d)ˣ) (r : RamRow P s),
      rescale (fun _ ↦ (teichmullerZMod P.d a : ℂ_[P.d])) (seriesToCp (Y r)) =
        (teichmullerZMod P.d a : ℂ_[P.d]) • seriesToCp (Y r))
    (G : MvPowerSeries (RamRow P s) (valRingCp P.d)) (c_G : valRingCp P.d)
    (hmul : ramQ P s • mvLogOf (θ.rescale (fun _ ↦ ϖ)) -
        rescale (fun _ ↦ ramPi P s) (mvLogOf (θ.rescale (fun _ ↦ ϖ))) =
      ramPi P s • (seriesToCp G).subst (fun r ↦ ϖ • seriesToCp (Y r)))
    (hquad_G : ∀ d : RamRow P s →₀ ℕ, d.degree = 2 →
      auxPrimePiRam P.d ∣ coeff d G -
        c_G * coeff d (∑ r : RamRow P s, (X r * X (m r) : MvPowerSeries (RamRow P s) (valRingCp P.d)))) :
    ∃ (W Ξ : MvPowerSeries (RamRow P s) (valRingCp P.d)) (c_ram : valRingCp P.d),
      constantCoeff W = 1 ∧
      constantCoeff Ξ = 0 ∧
      θ.rescale (fun _ ↦ ϖ) = seriesToCp W *
        expSubst (((auxPrimeClassScale P.d true : ℂ_[P.d]) * auxPrimeCommonKappa P.d) • seriesToCp Ξ) ∧
      C (auxPrimePiRam P.d) ∣ Ξ - c_ram • ∑ r : RamRow P s,
        (2 • (frobeniusArtinSeries g r * frobeniusArtinSeries g (m r)) - X r * X (m r)) := by
  have hP_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
  have hPm1_ne : (P.d : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (mod_cast P.d_prime.ne_one)
  set θ_root : ℂ_[P.d] := (P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d
  have hθ_root_norm : ‖θ_root‖ = (P.d : ℝ) ^ (-(1 / ((P.d : ℝ) - 1))) := by
    simpa [θ_root, mul_comm] using norm_auxPrimeCommonKappa_mul_p P.d
  have hθ_root_ne : θ_root ≠ 0 :=
    norm_pos_iff.1 (hθ_root_norm.symm ▸ Real.rpow_pos_of_pos hP_pos _)
  have hϖ_sq_norm : ‖ϖ ^ 2‖ = ‖θ_root‖ := by
    rw [norm_pow, hϖ, hθ_root_norm, ← Real.rpow_mul_natCast hP_pos.le]
    congr 1
    push_cast
    field_simp [hPm1_ne]
  have hu_norm : ‖ϖ ^ 2 / θ_root‖ = 1 := by
    rw [norm_div, hϖ_sq_norm, div_self (norm_ne_zero_iff.2 hθ_root_ne)]
  let u_sc : valRingCp P.d := ⟨ϖ ^ 2 / θ_root, hu_norm.le⟩
  refine exists_ramified_hessian_of_multiplication (three_le_d P) g m (ramPi_sq P s) (norm_ramQ P s)
    (fun _ ↦ hϖ) (ramDiagWeight P.d) (ramDiagNorm P.d)
    (ramDiag_degree_eq_two_or_ge P.d (three_le_d P))
    (fun r ↦ by ext a; simp [ramDiagWeight, ramDiagNorm, sq])
    hθ hoff Y hY0 hYfrob hYeq G (u_sc * c_G) hmul ?_
  intro d hd2 _
  have hprod : d.prod (fun _ e ↦ ϖ ^ e) = ϖ ^ 2 := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hd2]
  rw [hprod]
  have hu_eq : (u_sc : ℂ_[P.d]) * θ_root = ϖ ^ 2 := div_mul_cancel₀ _ hθ_root_ne
  have hQ_coe :
      coeff d (∑ r : RamRow P s, (X r * X (m r) : MvPowerSeries (RamRow P s) ℂ_[P.d])) =
        ((coeff d (∑ r : RamRow P s, (X r * X (m r) : MvPowerSeries (RamRow P s) (valRingCp P.d))) :
          valRingCp P.d) : ℂ_[P.d]) := by
    rw [map_sum, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [X_mul_X_eq_monomial, X_mul_X_eq_monomial, coeff_monomial, coeff_monomial]
    split_ifs <;> simp
  rw [hQ_coe]
  have hdiff_eq :
      ((coeff d G : valRingCp P.d) : ℂ_[P.d]) * ϖ ^ 2 -
        ((u_sc * c_G : valRingCp P.d) : ℂ_[P.d]) * θ_root *
          ((coeff d (∑ r : RamRow P s, (X r * X (m r) : MvPowerSeries (RamRow P s) (valRingCp P.d))) :
            valRingCp P.d) : ℂ_[P.d]) =
      ϖ ^ 2 * ((coeff d G - c_G * coeff d (∑ r : RamRow P s,
        (X r * X (m r) : MvPowerSeries (RamRow P s) (valRingCp P.d))) : valRingCp P.d) : ℂ_[P.d]) := by
    push_cast
    linear_combination -((c_G : ℂ_[P.d]) * ((coeff d (∑ r : RamRow P s,
      (X r * X (m r) : MvPowerSeries (RamRow P s) (valRingCp P.d))) : valRingCp P.d) : ℂ_[P.d])) * hu_eq
  rw [hdiff_eq, norm_mul, hϖ_sq_norm]
  have hrhs_norm : ‖θ_root * (auxPrimePiRam P.d : ℂ_[P.d])‖ = ‖θ_root‖ * ‖(auxPrimePiRam P.d : ℂ_[P.d])‖ :=
    norm_mul _ _
  change _ ≤ ‖θ_root * (auxPrimePiRam P.d : ℂ_[P.d])‖
  rw [hrhs_norm]
  exact mul_le_mul_of_nonneg_left ((valRingCp.dvd_iff_norm_le _ _).1 (hquad_G d hd2)) (norm_nonneg _)

/-! ## 5. Automatic Discharge of Off-Character Integrality and Ramified Log Quotients -/

section OffCharacterAndUnitQuotient

omit [Fintype R] [DecidableEq R] in
private lemma continuous_coeff_expSubst_rescale_sub_sq
    {g : MvPowerSeries R ℂ_[p]} (hg : constantCoeff g = 0) (d : R →₀ ℕ) :
    Continuous fun a : ℂ_[p] ↦
      coeff d (expSubst (rescale (fun _ : R ↦ a) g - (a ^ 2) • g)) := by
  have hH0 (a : ℂ_[p]) : constantCoeff (rescale (fun _ : R ↦ a) g - (a ^ 2) • g) = 0 := by
    simp [constantCoeff_rescale_mv, smul_eq_C_mul, hg]
  have h_coeff (a : ℂ_[p]) :
      coeff d (expSubst (rescale (fun _ : R ↦ a) g - (a ^ 2) • g)) =
        ∑ n ∈ range (d.degree + 1),
          PowerSeries.coeff n (PowerSeries.exp ℂ_[p]) *
            coeff d ((rescale (fun _ : R ↦ a) g - (a ^ 2) • g) ^ n) := by
    have hs : PowerSeries.HasSubst (rescale (fun _ : R ↦ a) g - (a ^ 2) • g) :=
      .of_constantCoeff_zero (hH0 a)
    rw [expSubst, PowerSeries.subst_def, coeff_subst hs.const]
    have hprod (k : Unit →₀ ℕ) :
        k.prod (fun _ m ↦ (rescale (fun _ : R ↦ a) g - (a ^ 2) • g) ^ m) =
          (rescale (fun _ : R ↦ a) g - (a ^ 2) • g) ^ k () := by
      have hk : k = Finsupp.single () (k ()) := Finsupp.ext fun u ↦ by cases u; simp
      conv_lhs => rw [hk]
      exact Finsupp.prod_single_index (pow_zero _)
    have h_eq_sum :
        (∑ᶠ k : Unit →₀ ℕ,
            coeff k (PowerSeries.exp ℂ_[p]) •
              coeff d (k.prod fun _ m ↦ (rescale (fun _ : R ↦ a) g - (a ^ 2) • g) ^ m)) =
          ∑ n ∈ range (d.degree + 1),
            PowerSeries.coeff n (PowerSeries.exp ℂ_[p]) *
              coeff d ((rescale (fun _ : R ↦ a) g - (a ^ 2) • g) ^ n) := by
      rw [finsum_eq_sum_of_support_subset _ (s := (range (d.degree + 1)).image (Finsupp.single ()))]
      · rw [Finset.sum_image (fun x _ y _ hxy ↦ by
            simpa using congrArg (fun f : Unit →₀ ℕ ↦ f ()) hxy)]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hprod, Finsupp.single_eq_same, smul_eq_mul]
        rfl
      · intro k hk
        rw [Function.mem_support] at hk
        refine Finset.mem_image.2 ⟨k (), Finset.mem_range.2 ?_, Finsupp.ext fun u ↦ by cases u; simp⟩
        by_contra hge
        push Not at hge
        apply hk
        rw [hprod]
        have hord : ((k () : ℕ) : ℕ∞) ≤ ((rescale (fun _ : R ↦ a) g - (a ^ 2) • g) ^ k ()).order := by
          grw [← le_order_pow_of_constantCoeff_eq_zero _ (hH0 a)]
        have hlt : ((d.degree : ℕ) : ℕ∞) < ((rescale (fun _ : R ↦ a) g - (a ^ 2) • g) ^ k ()).order :=
          lt_of_lt_of_le (by exact_mod_cast (show d.degree < k () by omega)) hord
        rw [coeff_of_lt_order hlt, smul_zero]
    exact h_eq_sum
  simp_rw [h_coeff]
  have hH_cont : Continuous fun a : ℂ_[p] ↦ rescale (fun _ : R ↦ a) g - (a ^ 2) • g := by
    refine continuous_pi fun e ↦ ?_
    change Continuous fun a : ℂ_[p] ↦ coeff e (rescale (fun _ : R ↦ a) g - (a ^ 2) • g)
    have hlin : (fun a : ℂ_[p] ↦ coeff e (rescale (fun _ : R ↦ a) g - (a ^ 2) • g)) =
        fun a : ℂ_[p] ↦ a ^ e.degree * coeff e g - a ^ 2 * coeff e g := by
      funext a
      rw [map_sub, coeff_rescale, coeff_smul, Finsupp.prod, Finset.prod_pow_eq_pow_sum,
        Finsupp.degree_apply]
    rw [hlin]
    exact ((continuous_id.pow e.degree).mul continuous_const).sub
      ((continuous_id.pow 2).mul continuous_const)
  have hsum_cont : ∀ (N : ℕ), Continuous fun a : ℂ_[p] ↦
      ∑ n ∈ range N, PowerSeries.coeff n (PowerSeries.exp ℂ_[p]) *
        coeff d ((rescale (fun _ : R ↦ a) g - (a ^ 2) • g) ^ n) := fun N ↦ by
    induction N with
    | zero => simpa using continuous_const
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (continuous_const.mul
        ((MvPowerSeries.WithPiTopology.continuous_coeff _ d).comp (hH_cont.pow N)))
  exact hsum_cont (d.degree + 1)

omit [Fintype R] [DecidableEq R] in
/-- **Automatic discharge of ramified off-character integrality from integer-multiplication
cubical quotients:** if `Θ` (`constantCoeff Θ = 1`) has integral cubical quotient
`Θ(n · z) / Θ(z)^(n^2) ∈ seriesToCp.range` for every prime-to-`p` natural number `n`, then
the `(ZMod p)ˣ`-off-character exponential
`expSubst (mvLogOf Θ - characterProjection (ramDiagWeight p) (ramDiagNorm p) (mvLogOf Θ))`
is automatically integral (eliminating `hoff` on the ramified block directly from `M.cubical n`!). -/
theorem offCharacter_integral_of_nat_mul_quotient (hp3 : 3 ≤ p)
    {Θ : MvPowerSeries R ℂ_[p]} (hΘ : constantCoeff Θ = 1)
    (hnat : ∀ n : ℕ, p.Coprime n →
      rescale (fun _ : R ↦ (n : ℂ_[p])) Θ * (Θ.invOfUnit 1) ^ (n ^ 2) ∈
        (seriesToCp (p := p) (σ := R)).range) :
    expSubst (mvLogOf Θ - characterProjection (ramDiagWeight p) (ramDiagNorm p) (mvLogOf Θ)) ∈
      (seriesToCp (p := p) (σ := R)).range := by
  have hg0 : constantCoeff (mvLogOf Θ) = 0 := constantCoeff_mvLogOf hΘ
  refine (similitude_integral_iff_offCharacter (ramDiagWeight p (R := R)) (ramDiagNorm p)
    (card_ramDiagGroup_coprime p) (neg_ramDiagNorm_mem_closure_nat p hp3) hg0).1 fun z ↦ ?_
  -- Approximate `teichmullerZMod p z` by the prime-to-`p` natural numbers `z.val ^ (p ^ k)`.
  let φ := ZMod.castHom dvd_rfl (IsLocalRing.ResidueField (valRingCp p))
  let v : valRingCp p := ⟨(teichmullerZMod p z : ℂ_[p]), teichmullerLift_mem φ z⟩
  let n₀ : ℕ := (z : ZMod p).val
  have hcop0 : p.Coprime n₀ := by
    have hne0 : (z : ZMod p) ≠ 0 := Units.ne_zero z
    have hlt : n₀ < p := ZMod.val_lt (z : ZMod p)
    have hpos : 0 < n₀ := Nat.pos_of_ne_zero fun h0 ↦ hne0 (by
      rw [← ZMod.natCast_zmod_val (z : ZMod p)]; simp [n₀, h0])
    exact hp.out.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hpos hlt)
  have hred : IsLocalRing.residue (valRingCp p) (n₀ : valRingCp p) =
      IsLocalRing.residue (valRingCp p) v := by
    rw [map_natCast, show IsLocalRing.residue (valRingCp p) v = φ (z : ZMod p) from
      teichmullerLift_residue φ z, ← ZMod.natCast_zmod_val (z : ZMod p), map_natCast]
  have hpow : (v : ℂ_[p]) ^ (p - 1) = 1 := by
    simpa only [v, teichmullerZMod, ZMod.card, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg Units.val (teichmullerLift_pow_card_sub_one φ z)
  have hunit : ‖(v : ℂ_[p])‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega : p - 1 ≠ 0)).1
      ((norm_pow _ _).symm.trans (by rw [hpow, norm_one]))
  have hfixed : (v : ℂ_[p]) ^ p = v := by
    calc (v : ℂ_[p]) ^ p = v ^ ((p - 1) + 1) := congrArg ((v : ℂ_[p]) ^ ·) (by omega)
      _ = v := by rw [pow_succ, hpow, one_mul]
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ((n₀ ^ p ^ k : ℕ) : ℂ_[p])) Filter.atTop
      (nhds (teichmullerZMod p z : ℂ_[p])) := by
    have h := New.tendsto_pow_pow_of_residue_eq (x := (n₀ : valRingCp p)) (y := v)
      (dvd_refl p) hred (by simpa using hunit)
      (fun i ↦ by simpa using Function.iterate_fixed (f := fun w : ℂ_[p] ↦ w ^ p) hfixed i)
    simpa [v, map_pow] using h
  -- For every prime-to-`p` natural number `n`, `expSubst (rescale n L - n^2 • L) = Θ(n z) * (Θ⁻¹)^(n^2)`.
  have hnat_eq (n : ℕ) :
      expSubst (rescale (fun _ : R ↦ (n : ℂ_[p])) (mvLogOf Θ) - ((n : ℂ_[p]) ^ 2) • mvLogOf Θ) =
        rescale (fun _ : R ↦ (n : ℂ_[p])) Θ * (Θ.invOfUnit 1) ^ (n ^ 2) := by
    have hL1 : constantCoeff (rescale (fun _ : R ↦ (n : ℂ_[p])) (mvLogOf Θ)) = 0 := by
      rw [constantCoeff_rescale_mv, hg0]
    have hL2 : constantCoeff (-(((n : ℂ_[p]) ^ 2) • mvLogOf Θ)) = 0 := by
      simp [hg0]
    have hL3 : constantCoeff (((n : ℂ_[p]) ^ 2) • mvLogOf Θ) = 0 := by
      simp [hg0]
    rw [sub_eq_add_neg, expSubst_add _ hL1 hL2, ← rescale_expSubst _ hg0, expSubst_mvLogOf hΘ]
    congr 1
    have hinv_eq : Θ.invOfUnit 1 ^ n ^ 2 * Θ ^ n ^ 2 = 1 := by
      rw [← mul_pow, invOfUnit_mul _ 1 hΘ, one_pow]
    have hexp_pos : expSubst (((n : ℂ_[p]) ^ 2) • mvLogOf Θ) = Θ ^ n ^ 2 := by
      rw [show ((n : ℂ_[p]) ^ 2) • mvLogOf Θ = ((n ^ 2 : ℕ) : ℂ_[p]) • mvLogOf Θ by push_cast; rfl,
        Nat.cast_smul_eq_nsmul]
      have hpow_exp : ∀ m : ℕ, expSubst (m • mvLogOf Θ) = Θ ^ m := fun m ↦ by
        induction m with
        | zero =>
          simp only [zero_smul, pow_zero]
          have h1 : mvLogOf (p := p) (1 : MvPowerSeries R ℂ_[p]) = 0 := by
            have h := mvLogOf_mul (p := p) (f := (1 : MvPowerSeries R ℂ_[p])) (g := 1) (by simp) (by simp)
            rw [mul_one] at h
            simpa using h
          rw [← h1, expSubst_mvLogOf (p := p) (by simp)]
        | succ m ih =>
          rw [succ_nsmul, expSubst_add _ (by simp [hg0]) hg0, ih, expSubst_mvLogOf hΘ, pow_succ]
      exact hpow_exp (n ^ 2)
    have hexp_mul : expSubst (-(((n : ℂ_[p]) ^ 2) • mvLogOf Θ)) * Θ ^ n ^ 2 = 1 := by
      rw [← hexp_pos, ← expSubst_add _ hL2 hL3, neg_add_cancel]
      have h1 : mvLogOf (1 : MvPowerSeries R ℂ_[p]) = 0 := by
        have h := mvLogOf_mul (p := p) (f := (1 : MvPowerSeries R ℂ_[p])) (g := 1) (by simp) (by simp)
        rw [mul_one] at h
        simpa using h
      rw [← h1, expSubst_mvLogOf (by simp)]
    calc expSubst (-(((n : ℂ_[p]) ^ 2) • mvLogOf Θ))
        = expSubst (-(((n : ℂ_[p]) ^ 2) • mvLogOf Θ)) * (Θ ^ n ^ 2 * Θ.invOfUnit 1 ^ n ^ 2) := by
            rw [mul_comm (Θ ^ n ^ 2), hinv_eq, mul_one]
      _ = (expSubst (-(((n : ℂ_[p]) ^ 2) • mvLogOf Θ)) * Θ ^ n ^ 2) * Θ.invOfUnit 1 ^ n ^ 2 := by
            rw [mul_assoc]
      _ = Θ.invOfUnit 1 ^ n ^ 2 := by rw [hexp_mul, one_mul]
  rw [mem_range_seriesToCp_iff]
  intro d
  have hcont : Continuous fun a : ℂ_[p] ↦
      ‖coeff d (expSubst (rescale (fun _ : R ↦ a) (mvLogOf Θ) - (a ^ 2) • mvLogOf Θ))‖ :=
    (continuous_coeff_expSubst_rescale_sub_sq hg0 d).norm
  have hlim_norm := (hcont.tendsto (teichmullerZMod p z : ℂ_[p])).comp hlim
  have hle_seq : ∀ k : ℕ,
      ‖coeff d (expSubst (rescale (fun _ : R ↦ ((n₀ ^ p ^ k : ℕ) : ℂ_[p])) (mvLogOf Θ) -
        (((n₀ ^ p ^ k : ℕ) : ℂ_[p]) ^ 2) • mvLogOf Θ))‖ ≤ 1 := fun k ↦ by
    rw [hnat_eq (n₀ ^ p ^ k)]
    exact mem_range_seriesToCp_iff.1 (hnat (n₀ ^ p ^ k) (hcop0.pow_right _)) d
  have hlim_le := le_of_tendsto hlim_norm (Filter.Eventually.of_forall hle_seq)
  simpa [ramDiagWeight, ramDiagNorm, Units.val_pow_eq_pow_val] using hlim_le

omit hp in
private lemma two_mul_factorization_add_two_le (hp5 : 5 ≤ p) {n : ℕ} (hn : 2 ≤ n) :
    2 * n.factorization p + 2 ≤ n := by
  set k := n.factorization p
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · omega
  · have hdvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    have hle : p ^ k ≤ n := Nat.le_of_dvd (by omega) hdvd
    have h5 : ∀ j : ℕ, 1 ≤ j → 2 * j + 2 ≤ 5 ^ j := fun j ↦ by
      induction j with
      | zero => omega
      | succ m ih =>
        intro _
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · decide
        · have := ih hmpos
          rw [pow_succ]
          omega
    exact ((h5 k hkpos).trans (Nat.pow_le_pow_left hp5 k)).trans hle

private lemma norm_natCast_cp_eq_rpow {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℂ_[p])‖ = (p : ℝ) ^ (-(n.factorization p : ℝ)) := by
  have hfac : n = p ^ n.factorization p * (n / p ^ n.factorization p) :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
  have hm_not : ¬p ∣ n / p ^ n.factorization p := Nat.not_dvd_ordCompl hp.out hn
  have hm_norm : ‖((n / p ^ n.factorization p : ℕ) : ℂ_[p])‖ = 1 :=
    (hp.out.coprime_iff_not_dvd.2 hm_not).norm_natCast_eq_one ℂ_[p]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  conv_lhs => rw [hfac]
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_p_eq_inv, hm_norm, mul_one,
    inv_pow, ← Real.rpow_natCast, Real.rpow_neg hp_pos.le]

omit [Fintype R] [DecidableEq R] in
/-- **Ramified formal-logarithm division lemma (`5 ≤ p`):**
for any `π₀ : ℂ_[p]` with `‖π₀‖ = p ^ (-1/2)` and any integral `H` with `constantCoeff H = 0`,
`mvLogOf (1 + π₀ • seriesToCp H) = π₀ • seriesToCp G` for an integral `G` satisfying
`C (auxPrimePiRam p) ∣ G - H` (so the `[P.rF]`-multiplication hypothesis reduces directly to a
plain integral unit quotient `1 + ramPi • H`!). -/
theorem exists_ramified_log_quotient_of_unit (hp5 : 5 ≤ p) {π₀ : ℂ_[p]}
    (hπ₀ : ‖π₀‖ = (p : ℝ) ^ (-(1 / 2 : ℝ)))
    (H : MvPowerSeries R (valRingCp p)) (hH0 : constantCoeff H = 0) :
    ∃ G : MvPowerSeries R (valRingCp p),
      mvLogOf (1 + π₀ • seriesToCp H) = π₀ • seriesToCp G ∧
      C (auxPrimePiRam p) ∣ G - H := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hpi_norm : ‖(auxPrimePiRam p : ℂ_[p])‖ = (p : ℝ) ^ (-(1 / 2 : ℝ)) := norm_auxPrimePiRam p
  have hpi_lt : ‖(auxPrimePiRam p : ℂ_[p])‖ < 1 := by
    rw [hpi_norm]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
  have hπH0 : constantCoeff (π₀ • seriesToCp H) = 0 := by
    rw [constantCoeff_smul, show constantCoeff (seriesToCp H) = 0 from congrArg Subtype.val hH0,
      smul_zero]
  have hs : PowerSeries.HasSubst (π₀ • seriesToCp H) := .of_constantCoeff_zero hπH0
  have hterm_norm (n : ℕ) (hn : 2 ≤ n) :
      ‖PowerSeries.coeff n (PowerSeries.log ℂ_[p]) * π₀ ^ (n - 1)‖ ≤
        ‖(auxPrimePiRam p : ℂ_[p])‖ := by
    have hlog_coeff : PowerSeries.coeff n (PowerSeries.log ℂ_[p]) = (-1 : ℂ_[p]) ^ (n + 1) / (n : ℂ_[p]) := by
      simp [PowerSeries.log, PowerSeries.coeff_mk, show n ≠ 0 by omega]
    rw [hlog_coeff, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, hπ₀,
      norm_natCast_cp_eq_rpow (p := p) (by omega : n ≠ 0), hpi_norm,
      ← Real.rpow_mul_natCast hp_pos.le, one_div, ← Real.rpow_neg hp_pos.le, neg_neg,
      ← Real.rpow_add hp_pos]
    refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
    have hineq : (2 * n.factorization p + 2 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast two_mul_factorization_add_two_le hp5 hn
    have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hn_cast]
    linarith
  -- Compute `coeff d (mvLogOf (1 + π₀ • seriesToCp H)) = π₀ * (coeff d H + tail d)`.
  let tail (d : R →₀ ℕ) : ℂ_[p] :=
    ∑ n ∈ Ico 2 (d.degree + 1),
      (PowerSeries.coeff n (PowerSeries.log ℂ_[p]) * π₀ ^ (n - 1)) * coeff d (seriesToCp (H ^ n))
  have htail_norm (d : R →₀ ℕ) : ‖tail d‖ ≤ ‖(auxPrimePiRam p : ℂ_[p])‖ := by
    dsimp only [tail]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n hn ↦ ?_)
    have hn2 : 2 ≤ n := (Finset.mem_Ico.1 hn).1
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (coeff d (H ^ n)).property).trans (hterm_norm n hn2)
  have hG_norm (d : R →₀ ℕ) : ‖((coeff d H : valRingCp p) : ℂ_[p]) + tail d‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (coeff d H).property ((htail_norm d).trans hpi_lt.le))
  let G : MvPowerSeries R (valRingCp p) := fun d ↦ ⟨((coeff d H : valRingCp p) : ℂ_[p]) + tail d, hG_norm d⟩
  refine ⟨G, ?_, ?_⟩
  · ext d
    rw [mvLogOf, add_sub_cancel_left, PowerSeries.subst_def, coeff_subst hs.const, coeff_smul]
    have hprod (k : Unit →₀ ℕ) :
        k.prod (fun _ m ↦ (π₀ • seriesToCp H) ^ m) = (π₀ • seriesToCp H) ^ k () := by
      have hk : k = Finsupp.single () (k ()) := Finsupp.ext fun u ↦ by cases u; simp
      conv_lhs => rw [hk]
      exact Finsupp.prod_single_index (pow_zero _)
    have hsum :
        (∑ᶠ k : Unit →₀ ℕ,
            coeff k (PowerSeries.log ℂ_[p]) •
              coeff d (k.prod fun _ m ↦ (π₀ • seriesToCp H) ^ m)) =
          ∑ n ∈ range (d.degree + 1),
            PowerSeries.coeff n (PowerSeries.log ℂ_[p]) *
              coeff d ((π₀ • seriesToCp H) ^ n) := by
      rw [finsum_eq_sum_of_support_subset _ (s := (range (d.degree + 1)).image (Finsupp.single ()))]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [hprod, Finsupp.single_eq_same, smul_eq_mul]
          rfl
        · intro x _ y _ hxy
          simpa using congrArg (fun f : Unit →₀ ℕ ↦ f ()) hxy
      · intro k hk
        rw [Function.mem_support] at hk
        refine Finset.mem_image.2 ⟨k (), Finset.mem_range.2 ?_, Finsupp.ext fun u ↦ by cases u; simp⟩
        by_contra hge
        push Not at hge
        apply hk
        rw [hprod]
        have hord : ((k () : ℕ) : ℕ∞) ≤ ((π₀ • seriesToCp H) ^ k ()).order := by
          grw [← le_order_pow_of_constantCoeff_eq_zero _ hπH0]
        have hlt : ((d.degree : ℕ) : ℕ∞) < ((π₀ • seriesToCp H) ^ k ()).order :=
          lt_of_lt_of_le (by exact_mod_cast (show d.degree < k () by omega)) hord
        rw [coeff_of_lt_order hlt, smul_zero]
    rw [hsum]
    change _ = π₀ * (((coeff d H : valRingCp p) : ℂ_[p]) + tail d)
    rcases Nat.eq_zero_or_pos d.degree with hd0 | hdpos
    · have hd_eq : d = 0 := (Finsupp.degree_eq_zero_iff d).1 hd0
      subst hd_eq
      simp [tail, hd0, PowerSeries.log, coeff_zero_eq_constantCoeff_apply, hH0]
    · have hsplit : range (d.degree + 1) = insert 0 (insert 1 (Ico 2 (d.degree + 1))) := by
        ext n; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
      have hc0 : PowerSeries.coeff 0 (PowerSeries.log ℂ_[p]) = 0 := by simp [PowerSeries.log]
      have hc1 : PowerSeries.coeff 1 (PowerSeries.log ℂ_[p]) = 1 := by simp [PowerSeries.log]
      rw [hc0, zero_mul, zero_add, hc1, one_mul, pow_one, coeff_smul, mul_add]
      change π₀ * ((coeff d H : valRingCp p) : ℂ_[p]) + _ = π₀ * ((coeff d H : valRingCp p) : ℂ_[p]) + _
      congr 1
      dsimp only [tail]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Ico.1 hn).1
      rw [smul_pow, coeff_smul, ← map_pow (seriesToCp (p := p))]
      have hpow_π : π₀ ^ n = π₀ * π₀ ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpow_π]
      ring
  · rw [C_dvd_iff_forall_dvd_coeff]
    intro d
    rw [valRingCp.dvd_iff_norm_le]
    have hsub : ((coeff d (G - H) : valRingCp p) : ℂ_[p]) = tail d := by
      rw [map_sub, AddSubgroupClass.coe_sub]
      change (((coeff d H : valRingCp p) : ℂ_[p]) + tail d) - ((coeff d H : valRingCp p) : ℂ_[p]) = tail d
      ring
    rw [hsub]
    exact htail_norm d

end OffCharacterAndUnitQuotient

/-- **General-`k` ramified-block theorem on ANY index type `R` carrying ramified marks**
(directly instantiable on `AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true` with canonical
`ramBlockPermG P s`, `ramBlockPermM P s`, and arbitrary marked scales `t : P.Φ s → ℂ_[P.d]`!):
automatically discharges `hoff` from prime-to-`P.d` integer-multiplication cubical quotients AND
discharges `G` from a plain `[P.rF]`-unit quotient `1 + ramPi • H`! -/
theorem exists_ramified_block_of_cubical_and_unit_quotient
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    {R : Type} [Fintype R] [DecidableEq R]
    (g m : Equiv.Perm R)
    {t : R → ℂ_[P.d]} (ht : ∀ r, ‖t r‖ = (P.d : ℝ) ^ (-(1 / (2 * ((P.d : ℝ) - 1)))))
    {θ : MvPowerSeries R ℂ_[P.d]} (hθ : constantCoeff θ = 1)
    (hnat : ∀ n : ℕ, P.d.Coprime n →
      rescale (fun _ : R ↦ (n : ℂ_[P.d])) (θ.rescale t) * ((θ.rescale t).invOfUnit 1) ^ (n ^ 2) ∈
        (seriesToCp (p := P.d) (σ := R)).range)
    (Y : R → MvPowerSeries R (valRingCp P.d))
    (hY0 : ∀ r, constantCoeff (Y r) = 0)
    (hYfrob : ∀ r, C (auxPrimePiRam P.d) ∣ Y r - (X r + Y (g.symm r) ^ P.d))
    (hYeq : ∀ (a : (ZMod P.d)ˣ) (r : R),
      rescale (fun _ ↦ (teichmullerZMod P.d a : ℂ_[P.d])) (seriesToCp (Y r)) =
        (teichmullerZMod P.d a : ℂ_[P.d]) • seriesToCp (Y r))
    (H : MvPowerSeries R (valRingCp P.d)) (hH0 : constantCoeff H = 0) (l₀ : valRingCp P.d)
    (hmul : ramQ P s • mvLogOf (θ.rescale t) -
        rescale (fun _ ↦ ramPi P s) (mvLogOf (θ.rescale t)) =
      mvLogOf (1 + ramPi P s • (seriesToCp H).subst (fun r ↦ t r • seriesToCp (Y r))))
    (hquad_H : ∀ d : R →₀ ℕ, d.degree = 2 →
      ‖((coeff d H : valRingCp P.d) : ℂ_[P.d]) * d.prod (fun r e ↦ t r ^ e) -
        (l₀ : ℂ_[P.d]) * ((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d) *
          coeff d (∑ r : R, (X r * X (m r) : MvPowerSeries R ℂ_[P.d]))‖ ≤
        ‖((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d) * (auxPrimePiRam P.d : ℂ_[P.d])‖) :
    ∃ (W Ξ : MvPowerSeries R (valRingCp P.d)) (c_ram : valRingCp P.d),
      constantCoeff W = 1 ∧
      constantCoeff Ξ = 0 ∧
      θ.rescale t = seriesToCp W *
        expSubst (((auxPrimeClassScale P.d true : ℂ_[P.d]) * auxPrimeCommonKappa P.d) • seriesToCp Ξ) ∧
      C (auxPrimePiRam P.d) ∣ Ξ - c_ram • ∑ r : R,
        (2 • (frobeniusArtinSeries g r * frobeniusArtinSeries g (m r)) - X r * X (m r)) := by
  have hΘ1 : constantCoeff (θ.rescale t) = 1 := (constantCoeff_rescale_mv t θ).trans hθ
  have hoff := offCharacter_integral_of_nat_mul_quotient (three_le_d P) hΘ1 hnat
  obtain ⟨G, hG_log, hG_sub⟩ := exists_ramified_log_quotient_of_unit (five_le_d P) (norm_ramPi P s) H hH0
  have htY0 : ∀ r : R, constantCoeff (t r • seriesToCp (Y r)) = 0 := fun r ↦ by
    simp [constantCoeff_smul, show constantCoeff (seriesToCp (Y r)) = 0 from congrArg Subtype.val (hY0 r)]
  have htYs : HasSubst (fun r ↦ t r • seriesToCp (Y r)) := hasSubst_of_constantCoeff_zero htY0
  have hU1 : constantCoeff (1 + ramPi P s • seriesToCp H) = 1 := by
    rw [map_add, map_one, constantCoeff_smul,
      show constantCoeff (seriesToCp H) = 0 from congrArg Subtype.val hH0, smul_zero, add_zero]
  have hmul_G :
      ramQ P s • mvLogOf (θ.rescale t) - rescale (fun _ ↦ ramPi P s) (mvLogOf (θ.rescale t)) =
        ramPi P s • (seriesToCp G).subst (fun r ↦ t r • seriesToCp (Y r)) := by
    have hsubst_U :
        (1 + ramPi P s • seriesToCp H).subst (fun r ↦ t r • seriesToCp (Y r)) =
          1 + ramPi P s • (seriesToCp H).subst (fun r ↦ t r • seriesToCp (Y r)) := by
      rw [← coe_substAlgHom htYs, map_add, map_one, coe_substAlgHom htYs, subst_smul htYs]
    rw [hmul, ← hsubst_U, mvLogOf_subst hU1 htYs, hG_log, subst_smul htYs]
  refine exists_ramified_hessian_of_multiplication (three_le_d P) g m (ramPi_sq P s) (norm_ramQ P s)
    ht (ramDiagWeight P.d) (ramDiagNorm P.d)
    (ramDiag_degree_eq_two_or_ge P.d (three_le_d P))
    (fun r ↦ by ext a; simp [ramDiagWeight, ramDiagNorm, sq])
    hθ hoff Y hY0 hYfrob hYeq G l₀ hmul_G ?_
  intro d hd2 _
  have hP_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
  have hPm1_ne : (P.d : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (mod_cast P.d_prime.ne_one)
  have hprod_norm : ‖d.prod (fun r e ↦ t r ^ e)‖ = ‖(P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d‖ := by
    rw [Finsupp.prod, norm_prod]
    simp_rw [norm_pow, ht, ← Real.rpow_mul_natCast hP_pos.le]
    rw [← Real.rpow_sum_of_pos hP_pos, ← Finset.mul_sum, ← Nat.cast_sum, ← Finsupp.degree_apply, hd2]
    have hθ_norm : ‖(P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d‖ = (P.d : ℝ) ^ (-(1 / ((P.d : ℝ) - 1))) := by
      simpa [mul_comm] using norm_auxPrimeCommonKappa_mul_p P.d
    rw [hθ_norm]
    congr 1
    push_cast
    field_simp [hPm1_ne]
  have hdiff_GH :
      ‖(((coeff d G : valRingCp P.d) : ℂ_[P.d]) - ((coeff d H : valRingCp P.d) : ℂ_[P.d])) *
          d.prod (fun r e ↦ t r ^ e)‖ ≤
        ‖((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d) * (auxPrimePiRam P.d : ℂ_[P.d])‖ := by
    rw [norm_mul, hprod_norm, mul_comm, norm_mul ((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d))
    have hdvd := C_dvd_iff_forall_dvd_coeff.1 hG_sub d
    rw [map_sub] at hdvd
    exact (valRingCp.dvd_iff_norm_le _ _).1 hdvd
  have hsplit :
      ((coeff d G : valRingCp P.d) : ℂ_[P.d]) * d.prod (fun r e ↦ t r ^ e) -
        (l₀ : ℂ_[P.d]) * ((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d) *
          coeff d (∑ r : R, (X r * X (m r) : MvPowerSeries R ℂ_[P.d])) =
      (((coeff d G : valRingCp P.d) : ℂ_[P.d]) - ((coeff d H : valRingCp P.d) : ℂ_[P.d])) *
          d.prod (fun r e ↦ t r ^ e) +
      (((coeff d H : valRingCp P.d) : ℂ_[P.d]) * d.prod (fun r e ↦ t r ^ e) -
        (l₀ : ℂ_[P.d]) * ((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d) *
          coeff d (∑ r : R, (X r * X (m r) : MvPowerSeries R ℂ_[P.d]))) := by
    ring
  rw [hsplit]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hdiff_GH (hquad_H d hd2))

end MultivariateRamifiedHessian

/-! ## 6. Unconditional `ramQ ∈ ℤ_p` Closure, `[P.δ]` Reduction, and Ramified Cartier Chart -/

section RamifiedClosureAndChart

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable (P : Parameters k) (s : ℕ) [PadicPlace P.d]

/-- Every algebraic integer `x : 𝓞 k` embeds at the unique ramified real place `ς₀` above `(P.δ)`
into `ℤ_{P.d} = closure (Set.range (Nat.cast : ℕ → ℂ_[P.d]))`, unconditionally for every totally
real `k` (since `(P.δ)` has inertia degree `1` and ramification index `1`). -/
theorem emb_mem_closure_nat_of_ram (x : 𝓞 k) :
    ιₚ ((P.placeRow s (nonempty_ramRow P s).some.val).embedding (x : k)) ∈
      closure (Set.range (Nat.cast : ℕ → ℂ_[P.d])) := by
  set ς₀ : InfinitePlace k := P.placeRow s (nonempty_ramRow P s).some.val
  set w₀ : FinPlace k := ramifiedPlaceOfDelta (d_eq_norm_natAbs P)
  have hς₀ : primeBelow ς₀ (p := P.d) = w₀ :=
    primeBelow_placeRow_eq_ramifiedPlaceOfDelta P s (nonempty_ramRow P s).some.property
  have hδ_norm : ‖ιₚ (ς₀.embedding (P.δ : k))‖ = (P.d : ℝ)⁻¹ :=
    norm_delta_eq_inv_d_of_ram P s (nonempty_ramRow P s).some.property
  have hP_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
  have hP1 : (1 : ℝ) < P.d := mod_cast P.d_prime.one_lt
  have happrox : ∀ N : ℕ, ∃ n : ℕ, ‖ιₚ (ς₀.embedding (x : k)) - (n : ℂ_[P.d])‖ ≤ (P.d : ℝ)⁻¹ ^ N := by
    intro N
    have hPN_pos : 0 < P.d ^ N := Nat.pow_pos P.d_prime.pos
    have : NeZero (P.d ^ N) := ⟨hPN_pos.ne'⟩
    have hw_ne_bot : w₀.asIdeal ^ N ≠ ⊥ := pow_ne_zero N w₀.ne_bot
    have : Finite (𝓞 k ⧸ w₀.asIdeal ^ N) := (w₀.asIdeal ^ N).finiteQuotientOfFreeOfNeBot hw_ne_bot
    let _ : Fintype (𝓞 k ⧸ w₀.asIdeal ^ N) := Fintype.ofFinite _
    have hcard : Fintype.card (𝓞 k ⧸ w₀.asIdeal ^ N) = P.d ^ N := by
      rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
        map_pow, absNorm_ramifiedPlaceOfDelta (d_eq_norm_natAbs P)]
    have hmem_PN : ((P.d ^ N : ℕ) : 𝓞 k) ∈ w₀.asIdeal ^ N := by
      have hmem1 : (P.d : 𝓞 k) ∈ w₀.asIdeal :=
        (mem_finPlacesAbove_iff P.d_prime).1 (ramifiedPlaceOfDelta_mem_finPlacesAbove (d_eq_norm_natAbs P))
      simpa only [Nat.cast_pow] using Ideal.pow_mem_pow hmem1 N
    let φ' : ZMod (P.d ^ N) →+ 𝓞 k ⧸ w₀.asIdeal ^ N :=
      ZMod.lift (P.d ^ N) ⟨(Int.castRingHom (𝓞 k ⧸ w₀.asIdeal ^ N)).toAddMonoidHom, by
        simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_natCast]
        rw [← map_natCast (Ideal.Quotient.mk (w₀.asIdeal ^ N)), Ideal.Quotient.eq_zero_iff_mem]
        exact hmem_PN⟩
    have hφ'_val (a : ZMod (P.d ^ N)) : φ' a = (a.val : 𝓞 k ⧸ w₀.asIdeal ^ N) := by
      have h1 : φ' (a.val : ℤ) = ((a.val : ℤ) : 𝓞 k ⧸ w₀.asIdeal ^ N) :=
        ZMod.lift_coe _ _ (a.val : ℤ)
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using h1
    have hinj : Function.Injective φ' := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      rw [hφ'_val, ← map_natCast (Ideal.Quotient.mk (w₀.asIdeal ^ N)),
        Ideal.Quotient.eq_zero_iff_mem] at ha
      have hspan : w₀.asIdeal ^ N = Ideal.span {P.δ ^ N} := by
        rw [show w₀.asIdeal = Ideal.span {P.δ} from rfl, Ideal.span_singleton_pow]
      rw [hspan, Ideal.mem_span_singleton] at ha
      obtain ⟨y, hy⟩ := ha
      by_cases ha0 : a.val = 0
      · exact (ZMod.val_eq_zero a).1 ha0
      · exfalso
        have hmap := congrArg (fun z : 𝓞 k ↦ ιₚ (ς₀.embedding (z : k))) hy
        simp only [map_natCast, map_mul, map_pow] at hmap
        have hnorm_le : ‖(a.val : ℂ_[P.d])‖ ≤ (P.d : ℝ)⁻¹ ^ N := by
          rw [hmap, norm_mul, norm_pow, hδ_norm]
          exact mul_le_of_le_one_right (pow_nonneg (by positivity) N)
            (norm_le_one_of_isIntegral (ιₚ.comp ς₀.embedding) y.2)
        rw [norm_natCast_cp_eq_rpow (p := P.d) ha0, inv_pow, ← Real.rpow_natCast,
          ← Real.rpow_neg hP_pos.le] at hnorm_le
        have hle_exp : (N : ℝ) ≤ (a.val.factorization P.d : ℝ) := by
          have := (Real.rpow_le_rpow_left_iff hP1).1 hnorm_le
          linarith
        have hle_nat : N ≤ a.val.factorization P.d := by exact_mod_cast hle_exp
        have hdvd : P.d ^ N ∣ a.val := (Nat.pow_dvd_pow P.d hle_nat).trans (Nat.ordProj_dvd a.val P.d)
        have hlt : a.val < P.d ^ N := ZMod.val_lt a
        have hle_val : P.d ^ N ≤ a.val := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hdvd
        omega
    have hsurj : Function.Surjective φ' :=
      (Finite.injective_iff_surjective_of_equiv
        (Fintype.equivOfCardEq (by rw [ZMod.card, hcard]))).1 hinj
    obtain ⟨a, ha⟩ := hsurj (Ideal.Quotient.mk (w₀.asIdeal ^ N) x)
    refine ⟨a.val, ?_⟩
    rw [hφ'_val, ← map_natCast (Ideal.Quotient.mk (w₀.asIdeal ^ N))] at ha
    have hmem_sub : x - (a.val : 𝓞 k) ∈ w₀.asIdeal ^ N := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ha, sub_self]
    have hspan : w₀.asIdeal ^ N = Ideal.span {P.δ ^ N} := by
      rw [show w₀.asIdeal = Ideal.span {P.δ} from rfl, Ideal.span_singleton_pow]
    rw [hspan, Ideal.mem_span_singleton] at hmem_sub
    obtain ⟨y, hy⟩ := hmem_sub
    have hmap := congrArg (fun z : 𝓞 k ↦ ιₚ (ς₀.embedding (z : k))) hy
    simp only [map_sub, map_natCast, map_mul, map_pow] at hmap
    rw [hmap, norm_mul, norm_pow, hδ_norm]
    exact mul_le_of_le_one_right (pow_nonneg (by positivity) N)
      (norm_le_one_of_isIntegral (ιₚ.comp ς₀.embedding) y.2)
  choose n hn using happrox
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun N ↦ (n N : ℂ_[P.d]), fun N ↦ ⟨n N, rfl⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend : Filter.Tendsto (fun N : ℕ ↦ (P.d : ℝ)⁻¹ ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hP1)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 htend) ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have h1 := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by positivity) N)] at h1
  exact (hn N).trans_lt h1

/-- Unconditional `ramQ P s ∈ ℤ_{P.d}` (`closure ℕ` in `ℂ_[P.d]`) for every totally real `k`. -/
theorem ramQ_mem_closure_nat :
    ramQ P s ∈ closure (Set.range (Nat.cast : ℕ → ℂ_[P.d])) :=
  emb_mem_closure_nat_of_ram P s P.δ

/-- Unconditional `ramQ P s + 1 ∈ ℤ_{P.d}` (`closure ℕ` in `ℂ_[P.d]`) for every totally real `k`. -/
theorem ramQ_add_one_mem_closure_nat :
    ramQ P s + 1 ∈ closure (Set.range (Nat.cast : ℕ → ℂ_[P.d])) := by
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.1 (ramQ_mem_closure_nat P s)
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n ↦ u n + 1, fun n ↦ ?_, hu_lim.add tendsto_const_nhds⟩
  obtain ⟨m, hm⟩ := hu_mem n
  exact ⟨m + 1, by rw [Nat.cast_add, Nat.cast_one, hm]⟩

section ClosureNatScaling

variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [Fintype R] [DecidableEq R]

omit [Fintype R] [DecidableEq R] in
/-- For any `a ∈ ℤ_p = closure ℕ` in `ℂ_[p]`, if `Θ` (`constantCoeff Θ = 1`) has integral cubical
quotient `Θ(n · z) / Θ(z)^(n^2) ∈ seriesToCp.range` for every `n : ℕ`, then
`expSubst (rescale a (mvLogOf Θ) - a^2 • mvLogOf Θ) ∈ seriesToCp.range`. -/
theorem expSubst_rescale_sub_sq_mem_of_closure_nat
    {Θ : MvPowerSeries R ℂ_[p]} (hΘ : constantCoeff Θ = 1)
    (hnat : ∀ n : ℕ, rescale (fun _ : R ↦ (n : ℂ_[p])) Θ * (Θ.invOfUnit 1) ^ (n ^ 2) ∈
      (seriesToCp (p := p) (σ := R)).range)
    {a : ℂ_[p]} (ha : a ∈ closure (Set.range (Nat.cast : ℕ → ℂ_[p]))) :
    expSubst (rescale (fun _ : R ↦ a) (mvLogOf Θ) - (a ^ 2) • mvLogOf Θ) ∈
      (seriesToCp (p := p) (σ := R)).range := by
  have hg0 : constantCoeff (mvLogOf Θ) = 0 := constantCoeff_mvLogOf hΘ
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.1 ha
  have hnat_eq (n : ℕ) :
      expSubst (rescale (fun _ : R ↦ (n : ℂ_[p])) (mvLogOf Θ) - ((n : ℂ_[p]) ^ 2) • mvLogOf Θ) =
        rescale (fun _ : R ↦ (n : ℂ_[p])) Θ * (Θ.invOfUnit 1) ^ (n ^ 2) := by
    have hL1 : constantCoeff (rescale (fun _ : R ↦ (n : ℂ_[p])) (mvLogOf Θ)) = 0 := by
      rw [constantCoeff_rescale_mv, hg0]
    have hL2 : constantCoeff (-(((n : ℂ_[p]) ^ 2) • mvLogOf Θ)) = 0 := by simp [hg0]
    have hL3 : constantCoeff (((n : ℂ_[p]) ^ 2) • mvLogOf Θ) = 0 := by simp [hg0]
    rw [sub_eq_add_neg, expSubst_add _ hL1 hL2, ← rescale_expSubst _ hg0, expSubst_mvLogOf hΘ]
    congr 1
    have hinv_eq : Θ.invOfUnit 1 ^ n ^ 2 * Θ ^ n ^ 2 = 1 := by
      rw [← mul_pow, invOfUnit_mul _ 1 hΘ, one_pow]
    have hexp_pos : expSubst (((n : ℂ_[p]) ^ 2) • mvLogOf Θ) = Θ ^ n ^ 2 := by
      rw [show ((n : ℂ_[p]) ^ 2) • mvLogOf Θ = ((n ^ 2 : ℕ) : ℂ_[p]) • mvLogOf Θ by push_cast; rfl,
        Nat.cast_smul_eq_nsmul]
      have hpow_exp : ∀ m : ℕ, expSubst (m • mvLogOf Θ) = Θ ^ m := fun m ↦ by
        induction m with
        | zero =>
          simp only [zero_smul, pow_zero]
          have h1 : mvLogOf (p := p) (1 : MvPowerSeries R ℂ_[p]) = 0 := by
            have h := mvLogOf_mul (p := p) (f := (1 : MvPowerSeries R ℂ_[p])) (g := 1) (by simp) (by simp)
            rw [mul_one] at h; simpa using h
          rw [← h1, expSubst_mvLogOf (p := p) (by simp)]
        | succ m ih =>
          rw [succ_nsmul, expSubst_add _ (by simp [hg0]) hg0, ih, expSubst_mvLogOf hΘ, pow_succ]
      exact hpow_exp (n ^ 2)
    have hexp_mul : expSubst (-(((n : ℂ_[p]) ^ 2) • mvLogOf Θ)) * Θ ^ n ^ 2 = 1 := by
      rw [← hexp_pos, ← expSubst_add _ hL2 hL3, neg_add_cancel]
      have h1 : mvLogOf (1 : MvPowerSeries R ℂ_[p]) = 0 := by
        have h := mvLogOf_mul (p := p) (f := (1 : MvPowerSeries R ℂ_[p])) (g := 1) (by simp) (by simp)
        rw [mul_one] at h; simpa using h
      rw [← h1, expSubst_mvLogOf (by simp)]
    calc expSubst (-(((n : ℂ_[p]) ^ 2) • mvLogOf Θ))
        = expSubst (-(((n : ℂ_[p]) ^ 2) • mvLogOf Θ)) * (Θ ^ n ^ 2 * Θ.invOfUnit 1 ^ n ^ 2) := by
            rw [mul_comm (Θ ^ n ^ 2), hinv_eq, mul_one]
      _ = (expSubst (-(((n : ℂ_[p]) ^ 2) • mvLogOf Θ)) * Θ ^ n ^ 2) * Θ.invOfUnit 1 ^ n ^ 2 := by
            rw [mul_assoc]
      _ = Θ.invOfUnit 1 ^ n ^ 2 := by rw [hexp_mul, one_mul]
  rw [mem_range_seriesToCp_iff]
  intro d
  have hcont : Continuous fun x : ℂ_[p] ↦
      ‖coeff d (expSubst (rescale (fun _ : R ↦ x) (mvLogOf Θ) - (x ^ 2) • mvLogOf Θ))‖ :=
    (continuous_coeff_expSubst_rescale_sub_sq hg0 d).norm
  have hlim_norm := (hcont.tendsto a).comp hu_lim
  refine le_of_tendsto hlim_norm (Filter.Eventually.of_forall fun i ↦ ?_)
  obtain ⟨m, hm⟩ := hu_mem i
  change ‖coeff d (expSubst (rescale (fun _ : R ↦ u i) (mvLogOf Θ) - (u i ^ 2) • mvLogOf Θ))‖ ≤ 1
  rw [← hm, hnat_eq m]
  exact mem_range_seriesToCp_iff.1 (hnat m) d

omit [Fintype R] [DecidableEq R] in
/-- **Unconditional `[P.δ]`-shift reduction for every totally real `k`:**
from all-`n` integer cubical quotients `Θ(n · z) / Θ(z)^(n^2) ∈ seriesToCp.range`, the difference
`(L((ramQ + 1) z) - L(ramQ z) - L(z)) - 2 * ramQ • L(z)` has integral exponential in
`seriesToCp.range` (reducing `2 * ramQ • L - 2 • L(ramPi · z)` directly to the global zero-Rosati
Picard comparison `([P.δ + 1]^* L ⊗ ([P.δ]^* L)⁻¹ ⊗ L⁻¹) ⊗ ([P.rE s]^* L)⁻²`!). -/
theorem ramQ_shift_sub_two_mul_ramQ_mem
    {Θ : MvPowerSeries R ℂ_[P.d]} (hΘ : constantCoeff Θ = 1)
    (hnat : ∀ n : ℕ, rescale (fun _ : R ↦ (n : ℂ_[P.d])) Θ * (Θ.invOfUnit 1) ^ (n ^ 2) ∈
      (seriesToCp (p := P.d) (σ := R)).range) :
    expSubst ((rescale (fun _ : R ↦ ramQ P s + 1) (mvLogOf Θ) -
        rescale (fun _ : R ↦ ramQ P s) (mvLogOf Θ) - mvLogOf Θ) -
      (2 * ramQ P s) • mvLogOf Θ) ∈ (seriesToCp (p := P.d) (σ := R)).range := by
  have hg0 : constantCoeff (mvLogOf Θ) = 0 := constantCoeff_mvLogOf hΘ
  have h1 := expSubst_rescale_sub_sq_mem_of_closure_nat hΘ hnat (ramQ_add_one_mem_closure_nat P s)
  have h2 := expSubst_rescale_sub_sq_mem_of_closure_nat hΘ hnat (ramQ_mem_closure_nat P s)
  obtain ⟨U1, hU1⟩ := h1
  obtain ⟨U2, hU2⟩ := h2
  have hU2_const : constantCoeff U2 = 1 := by
    apply Subtype.ext
    change constantCoeff (seriesToCp U2) = 1
    rw [hU2, expSubst, constantCoeff_subst_of_constantCoeff_eq_zero _ (by simp [constantCoeff_rescale_mv, hg0])]
    simp
  have hU2_inv_eq : seriesToCp (U2.invOfUnit 1) =
      expSubst (-(rescale (fun _ : R ↦ ramQ P s) (mvLogOf Θ) - (ramQ P s ^ 2) • mvLogOf Θ)) := by
    have h0 : constantCoeff (rescale (fun _ : R ↦ ramQ P s) (mvLogOf Θ) - (ramQ P s ^ 2) • mvLogOf Θ) = 0 := by
      simp [constantCoeff_rescale_mv, hg0]
    have h0_neg : constantCoeff (-(rescale (fun _ : R ↦ ramQ P s) (mvLogOf Θ) - (ramQ P s ^ 2) • mvLogOf Θ)) = 0 := by
      rw [map_neg, h0, neg_zero]
    have hmul1 : seriesToCp (U2.invOfUnit 1) * seriesToCp U2 = 1 := by
      rw [← map_mul, invOfUnit_mul U2 1 hU2_const, map_one]
    have hmul2 : seriesToCp U2 * expSubst (-(rescale (fun _ : R ↦ ramQ P s) (mvLogOf Θ) -
        (ramQ P s ^ 2) • mvLogOf Θ)) = 1 := by
      rw [hU2, ← expSubst_add _ h0 h0_neg, add_neg_cancel]
      have h1 : mvLogOf (p := P.d) (1 : MvPowerSeries R ℂ_[P.d]) = 0 := by
        have h := mvLogOf_mul (p := P.d) (f := (1 : MvPowerSeries R ℂ_[P.d])) (g := 1) (by simp) (by simp)
        rw [mul_one] at h; simpa using h
      rw [← h1, expSubst_mvLogOf (by simp)]
    calc seriesToCp (U2.invOfUnit 1)
        = seriesToCp (U2.invOfUnit 1) * (seriesToCp U2 * expSubst (-(rescale (fun _ : R ↦ ramQ P s) (mvLogOf Θ) -
            (ramQ P s ^ 2) • mvLogOf Θ))) := by rw [hmul2, mul_one]
      _ = (seriesToCp (U2.invOfUnit 1) * seriesToCp U2) * expSubst (-(rescale (fun _ : R ↦ ramQ P s) (mvLogOf Θ) -
            (ramQ P s ^ 2) • mvLogOf Θ)) := by rw [mul_assoc]
      _ = _ := by rw [hmul1, one_mul]
  refine ⟨U1 * U2.invOfUnit 1, ?_⟩
  rw [map_mul, hU1, hU2_inv_eq, ← expSubst_add _ (by simp [constantCoeff_rescale_mv, hg0])
    (by simp [constantCoeff_rescale_mv, hg0])]
  congr 1
  ext d
  simp only [map_add, map_sub, map_neg, coeff_smul, coeff_rescale]
  ring

end ClosureNatScaling

section RamifiedCartierChart

variable {R : Type} [Fintype R] [DecidableEq R]

omit [Fintype R] in
private lemma coeff_mul_eq_of_agree_le {A : Type*} [CommRing A]
    {F₁ F₂ G₁ G₂ : MvPowerSeries R A} {N : ℕ}
    (h1 : ∀ e : R →₀ ℕ, e.degree ≤ N → coeff e F₁ = coeff e G₁)
    (h2 : ∀ e : R →₀ ℕ, e.degree ≤ N → coeff e F₂ = coeff e G₂)
    {d : R →₀ ℕ} (hd : d.degree ≤ N) :
    coeff d (F₁ * F₂) = coeff d (G₁ * G₂) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  have hsum : pq.1.degree + pq.2.degree = d.degree := by
    have hadd : pq.1 + pq.2 = d := by simpa using hpq
    have h := congrArg Finsupp.degree hadd
    rwa [map_add] at h
  rw [h1 pq.1 (by omega), h2 pq.2 (by omega)]

omit [Fintype R] in
private lemma coeff_mul_eq_of_agree_lt {A : Type*} [CommRing A]
    {F₁ F₂ G₁ G₂ : MvPowerSeries R A}
    (hF₁ : constantCoeff F₁ = 0) (hF₂ : constantCoeff F₂ = 0)
    (hG₁ : constantCoeff G₁ = 0) (hG₂ : constantCoeff G₂ = 0) {d : R →₀ ℕ}
    (h1 : ∀ e : R →₀ ℕ, e.degree < d.degree → coeff e F₁ = coeff e G₁)
    (h2 : ∀ e : R →₀ ℕ, e.degree < d.degree → coeff e F₂ = coeff e G₂) :
    coeff d (F₁ * F₂) = coeff d (G₁ * G₂) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  have hsum : pq.1.degree + pq.2.degree = d.degree := by
    have hadd : pq.1 + pq.2 = d := by simpa using hpq
    have h := congrArg Finsupp.degree hadd
    rwa [map_add] at h
  by_cases hp1 : pq.1 = 0
  · simp [hp1, coeff_zero_eq_constantCoeff_apply, hF₁, hG₁]
  · by_cases hp2 : pq.2 = 0
    · simp [hp2, coeff_zero_eq_constantCoeff_apply, hF₂, hG₂]
    · have hd1 : 1 ≤ pq.1.degree := Nat.pos_of_ne_zero fun h ↦ hp1 ((Finsupp.degree_eq_zero_iff _).1 h)
      have hd2 : 1 ≤ pq.2.degree := Nat.pos_of_ne_zero fun h ↦ hp2 ((Finsupp.degree_eq_zero_iff _).1 h)
      rw [h1 pq.1 (by omega), h2 pq.2 (by omega)]

omit [Fintype R] in
private lemma coeff_prod_finsupp_eq_of_agree_le {A : Type*} [CommRing A]
    {S Y : R → MvPowerSeries R A} {N : ℕ}
    (hagree : ∀ i (e : R →₀ ℕ), e.degree ≤ N → coeff e (S i) = coeff e (Y i))
    (e : R →₀ ℕ) :
    ∀ (b : R →₀ ℕ), b.degree ≤ N →
      coeff b (e.prod fun i k ↦ S i ^ k) = coeff b (e.prod fun i k ↦ Y i ^ k) := by
  induction e using Finsupp.induction_linear with
  | zero => intro b _; simp
  | add a c ha hc =>
    intro b hb
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    exact coeff_mul_eq_of_agree_le ha hc hb
  | single i k =>
    intro b hb
    rw [Finsupp.prod_single_index (h := fun j n ↦ S j ^ n) (pow_zero _),
      Finsupp.prod_single_index (h := fun j n ↦ Y j ^ n) (pow_zero _)]
    induction k generalizing b with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact coeff_mul_eq_of_agree_le (fun e he ↦ ih e he) (fun e he ↦ hagree i e he) hb

omit [Fintype R] [DecidableEq R] in
private lemma constantCoeff_prod_finsupp_eq_zero {A : Type*} [CommRing A]
    {Z : R → MvPowerSeries R A} (hZ0 : ∀ i, constantCoeff (Z i) = 0)
    {e : R →₀ ℕ} (he : e ≠ 0) :
    constantCoeff (e.prod fun i k ↦ Z i ^ k) = 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 he
  rw [Finsupp.prod, map_prod]
  refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) ?_
  rw [map_pow, hZ0 i, zero_pow hi]

private lemma coeff_subst_eq_of_agree_lt {A : Type*} [CommRing A]
    (F : MvPowerSeries R A) (hF : ∀ e : R →₀ ℕ, e.degree < 2 → coeff e F = 0)
    {S Y : R → MvPowerSeries R A} (hS0 : ∀ i, constantCoeff (S i) = 0)
    (hY0 : ∀ i, constantCoeff (Y i) = 0) {d : R →₀ ℕ}
    (hagree : ∀ i (e : R →₀ ℕ), e.degree < d.degree → coeff e (S i) = coeff e (Y i)) :
    coeff d (F.subst S) = coeff d (F.subst Y) := by
  have hSs : HasSubst S := hasSubst_of_constantCoeff_zero hS0
  have hYs : HasSubst Y := hasSubst_of_constantCoeff_zero hY0
  rw [coeff_subst hSs, coeff_subst hYs]
  refine finsum_congr fun e ↦ ?_
  by_cases he : e.degree < 2
  · rw [hF e he, zero_smul, zero_smul]
  · congr 1
    have hne : e ≠ 0 := by rintro rfl; simp at he
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
    have hi1 : 1 ≤ e i := Nat.pos_of_ne_zero hi
    let e' : R →₀ ℕ := e - Finsupp.single i 1
    have he_eq : e = Finsupp.single i 1 + e' := by
      ext j
      simp only [e', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hj
      · subst hj; omega
      · omega
    have he'0 : e' ≠ 0 := by
      rintro h0
      rw [h0, add_zero] at he_eq
      rw [he_eq, Finsupp.degree_single] at he
      omega
    rw [he_eq,
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun j n ↦ S j ^ n) (pow_zero _),
      Finsupp.prod_single_index (h := fun j n ↦ Y j ^ n) (pow_zero _),
      pow_one, pow_one]
    rcases Nat.eq_zero_or_pos d.degree with hd0 | hdpos
    · have hdz : d = 0 := (Finsupp.degree_eq_zero_iff d).1 hd0
      subst hdz
      simp [coeff_zero_eq_constantCoeff_apply, hS0 i, hY0 i]
    · exact coeff_mul_eq_of_agree_lt (hS0 i) (constantCoeff_prod_finsupp_eq_zero hS0 he'0)
        (hY0 i) (constantCoeff_prod_finsupp_eq_zero hY0 he'0) (hagree i)
        (fun b hb ↦ coeff_prod_finsupp_eq_of_agree_le (N := d.degree - 1)
          (fun j c hc ↦ hagree j c (by omega)) e' b (by omega))

private lemma coeff_subst_eq_zero_of_deg_le_one {A : Type*} [CommRing A]
    (F : MvPowerSeries R A) (hF : ∀ e : R →₀ ℕ, e.degree < 2 → coeff e F = 0)
    {Y : R → MvPowerSeries R A} (hY0 : ∀ i, constantCoeff (Y i) = 0) {d : R →₀ ℕ}
    (hd : d.degree ≤ 1) : coeff d (F.subst Y) = 0 := by
  have h := coeff_subst_eq_of_agree_lt F hF hY0 (fun _ ↦ map_zero constantCoeff) (d := d)
    fun i e he ↦ by
      have he0 : e = 0 := (Finsupp.degree_eq_zero_iff e).1 (by omega)
      rw [he0, coeff_zero_eq_constantCoeff_apply, hY0 i, map_zero]
  rw [h, coeff_subst (hasSubst_of_constantCoeff_zero fun _ ↦ map_zero constantCoeff)]
  refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
  by_cases he : e.degree < 2
  · rw [hF e he, zero_smul]
  · have hne : e ≠ 0 := by rintro rfl; simp at he
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
    have hprod0 : e.prod (fun (_ : R) (k : ℕ) ↦ (0 : MvPowerSeries R A) ^ k) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) (zero_pow hi)
    rw [hprod0, map_zero, smul_zero]

private def ramChartCoeff (π₀ : valRingCp P.d)
    (hπ₀_inv : ∀ n : ℕ, 1 ≤ n → IsUnit (π₀ ^ n - 1))
    (N : R → MvPowerSeries R (valRingCp P.d)) (d : R →₀ ℕ) (r : R) : valRingCp P.d :=
  if h : d.degree ≤ 1 then coeff d (X r : MvPowerSeries R (valRingCp P.d))
  else (((hπ₀_inv (d.degree - 1) (by omega)).unit⁻¹ : (valRingCp P.d)ˣ) : valRingCp P.d) *
    coeff d ((N r).subst fun i ↦
      (fun e ↦ if _he : e.degree < d.degree then ramChartCoeff π₀ hπ₀_inv N e i else 0 :
        MvPowerSeries R (valRingCp P.d)))
termination_by d.degree
decreasing_by exact _he

/-- **Ramified Cartier Chart Existence, Uniqueness, Frobenius Congruence, and Equivariance:**
given ANY integral `[ramPi]`-nonlinear part `N` (`hN_low`, `hN_mod`, `hN_eq`), constructs the
unique integral strict chart `Y : R → MvPowerSeries R (valRingCp P.d)` solving
`Y r (ramPi · z) = ramPi • (Y r (z) + N r (Y(z)))`, automatically proving `constantCoeff (Y r) = 0`,
linear part `X r`, the Frobenius–Artin congruence `C (auxPrimePiRam P.d) ∣ Y r - (X r + Y (g.symm r) ^ P.d)`,
and exact `(ZMod P.d)ˣ`-equivariance! -/
theorem exists_ramified_chart_of_functionalEquation
    (g : Equiv.Perm R)
    (N : R → MvPowerSeries R (valRingCp P.d))
    (hN_low : ∀ r (d : R →₀ ℕ), d.degree < 2 → coeff d (N r) = 0)
    (hN_mod : ∀ r, C (auxPrimePiRam P.d) ∣ N r + X (g.symm r) ^ P.d)
    (hN_eq : ∀ (a : (ZMod P.d)ˣ) (r : R),
      rescale (fun _ ↦ (teichmullerZMod P.d a : ℂ_[P.d])) (seriesToCp (N r)) =
        (teichmullerZMod P.d a : ℂ_[P.d]) • seriesToCp (N r)) :
    ∃ Y : R → MvPowerSeries R (valRingCp P.d),
      (∀ r, constantCoeff (Y r) = 0) ∧
      (∀ r (d : R →₀ ℕ), d.degree ≤ 1 → coeff d (Y r) = coeff d (X r : MvPowerSeries R (valRingCp P.d))) ∧
      (∀ r, rescale (fun _ ↦ ramPi P s) (seriesToCp (Y r)) =
        ramPi P s • (seriesToCp (Y r) + (seriesToCp (N r)).subst (fun j ↦ seriesToCp (Y j)))) ∧
      (∀ r, C (auxPrimePiRam P.d) ∣ Y r - (X r + Y (g.symm r) ^ P.d)) ∧
      (∀ (a : (ZMod P.d)ˣ) (r : R),
        rescale (fun _ ↦ (teichmullerZMod P.d a : ℂ_[P.d])) (seriesToCp (Y r)) =
          (teichmullerZMod P.d a : ℂ_[P.d]) • seriesToCp (Y r)) := by
  have hP_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
  have hP1 : (1 : ℝ) < P.d := mod_cast P.d_prime.one_lt
  have hpi_norm : ‖(auxPrimePiRam P.d : ℂ_[P.d])‖ = (P.d : ℝ) ^ (-(1 / 2 : ℝ)) := norm_auxPrimePiRam P.d
  have hπ₀_norm : ‖ramPi P s‖ = (P.d : ℝ) ^ (-(1 / 2 : ℝ)) := norm_ramPi P s
  have hπ₀_lt : ‖ramPi P s‖ < 1 := by
    rw [hπ₀_norm]
    exact Real.rpow_lt_one_of_one_lt_of_neg hP1 (by norm_num)
  let π₀ : valRingCp P.d := ⟨ramPi P s, hπ₀_lt.le⟩
  have hπ₀_inv : ∀ n : ℕ, 1 ≤ n → IsUnit (π₀ ^ n - 1) := fun n hn ↦ by
    rw [isUnit_integer_iff_norm_eq_one]
    have hlt : ‖(ramPi P s) ^ n‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hπ₀_lt (by omega)
    have hle : ‖(ramPi P s) ^ n - 1‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hlt.le (by simp))
    have hge : 1 ≤ ‖(ramPi P s) ^ n - 1‖ := by
      have htri : (1 : ℝ) ≤ max ‖(ramPi P s) ^ n‖ ‖(ramPi P s) ^ n - 1‖ := by
        rw [norm_sub_rev]
        simpa [add_sub_cancel] using IsUltrametricDist.norm_add_le_max ((ramPi P s) ^ n) (1 - (ramPi P s) ^ n)
      rcases le_max_iff.1 htri with h' | h'
      · linarith
      · exact h'
    exact le_antisymm hle hge
  let Y : R → MvPowerSeries R (valRingCp P.d) := fun r d ↦ ramChartCoeff P π₀ hπ₀_inv N d r
  have hY1 : ∀ r (d : R →₀ ℕ), d.degree ≤ 1 →
      coeff d (Y r) = coeff d (X r : MvPowerSeries R (valRingCp P.d)) := fun r d hd ↦ by
    change ramChartCoeff P π₀ hπ₀_inv N d r = _
    rw [ramChartCoeff, dite_eq_left hd]
  have hY0 : ∀ r, constantCoeff (Y r) = 0 := fun r ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply, hY1 r 0 (by simp), coeff_zero_eq_constantCoeff_apply,
      constantCoeff_X]
  have hYs : HasSubst Y := hasSubst_of_constantCoeff_zero hY0
  have hY_rec_coeff (r : R) (d : R →₀ ℕ) (hd : ¬d.degree ≤ 1) :
      (π₀ ^ (d.degree - 1) - 1) * coeff d (Y r) = coeff d ((N r).subst Y) := by
    let S : R → MvPowerSeries R (valRingCp P.d) := fun i e ↦
      if _he : e.degree < d.degree then ramChartCoeff P π₀ hπ₀_inv N e i else 0
    have hS0 (i : R) : constantCoeff (S i) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      change (if _he : (0 : R →₀ ℕ).degree < d.degree then ramChartCoeff P π₀ hπ₀_inv N 0 i else 0) = 0
      rw [dite_eq_left (by simp; omega)]
      have h0 := hY0 i
      rwa [← coeff_zero_eq_constantCoeff_apply] at h0
    have hagree : ∀ i (e : R →₀ ℕ), e.degree < d.degree → coeff e (S i) = coeff e (Y i) := fun i e he ↦ by
      change (if _he : e.degree < d.degree then ramChartCoeff P π₀ hπ₀_inv N e i else 0) = _
      rw [dite_eq_left he]
      rfl
    have h1 : coeff d (Y r) =
        (((hπ₀_inv (d.degree - 1) (by omega)).unit⁻¹ : (valRingCp P.d)ˣ) : valRingCp P.d) *
          coeff d ((N r).subst S) := by
      change ramChartCoeff P π₀ hπ₀_inv N d r = _
      rw [ramChartCoeff, dite_eq_right hd]
    have hmul1 : (π₀ ^ (d.degree - 1) - 1) *
        (((hπ₀_inv (d.degree - 1) (by omega)).unit⁻¹ : (valRingCp P.d)ˣ) : valRingCp P.d) = 1 :=
      (hπ₀_inv (d.degree - 1) (by omega)).mul_val_inv
    rw [h1, ← mul_assoc, hmul1, one_mul]
    exact coeff_subst_eq_of_agree_lt (N r) (hN_low r) hS0 hY0 hagree
  have hYfe : ∀ r, rescale (fun _ ↦ ramPi P s) (seriesToCp (Y r)) =
      ramPi P s • (seriesToCp (Y r) + (seriesToCp (N r)).subst (fun j ↦ seriesToCp (Y j))) := by
    intro r
    ext d
    rw [coeff_rescale, coeff_smul, map_add, Finsupp.prod, Finset.prod_pow_eq_pow_sum,
      ← Finsupp.degree_apply, ← map_subst hYs]
    by_cases hd : d.degree ≤ 1
    · rw [coeff_map, coeff_map, coeff_subst_eq_zero_of_deg_le_one (N r) (hN_low r) hY0 hd]
      change ramPi P s ^ d.degree * ((coeff d (Y r) : valRingCp P.d) : ℂ_[P.d]) =
        ramPi P s * (((coeff d (Y r) : valRingCp P.d) : ℂ_[P.d]) + 0)
      rcases Nat.eq_zero_or_pos d.degree with h0 | h1
      · have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).1 h0
        subst hd0; simp [coeff_zero_eq_constantCoeff_apply, hY0 r]
      · rw [show d.degree = 1 by omega, pow_one, add_zero]
    · have hrec : (ramPi P s ^ (d.degree - 1) - 1) * ((coeff d (Y r) : valRingCp P.d) : ℂ_[P.d]) =
          ((coeff d ((N r).subst Y) : valRingCp P.d) : ℂ_[P.d]) := by
        simpa only [map_mul, map_sub, map_pow, map_one, Subring.coe_subtype] using
          congrArg (valRingCp P.d).subtype (hY_rec_coeff r d hd)
      have hexp : ramPi P s ^ d.degree = ramPi P s * ramPi P s ^ (d.degree - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      change ramPi P s ^ d.degree * ((coeff d (Y r) : valRingCp P.d) : ℂ_[P.d]) =
        ramPi P s * (((coeff d (Y r) : valRingCp P.d) : ℂ_[P.d]) +
          ((coeff d ((N r).subst Y) : valRingCp P.d) : ℂ_[P.d]))
      rw [hexp]
      linear_combination ramPi P s * hrec
  -- Frobenius–Artin congruence `Y r ≡ X r + Y (g.symm r) ^ P.d (mod auxPrimePiRam P.d)`:
  have hYfrob : ∀ r, C (auxPrimePiRam P.d) ∣ Y r - (X r + Y (g.symm r) ^ P.d) := by
    intro r
    rw [C_dvd_iff_forall_dvd_coeff]
    intro d
    by_cases hd : d.degree ≤ 1
    · rw [map_sub, map_add, hY1 r d hd]
      have hpow0 : coeff d (Y (g.symm r) ^ P.d) = 0 := by
        have hord : ((P.d : ℕ) : ℕ∞) ≤ (Y (g.symm r) ^ P.d).order := by
          grw [← le_order_pow_of_constantCoeff_eq_zero _ (hY0 _)]
        have hlt : ((d.degree : ℕ) : ℕ∞) < (Y (g.symm r) ^ P.d).order :=
          lt_of_lt_of_le (by exact_mod_cast (by have := P.d_prime.two_le; omega : d.degree < P.d)) hord
        exact coeff_of_lt_order hlt
      rw [hpow0, add_zero, sub_self]
      exact dvd_zero _
    · have hX0 : coeff d (X r : MvPowerSeries R (valRingCp P.d)) = 0 := by
        rw [coeff_X, ite_eq_right]
        rintro rfl
        rw [Finsupp.degree_single] at hd
        omega
      rw [map_sub, map_add, hX0, zero_add]
      have hrec := hY_rec_coeff r d hd
      -- `coeff d (Y r) - coeff d (Y (g.symm r)^P.d) = π₀^(d.degree - 1) * coeff d (Y r) - coeff d ((N r + X (g.symm r)^P.d).subst Y)`
      have hsubst_add : (N r + (X (g.symm r) : MvPowerSeries R (valRingCp P.d)) ^ P.d).subst Y =
          (N r).subst Y + Y (g.symm r) ^ P.d := by
        rw [← coe_substAlgHom hYs, map_add, map_pow, coe_substAlgHom hYs, subst_X hYs]
      have hdiff : coeff d (Y r) - coeff d (Y (g.symm r) ^ P.d) =
          π₀ ^ (d.degree - 1) * coeff d (Y r) -
            coeff d ((N r + (X (g.symm r) : MvPowerSeries R (valRingCp P.d)) ^ P.d).subst Y) := by
        rw [hsubst_add, map_add]
        linear_combination -hrec
      rw [hdiff]
      refine dvd_sub ?_ ?_
      · have hdvd_pi : auxPrimePiRam P.d ∣ π₀ ^ (d.degree - 1) := by
          rw [valRingCp.dvd_iff_norm_le]
          change ‖(ramPi P s) ^ (d.degree - 1)‖ ≤ ‖(auxPrimePiRam P.d : ℂ_[P.d])‖
          rw [norm_pow, hπ₀_norm, hpi_norm, ← Real.rpow_mul_natCast hP_pos.le]
          refine Real.rpow_le_rpow_of_exponent_le hP1.le ?_
          have h1 : (1 : ℝ) ≤ (d.degree - 1 : ℕ) := by exact_mod_cast (show 1 ≤ d.degree - 1 by omega)
          nlinarith
        exact dvd_mul_of_dvd_left hdvd_pi _
      · obtain ⟨Q, hQ⟩ := hN_mod r
        rw [hQ, ← coe_substAlgHom hYs, map_mul, coe_substAlgHom hYs, subst_C, coeff_C_mul]
        exact dvd_mul_right _ _
  -- Exact `(ZMod P.d)ˣ`-equivariance by uniqueness of solutions to the functional equation:
  have hYeq : ∀ (a : (ZMod P.d)ˣ) (r : R),
      rescale (fun _ ↦ (teichmullerZMod P.d a : ℂ_[P.d])) (seriesToCp (Y r)) =
        (teichmullerZMod P.d a : ℂ_[P.d]) • seriesToCp (Y r) := by
    intro a
    let lam : ℂ_[P.d] := teichmullerZMod P.d a
    have hlam_ne : lam ≠ 0 := Units.ne_zero _
    let Z : R → MvPowerSeries R ℂ_[P.d] := fun r ↦ lam⁻¹ • rescale (fun _ ↦ lam) (seriesToCp (Y r))
    have hZ0 (r : R) : constantCoeff (Z r) = 0 := by
      simp [Z, constantCoeff_rescale_mv, show constantCoeff (seriesToCp (Y r)) = 0 from congrArg Subtype.val (hY0 r)]
    have hZ1 (r : R) (d : R →₀ ℕ) (hd : d.degree ≤ 1) :
        coeff d (Z r) = coeff d (seriesToCp (Y r)) := by
      simp only [Z, coeff_smul, coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum,
        ← Finsupp.degree_apply]
      rcases Nat.eq_zero_or_pos d.degree with h0 | h1
      · have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).1 h0
        subst hd0
        simp [coeff_zero_eq_constantCoeff_apply, hY0 r]
      · rw [show d.degree = 1 by omega, pow_one, inv_mul_cancel_left₀ hlam_ne]
    have hZfe (r : R) : rescale (fun _ ↦ ramPi P s) (Z r) =
        ramPi P s • (Z r + (seriesToCp (N r)).subst Z) := by
      have hYsC : HasSubst (fun j ↦ seriesToCp (Y j)) :=
        hasSubst_of_constantCoeff_zero fun j ↦ congrArg Subtype.val (hY0 j)
      have hZsC : HasSubst Z := hasSubst_of_constantCoeff_zero hZ0
      have hresc_smul : ∀ (c x : ℂ_[P.d]) (f : MvPowerSeries R ℂ_[P.d]),
          rescale (fun _ ↦ x) (c • f) = c • rescale (fun _ ↦ x) f := fun c x f ↦ by
        ext e; simp [coeff_rescale, mul_left_comm]
      have h1 : rescale (fun _ ↦ ramPi P s) (Z r) =
          lam⁻¹ • rescale (fun _ ↦ lam) (rescale (fun _ ↦ ramPi P s) (seriesToCp (Y r))) := by
        simp only [Z, hresc_smul, rescale_rescale]
        congr 1
        exact congrArg (fun f ↦ rescale f (seriesToCp (Y r))) (mul_comm _ _)
      rw [h1, hYfe r, hresc_smul, map_add, smul_add, smul_add, smul_comm lam⁻¹ (ramPi P s)]
      have hsub_eq : rescale (fun _ ↦ lam) ((seriesToCp (N r)).subst (fun j ↦ seriesToCp (Y j))) =
          (rescale (fun _ ↦ lam) (seriesToCp (N r))).subst Z := by
        rw [rescale_subst_eq _ hYsC, subst_rescale_eq _ hZsC]
        congr 1
        funext j
        simp only [Z, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
      rw [smul_comm lam⁻¹ (ramPi P s), hsub_eq, hN_eq a r, subst_smul hZsC]
      have hterm1 : ramPi P s • lam⁻¹ • rescale (fun _ ↦ lam) (seriesToCp (Y r)) = ramPi P s • Z r := rfl
      have hterm2 : lam⁻¹ • (lam • (seriesToCp (N r)).subst Z) = (seriesToCp (N r)).subst Z := by
        rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
      rw [hterm1, hterm2, ← smul_add]
    have hZ_eq : ∀ n : ℕ, ∀ (r : R) (d : R →₀ ℕ), d.degree = n → coeff d (Z r) = coeff d (seriesToCp (Y r)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro r d hd
        by_cases hd1 : d.degree ≤ 1
        · exact hZ1 r d hd1
        · have hN_lowC : ∀ e : R →₀ ℕ, e.degree < 2 → coeff e (seriesToCp (N r)) = 0 := fun e he ↦ by
            change ((coeff e (N r) : valRingCp P.d) : ℂ_[P.d]) = 0
            rw [hN_low r e he]; rfl
          have hsub_eq : coeff d ((seriesToCp (N r)).subst Z) =
              coeff d ((seriesToCp (N r)).subst (fun j ↦ seriesToCp (Y j))) :=
            coeff_subst_eq_of_agree_lt (seriesToCp (N r)) hN_lowC hZ0
              (fun j ↦ show constantCoeff (seriesToCp (Y j)) = 0 from congrArg Subtype.val (hY0 j))
              fun j e he ↦ ih e.degree (hd ▸ he) j e rfl
          have hZ_c := congrArg (coeff d) (hZfe r)
          have hY_c := congrArg (coeff d) (hYfe r)
          simp only [coeff_rescale, coeff_smul, map_add, Finsupp.prod, Finset.prod_pow_eq_pow_sum,
            ← Finsupp.degree_apply] at hZ_c hY_c
          rw [hsub_eq] at hZ_c
          have hpi_ne : ramPi P s ≠ 0 := norm_pos_iff.1 (hπ₀_norm.symm ▸ Real.rpow_pos_of_pos hP_pos _)
          have hfac_ne : ramPi P s ^ d.degree - ramPi P s ≠ 0 := by
            have hpow : ramPi P s ^ d.degree - ramPi P s = ramPi P s * (ramPi P s ^ (d.degree - 1) - 1) := by
              rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
            rw [hpow]
            refine mul_ne_zero hpi_ne ?_
            have hunit := hπ₀_inv (d.degree - 1) (by omega)
            intro h0
            have hu0 : (π₀ ^ (d.degree - 1) - 1 : valRingCp P.d) = 0 := Subtype.ext h0
            exact (hu0 ▸ hunit).ne_zero rfl
          have hdiff0 : (ramPi P s ^ d.degree - ramPi P s) * (coeff d (Z r) - coeff d (seriesToCp (Y r))) = 0 := by
            linear_combination hZ_c - hY_c
          exact sub_eq_zero.1 ((mul_eq_zero.1 hdiff0).resolve_left hfac_ne)
    intro r
    have heq : Z r = seriesToCp (Y r) := MvPowerSeries.ext fun d ↦ hZ_eq d.degree r d rfl
    have hmul := congrArg (lam • ·) heq
    simpa only [Z, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul] using hmul
  exact ⟨Y, hY0, hY1, hYfe, hYfrob, hYeq⟩

/-- **Per-row weighted multivariate ramified multiplication-to-Hessian theorem (`G_sc` form):**
generalizes `exists_ramified_hessian_of_multiplication` to an arbitrary scaled multiplier
`G_sc : MvPowerSeries R ℂ_[p]` and arbitrary per-row weights `l₀ : R → valRingCp p`, returning
`c_ram : R → valRingCp p` with
`C (auxPrimePiRam p) ∣ Ξ - ∑ r : R, c_ram r • (2 • (frobeniusArtinSeries g r * frobeniusArtinSeries g (m r)) - X r * X (m r))`. -/
theorem exists_weighted_ramified_hessian_of_scaled_mul
    {p : ℕ} [hp : Fact p.Prime] {R : Type} [Fintype R] [DecidableEq R] (hp3 : 3 ≤ p)
    (g m : Equiv.Perm R)
    {π₀ q₀ : ℂ_[p]} (hsq : π₀ ^ 2 = -q₀) (hq₀_norm : ‖q₀‖ = (p : ℝ)⁻¹)
    {Γ : Type} [Group Γ] [Fintype Γ]
    (w : R → Γ →* ℂ_[p]ˣ) (ν : Γ →* ℂ_[p]ˣ)
    (hdeg : ∀ d : R →₀ ℕ, d ≠ 0 → monomialCharacter w d = ν → d.degree = 2 ∨ p + 1 ≤ d.degree)
    (hpair : ∀ r : R, w r * w (m r) = ν)
    {θ : MvPowerSeries R ℂ_[p]} {t : R → ℂ_[p]} (hθ : constantCoeff θ = 1)
    (hoff : expSubst (mvLogOf (θ.rescale t) - characterProjection w ν (mvLogOf (θ.rescale t))) ∈
      (seriesToCp (p := p) (σ := R)).range)
    (Y : R → MvPowerSeries R (valRingCp p))
    (hY0 : ∀ r, constantCoeff (Y r) = 0)
    (hYfrob : ∀ r, C (auxPrimePiRam p) ∣ Y r - (X r + Y (g.symm r) ^ p))
    (hYeq : ∀ γ r, rescale (fun j ↦ (w j γ : ℂ_[p])) (seriesToCp (Y r)) =
      (w r γ : ℂ_[p]) • seriesToCp (Y r))
    (G_sc : MvPowerSeries R ℂ_[p]) (l₀ : R → valRingCp p)
    (hmul : q₀ • mvLogOf (θ.rescale t) - rescale (fun _ ↦ π₀) (mvLogOf (θ.rescale t)) =
      π₀ • G_sc.subst (fun r ↦ seriesToCp (Y r)))
    (hG_sc_bound : ∀ e : R →₀ ℕ, monomialCharacter w e = ν →
      ‖coeff e G_sc - ((p : ℂ_[p]) * auxPrimeCommonKappa p) *
          coeff e (∑ r : R, (l₀ r : ℂ_[p]) • (X r * X (m r) : MvPowerSeries R ℂ_[p]))‖ ≤
        ‖((p : ℂ_[p]) * auxPrimeCommonKappa p) * (auxPrimePiRam p : ℂ_[p])‖) :
    ∃ (W Ξ : MvPowerSeries R (valRingCp p)) (c_ram : R → valRingCp p),
      constantCoeff W = 1 ∧
      constantCoeff Ξ = 0 ∧
      θ.rescale t = seriesToCp W *
        expSubst (((auxPrimeClassScale p true : ℂ_[p]) * auxPrimeCommonKappa p) • seriesToCp Ξ) ∧
      C (auxPrimePiRam p) ∣ Ξ - ∑ r : R, c_ram r •
        (2 • (frobeniusArtinSeries g r * frobeniusArtinSeries g (m r)) - X r * X (m r)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hpi_norm : ‖(auxPrimePiRam p : ℂ_[p])‖ = (p : ℝ) ^ (-(1 / 2 : ℝ)) := norm_auxPrimePiRam p
  have hpi_lt_one : ‖(auxPrimePiRam p : ℂ_[p])‖ < 1 := by
    rw [hpi_norm]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
  have hπ₀_norm : ‖π₀‖ = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : ‖π₀‖ ^ 2 = (p : ℝ)⁻¹ := by rw [← norm_pow, hsq, norm_neg, hq₀_norm]
    have h2 : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (p : ℝ)⁻¹ := by
      rw [← Real.rpow_mul_natCast hp_pos.le]; norm_num; exact Real.rpow_neg_one _
    exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _) two_ne_zero).1 (h1.trans h2.symm)
  have hq₀_ne : q₀ ≠ 0 := norm_pos_iff.1 (hq₀_norm.symm ▸ inv_pos.2 hp_pos)
  have hπ₀_ne : π₀ ≠ 0 := norm_pos_iff.1 (hπ₀_norm.symm ▸ Real.rpow_pos_of_pos hp_pos _)
  set Θ : MvPowerSeries R ℂ_[p] := θ.rescale t
  have hΘ1 : constantCoeff Θ = 1 := (constantCoeff_rescale_mv t θ).trans hθ
  set gL : MvPowerSeries R ℂ_[p] := mvLogOf Θ
  have hgL0 : constantCoeff gL = 0 := constantCoeff_mvLogOf hΘ1
  set B : MvPowerSeries R ℂ_[p] := characterProjection w ν gL
  have hB0 : constantCoeff B = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_characterProjection,
      coeff_zero_eq_constantCoeff_apply, hgL0]; simp
  set κ_ram : ℂ_[p] := (auxPrimeClassScale p true : ℂ_[p]) * auxPrimeCommonKappa p
  set θ_root : ℂ_[p] := (p : ℂ_[p]) * auxPrimeCommonKappa p
  have hθ_root_norm : ‖θ_root‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
    simpa [θ_root, mul_comm] using norm_auxPrimeCommonKappa_mul_p p
  have hκ_ram_norm : ‖κ_ram‖ = (p : ℝ) ^ (1 / 2 - 1 / ((p : ℝ) - 1)) := by
    have hmul_k := norm_auxPrimeClassScale_mul_kappa_mul_localMod p true
    rw [norm_mul] at hmul_k
    have hpi : ‖(auxPrimeLocalMod p true : ℂ_[p])‖ = (p : ℝ) ^ (-(1 / 2 : ℝ)) := norm_auxPrimePiRam p
    change ‖κ_ram‖ * ‖(auxPrimeLocalMod p true : ℂ_[p])‖ = _ at hmul_k
    rw [hpi] at hmul_k
    have hpi_pos : (0 : ℝ) < (p : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hp_pos _
    have hdiv : ‖κ_ram‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ) / (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      eq_div_of_mul_eq hpi_pos.ne' hmul_k
    rw [hdiv, ← Real.rpow_sub hp_pos]; congr 1; ring
  have hκ_ram_ne : κ_ram ≠ 0 := norm_pos_iff.1 (hκ_ram_norm.symm ▸ Real.rpow_pos_of_pos hp_pos _)
  have hθ_root_ne : θ_root ≠ 0 := norm_pos_iff.1 (hθ_root_norm.symm ▸ Real.rpow_pos_of_pos hp_pos _)
  obtain ⟨W, hW⟩ := hoff
  have hW1 : constantCoeff W = 1 := by
    apply Subtype.ext; change constantCoeff (seriesToCp W) = 1; rw [hW]
    have hsub0 : constantCoeff (gL - B) = 0 := by rw [map_sub, hgL0, hB0, sub_zero]
    rw [expSubst, constantCoeff_subst_of_constantCoeff_eq_zero _ hsub0]; simp
  have hYs : HasSubst (fun r ↦ seriesToCp (Y r)) :=
    hasSubst_of_constantCoeff_zero fun r ↦ congrArg Subtype.val (hY0 r)
  have hYsO : HasSubst Y := hasSubst_of_constantCoeff_zero hY0
  have hproj_mul :
      q₀ • B - rescale (fun _ ↦ π₀) B =
        π₀ • (characterProjection w ν G_sc).subst (fun r ↦ seriesToCp (Y r)) := by
    have h1 := congrArg (characterProjection w ν) hmul
    have hlhs : characterProjection w ν (q₀ • gL - rescale (fun _ ↦ π₀) gL) =
        q₀ • B - rescale (fun _ ↦ π₀) B := by
      ext d; simp only [B, map_sub, coeff_characterProjection, coeff_smul, coeff_rescale]
      split_ifs <;> ring
    have hrhs : characterProjection w ν (π₀ • G_sc.subst (fun r ↦ seriesToCp (Y r))) =
        π₀ • (characterProjection w ν G_sc).subst (fun r ↦ seriesToCp (Y r)) := by
      have hsmul : ∀ Q : MvPowerSeries R ℂ_[p],
          characterProjection w ν (π₀ • Q) = π₀ • characterProjection w ν Q := fun Q ↦ by
        ext d; simp only [coeff_characterProjection, coeff_smul]; split_ifs <;> simp
      rw [hsmul, characterProjection_subst_eq w ν hYs hYeq]
    rw [← hlhs, ← hrhs]; exact h1
  set Q_pair : MvPowerSeries R ℂ_[p] := ∑ r : R, (l₀ r : ℂ_[p]) • (X r * X (m r) : MvPowerSeries R ℂ_[p])
  set G_res : MvPowerSeries R ℂ_[p] := characterProjection w ν G_sc - θ_root • Q_pair
  have h_G_res_bound : ∀ e : R →₀ ℕ, ‖coeff e G_res‖ ≤ ‖θ_root * (auxPrimePiRam p : ℂ_[p])‖ := by
    intro e
    have hQ_char : monomialCharacter w e ≠ ν → coeff e Q_pair = 0 := by
      intro hne; dsimp only [Q_pair]; rw [map_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [coeff_smul, X_mul_X_eq_monomial, coeff_monomial, ite_eq_right, mul_zero]
      intro heq; subst heq; apply hne; ext γ
      have hp_r := congrArg (fun χ : Γ →* ℂ_[p]ˣ ↦ χ γ) (hpair r)
      have hm_eq : monomialCharacter w (Finsupp.single r 1 + Finsupp.single (m r) 1) γ =
          w r γ * w (m r) γ := by
        simp [monomialCharacter, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      exact congrArg Units.val (hm_eq.trans hp_r)
    dsimp only [G_res]
    rw [map_sub, coeff_characterProjection, coeff_smul]
    by_cases hchar : monomialCharacter w e = ν
    · rw [ite_eq_left hchar]; exact hG_sc_bound e hchar
    · rw [ite_eq_right hchar, hQ_char hchar, mul_zero, sub_zero, norm_zero]; exact norm_nonneg _
  have hθpi_ne : θ_root * (auxPrimePiRam p : ℂ_[p]) ≠ 0 :=
    mul_ne_zero hθ_root_ne (norm_pos_iff.1 (hpi_norm.symm ▸ Real.rpow_pos_of_pos hp_pos _))
  obtain ⟨E_G, hE_G⟩ :
      ((θ_root * (auxPrimePiRam p : ℂ_[p]))⁻¹ • G_res) ∈ (seriesToCp (p := p) (σ := R)).range := by
    rw [mem_range_seriesToCp_iff]
    intro e; rw [coeff_smul, norm_mul, norm_inv]
    exact (inv_mul_le_iff₀ (norm_pos_iff.2 hθpi_ne)).2 (by simpa using h_G_res_bound e)
  have hG_subst_eq :
      (characterProjection w ν G_sc).subst (fun r ↦ seriesToCp (Y r)) =
        θ_root • seriesToCp (∑ r : R, l₀ r • (Y r * Y (m r))) +
          (θ_root * (auxPrimePiRam p : ℂ_[p])) • seriesToCp (E_G.subst Y) := by
    have h_split : characterProjection w ν G_sc =
        θ_root • Q_pair + (θ_root * (auxPrimePiRam p : ℂ_[p])) • seriesToCp E_G := by
      rw [hE_G, smul_smul, mul_inv_cancel₀ hθpi_ne, one_smul]; dsimp [G_res]; abel
    have hQ_subst : Q_pair.subst (fun r ↦ seriesToCp (Y r)) =
        seriesToCp (∑ r : R, l₀ r • (Y r * Y (m r))) := by
      dsimp only [Q_pair]
      rw [← coe_substAlgHom hYs, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [coe_substAlgHom hYs, subst_smul hYs, ← coe_substAlgHom hYs, map_mul, coe_substAlgHom hYs,
        subst_X hYs, subst_X hYs, seriesToCp_smul, map_mul]
    rw [h_split, ← coe_substAlgHom hYs, map_add, coe_substAlgHom hYs, subst_smul hYs,
      subst_smul hYs, hQ_subst, ← map_subst hYsO]
  set X₀ : MvPowerSeries R ℂ_[p] := κ_ram⁻¹ • B
  set u₀ : ℂ_[p] := (π₀ * θ_root) / (q₀ * κ_ram)
  have hu₀_norm : ‖u₀‖ = 1 := by
    change ‖(π₀ * θ_root) / (q₀ * κ_ram)‖ = 1
    rw [norm_div, norm_mul, hπ₀_norm, hθ_root_norm, norm_mul, hq₀_norm, hκ_ram_norm,
      ← Real.rpow_add hp_pos, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]
    have hexp : -(1 / 2 : ℝ) + -(1 / ((p : ℝ) - 1)) = -1 + (1 / 2 - 1 / ((p : ℝ) - 1)) := by ring
    rw [hexp, div_self (Real.rpow_pos_of_pos hp_pos _).ne']
  let u₀' : valRingCp p := ⟨u₀, hu₀_norm.le⟩
  set l_eff : R → valRingCp p := fun r ↦ u₀' * l₀ r
  have hX₀_frob : ∀ d : R →₀ ℕ,
      ‖(1 - π₀ ^ d.degree / q₀) * coeff d X₀ -
        ((coeff d (∑ r : R, l_eff r • (Y r * Y (m r))) : valRingCp p) : ℂ_[p])‖ ≤
        ‖(auxPrimePiRam p : ℂ_[p])‖ := by
    intro d
    have hcoeff := congrArg (coeff d) (hproj_mul.trans (congrArg (π₀ • ·) hG_subst_eq))
    have hdeg_prod : d.prod (fun _ k ↦ π₀ ^ k) = π₀ ^ d.degree := by
      rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
    simp only [map_sub, map_add, coeff_smul, coeff_rescale, hdeg_prod] at hcoeff
    have hB_eq : coeff d B = κ_ram * coeff d X₀ := by simp [X₀, mul_inv_cancel_left₀ hκ_ram_ne]
    rw [hB_eq] at hcoeff
    have hdiff :
        (1 - π₀ ^ d.degree / q₀) * coeff d X₀ -
          ((coeff d (∑ r : R, l_eff r • (Y r * Y (m r))) : valRingCp p) : ℂ_[p]) =
          u₀ * (auxPrimePiRam p : ℂ_[p]) * ((coeff d (E_G.subst Y) : valRingCp p) : ℂ_[p]) := by
      have hl_coe : ((coeff d (∑ r : R, l_eff r • (Y r * Y (m r))) : valRingCp p) : ℂ_[p]) =
          u₀ * coeff d (seriesToCp (∑ r : R, l₀ r • (Y r * Y (m r)))) := by
        rw [show (∑ r : R, l_eff r • (Y r * Y (m r))) = u₀' • ∑ r : R, l₀ r • (Y r * Y (m r)) by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [smul_smul]]
        rw [coeff_smul]; rfl
      rw [hl_coe]
      change _ = u₀ * (auxPrimePiRam p : ℂ_[p]) * coeff d (seriesToCp (E_G.subst Y))
      dsimp only [u₀]
      field_simp [hq₀_ne, hκ_ram_ne]
      linear_combination hcoeff
    rw [hdiff, norm_mul, norm_mul, hu₀_norm, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (coeff d (E_G.subst Y)).property
  have hY_A : ∀ r : R, C (auxPrimePiRam p) ∣ Y r - frobeniusArtinSeries (p := p) g r :=
    C_dvd_sub_frobeniusArtinSeries (auxPrimePiRam_dvd p) g Y hY0 hYfrob
  have hsum_YA :
      C (auxPrimePiRam p) ∣
        (∑ r : R, l_eff r • (Y r * Y (m r))) -
          ∑ r : R, l_eff r • (frobeniusArtinSeries (p := p) g r * frobeniusArtinSeries (p := p) g (m r)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun r _ ↦ ?_
    rw [← smul_sub, smul_eq_C_mul]
    refine dvd_mul_of_dvd_right ?_ _
    have hsplit :
        Y r * Y (m r) - frobeniusArtinSeries (p := p) g r * frobeniusArtinSeries (p := p) g (m r) =
          (Y r - frobeniusArtinSeries (p := p) g r) * Y (m r) +
            frobeniusArtinSeries (p := p) g r * (Y (m r) - frobeniusArtinSeries (p := p) g (m r)) := by
      ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left (hY_A r) _) (dvd_mul_of_dvd_right (hY_A (m r)) _)
  have hcop2 : p.Coprime 2 := (Nat.coprime_primes hp.out Nat.prime_two).2 (by omega)
  have h2_unit : IsUnit ((2 : ℕ) : valRingCp p) :=
    isUnit_integer_iff_norm_eq_one.2 (hcop2.norm_natCast_eq_one ℂ_[p])
  obtain ⟨half, hhalf⟩ : ∃ half : valRingCp p, 2 * half = 1 := h2_unit.exists_right_inv
  set c_ram : R → valRingCp p := fun r ↦ half * l_eff r
  set H_target : MvPowerSeries R (valRingCp p) :=
    ∑ r : R, c_ram r •
      (2 • (frobeniusArtinSeries (p := p) g r * frobeniusArtinSeries (p := p) g (m r)) -
        X r * X (m r))
  have hX₀_target : ∀ d : R →₀ ℕ,
      ‖coeff d X₀ - ((coeff d H_target : valRingCp p) : ℂ_[p])‖ ≤ ‖(auxPrimePiRam p : ℂ_[p])‖ := by
    intro d
    have hYA_d :
        ‖((coeff d (∑ r : R, l_eff r • (Y r * Y (m r))) : valRingCp p) : ℂ_[p]) -
          ((coeff d (∑ r : R, l_eff r • (frobeniusArtinSeries (p := p) g r *
            frobeniusArtinSeries (p := p) g (m r))) : valRingCp p) : ℂ_[p])‖ ≤
          ‖(auxPrimePiRam p : ℂ_[p])‖ := by
      have hdvd := C_dvd_iff_forall_dvd_coeff.1 hsum_YA d
      rw [map_sub] at hdvd
      exact (valRingCp.dvd_iff_norm_le _ _).1 hdvd
    have hX₀_A :
        ‖(1 - π₀ ^ d.degree / q₀) * coeff d X₀ -
          ((coeff d (∑ r : R, l_eff r • (frobeniusArtinSeries (p := p) g r *
            frobeniusArtinSeries (p := p) g (m r))) : valRingCp p) : ℂ_[p])‖ ≤
          ‖(auxPrimePiRam p : ℂ_[p])‖ := by
      have htri :
          (1 - π₀ ^ d.degree / q₀) * coeff d X₀ -
            ((coeff d (∑ r : R, l_eff r • (frobeniusArtinSeries (p := p) g r *
              frobeniusArtinSeries (p := p) g (m r))) : valRingCp p) : ℂ_[p]) =
            ((1 - π₀ ^ d.degree / q₀) * coeff d X₀ -
              ((coeff d (∑ r : R, l_eff r • (Y r * Y (m r))) : valRingCp p) : ℂ_[p])) +
            (((coeff d (∑ r : R, l_eff r • (Y r * Y (m r))) : valRingCp p) : ℂ_[p]) -
              ((coeff d (∑ r : R, l_eff r • (frobeniusArtinSeries (p := p) g r *
                frobeniusArtinSeries (p := p) g (m r))) : valRingCp p) : ℂ_[p])) := by
        ring
      rw [htri]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hX₀_frob d) hYA_d)
    by_cases hlt2 : d.degree < 2
    · have hX₀_zero : coeff d X₀ = 0 := by
        rw [coeff_smul, coeff_characterProjection]
        by_cases hd0 : d = 0
        · subst hd0; simp [coeff_zero_eq_constantCoeff_apply, hgL0]
        · have hnot : monomialCharacter w d ≠ ν := fun hchar ↦ by
            rcases hdeg d hd0 hchar with h2 | hhi <;> omega
          simp [hnot]
      have hH_zero : coeff d H_target = 0 := by
        dsimp only [H_target]; rw [map_sum]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [coeff_smul, map_sub, map_nsmul,
          coeff_frobeniusArtinSeries_mul_eq_zero_of_degree_lt_two (p := p) g r (m r) hlt2,
          coeff_X_mul_X_eq_zero_of_degree_ne_two (p := p) r (m r) (by omega)]
        simp
      rw [hX₀_zero, hH_zero, ZeroMemClass.coe_zero, sub_zero, norm_zero]; exact norm_nonneg _
    · push Not at hlt2
      rcases eq_or_lt_of_le hlt2 with hdeg2 | hdeg3
      · have hdeg2' : d.degree = 2 := hdeg2.symm
        have hfac2 : 1 - π₀ ^ d.degree / q₀ = 2 := by
          rw [hdeg2', hsq, neg_div, div_self hq₀_ne, sub_neg_eq_add, one_add_one_eq_two]
        rw [hfac2] at hX₀_A
        have hH_deg2 :
            coeff d H_target =
              half * coeff d (∑ r : R, l_eff r • (frobeniusArtinSeries (p := p) g r *
                frobeniusArtinSeries (p := p) g (m r))) := by
          dsimp only [H_target, c_ram]
          rw [map_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [coeff_smul, coeff_smul, map_sub, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
            coeff_frobeniusArtinSeries_mul_eq_X_mul_of_degree_eq_two (p := p) g r (m r) hdeg2']
          ring
        rw [hH_deg2]
        have h_half_coe : (2 : ℂ_[p]) * (half : ℂ_[p]) = 1 := by
          have h1 := congrArg (valRingCp p).subtype hhalf
          rw [map_mul, map_ofNat, map_one] at h1; exact h1
        have heq :
            coeff d X₀ - ((half * coeff d (∑ r : R, l_eff r • (frobeniusArtinSeries (p := p) g r *
                frobeniusArtinSeries (p := p) g (m r))) : valRingCp p) : ℂ_[p]) =
              (half : ℂ_[p]) * (2 * coeff d X₀ -
                ((coeff d (∑ r : R, l_eff r • (frobeniusArtinSeries (p := p) g r *
                  frobeniusArtinSeries (p := p) g (m r))) : valRingCp p) : ℂ_[p])) := by
          push_cast; linear_combination -(coeff d X₀) * h_half_coe
        rw [heq, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) half.property).trans hX₀_A
      · have hH_deg3 :
            coeff d H_target =
              coeff d (∑ r : R, l_eff r • (frobeniusArtinSeries (p := p) g r *
                frobeniusArtinSeries (p := p) g (m r))) := by
          dsimp only [H_target, c_ram]
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [coeff_smul, coeff_smul, map_sub, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
            coeff_X_mul_X_eq_zero_of_degree_ne_two (p := p) r (m r) (by omega), sub_zero]
          linear_combination (l_eff r * coeff d (frobeniusArtinSeries (p := p) g r *
            frobeniusArtinSeries (p := p) g (m r))) * hhalf
        rw [hH_deg3]
        have h_pow_le : ‖π₀ ^ d.degree / q₀‖ ≤ ‖(auxPrimePiRam p : ℂ_[p])‖ := by
          have hk : d.degree = (d.degree - 2) + 2 := by omega
          have hpow_eq : π₀ ^ d.degree / q₀ = -(π₀ ^ (d.degree - 2)) := by
            conv_lhs => rw [hk, pow_add, hsq]; field_simp [hq₀_ne]
          rw [hpow_eq, norm_neg, norm_pow, hπ₀_norm, hpi_norm, ← Real.rpow_mul_natCast hp_pos.le]
          refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
          have h1 : (1 : ℝ) ≤ (d.degree - 2 : ℕ) := by exact_mod_cast (show 1 ≤ d.degree - 2 by omega)
          nlinarith
        exact norm_sub_le_of_one_sub_mul_sub_le hpi_lt_one h_pow_le
          (coeff d (∑ r : R, l_eff r • (frobeniusArtinSeries (p := p) g r *
            frobeniusArtinSeries (p := p) g (m r)))).property hX₀_A
  have hX₀_int : ∀ d : R →₀ ℕ, ‖coeff d X₀‖ ≤ 1 := fun d ↦ by
    have htri : ‖coeff d X₀‖ ≤ max ‖coeff d X₀ - ((coeff d H_target : valRingCp p) : ℂ_[p])‖
        ‖((coeff d H_target : valRingCp p) : ℂ_[p])‖ := by
      simpa using IsUltrametricDist.norm_add_le_max
        (coeff d X₀ - ((coeff d H_target : valRingCp p) : ℂ_[p]))
        ((coeff d H_target : valRingCp p) : ℂ_[p])
    exact htri.trans (max_le ((hX₀_target d).trans hpi_lt_one.le) (coeff d H_target).property)
  obtain ⟨Ξ, hΞ⟩ := mem_range_seriesToCp_iff.2 hX₀_int
  have hΞ0 : constantCoeff Ξ = 0 := by
    apply Subtype.ext; change constantCoeff (seriesToCp Ξ) = 0
    rw [hΞ, constantCoeff_smul, hB0, smul_zero]
  have hfac : Θ = seriesToCp W * expSubst (κ_ram • seriesToCp Ξ) := by
    have hsub0 : constantCoeff (gL - B) = 0 := by rw [map_sub, hgL0, hB0, sub_zero]
    have hκΞ : κ_ram • seriesToCp Ξ = B := by rw [hΞ, smul_smul, mul_inv_cancel₀ hκ_ram_ne, one_smul]
    rw [hW, hκΞ, ← expSubst_add _ hsub0 hB0, sub_add_cancel, expSubst_mvLogOf hΘ1]
  have hdvd_H : C (auxPrimePiRam p) ∣ Ξ - H_target := by
    rw [C_dvd_iff_forall_dvd_coeff]
    intro d; rw [valRingCp.dvd_iff_norm_le]
    have hcoe : ((coeff d (Ξ - H_target) : valRingCp p) : ℂ_[p]) =
        coeff d X₀ - ((coeff d H_target : valRingCp p) : ℂ_[p]) := by
      rw [map_sub, AddSubgroupClass.coe_sub]; congr 1
      change coeff d (seriesToCp Ξ) = coeff d X₀; rw [hΞ]
    rw [hcoe]; exact hX₀_target d
  exact ⟨W, Ξ, c_ram, hW1, hΞ0, hfac, hdvd_H⟩

/-- **General-`k` ramified-block theorem directly from an integral unit `U_π` with
`C (auxPrimePiRam P.d) ∣ pderiv k U_π` (ZERO `H_ram`, ZERO constant-`c_ram` obstruction!):**
given ANY integral unit `U_π ∈ valRingCp P.d[[R]]` (`constantCoeff U_π = 1`) representing
`expSubst (ramQ • mvLogOf θ - rescale ramPi (mvLogOf θ))` in the ramified chart `t • Y`,
whose partial derivatives are divisible by `auxPrimePiRam P.d` and whose non-partner degree-2
coefficients have norm `≤ P.d⁻¹`, proves the full per-row weighted ramified Hessian congruence
`C (auxPrimePiRam P.d) ∣ Ξ - ∑ r, c_ram r • (2 • (A_r * A_{m r}) - X_r * X_{m r})`! -/
theorem exists_ramified_block_of_pderiv_dvd
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    {R : Type} [Fintype R] [DecidableEq R]
    (g m : Equiv.Perm R) (hm_inv : ∀ r, m (m r) = r) (hm_ne : ∀ r, m r ≠ r)
    {t : R → ℂ_[P.d]} (ht : ∀ r, ‖t r‖ = (P.d : ℝ) ^ (-(1 / (2 * ((P.d : ℝ) - 1)))))
    {θ : MvPowerSeries R ℂ_[P.d]} (hθ : constantCoeff θ = 1)
    (hnat : ∀ n : ℕ, P.d.Coprime n →
      rescale (fun _ : R ↦ (n : ℂ_[P.d])) (θ.rescale t) * ((θ.rescale t).invOfUnit 1) ^ (n ^ 2) ∈
        (seriesToCp (p := P.d) (σ := R)).range)
    (Y : R → MvPowerSeries R (valRingCp P.d))
    (hY0 : ∀ r, constantCoeff (Y r) = 0)
    (hYfrob : ∀ r, C (auxPrimePiRam P.d) ∣ Y r - (X r + Y (g.symm r) ^ P.d))
    (hYeq : ∀ (a : (ZMod P.d)ˣ) (r : R),
      rescale (fun _ ↦ (teichmullerZMod P.d a : ℂ_[P.d])) (seriesToCp (Y r)) =
        (teichmullerZMod P.d a : ℂ_[P.d]) • seriesToCp (Y r))
    (U_π : MvPowerSeries R (valRingCp P.d))
    (hU1 : constantCoeff U_π = 1)
    (hpderiv : ∀ r : R, C (auxPrimePiRam P.d) ∣ pderiv r U_π)
    (hmul : ramQ P s • mvLogOf (θ.rescale t) - rescale (fun _ ↦ ramPi P s) (mvLogOf (θ.rescale t)) =
      mvLogOf ((seriesToCp U_π).subst (fun r ↦ t r • seriesToCp (Y r))))
    (hdeg2_nonpartner : ∀ r₁ r₂ : R, r₂ ≠ m r₁ →
      ‖((coeff (Finsupp.single r₁ 1 + Finsupp.single r₂ 1) U_π : valRingCp P.d) : ℂ_[P.d])‖ ≤ (P.d : ℝ)⁻¹) :
    ∃ (W Ξ : MvPowerSeries R (valRingCp P.d)) (c_ram : R → valRingCp P.d),
      constantCoeff W = 1 ∧
      constantCoeff Ξ = 0 ∧
      θ.rescale t = seriesToCp W *
        expSubst (((auxPrimeClassScale P.d true : ℂ_[P.d]) * auxPrimeCommonKappa P.d) • seriesToCp Ξ) ∧
      C (auxPrimePiRam P.d) ∣ Ξ - ∑ r : R, c_ram r •
        (2 • (frobeniusArtinSeries g r * frobeniusArtinSeries g (m r)) - X r * X (m r)) := by
  have hp_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
  have hp1 : (1 : ℝ) < P.d := mod_cast P.d_prime.one_lt
  have hPm1_pos : (0 : ℝ) < (P.d : ℝ) - 1 := sub_pos.2 hp1
  have hpi_norm : ‖(auxPrimePiRam P.d : ℂ_[P.d])‖ = (P.d : ℝ) ^ (-(1 / 2 : ℝ)) := norm_auxPrimePiRam P.d
  have hramPi_norm : ‖ramPi P s‖ = (P.d : ℝ) ^ (-(1 / 2 : ℝ)) := norm_ramPi P s
  have hramPi_ne : ramPi P s ≠ 0 := norm_pos_iff.1 (hramPi_norm.symm ▸ Real.rpow_pos_of_pos hp_pos _)
  set θ_root : ℂ_[P.d] := (P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d
  have hθ_root_norm : ‖θ_root‖ = (P.d : ℝ) ^ (-(1 / ((P.d : ℝ) - 1))) := by
    simpa [θ_root, mul_comm] using norm_auxPrimeCommonKappa_mul_p P.d
  have hθ_root_ne : θ_root ≠ 0 := norm_pos_iff.1 (hθ_root_norm.symm ▸ Real.rpow_pos_of_pos hp_pos _)
  have h2_norm : ‖(2 : ℂ_[P.d])‖ = 1 :=
    ((Nat.coprime_primes P.d_prime Nat.prime_two).2 (by have := three_le_d P; omega)).norm_natCast_eq_one ℂ_[P.d]
  have h2_ne : (2 : ℂ_[P.d]) ≠ 0 := norm_pos_iff.1 (by rw [h2_norm]; norm_num)
  have hΘ1 : constantCoeff (θ.rescale t) = 1 := (constantCoeff_rescale_mv t θ).trans hθ
  have hoff := offCharacter_integral_of_nat_mul_quotient (three_le_d P) hΘ1 hnat
  -- Non-`P.d`-multiple coefficients of `U_π` are divisible by `auxPrimePiRam P.d`.
  have hU_nonmult (d : R →₀ ℕ) (hd : ¬∃ e, d = P.d • e) :
      ‖((coeff d U_π : valRingCp P.d) : ℂ_[P.d])‖ ≤ (P.d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    obtain ⟨i, hi⟩ : ∃ i, ¬P.d ∣ d i := by
      by_contra! hall
      exact hd ⟨d.mapRange (fun n ↦ n / P.d) (Nat.zero_div P.d),
        Finsupp.ext fun i ↦ Nat.eq_mul_of_div_eq_right (hall i) rfl⟩
    let b := d - Finsupp.single i 1
    have hpos : 1 ≤ d i := Nat.pos_of_ne_zero fun h ↦ hi (h ▸ dvd_zero P.d)
    have he : b + Finsupp.single i 1 = d := by
      ext j; by_cases hj : j = i
      · subst hj; simp [b, Nat.sub_add_cancel hpos]
      · simp [b, hj]
    have hbi : b i + 1 = d i := by simpa using DFunLike.congr_fun he i
    obtain ⟨D, hD⟩ := hpderiv i
    have hcoe := congrArg (coeff b) hD
    rw [coeff_pderiv, he, ← Nat.cast_add_one, hbi, coeff_C_mul] at hcoe
    have hunit : IsUnit (d i : valRingCp P.d) :=
      isUnit_integer_iff_norm_eq_one.2 ((P.d_prime.coprime_iff_not_dvd.2 hi).norm_natCast_eq_one ℂ_[P.d])
    have hdvd : auxPrimePiRam P.d ∣ coeff d U_π := hunit.dvd_mul_right.1 ⟨coeff b D, hcoe⟩
    rw [← hpi_norm]
    exact (valRingCp.dvd_iff_norm_le _ _).1 hdvd
  have hprod_t (d : R →₀ ℕ) : ‖d.prod (fun r e ↦ t r ^ e)‖ =
      (P.d : ℝ) ^ (-(d.degree : ℝ) / (2 * ((P.d : ℝ) - 1))) := by
    rw [Finsupp.prod, norm_prod]
    simp_rw [norm_pow, ht, ← Real.rpow_mul_natCast hp_pos.le]
    rw [← Real.rpow_sum_of_pos hp_pos, Finsupp.degree_apply]
    congr 1; rw [← Finset.mul_sum]; push_cast; ring
  -- Define `H₀ := (seriesToCp U_π).rescale t - 1` and `G_sc := (ramPi P s)⁻¹ • mvLogOf ((seriesToCp U_π).rescale t)`.
  set H₀ : MvPowerSeries R ℂ_[P.d] := (seriesToCp U_π).rescale t - 1
  have hH₀_const : constantCoeff H₀ = 0 := by
    simp [H₀, constantCoeff_rescale_mv, show constantCoeff (seriesToCp U_π) = 1 from congrArg Subtype.val hU1]
  have hU_res1 : constantCoeff ((seriesToCp U_π).rescale t) = 1 := by
    rw [constantCoeff_rescale_mv]; exact congrArg Subtype.val hU1
  set G_sc : MvPowerSeries R ℂ_[P.d] := (ramPi P s)⁻¹ • mvLogOf ((seriesToCp U_π).rescale t)
  have hYs : HasSubst (fun r ↦ seriesToCp (Y r)) :=
    hasSubst_of_constantCoeff_zero fun r ↦ congrArg Subtype.val (hY0 r)
  have hmul_G : ramQ P s • mvLogOf (θ.rescale t) - rescale (fun _ ↦ ramPi P s) (mvLogOf (θ.rescale t)) =
      ramPi P s • G_sc.subst (fun r ↦ seriesToCp (Y r)) := by
    have hsubst_eq : (seriesToCp U_π).subst (fun r ↦ t r • seriesToCp (Y r)) =
        ((seriesToCp U_π).rescale t).subst (fun r ↦ seriesToCp (Y r)) := by
      rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X t) hYs]
      congr 1; funext r; simp [subst_smul hYs, subst_X hYs]
    dsimp only [G_sc]
    rw [hmul, hsubst_eq, mvLogOf_subst hU_res1 hYs, subst_smul hYs, smul_smul,
      mul_inv_cancel₀ hramPi_ne, one_smul]
  -- Bound `coeff e (H₀ ^ n)` for `n ≥ 2` and `e.degree ≥ 2`: universal `-k/2 + k/2 = 0` cancellation!
  have hH₀_pow_bound : ∀ (n : ℕ) (e : R →₀ ℕ),
      ‖coeff e (H₀ ^ n)‖ ≤ (P.d : ℝ) ^ (-(n : ℝ) / 2 - (n : ℝ) / (2 * ((P.d : ℝ) - 1))) := by
    intro n
    induction n with
    | zero =>
      intro e; rw [pow_zero, coeff_one]
      split_ifs <;> simp
    | succ n ih =>
      intro e
      rw [pow_succ, coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx ↦ ?_
      rw [norm_mul]
      by_cases hx2 : x.2 = 0
      · rw [hx2, coeff_zero_eq_constantCoeff_apply, hH₀_const, norm_zero, mul_zero]; positivity
      · have hx2_deg : 1 ≤ x.2.degree := by
          obtain ⟨r, hr⟩ := Finsupp.ne_iff.1 hx2
          rw [Finsupp.degree_apply]
          exact le_trans (Nat.pos_of_ne_zero hr) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.2 hr))
        have hH₀_x2 : ‖coeff x.2 H₀‖ ≤ (P.d : ℝ) ^ (-(1 / 2 : ℝ) - 1 / (2 * ((P.d : ℝ) - 1))) := by
          have hc : coeff x.2 H₀ = x.2.prod (fun r e ↦ t r ^ e) * ((coeff x.2 U_π : valRingCp P.d) : ℂ_[P.d]) := by
            simp [H₀, coeff_rescale, coeff_one, hx2]
          rw [hc, norm_mul, hprod_t]
          by_cases hmult : ∃ f, x.2 = P.d • f
          · obtain ⟨f, hf⟩ := hmult
            have hf_ne : f ≠ 0 := fun h0 ↦ hx2 (by rw [hf, h0, smul_zero])
            have hf_deg : 1 ≤ f.degree := by
              obtain ⟨r, hr⟩ := Finsupp.ne_iff.1 hf_ne
              rw [Finsupp.degree_apply]
              exact le_trans (Nat.pos_of_ne_zero hr) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finsupp.mem_support_iff.2 hr))
            have hdeg_ge : P.d ≤ x.2.degree := by
              rw [hf, map_nsmul, smul_eq_mul]; exact Nat.le_mul_of_pos_right P.d hf_deg
            refine (mul_le_of_le_one_right (Real.rpow_nonneg hp_pos.le _) (coeff x.2 U_π).property).trans ?_
            refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
            have hdegR : (P.d : ℝ) ≤ (x.2.degree : ℝ) := mod_cast hdeg_ge
            have h1 : -(1 / 2 : ℝ) - 1 / (2 * ((P.d : ℝ) - 1)) = -(P.d : ℝ) / (2 * ((P.d : ℝ) - 1)) := by
              field_simp [hPm1_pos.ne']; ring
            rw [h1]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          · refine (mul_le_mul_of_nonneg_left (hU_nonmult x.2 hmult) (Real.rpow_nonneg hp_pos.le _)).trans ?_
            rw [← Real.rpow_add hp_pos]
            refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
            have hdegR : (1 : ℝ) ≤ (x.2.degree : ℝ) := mod_cast hx2_deg
            have hdiv : -(x.2.degree : ℝ) / (2 * ((P.d : ℝ) - 1)) ≤ -1 / (2 * ((P.d : ℝ) - 1)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
            have hneg1 : -1 / (2 * ((P.d : ℝ) - 1)) = -(1 / (2 * ((P.d : ℝ) - 1))) := by ring
            linarith
        refine (mul_le_mul (ih x.1) hH₀_x2 (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _)).trans ?_
        rw [← Real.rpow_add hp_pos]
        refine le_of_eq (congrArg ((P.d : ℝ) ^ ·) ?_)
        push_cast; ring
  have hlog_tail_bound (e : R →₀ ℕ) (n : ℕ) (hn : 2 ≤ n) :
      ‖(ramPi P s)⁻¹ * (PowerSeries.coeff n (PowerSeries.log ℂ_[P.d]) * coeff e (H₀ ^ n))‖ ≤
        ‖θ_root * (auxPrimePiRam P.d : ℂ_[P.d])‖ := by
    have hlog_c : PowerSeries.coeff n (PowerSeries.log ℂ_[P.d]) = (-1 : ℂ_[P.d]) ^ (n + 1) / (n : ℂ_[P.d]) := by
      simp [PowerSeries.log, PowerSeries.coeff_mk, show n ≠ 0 by omega]
    rw [hlog_c, norm_mul, norm_mul, norm_inv, hramPi_norm, norm_div, norm_pow, norm_neg, norm_one,
      one_pow, norm_natCast_cp_eq_rpow (p := P.d) (by omega : n ≠ 0), norm_mul, hθ_root_norm, hpi_norm,
      ← Real.rpow_neg hp_pos.le, neg_neg, ← Real.rpow_add hp_pos]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hH₀_pow_bound n e)
      (by positivity)) (Real.rpow_nonneg hp_pos.le _)).trans ?_
    rw [one_div ((P.d : ℝ) ^ (-(n.factorization P.d : ℝ))), ← Real.rpow_neg hp_pos.le, neg_neg,
      ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
    refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
    have hineq : (2 * n.factorization P.d + 2 : ℝ) ≤ (n : ℝ) :=
      mod_cast two_mul_factorization_add_two_le (five_le_d P) hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := mod_cast hn
    have hfrac : 1 / ((P.d : ℝ) - 1) ≤ (n : ℝ) / (2 * ((P.d : ℝ) - 1)) := by
      have h1 : 1 / ((P.d : ℝ) - 1) = 2 / (2 * ((P.d : ℝ) - 1)) := by field_simp [hPm1_pos.ne']
      rw [h1]; exact div_le_div_of_nonneg_right hn2 (by positivity)
    linarith
  -- Extract the exact per-row partner weights `l₀ : R → valRingCp P.d` with `l₀ (m r) = l₀ r`.
  let l₀_cp (r : R) : ℂ_[P.d] :=
    (ramPi P s)⁻¹ * ((coeff (Finsupp.single r 1 + Finsupp.single (m r) 1) U_π : valRingCp P.d) : ℂ_[P.d]) *
      (t r * t (m r)) / ((2 : ℂ_[P.d]) * θ_root)
  have hl₀_norm (r : R) : ‖l₀_cp r‖ ≤ 1 := by
    dsimp only [l₀_cp]
    have hnot_mult : ¬∃ e, Finsupp.single r 1 + Finsupp.single (m r) 1 = P.d • e := by
      rintro ⟨e, he⟩
      have hdeg := congrArg Finsupp.degree he
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single, map_nsmul, smul_eq_mul] at hdeg
      have := five_le_d P
      rcases Nat.eq_zero_or_pos e.degree with h0 | hpos
      · rw [h0, mul_zero] at hdeg; omega
      · have : P.d ≤ P.d * e.degree := Nat.le_mul_of_pos_right P.d hpos; omega
    have hU_le := hU_nonmult _ hnot_mult
    have htm_norm : ‖t r * t (m r)‖ = ‖θ_root‖ := by
      rw [norm_mul, ht r, ht (m r), hθ_root_norm, ← Real.rpow_add hp_pos]
      congr 1; field_simp [hPm1_pos.ne']; ring
    rw [norm_div, norm_mul, norm_mul, norm_inv, hramPi_norm, htm_norm, norm_mul (2 : ℂ_[P.d]), h2_norm, one_mul]
    have hθp : 0 < ‖θ_root‖ := norm_pos_iff.2 hθ_root_ne
    rw [div_le_one hθp]
    have hinv_mul : ((P.d : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (P.d : ℝ) ^ (-(1 / 2 : ℝ)) = 1 :=
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hp_pos _).ne'
    calc ((P.d : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * ‖((coeff (Finsupp.single r 1 + Finsupp.single (m r) 1) U_π :
            valRingCp P.d) : ℂ_[P.d])‖ * ‖θ_root‖
        ≤ ((P.d : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (P.d : ℝ) ^ (-(1 / 2 : ℝ)) * ‖θ_root‖ := by
            gcongr
      _ = ‖θ_root‖ := by rw [hinv_mul, one_mul]
  let l₀ (r : R) : valRingCp P.d := ⟨l₀_cp r, hl₀_norm r⟩
  have hl₀_symm (r : R) : l₀ (m r) = l₀ r := by
    apply Subtype.ext; dsimp only [l₀, l₀_cp]
    rw [hm_inv r, add_comm (Finsupp.single (m r) 1), mul_comm (t (m r))]
  -- Apply `exists_weighted_ramified_hessian_of_scaled_mul`!
  refine exists_weighted_ramified_hessian_of_scaled_mul (three_le_d P) g m (ramPi_sq P s) (norm_ramQ P s)
    (ramDiagWeight P.d) (ramDiagNorm P.d) (ramDiag_degree_eq_two_or_ge P.d (three_le_d P))
    (fun r ↦ by ext a; simp [ramDiagWeight, ramDiagNorm, sq])
    hθ hoff Y hY0 hYfrob hYeq G_sc l₀ hmul_G ?_
  intro e hchar
  -- Expand `coeff e G_sc = (ramPi P s)⁻¹ * (coeff e H₀ + ∑_{2 ≤ n ≤ e.degree} coeff n log * coeff e (H₀ ^ n))`.
  have hG_expand : coeff e G_sc = (ramPi P s)⁻¹ * coeff e H₀ +
      ∑ n ∈ Ico 2 (e.degree + 1),
        (ramPi P s)⁻¹ * (PowerSeries.coeff n (PowerSeries.log ℂ_[P.d]) * coeff e (H₀ ^ n)) := by
    have hhs_H : PowerSeries.HasSubst H₀ := .of_constantCoeff_zero hH₀_const
    dsimp only [G_sc]
    rw [coeff_smul, mvLogOf, PowerSeries.subst_def, coeff_subst hhs_H.const]
    have hprod (k : Unit →₀ ℕ) : k.prod (fun _ j ↦ H₀ ^ j) = H₀ ^ k () := by
      have hk : k = Finsupp.single () (k ()) := Finsupp.ext fun u ↦ by cases u; simp
      conv_lhs => rw [hk]; exact Finsupp.prod_single_index (pow_zero _)
    have hsum :
        (∑ᶠ k : Unit →₀ ℕ, coeff k (PowerSeries.log ℂ_[P.d]) • coeff e (k.prod fun _ j ↦ H₀ ^ j)) =
          ∑ n ∈ range (e.degree + 1), PowerSeries.coeff n (PowerSeries.log ℂ_[P.d]) * coeff e (H₀ ^ n) := by
      rw [finsum_eq_sum_of_support_subset _ (s := (range (e.degree + 1)).image (Finsupp.single ()))]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [hprod, Finsupp.single_eq_same, smul_eq_mul]; rfl
        · intro x _ y _ hxy; simpa using congrArg (fun f : Unit →₀ ℕ ↦ f ()) hxy
      · intro k hk; rw [Function.mem_support] at hk
        refine Finset.mem_image.2 ⟨k (), Finset.mem_range.2 ?_, Finsupp.ext fun u ↦ by cases u; simp⟩
        by_contra hge; push Not at hge; apply hk; rw [hprod]
        have hord : ((k () : ℕ) : ℕ∞) ≤ (H₀ ^ k ()).order := by
          grw [← le_order_pow_of_constantCoeff_eq_zero _ hH₀_const]
        have hlt : ((e.degree : ℕ) : ℕ∞) < (H₀ ^ k ()).order :=
          lt_of_lt_of_le (by exact_mod_cast (show e.degree < k () by omega)) hord
        rw [coeff_of_lt_order hlt, smul_zero]
    rw [hsum]
    rcases Nat.eq_zero_or_pos e.degree with he0 | hepos
    · have he_eq : e = 0 := (Finsupp.degree_eq_zero_iff e).1 he0
      subst he_eq; simp [PowerSeries.log, coeff_zero_eq_constantCoeff_apply, hH₀_const]
    · have hsplit : range (e.degree + 1) = insert 0 (insert 1 (Ico 2 (e.degree + 1))) := by
        ext n; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
      have hc0 : PowerSeries.coeff 0 (PowerSeries.log ℂ_[P.d]) = 0 := by simp [PowerSeries.log]
      have hc1 : PowerSeries.coeff 1 (PowerSeries.log ℂ_[P.d]) = 1 := by simp [PowerSeries.log]
      rw [hc0, zero_mul, zero_add, hc1, one_mul, pow_one, mul_add, Finset.mul_sum]
  have htail_le :
      ‖∑ n ∈ Ico 2 (e.degree + 1),
          (ramPi P s)⁻¹ * (PowerSeries.coeff n (PowerSeries.log ℂ_[P.d]) * coeff e (H₀ ^ n))‖ ≤
        ‖θ_root * (auxPrimePiRam P.d : ℂ_[P.d])‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n hn ↦
      hlog_tail_bound e n (Finset.mem_Ico.1 hn).1
  rw [hG_expand, add_sub_right_comm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ htail_le)
  by_cases he0 : e = 0
  · subst he0
    have hQ0 : coeff 0 (∑ r : R, (l₀ r : ℂ_[P.d]) • (X r * X (m r) : MvPowerSeries R ℂ_[P.d])) = 0 := by
      rw [map_sum]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [coeff_smul, X_mul_X_eq_monomial, coeff_monomial, ite_eq_right, mul_zero]
      intro h; have := congrArg Finsupp.degree h; simp at this
    rw [coeff_zero_eq_constantCoeff_apply, hH₀_const, mul_zero, hQ0, mul_zero, sub_zero, norm_zero]
    exact norm_nonneg _
  · rcases ramDiag_degree_eq_two_or_ge P.d (three_le_d P) e he0 hchar with hdeg2 | hdeg_hi
    · -- Degree `2`: split into partner pair vs non-partner pair!
      obtain ⟨r₁, r₂, rfl⟩ : ∃ r₁ r₂ : R, e = Finsupp.single r₁ 1 + Finsupp.single r₂ 1 := by
        obtain ⟨r₁, hr₁⟩ : ∃ r₁, e r₁ ≠ 0 := by by_contra! h; exact he0 (Finsupp.ext h)
        let e' := e - Finsupp.single r₁ 1
        have h1 : e = Finsupp.single r₁ 1 + e' := by
          ext r; by_cases hr : r = r₁
          · subst hr; simp [e']; omega
          · simp [e', hr]
        have he'deg : e'.degree = 1 := by
          have hd := congrArg Finsupp.degree h1
          rw [map_add, Finsupp.degree_single] at hd; omega
        obtain ⟨r₂, hr₂⟩ : ∃ r₂, e' r₂ ≠ 0 := by
          by_contra! h; have : e' = 0 := Finsupp.ext h; rw [this, map_zero] at he'deg; omega
        have he'eq : e' = Finsupp.single r₂ 1 := by
          have hle : e' r₂ ≤ e'.degree := by
            rw [Finsupp.degree_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.2 hr₂)
          have h2 : e' r₂ = 1 := by omega
          ext r; by_cases hr : r = r₂
          · subst hr; simp [h2]
          · rw [Finsupp.single_eq_of_ne hr]; by_contra hne
            have hpair : ({r₂, r} : Finset R) ⊆ e'.support := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact Finsupp.mem_support_iff.2 ‹_›
            have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ e' x) hpair (fun _ _ _ ↦ Nat.zero_le _)
            rw [Finset.sum_pair (Ne.symm hr)] at hsum
            have : e'.degree = ∑ x ∈ e'.support, e' x := Finsupp.degree_apply e'
            omega
        exact ⟨r₁, r₂, by rw [h1, he'eq]⟩
      have hH₀_e : coeff (Finsupp.single r₁ 1 + Finsupp.single r₂ 1) H₀ =
          (t r₁ * t r₂) * ((coeff (Finsupp.single r₁ 1 + Finsupp.single r₂ 1) U_π : valRingCp P.d) : ℂ_[P.d]) := by
        simp only [H₀, map_sub, coeff_rescale, coeff_one, ite_eq_right he0, sub_zero]
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_single_index (h := fun r e ↦ t r ^ e) (pow_zero _),
          Finsupp.prod_single_index (h := fun r e ↦ t r ^ e) (pow_zero _), pow_one, pow_one]
        rfl
      by_cases hpart : r₂ = m r₁
      · subst hpart
        have hQ_coeff : coeff (Finsupp.single r₁ 1 + Finsupp.single (m r₁) 1)
            (∑ r : R, (l₀ r : ℂ_[P.d]) • (X r * X (m r) : MvPowerSeries R ℂ_[P.d])) =
            (2 : ℂ_[P.d]) * (l₀ r₁ : ℂ_[P.d]) := by
          rw [map_sum]
          have hmem : ∀ r : R,
              coeff (Finsupp.single r₁ 1 + Finsupp.single (m r₁) 1)
                ((l₀ r : ℂ_[P.d]) • (X r * X (m r) : MvPowerSeries R ℂ_[P.d])) =
              if r = r₁ ∨ r = m r₁ then (l₀ r₁ : ℂ_[P.d]) else 0 := by
            intro r; rw [coeff_smul, X_mul_X_eq_monomial, coeff_monomial]
            by_cases h1 : r = r₁ ∨ r = m r₁
            · have heq : Finsupp.single r₁ 1 + Finsupp.single (m r₁) 1 =
                  Finsupp.single r 1 + Finsupp.single (m r) 1 := by
                rcases h1 with rfl | rfl
                · rfl
                · rw [hm_inv r₁, add_comm]
              rw [ite_eq_left heq, ite_eq_left h1, mul_one]
              rcases h1 with rfl | rfl
              · rfl
              · exact congrArg Subtype.val (hl₀_symm r₁)
            · have hne : Finsupp.single r₁ 1 + Finsupp.single (m r₁) 1 ≠
                  Finsupp.single r 1 + Finsupp.single (m r) 1 := by
                intro heq
                have hr := congrArg (fun f : R →₀ ℕ ↦ f r) heq.symm
                simp only [Finsupp.add_apply, Finsupp.single_apply] at hr
                push Not at h1
                rw [ite_eq_right (Ne.symm h1.1), ite_eq_right (Ne.symm h1.2)] at hr
                simp at hr
              rw [ite_eq_right hne, ite_eq_right h1, mul_zero]
          simp_rw [hmem]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          have hset : Finset.univ.filter (fun r : R ↦ r = r₁ ∨ r = m r₁) = {r₁, m r₁} := by
            ext r; simp
          rw [hset, Finset.sum_pair (hm_ne r₁).symm, two_mul]
        rw [hH₀_e, hQ_coeff]
        have hzero : (ramPi P s)⁻¹ * (t r₁ * t (m r₁) *
            ((coeff (Finsupp.single r₁ 1 + Finsupp.single (m r₁) 1) U_π : valRingCp P.d) : ℂ_[P.d])) -
            θ_root * (2 * (l₀ r₁ : ℂ_[P.d])) = 0 := by
          change _ - θ_root * (2 * l₀_cp r₁) = 0
          dsimp only [l₀_cp]
          field_simp [h2_ne, hθ_root_ne, hramPi_ne]
          ring
        rw [hzero, norm_zero]; exact norm_nonneg _
      · have hQ_zero : coeff (Finsupp.single r₁ 1 + Finsupp.single r₂ 1)
            (∑ r : R, (l₀ r : ℂ_[P.d]) • (X r * X (m r) : MvPowerSeries R ℂ_[P.d])) = 0 := by
          rw [map_sum]; refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [coeff_smul, X_mul_X_eq_monomial, coeff_monomial, ite_eq_right, mul_zero]
          intro heq
          have hr1 := congrArg (fun f : R →₀ ℕ ↦ f r₁) heq
          have hr2 := congrArg (fun f : R →₀ ℕ ↦ f r₂) heq
          simp only [Finsupp.add_apply, Finsupp.single_apply] at hr1 hr2
          by_cases h1 : r = r₁
          · subst h1
            have h2 : r₂ = m r := by
              by_contra hne
              by_cases h12 : r = r₂
              · subst h12; simp [hm_ne r] at hr1
              · simp [h12, Ne.symm hne] at hr2
            exact hpart h2
          · by_cases h2 : m r = r₁
            · have hr_eq : r = m r₁ := by rw [← h2, hm_inv]
              subst hr_eq
              have h3 : r₂ = m r₁ := by
                by_contra hne
                by_cases h12 : r₁ = r₂
                · subst h12; simp [hm_ne r₁, hm_inv r₁] at hr1
                · simp [Ne.symm hne, h12, hm_inv r₁] at hr2
              exact hpart h3
            · simp [h1, h2] at hr1
        rw [hH₀_e, hQ_zero, mul_zero, sub_zero, norm_mul, norm_mul, norm_inv, hramPi_norm,
          norm_mul, ht r₁, ht r₂, norm_mul, hθ_root_norm, hpi_norm]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdeg2_nonpartner r₁ r₂ hpart)
          (by positivity)) (by positivity)).trans ?_
        rw [← Real.rpow_neg hp_pos.le, neg_neg, ← Real.rpow_add hp_pos, ← Real.rpow_neg_one,
          ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
        refine le_of_eq (congrArg ((P.d : ℝ) ^ ·) ?_)
        field_simp [hPm1_pos.ne']; ring
    · -- Degree `≥ P.d + 1`: `Q_pair` vanishes, and `(ramPi)⁻¹ * coeff e H₀` is `≤ ‖θ_root * auxPrimePiRam‖`!
      have hQ_hi : coeff e (∑ r : R, (l₀ r : ℂ_[P.d]) • (X r * X (m r) : MvPowerSeries R ℂ_[P.d])) = 0 := by
        rw [map_sum]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [coeff_smul, X_mul_X_eq_monomial, coeff_monomial, ite_eq_right, mul_zero]
        intro h; have h1 := congrArg Finsupp.degree h
        rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at h1
        have := three_le_d P; omega
      have hH₀_e : coeff e H₀ = e.prod (fun r k ↦ t r ^ k) * ((coeff e U_π : valRingCp P.d) : ℂ_[P.d]) := by
        simp [H₀, coeff_rescale, coeff_one, he0]
      rw [hQ_hi, mul_zero, sub_zero, hH₀_e, norm_mul, norm_mul, norm_inv, hramPi_norm, hprod_t,
        norm_mul, hθ_root_norm, hpi_norm, ← Real.rpow_neg hp_pos.le, neg_neg, ← Real.rpow_add hp_pos]
      by_cases hmult : ∃ f, e = P.d • f
      · obtain ⟨f, hf⟩ := hmult
        have hf_deg : 2 ≤ f.degree := by
          have hd := congrArg Finsupp.degree hf
          rw [map_nsmul, smul_eq_mul] at hd
          have hlt : P.d * 1 < P.d * f.degree := by omega
          have := (Nat.mul_lt_mul_left P.d_prime.pos).1 hlt; omega
        have hdeg2p : 2 * P.d ≤ e.degree := by
          rw [hf, map_nsmul, smul_eq_mul]; exact (Nat.mul_le_mul_left P.d hf_deg).trans_eq' (mul_comm _ _)
        have hU_le1 : ‖((coeff e U_π : valRingCp P.d) : ℂ_[P.d])‖ ≤ 1 := (coeff e U_π).property
        refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.rpow_nonneg hp_pos.le _) hU_le1)
          (Real.rpow_nonneg hp_pos.le _)).trans ?_
        rw [← Real.rpow_add hp_pos]
        refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
        have hdegR : (2 * P.d : ℝ) ≤ (e.degree : ℝ) := mod_cast hdeg2p
        have h1 : -(1 / ((P.d : ℝ) - 1)) + -(1 / 2 : ℝ) =
            1 / 2 + -(2 * (P.d : ℝ)) / (2 * ((P.d : ℝ) - 1)) := by
          field_simp [hPm1_pos.ne']; ring
        rw [h1]
        have hdiv : -(e.degree : ℝ) / (2 * ((P.d : ℝ) - 1)) ≤ -(2 * (P.d : ℝ)) / (2 * ((P.d : ℝ) - 1)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hU_nonmult e hmult)
          (Real.rpow_nonneg hp_pos.le _)) (Real.rpow_nonneg hp_pos.le _)).trans ?_
        rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
        refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
        have hdegR : ((P.d : ℝ) + 1) ≤ (e.degree : ℝ) := mod_cast hdeg_hi
        have h1 : -(1 / ((P.d : ℝ) - 1)) + -(1 / 2 : ℝ) =
            1 / 2 + (-((P.d : ℝ) + 1) / (2 * ((P.d : ℝ) - 1)) + -(1 / 2 : ℝ)) := by
          field_simp [hPm1_pos.ne']; ring
        rw [h1]
        have hdiv : -(e.degree : ℝ) / (2 * ((P.d : ℝ) - 1)) ≤ -((P.d : ℝ) + 1) / (2 * ((P.d : ℝ) - 1)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith

private lemma coeff_frobeniusArtinSeries_mul_pow_eq_zero_of_degree_le_two
    {p : ℕ} [hp : Fact p.Prime] {R : Type} (hp3 : 3 ≤ p) (g : Equiv.Perm R) (r₁ r₂ : R)
    {d : R →₀ ℕ} (hd : d.degree ≤ 2) :
    coeff d (frobeniusArtinSeries (p := p) g r₁ * frobeniusArtinSeries (p := p) g r₂ ^ p) = 0 := by
  have hconst2 : constantCoeff (frobeniusArtinSeries (p := p) g r₂) = 0 := by
    have h0 := coeff_frobeniusArtinSeries_mul_eq_zero_of_degree_lt_two (p := p) g r₂ r₂ (d := 0) (by simp)
    rw [coeff_zero_eq_constantCoeff_apply, map_mul] at h0
    exact mul_self_eq_zero.1 h0
  have hord_pow : (p : ℕ∞) ≤ (frobeniusArtinSeries (p := p) g r₂ ^ p).order := by
    grw [← le_order_pow_of_constantCoeff_eq_zero _ hconst2]
  have hord_mul : (p : ℕ∞) ≤
      (frobeniusArtinSeries (p := p) g r₁ * frobeniusArtinSeries (p := p) g r₂ ^ p).order :=
    hord_pow.trans (le_add_self.trans le_order_mul)
  exact coeff_of_lt_order ((Nat.cast_lt.2 (by omega : d.degree < p)).trans_le hord_mul)

/-- **Per-row weighted ramified Hessian + degree-`(p + 1)` Frobenius theorem (`G_sc` form):**
generalizes `exists_weighted_ramified_hessian_of_scaled_mul` to allow BOTH degree-`2` partner terms
`∑ r, l₀ r • (X r * X (m r))` AND degree-`(p + 1)` Frobenius partner terms
`∑ r, d₀ r • (X r * X (g.symm (m r)) ^ p)`, discharging
`C (auxPrimePiRam p) ∣ Ξ - (∑ r, c_ram r • (2 • A_r A_{m r} - X_r X_{m r}) + ∑ r, d_ram r • (A_r * A_{g.symm (m r)} ^ p))`! -/
theorem exists_weighted_ramified_hessian_with_frob_of_scaled_mul
    {p : ℕ} [hp : Fact p.Prime] {R : Type} [Fintype R] [DecidableEq R] (hp3 : 3 ≤ p)
    (g m : Equiv.Perm R)
    {π₀ q₀ : ℂ_[p]} (hsq : π₀ ^ 2 = -q₀) (hq₀_norm : ‖q₀‖ = (p : ℝ)⁻¹)
    {Γ : Type} [Group Γ] [Fintype Γ]
    (w : R → Γ →* ℂ_[p]ˣ) (ν : Γ →* ℂ_[p]ˣ)
    (hdeg : ∀ d : R →₀ ℕ, d ≠ 0 → monomialCharacter w d = ν → d.degree = 2 ∨ p + 1 ≤ d.degree)
    (hpair : ∀ r : R, w r * w (m r) = ν)
    (hpair_frob : ∀ r : R, w r * w (g.symm (m r)) ^ p = ν)
    {θ : MvPowerSeries R ℂ_[p]} {t : R → ℂ_[p]} (hθ : constantCoeff θ = 1)
    (hoff : expSubst (mvLogOf (θ.rescale t) - characterProjection w ν (mvLogOf (θ.rescale t))) ∈
      (seriesToCp (p := p) (σ := R)).range)
    (Y : R → MvPowerSeries R (valRingCp p))
    (hY0 : ∀ r, constantCoeff (Y r) = 0)
    (hYfrob : ∀ r, C (auxPrimePiRam p) ∣ Y r - (X r + Y (g.symm r) ^ p))
    (hYeq : ∀ γ r, rescale (fun j ↦ (w j γ : ℂ_[p])) (seriesToCp (Y r)) =
      (w r γ : ℂ_[p]) • seriesToCp (Y r))
    (G_sc : MvPowerSeries R ℂ_[p]) (l₀ d₀ : R → valRingCp p)
    (hmul : q₀ • mvLogOf (θ.rescale t) - rescale (fun _ ↦ π₀) (mvLogOf (θ.rescale t)) =
      π₀ • G_sc.subst (fun r ↦ seriesToCp (Y r)))
    (hG_sc_bound : ∀ e : R →₀ ℕ, monomialCharacter w e = ν →
      ‖coeff e G_sc - ((p : ℂ_[p]) * auxPrimeCommonKappa p) *
          coeff e (∑ r : R, (l₀ r : ℂ_[p]) • (X r * X (m r) : MvPowerSeries R ℂ_[p]) +
            ∑ r : R, (d₀ r : ℂ_[p]) • (X r * X (g.symm (m r)) ^ p : MvPowerSeries R ℂ_[p]))‖ ≤
        ‖((p : ℂ_[p]) * auxPrimeCommonKappa p) * (auxPrimePiRam p : ℂ_[p])‖) :
    ∃ (W Ξ : MvPowerSeries R (valRingCp p)) (c_ram d_ram : R → valRingCp p),
      constantCoeff W = 1 ∧
      constantCoeff Ξ = 0 ∧
      θ.rescale t = seriesToCp W *
        expSubst (((auxPrimeClassScale p true : ℂ_[p]) * auxPrimeCommonKappa p) • seriesToCp Ξ) ∧
      C (auxPrimePiRam p) ∣ Ξ - (∑ r : R, c_ram r •
        (2 • (frobeniusArtinSeries g r * frobeniusArtinSeries g (m r)) - X r * X (m r)) +
        ∑ r : R, d_ram r •
          (frobeniusArtinSeries g r * frobeniusArtinSeries g (g.symm (m r)) ^ p)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hpi_norm : ‖(auxPrimePiRam p : ℂ_[p])‖ = (p : ℝ) ^ (-(1 / 2 : ℝ)) := norm_auxPrimePiRam p
  have hpi_lt_one : ‖(auxPrimePiRam p : ℂ_[p])‖ < 1 := by
    rw [hpi_norm]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
  have hπ₀_norm : ‖π₀‖ = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : ‖π₀‖ ^ 2 = (p : ℝ)⁻¹ := by rw [← norm_pow, hsq, norm_neg, hq₀_norm]
    have h2 : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (p : ℝ)⁻¹ := by
      rw [← Real.rpow_mul_natCast hp_pos.le]; norm_num; exact Real.rpow_neg_one _
    exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _) two_ne_zero).1 (h1.trans h2.symm)
  have hq₀_ne : q₀ ≠ 0 := norm_pos_iff.1 (hq₀_norm.symm ▸ inv_pos.2 hp_pos)
  set Θ : MvPowerSeries R ℂ_[p] := θ.rescale t
  have hΘ1 : constantCoeff Θ = 1 := (constantCoeff_rescale_mv t θ).trans hθ
  set gL : MvPowerSeries R ℂ_[p] := mvLogOf Θ
  have hgL0 : constantCoeff gL = 0 := constantCoeff_mvLogOf hΘ1
  set B : MvPowerSeries R ℂ_[p] := characterProjection w ν gL
  have hB0 : constantCoeff B = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_characterProjection,
      coeff_zero_eq_constantCoeff_apply, hgL0]; simp
  set κ_ram : ℂ_[p] := (auxPrimeClassScale p true : ℂ_[p]) * auxPrimeCommonKappa p
  set θ_root : ℂ_[p] := (p : ℂ_[p]) * auxPrimeCommonKappa p
  have hθ_root_norm : ‖θ_root‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
    simpa [θ_root, mul_comm] using norm_auxPrimeCommonKappa_mul_p p
  have hκ_ram_norm : ‖κ_ram‖ = (p : ℝ) ^ (1 / 2 - 1 / ((p : ℝ) - 1)) := by
    have hmul_k := norm_auxPrimeClassScale_mul_kappa_mul_localMod p true
    rw [norm_mul] at hmul_k
    have hpi : ‖(auxPrimeLocalMod p true : ℂ_[p])‖ = (p : ℝ) ^ (-(1 / 2 : ℝ)) := norm_auxPrimePiRam p
    change ‖κ_ram‖ * ‖(auxPrimeLocalMod p true : ℂ_[p])‖ = _ at hmul_k
    rw [hpi] at hmul_k
    have hpi_pos : (0 : ℝ) < (p : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hp_pos _
    have hdiv : ‖κ_ram‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ) / (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      eq_div_of_mul_eq hpi_pos.ne' hmul_k
    rw [hdiv, ← Real.rpow_sub hp_pos]; congr 1; ring
  have hκ_ram_ne : κ_ram ≠ 0 := norm_pos_iff.1 (hκ_ram_norm.symm ▸ Real.rpow_pos_of_pos hp_pos _)
  have hθ_root_ne : θ_root ≠ 0 := norm_pos_iff.1 (hθ_root_norm.symm ▸ Real.rpow_pos_of_pos hp_pos _)
  obtain ⟨W, hW⟩ := hoff
  have hW1 : constantCoeff W = 1 := by
    apply Subtype.ext; change constantCoeff (seriesToCp W) = 1; rw [hW]
    have hsub0 : constantCoeff (gL - B) = 0 := by rw [map_sub, hgL0, hB0, sub_zero]
    rw [expSubst, constantCoeff_subst_of_constantCoeff_eq_zero _ hsub0]; simp
  have hYs : HasSubst (fun r ↦ seriesToCp (Y r)) :=
    hasSubst_of_constantCoeff_zero fun r ↦ congrArg Subtype.val (hY0 r)
  have hYsO : HasSubst Y := hasSubst_of_constantCoeff_zero hY0
  have hproj_mul :
      q₀ • B - rescale (fun _ ↦ π₀) B =
        π₀ • (characterProjection w ν G_sc).subst (fun r ↦ seriesToCp (Y r)) := by
    have h1 := congrArg (characterProjection w ν) hmul
    have hlhs : characterProjection w ν (q₀ • gL - rescale (fun _ ↦ π₀) gL) =
        q₀ • B - rescale (fun _ ↦ π₀) B := by
      ext d; simp only [B, map_sub, coeff_characterProjection, coeff_smul, coeff_rescale]
      split_ifs <;> ring
    have hrhs : characterProjection w ν (π₀ • G_sc.subst (fun r ↦ seriesToCp (Y r))) =
        π₀ • (characterProjection w ν G_sc).subst (fun r ↦ seriesToCp (Y r)) := by
      have hsmul : ∀ Q : MvPowerSeries R ℂ_[p],
          characterProjection w ν (π₀ • Q) = π₀ • characterProjection w ν Q := fun Q ↦ by
        ext d; simp only [coeff_characterProjection, coeff_smul]; split_ifs <;> simp
      rw [hsmul, characterProjection_subst_eq w ν hYs hYeq]
    rw [← hlhs, ← hrhs]; exact h1
  set Q_lead : MvPowerSeries R ℂ_[p] :=
    ∑ r : R, (l₀ r : ℂ_[p]) • (X r * X (m r) : MvPowerSeries R ℂ_[p]) +
    ∑ r : R, (d₀ r : ℂ_[p]) • (X r * X (g.symm (m r)) ^ p : MvPowerSeries R ℂ_[p])
  set G_res : MvPowerSeries R ℂ_[p] := characterProjection w ν G_sc - θ_root • Q_lead
  have h_G_res_bound : ∀ e : R →₀ ℕ, ‖coeff e G_res‖ ≤ ‖θ_root * (auxPrimePiRam p : ℂ_[p])‖ := by
    intro e
    have hQ_char : monomialCharacter w e ≠ ν → coeff e Q_lead = 0 := by
      intro hne; dsimp only [Q_lead]; rw [map_add, map_sum, map_sum]
      have hs1 : ∑ r : R, coeff e ((l₀ r : ℂ_[p]) • (X r * X (m r) : MvPowerSeries R ℂ_[p])) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [coeff_smul, X_mul_X_eq_monomial, coeff_monomial, ite_eq_right, mul_zero]
        intro heq; subst heq; apply hne; ext γ
        have hp_r := congrArg (fun χ : Γ →* ℂ_[p]ˣ ↦ χ γ) (hpair r)
        have hm_eq : monomialCharacter w (Finsupp.single r 1 + Finsupp.single (m r) 1) γ =
            w r γ * w (m r) γ := by
          simp [monomialCharacter, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        exact congrArg Units.val (hm_eq.trans hp_r)
      have hs2 : ∑ r : R, coeff e ((d₀ r : ℂ_[p]) • (X r * X (g.symm (m r)) ^ p : MvPowerSeries R ℂ_[p])) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hmon : (X r * X (g.symm (m r)) ^ p : MvPowerSeries R ℂ_[p]) =
            monomial (Finsupp.single r 1 + Finsupp.single (g.symm (m r)) p) 1 := by
          rw [X, X, monomial_pow, one_pow, monomial_mul_monomial, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [coeff_smul, hmon, coeff_monomial, ite_eq_right, mul_zero]
        intro heq; subst heq; apply hne; ext γ
        have hp_r := congrArg (fun χ : Γ →* ℂ_[p]ˣ ↦ χ γ) (hpair_frob r)
        have hm_eq : monomialCharacter w (Finsupp.single r 1 + Finsupp.single (g.symm (m r)) p) γ =
            w r γ * w (g.symm (m r)) γ ^ p := by
          simp [monomialCharacter, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        exact congrArg Units.val (hm_eq.trans hp_r)
      rw [hs1, hs2, add_zero]
    dsimp only [G_res]
    rw [map_sub, coeff_characterProjection, coeff_smul]
    by_cases hchar : monomialCharacter w e = ν
    · rw [ite_eq_left hchar]; exact hG_sc_bound e hchar
    · rw [ite_eq_right hchar, hQ_char hchar, mul_zero, sub_zero, norm_zero]; exact norm_nonneg _
  have hθpi_ne : θ_root * (auxPrimePiRam p : ℂ_[p]) ≠ 0 :=
    mul_ne_zero hθ_root_ne (norm_pos_iff.1 (hpi_norm.symm ▸ Real.rpow_pos_of_pos hp_pos _))
  obtain ⟨E_G, hE_G⟩ :
      ((θ_root * (auxPrimePiRam p : ℂ_[p]))⁻¹ • G_res) ∈ (seriesToCp (p := p) (σ := R)).range := by
    rw [mem_range_seriesToCp_iff]
    intro e; rw [coeff_smul, norm_mul, norm_inv]
    exact (inv_mul_le_iff₀ (norm_pos_iff.2 hθpi_ne)).2 (by simpa using h_G_res_bound e)
  set Q_Y : MvPowerSeries R (valRingCp p) :=
    ∑ r : R, l₀ r • (Y r * Y (m r)) + ∑ r : R, d₀ r • (Y r * Y (g.symm (m r)) ^ p)
  have hG_subst_eq :
      (characterProjection w ν G_sc).subst (fun r ↦ seriesToCp (Y r)) =
        θ_root • seriesToCp Q_Y +
          (θ_root * (auxPrimePiRam p : ℂ_[p])) • seriesToCp (E_G.subst Y) := by
    have h_split : characterProjection w ν G_sc =
        θ_root • Q_lead + (θ_root * (auxPrimePiRam p : ℂ_[p])) • seriesToCp E_G := by
      rw [hE_G, smul_smul, mul_inv_cancel₀ hθpi_ne, one_smul]; dsimp [G_res]; abel
    have hQ_subst : Q_lead.subst (fun r ↦ seriesToCp (Y r)) = seriesToCp Q_Y := by
      dsimp only [Q_lead, Q_Y]
      rw [← coe_substAlgHom hYs, map_add, map_sum, map_sum, map_add, map_sum, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [coe_substAlgHom hYs, subst_smul hYs, ← coe_substAlgHom hYs, map_mul, coe_substAlgHom hYs,
          subst_X hYs, subst_X hYs, seriesToCp_smul, map_mul]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [coe_substAlgHom hYs, subst_smul hYs, ← coe_substAlgHom hYs, map_mul, map_pow,
          coe_substAlgHom hYs, subst_X hYs, subst_X hYs, seriesToCp_smul, map_mul, map_pow]
    rw [h_split, ← coe_substAlgHom hYs, map_add, coe_substAlgHom hYs, subst_smul hYs,
      subst_smul hYs, hQ_subst, ← map_subst hYsO]
  set X₀ : MvPowerSeries R ℂ_[p] := κ_ram⁻¹ • B
  set u₀ : ℂ_[p] := (π₀ * θ_root) / (q₀ * κ_ram)
  have hu₀_norm : ‖u₀‖ = 1 := by
    change ‖(π₀ * θ_root) / (q₀ * κ_ram)‖ = 1
    rw [norm_div, norm_mul, hπ₀_norm, hθ_root_norm, norm_mul, hq₀_norm, hκ_ram_norm,
      ← Real.rpow_add hp_pos, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]
    have hexp : -(1 / 2 : ℝ) + -(1 / ((p : ℝ) - 1)) = -1 + (1 / 2 - 1 / ((p : ℝ) - 1)) := by ring
    rw [hexp, div_self (Real.rpow_pos_of_pos hp_pos _).ne']
  let u₀' : valRingCp p := ⟨u₀, hu₀_norm.le⟩
  set l_eff : R → valRingCp p := fun r ↦ u₀' * l₀ r
  set d_ram : R → valRingCp p := fun r ↦ u₀' * d₀ r
  set Q_Y_eff : MvPowerSeries R (valRingCp p) :=
    ∑ r : R, l_eff r • (Y r * Y (m r)) + ∑ r : R, d_ram r • (Y r * Y (g.symm (m r)) ^ p)
  set Q_A_eff : MvPowerSeries R (valRingCp p) :=
    ∑ r : R, l_eff r • (frobeniusArtinSeries (p := p) g r * frobeniusArtinSeries (p := p) g (m r)) +
    ∑ r : R, d_ram r • (frobeniusArtinSeries (p := p) g r * frobeniusArtinSeries (p := p) g (g.symm (m r)) ^ p)
  have hX₀_frob : ∀ d : R →₀ ℕ,
      ‖(1 - π₀ ^ d.degree / q₀) * coeff d X₀ - ((coeff d Q_Y_eff : valRingCp p) : ℂ_[p])‖ ≤
        ‖(auxPrimePiRam p : ℂ_[p])‖ := by
    intro d
    have hcoeff := congrArg (coeff d) (hproj_mul.trans (congrArg (π₀ • ·) hG_subst_eq))
    have hdeg_prod : d.prod (fun _ k ↦ π₀ ^ k) = π₀ ^ d.degree := by
      rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
    simp only [map_sub, map_add, coeff_smul, coeff_rescale, hdeg_prod] at hcoeff
    have hB_eq : coeff d B = κ_ram * coeff d X₀ := by simp [X₀, mul_inv_cancel_left₀ hκ_ram_ne]
    rw [hB_eq] at hcoeff
    have hdiff :
        (1 - π₀ ^ d.degree / q₀) * coeff d X₀ - ((coeff d Q_Y_eff : valRingCp p) : ℂ_[p]) =
          u₀ * (auxPrimePiRam p : ℂ_[p]) * ((coeff d (E_G.subst Y) : valRingCp p) : ℂ_[p]) := by
      have hl_coe : ((coeff d Q_Y_eff : valRingCp p) : ℂ_[p]) = u₀ * coeff d (seriesToCp Q_Y) := by
        rw [show Q_Y_eff = u₀' • Q_Y by
          dsimp only [Q_Y_eff, Q_Y, l_eff, d_ram]
          rw [smul_add, Finset.smul_sum, Finset.smul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by rw [smul_smul]]
        rw [coeff_smul]; rfl
      rw [hl_coe]
      change _ = u₀ * (auxPrimePiRam p : ℂ_[p]) * coeff d (seriesToCp (E_G.subst Y))
      dsimp only [u₀]
      field_simp [hq₀_ne, hκ_ram_ne]
      linear_combination hcoeff
    rw [hdiff, norm_mul, norm_mul, hu₀_norm, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (coeff d (E_G.subst Y)).property
  have hY_A : ∀ r : R, C (auxPrimePiRam p) ∣ Y r - frobeniusArtinSeries (p := p) g r :=
    C_dvd_sub_frobeniusArtinSeries (auxPrimePiRam_dvd p) g Y hY0 hYfrob
  have hsum_YA : C (auxPrimePiRam p) ∣ Q_Y_eff - Q_A_eff := by
    dsimp only [Q_Y_eff, Q_A_eff]
    rw [add_sub_add_comm]
    refine dvd_add ?_ ?_
    · rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun r _ ↦ ?_
      rw [← smul_sub, smul_eq_C_mul]
      refine dvd_mul_of_dvd_right ?_ _
      have hsplit : Y r * Y (m r) - frobeniusArtinSeries (p := p) g r * frobeniusArtinSeries (p := p) g (m r) =
          (Y r - frobeniusArtinSeries (p := p) g r) * Y (m r) +
            frobeniusArtinSeries (p := p) g r * (Y (m r) - frobeniusArtinSeries (p := p) g (m r)) := by ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left (hY_A r) _) (dvd_mul_of_dvd_right (hY_A (m r)) _)
    · rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun r _ ↦ ?_
      rw [← smul_sub, smul_eq_C_mul]
      refine dvd_mul_of_dvd_right ?_ _
      have hpow_dvd : C (auxPrimePiRam p) ∣ Y (g.symm (m r)) ^ p -
          frobeniusArtinSeries (p := p) g (g.symm (m r)) ^ p :=
        (hY_A (g.symm (m r))).trans (sub_dvd_pow_sub_pow _ _ p)
      have hsplit : Y r * Y (g.symm (m r)) ^ p -
            frobeniusArtinSeries (p := p) g r * frobeniusArtinSeries (p := p) g (g.symm (m r)) ^ p =
          (Y r - frobeniusArtinSeries (p := p) g r) * Y (g.symm (m r)) ^ p +
            frobeniusArtinSeries (p := p) g r *
              (Y (g.symm (m r)) ^ p - frobeniusArtinSeries (p := p) g (g.symm (m r)) ^ p) := by ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left (hY_A r) _) (dvd_mul_of_dvd_right hpow_dvd _)
  have hcop2 : p.Coprime 2 := (Nat.coprime_primes hp.out Nat.prime_two).2 (by omega)
  have h2_unit : IsUnit ((2 : ℕ) : valRingCp p) :=
    isUnit_integer_iff_norm_eq_one.2 (hcop2.norm_natCast_eq_one ℂ_[p])
  obtain ⟨half, hhalf⟩ : ∃ half : valRingCp p, 2 * half = 1 := h2_unit.exists_right_inv
  set c_ram : R → valRingCp p := fun r ↦ half * l_eff r
  set H_target : MvPowerSeries R (valRingCp p) :=
    ∑ r : R, c_ram r •
      (2 • (frobeniusArtinSeries (p := p) g r * frobeniusArtinSeries (p := p) g (m r)) - X r * X (m r)) +
    ∑ r : R, d_ram r •
      (frobeniusArtinSeries (p := p) g r * frobeniusArtinSeries (p := p) g (g.symm (m r)) ^ p)
  have hX₀_target : ∀ d : R →₀ ℕ,
      ‖coeff d X₀ - ((coeff d H_target : valRingCp p) : ℂ_[p])‖ ≤ ‖(auxPrimePiRam p : ℂ_[p])‖ := by
    intro d
    have hYA_d :
        ‖((coeff d Q_Y_eff : valRingCp p) : ℂ_[p]) - ((coeff d Q_A_eff : valRingCp p) : ℂ_[p])‖ ≤
          ‖(auxPrimePiRam p : ℂ_[p])‖ := by
      have hdvd := C_dvd_iff_forall_dvd_coeff.1 hsum_YA d
      rw [map_sub] at hdvd
      exact (valRingCp.dvd_iff_norm_le _ _).1 hdvd
    have hX₀_A :
        ‖(1 - π₀ ^ d.degree / q₀) * coeff d X₀ - ((coeff d Q_A_eff : valRingCp p) : ℂ_[p])‖ ≤
          ‖(auxPrimePiRam p : ℂ_[p])‖ := by
      have htri : (1 - π₀ ^ d.degree / q₀) * coeff d X₀ - ((coeff d Q_A_eff : valRingCp p) : ℂ_[p]) =
          ((1 - π₀ ^ d.degree / q₀) * coeff d X₀ - ((coeff d Q_Y_eff : valRingCp p) : ℂ_[p])) +
          (((coeff d Q_Y_eff : valRingCp p) : ℂ_[p]) - ((coeff d Q_A_eff : valRingCp p) : ℂ_[p])) := by ring
      rw [htri]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hX₀_frob d) hYA_d)
    by_cases hlt2 : d.degree < 2
    · have hX₀_zero : coeff d X₀ = 0 := by
        rw [coeff_smul, coeff_characterProjection]
        by_cases hd0 : d = 0
        · subst hd0; simp [coeff_zero_eq_constantCoeff_apply, hgL0]
        · have hnot : monomialCharacter w d ≠ ν := fun hchar ↦ by
            rcases hdeg d hd0 hchar with h2 | hhi <;> omega
          simp [hnot]
      have hH_zero : coeff d H_target = 0 := by
        dsimp only [H_target]; rw [map_add, map_sum, map_sum]
        have hs1 : ∑ r : R, coeff d (c_ram r • (2 • (frobeniusArtinSeries (p := p) g r *
            frobeniusArtinSeries (p := p) g (m r)) - X r * X (m r))) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by
            rw [coeff_smul, map_sub, map_nsmul,
              coeff_frobeniusArtinSeries_mul_eq_zero_of_degree_lt_two (p := p) g r (m r) hlt2,
              coeff_X_mul_X_eq_zero_of_degree_ne_two (p := p) r (m r) (by omega)]; simp
        have hs2 : ∑ r : R, coeff d (d_ram r • (frobeniusArtinSeries (p := p) g r *
            frobeniusArtinSeries (p := p) g (g.symm (m r)) ^ p)) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by
            rw [coeff_smul, coeff_frobeniusArtinSeries_mul_pow_eq_zero_of_degree_le_two hp3 g r _ (by omega),
              mul_zero]
        rw [hs1, hs2, add_zero]
      rw [hX₀_zero, hH_zero, ZeroMemClass.coe_zero, sub_zero, norm_zero]; exact norm_nonneg _
    · push Not at hlt2
      rcases eq_or_lt_of_le hlt2 with hdeg2 | hdeg3
      · have hdeg2' : d.degree = 2 := hdeg2.symm
        have hfac2 : 1 - π₀ ^ d.degree / q₀ = 2 := by
          rw [hdeg2', hsq, neg_div, div_self hq₀_ne, sub_neg_eq_add, one_add_one_eq_two]
        rw [hfac2] at hX₀_A
        have hH_deg2 : coeff d H_target = half * coeff d Q_A_eff := by
          dsimp only [H_target, Q_A_eff, c_ram]
          rw [map_add, map_add, map_sum, map_sum, map_sum]
          have hs2 : ∑ r : R, coeff d (d_ram r • (frobeniusArtinSeries (p := p) g r *
              frobeniusArtinSeries (p := p) g (g.symm (m r)) ^ p)) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by
              rw [coeff_smul, coeff_frobeniusArtinSeries_mul_pow_eq_zero_of_degree_le_two hp3 g r _ hdeg2'.le,
                mul_zero]
          rw [hs2, add_zero, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [coeff_smul, coeff_smul, map_sub, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
            coeff_frobeniusArtinSeries_mul_eq_X_mul_of_degree_eq_two (p := p) g r (m r) hdeg2']
          ring
        rw [hH_deg2]
        have h_half_coe : (2 : ℂ_[p]) * (half : ℂ_[p]) = 1 := by
          have h1 := congrArg (valRingCp p).subtype hhalf
          rw [map_mul, map_ofNat, map_one] at h1; exact h1
        have heq : coeff d X₀ - ((half * coeff d Q_A_eff : valRingCp p) : ℂ_[p]) =
            (half : ℂ_[p]) * (2 * coeff d X₀ - ((coeff d Q_A_eff : valRingCp p) : ℂ_[p])) := by
          push_cast; linear_combination -(coeff d X₀) * h_half_coe
        rw [heq, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) half.property).trans hX₀_A
      · have hH_deg3 : coeff d H_target = coeff d Q_A_eff := by
          dsimp only [H_target, Q_A_eff, c_ram]
          rw [map_add, map_add]; congr 1
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [coeff_smul, coeff_smul, map_sub, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
            coeff_X_mul_X_eq_zero_of_degree_ne_two (p := p) r (m r) (by omega), sub_zero]
          linear_combination (l_eff r * coeff d (frobeniusArtinSeries (p := p) g r *
            frobeniusArtinSeries (p := p) g (m r))) * hhalf
        rw [hH_deg3]
        have h_pow_le : ‖π₀ ^ d.degree / q₀‖ ≤ ‖(auxPrimePiRam p : ℂ_[p])‖ := by
          have hk : d.degree = (d.degree - 2) + 2 := by omega
          have hpow_eq : π₀ ^ d.degree / q₀ = -(π₀ ^ (d.degree - 2)) := by
            conv_lhs => rw [hk, pow_add, hsq]; field_simp [hq₀_ne]
          rw [hpow_eq, norm_neg, norm_pow, hπ₀_norm, hpi_norm, ← Real.rpow_mul_natCast hp_pos.le]
          refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
          have h1 : (1 : ℝ) ≤ (d.degree - 2 : ℕ) := by exact_mod_cast (show 1 ≤ d.degree - 2 by omega)
          nlinarith
        exact norm_sub_le_of_one_sub_mul_sub_le hpi_lt_one h_pow_le (coeff d Q_A_eff).property hX₀_A
  have hX₀_int : ∀ d : R →₀ ℕ, ‖coeff d X₀‖ ≤ 1 := fun d ↦ by
    have htri : ‖coeff d X₀‖ ≤ max ‖coeff d X₀ - ((coeff d H_target : valRingCp p) : ℂ_[p])‖
        ‖((coeff d H_target : valRingCp p) : ℂ_[p])‖ := by
      simpa using IsUltrametricDist.norm_add_le_max
        (coeff d X₀ - ((coeff d H_target : valRingCp p) : ℂ_[p]))
        ((coeff d H_target : valRingCp p) : ℂ_[p])
    exact htri.trans (max_le ((hX₀_target d).trans hpi_lt_one.le) (coeff d H_target).property)
  obtain ⟨Ξ, hΞ⟩ := mem_range_seriesToCp_iff.2 hX₀_int
  have hΞ0 : constantCoeff Ξ = 0 := by
    apply Subtype.ext; change constantCoeff (seriesToCp Ξ) = 0
    rw [hΞ, constantCoeff_smul, hB0, smul_zero]
  have hfac : Θ = seriesToCp W * expSubst (κ_ram • seriesToCp Ξ) := by
    have hsub0 : constantCoeff (gL - B) = 0 := by rw [map_sub, hgL0, hB0, sub_zero]
    have hκΞ : κ_ram • seriesToCp Ξ = B := by rw [hΞ, smul_smul, mul_inv_cancel₀ hκ_ram_ne, one_smul]
    rw [hW, hκΞ, ← expSubst_add _ hsub0 hB0, sub_add_cancel, expSubst_mvLogOf hΘ1]
  have hdvd_H : C (auxPrimePiRam p) ∣ Ξ - H_target := by
    rw [C_dvd_iff_forall_dvd_coeff]
    intro d; rw [valRingCp.dvd_iff_norm_le]
    have hcoe : ((coeff d (Ξ - H_target) : valRingCp p) : ℂ_[p]) =
        coeff d X₀ - ((coeff d H_target : valRingCp p) : ℂ_[p]) := by
      rw [map_sub, AddSubgroupClass.coe_sub]; congr 1
      change coeff d (seriesToCp Ξ) = coeff d X₀; rw [hΞ]
    rw [hcoe]; exact hX₀_target d
  exact ⟨W, Ξ, c_ram, d_ram, hW1, hΞ0, hfac, hdvd_H⟩

/-- **ZERO-`hpderiv` general-`k` ramified-block theorem from full similitude torus `Γ` + low-degree
and cubical degree-`(P.d + 1)` bounds on `U_π`:**
replaces `hpderiv` with ONLY:
1. `hlow` (`1 ≤ d.degree < P.d ⇒ ‖coeff d U_π‖ ≤ P.d ^ (-1/2)`),
2. `hdeg2_nonpartner` (degree-2 character-`ν` non-partner coefficients `≤ P.d⁻¹`, vacuous for `Γ_ram`!),
3. `hdeg_p1` (degree-`(P.d + 1)` character-`ν` coefficients outside `single r 1 + P.d • single (g.symm (m r)) 1`
   have norm `≤ P.d ^ (-1/2)` — proved directly from cubical additivity!),
while ALL `d.degree ≥ 2 * P.d` terms are discharged automatically from `‖coeff d U_π‖ ≤ 1`! -/
theorem exists_ramified_block_of_similitude_and_cubical
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    {R : Type} [Fintype R] [DecidableEq R]
    (g m : Equiv.Perm R) (hm_inv : ∀ r, m (m r) = r) (hm_ne : ∀ r, m r ≠ r)
    {Γ : Type} [Group Γ] [Fintype Γ]
    (w : R → Γ →* ℂ_[P.d]ˣ) (ν : Γ →* ℂ_[P.d]ˣ)
    (hdeg : ∀ d : R →₀ ℕ, d ≠ 0 → monomialCharacter w d = ν →
      d.degree = 2 ∨ d.degree = P.d + 1 ∨ 2 * P.d ≤ d.degree)
    (hpair : ∀ r : R, w r * w (m r) = ν)
    (hpair_frob : ∀ r : R, w r * w (g.symm (m r)) ^ P.d = ν)
    {t : R → ℂ_[P.d]} (ht : ∀ r, ‖t r‖ = (P.d : ℝ) ^ (-(1 / (2 * ((P.d : ℝ) - 1)))))
    {θ : MvPowerSeries R ℂ_[P.d]} (hθ : constantCoeff θ = 1)
    (hoff : expSubst (mvLogOf (θ.rescale t) - characterProjection w ν (mvLogOf (θ.rescale t))) ∈
      (seriesToCp (p := P.d) (σ := R)).range)
    (Y : R → MvPowerSeries R (valRingCp P.d))
    (hY0 : ∀ r, constantCoeff (Y r) = 0)
    (hYfrob : ∀ r, C (auxPrimePiRam P.d) ∣ Y r - (X r + Y (g.symm r) ^ P.d))
    (hYeq : ∀ γ r, rescale (fun j ↦ (w j γ : ℂ_[P.d])) (seriesToCp (Y r)) =
      (w r γ : ℂ_[P.d]) • seriesToCp (Y r))
    (U_π : MvPowerSeries R (valRingCp P.d))
    (hU1 : constantCoeff U_π = 1)
    (hmul : ramQ P s • mvLogOf (θ.rescale t) - rescale (fun _ ↦ ramPi P s) (mvLogOf (θ.rescale t)) =
      mvLogOf ((seriesToCp U_π).subst (fun r ↦ t r • seriesToCp (Y r))))
    (hlow : ∀ d : R →₀ ℕ, 1 ≤ d.degree → d.degree < P.d →
      ‖((coeff d U_π : valRingCp P.d) : ℂ_[P.d])‖ ≤ (P.d : ℝ) ^ (-(1 / 2 : ℝ)))
    (hdeg2_nonpartner : ∀ r₁ r₂ : R, r₂ ≠ m r₁ →
      monomialCharacter w (Finsupp.single r₁ 1 + Finsupp.single r₂ 1) = ν →
      ‖((coeff (Finsupp.single r₁ 1 + Finsupp.single r₂ 1) U_π : valRingCp P.d) : ℂ_[P.d])‖ ≤ (P.d : ℝ)⁻¹)
    (hdeg_p1 : ∀ d : R →₀ ℕ, d.degree = P.d + 1 → monomialCharacter w d = ν →
      (∀ r : R, d ≠ Finsupp.single r 1 + Finsupp.single (g.symm (m r)) P.d) →
      ‖((coeff d U_π : valRingCp P.d) : ℂ_[P.d])‖ ≤ (P.d : ℝ) ^ (-(1 / 2 : ℝ))) :
    ∃ (W Ξ : MvPowerSeries R (valRingCp P.d)) (c_ram d_ram : R → valRingCp P.d),
      constantCoeff W = 1 ∧
      constantCoeff Ξ = 0 ∧
      θ.rescale t = seriesToCp W *
        expSubst (((auxPrimeClassScale P.d true : ℂ_[P.d]) * auxPrimeCommonKappa P.d) • seriesToCp Ξ) ∧
      C (auxPrimePiRam P.d) ∣ Ξ - (∑ r : R, c_ram r •
        (2 • (frobeniusArtinSeries g r * frobeniusArtinSeries g (m r)) - X r * X (m r)) +
        ∑ r : R, d_ram r •
          (frobeniusArtinSeries g r * frobeniusArtinSeries g (g.symm (m r)) ^ P.d)) := by
  have hp_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
  have hp1 : (1 : ℝ) < P.d := mod_cast P.d_prime.one_lt
  have hPm1_pos : (0 : ℝ) < (P.d : ℝ) - 1 := sub_pos.2 hp1
  have hpi_norm : ‖(auxPrimePiRam P.d : ℂ_[P.d])‖ = (P.d : ℝ) ^ (-(1 / 2 : ℝ)) := norm_auxPrimePiRam P.d
  have hramPi_norm : ‖ramPi P s‖ = (P.d : ℝ) ^ (-(1 / 2 : ℝ)) := norm_ramPi P s
  have hramPi_ne : ramPi P s ≠ 0 := norm_pos_iff.1 (hramPi_norm.symm ▸ Real.rpow_pos_of_pos hp_pos _)
  set θ_root : ℂ_[P.d] := (P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d
  have hθ_root_norm : ‖θ_root‖ = (P.d : ℝ) ^ (-(1 / ((P.d : ℝ) - 1))) := by
    simpa [θ_root, mul_comm] using norm_auxPrimeCommonKappa_mul_p P.d
  have hθ_root_ne : θ_root ≠ 0 := norm_pos_iff.1 (hθ_root_norm.symm ▸ Real.rpow_pos_of_pos hp_pos _)
  have h2_norm : ‖(2 : ℂ_[P.d])‖ = 1 :=
    ((Nat.coprime_primes P.d_prime Nat.prime_two).2 (by have := three_le_d P; omega)).norm_natCast_eq_one ℂ_[P.d]
  have h2_ne : (2 : ℂ_[P.d]) ≠ 0 := norm_pos_iff.1 (by rw [h2_norm]; norm_num)
  have hprod_t (d : R →₀ ℕ) : ‖d.prod (fun r e ↦ t r ^ e)‖ =
      (P.d : ℝ) ^ (-(d.degree : ℝ) / (2 * ((P.d : ℝ) - 1))) := by
    rw [Finsupp.prod, norm_prod]
    simp_rw [norm_pow, ht, ← Real.rpow_mul_natCast hp_pos.le]
    rw [← Real.rpow_sum_of_pos hp_pos, Finsupp.degree_apply]
    congr 1; rw [← Finset.mul_sum]; push_cast; ring
  set H₀ : MvPowerSeries R ℂ_[P.d] := (seriesToCp U_π).rescale t - 1
  have hH₀_const : constantCoeff H₀ = 0 := by
    simp [H₀, constantCoeff_rescale_mv, show constantCoeff (seriesToCp U_π) = 1 from congrArg Subtype.val hU1]
  have hU_res1 : constantCoeff ((seriesToCp U_π).rescale t) = 1 := by
    rw [constantCoeff_rescale_mv]; exact congrArg Subtype.val hU1
  set G_sc : MvPowerSeries R ℂ_[P.d] := (ramPi P s)⁻¹ • mvLogOf ((seriesToCp U_π).rescale t)
  have hYs : HasSubst (fun r ↦ seriesToCp (Y r)) :=
    hasSubst_of_constantCoeff_zero fun r ↦ congrArg Subtype.val (hY0 r)
  have hmul_G : ramQ P s • mvLogOf (θ.rescale t) - rescale (fun _ ↦ ramPi P s) (mvLogOf (θ.rescale t)) =
      ramPi P s • G_sc.subst (fun r ↦ seriesToCp (Y r)) := by
    have hsubst_eq : (seriesToCp U_π).subst (fun r ↦ t r • seriesToCp (Y r)) =
        ((seriesToCp U_π).rescale t).subst (fun r ↦ seriesToCp (Y r)) := by
      rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X t) hYs]
      congr 1; funext r; simp [subst_smul hYs, subst_X hYs]
    dsimp only [G_sc]
    rw [hmul, hsubst_eq, mvLogOf_subst hU_res1 hYs, subst_smul hYs, smul_smul,
      mul_inv_cancel₀ hramPi_ne, one_smul]
  -- Universal bound on `H₀ ^ n`: ONLY uses `hlow` for `1 ≤ degree < P.d` and `‖coeff‖ ≤ 1` for `degree ≥ P.d`!
  have hH₀_pow_bound : ∀ (n : ℕ) (e : R →₀ ℕ),
      ‖coeff e (H₀ ^ n)‖ ≤ (P.d : ℝ) ^ (-(n : ℝ) / 2 - (n : ℝ) / (2 * ((P.d : ℝ) - 1))) := by
    intro n
    induction n with
    | zero => intro e; rw [pow_zero, coeff_one]; split_ifs <;> simp
    | succ n ih =>
      intro e; rw [pow_succ, coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx ↦ ?_
      rw [norm_mul]
      by_cases hx2 : x.2 = 0
      · rw [hx2, coeff_zero_eq_constantCoeff_apply, hH₀_const, norm_zero, mul_zero]; positivity
      · have hx2_deg : 1 ≤ x.2.degree := by
          obtain ⟨r, hr⟩ := Finsupp.ne_iff.1 hx2
          rw [Finsupp.degree_apply]
          exact le_trans (Nat.pos_of_ne_zero hr) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.2 hr))
        have hH₀_x2 : ‖coeff x.2 H₀‖ ≤ (P.d : ℝ) ^ (-(1 / 2 : ℝ) - 1 / (2 * ((P.d : ℝ) - 1))) := by
          have hc : coeff x.2 H₀ = x.2.prod (fun r e ↦ t r ^ e) * ((coeff x.2 U_π : valRingCp P.d) : ℂ_[P.d]) := by
            simp [H₀, coeff_rescale, coeff_one, hx2]
          rw [hc, norm_mul, hprod_t]
          by_cases hlt : x.2.degree < P.d
          · refine (mul_le_mul_of_nonneg_left (hlow x.2 hx2_deg hlt) (Real.rpow_nonneg hp_pos.le _)).trans ?_
            rw [← Real.rpow_add hp_pos]
            refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
            have hdegR : (1 : ℝ) ≤ (x.2.degree : ℝ) := mod_cast hx2_deg
            have hdiv : -(x.2.degree : ℝ) / (2 * ((P.d : ℝ) - 1)) ≤ -1 / (2 * ((P.d : ℝ) - 1)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
            have hneg1 : -1 / (2 * ((P.d : ℝ) - 1)) = -(1 / (2 * ((P.d : ℝ) - 1))) := by ring
            linarith
          · push Not at hlt
            refine (mul_le_of_le_one_right (Real.rpow_nonneg hp_pos.le _) (coeff x.2 U_π).property).trans ?_
            refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
            have hdegR : (P.d : ℝ) ≤ (x.2.degree : ℝ) := mod_cast hlt
            have h1 : -(1 / 2 : ℝ) - 1 / (2 * ((P.d : ℝ) - 1)) = -(P.d : ℝ) / (2 * ((P.d : ℝ) - 1)) := by
              field_simp [hPm1_pos.ne']; ring
            rw [h1]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        refine (mul_le_mul (ih x.1) hH₀_x2 (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _)).trans ?_
        rw [← Real.rpow_add hp_pos]
        refine le_of_eq (congrArg ((P.d : ℝ) ^ ·) ?_)
        push_cast; ring
  have hlog_tail_bound (e : R →₀ ℕ) (n : ℕ) (hn : 2 ≤ n) :
      ‖(ramPi P s)⁻¹ * (PowerSeries.coeff n (PowerSeries.log ℂ_[P.d]) * coeff e (H₀ ^ n))‖ ≤
        ‖θ_root * (auxPrimePiRam P.d : ℂ_[P.d])‖ := by
    have hlog_c : PowerSeries.coeff n (PowerSeries.log ℂ_[P.d]) = (-1 : ℂ_[P.d]) ^ (n + 1) / (n : ℂ_[P.d]) := by
      simp [PowerSeries.log, PowerSeries.coeff_mk, show n ≠ 0 by omega]
    rw [hlog_c, norm_mul, norm_mul, norm_inv, hramPi_norm, norm_div, norm_pow, norm_neg, norm_one,
      one_pow, norm_natCast_cp_eq_rpow (p := P.d) (by omega : n ≠ 0), norm_mul, hθ_root_norm, hpi_norm,
      ← Real.rpow_neg hp_pos.le, neg_neg, ← Real.rpow_add hp_pos]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hH₀_pow_bound n e)
      (by positivity)) (Real.rpow_nonneg hp_pos.le _)).trans ?_
    rw [one_div ((P.d : ℝ) ^ (-(n.factorization P.d : ℝ))), ← Real.rpow_neg hp_pos.le, neg_neg,
      ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
    refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
    have hineq : (2 * n.factorization P.d + 2 : ℝ) ≤ (n : ℝ) :=
      mod_cast two_mul_factorization_add_two_le (five_le_d P) hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := mod_cast hn
    have hfrac : 1 / ((P.d : ℝ) - 1) ≤ (n : ℝ) / (2 * ((P.d : ℝ) - 1)) := by
      have h1 : 1 / ((P.d : ℝ) - 1) = 2 / (2 * ((P.d : ℝ) - 1)) := by field_simp [hPm1_pos.ne']
      rw [h1]; exact div_le_div_of_nonneg_right hn2 (by positivity)
    linarith
  -- Degree-2 partner weights `l₀` and degree-`(P.d + 1)` Frobenius partner weights `d₀`.
  let l₀_cp (r : R) : ℂ_[P.d] :=
    (ramPi P s)⁻¹ * ((coeff (Finsupp.single r 1 + Finsupp.single (m r) 1) U_π : valRingCp P.d) : ℂ_[P.d]) *
      (t r * t (m r)) / ((2 : ℂ_[P.d]) * θ_root)
  have hl₀_norm (r : R) : ‖l₀_cp r‖ ≤ 1 := by
    dsimp only [l₀_cp]
    have hdeg2 : (Finsupp.single r 1 + Finsupp.single (m r) 1).degree = 2 := by
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    have hU_le := hlow (Finsupp.single r 1 + Finsupp.single (m r) 1) (by omega) (by have := five_le_d P; omega)
    have htm_norm : ‖t r * t (m r)‖ = ‖θ_root‖ := by
      rw [norm_mul, ht r, ht (m r), hθ_root_norm, ← Real.rpow_add hp_pos]
      congr 1; field_simp [hPm1_pos.ne']; ring
    rw [norm_div, norm_mul, norm_mul, norm_inv, hramPi_norm, htm_norm, norm_mul (2 : ℂ_[P.d]), h2_norm, one_mul]
    rw [div_le_one (norm_pos_iff.2 hθ_root_ne)]
    have hinv_mul : ((P.d : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (P.d : ℝ) ^ (-(1 / 2 : ℝ)) = 1 :=
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hp_pos _).ne'
    calc ((P.d : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * ‖((coeff (Finsupp.single r 1 + Finsupp.single (m r) 1) U_π :
            valRingCp P.d) : ℂ_[P.d])‖ * ‖θ_root‖
        ≤ ((P.d : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (P.d : ℝ) ^ (-(1 / 2 : ℝ)) * ‖θ_root‖ := by gcongr
      _ = ‖θ_root‖ := by rw [hinv_mul, one_mul]
  let l₀ (r : R) : valRingCp P.d := ⟨l₀_cp r, hl₀_norm r⟩
  have hl₀_symm (r : R) : l₀ (m r) = l₀ r := by
    apply Subtype.ext; dsimp only [l₀, l₀_cp]
    rw [hm_inv r, add_comm (Finsupp.single (m r) 1), mul_comm (t (m r))]
  let d₀_cp (r : R) : ℂ_[P.d] :=
    (ramPi P s)⁻¹ * ((coeff (Finsupp.single r 1 + Finsupp.single (g.symm (m r)) P.d) U_π : valRingCp P.d) : ℂ_[P.d]) *
      (t r * t (g.symm (m r)) ^ P.d) / θ_root
  have hd₀_norm (r : R) : ‖d₀_cp r‖ ≤ 1 := by
    dsimp only [d₀_cp]
    have ht_frob : ‖t r * t (g.symm (m r)) ^ P.d‖ = (P.d : ℝ) ^ (-(1 / 2 : ℝ)) * ‖θ_root‖ := by
      rw [norm_mul, norm_pow, ht r, ht (g.symm (m r)), hθ_root_norm,
        ← Real.rpow_mul_natCast hp_pos.le, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
      congr 1; field_simp [hPm1_pos.ne']; ring
    rw [norm_div, norm_mul, norm_mul, norm_inv, hramPi_norm, ht_frob]
    rw [div_le_one (norm_pos_iff.2 hθ_root_ne)]
    have hinv_mul : ((P.d : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (P.d : ℝ) ^ (-(1 / 2 : ℝ)) = 1 :=
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hp_pos _).ne'
    calc ((P.d : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ *
          ‖((coeff (Finsupp.single r 1 + Finsupp.single (g.symm (m r)) P.d) U_π : valRingCp P.d) : ℂ_[P.d])‖ *
          ((P.d : ℝ) ^ (-(1 / 2 : ℝ)) * ‖θ_root‖)
        ≤ ((P.d : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * 1 * ((P.d : ℝ) ^ (-(1 / 2 : ℝ)) * ‖θ_root‖) := by
          gcongr; exact (coeff _ U_π).property
      _ = ‖θ_root‖ := by rw [mul_one, ← mul_assoc, hinv_mul, one_mul]
  let d₀ (r : R) : valRingCp P.d := ⟨d₀_cp r, hd₀_norm r⟩
  have hfrob_mon_inj : Function.Injective (fun r : R ↦ Finsupp.single r 1 + Finsupp.single (g.symm (m r)) P.d) := by
    intro r₁ r₂ heq
    have hmod (r x : R) : ((Finsupp.single r 1 + Finsupp.single (g.symm (m r)) P.d : R →₀ ℕ) x) % P.d =
        if x = r then 1 else 0 := by
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      have hgt1 : 1 < P.d := P.d_prime.one_lt
      by_cases hxr : x = r
      · subst hxr
        by_cases h2 : g.symm (m x) = x <;> simp [h2, Nat.mod_eq_of_lt hgt1]
      · simp only [ite_eq_right (Ne.symm hxr), ite_eq_right hxr, zero_add]
        split_ifs <;> simp
    have h1 := congrArg (fun f : R →₀ ℕ ↦ f r₁ % P.d) heq
    rw [hmod r₁ r₁, hmod r₂ r₁, ite_eq_left rfl] at h1
    by_contra hne
    rw [ite_eq_right hne] at h1
    omega
  refine exists_weighted_ramified_hessian_with_frob_of_scaled_mul (three_le_d P) g m (ramPi_sq P s) (norm_ramQ P s)
    w ν (fun d hd hch ↦ by rcases hdeg d hd hch with h2 | hp1' | h2p; exact .inl h2; exact .inr hp1'.ge; exact .inr (by have := three_le_d P; omega))
    hpair hpair_frob hθ hoff Y hY0 hYfrob hYeq G_sc l₀ d₀ hmul_G ?_
  intro e hchar
  have hG_expand : coeff e G_sc = (ramPi P s)⁻¹ * coeff e H₀ +
      ∑ n ∈ Ico 2 (e.degree + 1),
        (ramPi P s)⁻¹ * (PowerSeries.coeff n (PowerSeries.log ℂ_[P.d]) * coeff e (H₀ ^ n)) := by
    have hhs_H : PowerSeries.HasSubst H₀ := .of_constantCoeff_zero hH₀_const
    dsimp only [G_sc]
    rw [coeff_smul, mvLogOf, PowerSeries.subst_def, coeff_subst hhs_H.const]
    have hprod (k : Unit →₀ ℕ) : k.prod (fun _ j ↦ H₀ ^ j) = H₀ ^ k () := by
      have hk : k = Finsupp.single () (k ()) := Finsupp.ext fun u ↦ by cases u; simp
      conv_lhs => rw [hk]; exact Finsupp.prod_single_index (pow_zero _)
    have hsum :
        (∑ᶠ k : Unit →₀ ℕ, coeff k (PowerSeries.log ℂ_[P.d]) • coeff e (k.prod fun _ j ↦ H₀ ^ j)) =
          ∑ n ∈ range (e.degree + 1), PowerSeries.coeff n (PowerSeries.log ℂ_[P.d]) * coeff e (H₀ ^ n) := by
      rw [finsum_eq_sum_of_support_subset _ (s := (range (e.degree + 1)).image (Finsupp.single ()))]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [hprod, Finsupp.single_eq_same, smul_eq_mul]; rfl
        · intro x _ y _ hxy; simpa using congrArg (fun f : Unit →₀ ℕ ↦ f ()) hxy
      · intro k hk; rw [Function.mem_support] at hk
        refine Finset.mem_image.2 ⟨k (), Finset.mem_range.2 ?_, Finsupp.ext fun u ↦ by cases u; simp⟩
        by_contra hge; push Not at hge; apply hk; rw [hprod]
        have hord : ((k () : ℕ) : ℕ∞) ≤ (H₀ ^ k ()).order := by
          grw [← le_order_pow_of_constantCoeff_eq_zero _ hH₀_const]
        have hlt : ((e.degree : ℕ) : ℕ∞) < (H₀ ^ k ()).order :=
          lt_of_lt_of_le (by exact_mod_cast (show e.degree < k () by omega)) hord
        rw [coeff_of_lt_order hlt, smul_zero]
    rw [hsum]
    rcases Nat.eq_zero_or_pos e.degree with he0 | hepos
    · have he_eq : e = 0 := (Finsupp.degree_eq_zero_iff e).1 he0
      subst he_eq; simp [PowerSeries.log, coeff_zero_eq_constantCoeff_apply, hH₀_const]
    · have hsplit : range (e.degree + 1) = insert 0 (insert 1 (Ico 2 (e.degree + 1))) := by
        ext n; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
      have hc0 : PowerSeries.coeff 0 (PowerSeries.log ℂ_[P.d]) = 0 := by simp [PowerSeries.log]
      have hc1 : PowerSeries.coeff 1 (PowerSeries.log ℂ_[P.d]) = 1 := by simp [PowerSeries.log]
      rw [hc0, zero_mul, zero_add, hc1, one_mul, pow_one, mul_add, Finset.mul_sum]
  have htail_le :
      ‖∑ n ∈ Ico 2 (e.degree + 1),
          (ramPi P s)⁻¹ * (PowerSeries.coeff n (PowerSeries.log ℂ_[P.d]) * coeff e (H₀ ^ n))‖ ≤
        ‖θ_root * (auxPrimePiRam P.d : ℂ_[P.d])‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n hn ↦
      hlog_tail_bound e n (Finset.mem_Ico.1 hn).1
  rw [hG_expand, add_sub_right_comm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ htail_le)
  have hQ_frob_zero_of_ne (hdeg_ne : e.degree ≠ P.d + 1) :
      coeff e (∑ r : R, (d₀ r : ℂ_[P.d]) • (X r * X (g.symm (m r)) ^ P.d : MvPowerSeries R ℂ_[P.d])) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hmon : (X r * X (g.symm (m r)) ^ P.d : MvPowerSeries R ℂ_[P.d]) =
        monomial (Finsupp.single r 1 + Finsupp.single (g.symm (m r)) P.d) 1 := by
      rw [X, X, monomial_pow, one_pow, monomial_mul_monomial, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [coeff_smul, hmon, coeff_monomial, ite_eq_right, mul_zero]
    intro h; have hd := congrArg Finsupp.degree h
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hd; omega
  have hQ_pair_zero_of_ne (hdeg_ne : e.degree ≠ 2) :
      coeff e (∑ r : R, (l₀ r : ℂ_[P.d]) • (X r * X (m r) : MvPowerSeries R ℂ_[P.d])) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [coeff_smul, X_mul_X_eq_monomial, coeff_monomial, ite_eq_right, mul_zero]
    intro h; have hd := congrArg Finsupp.degree h
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hd; omega
  by_cases he0 : e = 0
  · subst he0
    rw [coeff_zero_eq_constantCoeff_apply, hH₀_const, mul_zero, map_add,
      hQ_pair_zero_of_ne (by simp), hQ_frob_zero_of_ne (by simp), add_zero, mul_zero, sub_zero, norm_zero]
    exact norm_nonneg _
  · rcases hdeg e he0 hchar with hdeg2 | hdeg_p1' | hdeg_2p
    · -- Degree `2`: `Q_frob` vanishes; partner cancels `l₀`, non-partner bounded by `hdeg2_nonpartner`.
      rw [map_add, hQ_frob_zero_of_ne (by have := three_le_d P; omega), add_zero]
      obtain ⟨r₁, r₂, rfl⟩ : ∃ r₁ r₂ : R, e = Finsupp.single r₁ 1 + Finsupp.single r₂ 1 := by
        obtain ⟨r₁, hr₁⟩ : ∃ r₁, e r₁ ≠ 0 := by by_contra! h; exact he0 (Finsupp.ext h)
        let e' := e - Finsupp.single r₁ 1
        have h1 : e = Finsupp.single r₁ 1 + e' := by
          ext r; by_cases hr : r = r₁
          · subst hr; simp [e']; omega
          · simp [e', hr]
        have he'deg : e'.degree = 1 := by
          have hd := congrArg Finsupp.degree h1; rw [map_add, Finsupp.degree_single] at hd; omega
        obtain ⟨r₂, hr₂⟩ : ∃ r₂, e' r₂ ≠ 0 := by
          by_contra! h; have : e' = 0 := Finsupp.ext h; rw [this, map_zero] at he'deg; omega
        have he'eq : e' = Finsupp.single r₂ 1 := by
          have hle : e' r₂ ≤ e'.degree := by
            rw [Finsupp.degree_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.2 hr₂)
          have h2 : e' r₂ = 1 := by omega
          ext r; by_cases hr : r = r₂
          · subst hr; simp [h2]
          · rw [Finsupp.single_eq_of_ne hr]; by_contra hne
            have hpair' : ({r₂, r} : Finset R) ⊆ e'.support := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact Finsupp.mem_support_iff.2 ‹_›
            have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ e' x) hpair' (fun _ _ _ ↦ Nat.zero_le _)
            rw [Finset.sum_pair (Ne.symm hr)] at hsum
            have : e'.degree = ∑ x ∈ e'.support, e' x := Finsupp.degree_apply e'
            omega
        exact ⟨r₁, r₂, by rw [h1, he'eq]⟩
      have hH₀_e : coeff (Finsupp.single r₁ 1 + Finsupp.single r₂ 1) H₀ =
          (t r₁ * t r₂) * ((coeff (Finsupp.single r₁ 1 + Finsupp.single r₂ 1) U_π : valRingCp P.d) : ℂ_[P.d]) := by
        simp only [H₀, map_sub, coeff_rescale, coeff_one, ite_eq_right he0, sub_zero]
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_single_index (h := fun r e ↦ t r ^ e) (pow_zero _),
          Finsupp.prod_single_index (h := fun r e ↦ t r ^ e) (pow_zero _), pow_one, pow_one]; rfl
      by_cases hpart : r₂ = m r₁
      · subst hpart
        have hQ_coeff : coeff (Finsupp.single r₁ 1 + Finsupp.single (m r₁) 1)
            (∑ r : R, (l₀ r : ℂ_[P.d]) • (X r * X (m r) : MvPowerSeries R ℂ_[P.d])) =
            (2 : ℂ_[P.d]) * (l₀ r₁ : ℂ_[P.d]) := by
          rw [map_sum]
          have hmem : ∀ r : R,
              coeff (Finsupp.single r₁ 1 + Finsupp.single (m r₁) 1)
                ((l₀ r : ℂ_[P.d]) • (X r * X (m r) : MvPowerSeries R ℂ_[P.d])) =
              if r = r₁ ∨ r = m r₁ then (l₀ r₁ : ℂ_[P.d]) else 0 := by
            intro r; rw [coeff_smul, X_mul_X_eq_monomial, coeff_monomial]
            by_cases h1 : r = r₁ ∨ r = m r₁
            · have heq : Finsupp.single r₁ 1 + Finsupp.single (m r₁) 1 =
                  Finsupp.single r 1 + Finsupp.single (m r) 1 := by
                rcases h1 with rfl | rfl
                · rfl
                · rw [hm_inv r₁, add_comm]
              rw [ite_eq_left heq, ite_eq_left h1, mul_one]
              rcases h1 with rfl | rfl
              · rfl
              · exact congrArg Subtype.val (hl₀_symm r₁)
            · have hne : Finsupp.single r₁ 1 + Finsupp.single (m r₁) 1 ≠
                  Finsupp.single r 1 + Finsupp.single (m r) 1 := by
                intro heq
                have hr := congrArg (fun f : R →₀ ℕ ↦ f r) heq.symm
                simp only [Finsupp.add_apply, Finsupp.single_apply] at hr
                push Not at h1
                rw [ite_eq_right (Ne.symm h1.1), ite_eq_right (Ne.symm h1.2)] at hr; simp at hr
              rw [ite_eq_right hne, ite_eq_right h1, mul_zero]
          simp_rw [hmem]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          have hset : Finset.univ.filter (fun r : R ↦ r = r₁ ∨ r = m r₁) = {r₁, m r₁} := by ext r; simp
          rw [hset, Finset.sum_pair (hm_ne r₁).symm, two_mul]
        rw [hH₀_e, hQ_coeff]
        have hzero : (ramPi P s)⁻¹ * (t r₁ * t (m r₁) *
            ((coeff (Finsupp.single r₁ 1 + Finsupp.single (m r₁) 1) U_π : valRingCp P.d) : ℂ_[P.d])) -
            θ_root * (2 * (l₀ r₁ : ℂ_[P.d])) = 0 := by
          change _ - θ_root * (2 * l₀_cp r₁) = 0; dsimp only [l₀_cp]
          field_simp [h2_ne, hθ_root_ne, hramPi_ne]; ring
        rw [hzero, norm_zero]; exact norm_nonneg _
      · have hQ_zero : coeff (Finsupp.single r₁ 1 + Finsupp.single r₂ 1)
            (∑ r : R, (l₀ r : ℂ_[P.d]) • (X r * X (m r) : MvPowerSeries R ℂ_[P.d])) = 0 := by
          rw [map_sum]; refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [coeff_smul, X_mul_X_eq_monomial, coeff_monomial, ite_eq_right, mul_zero]
          intro heq
          have hr1 := congrArg (fun f : R →₀ ℕ ↦ f r₁) heq
          have hr2 := congrArg (fun f : R →₀ ℕ ↦ f r₂) heq
          simp only [Finsupp.add_apply, Finsupp.single_apply] at hr1 hr2
          by_cases h1 : r = r₁
          · subst h1; apply hpart; by_contra hne
            by_cases h12 : r = r₂
            · subst h12; simp [hm_ne r] at hr1
            · simp [h12, Ne.symm hne] at hr2
          · by_cases h2 : m r = r₁
            · have hr_eq : r = m r₁ := by rw [← h2, hm_inv]
              subst hr_eq; apply hpart; by_contra hne
              by_cases h12 : r₁ = r₂
              · subst h12; simp [hm_ne r₁, hm_inv r₁] at hr1
              · simp [Ne.symm hne, h12, hm_inv r₁] at hr2
            · simp [h1, h2] at hr1
        rw [hH₀_e, hQ_zero, mul_zero, sub_zero, norm_mul, norm_mul, norm_inv, hramPi_norm,
          norm_mul, ht r₁, ht r₂, norm_mul, hθ_root_norm, hpi_norm]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdeg2_nonpartner r₁ r₂ hpart hchar)
          (by positivity)) (by positivity)).trans ?_
        rw [← Real.rpow_neg hp_pos.le, neg_neg, ← Real.rpow_add hp_pos, ← Real.rpow_neg_one,
          ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
        refine le_of_eq (congrArg ((P.d : ℝ) ^ ·) ?_)
        field_simp [hPm1_pos.ne']; ring
    · -- Degree `P.d + 1`: `Q_pair` vanishes; Frobenius partner cancels `d₀`, all others bounded by `hdeg_p1`!
      rw [map_add, hQ_pair_zero_of_ne (by have := three_le_d P; omega), zero_add]
      have hH₀_e : coeff e H₀ = e.prod (fun r k ↦ t r ^ k) * ((coeff e U_π : valRingCp P.d) : ℂ_[P.d]) := by
        simp [H₀, coeff_rescale, coeff_one, he0]
      by_cases hfrob : ∃ r : R, e = Finsupp.single r 1 + Finsupp.single (g.symm (m r)) P.d
      · obtain ⟨r₀, rfl⟩ := hfrob
        have hQ_frob_coeff : coeff (Finsupp.single r₀ 1 + Finsupp.single (g.symm (m r₀)) P.d)
            (∑ r : R, (d₀ r : ℂ_[P.d]) • (X r * X (g.symm (m r)) ^ P.d : MvPowerSeries R ℂ_[P.d])) =
            (d₀ r₀ : ℂ_[P.d]) := by
          rw [map_sum, Finset.sum_eq_single r₀]
          · have hmon : (X r₀ * X (g.symm (m r₀)) ^ P.d : MvPowerSeries R ℂ_[P.d]) =
                monomial (Finsupp.single r₀ 1 + Finsupp.single (g.symm (m r₀)) P.d) 1 := by
              rw [X, X, monomial_pow, one_pow, monomial_mul_monomial, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]
            rw [coeff_smul, hmon, coeff_monomial, ite_eq_left rfl, mul_one]
          · intro r _ hne
            have hmon : (X r * X (g.symm (m r)) ^ P.d : MvPowerSeries R ℂ_[P.d]) =
                monomial (Finsupp.single r 1 + Finsupp.single (g.symm (m r)) P.d) 1 := by
              rw [X, X, monomial_pow, one_pow, monomial_mul_monomial, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]
            rw [coeff_smul, hmon, coeff_monomial, ite_eq_right (fun h ↦ hne (hfrob_mon_inj h.symm)), mul_zero]
          · intro h; exact absurd (Finset.mem_univ r₀) h
        have hprod_r₀ : (Finsupp.single r₀ 1 + Finsupp.single (g.symm (m r₀)) P.d).prod (fun r k ↦ t r ^ k) =
            t r₀ * t (g.symm (m r₀)) ^ P.d := by
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Finsupp.prod_single_index (h := fun r k ↦ t r ^ k) (pow_zero _),
            Finsupp.prod_single_index (h := fun r k ↦ t r ^ k) (pow_zero _), pow_one]
        rw [hH₀_e, hprod_r₀, hQ_frob_coeff]
        have hzero : (ramPi P s)⁻¹ * (t r₀ * t (g.symm (m r₀)) ^ P.d *
            ((coeff (Finsupp.single r₀ 1 + Finsupp.single (g.symm (m r₀)) P.d) U_π : valRingCp P.d) : ℂ_[P.d])) -
            θ_root * (d₀ r₀ : ℂ_[P.d]) = 0 := by
          change _ - θ_root * d₀_cp r₀ = 0; dsimp only [d₀_cp]
          field_simp [hθ_root_ne, hramPi_ne]; ring
        rw [hzero, norm_zero]; exact norm_nonneg _
      · push Not at hfrob
        have hQ_frob_zero : coeff e
            (∑ r : R, (d₀ r : ℂ_[P.d]) • (X r * X (g.symm (m r)) ^ P.d : MvPowerSeries R ℂ_[P.d])) = 0 := by
          rw [map_sum]; refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hmon : (X r * X (g.symm (m r)) ^ P.d : MvPowerSeries R ℂ_[P.d]) =
              monomial (Finsupp.single r 1 + Finsupp.single (g.symm (m r)) P.d) 1 := by
            rw [X, X, monomial_pow, one_pow, monomial_mul_monomial, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [coeff_smul, hmon, coeff_monomial, ite_eq_right (fun h ↦ hfrob r h), mul_zero]
        rw [hH₀_e, hQ_frob_zero, mul_zero, sub_zero, norm_mul, norm_mul, norm_inv, hramPi_norm, hprod_t,
          norm_mul, hθ_root_norm, hpi_norm, ← Real.rpow_neg hp_pos.le, neg_neg, ← Real.rpow_add hp_pos]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdeg_p1 e hdeg_p1' hchar hfrob)
          (Real.rpow_nonneg hp_pos.le _)) (Real.rpow_nonneg hp_pos.le _)).trans ?_
        rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, hdeg_p1']
        refine le_of_eq (congrArg ((P.d : ℝ) ^ ·) ?_)
        push_cast; field_simp [hPm1_pos.ne']; ring
    · -- Degree `≥ 2 * P.d`: `Q_pair` and `Q_frob` both vanish, and `‖coeff e U_π‖ ≤ 1` suffices automatically!
      rw [map_add, hQ_pair_zero_of_ne (by have := three_le_d P; omega),
        hQ_frob_zero_of_ne (by have := three_le_d P; omega), add_zero, mul_zero, sub_zero]
      have hH₀_e : coeff e H₀ = e.prod (fun r k ↦ t r ^ k) * ((coeff e U_π : valRingCp P.d) : ℂ_[P.d]) := by
        simp [H₀, coeff_rescale, coeff_one, he0]
      rw [hH₀_e, norm_mul, norm_mul, norm_inv, hramPi_norm, hprod_t,
        norm_mul, hθ_root_norm, hpi_norm, ← Real.rpow_neg hp_pos.le, neg_neg, ← Real.rpow_add hp_pos]
      refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.rpow_nonneg hp_pos.le _)
        (coeff e U_π).property) (Real.rpow_nonneg hp_pos.le _)).trans ?_
      rw [← Real.rpow_add hp_pos]
      refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
      have hdegR : (2 * P.d : ℝ) ≤ (e.degree : ℝ) := mod_cast hdeg_2p
      have h1 : -(1 / ((P.d : ℝ) - 1)) + -(1 / 2 : ℝ) =
          1 / 2 + -(2 * (P.d : ℝ)) / (2 * ((P.d : ℝ) - 1)) := by
        field_simp [hPm1_pos.ne']; ring
      rw [h1]
      have hdiv : -(e.degree : ℝ) / (2 * ((P.d : ℝ) - 1)) ≤ -(2 * (P.d : ℝ)) / (2 * ((P.d : ℝ) - 1)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith

/-- **General-`k` Ramified-Block Discharge from Formal Group & Picard Comparison:**
eliminates `Y`, `hY0`, `hYfrob`, `hYeq`, `hoff`, `G`, `W_ram`, `Ξ_ram`, and `c_ram` completely for
every totally real `k`, every stage `s`, and any index type `R` (instantiated on
`Row (ramBlock P s) true` with canonical `ramBlockPermG`, `ramBlockPermM`): requires ONLY
prime-to-`P.d` cubical quotients `hnat`, an equivariant mod-`π_ram` `[ramPi]` nonlinear part `N`,
and the `[ramPi]`-multiplication unit quotient `1 + ramPi • H(t • Y)` with degree-2 leading form! -/
theorem exists_ramified_block_of_formalGroup_and_unit_quotient
    (g m : Equiv.Perm R)
    {t : R → ℂ_[P.d]} (ht : ∀ r, ‖t r‖ = (P.d : ℝ) ^ (-(1 / (2 * ((P.d : ℝ) - 1)))))
    {θ : MvPowerSeries R ℂ_[P.d]} (hθ : constantCoeff θ = 1)
    (hnat : ∀ n : ℕ, P.d.Coprime n →
      rescale (fun _ : R ↦ (n : ℂ_[P.d])) (θ.rescale t) * ((θ.rescale t).invOfUnit 1) ^ (n ^ 2) ∈
        (seriesToCp (p := P.d) (σ := R)).range)
    (N : R → MvPowerSeries R (valRingCp P.d))
    (hN_low : ∀ r (d : R →₀ ℕ), d.degree < 2 → coeff d (N r) = 0)
    (hN_mod : ∀ r, C (auxPrimePiRam P.d) ∣ N r + X (g.symm r) ^ P.d)
    (hN_eq : ∀ (a : (ZMod P.d)ˣ) (r : R),
      rescale (fun _ ↦ (teichmullerZMod P.d a : ℂ_[P.d])) (seriesToCp (N r)) =
        (teichmullerZMod P.d a : ℂ_[P.d]) • seriesToCp (N r))
    (H : MvPowerSeries R (valRingCp P.d)) (hH0 : constantCoeff H = 0) (l₀ : valRingCp P.d)
    (hmul : ∀ Y : R → MvPowerSeries R (valRingCp P.d),
      (∀ r, constantCoeff (Y r) = 0) →
      (∀ r (d : R →₀ ℕ), d.degree ≤ 1 → coeff d (Y r) = coeff d (X r : MvPowerSeries R (valRingCp P.d))) →
      (∀ r, rescale (fun _ ↦ ramPi P s) (seriesToCp (Y r)) =
        ramPi P s • (seriesToCp (Y r) + (seriesToCp (N r)).subst (fun j ↦ seriesToCp (Y j)))) →
      ramQ P s • mvLogOf (θ.rescale t) - rescale (fun _ ↦ ramPi P s) (mvLogOf (θ.rescale t)) =
        mvLogOf (1 + ramPi P s • (seriesToCp H).subst (fun r ↦ t r • seriesToCp (Y r))))
    (hquad_H : ∀ d : R →₀ ℕ, d.degree = 2 →
      ‖((coeff d H : valRingCp P.d) : ℂ_[P.d]) * d.prod (fun r e ↦ t r ^ e) -
        (l₀ : ℂ_[P.d]) * ((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d) *
          coeff d (∑ r : R, (X r * X (m r) : MvPowerSeries R ℂ_[P.d]))‖ ≤
        ‖((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d) * (auxPrimePiRam P.d : ℂ_[P.d])‖) :
    ∃ (W Ξ : MvPowerSeries R (valRingCp P.d)) (c_ram : valRingCp P.d),
      constantCoeff W = 1 ∧
      constantCoeff Ξ = 0 ∧
      θ.rescale t = seriesToCp W *
        expSubst (((auxPrimeClassScale P.d true : ℂ_[P.d]) * auxPrimeCommonKappa P.d) • seriesToCp Ξ) ∧
      C (auxPrimePiRam P.d) ∣ Ξ - c_ram • ∑ r : R,
        (2 • (frobeniusArtinSeries g r * frobeniusArtinSeries g (m r)) - X r * X (m r)) := by
  obtain ⟨Y, hY0, hY1, hYfe, hYfrob, hYeq⟩ :=
    exists_ramified_chart_of_functionalEquation P s g N hN_low hN_mod hN_eq
  exact exists_ramified_block_of_cubical_and_unit_quotient P s g m ht hθ hnat Y hY0 hYfrob hYeq
    H hH0 l₀ (hmul Y hY0 hY1 hYfe) hquad_H

end RamifiedCartierChart

end RamifiedClosureAndChart

/-! ## 7. Zero-Shrinking Cross-Block Residual Factorization from `HasIntegralCube` + `[P.δ]`-Adjunction -/

section CrossBlockResidual

/-- **Exact zero-shrinking mixed-block integrality (`‖α₁‖ < 1, ‖α₂‖ = 1`):**
whenever `B = blockPairMixed F e` has integral adjoint quotient `blockAdjointQuotient B α₁ α₂`
with `‖α₁‖ < 1` and `‖α₂‖ = 1`, we have `‖α₁ ^ R - α₂ ^ S‖ = 1` for EVERY pair of positive
degrees `R ≥ 1, S ≥ 1` (both `R = S` and `R ≠ S`), forcing **`IntegralCoeffs B` AT SCALE `(1, 1)`
with ZERO shrinking**! -/
theorem integral_blockPairMixed_of_lt_one_eq_one
    {p : ℕ} [Fact p.Prime] {R X Y : Type} [Fintype X] [Fintype Y]
    {F : MvPowerSeries R ℂ_[p]} (hF : constantCoeff F = 1) (e : X ⊕ Y ↪ R)
    {α₁ α₂ : ℂ_[p]} (hα₁ : ‖α₁‖ < 1) (hα₂ : ‖α₂‖ = 1)
    (hAdj : WildThetaDisc.IntegralCoeffs
      (WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed F e) α₁ α₂)) :
    WildThetaDisc.IntegralCoeffs (WildThetaDisc.blockPairMixed F e) := by
  classical
  set B := WildThetaDisc.blockPairMixed F e
  set Q := WildThetaDisc.blockAdjointQuotient B α₁ α₂
  have hG1 : constantCoeff (MvPowerSeries.killCompl e F) = 1 := by
    change coeff 0 (MvPowerSeries.killCompl e F) = 1
    rw [MvPowerSeries.coeff_killCompl, Finsupp.embDomain_zero]
    exact hF
  have hB1 : constantCoeff B = 1 := by
    have h1 : constantCoeff (WildThetaDisc.blockScale (1 : ℂ_[p]) 0 (MvPowerSeries.killCompl e F) *
        WildThetaDisc.blockScale 0 (1 : ℂ_[p]) (MvPowerSeries.killCompl e F)) = 1 := by
      simp [WildThetaDisc.blockScale, constantCoeff_rescale_mv, hG1]
    change constantCoeff (MvPowerSeries.killCompl e F *
      (WildThetaDisc.blockScale (1 : ℂ_[p]) 0 (MvPowerSeries.killCompl e F) *
        WildThetaDisc.blockScale 0 (1 : ℂ_[p]) (MvPowerSeries.killCompl e F)).invOfUnit 1) = 1
    rw [map_mul, hG1, one_mul]
    have hmul := congrArg constantCoeff (mul_invOfUnit _ 1 h1)
    rw [map_mul, map_one, h1, one_mul] at hmul
    exact hmul
  have hB_left : WildThetaDisc.blockScale (1 : ℂ_[p]) 0 B = 1 := by
    let G := MvPowerSeries.killCompl e F
    have h10 : constantCoeff (WildThetaDisc.blockScale (1 : ℂ_[p]) 0 G) = 1 := by
      simp [WildThetaDisc.blockScale, constantCoeff_rescale_mv, G, hG1]
    have h01 : constantCoeff (WildThetaDisc.blockScale 0 (1 : ℂ_[p]) G) = 1 := by
      simp [WildThetaDisc.blockScale, constantCoeff_rescale_mv, G, hG1]
    have h1 : constantCoeff (WildThetaDisc.blockScale (1 : ℂ_[p]) 0 G *
        WildThetaDisc.blockScale 0 (1 : ℂ_[p]) G) = 1 := by
      rw [map_mul, h10, h01, mul_one]
    have hres_inv : WildThetaDisc.blockScale (1 : ℂ_[p]) 0
        ((WildThetaDisc.blockScale (1 : ℂ_[p]) 0 G * WildThetaDisc.blockScale 0 (1 : ℂ_[p]) G).invOfUnit 1) =
        (WildThetaDisc.blockScale (1 : ℂ_[p]) 0 G).invOfUnit 1 := by
      have h00 : WildThetaDisc.blockScale (1 : ℂ_[p]) 0 (WildThetaDisc.blockScale 0 (1 : ℂ_[p]) G) = 1 := by
        ext d
        simp only [WildThetaDisc.blockScale, rescale_rescale, coeff_rescale, coeff_one]
        by_cases hd : d = 0
        · subst hd; simp [Finsupp.prod_zero_index, coeff_zero_eq_constantCoeff_apply, G, hG1]
        · rw [ite_eq_right hd]
          obtain ⟨z, hz⟩ := Finsupp.ne_iff.1 hd
          have hz0 : d z ≠ 0 := hz
          rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hz0), zero_mul]
          cases z <;> simp [hz0]
      have h10_idem : WildThetaDisc.blockScale (1 : ℂ_[p]) 0 (WildThetaDisc.blockScale (1 : ℂ_[p]) 0 G) =
          WildThetaDisc.blockScale (1 : ℂ_[p]) 0 G := by
        simp only [WildThetaDisc.blockScale, rescale_rescale]
        congr 1; congr 1; funext z; cases z <;> simp
      have hmul := congrArg (WildThetaDisc.blockScale (1 : ℂ_[p]) 0) (mul_invOfUnit _ 1 h1)
      rw [map_mul, map_mul, h10_idem, h00, mul_one, map_one] at hmul
      have hu : IsUnit (WildThetaDisc.blockScale (1 : ℂ_[p]) 0 G) :=
        isUnit_iff_constantCoeff.2 (by rw [h10]; exact isUnit_one)
      exact hu.mul_left_cancel (hmul.trans (mul_invOfUnit _ 1 h10).symm)
    change WildThetaDisc.blockScale (1 : ℂ_[p]) 0
      (G * (WildThetaDisc.blockScale (1 : ℂ_[p]) 0 G * WildThetaDisc.blockScale 0 (1 : ℂ_[p]) G).invOfUnit 1) = 1
    rw [map_mul, hres_inv, mul_invOfUnit _ 1 h10]
  have hB_right : WildThetaDisc.blockScale 0 (1 : ℂ_[p]) B = 1 := by
    let G := MvPowerSeries.killCompl e F
    have h10 : constantCoeff (WildThetaDisc.blockScale (1 : ℂ_[p]) 0 G) = 1 := by
      simp [WildThetaDisc.blockScale, constantCoeff_rescale_mv, G, hG1]
    have h01 : constantCoeff (WildThetaDisc.blockScale 0 (1 : ℂ_[p]) G) = 1 := by
      simp [WildThetaDisc.blockScale, constantCoeff_rescale_mv, G, hG1]
    have h1 : constantCoeff (WildThetaDisc.blockScale (1 : ℂ_[p]) 0 G *
        WildThetaDisc.blockScale 0 (1 : ℂ_[p]) G) = 1 := by
      rw [map_mul, h10, h01, mul_one]
    have hres_inv : WildThetaDisc.blockScale 0 (1 : ℂ_[p])
        ((WildThetaDisc.blockScale (1 : ℂ_[p]) 0 G * WildThetaDisc.blockScale 0 (1 : ℂ_[p]) G).invOfUnit 1) =
        (WildThetaDisc.blockScale 0 (1 : ℂ_[p]) G).invOfUnit 1 := by
      have h00 : WildThetaDisc.blockScale 0 (1 : ℂ_[p]) (WildThetaDisc.blockScale (1 : ℂ_[p]) 0 G) = 1 := by
        ext d
        simp only [WildThetaDisc.blockScale, rescale_rescale, coeff_rescale, coeff_one]
        by_cases hd : d = 0
        · subst hd; simp [Finsupp.prod_zero_index, coeff_zero_eq_constantCoeff_apply, G, hG1]
        · rw [ite_eq_right hd]
          obtain ⟨z, hz⟩ := Finsupp.ne_iff.1 hd
          have hz0 : d z ≠ 0 := hz
          rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hz0), zero_mul]
          cases z <;> simp [hz0]
      have h01_idem : WildThetaDisc.blockScale 0 (1 : ℂ_[p]) (WildThetaDisc.blockScale 0 (1 : ℂ_[p]) G) =
          WildThetaDisc.blockScale 0 (1 : ℂ_[p]) G := by
        simp only [WildThetaDisc.blockScale, rescale_rescale]
        congr 1; congr 1; funext z; cases z <;> simp
      have hmul := congrArg (WildThetaDisc.blockScale 0 (1 : ℂ_[p])) (mul_invOfUnit _ 1 h1)
      rw [map_mul, map_mul, h00, one_mul, h01_idem, map_one] at hmul
      have hu : IsUnit (WildThetaDisc.blockScale 0 (1 : ℂ_[p]) G) :=
        isUnit_iff_constantCoeff.2 (by rw [h01]; exact isUnit_one)
      exact hu.mul_left_cancel (hmul.trans (mul_invOfUnit _ 1 h01).symm)
    change WildThetaDisc.blockScale 0 (1 : ℂ_[p])
      (G * (WildThetaDisc.blockScale (1 : ℂ_[p]) 0 G * WildThetaDisc.blockScale 0 (1 : ℂ_[p]) G).invOfUnit 1) = 1
    rw [map_mul, hres_inv, mul_invOfUnit _ 1 h01]
  have hB_rel : WildThetaDisc.blockScale α₁ 1 B = Q * WildThetaDisc.blockScale 1 α₂ B := by
    have h1r : constantCoeff (WildThetaDisc.blockScale 1 α₂ B) = 1 := by
      simp [WildThetaDisc.blockScale, constantCoeff_rescale_mv, hB1]
    dsimp only [Q, WildThetaDisc.blockAdjointQuotient]
    rw [mul_assoc, invOfUnit_mul _ 1 h1r, mul_one]
  have hQ1 : constantCoeff Q = 1 := by
    have hc := congrArg constantCoeff hB_rel
    simp only [WildThetaDisc.blockScale, constantCoeff_rescale_mv, map_mul, hB1, mul_one] at hc
    exact hc.symm
  have hdeg_left (d : X ⊕ Y →₀ ℕ) :
      d.prod (fun z n ↦ (Sum.elim (fun _ ↦ α₁) (fun _ ↦ (1 : ℂ_[p])) z) ^ n) =
        α₁ ^ (∑ x : X, d (.inl x)) := by
    rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ d.support) (fun z _ hz ↦ by
      rw [Finsupp.notMem_support_iff.1 hz, pow_zero]),
      Fintype.prod_sum_type]
    simp [Finset.prod_pow_eq_pow_sum]
  have hdeg_right (d : X ⊕ Y →₀ ℕ) :
      d.prod (fun z n ↦ (Sum.elim (fun _ ↦ (1 : ℂ_[p])) (fun _ ↦ α₂) z) ^ n) =
        α₂ ^ (∑ y : Y, d (.inr y)) := by
    rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ d.support) (fun z _ hz ↦ by
      rw [Finsupp.notMem_support_iff.1 hz, pow_zero]),
      Fintype.prod_sum_type]
    simp [Finset.prod_pow_eq_pow_sum]
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    by_cases hd0 : d = 0
    · rw [hd0, coeff_zero_eq_constantCoeff_apply, hB1, norm_one]
    · set dL : ℕ := ∑ x : X, d (.inl x)
      set dR : ℕ := ∑ y : Y, d (.inr y)
      by_cases hL0 : dL = 0
      · have hallL : ∀ x : X, d (.inl x) = 0 := fun x ↦
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun x : X ↦ d (.inl x))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)).trans hL0.le)
        have hc := congrArg (coeff d) hB_right
        rw [WildThetaDisc.blockScale, coeff_rescale, coeff_one, ite_eq_right hd0] at hc
        have hprod1 : d.prod (fun z n ↦ (Sum.elim (fun _ ↦ (0 : ℂ_[p])) (fun _ ↦ (1 : ℂ_[p])) z) ^ n) = 1 := by
          rw [Finsupp.prod]
          refine Finset.prod_eq_one fun z hz ↦ ?_
          cases z with
          | inl x => exact absurd (hallL x) (Finsupp.mem_support_iff.1 hz)
          | inr y => simp
        rw [hprod1, one_mul] at hc
        rw [hc, norm_zero]; exact zero_le_one
      · by_cases hR0 : dR = 0
        · have hallR : ∀ y : Y, d (.inr y) = 0 := fun y ↦
            Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun y : Y ↦ d (.inr y))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y)).trans hR0.le)
          have hc := congrArg (coeff d) hB_left
          rw [WildThetaDisc.blockScale, coeff_rescale, coeff_one, ite_eq_right hd0] at hc
          have hprod1 : d.prod (fun z n ↦ (Sum.elim (fun _ ↦ (1 : ℂ_[p])) (fun _ ↦ (0 : ℂ_[p])) z) ^ n) = 1 := by
            rw [Finsupp.prod]
            refine Finset.prod_eq_one fun z hz ↦ ?_
            cases z with
            | inl x => simp
            | inr y => exact absurd (hallR y) (Finsupp.mem_support_iff.1 hz)
          rw [hprod1, one_mul] at hc
          rw [hc, norm_zero]; exact zero_le_one
        · -- Both `dL ≥ 1` and `dR ≥ 1`: `‖α₁ ^ dL - α₂ ^ dR‖ = 1`!
          have hunit : ‖α₁ ^ dL - α₂ ^ dR‖ = 1 := by
            have hlt : ‖α₁ ^ dL‖ < ‖α₂ ^ dR‖ := by
              rw [norm_pow, norm_pow, hα₂, one_pow]
              exact pow_lt_one₀ (norm_nonneg _) hα₁ hL0
            rw [sub_eq_add_neg,
              IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact hlt.ne),
              norm_neg, max_eq_right hlt.le, norm_pow, hα₂, one_pow]
          have hc := congrArg (coeff d) hB_rel
          rw [WildThetaDisc.blockScale, coeff_rescale, hdeg_left, coeff_mul] at hc
          have hmem : (0, d) ∈ Finset.HasAntidiagonal.antidiagonal d :=
            Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add d)
          rw [← Finset.add_sum_erase _ _ hmem] at hc
          have hterm0 : coeff 0 Q * coeff d (WildThetaDisc.blockScale 1 α₂ B) = α₂ ^ dR * coeff d B := by
            rw [coeff_zero_eq_constantCoeff_apply, hQ1, one_mul, WildThetaDisc.blockScale,
              coeff_rescale, hdeg_right]
          rw [hterm0] at hc
          have hdiff : (α₁ ^ dL - α₂ ^ dR) * coeff d B =
              ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (0, d),
                coeff x.1 Q * coeff x.2 (WildThetaDisc.blockScale 1 α₂ B) := by
            linear_combination hc
          have hrhs : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (0, d),
              coeff x.1 Q * coeff x.2 (WildThetaDisc.blockScale 1 α₂ B)‖ ≤ 1 := by
            refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx ↦ ?_
            have hx_ne : x ≠ (0, d) := Finset.ne_of_mem_erase hx
            have hadd : x.1 + x.2 = d :=
              Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_of_mem_erase hx)
            have hx2_lt : x.2 < d := lt_of_le_of_ne (hadd ▸ le_add_self) fun heq ↦ by
              apply hx_ne
              have hx1 : x.1 = 0 := by
                rw [heq] at hadd
                exact add_right_cancel (hadd.trans (zero_add d).symm)
              exact Prod.ext hx1 heq
            rw [norm_mul, WildThetaDisc.blockScale, coeff_rescale, hdeg_right, norm_mul, norm_pow,
              hα₂, one_pow, one_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hAdj x.1)).trans (ih x.2 hx2_lt)
          have hnorm := congrArg norm hdiff
          rw [norm_mul, hunit, one_mul] at hnorm
          rwa [hnorm]

private lemma coeff_killCompl_rescale {p : ℕ} [Fact p.Prime] {J R : Type} (e : J ↪ R)
    (s : R → ℂ_[p]) (F : MvPowerSeries R ℂ_[p]) :
    MvPowerSeries.killCompl e (MvPowerSeries.rescale s F) =
      MvPowerSeries.rescale (s ∘ e) (MvPowerSeries.killCompl e F) := by
  ext d
  simp only [MvPowerSeries.coeff_killCompl, coeff_rescale, Finsupp.prod_embDomain, Function.comp_apply]

private lemma const_killCompl_cp {p : ℕ} [Fact p.Prime] {J R : Type} (e : J ↪ R)
    (F : MvPowerSeries R ℂ_[p]) :
    constantCoeff (MvPowerSeries.killCompl e F) = constantCoeff F := by
  change coeff 0 (MvPowerSeries.killCompl e F) = coeff 0 F
  rw [MvPowerSeries.coeff_killCompl, Finsupp.embDomain_zero]

/-- **Lift `IntegralCoeffs` from `blockPairMixed F e` back to `subsetPairQuotient F A B`.** -/
theorem integral_subsetPairQuotient_of_blockPairMixed
    {p : ℕ} [Fact p.Prime] {R : Type} [Fintype R] [DecidableEq R]
    {F : MvPowerSeries R ℂ_[p]} (hF : constantCoeff F = 1)
    {A B : Finset R} (hAB : Disjoint A B) (e : ↥A ⊕ ↥B ↪ R)
    (heL : ∀ x : ↥A, e (.inl x) = x.1) (heR : ∀ y : ↥B, e (.inr y) = y.1)
    (hB : WildThetaDisc.IntegralCoeffs (WildThetaDisc.blockPairMixed F e)) :
    WildThetaDisc.IntegralCoeffs (WildThetaDisc.subsetPairQuotient F A B) := by
  have hkill : MvPowerSeries.killCompl e (WildThetaDisc.subsetPairQuotient F A B) =
      WildThetaDisc.blockPairMixed F e := by
    have hface_AB : MvPowerSeries.killCompl e (WildThetaDisc.face (A ∪ B) F) =
        MvPowerSeries.killCompl e F := by
      rw [WildThetaDisc.face, coeff_killCompl_rescale]
      have h1 : rescale (1 : ↥A ⊕ ↥B → ℂ_[p]) (MvPowerSeries.killCompl e F) =
          MvPowerSeries.killCompl e F := by rw [rescale_one, RingHom.id_apply]
      refine (congrArg (fun f ↦ rescale f _) (funext fun z ↦ ?_)).trans h1
      cases z with
      | inl x => simp [heL x, x.2]
      | inr y => simp [heR y, y.2]
    have hface_A : MvPowerSeries.killCompl e (WildThetaDisc.face A F) =
        WildThetaDisc.blockScale 1 0 (MvPowerSeries.killCompl e F) := by
      rw [WildThetaDisc.face, coeff_killCompl_rescale, WildThetaDisc.blockScale]
      refine congrArg (fun f ↦ rescale f _) (funext fun z ↦ ?_)
      cases z with
      | inl x => simp [heL x, x.2]
      | inr y => simp [heR y, Finset.disjoint_right.1 hAB y.2]
    have hface_B : MvPowerSeries.killCompl e (WildThetaDisc.face B F) =
        WildThetaDisc.blockScale 0 1 (MvPowerSeries.killCompl e F) := by
      rw [WildThetaDisc.face, coeff_killCompl_rescale, WildThetaDisc.blockScale]
      refine congrArg (fun f ↦ rescale f _) (funext fun z ↦ ?_)
      cases z with
      | inl x => simp [heL x, Finset.disjoint_left.1 hAB x.2]
      | inr y => simp [heR y, y.2]
    have h1_AB : constantCoeff (WildThetaDisc.face A F * WildThetaDisc.face B F) = 1 := by
      simp [WildThetaDisc.face, constantCoeff_rescale_mv, hF]
    have hkill_inv : MvPowerSeries.killCompl e ((WildThetaDisc.face A F * WildThetaDisc.face B F).invOfUnit 1) =
        (MvPowerSeries.killCompl e (WildThetaDisc.face A F * WildThetaDisc.face B F)).invOfUnit 1 := by
      have h1' : constantCoeff (MvPowerSeries.killCompl e (WildThetaDisc.face A F * WildThetaDisc.face B F)) = 1 :=
        (const_killCompl_cp e _).trans h1_AB
      apply (isUnit_iff_constantCoeff.mpr (by rw [h1']; exact isUnit_one)).mul_left_cancel
      rw [← map_mul, mul_invOfUnit _ 1 h1_AB, map_one, mul_invOfUnit _ 1 h1']
    unfold WildThetaDisc.subsetPairQuotient WildThetaDisc.blockPairMixed
    dsimp only
    rw [map_mul, hface_AB, hkill_inv, map_mul, hface_A, hface_B]
  -- `subsetPairQuotient F A B` is supported purely on `A ∪ B = Set.range e`.
  have hface_eq : WildThetaDisc.face (A ∪ B) (WildThetaDisc.subsetPairQuotient F A B) =
      WildThetaDisc.subsetPairQuotient F A B := by
    have hface_idem (S : Finset R) (hS : S ⊆ A ∪ B) :
        WildThetaDisc.face (A ∪ B) (WildThetaDisc.face S F) = WildThetaDisc.face S F := by
      simp only [WildThetaDisc.face, rescale_rescale]
      congr 1; congr 1; funext r
      by_cases hr : r ∈ S
      · have hrAB : r ∈ A ∪ B := hS hr
        simp only [Pi.mul_apply, hr, hrAB, ↓reduceIte, mul_one]
      · simp [hr]
    have h1_AB : constantCoeff (WildThetaDisc.face A F * WildThetaDisc.face B F) = 1 := by
      simp [WildThetaDisc.face, constantCoeff_rescale_mv, hF]
    have hface_inv : WildThetaDisc.face (A ∪ B) ((WildThetaDisc.face A F * WildThetaDisc.face B F).invOfUnit 1) =
        (WildThetaDisc.face A F * WildThetaDisc.face B F).invOfUnit 1 := by
      have hfix : WildThetaDisc.face (A ∪ B) (WildThetaDisc.face A F * WildThetaDisc.face B F) =
          WildThetaDisc.face A F * WildThetaDisc.face B F := by
        rw [WildThetaDisc.face, map_mul]
        exact congrArg₂ (· * ·) (hface_idem A Finset.subset_union_left)
          (hface_idem B Finset.subset_union_right)
      have hmul := congrArg (WildThetaDisc.face (A ∪ B)) (mul_invOfUnit _ 1 h1_AB)
      have hface_mul : WildThetaDisc.face (A ∪ B) ((WildThetaDisc.face A F * WildThetaDisc.face B F) *
            (WildThetaDisc.face A F * WildThetaDisc.face B F).invOfUnit 1) =
          WildThetaDisc.face (A ∪ B) (WildThetaDisc.face A F * WildThetaDisc.face B F) *
            WildThetaDisc.face (A ∪ B) ((WildThetaDisc.face A F * WildThetaDisc.face B F).invOfUnit 1) :=
        map_mul (rescale _) _ _
      have hface_one : WildThetaDisc.face (A ∪ B) (1 : MvPowerSeries R ℂ_[p]) = 1 :=
        map_one (rescale _)
      rw [hface_mul, hface_one, hfix] at hmul
      have hu : IsUnit (WildThetaDisc.face A F * WildThetaDisc.face B F) :=
        isUnit_iff_constantCoeff.2 (h1_AB ▸ isUnit_one)
      exact hu.mul_left_cancel (hmul.trans (mul_invOfUnit _ 1 h1_AB).symm)
    unfold WildThetaDisc.subsetPairQuotient
    rw [WildThetaDisc.face, map_mul]
    exact congrArg₂ (· * ·) (hface_idem (A ∪ B) subset_rfl) hface_inv
  intro d
  by_cases hsupp : ∀ r ∈ d.support, r ∈ A ∪ B
  · -- Pull `d` back along `e : ↥A ⊕ ↥B ↪ R`!
    let d' : ↥A ⊕ ↥B →₀ ℕ := Finsupp.onFinset Finset.univ (fun z ↦ d (e z)) (fun _ _ ↦ Finset.mem_univ _)
    have hd_eq : d'.embDomain e = d := by
      ext r
      by_cases hr : r ∈ Set.range e
      · obtain ⟨z, rfl⟩ := hr
        rw [Finsupp.embDomain_apply_self]
        simp [d']
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ hr]
        by_contra hne
        have hr_mem : r ∈ A ∪ B := hsupp r (Finsupp.mem_support_iff.2 (Ne.symm hne))
        rcases Finset.mem_union.1 hr_mem with hA | hB'
        · exact hr ⟨.inl ⟨r, hA⟩, heL ⟨r, hA⟩⟩
        · exact hr ⟨.inr ⟨r, hB'⟩, heR ⟨r, hB'⟩⟩
    have hcoeff : coeff d (WildThetaDisc.subsetPairQuotient F A B) =
        coeff d' (WildThetaDisc.blockPairMixed F e) := by
      rw [← hkill, MvPowerSeries.coeff_killCompl, hd_eq]
    rw [hcoeff]
    exact hB d'
  · push Not at hsupp
    obtain ⟨r, hr_supp, hr_not⟩ := hsupp
    have hc := congrArg (coeff d) hface_eq
    rw [WildThetaDisc.face, coeff_rescale, Finsupp.prod,
      Finset.prod_eq_zero hr_supp (by simp [hr_not, Finsupp.mem_support_iff.1 hr_supp]), zero_mul] at hc
    rw [← hc, norm_zero]
    exact zero_le_one

/-- For every unramified real place `ς ≠ ς₀` (not lying over `(P.δ)`), `‖ιₚ (ς.embedding (P.δ : k))‖ = 1`
unconditionally for every totally real field `k`. -/
theorem norm_delta_eq_one_of_ne_ramRow
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) [PadicPlace P.d] {ς : InfinitePlace k}
    (hne : ς ≠ P.placeRow s (nonempty_ramRow P s).some.val) :
    ‖ιₚ (ς.embedding (P.δ : k))‖ = 1 := by
  have hle : ‖ιₚ (ς.embedding (P.δ : k))‖ ≤ 1 :=
    norm_le_one_of_isIntegral (ιₚ.comp ς.embedding) P.δ.2
  refine le_antisymm hle (not_lt.1 fun hlt ↦ hne ?_)
  exact infPlace_eq_of_primeBelow_eq_ramifiedPlaceOfDelta P
    (primeBelow_eq_ramifiedPlaceOfDelta_of_norm_lt P hlt)
    (primeBelow_placeRow_eq_ramifiedPlaceOfDelta P s (nonempty_ramRow P s).some.property)

/-- **ZERO-SHRINKING CROSS-BLOCK RESIDUAL FACTORIZATION FOR ALL TOTALLY REAL `k`:**
on ANY `P : Parameters k`, stage `s : ℕ`, and ANY normalized series `F : MvPowerSeries (P.Φ s) ℂ_[P.d]`
(`constantCoeff F = 1`):
from (1) `WildThetaDisc.HasIntegralCube F` and (2) ONE `[P.δ]`-adjunction between the unique ramified
`k`-block `B_ram` (`‖ramQ P s‖ = P.d⁻¹ < 1`) and each unramified `k`-block `B_ς` (`ς ≠ ς₀`,
`‖ιₚ (ς.embedding P.δ)‖ = 1`):
1. `WildThetaDisc.IntegralCoeffs (WildThetaDisc.subsetPairQuotient F B_ram B_unram)` (AT SCALE `1`,
   ZERO SHRINKING!!), and
2. `F = WildThetaDisc.face B_ram F * WildThetaDisc.face B_unram F * WildThetaDisc.subsetPairQuotient F B_ram B_unram`!
Directly discharges Clause (3) of `SignedCharts.HasCanonicalAuxBasis` for every totally real field `k`! -/
theorem integral_twoBlock_residual_of_cube_and_delta_adj
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    {F : MvPowerSeries (P.Φ s) ℂ_[P.d]} (hF : constantCoeff F = 1)
    (hCube : WildThetaDisc.HasIntegralCube F)
    (hDeltaAdj :
      let B_ram : Finset (P.Φ s) := Finset.univ.filter fun τ ↦ ‖ιₚ (Φ τ (P.rE s))‖ < 1
      ∀ (ς : InfinitePlace k) (hne : ς ≠ P.placeRow s (nonempty_ramRow P s).some.val),
        let B_ς : Finset (P.Φ s) := Finset.univ.filter fun τ ↦ P.placeRow s τ = ς
        let e : ↥B_ram ⊕ ↥B_ς ↪ P.Φ s :=
          ⟨Sum.elim Subtype.val Subtype.val, fun u v huv ↦ by
            cases u with
            | inl x => cases v with
              | inl y => exact congrArg Sum.inl (Subtype.ext huv)
              | inr y =>
                have hx := placeRow_eq_of_ram P s (Finset.mem_filter.1 x.2).2 (nonempty_ramRow P s).some.property
                have hy := (Finset.mem_filter.1 y.2).2
                exact absurd (hy.symm.trans ((congrArg (P.placeRow s) huv.symm).trans hx)) hne
            | inr x => cases v with
              | inl y =>
                have hy := placeRow_eq_of_ram P s (Finset.mem_filter.1 y.2).2 (nonempty_ramRow P s).some.property
                have hx := (Finset.mem_filter.1 x.2).2
                exact absurd (hx.symm.trans ((congrArg (P.placeRow s) huv).trans hy)) hne
              | inr y => exact congrArg Sum.inr (Subtype.ext huv)⟩
        WildThetaDisc.IntegralCoeffs
          (WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed F e)
            (ramQ P s) (ιₚ (ς.embedding (P.δ : k))))) :
    let B_ram : Finset (P.Φ s) := Finset.univ.filter fun τ ↦ ‖ιₚ (Φ τ (P.rE s))‖ < 1
    let B_unram : Finset (P.Φ s) := Finset.univ.filter fun τ ↦ ¬‖ιₚ (Φ τ (P.rE s))‖ < 1
    WildThetaDisc.IntegralCoeffs (WildThetaDisc.subsetPairQuotient F B_ram B_unram) ∧
      F = WildThetaDisc.face B_ram F * WildThetaDisc.face B_unram F *
        WildThetaDisc.subsetPairQuotient F B_ram B_unram := by
  classical
  intro B_ram B_unram
  set ς₀ : InfinitePlace k := P.placeRow s (nonempty_ramRow P s).some.val
  let B_of : InfinitePlace k → Finset (P.Φ s) := fun ς ↦ Finset.univ.filter fun τ ↦ P.placeRow s τ = ς
  have hram_eq : B_ram = B_of ς₀ := by
    ext τ
    simp only [B_ram, B_of, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt; exact placeRow_eq_of_ram P s hlt (nonempty_ramRow P s).some.property
    · intro hrow
      rw [P.norm_phi_rE_lt_one_iff_quadChar_eq_zero, hrow]
      exact (P.norm_phi_rE_lt_one_iff_quadChar_eq_zero _).1 (nonempty_ramRow P s).some.property
  have hunram_eq : B_unram = (Finset.univ.erase ς₀).biUnion B_of := by
    ext τ
    simp only [B_unram, B_of, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase]
    constructor
    · intro hnot
      refine ⟨P.placeRow s τ, ⟨fun hrow ↦ hnot ?_, trivial⟩, rfl⟩
      rw [P.norm_phi_rE_lt_one_iff_quadChar_eq_zero, hrow]
      exact (P.norm_phi_rE_lt_one_iff_quadChar_eq_zero _).1 (nonempty_ramRow P s).some.property
    · rintro ⟨ς, ⟨hne, _⟩, hrow⟩ hlt
      exact hne (hrow.symm.trans (placeRow_eq_of_ram P s hlt (nonempty_ramRow P s).some.property))
  have hdisj_of (ς₁ ς₂ : InfinitePlace k) (hne : ς₁ ≠ ς₂) : Disjoint (B_of ς₁) (B_of ς₂) := by
    rw [Finset.disjoint_left]
    intro τ h1 h2
    exact hne (((Finset.mem_filter.1 h1).2).symm.trans (Finset.mem_filter.1 h2).2)
  have hpair_symm (A C : Finset (P.Φ s)) :
      WildThetaDisc.subsetPairQuotient F A C = WildThetaDisc.subsetPairQuotient F C A := by
    simp only [WildThetaDisc.subsetPairQuotient, Finset.union_comm, mul_comm (WildThetaDisc.face A F)]
  have hramQ_lt : ‖ramQ P s‖ < 1 := by
    rw [norm_ramQ P s]
    exact inv_lt_one_of_one_lt₀ (mod_cast P.d_prime.one_lt)
  -- Each individual `(B_ram, B_of ς)` (`ς ≠ ς₀`) is integral at scale `(1, 1)` by `integral_blockPairMixed_of_lt_one_eq_one`!
  have hsingle (ς : InfinitePlace k) (hne : ς ≠ ς₀) :
      WildThetaDisc.IntegralCoeffs (WildThetaDisc.subsetPairQuotient F B_ram (B_of ς)) := by
    have hdisj : Disjoint B_ram (B_of ς) := hram_eq ▸ hdisj_of ς₀ ς hne.symm
    let e : ↥B_ram ⊕ ↥(B_of ς) ↪ P.Φ s :=
      ⟨Sum.elim Subtype.val Subtype.val, fun u v huv ↦ by
        cases u with
        | inl x => cases v with
          | inl y => exact congrArg Sum.inl (Subtype.ext huv)
          | inr y =>
            have hx := placeRow_eq_of_ram P s (Finset.mem_filter.1 x.2).2 (nonempty_ramRow P s).some.property
            have hy := (Finset.mem_filter.1 y.2).2
            exact absurd (hy.symm.trans ((congrArg (P.placeRow s) huv.symm).trans hx)) hne
        | inr x => cases v with
          | inl y =>
            have hy := placeRow_eq_of_ram P s (Finset.mem_filter.1 y.2).2 (nonempty_ramRow P s).some.property
            have hx := (Finset.mem_filter.1 x.2).2
            exact absurd (hx.symm.trans ((congrArg (P.placeRow s) huv).trans hy)) hne
          | inr y => exact congrArg Sum.inr (Subtype.ext huv)⟩
    refine integral_subsetPairQuotient_of_blockPairMixed hF hdisj e (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
    exact integral_blockPairMixed_of_lt_one_eq_one hF e hramQ_lt
      (norm_delta_eq_one_of_ne_ramRow P s hne) (hDeltaAdj ς hne)
  -- Telescope over `S ⊆ Finset.univ.erase ς₀` via `hCube.subsetPairQuotient_union`!
  have htelescope : ∀ S : Finset (InfinitePlace k), ς₀ ∉ S →
      WildThetaDisc.IntegralCoeffs (WildThetaDisc.subsetPairQuotient F B_ram (S.biUnion B_of)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have h0 : WildThetaDisc.face (∅ : Finset (P.Φ s)) F = 1 := by
        ext d; by_cases hd : d = 0
        · simp [hd, WildThetaDisc.face, coeff_rescale, coeff_zero_eq_constantCoeff_apply, hF]
        · obtain ⟨r, hr⟩ := Finsupp.ne_iff.1 hd
          have hr0 : d r ≠ 0 := hr
          rw [WildThetaDisc.face, coeff_rescale, coeff_one, ite_eq_right hd, Finsupp.prod,
            Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hr0) (by simp [hr0]), zero_mul]
      have hBr1 : constantCoeff (WildThetaDisc.face B_ram F) = 1 := by
        simp [WildThetaDisc.face, constantCoeff_rescale_mv, hF]
      have heq1 : WildThetaDisc.subsetPairQuotient F B_ram (∅ : Finset (P.Φ s)) = 1 := by
        simp only [WildThetaDisc.subsetPairQuotient, Finset.union_empty, h0, mul_one,
          mul_invOfUnit _ 1 hBr1]
      rw [Finset.biUnion_empty, heq1]
      intro d; by_cases hd : d = 0 <;> simp [hd, coeff_one]
    | @insert ς S hς ih =>
      intro hς₀_not
      have hne : ς ≠ ς₀ := fun h ↦ hς₀_not (h ▸ Finset.mem_insert_self ς S)
      have hς₀_S : ς₀ ∉ S := fun h ↦ hς₀_not (Finset.mem_insert_of_mem h)
      have hdisj_ςS : Disjoint (B_of ς) (S.biUnion B_of) :=
        (Finset.disjoint_biUnion_right _ _ _).2 fun ς' hς' ↦ hdisj_of ς ς' (fun h ↦ hς (h ▸ hς'))
      have hdisj_ςR : Disjoint (B_of ς) B_ram := hram_eq ▸ hdisj_of ς ς₀ hne
      have hdisj_SR : Disjoint (S.biUnion B_of) B_ram :=
        hram_eq ▸ (Finset.disjoint_biUnion_left _ _ _).2 fun ς' hς' ↦
          hdisj_of ς' ς₀ (fun h ↦ hς₀_S (h ▸ hς'))
      obtain ⟨U, -, hU, -, hUeq⟩ := hCube.subsetPairQuotient_union hF hdisj_ςS hdisj_ςR hdisj_SR
      rw [Finset.biUnion_insert, hpair_symm B_ram, hUeq, hpair_symm (B_of ς), hpair_symm (S.biUnion B_of)]
      have hmul {G H : MvPowerSeries (P.Φ s) ℂ_[P.d]}
          (hG : WildThetaDisc.IntegralCoeffs G) (hH : WildThetaDisc.IntegralCoeffs H) :
          WildThetaDisc.IntegralCoeffs (G * H) := by
        intro d
        rw [coeff_mul]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun pq _ ↦ ?_
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hG pq.1)).trans (hH pq.2)
      exact hmul (hmul hU (hsingle ς hne)) (ih hς₀_S)
  refine ⟨hunram_eq ▸ htelescope (Finset.univ.erase ς₀) (Finset.notMem_erase ς₀ _), ?_⟩
  have hunion : B_ram ∪ B_unram = Finset.univ := by
    ext τ; simp only [B_ram, B_unram, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em _)
  have hface_univ : WildThetaDisc.face (Finset.univ : Finset (P.Φ s)) F = F := by
    simp only [WildThetaDisc.face, Finset.mem_univ, ↓reduceIte]
    change rescale 1 F = F
    rw [rescale_one, RingHom.id_apply]
  have h1_prod : constantCoeff (WildThetaDisc.face B_ram F * WildThetaDisc.face B_unram F) = 1 := by
    simp [WildThetaDisc.face, constantCoeff_rescale_mv, hF]
  unfold WildThetaDisc.subsetPairQuotient
  rw [hunion, hface_univ, mul_comm (WildThetaDisc.face B_ram F * WildThetaDisc.face B_unram F),
    mul_assoc, invOfUnit_mul _ 1 h1_prod, mul_one]

end CrossBlockResidual

end ERH.AuxPrimeRamified

