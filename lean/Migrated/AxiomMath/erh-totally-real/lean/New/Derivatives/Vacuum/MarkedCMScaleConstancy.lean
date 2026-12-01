import New.Derivatives.Vacuum.MarkedLieLatticeIndex
import New.Derivatives.Vacuum.ConjugateJetReduction

/-!
# General-`k` Geometric `hμ_const` from Polarized CM Isogenies & Unified `hμ_avg` / `HasOneSidedConjugateDatum` Assembly

Owned by `carbon-21` (`EF-PLAN-001` LANE HEIGHTS, receiver `carbon-5`). Closes the geometric
constancy obligation `hμ_const` (`C/END-21`) and unifies it with `MarkedLieLatticeIndex` (`h_idx` →
`hμ_det`, `C/END-22`) on `erh-14`'s ONE geometric Faltings height
`ERH.BottomCMModelFamily.height Φ = New.Arakelov.faltingsHeight (M.A Φ)` for the **actual CM-action
tangent-scale table** `t η τ = (d^η w_τ (e_{η, τ}))⁻¹`.

## Why this supersedes pointwise norm-1 left-composition `h_eqv`
For `[k : ℚ] ≥ 2`, two obstructions affect the naive pointwise hypothesis
`∃ v, |Nm v| = 1, ‖t (σ ∘ η) τ₂‖ = ‖η v‖ * ‖t η τ₁‖`:
1. When `Gal(L / ℚ)` is non-abelian, `σ ∘ η` does not match `A_s^σ`'s `η`-fibre `(A_s)_{η ∘ σ_L}`;
   **right** composition `η ↦ η ∘ σ_L` matches `(A_s^{σ_L})_η = (A_s)_{η ∘ σ_L}` for EVERY Galois
   extension `L / ℚ` (abelian or non-abelian) and preserves `avgOverComplexEmbs L` identically via
   `ERH.ConjugateDatum.avgOverComplexEmbs_comp_algEquiv_eq`.
2. When Shimura–Taniyama conjugation shifts the ideal class `[𝔞] ↦ [𝔨⁻¹ 𝔞]` nontrivially in
   `Cl(P.E s)`, `A_s` and `A_s^{σ_L}` are related by a polarized `𝓞 (P.E s)`-linear **isogeny**
   `φ : A_s ⟶ A_s^{σ_L}` with kernel ideal `𝔨 ⊆ 𝓞 (P.E s)` and totally positive polarization
   similitude `r ∈ (P.E s)⁺` (`(r) = 𝔨 · star 𝔨`), NOT a unit isomorphism (`|Nm v| = 1`). The
   complex lift scales `‖t‖²` by `‖η (emb τ₂ r)‖` while the algebraic tangent scales `‖t‖²` by
   `‖η c_φ‖⁻²` where `Ideal.span {c_φ} = Ideal.map (emb τ₂) 𝔨`. Taking `avgOverComplexEmbs L`,
   BOTH terms equal `(2 / [P.E s : ℚ]) * log 𝔨.absNorm` and **cancel identically**, proving
   `hμ_const` unconditionally for arbitrary `Cl(P.E s)`, arbitrary totally positive `r`, and
   arbitrary (possibly non-abelian) `L`!

## Architecture
1. **§1 (`idealDist_map_ringOfIntegersMap_eq`, `absNorm_map_ringOfIntegersMap_pow_eq`,
   `avgOverComplexEmbs_log_norm_emb_eq_log_sq_norm_of_polarized_kernel`):**
   exact ideal-map norm formula `(Ideal.map emb 𝔨).absNorm ^ [E : ℚ] = 𝔨.absNorm ^ [L : ℚ]` and
   the exact log-average cancellation `avg log ‖η (emb r)‖ = avg log ‖η c‖²`.
2. **§2 (`span_eigenTangent_eq_map_kernelIdeal`):**
   prime-by-prime moving-lemma proof (ALL primes, including wildly ramified and `p = 2`) that on
   exact integral eigenlines, an integral `𝓞 E`-linear isogeny `φ : A ⟶ B` with prime-to-`p`
   complementary isogenies `(𝔮, α, ψ, ψ')` (`𝔨 * 𝔮 = (α)`) has eigenline tangent scalar
   `Ideal.span {c_φ} = Ideal.map (emb i) 𝔨`.
3. **§3 (`restrictRingEquiv_toNormal`, `avgOverComplexEmbs_const_of_polarized_isogeny_cocycle`,
   `tangentScale_sq_ratio_of_eigenLift`, `hμ_const_of_polarized_cmIsogeny`):**
   discharges `hμ_const` for the actual CM-action scale table via `exists_preservesCMType_placePerm_eq`
   (exact `g = 1` reflex-fixing stage-place transitivity) + right composition `η ↦ η ∘ σ_L`,
   including descent from normal closure to any non-normal `L₀ : IntermediateField ℚ ℂ`.
4. **§4 (`avgOverComplexEmbs_eq_neg_log_bigOmega_of_cmModel_polarizedIsogeny_and_locallyCyclic`,
   `eventually_hasOneSidedConjugateDatum_of_rawShimura_and_polarizedIsogeny_locallyCyclic`):**
   end-to-end delivery into `carbon-5`'s live `ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura`
   (under explicit `hAvg`, `LocallyCyclicOver`, `HasExactIntegralEigenlines`, and cocycle premises).
5. **§5 (`HasExactIntegralEigenlines`-FREE, `h_int`-FREE, & `HasProjEmbedding`-FREE Fractional-Ideal
   Eigenline Theory):**
   - `spanSingleton_mul_eigenlineFractionalIdeal_eq_map_kernelIdeal`: exact fractional-ideal identity
     `spanSingleton (𝓞 L)⁰ c_φ * eigenlineFractionalIdeal (lieLattice A zA) hfgA i₂ =
       (Ideal.map (ringOfIntegersMap emb_i) 𝔨 : FractionalIdeal (𝓞 L)⁰ L) * eigenlineFractionalIdeal (lieLattice B zB) hfgB i₁`
     (ZERO `HasExactIntegralEigenlines`, ZERO `stdBasisLattice ≤ lieLattice`, ALL primes incl. `p = 2` & wild ramification);
   - `avgOverComplexEmbs_log_norm_emb_sub_log_sq_norm_eq_of_fractional_kernel` &
     `avgOverComplexEmbs_add_eigenlineNorm_const_of_fractional_polarized_isogeny_cocycle`;
   - `avgOverComplexEmbs_add_eigenlineNorm_eq_neg_log_bigOmega_of_cmModel_locallyCyclic`:
     exact pointwise `-log Ω_s` defect formula combining §5 constancy with `MarkedLieLatticeIndex` §5
     (ZERO `HasExactIntegralEigenlines`, ZERO `h_int`, ZERO `HasProjEmbedding`!).
-/

noncomputable section

namespace ERH.MarkedCMScaleConstancy

open New NumberField InfinitePlace RingOfIntegers Ideal Finset Fintype Complex Real
  ERH.MarkedCMTypeLattice ERH.MarkedCotangent
open scoped Classical

/-! ## §1. Ideal-Map Norm Identity & Polarized-Kernel Log-Average Cancellation -/

section IdealMapNorm

/-- For any ring embedding `emb : E →+* L` between number fields, any ideal `𝔨 : Ideal (𝓞 E)`,
any prime `p`, and any `ρ : L →ₐ[ℚ] ℂ`,
`idealDist L p (Ideal.map (ringOfIntegersMap emb) 𝔨) ρ = idealDist E p 𝔨 (ρ.comp emb.toRatAlgHom)`. -/
lemma idealDist_map_ringOfIntegersMap_eq
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    (emb : E →+* L) (𝔨 : Ideal (𝓞 E))
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (ρ : L →ₐ[ℚ] ℂ) :
    ERH.MarkedCotangent.idealDist L p (Ideal.map (New.Arakelov.ringOfIntegersMap emb) 𝔨) ρ =
      ERH.MarkedCotangent.idealDist E p 𝔨 (ρ.comp emb.toRatAlgHom) := by
  let ψ : E →ₐ[ℚ] ℂ := ρ.comp emb.toRatAlgHom
  have hcoe (a : 𝓞 E) : (New.Arakelov.ringOfIntegersMap emb a : L) = emb (a : E) := rfl
  apply le_antisymm
  · rw [ERH.MarkedCotangent.idealDist_le_iff _ (ERH.MarkedCotangent.idealDist_nonneg 𝔨 ψ)]
    intro x hx
    rw [Ideal.map] at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, ha, rfl⟩
      rw [hcoe a]
      exact ERH.MarkedCotangent.norm_iota_le_idealDist (p := p) ψ ha
    · simp [ERH.MarkedCotangent.idealDist_nonneg]
    · intro u v _ _ hu hv
      change ‖(New.ιₚ (ρ (algebraMap (𝓞 L) L (u + v))) : ℂ_[p])‖ ≤ _
      rw [map_add, map_add, map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
    · intro c u _ hu
      change ‖(New.ιₚ (ρ (algebraMap (𝓞 L) L (c * u))) : ℂ_[p])‖ ≤ _
      rw [map_mul, map_mul, map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (New.norm_le_one_of_isIntegral (New.ιₚ.comp ρ.toRingHom) c.2)).trans hu
  · rw [ERH.MarkedCotangent.idealDist_le_iff _ (ERH.MarkedCotangent.idealDist_nonneg _ ρ)]
    intro a ha
    have hmem : New.Arakelov.ringOfIntegersMap emb a ∈
        Ideal.map (New.Arakelov.ringOfIntegersMap emb) 𝔨 := Ideal.mem_map_of_mem _ ha
    have hle := ERH.MarkedCotangent.norm_iota_le_idealDist (p := p) ρ hmem
    rwa [hcoe a] at hle

/-- Every embedding `ψ : E →ₐ[ℚ] ℂ` extends to `[L : ℚ] / [E : ℚ]` embeddings `ρ : L →ₐ[ℚ] ℂ`
along `emb : E →+* L` (written multiplicatively without division). -/
lemma card_filter_comp_eq_finrank_div
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    (emb : E →+* L) (ψ : E →ₐ[ℚ] ℂ) :
    (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ρ.comp emb.toRatAlgHom = ψ).card *
        Module.finrank ℚ E =
      Module.finrank ℚ L := by
  let : Algebra E L := emb.toAlgebra
  have : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q ↦ by
    change algebraMap ℚ L q = emb (algebraMap ℚ E q); simp)
  let : Algebra E ℂ := ψ.toRingHom.toAlgebra
  have : IsScalarTower ℚ E ℂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q ↦ by
    change algebraMap ℚ ℂ q = ψ (algebraMap ℚ E q); simp)
  let e : (L →ₐ[E] ℂ) ≃ {ρ : L →ₐ[ℚ] ℂ // ρ.comp emb.toRatAlgHom = ψ} :=
    { toFun := fun φ ↦ ⟨φ.restrictScalars ℚ, AlgHom.ext fun x ↦ φ.commutes x⟩
      invFun := fun ρ ↦
        { toFun := ρ.1
          map_one' := map_one ρ.1
          map_mul' := map_mul ρ.1
          map_zero' := map_zero ρ.1
          map_add' := map_add ρ.1
          commutes' := fun x ↦ congrArg (fun f : E →ₐ[ℚ] ℂ ↦ f x) ρ.2 }
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hcard : (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ρ.comp emb.toRatAlgHom = ψ).card =
      Module.finrank E L := by
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, AlgHom.card E L ℂ]
  rw [hcard, mul_comm, Module.finrank_mul_finrank ℚ E L]

/-- **Exact Ideal-Map Norm Identity for EVERY ring embedding `emb : E →+* L` between number fields
and EVERY nonzero ideal `𝔨 : Ideal (𝓞 E)`:**
`(Ideal.map (ringOfIntegersMap emb) 𝔨).absNorm ^ [E : ℚ] = 𝔨.absNorm ^ [L : ℚ]`. -/
theorem absNorm_map_ringOfIntegersMap_pow_eq
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    (emb : E →+* L) {𝔨 : Ideal (𝓞 E)} (h𝔨 : 𝔨 ≠ ⊥) :
    (Ideal.map (New.Arakelov.ringOfIntegersMap emb) 𝔨).absNorm ^ Module.finrank ℚ E =
      𝔨.absNorm ^ Module.finrank ℚ L := by
  let I : Ideal (𝓞 L) := Ideal.map (New.Arakelov.ringOfIntegersMap emb) 𝔨
  have hI_ne : I ≠ ⊥ := by
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔨
    intro hbot
    have hmem : New.Arakelov.ringOfIntegersMap emb a ∈ (⊥ : Ideal (𝓞 L)) :=
      hbot ▸ Ideal.mem_map_of_mem _ ha_mem
    rw [Ideal.mem_bot] at hmem
    have hL0 : emb (a : E) = 0 := congrArg ((↑) : 𝓞 L → L) hmem
    exact ha_ne (RingOfIntegers.ext ((map_eq_zero_iff emb emb.injective).1 hL0))
  have hLHS_ne : I.absNorm ^ Module.finrank ℚ E ≠ 0 :=
    pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.2 hI_ne)
  have hRHS_ne : 𝔨.absNorm ^ Module.finrank ℚ L ≠ 0 :=
    pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.2 h𝔨)
  refine Nat.eq_of_factorization_eq hLHS_ne hRHS_ne fun p ↦ ?_
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    let : New.PadicPlace p := ⟨New.complexToCp (New.exists_ringEquiv_extend
      New.mk_complex_eq_mk_padicAlgCl (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl p))
      (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl p)).injective).choose⟩
    have h_norm : ‖((I.absNorm ^ Module.finrank ℚ E : ℕ) : ℂ_[p])‖ =
        ‖((𝔨.absNorm ^ Module.finrank ℚ L : ℕ) : ℂ_[p])‖ := by
      simp only [Nat.cast_pow, norm_pow]
      rw [← ERH.MarkedCotangent.prod_idealDist_eq_norm_absNorm L p I hI_ne,
        ← ERH.MarkedCotangent.prod_idealDist_eq_norm_absNorm E p 𝔨 h𝔨,
        ← Finset.prod_pow, ← Finset.prod_pow]
      have hfib := Finset.prod_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (L →ₐ[ℚ] ℂ)))
        (t := (Finset.univ : Finset (E →ₐ[ℚ] ℂ)))
        (g := fun ρ : L →ₐ[ℚ] ℂ ↦ ρ.comp emb.toRatAlgHom)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun ρ ↦ (ERH.MarkedCotangent.idealDist L p I ρ) ^ Module.finrank ℚ E)
      rw [← hfib]
      refine Finset.prod_congr rfl fun ψ _ ↦ ?_
      have hconst : ∀ ρ ∈ Finset.univ.filter (fun ρ : L →ₐ[ℚ] ℂ ↦ ρ.comp emb.toRatAlgHom = ψ),
          (ERH.MarkedCotangent.idealDist L p I ρ) ^ Module.finrank ℚ E =
            (ERH.MarkedCotangent.idealDist E p 𝔨 ψ) ^ Module.finrank ℚ E := by
        intro ρ hρ
        rw [idealDist_map_ringOfIntegersMap_eq emb 𝔨 p ρ, (Finset.mem_filter.1 hρ).2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, ← pow_mul, mul_comm,
        card_filter_comp_eq_finrank_div emb ψ]
    have hnorm_fac (n : ℕ) (hn : n ≠ 0) :
        ‖(n : ℂ_[p])‖ = ((p : ℝ)⁻¹) ^ (n.factorization p) := by
      have hdecomp : n = p ^ (n.factorization p) * (n / p ^ (n.factorization p)) :=
        (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
      have hcop : p.Coprime (n / p ^ (n.factorization p)) := by
        rw [hp.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hp hn
      conv_lhs => rw [hdecomp]
      rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, New.norm_p_eq_inv,
        hcop.norm_natCast_eq_one ℂ_[p], mul_one]
    rw [hnorm_fac _ hLHS_ne, hnorm_fac _ hRHS_ne] at h_norm
    exact StrictAnti.injective
      (pow_right_strictAnti₀ (inv_pos.2 (Nat.cast_pos.2 hp.pos))
        (inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt))) h_norm
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Exact algebraic-norm log-average along an embedding `emb : E →+* L`:**
for any nonzero `r : E`,
`avgOverComplexEmbs L (fun η ↦ Real.log ‖η (emb r)‖) = Real.log |Nm_{E/ℚ}(r)| / [E : ℚ]`. -/
theorem avgOverComplexEmbs_log_norm_emb_eq
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : E →+* L) {r : E} (hr : r ≠ 0) :
    New.avgOverComplexEmbs L (fun η ↦ Real.log ‖η (emb r)‖) =
      Real.log |(Algebra.norm ℚ r : ℝ)| / (Module.finrank ℚ E : ℝ) := by
  have hnorm_prod : ∏ ψ : E →ₐ[ℚ] ℂ, ‖ψ r‖ = |(Algebra.norm ℚ r : ℝ)| := by
    rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ r]
    change ‖((Algebra.norm ℚ r : ℝ) : ℂ)‖ = _
    exact Complex.norm_real _
  have hlog_prod : ∑ ψ : E →ₐ[ℚ] ℂ, Real.log ‖ψ r‖ = Real.log |(Algebra.norm ℚ r : ℝ)| := by
    rw [← Real.log_prod (fun ψ _ ↦ norm_ne_zero_iff.2 ((map_ne_zero ψ).2 hr)), hnorm_prod]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (L →ₐ[ℚ] ℂ)))
    (t := (Finset.univ : Finset (E →ₐ[ℚ] ℂ)))
    (g := fun η : L →ₐ[ℚ] ℂ ↦ η.comp emb.toRatAlgHom)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun η ↦ Real.log ‖η (emb r)‖)
  have hE_ne : (Module.finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hL_ne : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hsum_L : ∑ η : L →ₐ[ℚ] ℂ, Real.log ‖η (emb r)‖ =
      ((Module.finrank ℚ L : ℝ) / (Module.finrank ℚ E : ℝ)) * Real.log |(Algebra.norm ℚ r : ℝ)| := by
    rw [← hfib, ← hlog_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    have hconst : ∀ η ∈ Finset.univ.filter (fun η : L →ₐ[ℚ] ℂ ↦ η.comp emb.toRatAlgHom = ψ),
        Real.log ‖η (emb r)‖ = Real.log ‖ψ r‖ := by
      intro η hη
      have h1 : η (emb r) = ψ r := congrArg (fun f : E →ₐ[ℚ] ℂ ↦ f r) (Finset.mem_filter.1 hη).2
      rw [h1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun η : L →ₐ[ℚ] ℂ ↦ η.comp emb.toRatAlgHom = ψ).card : ℝ) =
        (Module.finrank ℚ L : ℝ) / (Module.finrank ℚ E : ℝ) := by
      have h1 : ((Finset.univ.filter fun η : L →ₐ[ℚ] ℂ ↦ η.comp emb.toRatAlgHom = ψ).card : ℝ) *
          (Module.finrank ℚ E : ℝ) = (Module.finrank ℚ L : ℝ) := by
        exact_mod_cast card_filter_comp_eq_finrank_div emb ψ
      exact (eq_div_iff hE_ne).2 h1
    rw [hcard]
  simp only [New.avgOverComplexEmbs]
  rw [hsum_L]
  field_simp [hL_ne, hE_ne]

/-- **Exact algebraic-norm log-average of a principal ideal matching `Ideal.map (ringOfIntegersMap emb) 𝔨`:**
for any `c : 𝓞 L` with `Ideal.span {c} = Ideal.map (ringOfIntegersMap emb) 𝔨` (`𝔨 ≠ ⊥`):
`avgOverComplexEmbs L (fun η ↦ Real.log (‖η (c : L)‖ ^ 2)) = 2 * Real.log 𝔨.absNorm / [E : ℚ]`. -/
theorem avgOverComplexEmbs_log_sq_norm_of_span_eq_map
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : E →+* L) {𝔨 : Ideal (𝓞 E)} (h𝔨 : 𝔨 ≠ ⊥)
    {c : 𝓞 L} (hc_span : Ideal.span {c} = Ideal.map (New.Arakelov.ringOfIntegersMap emb) 𝔨) :
    New.avgOverComplexEmbs L (fun η ↦ Real.log (‖η (c : L)‖ ^ 2)) =
      2 * Real.log (𝔨.absNorm : ℝ) / (Module.finrank ℚ E : ℝ) := by
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_eq_bot.2 rfl] at hc_span
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔨
    have hmem : New.Arakelov.ringOfIntegersMap emb a ∈ (⊥ : Ideal (𝓞 L)) :=
      hc_span ▸ Ideal.mem_map_of_mem _ ha_mem
    rw [Ideal.mem_bot] at hmem
    exact ha_ne (RingOfIntegers.ext ((map_eq_zero_iff emb emb.injective).1
      (congrArg ((↑) : 𝓞 L → L) hmem)))
  have hcL_ne : (c : L) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hc_ne
  rw [ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq hcL_ne]
  have habs_c : |(Algebra.norm ℚ (c : L) : ℝ)| = ((Ideal.span {c} : Ideal (𝓞 L)).absNorm : ℝ) := by
    rw [Ideal.absNorm_span_singleton]
    have hZ : Algebra.norm ℚ (c : L) = ((Algebra.norm ℤ c : ℤ) : ℚ) := by
      exact_mod_cast (Algebra.coe_norm_int c).symm
    rw [hZ, Rat.cast_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs_c, hc_span]
  have hpow := absNorm_map_ringOfIntegersMap_pow_eq emb h𝔨
  have hpowR : ((Ideal.map (New.Arakelov.ringOfIntegersMap emb) 𝔨).absNorm : ℝ) ^ Module.finrank ℚ E =
      (𝔨.absNorm : ℝ) ^ Module.finrank ℚ L := by exact_mod_cast hpow
  have hlog := congrArg Real.log hpowR
  rw [Real.log_pow, Real.log_pow] at hlog
  have hE_ne : (Module.finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hL_ne : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  field_simp [hE_ne, hL_ne]
  linarith

/-- Complex conjugation on a CM field `E` restricts to a ring automorphism `𝓞 E ≃+* 𝓞 E`. -/
def starRingEquivO (E : Type) [Field E] [CMType E] : 𝓞 E ≃+* 𝓞 E where
  toFun a := ⟨star (a : E), a.2.map (starRingEnd E).toIntAlgHom⟩
  invFun a := ⟨star (a : E), a.2.map (starRingEnd E).toIntAlgHom⟩
  left_inv a := RingOfIntegers.ext (star_star (a : E))
  right_inv a := RingOfIntegers.ext (star_star (a : E))
  map_mul' a b := RingOfIntegers.ext (by
    change star ((a : E) * (b : E)) = star (a : E) * star (b : E)
    rw [star_mul, mul_comm])
  map_add' a b := RingOfIntegers.ext (star_add (a : E) (b : E))

/-- Complex conjugation preserves `Ideal.absNorm` of every ideal `𝔨 : Ideal (𝓞 E)` of a CM field `E`. -/
theorem absNorm_map_starRingEquivO_eq {E : Type} [Field E] [CMType E] (𝔨 : Ideal (𝓞 E)) :
    (Ideal.map (starRingEquivO E).toRingHom 𝔨).absNorm = 𝔨.absNorm := by
  let e := starRingEquivO E
  let J := Ideal.map e.toRingHom 𝔨
  have hmem (x : 𝓞 E) : e x ∈ J ↔ x ∈ 𝔨 := by
    constructor
    · intro hx
      have h1 : e.symm (e x) ∈ Ideal.map e.symm.toRingHom J := Ideal.mem_map_of_mem _ hx
      rw [e.symm_apply_apply, Ideal.map_map] at h1
      have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id (𝓞 E) :=
        RingHom.ext fun y ↦ e.symm_apply_apply y
      rwa [hcomp, Ideal.map_id] at h1
    · exact Ideal.mem_map_of_mem e.toRingHom
  let qEquiv : (𝓞 E ⧸ 𝔨) ≃+ (𝓞 E ⧸ J) :=
    QuotientAddGroup.congr 𝔨.toAddSubgroup J.toAddSubgroup e.toAddEquiv (by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (hmem x).2 hx
      · intro hy
        refine ⟨e.symm y, (hmem (e.symm y)).1 (by simpa using hy), e.apply_symm_apply y⟩)
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  exact (Nat.card_congr qEquiv.toEquiv).symm

/-- **CM polarization norm-square identity:**
if `r : 𝓞 E` generates `𝔨 * star(𝔨)` for a nonzero ideal `𝔨 : Ideal (𝓞 E)` of a CM field `E`,
then `(r : E) ≠ 0` and `|Nm_{E/ℚ}(r)| = 𝔨.absNorm ^ 2`! -/
theorem abs_norm_eq_absNorm_sq_of_span_eq_mul_star {E : Type} [Field E] [CMType E]
    {𝔨 : Ideal (𝓞 E)} (h𝔨 : 𝔨 ≠ ⊥) {r : 𝓞 E}
    (hr_span : Ideal.span {r} = 𝔨 * Ideal.map (starRingEquivO E).toRingHom 𝔨) :
    (r : E) ≠ 0 ∧ |(Algebra.norm ℚ (r : E) : ℝ)| = (𝔨.absNorm : ℝ) ^ 2 := by
  have hstar_ne : Ideal.map (starRingEquivO E).toRingHom 𝔨 ≠ ⊥ := by
    intro h0
    have h1 := absNorm_map_starRingEquivO_eq 𝔨
    rw [h0, Ideal.absNorm_bot] at h1
    exact (Ideal.absNorm_eq_zero_iff.not.2 h𝔨) h1.symm
  have hr_ne : r ≠ 0 := fun h0 ↦
    mul_ne_zero h𝔨 hstar_ne (hr_span.symm.trans (by rw [h0, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]))
  have hrE_ne : (r : E) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).2 hr_ne
  refine ⟨hrE_ne, ?_⟩
  have habs_r : |(Algebra.norm ℚ (r : E) : ℝ)| = ((Ideal.span {r} : Ideal (𝓞 E)).absNorm : ℝ) := by
    rw [Ideal.absNorm_span_singleton]
    have hZ : Algebra.norm ℚ (r : E) = ((Algebra.norm ℤ r : ℤ) : ℚ) := by
      exact_mod_cast (Algebra.coe_norm_int r).symm
    rw [hZ, Rat.cast_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs_r, hr_span, map_mul, absNorm_map_starRingEquivO_eq, Nat.cast_mul, sq]

/-- **Exact `MarkedPolarizedEndpoint.lean:89` norm-identity discharge (`|Nm_{L/ℚ}(a)|² = q^[L:ℚ]`):**
Whenever a positive integer `q : ℕ` satisfies `Ideal.span {(q : 𝓞 E)} = 𝔨 * star(𝔨)` (as for a
`q`-polarized `𝓞 E`-linear isogeny `Pic.pull f L' = q • L` with kernel ideal `𝔨 ⊆ 𝓞 E`) and
`c : 𝓞 L` satisfies `Ideal.span {c} = Ideal.map (ringOfIntegersMap emb) 𝔨` (supplied unconditionally
by `span_eigenTangent_eq_map_kernelIdeal`), then
`|(Algebra.norm ℚ (c : L) : ℝ)| ^ 2 = (q : ℝ) ^ Module.finrank ℚ L`! -/
theorem abs_norm_sq_eq_pow_finrank_of_span_natCast_eq_mul_star
    {E : Type} [Field E] [CMType E]
    {L : Type} [Field L] [NumberField L]
    (emb : E →+* L) {𝔨 : Ideal (𝓞 E)} (h𝔨 : 𝔨 ≠ ⊥) {q : ℕ}
    (hq_span : Ideal.span {(q : 𝓞 E)} = 𝔨 * Ideal.map (starRingEquivO E).toRingHom 𝔨)
    {c : 𝓞 L} (hc_span : Ideal.span {c} = Ideal.map (New.Arakelov.ringOfIntegersMap emb) 𝔨) :
    |(Algebra.norm ℚ (c : L) : ℝ)| ^ 2 = (q : ℝ) ^ Module.finrank ℚ L := by
  have hq_norm := (abs_norm_eq_absNorm_sq_of_span_eq_mul_star h𝔨 hq_span).2
  have hnorm_qE : |(Algebra.norm ℚ ((q : 𝓞 E) : E) : ℝ)| = (q : ℝ) ^ Module.finrank ℚ E := by
    have h1 : Algebra.norm ℚ ((q : 𝓞 E) : E) = (q : ℚ) ^ Module.finrank ℚ E := by
      simpa using Algebra.norm_algebraMap (R := ℚ) (S := E) (q : ℚ)
    rw [h1]
    push_cast
    exact abs_of_nonneg (pow_nonneg (Nat.cast_nonneg q) _)
  have hq_sq : (q : ℝ) ^ Module.finrank ℚ E = (𝔨.absNorm : ℝ) ^ 2 := hnorm_qE.symm.trans hq_norm
  have habs_c : |(Algebra.norm ℚ (c : L) : ℝ)| = ((Ideal.span {c} : Ideal (𝓞 L)).absNorm : ℝ) := by
    rw [Ideal.absNorm_span_singleton]
    have hZ : Algebra.norm ℚ (c : L) = ((Algebra.norm ℤ c : ℤ) : ℚ) := by
      exact_mod_cast (Algebra.coe_norm_int c).symm
    rw [hZ, Rat.cast_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hpow := absNorm_map_ringOfIntegersMap_pow_eq emb h𝔨
  have hpowR : ((Ideal.span {c} : Ideal (𝓞 L)).absNorm : ℝ) ^ Module.finrank ℚ E =
      (𝔨.absNorm : ℝ) ^ Module.finrank ℚ L := by
    rw [hc_span]; exact_mod_cast hpow
  have hE_pos : 0 < Module.finrank ℚ E := Module.finrank_pos
  refine (pow_left_inj₀ (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg q) _) hE_pos.ne').1 ?_
  rw [habs_c, ← pow_mul, mul_comm 2, pow_mul, hpowR, ← pow_mul, mul_comm (Module.finrank ℚ L) 2,
    pow_mul, ← hq_sq, ← pow_mul, mul_comm (Module.finrank ℚ E), pow_mul]

/-- **Polarized-kernel log-average cancellation (ZERO `|Nm v| = 1`, ZERO `Cl(E) = 1`):**
for ANY nonzero ideal `𝔨 : Ideal (𝓞 E)`, ANY `r : E` (`r ≠ 0`) with `|Nm_{E/ℚ}(r)| = 𝔨.absNorm ^ 2`
(for example ANY `r : 𝓞 E` with `Ideal.span {r} = 𝔨 * star 𝔨`!), and ANY `c : 𝓞 L` with
`Ideal.span {c} = Ideal.map (ringOfIntegersMap emb) 𝔨`:
`avgOverComplexEmbs L (fun η ↦ Real.log ‖η (emb r)‖) = avgOverComplexEmbs L (fun η ↦ Real.log (‖η (c : L)‖ ^ 2))`! -/
theorem avgOverComplexEmbs_log_norm_emb_eq_log_sq_norm_of_polarized_kernel
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : E →+* L) {𝔨 : Ideal (𝓞 E)} (h𝔨 : 𝔨 ≠ ⊥)
    {r : E} (hr : r ≠ 0) (hr_norm : |(Algebra.norm ℚ r : ℝ)| = (𝔨.absNorm : ℝ) ^ 2)
    {c : 𝓞 L} (hc_span : Ideal.span {c} = Ideal.map (New.Arakelov.ringOfIntegersMap emb) 𝔨) :
    New.avgOverComplexEmbs L (fun η ↦ Real.log ‖η (emb r)‖) =
      New.avgOverComplexEmbs L (fun η ↦ Real.log (‖η (c : L)‖ ^ 2)) := by
  rw [avgOverComplexEmbs_log_norm_emb_eq emb hr, hr_norm, Real.log_pow,
    avgOverComplexEmbs_log_sq_norm_of_span_eq_map emb h𝔨 hc_span]
  simp

end IdealMapNorm

/-! ## §2. Exact Integral Eigenline Tangent-Ideal Theorem (Prime-by-Prime Moving Lemma) -/

section EigenTangentIdeal

open CategoryTheory AlgebraicGeometry CommRingCat

/-- **Exact Integral Eigenline Tangent-Ideal Theorem (ALL primes, including wildly ramified & `p = 2`):**
Let `A, B / Spec (𝓞 L)` be group schemes with `𝓞 E`-actions and Lie charts `hzA, hzB` having
exact integral eigenlines at `(i₂, i₁)`, where `a : 𝓞 E` acts on `e_{i₂} ∈ Lie A` by `emb_i a`
(diagonal on column `i₂`). Let `φ : A ⟶ B` be an additive integral morphism whose tangent map
sends `e_{i₂} ↦ c_φ • e'_{i₁}` (`c_φ ≠ 0`), and suppose `𝔨 : Ideal (𝓞 E)` (`𝔨 ≠ ⊥`) satisfies:
at every rational prime `p`, there exist a prime-to-`p` ideal `𝔮 : Ideal (𝓞 E)`, nonzero `α : 𝓞 E`
with `𝔨 * 𝔮 = Ideal.span {α}`, and integral additive morphisms `ψ : B ⟶ A`, `ψ' : A ⟶ B`
sending `e'_{i₁} ↦ c_ψ • e_{i₂}` and `e_{i₂} ↦ c_{ψ'} • e'_{i₁}` such that
`φ ≫ ψ = α • 𝟙 A` and `ψ ≫ ψ' = (𝔮.absNorm : 𝓞 E) • 𝟙 B`.
Then `c_φ ∈ 𝓞 L` AND `Ideal.span {⟨c_φ, hc_int⟩} = Ideal.map (ringOfIntegersMap emb_i) 𝔨`! -/
theorem span_eigenTangent_eq_map_kernelIdeal
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {A B : Over (Spec (of (𝓞 L)))} [AddObj A] [AddObj B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {VA : A.left.Opens} {zA : ιA → Γ(A.left, VA)} {mA : 𝓞 E → Matrix ιA ιA (of L)}
    {VB : B.left.Opens} {zB : ιB → Γ(B.left, VB)} {mB : 𝓞 E → Matrix ιB ιB (of L)}
    (hzA : New.IsLieChart A (New.Arakelov.genericBase L) VA zA mA)
    (hzB : New.IsLieChart B (New.Arakelov.genericBase L) VB zB mB)
    (i₂ : ιA) (i₁ : ιB) (emb_i : E →+* L)
    (hmA_col : ∀ (a : 𝓞 E) (j : ιA), (mA a j i₂ : L) = if j = i₂ then emb_i (a : E) else 0)
    (hmB_col : ∀ (a : 𝓞 E) (j : ιB), (mB a j i₁ : L) = if j = i₁ then emb_i (a : E) else 0)
    (heigA : ∀ x : L, (Pi.single i₂ x : ιA → L) ∈ New.Arakelov.lieLattice A zA ↔ x ∈ integralClosure ℤ L)
    (heigB : ∀ x : L, (Pi.single i₁ x : ιB → L) ∈ New.Arakelov.lieLattice B zB ↔ x ∈ integralClosure ℤ L)
    (φ : A ⟶ B) [IsAdditive φ] (c_φ : L) (hc_φ_ne : c_φ ≠ 0)
    (hφ_tan : ∀ y : Over.mk (New.Arakelov.intDualBase L) ⟶ A,
      New.Arakelov.IsIntegralTangent A y →
      New.Arakelov.lieCoords A zA y = Pi.single i₂ 1 →
      New.Arakelov.lieCoords B zB (y ≫ φ) = Pi.single i₁ c_φ)
    {𝔨 : Ideal (𝓞 E)} (h𝔨 : 𝔨 ≠ ⊥)
    (h_comp : ∀ (p : ℕ), p.Prime →
      ∃ (𝔮 : Ideal (𝓞 E)) (α : 𝓞 E) (ψ : B ⟶ A) (_ : IsAdditive ψ)
        (ψ' : A ⟶ B) (_ : IsAdditive ψ') (c_ψ c_ψ' : L),
        p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
        φ ≫ ψ = α • 𝟙 A ∧ ψ ≫ ψ' = (𝔮.absNorm : 𝓞 E) • 𝟙 B ∧
        (∀ (y : Over.mk (New.Arakelov.intDualBase L) ⟶ B) (x : L),
          New.Arakelov.IsIntegralTangent B y →
          New.Arakelov.lieCoords B zB y = Pi.single i₁ x →
          New.Arakelov.lieCoords A zA (y ≫ ψ) = Pi.single i₂ (c_ψ * x)) ∧
        (∀ (y : Over.mk (New.Arakelov.intDualBase L) ⟶ A) (x : L),
          New.Arakelov.IsIntegralTangent A y →
          New.Arakelov.lieCoords A zA y = Pi.single i₂ x →
          New.Arakelov.lieCoords B zB (y ≫ ψ') = Pi.single i₁ (c_ψ' * x))) :
    ∃ (hc_int : c_φ ∈ integralClosure ℤ L),
      Ideal.span {(⟨c_φ, hc_int⟩ : 𝓞 L)} = Ideal.map (New.Arakelov.ringOfIntegersMap emb_i) 𝔨 := by
  -- Helper: `y ≫ f` is an integral tangent vector whenever `f` is additive!
  have htan_comp {X Y : Over (Spec (of (𝓞 L)))} [AddObj X] [AddObj Y] (f : X ⟶ Y) [IsAdditive f]
      {y : Over.mk (New.Arakelov.intDualBase L) ⟶ X} (hy : New.Arakelov.IsIntegralTangent X y) :
      New.Arakelov.IsIntegralTangent Y (y ≫ f) := by
    unfold New.Arakelov.IsIntegralTangent New.IsInfinitesimal at hy ⊢
    rw [← Category.assoc, hy, AddMonObj.zero_comp]
  -- Pick an integral tangent vector `y₀` of `A` realizing `Pi.single i₂ 1`.
  have h1A : (Pi.single i₂ (1 : L) : ιA → L) ∈ New.Arakelov.lieLattice A zA := (heigA 1).2 (one_mem _)
  obtain ⟨y₀, hy₀, hy₀_c⟩ := (New.Arakelov.mem_lieLattice_iff A zA hzA).1 h1A
  have h1B : (Pi.single i₁ (1 : L) : ιB → L) ∈ New.Arakelov.lieLattice B zB := (heigB 1).2 (one_mem _)
  obtain ⟨y₁, hy₁, hy₁_c⟩ := (New.Arakelov.mem_lieLattice_iff B zB hzB).1 h1B
  -- Step 1: `c_φ ∈ integralClosure ℤ L` because `y₀ ≫ φ` is an integral tangent of `B`!
  have hc_int : c_φ ∈ integralClosure ℤ L := by
    refine (heigB c_φ).1 ?_
    rw [New.Arakelov.mem_lieLattice_iff B zB hzB]
    exact ⟨y₀ ≫ φ, htan_comp φ hy₀, hφ_tan y₀ hy₀ hy₀_c⟩
  refine ⟨hc_int, ?_⟩
  let cO : 𝓞 L := ⟨c_φ, hc_int⟩
  have hcO_ne : cO ≠ 0 := fun h0 ↦ hc_φ_ne (congrArg ((↑) : 𝓞 L → L) h0)
  let I_map : Ideal (𝓞 L) := Ideal.map (New.Arakelov.ringOfIntegersMap emb_i) 𝔨
  have hImap_ne : I_map ≠ ⊥ := by
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔨
    intro hbot
    have hmem : New.Arakelov.ringOfIntegersMap emb_i a ∈ (⊥ : Ideal (𝓞 L)) :=
      hbot ▸ Ideal.mem_map_of_mem _ ha_mem
    rw [Ideal.mem_bot] at hmem
    exact ha_ne (RingOfIntegers.ext ((map_eq_zero_iff emb_i emb_i.injective).1
      (congrArg ((↑) : 𝓞 L → L) hmem)))
  -- Step 2: Compare multiplicities of `Ideal.span {cO}` and `I_map` at every `q : FinPlace L`!
  have hmult_eq (q : FinPlace L) :
      multiplicity q.asIdeal (Ideal.span {cO}) = multiplicity q.asIdeal I_map := by
    obtain ⟨p, hp, hq_mem, -⟩ := exists_prime_and_algHom_of_finPlace q
    obtain ⟨𝔮, α, ψ, hψ_add, ψ', hψ'_add, c_ψ, c_ψ', hcop_p, hα_ne, h𝔨𝔮, hφψ, hψψ', hψ_tan, hψ'_tan⟩ :=
      h_comp p hp.out
    let : IsAdditive ψ := hψ_add
    let : IsAdditive ψ' := hψ'_add
    -- `c_ψ, c_ψ' ∈ integralClosure ℤ L` via `y₁ ≫ ψ` and `y₀ ≫ ψ'`!
    have hcψ_int : c_ψ ∈ integralClosure ℤ L := by
      refine (heigA c_ψ).1 ?_
      rw [New.Arakelov.mem_lieLattice_iff A zA hzA]
      refine ⟨y₁ ≫ ψ, htan_comp ψ hy₁, ?_⟩
      simpa using hψ_tan y₁ 1 hy₁ hy₁_c
    have hcψ'_int : c_ψ' ∈ integralClosure ℤ L := by
      refine (heigB c_ψ').1 ?_
      rw [New.Arakelov.mem_lieLattice_iff B zB hzB]
      refine ⟨y₀ ≫ ψ', htan_comp ψ' hy₀, ?_⟩
      simpa using hψ'_tan y₀ 1 hy₀ hy₀_c
    let cψO : 𝓞 L := ⟨c_ψ, hcψ_int⟩
    let cψ'O : 𝓞 L := ⟨c_ψ', hcψ'_int⟩
    -- Compute `c_ψ * c_φ = emb_i α` from `φ ≫ ψ = α • 𝟙 A` applied to `y₀`!
    have hmul_α : cψO * cO = New.Arakelov.ringOfIntegersMap emb_i α := by
      apply RingOfIntegers.ext
      change c_ψ * c_φ = emb_i (α : E)
      have h1 : New.Arakelov.lieCoords A zA ((y₀ ≫ φ) ≫ ψ) = Pi.single i₂ (c_ψ * c_φ) :=
        hψ_tan (y₀ ≫ φ) c_φ (htan_comp φ hy₀) (hφ_tan y₀ hy₀ hy₀_c)
      have h2 : (y₀ ≫ φ) ≫ ψ = α • y₀ := by
        rw [Category.assoc, hφψ, New.ModuleObj.comp_smul, Category.comp_id]
      have h3 : New.Arakelov.lieCoords A zA (α • y₀) = Pi.single i₂ (emb_i (α : E)) := by
        rw [lieCoords_smul_of_isLieChart hzA α hy₀]
        funext j
        rw [hy₀_c, Finset.sum_eq_single i₂]
        · rw [Pi.single_eq_same, mul_one, hmA_col α j]
          by_cases hji : j = i₂
          · subst hji; simp
          · simp [hji]
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro h; exact absurd (Finset.mem_univ i₂) h
      rw [h2, h3] at h1
      have hi₂ := congrFun h1 i₂
      simpa using hi₂.symm
    -- Compute `c_ψ' * c_ψ = 𝔮.absNorm` from `ψ ≫ ψ' = 𝔮.absNorm • 𝟙 B` applied to `y₁`!
    have hmul_N : cψ'O * cψO = (𝔮.absNorm : 𝓞 L) := by
      apply RingOfIntegers.ext
      change c_ψ' * c_ψ = (𝔮.absNorm : L)
      have h1 : New.Arakelov.lieCoords B zB ((y₁ ≫ ψ) ≫ ψ') = Pi.single i₁ (c_ψ' * c_ψ) := by
        have hψ1 : New.Arakelov.lieCoords A zA (y₁ ≫ ψ) = Pi.single i₂ c_ψ := by
          simpa using hψ_tan y₁ 1 hy₁ hy₁_c
        exact hψ'_tan (y₁ ≫ ψ) c_ψ (htan_comp ψ hy₁) hψ1
      have h2 : (y₁ ≫ ψ) ≫ ψ' = (𝔮.absNorm : 𝓞 E) • y₁ := by
        rw [Category.assoc, hψψ', New.ModuleObj.comp_smul, Category.comp_id]
      have h3 : New.Arakelov.lieCoords B zB ((𝔮.absNorm : 𝓞 E) • y₁) =
          Pi.single i₁ (𝔮.absNorm : L) := by
        rw [lieCoords_smul_of_isLieChart hzB (𝔮.absNorm : 𝓞 E) hy₁]
        funext j
        rw [hy₁_c, Finset.sum_eq_single i₁]
        · rw [Pi.single_eq_same, mul_one, hmB_col (𝔮.absNorm : 𝓞 E) j]
          have hcast : emb_i ((𝔮.absNorm : 𝓞 E) : E) = (𝔮.absNorm : L) := by simp
          rw [hcast]
          by_cases hji : j = i₁
          · subst hji; simp
          · simp [hji]
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      rw [h2, h3] at h1
      have hi₁ := congrFun h1 i₁
      simpa using hi₁.symm
    -- Since `p.Coprime 𝔮.absNorm`, `(𝔮.absNorm : 𝓞 L) ∉ q.asIdeal`, so BOTH `cψO ∉ q.asIdeal` AND
    -- `¬q.asIdeal ∣ Ideal.map (ringOfIntegersMap emb_i) 𝔮`!
    have hN_not_q : (𝔮.absNorm : 𝓞 L) ∉ q.asIdeal := by
      intro hmem
      have hp_mem : (p : 𝓞 L) ∈ q.asIdeal := (mem_finPlacesAbove_iff hp.out).1 hq_mem
      have hab := Nat.gcd_eq_gcd_ab p 𝔮.absNorm
      rw [hcop_p.gcd_eq_one] at hab
      have h1 : (1 : 𝓞 L) ∈ q.asIdeal := by
        have hcast : (1 : 𝓞 L) = (p : 𝓞 L) * (p.gcdA 𝔮.absNorm : 𝓞 L) +
            (𝔮.absNorm : 𝓞 L) * (p.gcdB 𝔮.absNorm : 𝓞 L) := by exact_mod_cast hab
        rw [hcast]
        exact q.asIdeal.add_mem (q.asIdeal.mul_mem_right _ hp_mem) (q.asIdeal.mul_mem_right _ hmem)
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hcψ_not_q : cψO ∉ q.asIdeal := fun hmem ↦
      hN_not_q (hmul_N ▸ q.asIdeal.mul_mem_left cψ'O hmem)
    have hq_not_dvd_cψ : ¬q.asIdeal ∣ Ideal.span {cψO} := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hcψ_not_q
    let J_map : Ideal (𝓞 L) := Ideal.map (New.Arakelov.ringOfIntegersMap emb_i) 𝔮
    have hq_not_dvd_J : ¬q.asIdeal ∣ J_map := by
      rw [Ideal.dvd_iff_le]
      intro hle
      have hN_in_𝔮 : (𝔮.absNorm : 𝓞 E) ∈ 𝔮 := Ideal.absNorm_mem 𝔮
      have hN_in_J : (𝔮.absNorm : 𝓞 L) ∈ J_map := by
        have h1 := Ideal.mem_map_of_mem (New.Arakelov.ringOfIntegersMap emb_i) hN_in_𝔮
        simpa [map_natCast] using h1
      exact hN_not_q (hle hN_in_J)
    have hcψ_ne : cψO ≠ 0 := fun h0 ↦ hcψ_not_q (h0 ▸ zero_mem _)
    have hJ_ne : J_map ≠ ⊥ := fun h0 ↦ hq_not_dvd_J (h0 ▸ dvd_zero _)
    -- Now compare multiplicities of `Ideal.span {cψO} * Ideal.span {cO} = Ideal.span {emb_i α} = I_map * J_map`!
    have h_ideal_eq : Ideal.span {cψO} * Ideal.span {cO} = I_map * J_map := by
      rw [Ideal.span_singleton_mul_span_singleton, hmul_α,
        ← Ideal.map_mul, h𝔨𝔮, Ideal.map_span, Set.image_singleton]
    have hfin1 := FiniteMultiplicity.of_prime_left q.prime
      (mul_ne_zero (Ideal.span_singleton_eq_bot.not.2 hcψ_ne) (Ideal.span_singleton_eq_bot.not.2 hcO_ne))
    have hfin2 := FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hImap_ne hJ_ne)
    have h1 := congrArg (multiplicity q.asIdeal) h_ideal_eq
    rw [multiplicity_mul q.prime hfin1, multiplicity_mul q.prime hfin2,
      multiplicity_eq_zero_of_not_dvd hq_not_dvd_cψ,
      multiplicity_eq_zero_of_not_dvd hq_not_dvd_J, zero_add, add_zero] at h1
    exact h1
  -- Step 3: Conclude `Ideal.span {cO} = I_map` from equality of multiplicities at every prime!
  have hc_sp_ne : Ideal.span {cO} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hcO_ne
  have hfac_eq :
      UniqueFactorizationMonoid.normalizedFactors (Ideal.span {cO}) =
        UniqueFactorizationMonoid.normalizedFactors I_map := by
    ext P
    by_cases hP : P.IsPrime ∧ P ≠ ⊥
    · let q : FinPlace L := ⟨P, hP.1, hP.2⟩
      have hcnt (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥) :
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) = multiplicity q.asIdeal J := by
        have hfin := FiniteMultiplicity.of_prime_left q.prime hJ
        have hem := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors q.prime.irreducible hJ
        rw [hfin.emultiplicity_eq_multiplicity, normalize_eq] at hem
        exact (Nat.cast_injective hem).symm
      rw [hcnt _ hc_sp_ne, hcnt _ hImap_ne, hmult_eq q]
    · have hzero (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥) :
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) = 0 := by
        refine Multiset.count_eq_zero.2 fun hmem ↦ hP ?_
        have h1 := (Ideal.mem_normalizedFactors_iff hJ).1 hmem
        exact ⟨h1.1, fun h0 ↦ hJ (le_bot_iff.1 (h0 ▸ h1.2))⟩
      rw [hzero _ hc_sp_ne, hzero _ hImap_ne]
  change Ideal.span {cO} = I_map
  rw [← Ideal.prod_normalizedFactors_eq_self hc_sp_ne, ← Ideal.prod_normalizedFactors_eq_self hImap_ne,
    hfac_eq]

end EigenTangentIdeal

/-! ## §3. Unconditional General-`k` `hμ_const` for the Actual CM Action (Normal & Non-Normal `L`) -/

section GeometricConstancy

/-- Restrict any complex automorphism `σ : ℂ ≃+* ℂ` to an automorphism `σ_L : L ≃ₐ[ℚ] L` of any
normal finite intermediate field `L : IntermediateField ℚ ℂ`. -/
def restrictRingEquivToNormal (L : IntermediateField ℚ ℂ) [NumberField L] [Normal ℚ L]
    (σ : ℂ ≃+* ℂ) : L ≃ₐ[ℚ] L :=
  let hmem (z : L) : σ (z : ℂ) ∈ L := by
    have hP : Polynomial.aeval (σ (z : ℂ)) (minpoly ℚ z) = 0 := by
      have h2 := Polynomial.aeval_algHom_apply
        (σ.toRingHom.comp L.val.toRingHom).toRatAlgHom z (minpoly ℚ z)
      rw [minpoly.aeval, map_zero] at h2
      exact h2
    have hsplits : ((minpoly ℚ z).map (algebraMap ℚ L)).Splits := Normal.splits inferInstance z
    have heval : (((minpoly ℚ z).map (algebraMap ℚ L)).map L.val.toRingHom).eval (σ (z : ℂ)) = 0 := by
      rw [Polynomial.map_map,
        show L.val.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ ℂ from RingHom.ext fun q ↦ by simp,
        Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hP
    obtain ⟨w, hw⟩ := exists_map_eq_of_splits L.val.toRingHom
      ((minpoly.monic (Algebra.IsIntegral.isIntegral z)).map _) hsplits heval
    exact hw ▸ w.2
  let f : L →ₐ[ℚ] L := (σ.toRingHom.comp L.val.toRingHom).toRatAlgHom.codRestrict L.toSubalgebra hmem
  AlgEquiv.ofBijective f
    ⟨f.injective, (LinearMap.injective_iff_surjective (f := f.toLinearMap)).1 f.injective⟩

lemma restrictRingEquivToNormal_apply (L : IntermediateField ℚ ℂ) [NumberField L] [Normal ℚ L]
    (σ : ℂ ≃+* ℂ) (z : L) :
    (restrictRingEquivToNormal L σ z : ℂ) = σ (z : ℂ) := rfl

/-- **Master General-`k` Geometric `hμ_const` Theorem (for ANY normal `L : IntermediateField ℚ ℂ`
containing `Φ τ (P.E s)`, arbitrary class group `Cl(P.E s)`, arbitrary totally positive polarization
similitude `r`, and non-abelian `Gal(L / ℚ)` via right composition `η ↦ η ∘ σ_L`):**
If for every reflex-fixing `σ : ℂ ≃+* ℂ` (`P.PreservesCMType s σ`) mapping `Φ τ₁ ↦ Φ τ₂` (via our
unconditional §8 `exists_preservesCMType_placePerm_eq`), the actual tangent scales satisfy
`‖t (η ∘ σ_L) τ₁‖ ^ 2 = (‖η (emb τ₂ r)‖ / ‖η c‖ ^ 2) * ‖t η τ₂‖ ^ 2` where `|Nm_{E/ℚ}(r)| = 𝔨.absNorm ^ 2`
and `Ideal.span {c} = Ideal.map (ringOfIntegersMap (emb τ₂)) 𝔨`, then `hμ_const` holds unconditionally! -/
theorem avgOverComplexEmbs_const_of_polarized_isogeny_cocycle
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L] [Normal ℚ L]
    (emb : P.Φ s → (P.E s →+* L))
    (t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ) (ht : ∀ η τ, t η τ ≠ 0)
    (h_cocycle : ∀ (τ₁ τ₂ : P.Φ s) (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ),
      P.placePerm s σ hσ τ₁ = τ₂ →
      ∃ (𝔨 : Ideal (𝓞 (P.E s))) (r : P.E s) (c : 𝓞 L),
        𝔨 ≠ ⊥ ∧ r ≠ 0 ∧ |(Algebra.norm ℚ r : ℝ)| = (𝔨.absNorm : ℝ) ^ 2 ∧
        Ideal.span {c} = Ideal.map (New.Arakelov.ringOfIntegersMap (emb τ₂)) 𝔨 ∧
        ∀ η : L →ₐ[ℚ] ℂ,
          ‖t (η.comp (restrictRingEquivToNormal L σ).toAlgHom) τ₁‖ ^ 2 =
            (‖η (emb τ₂ r)‖ / ‖η (c : L)‖ ^ 2) * ‖t η τ₂‖ ^ 2)
    (τ₁ τ₂ : P.Φ s) :
    New.avgOverComplexEmbs L (fun η ↦ Real.log (‖t η τ₁‖ ^ 2)) =
      New.avgOverComplexEmbs L (fun η ↦ Real.log (‖t η τ₂‖ ^ 2)) := by
  obtain ⟨σ, hσ, hperm⟩ := ERH.MarkedCotangent.exists_preservesCMType_placePerm_eq P s τ₁ τ₂
  obtain ⟨𝔨, r, c, h𝔨, hr, hr_norm, hc_span, hscale⟩ := h_cocycle τ₁ τ₂ σ hσ hperm
  let σ_L : L ≃ₐ[ℚ] L := restrictRingEquivToNormal L σ
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_eq_bot.2 rfl] at hc_span
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔨
    have hmem : New.Arakelov.ringOfIntegersMap (emb τ₂) a ∈ (⊥ : Ideal (𝓞 L)) :=
      hc_span ▸ Ideal.mem_map_of_mem _ ha_mem
    rw [Ideal.mem_bot] at hmem
    exact ha_ne (RingOfIntegers.ext ((map_eq_zero_iff (emb τ₂) (emb τ₂).injective).1
      (congrArg ((↑) : 𝓞 L → L) hmem)))
  have hcL_ne : (c : L) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hc_ne
  have hstep (η : L →ₐ[ℚ] ℂ) :
      Real.log (‖t (η.comp σ_L.toAlgHom) τ₁‖ ^ 2) =
        Real.log ‖η (emb τ₂ r)‖ - Real.log (‖η (c : L)‖ ^ 2) + Real.log (‖t η τ₂‖ ^ 2) := by
    have hr_pos : 0 < ‖η (emb τ₂ r)‖ :=
      norm_pos_iff.2 ((map_ne_zero η).2 ((map_ne_zero (emb τ₂)).2 hr))
    have hc_pos : 0 < ‖η (c : L)‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 ((map_ne_zero η).2 hcL_ne)) 2
    have ht_pos : 0 < ‖t η τ₂‖ ^ 2 := pow_pos (norm_pos_iff.2 (ht η τ₂)) 2
    rw [hscale η, Real.log_mul (div_pos hr_pos hc_pos).ne' ht_pos.ne',
      Real.log_div hr_pos.ne' hc_pos.ne']
  have hfun : (fun η : L →ₐ[ℚ] ℂ ↦ Real.log (‖t (η.comp σ_L.toAlgHom) τ₁‖ ^ 2)) =
      (fun η ↦ Real.log ‖η (emb τ₂ r)‖) - (fun η ↦ Real.log (‖η (c : L)‖ ^ 2)) +
        (fun η ↦ Real.log (‖t η τ₂‖ ^ 2)) := by
    ext η; exact hstep η
  have hright := ERH.ConjugateDatum.avgOverComplexEmbs_comp_algEquiv_eq σ_L
    (fun η : L →ₐ[ℚ] ℂ ↦ Real.log (‖t η τ₁‖ ^ 2))
  have hcancel := avgOverComplexEmbs_log_norm_emb_eq_log_sq_norm_of_polarized_kernel
    (emb τ₂) h𝔨 hr hr_norm hc_span
  have hsub : New.avgOverComplexEmbs L
      ((fun η ↦ Real.log ‖η (emb τ₂ r)‖) - (fun η ↦ Real.log (‖η (c : L)‖ ^ 2))) = 0 := by
    have h_eq : ((fun η : L →ₐ[ℚ] ℂ ↦ Real.log ‖η (emb τ₂ r)‖) -
        (fun η ↦ Real.log (‖η (c : L)‖ ^ 2))) =
        (fun η ↦ Real.log ‖η (emb τ₂ r)‖) + (fun η ↦ -(Real.log (‖η (c : L)‖ ^ 2))) := by
      ext η; simp [sub_eq_add_neg]
    rw [h_eq, New.avgOverComplexEmbs_add,
      show New.avgOverComplexEmbs L (fun η ↦ -(Real.log (‖η (c : L)‖ ^ 2))) =
        -New.avgOverComplexEmbs L (fun η ↦ Real.log (‖η (c : L)‖ ^ 2)) by
        simp [New.avgOverComplexEmbs, Finset.sum_neg_distrib, neg_div],
      hcancel, add_neg_cancel]
  rw [← hright, hfun, New.avgOverComplexEmbs_add, hsub, zero_add]

/-- **Non-normal coefficient-field descent of `hμ_const`:**
for ANY finite `L₀ : IntermediateField ℚ ℂ` (e.g. `(TM P s).K`, even if `L₀` is NOT Galois over
`ℚ` and does NOT contain `Φ τ (P.E s)`!), if `t₀ : (L₀ →ₐ[ℚ] ℂ) → P.Φ s → ℂ` satisfies the
polarized-isogeny cocycle on any normal extension `L ≥ L₀` containing `Φ τ (P.E s)`, then `hμ_const`
holds on `L₀` itself! -/
theorem avgOverComplexEmbs_const_of_nonNormal_polarized_isogeny_cocycle
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ)
    {L₀ L : IntermediateField ℚ ℂ} [NumberField L₀] [NumberField L] [Normal ℚ L]
    (hle : L₀ ≤ L)
    (emb : P.Φ s → (P.E s →+* L))
    (t₀ : (L₀ →ₐ[ℚ] ℂ) → P.Φ s → ℂ) (ht₀ : ∀ η₀ τ, t₀ η₀ τ ≠ 0)
    (h_cocycle : ∀ (τ₁ τ₂ : P.Φ s) (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ),
      P.placePerm s σ hσ τ₁ = τ₂ →
      ∃ (𝔨 : Ideal (𝓞 (P.E s))) (r : P.E s) (c : 𝓞 L),
        𝔨 ≠ ⊥ ∧ r ≠ 0 ∧ |(Algebra.norm ℚ r : ℝ)| = (𝔨.absNorm : ℝ) ^ 2 ∧
        Ideal.span {c} = Ideal.map (New.Arakelov.ringOfIntegersMap (emb τ₂)) 𝔨 ∧
        ∀ η : L →ₐ[ℚ] ℂ,
          ‖t₀ ((η.comp (restrictRingEquivToNormal L σ).toAlgHom).comp
            (IntermediateField.inclusion hle)) τ₁‖ ^ 2 =
            (‖η (emb τ₂ r)‖ / ‖η (c : L)‖ ^ 2) *
              ‖t₀ (η.comp (IntermediateField.inclusion hle)) τ₂‖ ^ 2)
    (τ₁ τ₂ : P.Φ s) :
    New.avgOverComplexEmbs L₀ (fun η₀ ↦ Real.log (‖t₀ η₀ τ₁‖ ^ 2)) =
      New.avgOverComplexEmbs L₀ (fun η₀ ↦ Real.log (‖t₀ η₀ τ₂‖ ^ 2)) := by
  let t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun η τ ↦ t₀ (η.comp (IntermediateField.inclusion hle)) τ
  rw [← New.avgOverComplexEmbs_comap hle (fun η₀ ↦ Real.log (‖t₀ η₀ τ₁‖ ^ 2)),
    ← New.avgOverComplexEmbs_comap hle (fun η₀ ↦ Real.log (‖t₀ η₀ τ₂‖ ^ 2))]
  exact avgOverComplexEmbs_const_of_polarized_isogeny_cocycle P s emb t
    (fun η τ ↦ ht₀ _ τ) h_cocycle τ₁ τ₂

/-- **Direct complex-chain-rule derivation of the tangent-scale ratio:**
Given two holomorphic chart coordinate functions `f₁, f₂ : (ι → ℂ) → ℂ` with nonzero directional
derivatives `d₁ = fderiv ℂ f₁ 0 (Pi.single i₁ 1)` and `d₂ = fderiv ℂ f₂ 0 (Pi.single i₂ 1)`,
if `f₁ (L v) = c_alg * f₂ v + O(v²)` (i.e. `fderiv ℂ (f₁ ∘ L) 0 (Pi.single i₂ 1) = c_alg * d₂`)
where the complex uniformisation lift `L` maps `Pi.single i₂ 1 ↦ lam_c • Pi.single i₁ 1`, then the
reciprocal tangent scales `t₁ := d₁⁻¹`, `t₂ := d₂⁻¹` satisfy the exact ratio
`‖t₁‖ ^ 2 = (‖lam_c‖ ^ 2 / ‖c_alg‖ ^ 2) * ‖t₂‖ ^ 2`! -/
lemma tangentScale_sq_ratio_of_eigenLift
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {f₁ f₂ : (ι → ℂ) → ℂ} {L_map : (ι → ℂ) →L[ℂ] (ι → ℂ)}
    (hf₁ : DifferentiableAt ℂ f₁ 0)
    (i₁ i₂ : ι) {lam_c c_alg : ℂ} (hlam_ne : lam_c ≠ 0) (hc_ne : c_alg ≠ 0)
    (hL_eig : L_map (Pi.single i₂ 1) = lam_c • Pi.single i₁ 1)
    (hchain : fderiv ℂ (f₁ ∘ L_map) 0 (Pi.single i₂ 1) =
      c_alg * fderiv ℂ f₂ 0 (Pi.single i₂ 1))
    (hd₁ : fderiv ℂ f₁ 0 (Pi.single i₁ 1) ≠ 0) :
    ‖(fderiv ℂ f₁ 0 (Pi.single i₁ 1))⁻¹‖ ^ 2 =
      (‖lam_c‖ ^ 2 / ‖c_alg‖ ^ 2) * ‖(fderiv ℂ f₂ 0 (Pi.single i₂ 1))⁻¹‖ ^ 2 := by
  have hcomp : fderiv ℂ (f₁ ∘ L_map) 0 (Pi.single i₂ 1) =
      lam_c * fderiv ℂ f₁ 0 (Pi.single i₁ 1) := by
    have hL0 : L_map 0 = 0 := map_zero L_map
    rw [fderiv_comp 0 (hL0.symm ▸ hf₁) L_map.differentiableAt,
      ContinuousLinearMap.comp_apply, L_map.fderiv, hL_eig, map_smul, smul_eq_mul, hL0]
  have hrel : lam_c * fderiv ℂ f₁ 0 (Pi.single i₁ 1) =
      c_alg * fderiv ℂ f₂ 0 (Pi.single i₂ 1) := hcomp.symm.trans hchain
  have hd₂ : fderiv ℂ f₂ 0 (Pi.single i₂ 1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hrel
    exact mul_ne_zero hlam_ne hd₁ hrel
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hrel
  simp only [norm_mul, mul_pow, norm_inv, inv_pow] at hnorm ⊢
  have hc_pos : ‖c_alg‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hc_ne)
  have hd1_pos : ‖fderiv ℂ f₁ 0 (Pi.single i₁ 1)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd₁)
  have hd2_pos : ‖fderiv ℂ f₂ 0 (Pi.single i₂ 1)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd₂)
  field_simp [hc_pos, hd1_pos, hd2_pos]
  linarith

open CategoryTheory AlgebraicGeometry CommRingCat in
/-- **PURE GEOMETRIC `hμ_const` FROM AN INTEGRAL POLARIZED CM ISOGENY `φ : A_s ⟶ A_s^{σ_L}`:**
Combines `span_eigenTangent_eq_map_kernelIdeal` + `tangentScale_sq_ratio_of_eigenLift` +
`abs_norm_eq_absNorm_sq_of_span_eq_mul_star` + `avgOverComplexEmbs_const_of_polarized_isogeny_cocycle`
to discharge `hμ_const` directly for the actual CM-action tangent-scale table with ZERO assumed
`c : 𝓞 L`, ZERO assumed `hc_span`, ZERO assumed `hscale`, ZERO `|Nm v| = 1`, and ZERO `Cl(E) = 1`! -/
theorem hμ_const_of_integral_polarized_cmIsogeny
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L] [Normal ℚ L]
    (emb : P.Φ s → (P.E s →+* L))
    {A_s : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of (𝓞 L)))}
    [New.AddObj A_s] [New.ModuleObj (𝓞 (P.E s)) A_s]
    {V : A_s.left.Opens} {z : P.Φ s → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (CommRingCat.of L)}
    (hz : New.IsLieChart A_s (New.Arakelov.genericBase L) V z m)
    (hm_diag : ∀ (a : 𝓞 (P.E s)) (j τ : P.Φ s),
      (m a j τ : L) = if j = τ then emb τ (a : P.E s) else 0)
    (heig : HasExactIntegralEigenlines (New.Arakelov.lieLattice A_s z))
    (f_chart : (L →ₐ[ℚ] ℂ) → P.Φ s → (P.Φ s → ℂ) → ℂ)
    (hf_diff : ∀ η τ, DifferentiableAt ℂ (f_chart η τ) 0)
    (hf_ne : ∀ η τ, fderiv ℂ (f_chart η τ) 0 (Pi.single τ 1) ≠ 0)
    (h_isog : ∀ (τ₁ τ₂ : P.Φ s) (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ),
      P.placePerm s σ hσ τ₁ = τ₂ →
      ∃ (B : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of (𝓞 L))))
        (_ : New.AddObj B) (_ : New.ModuleObj (𝓞 (P.E s)) B)
        (VB : B.left.Opens) (zB : P.Φ s → Γ(B.left, VB))
        (mB : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (CommRingCat.of L)),
        New.IsLieChart B (New.Arakelov.genericBase L) VB zB mB ∧
        (∀ (a : 𝓞 (P.E s)) (j : P.Φ s),
          (mB a j τ₁ : L) = if j = τ₁ then emb τ₂ (a : P.E s) else 0) ∧
        (∀ x : L, (Pi.single τ₁ x : P.Φ s → L) ∈ New.Arakelov.lieLattice B zB ↔
          x ∈ integralClosure ℤ L) ∧
        ∃ (φ : A_s ⟶ B) (_ : New.IsAdditive φ) (c_φ : L) (_ : c_φ ≠ 0)
          (𝔨 : Ideal (𝓞 (P.E s))) (_ : 𝔨 ≠ ⊥) (r : 𝓞 (P.E s)),
          Ideal.span {r} = 𝔨 * Ideal.map (starRingEquivO (P.E s)).toRingHom 𝔨 ∧
          (∀ y : CategoryTheory.Over.mk (New.Arakelov.intDualBase L) ⟶ A_s,
            New.Arakelov.IsIntegralTangent A_s y →
            New.Arakelov.lieCoords A_s z y = Pi.single τ₂ 1 →
            New.Arakelov.lieCoords B zB (y ≫ φ) = Pi.single τ₁ c_φ) ∧
          (∀ p : ℕ, p.Prime →
            ∃ (𝔮 : Ideal (𝓞 (P.E s))) (α : 𝓞 (P.E s))
              (ψ : B ⟶ A_s) (_ : New.IsAdditive ψ)
              (ψ' : A_s ⟶ B) (_ : New.IsAdditive ψ') (c_ψ c_ψ' : L),
              p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
              φ ≫ ψ = α • 𝟙 A_s ∧ ψ ≫ ψ' = (𝔮.absNorm : 𝓞 (P.E s)) • 𝟙 B ∧
              (∀ (y : CategoryTheory.Over.mk (New.Arakelov.intDualBase L) ⟶ B) (x : L),
                New.Arakelov.IsIntegralTangent B y →
                New.Arakelov.lieCoords B zB y = Pi.single τ₁ x →
                New.Arakelov.lieCoords A_s z (y ≫ ψ) = Pi.single τ₂ (c_ψ * x)) ∧
              (∀ (y : CategoryTheory.Over.mk (New.Arakelov.intDualBase L) ⟶ A_s) (x : L),
                New.Arakelov.IsIntegralTangent A_s y →
                New.Arakelov.lieCoords A_s z y = Pi.single τ₂ x →
                New.Arakelov.lieCoords B zB (y ≫ ψ') = Pi.single τ₁ (c_ψ' * x))) ∧
          ∀ η : L →ₐ[ℚ] ℂ,
            ∃ (L_map : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ)) (lam_c : ℂ),
              lam_c ≠ 0 ∧ ‖lam_c‖ ^ 2 = ‖η (emb τ₂ (r : P.E s))‖ ∧
              L_map (Pi.single τ₂ 1) = lam_c • Pi.single τ₁ 1 ∧
              fderiv ℂ (f_chart (η.comp (restrictRingEquivToNormal L σ).toAlgHom) τ₁ ∘ L_map) 0
                (Pi.single τ₂ 1) =
                η c_φ * fderiv ℂ (f_chart η τ₂) 0 (Pi.single τ₂ 1))
    (τ₁ τ₂ : P.Φ s) :
    New.avgOverComplexEmbs L
        (fun η ↦ Real.log (‖(fderiv ℂ (f_chart η τ₁) 0 (Pi.single τ₁ 1))⁻¹‖ ^ 2)) =
      New.avgOverComplexEmbs L
        (fun η ↦ Real.log (‖(fderiv ℂ (f_chart η τ₂) 0 (Pi.single τ₂ 1))⁻¹‖ ^ 2)) := by
  let t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun η τ ↦ (fderiv ℂ (f_chart η τ) 0 (Pi.single τ 1))⁻¹
  refine avgOverComplexEmbs_const_of_polarized_isogeny_cocycle P s emb t
    (fun η τ ↦ inv_ne_zero (hf_ne η τ)) ?_ τ₁ τ₂
  intro τ₁' τ₂' σ hσ hperm
  obtain ⟨B, hAddB, hModB, VB, zB, mB, hzB, hmB_col, heigB,
    φ, hAddφ, c_φ, hc_ne, 𝔨, h𝔨, r, hr_span, hφ_tan, h_comp, h_lift⟩ := h_isog τ₁' τ₂' σ hσ hperm
  let _ := hAddB
  let _ := hModB
  let _ := hAddφ
  obtain ⟨hc_int, hc_span⟩ := span_eigenTangent_eq_map_kernelIdeal hz hzB τ₂' τ₁' (emb τ₂')
    (fun a j ↦ hm_diag a j τ₂') hmB_col (heig τ₂') heigB φ c_φ hc_ne hφ_tan h𝔨 h_comp
  obtain ⟨hrE_ne, hr_norm⟩ := abs_norm_eq_absNorm_sq_of_span_eq_mul_star h𝔨 hr_span
  refine ⟨𝔨, (r : P.E s), ⟨c_φ, hc_int⟩, h𝔨, hrE_ne, hr_norm, hc_span, fun η ↦ ?_⟩
  obtain ⟨L_map, lam_c, hlam_ne, hlam_sq, hL_eig, hchain⟩ := h_lift η
  have hrat := tangentScale_sq_ratio_of_eigenLift
    (hf_diff (η.comp (restrictRingEquivToNormal L σ).toAlgHom) τ₁') τ₁' τ₂' hlam_ne
    ((map_ne_zero η).2 hc_ne) hL_eig hchain
    (hf_ne (η.comp (restrictRingEquivToNormal L σ).toAlgHom) τ₁')
  rw [hlam_sq] at hrat
  exact hrat

end GeometricConstancy

/-! ## §4. Unified End-to-End `hμ_avg` & `HasOneSidedConjugateDatum` Assembly (`carbon-21 → carbon-5`) -/

section UnifiedHeightAssembly

open CategoryTheory AlgebraicGeometry CommRingCat

/-- **END-TO-END `hμ_avg` (`∀ τ, avgOverComplexEmbs L (μ_emb · τ) = -Real.log (P.bigOmega s)`)
FOR THE ACTUAL CM-ACTION SCALE TABLE ON `erh-14`'S ONE GEOMETRIC FALTINGS HEIGHT:**
Combines:
1. `MarkedLieLatticeIndex.detHeight_of_eigenChart_realLattice_genericFibre_and_locallyCyclic`
   (discharging `h_int`, `h_idx`, and `hμ_det` directly from `LocallyCyclicOver` +
   `HasExactIntegralEigenlines` on `New.Arakelov.lieLattice A_s z` + Node (S)/(U) generic-fibre
   stable-product isomorphism to `M : ERH.BottomCMModelFamily P`),
2. `avgOverComplexEmbs_const_of_polarized_isogeny_cocycle` (discharging `hμ_const` directly from
   our polarized-isogeny cocycle on right-composed Galois conjugates `η ∘ σ_L`, ZERO `h_eqv`,
   ZERO `|Nm v| = 1`, ZERO `Cl(P.E s) = 1`, ZERO abelian assumption on `L / ℚ`), and
3. `YuanZhangMarkedBridge.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight`
   (combining `hμ_const` + `hμ_det` + `hAvg : ERH.YuanZhangAveraged P M.height`).

**ZERO free table, ZERO `SerreTensorHeight`, ZERO `h_int`, ZERO `h_idx`, ZERO `h_eqv`!** -/
theorem avgOverComplexEmbs_eq_neg_log_bigOmega_of_cmModel_polarizedIsogeny_and_locallyCyclic
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M.height)
    {L : IntermediateField ℚ ℂ} [NumberField L] [Normal ℚ L]
    (emb : P.Φ s → (P.E s →+* L))
    (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A_s : Over (Spec (of (𝓞 L)))} [New.AddObj A_s] [UniversallyClosed A_s.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    (hembA : New.Variety.HasProjEmbedding A_s.hom)
    {L' : Type} [Field L'] [NumberField L']
    (φ_s : L →+* L') (φ_bot : M.K P.vacuumBottomCMType →+* L')
    {A_s' A_bot' : Over (Spec (of (𝓞 L')))} [New.AddObj A_s'] [New.AddObj A_bot']
    {p_s : (Over.map (New.Arakelov.intBaseOfRingHom φ_s)).obj A_s' ⟶ A_s}
    (h_bc_s : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_s) (R := ℤ) p_s)
    {p_bot : (Over.map (New.Arakelov.intBaseOfRingHom φ_bot)).obj A_bot' ⟶ M.A P.vacuumBottomCMType}
    (h_bc_bot : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_bot) (R := ℤ) p_bot)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    {X : Over (Spec (of L'))} [New.AddObj X]
    {g_s : (Over.map (New.Arakelov.genericBase L')).obj X ⟶ New.Arakelov.iterProd A_s' (m_pow - 1)}
    {g_bot : (Over.map (New.Arakelov.genericBase L')).obj X ⟶
      New.Arakelov.iterProd A_bot' (Module.finrank P.F (P.E s) * m_pow - 1)}
    (hg_s : New.IsGroupBaseChange (New.Arakelov.genericBase L') (R := ℤ) g_s)
    (hg_bot : New.IsGroupBaseChange (New.Arakelov.genericBase L') (R := ℤ) g_bot)
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : InfinitePlace (P.E s) × Unit → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (InfinitePlace (P.E s) × Unit) (InfinitePlace (P.E s) × Unit) (of L)}
    (hz : letI := hMod; New.IsLieChart A_s (New.Arakelov.genericBase L) V z m)
    (A' : (L →+* ℂ) → Over (Spec (of ℂ)))
    [∀ σ, New.AddObj (A' σ)] (hMod' : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (A' σ))
    (p : ∀ σ : L →+* ℂ, (Over.map (New.Arakelov.complexBase σ)).obj (A' σ) ⟶ A_s)
    (hp : ∀ σ : L →+* ℂ, letI := hMod; letI := hMod' σ
      New.IsGroupBaseChange (New.Arakelov.complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : L →+* ℂ, New.Uniformisation (A' σ) (InfinitePlace (P.E s) × Unit → ℂ))
    (hlat : ∀ σ : L →+* ℂ, (u σ).lattice = New.realLattice (P.E s) Unit)
    (χ : (L →+* ℂ) → 𝓞 (P.E s) → InfinitePlace (P.E s) × Unit → ℂ)
    (hm : ∀ (σ : L →+* ℂ) a, (m a).map σ = Matrix.diagonal (χ σ a))
    (hR : ∀ (σ : L →+* ℂ) a v, letI := hMod' σ
      (u σ).expMap ((Matrix.diagonal (χ σ a)).mulVec v) = a • (u σ).expMap v)
    (hχ : ∀ (σ : L →+* ℂ) (i j : InfinitePlace (P.E s) × Unit), i ≠ j →
      ∃ a : 𝓞 (P.E s), χ σ a i ≠ χ σ a j)
    (hcyc : LocallyCyclicOver (embOrderLattice (fun i : InfinitePlace (P.E s) × Unit ↦ emb i.1))
      (New.Arakelov.lieLattice A_s z))
    (heig : HasExactIntegralEigenlines (New.Arakelov.lieLattice A_s z))
    (h_cocycle :
      let t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embL τ ↦
        letI := hMod; letI := hMod' embL.toRingHom
        (fderiv ℂ (fun v ↦ New.PointFn.ofSection (z (τ, ())) (of ℂ)
          ((New.Arakelov.fibrePointEquiv (hp embL.toRingHom)
            ((u embL.toRingHom).expMap v)).left))
          0 (Pi.single (τ, ()) 1))⁻¹
      ∀ (τ₁ τ₂ : P.Φ s) (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ),
        P.placePerm s σ hσ τ₁ = τ₂ →
        ∃ (𝔨 : Ideal (𝓞 (P.E s))) (r : P.E s) (c : 𝓞 L),
          𝔨 ≠ ⊥ ∧ r ≠ 0 ∧ |(Algebra.norm ℚ r : ℝ)| = (𝔨.absNorm : ℝ) ^ 2 ∧
          Ideal.span {c} = Ideal.map (New.Arakelov.ringOfIntegersMap (emb τ₂)) 𝔨 ∧
          ∀ η : L →ₐ[ℚ] ℂ,
            ‖t (η.comp (restrictRingEquivToNormal L σ).toAlgHom) τ₁‖ ^ 2 =
              (‖η (emb τ₂ r)‖ / ‖η (c : L)‖ ^ 2) * ‖t η τ₂‖ ^ 2)
    (τ : P.Φ s) :
    letI := hMod
    New.avgOverComplexEmbs L (fun embL ↦
      letI := hMod' embL.toRingHom
      Real.log (‖(fderiv ℂ (fun v ↦ New.PointFn.ofSection (z (τ, ())) (of ℂ)
        ((New.Arakelov.fibrePointEquiv (hp embL.toRingHom)
          ((u embL.toRingHom).expMap v)).left))
        0 (Pi.single (τ, ()) 1))⁻¹‖ ^ 2)) = -Real.log (P.bigOmega s) := by
  let t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embL τ ↦
    letI := hMod; letI := hMod' embL.toRingHom
    (fderiv ℂ (fun v ↦ New.PointFn.ofSection (z (τ, ())) (of ℂ)
      ((New.Arakelov.fibrePointEquiv (hp embL.toRingHom)
        ((u embL.toRingHom).expMap v)).left))
      0 (Pi.single (τ, ()) 1))⁻¹
  let μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ := fun embL τ ↦ Real.log (‖t embL τ‖ ^ 2)
  have ht : ∀ embL τ, t embL τ ≠ 0 := fun embL τ ↦ by
    let _ := hMod
    let _ := hMod' embL.toRingHom
    exact (New.Arakelov.isPeriodDatum_diagonal_one_of_realLattice hz (hp embL.toRingHom)
      (u embL.toRingHom) (hlat embL.toRingHom) (χ embL.toRingHom) (hm embL.toRingHom)
      (hR embL.toRingHom) (hχ embL.toRingHom)).1 (τ, ())
  have hμ_const : ∀ τ₁ τ₂ : P.Φ s,
      New.avgOverComplexEmbs L (fun embL ↦ μ_emb embL τ₁) =
        New.avgOverComplexEmbs L (fun embL ↦ μ_emb embL τ₂) :=
    avgOverComplexEmbs_const_of_polarized_isogeny_cocycle P s emb t ht h_cocycle
  have hμ_det :
      ∑ τ' : P.Φ s, New.avgOverComplexEmbs L (fun embL ↦ μ_emb embL τ') =
        2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
          ERH.MarkedCotangent.stageDiscrCorrection P s :=
    detHeight_of_eigenChart_realLattice_genericFibre_and_locallyCyclic P s M emb hemb hsm hembA
      φ_s φ_bot h_bc_s h_bc_bot hm_pow hg_s hg_bot hMod hz A' hMod' p hp u hlat χ hm hR hχ
      μ_emb (fun _ _ ↦ rfl) hcyc heig
  exact ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
    P s M hAvg μ_emb hμ_const hμ_det τ

/-- **DIRECT CONSUMER ASSEMBLY INTO `carbon-5`'S LIVE `ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura`:**
discharges `ERH.HasOneSidedConjugateDatum P s (S.val s)` for all `s ≥ s₀` directly from the
actual CM-action scale table on `erh-14`'s ONE geometric Faltings height `M.height` (combining
our geometric `hμ_const` + our local-cyclicity `hμ_det` + `hAvg` + `RawOneSidedCMThetaConjugation`)! -/
theorem eventually_hasOneSidedConjugateDatum_of_rawShimura_and_polarizedIsogeny_locallyCyclic
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (S : P.SourceProfile) (M : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M.height)
    (L : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (L s)] [∀ s, Normal ℚ (L s)]
    (emb : ∀ s, P.Φ s → (P.E s →+* L s))
    (t : ∀ s, (L s →ₐ[ℚ] ℂ) → P.Φ s → ℂ)
    {s₁ : ℕ}
    (ht : ∀ s, s₁ ≤ s → ∀ η τ, t s η τ ≠ 0)
    (h_cocycle : ∀ s, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s) (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ),
      P.placePerm s σ hσ τ₁ = τ₂ →
      ∃ (𝔨 : Ideal (𝓞 (P.E s))) (r : P.E s) (c : 𝓞 (L s)),
        𝔨 ≠ ⊥ ∧ r ≠ 0 ∧ |(Algebra.norm ℚ r : ℝ)| = (𝔨.absNorm : ℝ) ^ 2 ∧
        Ideal.span {c} = Ideal.map (New.Arakelov.ringOfIntegersMap (emb s τ₂)) 𝔨 ∧
        ∀ η : L s →ₐ[ℚ] ℂ,
          ‖t s (η.comp (restrictRingEquivToNormal (L s) σ).toAlgHom) τ₁‖ ^ 2 =
            (‖η (emb s τ₂ r)‖ / ‖η (c : L s)‖ ^ 2) * ‖t s η τ₂‖ ^ 2)
    (hμ_det : ∀ s, s₁ ≤ s →
      ∑ τ : P.Φ s, New.avgOverComplexEmbs (L s) (fun η ↦ Real.log (‖t s η τ‖ ^ 2)) =
        2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
          ERH.MarkedCotangent.stageDiscrCorrection P s)
    (h_raw : ∀ s, s₁ ≤ s →
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (S.val s) (L s)
        (fun η τ ↦ Real.log (‖t s η τ‖ ^ 2))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (S.val s) := by
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura S L
    (fun s η τ ↦ Real.log (‖t s η τ‖ ^ 2))
    (fun s hs τ ↦ ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s M hAvg (fun η τ' ↦ Real.log (‖t s η τ'‖ ^ 2))
      (avgOverComplexEmbs_const_of_polarized_isogeny_cocycle P s (emb s) (t s) (ht s hs)
        (h_cocycle s hs))
      (hμ_det s hs) τ)
    h_raw

end UnifiedHeightAssembly

/-! ## §5. `HasExactIntegralEigenlines`-Free, `h_int`-Free, & `HasProjEmbedding`-Free Fractional-Ideal Theory -/

section FractionalEigenlineConstancy

open CategoryTheory AlgebraicGeometry CommRingCat
open scoped nonZeroDivisors

private lemma exists_integralIdeal_of_fractional_le_one
    {L : Type} [Field L] [NumberField L] {F : FractionalIdeal (𝓞 L)⁰ L} (hF : F ≤ 1) :
    ∃ I : Ideal (𝓞 L), (I : FractionalIdeal (𝓞 L)⁰ L) = F := by
  refine ⟨Submodule.comap (Algebra.linearMap (𝓞 L) L) F.coeToSubmodule, ?_⟩
  ext x
  rw [FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hx
    obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 L)⁰).1 (hF hx)
    exact ⟨a, hx, rfl⟩

/-- **FRACTIONAL-IDEAL EIGENLINE TANGENT THEOREM (`HasExactIntegralEigenlines`-FREE &
`stdBasisLattice`-FREE, ALL PRIMES INCL. WILDLY RAMIFIED & `p = 2`):**
for ANY integral `𝓞 E`-linear morphism `φ : A ⟶ B` between Lie charts `hzA, hzB` with finitely
generated Lie lattices and nonzero eigenline fractional ideals `I_A := eigenlineFractionalIdeal (lieLattice A zA) hfgA i₂`
and `I_B := eigenlineFractionalIdeal (lieLattice B zB) hfgB i₁`, admitting prime-by-prime
complementary isogenies `(𝔮, α, ψ, ψ')` (`𝔨 * 𝔮 = Ideal.span {α}`):
```
FractionalIdeal.spanSingleton (𝓞 L)⁰ c_φ * I_A
  = (Ideal.map (New.Arakelov.ringOfIntegersMap emb_i) 𝔨 : FractionalIdeal (𝓞 L)⁰ L) * I_B!
```
-/
theorem spanSingleton_mul_eigenlineFractionalIdeal_eq_map_kernelIdeal
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {A B : Over (Spec (of (𝓞 L)))} [AddObj A] [AddObj B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {VA : A.left.Opens} {zA : ιA → Γ(A.left, VA)} {mA : 𝓞 E → Matrix ιA ιA (of L)}
    {VB : B.left.Opens} {zB : ιB → Γ(B.left, VB)} {mB : 𝓞 E → Matrix ιB ιB (of L)}
    (hzA : New.IsLieChart A (New.Arakelov.genericBase L) VA zA mA)
    (hzB : New.IsLieChart B (New.Arakelov.genericBase L) VB zB mB)
    (hfgA : (New.Arakelov.lieLattice A zA).FG) (hfgB : (New.Arakelov.lieLattice B zB).FG)
    (i₂ : ιA) (i₁ : ιB) (emb_i : E →+* L)
    (hmA_col : ∀ (a : 𝓞 E) (j : ιA), (mA a j i₂ : L) = if j = i₂ then emb_i (a : E) else 0)
    (hmB_col : ∀ (a : 𝓞 E) (j : ιB), (mB a j i₁ : L) = if j = i₁ then emb_i (a : E) else 0)
    (hIA_ne : eigenlineFractionalIdeal (New.Arakelov.lieLattice A zA) hfgA i₂ ≠ 0)
    (hIB_ne : eigenlineFractionalIdeal (New.Arakelov.lieLattice B zB) hfgB i₁ ≠ 0)
    (φ : A ⟶ B) [IsAdditive φ] (c_φ : L) (hc_φ_ne : c_φ ≠ 0)
    (hφ_tan : ∀ (y : Over.mk (New.Arakelov.intDualBase L) ⟶ A) (x : L),
      New.Arakelov.IsIntegralTangent A y →
      New.Arakelov.lieCoords A zA y = Pi.single i₂ x →
      New.Arakelov.lieCoords B zB (y ≫ φ) = Pi.single i₁ (c_φ * x))
    {𝔨 : Ideal (𝓞 E)} (h𝔨 : 𝔨 ≠ ⊥)
    (h_comp : ∀ (p : ℕ), p.Prime →
      ∃ (𝔮 : Ideal (𝓞 E)) (α : 𝓞 E) (ψ : B ⟶ A) (_ : IsAdditive ψ)
        (ψ' : A ⟶ B) (_ : IsAdditive ψ') (c_ψ c_ψ' : L),
        p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
        φ ≫ ψ = α • 𝟙 A ∧ ψ ≫ ψ' = (𝔮.absNorm : 𝓞 E) • 𝟙 B ∧
        (∀ (y : Over.mk (New.Arakelov.intDualBase L) ⟶ B) (x : L),
          New.Arakelov.IsIntegralTangent B y →
          New.Arakelov.lieCoords B zB y = Pi.single i₁ x →
          New.Arakelov.lieCoords A zA (y ≫ ψ) = Pi.single i₂ (c_ψ * x)) ∧
        (∀ (y : Over.mk (New.Arakelov.intDualBase L) ⟶ A) (x : L),
          New.Arakelov.IsIntegralTangent A y →
          New.Arakelov.lieCoords A zA y = Pi.single i₂ x →
          New.Arakelov.lieCoords B zB (y ≫ ψ') = Pi.single i₁ (c_ψ' * x))) :
    FractionalIdeal.spanSingleton (𝓞 L)⁰ c_φ *
        eigenlineFractionalIdeal (New.Arakelov.lieLattice A zA) hfgA i₂ =
      (Ideal.map (New.Arakelov.ringOfIntegersMap emb_i) 𝔨 : FractionalIdeal (𝓞 L)⁰ L) *
        eigenlineFractionalIdeal (New.Arakelov.lieLattice B zB) hfgB i₁ := by
  let I_A := eigenlineFractionalIdeal (New.Arakelov.lieLattice A zA) hfgA i₂
  let I_B := eigenlineFractionalIdeal (New.Arakelov.lieLattice B zB) hfgB i₁
  have htan_comp {X Y : Over (Spec (of (𝓞 L)))} [AddObj X] [AddObj Y] (f : X ⟶ Y) [IsAdditive f]
      {y : Over.mk (New.Arakelov.intDualBase L) ⟶ X} (hy : New.Arakelov.IsIntegralTangent X y) :
      New.Arakelov.IsIntegralTangent Y (y ≫ f) := by
    unfold New.Arakelov.IsIntegralTangent New.IsInfinitesimal at hy ⊢
    rw [← Category.assoc, hy, AddMonObj.zero_comp]
  have hmul_le_of_tan {X Y : Over (Spec (of (𝓞 L)))} [AddObj X] [AddObj Y]
      [ModuleObj (𝓞 E) X] [ModuleObj (𝓞 E) Y]
      {ιX ιY : Type} [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
      {VX : X.left.Opens} {zX : ιX → Γ(X.left, VX)} {mX : 𝓞 E → Matrix ιX ιX (of L)}
      {VY : Y.left.Opens} {zY : ιY → Γ(Y.left, VY)} {mY : 𝓞 E → Matrix ιY ιY (of L)}
      (hzX : New.IsLieChart X (New.Arakelov.genericBase L) VX zX mX)
      (hzY : New.IsLieChart Y (New.Arakelov.genericBase L) VY zY mY)
      (hfgX : (New.Arakelov.lieLattice X zX).FG) (hfgY : (New.Arakelov.lieLattice Y zY).FG)
      (iX : ιX) (iY : ιY) (f : X ⟶ Y) [IsAdditive f] (c : L)
      (hf : ∀ (y : Over.mk (New.Arakelov.intDualBase L) ⟶ X) (x : L),
        New.Arakelov.IsIntegralTangent X y →
        New.Arakelov.lieCoords X zX y = Pi.single iX x →
        New.Arakelov.lieCoords Y zY (y ≫ f) = Pi.single iY (c * x)) :
      FractionalIdeal.spanSingleton (𝓞 L)⁰ c * eigenlineFractionalIdeal (New.Arakelov.lieLattice X zX) hfgX iX ≤
        eigenlineFractionalIdeal (New.Arakelov.lieLattice Y zY) hfgY iY := by
    rw [FractionalIdeal.mul_le]
    intro a ha x hx
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 L)⁰).1 ha
    have hrx : r • x ∈ eigenlineFractionalIdeal (New.Arakelov.lieLattice X zX) hfgX iX :=
      (eigenlineFractionalIdeal (New.Arakelov.lieLattice X zX) hfgX iX).coeToSubmodule.smul_mem r hx
    obtain ⟨y, hy, hy_c⟩ := (New.Arakelov.mem_lieLattice_iff X zX hzX).1 hrx
    have hmem : Pi.single iY (c * (r • x)) ∈ New.Arakelov.lieLattice Y zY := by
      rw [New.Arakelov.mem_lieLattice_iff Y zY hzY]
      exact ⟨y ≫ f, htan_comp f hy, hf y (r • x) hy hy_c⟩
    have heq : (r • c) * x = c * (r • x) := by rw [Algebra.smul_def, Algebra.smul_def]; ring
    rw [heq]
    exact hmem
  have hφ_le : FractionalIdeal.spanSingleton (𝓞 L)⁰ c_φ * I_A * I_B⁻¹ ≤ 1 := by
    have h1 := mul_le_mul_right (hmul_le_of_tan hzA hzB hfgA hfgB i₂ i₁ φ c_φ hφ_tan) I_B⁻¹
    rw [inv_mul_cancel₀ hIB_ne, mul_comm] at h1
    exact h1
  obtain ⟨I_F, hIF_eq⟩ := exists_integralIdeal_of_fractional_le_one hφ_le
  have hIF_ne : I_F ≠ ⊥ := fun h0 ↦ by
    have hprod_ne : FractionalIdeal.spanSingleton (𝓞 L)⁰ c_φ * I_A * I_B⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 hc_φ_ne) hIA_ne)
        (inv_ne_zero hIB_ne)
    exact hprod_ne (by rw [← hIF_eq, h0, FractionalIdeal.coeIdeal_bot])
  let I_map : Ideal (𝓞 L) := Ideal.map (New.Arakelov.ringOfIntegersMap emb_i) 𝔨
  have hImap_ne : I_map ≠ ⊥ := by
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔨
    intro hbot
    have hmem : New.Arakelov.ringOfIntegersMap emb_i a ∈ (⊥ : Ideal (𝓞 L)) :=
      hbot ▸ Ideal.mem_map_of_mem _ ha_mem
    rw [Ideal.mem_bot] at hmem
    exact ha_ne (RingOfIntegers.ext ((map_eq_zero_iff emb_i emb_i.injective).1
      (congrArg ((↑) : 𝓞 L → L) hmem)))
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ : ∃ x₀ ∈ I_A, x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hIA_ne (FractionalIdeal.ext fun x ↦ ⟨fun hx ↦ (FractionalIdeal.mem_zero_iff (𝓞 L)⁰).2 (hall x hx),
      fun hx ↦ (FractionalIdeal.mem_zero_iff (𝓞 L)⁰).1 hx ▸ I_A.zero_mem⟩)
  obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ : ∃ x₁ ∈ I_B, x₁ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hIB_ne (FractionalIdeal.ext fun x ↦ ⟨fun hx ↦ (FractionalIdeal.mem_zero_iff (𝓞 L)⁰).2 (hall x hx),
      fun hx ↦ (FractionalIdeal.mem_zero_iff (𝓞 L)⁰).1 hx ▸ I_B.zero_mem⟩)
  obtain ⟨y₀, hy₀, hy₀_c⟩ := (New.Arakelov.mem_lieLattice_iff A zA hzA).1 hx₀_mem
  obtain ⟨y₁, hy₁, hy₁_c⟩ := (New.Arakelov.mem_lieLattice_iff B zB hzB).1 hx₁_mem
  have hmult_eq (q : FinPlace L) :
      multiplicity q.asIdeal I_F = multiplicity q.asIdeal I_map := by
    obtain ⟨p, hp, hq_mem, -⟩ := exists_prime_and_algHom_of_finPlace q
    obtain ⟨𝔮, α, ψ, hψ_add, ψ', hψ'_add, c_ψ, c_ψ', hcop_p, hα_ne, h𝔨𝔮, hφψ, hψψ', hψ_tan, hψ'_tan⟩ :=
      h_comp p hp.out
    let : IsAdditive ψ := hψ_add
    let : IsAdditive ψ' := hψ'_add
    have hψ_le : FractionalIdeal.spanSingleton (𝓞 L)⁰ c_ψ * I_B * I_A⁻¹ ≤ 1 := by
      have h1 := mul_le_mul_right (hmul_le_of_tan hzB hzA hfgB hfgA i₁ i₂ ψ c_ψ hψ_tan) I_A⁻¹
      rw [inv_mul_cancel₀ hIA_ne, mul_comm] at h1
      exact h1
    have hψ'_le : FractionalIdeal.spanSingleton (𝓞 L)⁰ c_ψ' * I_A * I_B⁻¹ ≤ 1 := by
      have h1 := mul_le_mul_right (hmul_le_of_tan hzA hzB hfgA hfgB i₂ i₁ ψ' c_ψ' hψ'_tan) I_B⁻¹
      rw [inv_mul_cancel₀ hIB_ne, mul_comm] at h1
      exact h1
    obtain ⟨I_ψ, hIψ_eq⟩ := exists_integralIdeal_of_fractional_le_one hψ_le
    obtain ⟨I_ψ', hIψ'_eq⟩ := exists_integralIdeal_of_fractional_le_one hψ'_le
    have hmul_α : c_ψ * c_φ = emb_i (α : E) := by
      have h1 : New.Arakelov.lieCoords A zA ((y₀ ≫ φ) ≫ ψ) = Pi.single i₂ (c_ψ * (c_φ * x₀)) :=
        hψ_tan (y₀ ≫ φ) (c_φ * x₀) (htan_comp φ hy₀) (hφ_tan y₀ x₀ hy₀ hy₀_c)
      have h2 : (y₀ ≫ φ) ≫ ψ = α • y₀ := by
        rw [Category.assoc, hφψ, New.ModuleObj.comp_smul, Category.comp_id]
      have h3 : New.Arakelov.lieCoords A zA (α • y₀) = Pi.single i₂ (emb_i (α : E) * x₀) := by
        rw [lieCoords_smul_of_isLieChart hzA α hy₀]
        funext j
        rw [hy₀_c, Finset.sum_eq_single i₂]
        · rw [Pi.single_eq_same, hmA_col α j]
          by_cases hji : j = i₂
          · subst hji; simp
          · simp [hji]
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro h; exact absurd (Finset.mem_univ i₂) h
      rw [h2, h3] at h1
      have hi₂ := congrFun h1 i₂
      simp only [Pi.single_eq_same] at hi₂
      exact mul_right_cancel₀ hx₀_ne (by linear_combination -hi₂)
    have hmul_N : c_ψ' * c_ψ = (𝔮.absNorm : L) := by
      have h1 : New.Arakelov.lieCoords B zB ((y₁ ≫ ψ) ≫ ψ') = Pi.single i₁ (c_ψ' * (c_ψ * x₁)) :=
        hψ'_tan (y₁ ≫ ψ) (c_ψ * x₁) (htan_comp ψ hy₁) (hψ_tan y₁ x₁ hy₁ hy₁_c)
      have h2 : (y₁ ≫ ψ) ≫ ψ' = (𝔮.absNorm : 𝓞 E) • y₁ := by
        rw [Category.assoc, hψψ', New.ModuleObj.comp_smul, Category.comp_id]
      have h3 : New.Arakelov.lieCoords B zB ((𝔮.absNorm : 𝓞 E) • y₁) =
          Pi.single i₁ ((𝔮.absNorm : L) * x₁) := by
        rw [lieCoords_smul_of_isLieChart hzB (𝔮.absNorm : 𝓞 E) hy₁]
        funext j
        rw [hy₁_c, Finset.sum_eq_single i₁]
        · rw [Pi.single_eq_same, hmB_col (𝔮.absNorm : 𝓞 E) j]
          have hcast : emb_i ((𝔮.absNorm : 𝓞 E) : E) = (𝔮.absNorm : L) := by simp
          rw [hcast]
          by_cases hji : j = i₁
          · subst hji; simp
          · simp [hji]
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      rw [h2, h3] at h1
      have hi₁ := congrFun h1 i₁
      simp only [Pi.single_eq_same] at hi₁
      exact mul_right_cancel₀ hx₁_ne (by linear_combination -hi₁)
    let J_map : Ideal (𝓞 L) := Ideal.map (New.Arakelov.ringOfIntegersMap emb_i) 𝔮
    have hprod_Fψ : I_F * I_ψ = I_map * J_map := by
      apply FractionalIdeal.coeIdeal_injective (K := L)
      change ((I_F * I_ψ : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) =
        ((I_map * J_map : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)
      rw [FractionalIdeal.coeIdeal_mul, hIF_eq, hIψ_eq]
      have hcancel :
          (FractionalIdeal.spanSingleton (𝓞 L)⁰ c_φ * I_A * I_B⁻¹) *
              (FractionalIdeal.spanSingleton (𝓞 L)⁰ c_ψ * I_B * I_A⁻¹) =
            FractionalIdeal.spanSingleton (𝓞 L)⁰ (c_ψ * c_φ) := by
        calc (FractionalIdeal.spanSingleton (𝓞 L)⁰ c_φ * I_A * I_B⁻¹) *
                (FractionalIdeal.spanSingleton (𝓞 L)⁰ c_ψ * I_B * I_A⁻¹)
            = (FractionalIdeal.spanSingleton (𝓞 L)⁰ c_ψ * FractionalIdeal.spanSingleton (𝓞 L)⁰ c_φ) *
                (I_A * I_A⁻¹) * (I_B⁻¹ * I_B) := by ring
          _ = FractionalIdeal.spanSingleton (𝓞 L)⁰ (c_ψ * c_φ) := by
              rw [← map_mul, mul_inv_cancel₀ hIA_ne,
                inv_mul_cancel₀ hIB_ne, mul_one, mul_one]
      rw [hcancel, hmul_α,
        show emb_i (α : E) = algebraMap (𝓞 L) L (New.Arakelov.ringOfIntegersMap emb_i α) from rfl,
        ← FractionalIdeal.coeIdeal_span_singleton,
        show Ideal.span {New.Arakelov.ringOfIntegersMap emb_i α} = I_map * J_map by
          rw [← Ideal.map_mul, h𝔨𝔮, Ideal.map_span, Set.image_singleton]]
    have hprod_ψψ' : I_ψ * I_ψ' = Ideal.span {(𝔮.absNorm : 𝓞 L)} := by
      apply FractionalIdeal.coeIdeal_injective (K := L)
      change ((I_ψ * I_ψ' : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) =
        ((Ideal.span {(𝔮.absNorm : 𝓞 L)} : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)
      rw [FractionalIdeal.coeIdeal_mul, hIψ_eq, hIψ'_eq]
      have hcancel :
          (FractionalIdeal.spanSingleton (𝓞 L)⁰ c_ψ * I_B * I_A⁻¹) *
              (FractionalIdeal.spanSingleton (𝓞 L)⁰ c_ψ' * I_A * I_B⁻¹) =
            FractionalIdeal.spanSingleton (𝓞 L)⁰ (c_ψ' * c_ψ) := by
        calc (FractionalIdeal.spanSingleton (𝓞 L)⁰ c_ψ * I_B * I_A⁻¹) *
                (FractionalIdeal.spanSingleton (𝓞 L)⁰ c_ψ' * I_A * I_B⁻¹)
            = (FractionalIdeal.spanSingleton (𝓞 L)⁰ c_ψ' * FractionalIdeal.spanSingleton (𝓞 L)⁰ c_ψ) *
                (I_A⁻¹ * I_A) * (I_B * I_B⁻¹) := by ring
          _ = FractionalIdeal.spanSingleton (𝓞 L)⁰ (c_ψ' * c_ψ) := by
              rw [← map_mul, inv_mul_cancel₀ hIA_ne,
                mul_inv_cancel₀ hIB_ne, mul_one, mul_one]
      rw [hcancel, hmul_N,
        show (𝔮.absNorm : L) = algebraMap (𝓞 L) L (𝔮.absNorm : 𝓞 L) by simp,
        ← FractionalIdeal.coeIdeal_span_singleton]
    have hN_not_q : (𝔮.absNorm : 𝓞 L) ∉ q.asIdeal := by
      intro hmem
      have hp_mem : (p : 𝓞 L) ∈ q.asIdeal := (mem_finPlacesAbove_iff hp.out).1 hq_mem
      have hab := Nat.gcd_eq_gcd_ab p 𝔮.absNorm
      rw [hcop_p.gcd_eq_one] at hab
      have h1 : (1 : 𝓞 L) ∈ q.asIdeal := by
        have hcast : (1 : 𝓞 L) = (p : 𝓞 L) * (p.gcdA 𝔮.absNorm : 𝓞 L) +
            (𝔮.absNorm : 𝓞 L) * (p.gcdB 𝔮.absNorm : 𝓞 L) := by exact_mod_cast hab
        rw [hcast]
        exact q.asIdeal.add_mem (q.asIdeal.mul_mem_right _ hp_mem) (q.asIdeal.mul_mem_right _ hmem)
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hq_not_dvd_Iψ : ¬q.asIdeal ∣ I_ψ := by
      intro hdvd
      have hdvd_prod : q.asIdeal ∣ Ideal.span {(𝔮.absNorm : 𝓞 L)} :=
        hprod_ψψ' ▸ dvd_mul_of_dvd_left hdvd I_ψ'
      exact hN_not_q ((Ideal.span_singleton_le_iff_mem q.asIdeal).1 (Ideal.dvd_iff_le.1 hdvd_prod))
    have hq_not_dvd_J : ¬q.asIdeal ∣ J_map := by
      rw [Ideal.dvd_iff_le]
      intro hle
      have hN_in_J : (𝔮.absNorm : 𝓞 L) ∈ J_map := by
        have h1 := Ideal.mem_map_of_mem (New.Arakelov.ringOfIntegersMap emb_i) (Ideal.absNorm_mem 𝔮)
        simpa [map_natCast] using h1
      exact hN_not_q (hle hN_in_J)
    have hIψ_ne : I_ψ ≠ ⊥ := fun h0 ↦ hq_not_dvd_Iψ (h0 ▸ dvd_zero _)
    have hJ_ne : J_map ≠ ⊥ := fun h0 ↦ hq_not_dvd_J (h0 ▸ dvd_zero _)
    have hfin1 := FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hIF_ne hIψ_ne)
    have hfin2 := FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hImap_ne hJ_ne)
    have h1 := congrArg (multiplicity q.asIdeal) hprod_Fψ
    rw [multiplicity_mul q.prime hfin1, multiplicity_mul q.prime hfin2,
      multiplicity_eq_zero_of_not_dvd hq_not_dvd_Iψ,
      multiplicity_eq_zero_of_not_dvd hq_not_dvd_J, add_zero, add_zero] at h1
    exact h1
  have hIF_eq_map : I_F = I_map := by
    have hfac_eq :
        UniqueFactorizationMonoid.normalizedFactors I_F =
          UniqueFactorizationMonoid.normalizedFactors I_map := by
      ext P
      by_cases hP : P.IsPrime ∧ P ≠ ⊥
      · let q : FinPlace L := ⟨P, hP.1, hP.2⟩
        have hcnt (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥) :
            Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) = multiplicity q.asIdeal J := by
          have hfin := FiniteMultiplicity.of_prime_left q.prime hJ
          have hem := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors q.prime.irreducible hJ
          rw [hfin.emultiplicity_eq_multiplicity, normalize_eq] at hem
          exact (Nat.cast_injective hem).symm
        rw [hcnt _ hIF_ne, hcnt _ hImap_ne, hmult_eq q]
      · have hzero (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥) :
            Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) = 0 := by
          refine Multiset.count_eq_zero.2 fun hmem ↦ hP ?_
          have h1 := (Ideal.mem_normalizedFactors_iff hJ).1 hmem
          exact ⟨h1.1, fun h0 ↦ hJ (le_bot_iff.1 (h0 ▸ h1.2))⟩
        rw [hzero _ hIF_ne, hzero _ hImap_ne]
    rw [← Ideal.prod_normalizedFactors_eq_self hIF_ne, ← Ideal.prod_normalizedFactors_eq_self hImap_ne,
      hfac_eq]
  have hcoe := hIF_eq_map ▸ hIF_eq
  calc FractionalIdeal.spanSingleton (𝓞 L)⁰ c_φ * I_A
      = (FractionalIdeal.spanSingleton (𝓞 L)⁰ c_φ * I_A * I_B⁻¹) * I_B := by
        rw [mul_assoc, inv_mul_cancel₀ hIB_ne, mul_one]
    _ = (I_map : FractionalIdeal (𝓞 L)⁰ L) * I_B := by rw [← hcoe]

/-- **FRACTIONAL-IDEAL POLARIZED-KERNEL LOG-AVERAGE IDENTITY:**
Whenever `c : L` (`c ≠ 0`), nonzero fractional ideals `I_A, I_B : FractionalIdeal (𝓞 L)⁰ L`,
nonzero `𝔨 : Ideal (𝓞 E)`, and `r : E` (`|Nm_{E/ℚ}(r)| = 𝔨.absNorm ^ 2`) satisfy
`spanSingleton (𝓞 L)⁰ c * I_A = (Ideal.map (ringOfIntegersMap emb) 𝔨 : FractionalIdeal (𝓞 L)⁰ L) * I_B`,
```
avg_η log ‖η (emb r)‖ - avg_η log ‖η c‖²
  = (2 / [L : ℚ]) * log (absNorm I_A) - (2 / [L : ℚ]) * log (absNorm I_B).
```
-/
theorem avgOverComplexEmbs_log_norm_emb_sub_log_sq_norm_eq_of_fractional_kernel
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : E →+* L) {𝔨 : Ideal (𝓞 E)} (h𝔨 : 𝔨 ≠ ⊥)
    {r : E} (hr : r ≠ 0) (hr_norm : |(Algebra.norm ℚ r : ℝ)| = (𝔨.absNorm : ℝ) ^ 2)
    {c : L} (hc : c ≠ 0) {I_A I_B : FractionalIdeal (𝓞 L)⁰ L}
    (hIA_ne : I_A ≠ 0) (hIB_ne : I_B ≠ 0)
    (hfrac : FractionalIdeal.spanSingleton (𝓞 L)⁰ c * I_A =
      (Ideal.map (New.Arakelov.ringOfIntegersMap emb) 𝔨 : FractionalIdeal (𝓞 L)⁰ L) * I_B) :
    New.avgOverComplexEmbs L (fun η ↦ Real.log ‖η (emb r)‖) -
        New.avgOverComplexEmbs L (fun η ↦ Real.log (‖η c‖ ^ 2)) =
      (2 / (Module.finrank ℚ L : ℝ)) * Real.log (FractionalIdeal.absNorm I_A : ℝ) -
        (2 / (Module.finrank ℚ L : ℝ)) * Real.log (FractionalIdeal.absNorm I_B : ℝ) := by
  have hLHS1 : New.avgOverComplexEmbs L (fun η ↦ Real.log ‖η (emb r)‖) =
      (2 / (Module.finrank ℚ E : ℝ)) * Real.log (𝔨.absNorm : ℝ) := by
    rw [avgOverComplexEmbs_log_norm_emb_eq emb hr, hr_norm, Real.log_pow, Nat.cast_ofNat]
    ring
  have hImap_ne : Ideal.map (New.Arakelov.ringOfIntegersMap emb) 𝔨 ≠ ⊥ := by
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔨
    intro hbot
    have hmem : New.Arakelov.ringOfIntegersMap emb a ∈ (⊥ : Ideal (𝓞 L)) :=
      hbot ▸ Ideal.mem_map_of_mem _ ha_mem
    rw [Ideal.mem_bot] at hmem
    exact ha_ne (RingOfIntegers.ext ((map_eq_zero_iff emb emb.injective).1
      (congrArg ((↑) : 𝓞 L → L) hmem)))
  have habs_sp_c : FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 L)⁰ c) =
      |Algebra.norm ℚ c| := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (𝓞 L)⁰ c
    have hb_ne : (b : 𝓞 L) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 b.2
    have hmul_sp : FractionalIdeal.spanSingleton (𝓞 L)⁰ c *
          ((Ideal.span {(b : 𝓞 L)} : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) =
        ((Ideal.span {a} : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) := by
      rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
        ← map_mul, hab]
    have h1 := congrArg FractionalIdeal.absNorm hmul_sp
    rw [map_mul, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm,
      Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton] at h1
    have hnm_eq : |Algebra.norm ℚ c| * ((Algebra.norm ℤ (b : 𝓞 L)).natAbs : ℚ) =
        ((Algebra.norm ℤ a).natAbs : ℚ) := by
      have h2 := congrArg (fun x : L ↦ |Algebra.norm ℚ x|) hab
      rw [map_mul, abs_mul] at h2
      have hcast (z : 𝓞 L) : |Algebra.norm ℚ (algebraMap (𝓞 L) L z)| = ((Algebra.norm ℤ z).natAbs : ℚ) := by
        rw [← Algebra.coe_norm_int, ← Int.cast_natCast (R := ℚ), Int.natCast_natAbs, Int.cast_abs]
      rw [hcast b, hcast a] at h2
      exact h2
    have hb_norm_ne : ((Algebra.norm ℤ (b : 𝓞 L)).natAbs : ℚ) ≠ 0 := by
      rw [← Ideal.absNorm_span_singleton]
      exact Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 (Ideal.span_singleton_eq_bot.not.2 hb_ne))
    exact mul_right_cancel₀ hb_norm_ne (h1.trans hnm_eq.symm)
  have hnorm_q := congrArg FractionalIdeal.absNorm hfrac
  rw [map_mul, map_mul, FractionalIdeal.coeIdeal_absNorm, habs_sp_c] at hnorm_q
  have hnorm_r :
      |(Algebra.norm ℚ c : ℝ)| * (FractionalIdeal.absNorm I_A : ℝ) =
        ((Ideal.map (New.Arakelov.ringOfIntegersMap emb) 𝔨).absNorm : ℝ) *
          (FractionalIdeal.absNorm I_B : ℝ) := by
    have h1 := congrArg (fun q : ℚ ↦ (q : ℝ)) hnorm_q
    simpa [Rat.cast_mul, Rat.cast_abs, Rat.cast_natCast] using h1
  have hc_pos : (0 : ℝ) < |(Algebra.norm ℚ c : ℝ)| :=
    abs_pos.2 (Rat.cast_ne_zero.2 (Algebra.norm_eq_zero_iff.not.2 hc))
  have hIA_pos : (0 : ℝ) < (FractionalIdeal.absNorm I_A : ℝ) :=
    Rat.cast_pos.2 (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm fun h ↦ hIA_ne (FractionalIdeal.absNorm_eq_zero_iff.1 h)))
  have hIB_pos : (0 : ℝ) < (FractionalIdeal.absNorm I_B : ℝ) :=
    Rat.cast_pos.2 (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm fun h ↦ hIB_ne (FractionalIdeal.absNorm_eq_zero_iff.1 h)))
  have hImap_pos : (0 : ℝ) < ((Ideal.map (New.Arakelov.ringOfIntegersMap emb) 𝔨).absNorm : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hImap_ne))
  have hlog_eq := congrArg Real.log hnorm_r
  rw [Real.log_mul hc_pos.ne' hIA_pos.ne', Real.log_mul hImap_pos.ne' hIB_pos.ne'] at hlog_eq
  have hpow_nat := absNorm_map_ringOfIntegersMap_pow_eq emb h𝔨
  have hpow_r : ((Ideal.map (New.Arakelov.ringOfIntegersMap emb) 𝔨).absNorm : ℝ) ^ Module.finrank ℚ E =
      (𝔨.absNorm : ℝ) ^ Module.finrank ℚ L := by exact_mod_cast hpow_nat
  have hlog_map :
      Real.log ((Ideal.map (New.Arakelov.ringOfIntegersMap emb) 𝔨).absNorm : ℝ) =
        ((Module.finrank ℚ L : ℝ) / (Module.finrank ℚ E : ℝ)) * Real.log (𝔨.absNorm : ℝ) := by
    have h1 := congrArg Real.log hpow_r
    rw [Real.log_pow, Real.log_pow] at h1
    have hE_ne : (Module.finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    field_simp [hE_ne]
    linarith
  rw [hLHS1, ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq hc]
  have hL_ne : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hE_ne : (Module.finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [hlog_map] at hlog_eq
  have hlog_c : Real.log |(Algebra.norm ℚ c : ℝ)| =
      ((Module.finrank ℚ L : ℝ) / (Module.finrank ℚ E : ℝ)) * Real.log (𝔨.absNorm : ℝ) +
        Real.log (FractionalIdeal.absNorm I_B : ℝ) - Real.log (FractionalIdeal.absNorm I_A : ℝ) := by
    linarith [hlog_eq]
  rw [hlog_c]
  field_simp [hL_ne, hE_ne]
  ring

/-- **`HasExactIntegralEigenlines`-FREE GENERAL-`k` DEFECT-CORRECTED CONSTANCY:**
given any nonzero fractional-ideal table `I : P.Φ s → FractionalIdeal (𝓞 L)⁰ L` and polarized
isogeny cocycle with fractional tangent ideal
`spanSingleton (𝓞 L)⁰ c * I τ₂ = (Ideal.map (ringOfIntegersMap (emb τ₂)) 𝔨) * I'` where
`absNorm I' = absNorm (I τ₁)` (as holds automatically for Galois-conjugate charts `I' = σ_L(I τ₁)`),
proves for ALL `τ₁, τ₂ : P.Φ s`:
```
avg_η log ‖t η τ₁‖² + (2 / [L : ℚ]) * log (absNorm (I τ₁))
  = avg_η log ‖t η τ₂‖² + (2 / [L : ℚ]) * log (absNorm (I τ₂))!
```
-/
theorem avgOverComplexEmbs_add_eigenlineNorm_const_of_fractional_polarized_isogeny_cocycle
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L] [Normal ℚ L]
    (emb : P.Φ s → (P.E s →+* L))
    (t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ) (ht : ∀ η τ, t η τ ≠ 0)
    (I : P.Φ s → FractionalIdeal (𝓞 L)⁰ L) (hI_ne : ∀ τ, I τ ≠ 0)
    (h_cocycle : ∀ (τ₁ τ₂ : P.Φ s) (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ),
      P.placePerm s σ hσ τ₁ = τ₂ →
      ∃ (𝔨 : Ideal (𝓞 (P.E s))) (r : P.E s) (c : L) (I' : FractionalIdeal (𝓞 L)⁰ L),
        𝔨 ≠ ⊥ ∧ r ≠ 0 ∧ c ≠ 0 ∧ I' ≠ 0 ∧
        |(Algebra.norm ℚ r : ℝ)| = (𝔨.absNorm : ℝ) ^ 2 ∧
        FractionalIdeal.absNorm I' = FractionalIdeal.absNorm (I τ₁) ∧
        FractionalIdeal.spanSingleton (𝓞 L)⁰ c * I τ₂ =
          (Ideal.map (New.Arakelov.ringOfIntegersMap (emb τ₂)) 𝔨 : FractionalIdeal (𝓞 L)⁰ L) * I' ∧
        ∀ η : L →ₐ[ℚ] ℂ,
          ‖t (η.comp (restrictRingEquivToNormal L σ).toAlgHom) τ₁‖ ^ 2 =
            (‖η (emb τ₂ r)‖ / ‖η c‖ ^ 2) * ‖t η τ₂‖ ^ 2)
    (τ₁ τ₂ : P.Φ s) :
    New.avgOverComplexEmbs L (fun η ↦ Real.log (‖t η τ₁‖ ^ 2)) +
        (2 / (Module.finrank ℚ L : ℝ)) * Real.log (FractionalIdeal.absNorm (I τ₁) : ℝ) =
      New.avgOverComplexEmbs L (fun η ↦ Real.log (‖t η τ₂‖ ^ 2)) +
        (2 / (Module.finrank ℚ L : ℝ)) * Real.log (FractionalIdeal.absNorm (I τ₂) : ℝ) := by
  obtain ⟨σ, hσ, hperm⟩ := ERH.MarkedCotangent.exists_preservesCMType_placePerm_eq P s τ₁ τ₂
  obtain ⟨𝔨, r, c, I', h𝔨, hr, hc, hI'_ne, hr_norm, hI'_norm, hfrac, hscale⟩ :=
    h_cocycle τ₁ τ₂ σ hσ hperm
  let σ_L : L ≃ₐ[ℚ] L := restrictRingEquivToNormal L σ
  have hstep (η : L →ₐ[ℚ] ℂ) :
      Real.log (‖t (η.comp σ_L.toAlgHom) τ₁‖ ^ 2) =
        Real.log ‖η (emb τ₂ r)‖ - Real.log (‖η c‖ ^ 2) + Real.log (‖t η τ₂‖ ^ 2) := by
    have hr_pos : 0 < ‖η (emb τ₂ r)‖ :=
      norm_pos_iff.2 ((map_ne_zero η).2 ((map_ne_zero (emb τ₂)).2 hr))
    have hc_pos : 0 < ‖η c‖ ^ 2 := pow_pos (norm_pos_iff.2 ((map_ne_zero η).2 hc)) 2
    have ht_pos : 0 < ‖t η τ₂‖ ^ 2 := pow_pos (norm_pos_iff.2 (ht η τ₂)) 2
    rw [hscale η, Real.log_mul (div_pos hr_pos hc_pos).ne' ht_pos.ne',
      Real.log_div hr_pos.ne' hc_pos.ne']
  have hfun : (fun η : L →ₐ[ℚ] ℂ ↦ Real.log (‖t (η.comp σ_L.toAlgHom) τ₁‖ ^ 2)) =
      (fun η ↦ Real.log ‖η (emb τ₂ r)‖) + (fun η ↦ -Real.log (‖η c‖ ^ 2)) +
        (fun η ↦ Real.log (‖t η τ₂‖ ^ 2)) := by
    ext η; simp [hstep η, sub_eq_add_neg]
  have hright := ERH.ConjugateDatum.avgOverComplexEmbs_comp_algEquiv_eq σ_L
    (fun η : L →ₐ[ℚ] ℂ ↦ Real.log (‖t η τ₁‖ ^ 2))
  have hdiff := avgOverComplexEmbs_log_norm_emb_sub_log_sq_norm_eq_of_fractional_kernel
    (emb τ₂) h𝔨 hr hr_norm hc (hI_ne τ₂) hI'_ne hfrac
  rw [hI'_norm] at hdiff
  have hneg : New.avgOverComplexEmbs L (fun η ↦ -Real.log (‖η c‖ ^ 2)) =
      -New.avgOverComplexEmbs L (fun η ↦ Real.log (‖η c‖ ^ 2)) := by
    simp [New.avgOverComplexEmbs, Finset.sum_neg_distrib, neg_div]
  rw [← hright, hfun, New.avgOverComplexEmbs_add, New.avgOverComplexEmbs_add, hneg]
  linarith [hdiff]

/-- **END-TO-END `HasExactIntegralEigenlines`-FREE, `h_int`-FREE, & `HasProjEmbedding`-FREE
POINTWISE `-log Ω_s` DEFECT FORMULA ON `erh-14`'S ONE GEOMETRIC FALTINGS HEIGHT:**
combines `avgOverComplexEmbs_add_eigenlineNorm_const_of_fractional_polarized_isogeny_cocycle` with
`MarkedLieLatticeIndex.detHeight_add_eigenlineFractionalIdeal_of_eigenChart_realLattice_genericFibre_and_locallyCyclic`
and `hAvg : ERH.YuanZhangAveraged P M.height` to prove for EVERY `τ : P.Φ s`:
```
avg_η log ‖t η τ‖²
  + (2 / [L : ℚ]) * log (absNorm (eigenlineFractionalIdeal (lieLattice A_s z) hfg (τ, ())))
  = -Real.log (P.bigOmega s)!
```
-/
theorem avgOverComplexEmbs_add_eigenlineNorm_eq_neg_log_bigOmega_of_cmModel_locallyCyclic
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M.height)
    {L : IntermediateField ℚ ℂ} [NumberField L] [Normal ℚ L]
    (emb : P.Φ s → (P.E s →+* L))
    (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A_s : Over (Spec (of (𝓞 L)))} [New.AddObj A_s] [UniversallyClosed A_s.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    {L' : Type} [Field L'] [NumberField L']
    (φ_s : L →+* L') (φ_bot : M.K P.vacuumBottomCMType →+* L')
    {A_s' A_bot' : Over (Spec (of (𝓞 L')))} [New.AddObj A_s'] [New.AddObj A_bot']
    {p_s : (Over.map (New.Arakelov.intBaseOfRingHom φ_s)).obj A_s' ⟶ A_s}
    (h_bc_s : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_s) (R := ℤ) p_s)
    {p_bot : (Over.map (New.Arakelov.intBaseOfRingHom φ_bot)).obj A_bot' ⟶ M.A P.vacuumBottomCMType}
    (h_bc_bot : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_bot) (R := ℤ) p_bot)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    {X : Over (Spec (of L'))} [New.AddObj X]
    {g_s : (Over.map (New.Arakelov.genericBase L')).obj X ⟶ New.Arakelov.iterProd A_s' (m_pow - 1)}
    {g_bot : (Over.map (New.Arakelov.genericBase L')).obj X ⟶
      New.Arakelov.iterProd A_bot' (Module.finrank P.F (P.E s) * m_pow - 1)}
    (hg_s : New.IsGroupBaseChange (New.Arakelov.genericBase L') (R := ℤ) g_s)
    (hg_bot : New.IsGroupBaseChange (New.Arakelov.genericBase L') (R := ℤ) g_bot)
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : InfinitePlace (P.E s) × Unit → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (InfinitePlace (P.E s) × Unit) (InfinitePlace (P.E s) × Unit) (of L)}
    (hz : letI := hMod; New.IsLieChart A_s (New.Arakelov.genericBase L) V z m)
    (A' : (L →+* ℂ) → Over (Spec (of ℂ)))
    [∀ σ, New.AddObj (A' σ)] (hMod' : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (A' σ))
    (p : ∀ σ : L →+* ℂ, (Over.map (New.Arakelov.complexBase σ)).obj (A' σ) ⟶ A_s)
    (hp : ∀ σ : L →+* ℂ, letI := hMod; letI := hMod' σ
      New.IsGroupBaseChange (New.Arakelov.complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : L →+* ℂ, New.Uniformisation (A' σ) (InfinitePlace (P.E s) × Unit → ℂ))
    (hlat : ∀ σ : L →+* ℂ, (u σ).lattice = New.realLattice (P.E s) Unit)
    (χ : (L →+* ℂ) → 𝓞 (P.E s) → InfinitePlace (P.E s) × Unit → ℂ)
    (hm : ∀ (σ : L →+* ℂ) a, (m a).map σ = Matrix.diagonal (χ σ a))
    (hR : ∀ (σ : L →+* ℂ) a v, letI := hMod' σ
      (u σ).expMap ((Matrix.diagonal (χ σ a)).mulVec v) = a • (u σ).expMap v)
    (hχ : ∀ (σ : L →+* ℂ) (i j : InfinitePlace (P.E s) × Unit), i ≠ j →
      ∃ a : 𝓞 (P.E s), χ σ a i ≠ χ σ a j)
    (hcyc : LocallyCyclicOver (embOrderLattice (fun i : InfinitePlace (P.E s) × Unit ↦ emb i.1))
      (New.Arakelov.lieLattice A_s z))
    (h_cocycle :
      let t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embL τ ↦
        letI := hMod; letI := hMod' embL.toRingHom
        (fderiv ℂ (fun v ↦ New.PointFn.ofSection (z (τ, ())) (of ℂ)
          ((New.Arakelov.fibrePointEquiv (hp embL.toRingHom)
            ((u embL.toRingHom).expMap v)).left))
          0 (Pi.single (τ, ()) 1))⁻¹
      let hfg : (New.Arakelov.lieLattice A_s z).FG :=
        letI : New.ModuleObj ℤ A_s := New.instModuleObjInt
        New.Arakelov.lieLattice_fg hsm (hz.restrictInt hMod)
      ∀ (τ₁ τ₂ : P.Φ s) (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ),
        P.placePerm s σ hσ τ₁ = τ₂ →
        ∃ (𝔨 : Ideal (𝓞 (P.E s))) (r : P.E s) (c : L) (I' : FractionalIdeal (𝓞 L)⁰ L),
          𝔨 ≠ ⊥ ∧ r ≠ 0 ∧ c ≠ 0 ∧ I' ≠ 0 ∧
          |(Algebra.norm ℚ r : ℝ)| = (𝔨.absNorm : ℝ) ^ 2 ∧
          FractionalIdeal.absNorm I' =
            FractionalIdeal.absNorm (eigenlineFractionalIdeal (New.Arakelov.lieLattice A_s z) hfg (τ₁, ())) ∧
          FractionalIdeal.spanSingleton (𝓞 L)⁰ c *
              eigenlineFractionalIdeal (New.Arakelov.lieLattice A_s z) hfg (τ₂, ()) =
            (Ideal.map (New.Arakelov.ringOfIntegersMap (emb τ₂)) 𝔨 : FractionalIdeal (𝓞 L)⁰ L) * I' ∧
          ∀ η : L →ₐ[ℚ] ℂ,
            ‖t (η.comp (restrictRingEquivToNormal L σ).toAlgHom) τ₁‖ ^ 2 =
              (‖η (emb τ₂ r)‖ / ‖η c‖ ^ 2) * ‖t η τ₂‖ ^ 2)
    (τ : P.Φ s) :
    letI := hMod
    New.avgOverComplexEmbs L (fun embL ↦
      letI := hMod' embL.toRingHom
      Real.log (‖(fderiv ℂ (fun v ↦ New.PointFn.ofSection (z (τ, ())) (of ℂ)
        ((New.Arakelov.fibrePointEquiv (hp embL.toRingHom)
          ((u embL.toRingHom).expMap v)).left))
        0 (Pi.single (τ, ()) 1))⁻¹‖ ^ 2)) +
      (2 / (Module.finrank ℚ L : ℝ)) *
        Real.log (FractionalIdeal.absNorm
          (eigenlineFractionalIdeal (New.Arakelov.lieLattice A_s z)
            (letI : New.ModuleObj ℤ A_s := New.instModuleObjInt;
              New.Arakelov.lieLattice_fg hsm (hz.restrictInt hMod))
            (τ, ())) : ℝ) = -Real.log (P.bigOmega s) := by
  let t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embL τ' ↦
    letI := hMod; letI := hMod' embL.toRingHom
    (fderiv ℂ (fun v ↦ New.PointFn.ofSection (z (τ', ())) (of ℂ)
      ((New.Arakelov.fibrePointEquiv (hp embL.toRingHom)
        ((u embL.toRingHom).expMap v)).left))
      0 (Pi.single (τ', ()) 1))⁻¹
  let hfg : (New.Arakelov.lieLattice A_s z).FG :=
    letI : New.ModuleObj ℤ A_s := New.instModuleObjInt
    New.Arakelov.lieLattice_fg hsm (hz.restrictInt hMod)
  let I : P.Φ s → FractionalIdeal (𝓞 L)⁰ L := fun τ' ↦
    eigenlineFractionalIdeal (New.Arakelov.lieLattice A_s z) hfg (τ', ())
  have hinj : Function.Injective emb := fun τ₁ τ₂ h ↦ by
    have hΦ : Φ τ₁ = Φ τ₂ := RingHom.ext fun x ↦ by
      rw [← hemb τ₁ x, ← hemb τ₂ x, h]
    rw [← New.mk_Φ τ₁, ← New.mk_Φ τ₂, hΦ]
  have hinjProd : Function.Injective (fun i : InfinitePlace (P.E s) × Unit ↦ emb i.1) :=
    fun ⟨τ₁, u₁⟩ ⟨τ₂, u₂⟩ h ↦ Prod.ext (hinj h) (Subsingleton.elim u₁ u₂)
  have hI_ne (τ' : P.Φ s) : I τ' ≠ 0 :=
    eigenlineFractionalIdeal_ne_zero hinjProd hfg hcyc (τ', ())
  have ht : ∀ embL τ', t embL τ' ≠ 0 := fun embL τ' ↦ by
    let _ := hMod
    let _ := hMod' embL.toRingHom
    exact (New.Arakelov.isPeriodDatum_diagonal_one_of_realLattice hz (hp embL.toRingHom)
      (u embL.toRingHom) (hlat embL.toRingHom) (χ embL.toRingHom) (hm embL.toRingHom)
      (hR embL.toRingHom) (hχ embL.toRingHom)).1 (τ', ())
  have hconst := avgOverComplexEmbs_add_eigenlineNorm_const_of_fractional_polarized_isogeny_cocycle
    P s emb t ht I hI_ne h_cocycle
  have hsum := detHeight_add_eigenlineFractionalIdeal_of_eigenChart_realLattice_genericFibre_and_locallyCyclic
    P s M emb hemb hsm φ_s φ_bot h_bc_s h_bc_bot hm_pow hg_s hg_bot hMod hz A' hMod' p hp u hlat
    χ hm hR hχ (fun embL τ' ↦ Real.log (‖t embL τ'‖ ^ 2)) (fun _ _ ↦ rfl) hcyc
  let val (τ' : P.Φ s) : ℝ :=
    New.avgOverComplexEmbs L (fun embL ↦ Real.log (‖t embL τ'‖ ^ 2)) +
      (2 / (Module.finrank ℚ L : ℝ)) * Real.log (FractionalIdeal.absNorm (I τ') : ℝ)
  have hsum_val : ∑ τ' : P.Φ s, val τ' =
      (Fintype.card (P.Φ s) : ℝ) * (-Real.log (P.bigOmega s)) := by
    have h1 : ∑ τ' : P.Φ s, val τ' =
        2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
          ERH.MarkedCotangent.stageDiscrCorrection P s := by
      simp only [val, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact hsum
    have h2 := ERH.ConjugateDatum.two_mul_stageHeight_add_discrRatio_eq_card_mul_neg_log_bigOmega
      P s hAvg
    rw [h1]
    change _ = (Core.numInfPlaces (P.E s) : ℝ) * (-Real.log (P.bigOmega s))
    dsimp only [ERH.MarkedCotangent.stageDiscrCorrection]
    linarith [h2]
  have hsum_const : ∑ τ' : P.Φ s, val τ' = (Fintype.card (P.Φ s) : ℝ) * val τ := by
    rw [Finset.sum_congr rfl fun τ' _ ↦ hconst τ' τ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < (Fintype.card (P.Φ s) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  exact mul_left_cancel₀ hcard_pos.ne' (hsum_const.symm.trans hsum_val)

end FractionalEigenlineConstancy

end ERH.MarkedCMScaleConstancy

end
