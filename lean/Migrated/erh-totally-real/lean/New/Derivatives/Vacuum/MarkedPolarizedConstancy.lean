import New.Derivatives.Vacuum.MarkedCMScaleConstancy
import New.Derivatives.Vacuum.MarkedPolarizedEndpoint
import New.Derivatives.Vacuum.MarkedScaleEquivariance

/-!
# Dedekind Moving Lemma, Global Integral `homTangent` Compatibility, & `MarkedPolarizedEndpoint` Norm-Identity Discharge

Owned by `carbon-21` (`EF-PLAN-001` LANE HEIGHTS, receiver `carbon-5`). Bridges
`MarkedCMScaleConstancy` (`span_eigenTangent_eq_map_kernelIdeal`,
`abs_norm_sq_eq_pow_finrank_of_span_natCast_eq_mul_star`) directly into `carbon-5`'s
`MarkedPolarizedEndpoint` (`eventually_hasOneSidedConjugateDatum_of_polarizedReciprocity_separatingRows`)
and `erh-23`'s `MarkedPolarizedAverage` (`avg_log_scale_sub_of_polarizedHom`):

1. **§1 (`exists_coprime_ideal_mul_eq_span`):**
   Unconditional Dedekind moving lemma for EVERY number field `E`, EVERY nonzero ideal
   `𝔨 : Ideal (𝓞 E)`, and EVERY prime `p`: constructs a prime-to-`p` integral ideal `𝔮` and
   nonzero `α : 𝓞 E` with `p.Coprime 𝔮.absNorm` and `𝔨 * 𝔮 = Ideal.span {α}` (via CRT).
2. **§2 (`homTangent_of_integral_morphism`, `homTangent_single_eq_single_of_tangentMap`):**
   Derives the complex-fibre `MarkedPrincipalCMStage.Periods.homTangent` of the pullback of ANY
   global integral additive morphism `φ : A_L ⟶ B_L` over `Spec (𝓞 L)` directly from its
   algebraic `New.Arakelov.tangentMapₗ` via `IsogenyPeriods.fderiv_chart_comp_hom_eq_mulVec` and
   `MarkedPrincipalCMStage.Periods.deriv`.
3. **§3 (`avg_log_scale_eq_of_integral_polarized_isogeny`, `avg_log_scale_const_of_withinRow_and_rowReps`,
   `eventually_hasOneSidedConjugateDatum_of_integralPolarizedIsogenies_rowReps`):**
   - Discharges `a : L`, `a ≠ 0`, `|(Algebra.norm ℚ a : ℝ)| ^ 2 = (q : ℝ) ^ Module.finrank ℚ L`,
     and `∀ emb, homTangent ... = Pi.single j (emb a)` in `MarkedPolarizedEndpoint.lean:398-413`
     directly from ONE global integral `q`-polarized isogeny `φ : A_L ⟶ B_L` over `Spec (𝓞 L)`
     with kernel ideal `𝔨` (`Ideal.span {(q : 𝓞 (P.E s))} = 𝔨 * star 𝔨`) and prime-to-`p`
     complementary isogenies;
   - Reduces `∀ j : P.Φ s` (`[E_s : F] * [k : ℚ]` comparisons) to within-row constancy plus ONLY
     `[k : ℚ]` row representatives (`∀ ρ : InfinitePlace k`, independent of stage `s`, and
     vacuously empty for `k = ℚ`!).
-/

noncomputable section

namespace ERH.MarkedPolarizedConstancy

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space
  Ideal Finset Fintype ERH.MarkedCMTypeLattice ERH.MarkedCMScaleConstancy
  ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical

/-! ## §1. Unconditional Dedekind Moving Lemma (`exists_coprime_ideal_mul_eq_span`) -/

section MovingLemma

/-- **Unconditional Dedekind Moving Lemma for EVERY number field `E`:**
for every nonzero ideal `𝔨 : Ideal (𝓞 E)` and every prime `p`, there exist an integral ideal
`𝔮 : Ideal (𝓞 E)` with `p.Coprime 𝔮.absNorm` and a nonzero element `α : 𝓞 E` such that
`𝔨 * 𝔮 = Ideal.span {α}`. -/
theorem exists_coprime_ideal_mul_eq_span
    {E : Type} [Field E] [NumberField E] {𝔨 : Ideal (𝓞 E)} (h𝔨 : 𝔨 ≠ ⊥)
    (p : ℕ) [hp : Fact p.Prime] :
    ∃ (𝔮 : Ideal (𝓞 E)) (α : 𝓞 E),
      p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} := by
  -- Collect all primes dividing `p` together with all primes dividing `𝔨`.
  let S_p : Finset (FinPlace E) := finPlacesAbove E p
  let S_𝔨 : Finset (FinPlace E) :=
    (UniqueFactorizationMonoid.normalizedFactors 𝔨).toFinset.attach.image fun P ↦
      have hP := (Ideal.mem_normalizedFactors_iff h𝔨).1 (Multiset.mem_toFinset.1 P.2)
      ⟨P.1, hP.1, fun h0 ↦ h𝔨 (le_bot_iff.1 (h0 ▸ hP.2))⟩
  let S : Finset (FinPlace E) := S_p ∪ S_𝔨
  let m (q : FinPlace E) : ℕ := multiplicity q.asIdeal 𝔨
  -- Target modulus `M q`: `q ^ (m q + 1)` for `q ∈ S_p`, and `q ^ (m q)` for `q ∈ S \ S_p`.
  let M (q : FinPlace E) : Ideal (𝓞 E) :=
    if q ∈ S_p then q.asIdeal ^ (m q + 1) else q.asIdeal ^ (m q)
  -- For each `q ∈ S_p`, pick `π q ∈ q ^ (m q) \ q ^ (m q + 1)`.
  have hπ_ex (q : FinPlace E) : ∃ x : 𝓞 E, x ∈ q.asIdeal ^ (m q) ∧ x ∉ q.asIdeal ^ (m q + 1) := by
    have hnot : ¬q.asIdeal ^ (m q) ≤ q.asIdeal ^ (m q + 1) := by
      intro hle
      have hdvd : q.asIdeal ^ (m q + 1) ∣ q.asIdeal ^ (m q) := Ideal.dvd_iff_le.2 hle
      have hfin := FiniteMultiplicity.of_prime_left q.prime (pow_ne_zero (m q) q.ne_bot)
      have hem := emultiplicity_le_emultiplicity_of_dvd_right (a := q.asIdeal) hdvd
      rw [emultiplicity_pow_self q.ne_bot q.prime.not_isUnit,
        emultiplicity_pow_self q.ne_bot q.prime.not_isUnit] at hem
      have : m q + 1 ≤ m q := Nat.cast_le.1 hem
      omega
    exact IsConcreteLE.not_le_iff_exists.1 hnot
  choose π hπ_mem hπ_not using hπ_ex
  -- CRT idempotents `e q` on `S`: `e q ≡ 1 (mod M q)` and `e q ≡ 0 (mod M q')` for `q' ∈ S \ {q}`.
  have hcrt (q : FinPlace E) (hq : q ∈ S) :
      ∃ e : 𝓞 E, e - 1 ∈ M q ∧ ∀ q' ∈ S, q' ≠ q → e ∈ M q' := by
    let Jq : Ideal (𝓞 E) := ∏ q' ∈ S.erase q, M q'
    have hcop : IsCoprime (M q) Jq := by
      refine IsCoprime.prod_right fun q' hq' ↦ ?_
      have hne : q' ≠ q := (Finset.mem_erase.1 hq').1
      have hq_max : q.asIdeal.IsMaximal := q.isPrime.isMaximal q.ne_bot
      have hq'_max : q'.asIdeal.IsMaximal := q'.isPrime.isMaximal q'.ne_bot
      have hne_id : q.asIdeal ≠ q'.asIdeal := fun h ↦ hne (IsDedekindDomain.HeightOneSpectrum.ext h.symm)
      have hc : IsCoprime q.asIdeal q'.asIdeal :=
        Ideal.isCoprime_iff_sup_eq.2 (hq_max.coprime_of_ne hq'_max hne_id)
      dsimp only [M]
      split_ifs <;> exact hc.pow_left.pow_right
    obtain ⟨u, hu, e, he, hue⟩ := Submodule.mem_sup.1
      ((Ideal.isCoprime_iff_sup_eq.1 hcop) ▸ Submodule.mem_top : (1 : 𝓞 E) ∈ M q ⊔ Jq)
    refine ⟨e, ?_, fun q' hq' hne ↦ ?_⟩
    · have : e - 1 = -u := by linear_combination hue
      rw [this]; exact (M q).neg_mem hu
    · have hle : Jq ≤ M q' := by
        dsimp only [Jq]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne, hq'⟩)]
        exact Ideal.mul_le_left
      exact hle he
  choose e_crt he_one he_zero using hcrt
  let α : 𝓞 E := ∑ q ∈ S_p.attach, e_crt q.1 (Finset.mem_union_left _ q.2) * π q.1
  -- For `q ∈ S_p`: `α - π q ∈ q ^ (m q + 1)`, so `α ∈ q ^ (m q)` and `α ∉ q ^ (m q + 1)`.
  have hα_Sp (q : FinPlace E) (hq : q ∈ S_p) :
      α - π q ∈ q.asIdeal ^ (m q + 1) := by
    have hsplit : α = e_crt q (Finset.mem_union_left _ hq) * π q +
        ∑ q' ∈ S_p.attach.erase ⟨q, hq⟩, e_crt q'.1 (Finset.mem_union_left _ q'.2) * π q'.1 :=
      (Finset.add_sum_erase _ _ (Finset.mem_attach S_p ⟨q, hq⟩)).symm
    rw [hsplit]
    have hdiff : e_crt q (Finset.mem_union_left _ hq) * π q +
        (∑ q' ∈ S_p.attach.erase ⟨q, hq⟩, e_crt q'.1 (Finset.mem_union_left _ q'.2) * π q'.1) - π q =
        (e_crt q (Finset.mem_union_left _ hq) - 1) * π q +
        ∑ q' ∈ S_p.attach.erase ⟨q, hq⟩, e_crt q'.1 (Finset.mem_union_left _ q'.2) * π q'.1 := by ring
    rw [hdiff]
    refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun q' hq' ↦ ?_)
    · have h1 := he_one q (Finset.mem_union_left _ hq)
      simp only [M, hq, ↓reduceIte] at h1
      exact Ideal.mul_mem_right (π q) _ h1
    · have hne : q'.1 ≠ q := fun h ↦ (Finset.mem_erase.1 hq').1 (Subtype.ext h)
      have h1 := he_zero q'.1 (Finset.mem_union_left _ q'.2) q (Finset.mem_union_left _ hq) hne.symm
      simp only [M, hq, ↓reduceIte] at h1
      exact Ideal.mul_mem_right (π q'.1) _ h1
  have hα_not_Sp (q : FinPlace E) (hq : q ∈ S_p) : α ∉ q.asIdeal ^ (m q + 1) := by
    intro hmem
    have h1 : α - (α - π q) = π q := sub_sub_cancel α (π q)
    exact hπ_not q (h1 ▸ Ideal.sub_mem _ hmem (hα_Sp q hq))
  have hα_in_Sp (q : FinPlace E) (hq : q ∈ S_p) : α ∈ q.asIdeal ^ (m q) := by
    have h1 : α = (α - π q) + π q := (sub_add_cancel α (π q)).symm
    rw [h1]
    have hle : q.asIdeal ^ (m q + 1) ≤ q.asIdeal ^ (m q) :=
      Ideal.pow_le_pow_right (Nat.le_succ _)
    exact Ideal.add_mem _ (hle (hα_Sp q hq)) (hπ_mem q)
  have hα_in_notSp (q : FinPlace E) (hq : q ∈ S) (hnot : q ∉ S_p) : α ∈ q.asIdeal ^ (m q) := by
    refine Ideal.sum_mem _ fun q' _ ↦ ?_
    have hne : q'.1 ≠ q := fun h ↦ hnot (h ▸ q'.2)
    have h1 := he_zero q'.1 (Finset.mem_union_left _ q'.2) q hq hne.symm
    simp only [M, hnot, ↓reduceIte] at h1
    exact Ideal.mul_mem_right (π q'.1) _ h1
  -- Show `α ≠ 0` (since `S_p` is nonempty!) and `𝔨 ∣ Ideal.span {α}`.
  have hSp_ne : S_p.Nonempty := by
    have h_ne_top : Ideal.span {(p : 𝓞 E)} ≠ ⊤ := by
      intro htop
      have h1 : (Ideal.span {(p : 𝓞 E)}).absNorm = 1 := by rw [htop, Ideal.absNorm_top]
      have h2 : (Ideal.span {(p : 𝓞 E)}).absNorm = p ^ Module.finrank ℚ E := by
        rw [Ideal.absNorm_span_singleton]
        have h3 : Algebra.norm ℤ ((p : ℤ) : 𝓞 E) = (p : ℤ) ^ Module.finrank ℚ E := by
          simpa [NumberField.RingOfIntegers.rank E] using
            Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 E) (p : ℤ)
        rw [show (p : 𝓞 E) = ((p : ℤ) : 𝓞 E) from (Int.cast_natCast _).symm, h3,
          Int.natAbs_pow, Int.natAbs_natCast]
      rw [h2] at h1
      have hgt : 1 < p ^ Module.finrank ℚ E := one_lt_pow₀ hp.out.one_lt Module.finrank_pos.ne'
      omega
    obtain ⟨𝔓, h𝔓_max, h𝔓_le⟩ := Ideal.exists_le_maximal _ h_ne_top
    have hp_mem : (p : 𝓞 E) ∈ 𝔓 := h𝔓_le (Ideal.subset_span rfl)
    have h𝔓_ne : 𝔓 ≠ ⊥ := fun h0 ↦ hp.out.ne_zero (Nat.cast_eq_zero.1 (h0 ▸ hp_mem))
    exact ⟨⟨𝔓, h𝔓_max.isPrime, h𝔓_ne⟩, (mem_finPlacesAbove_iff hp.out).2 hp_mem⟩
  have hα_ne : α ≠ 0 := by
    obtain ⟨q₀, hq₀⟩ := hSp_ne
    intro h0
    exact hα_not_Sp q₀ hq₀ (h0 ▸ zero_mem _)
  have h𝔨_dvd : 𝔨 ∣ Ideal.span {α} := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors h𝔨
      (Ideal.span_singleton_eq_bot.not.2 hα_ne), Multiset.le_iff_count]
    intro P
    by_cases hP : P ∈ UniqueFactorizationMonoid.normalizedFactors 𝔨
    · have hP' := (Ideal.mem_normalizedFactors_iff h𝔨).1 hP
      have hP_ne : P ≠ ⊥ := fun h0 ↦ h𝔨 (le_bot_iff.1 (h0 ▸ hP'.2))
      let q : FinPlace E := ⟨P, hP'.1, hP_ne⟩
      have hq_in_S𝔨 : q ∈ S_𝔨 :=
        Finset.mem_image.2 ⟨⟨P, Multiset.mem_toFinset.2 hP⟩, Finset.mem_attach _ _, rfl⟩
      have hα_pow : α ∈ q.asIdeal ^ (m q) := by
        by_cases hq_Sp : q ∈ S_p
        · exact hα_in_Sp q hq_Sp
        · exact hα_in_notSp q (Finset.mem_union_right _ hq_in_S𝔨) hq_Sp
      have hcnt (J : Ideal (𝓞 E)) (hJ : J ≠ ⊥) :
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) = multiplicity q.asIdeal J := by
        have hfin := FiniteMultiplicity.of_prime_left q.prime hJ
        have hem := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors q.prime.irreducible hJ
        rw [hfin.emultiplicity_eq_multiplicity, normalize_eq] at hem
        exact (Nat.cast_injective hem).symm
      rw [hcnt 𝔨 h𝔨, hcnt _ (Ideal.span_singleton_eq_bot.not.2 hα_ne)]
      have hdvd_pow : q.asIdeal ^ (m q) ∣ Ideal.span {α} :=
        Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hα_pow)
      have hfin := FiniteMultiplicity.of_prime_left q.prime (Ideal.span_singleton_eq_bot.not.2 hα_ne)
      exact (hfin.pow_dvd_iff_le_multiplicity).1 hdvd_pow
    · rw [Multiset.count_eq_zero.2 hP]
      exact Nat.zero_le _
  obtain ⟨𝔮, h𝔮⟩ := h𝔨_dvd
  have h𝔮_ne : 𝔮 ≠ ⊥ := fun h0 ↦ by
    rw [h0, Ideal.mul_bot] at h𝔮
    exact hα_ne (Ideal.span_singleton_eq_bot.1 h𝔮)
  have hcop : p.Coprime 𝔮.absNorm := by
    rw [hp.out.coprime_iff_not_dvd]
    intro hdvd
    have hvp_pos : 0 < 𝔮.absNorm.factorization p :=
      Nat.pos_of_ne_zero ((hp.out.dvd_iff_one_le_factorization
        (Ideal.absNorm_eq_zero_iff.not.2 h𝔮_ne)).1 hdvd |> Nat.pos_iff_ne_zero.1)
    rw [absNorm_factorization_eq_sum_finPlacesAbove h𝔮_ne hp.out] at hvp_pos
    obtain ⟨q, hq_mem, hq_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvp_pos.ne'
    have hmult_𝔮_pos : 0 < multiplicity q.asIdeal 𝔮 :=
      Nat.pos_of_ne_zero (right_ne_zero_of_mul hq_pos)
    have hmult_add : multiplicity q.asIdeal (Ideal.span {α}) =
        multiplicity q.asIdeal 𝔨 + multiplicity q.asIdeal 𝔮 := by
      rw [h𝔮, multiplicity_mul q.prime (FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero h𝔨 h𝔮_ne))]
    have hge : m q + 1 ≤ multiplicity q.asIdeal (Ideal.span {α}) := by
      dsimp only [m]; omega
    have hpow : q.asIdeal ^ (m q + 1) ∣ Ideal.span {α} :=
      (pow_dvd_pow q.asIdeal hge).trans (pow_multiplicity_dvd q.asIdeal (Ideal.span {α}))
    exact hα_not_Sp q hq_mem ((Ideal.span_singleton_le_iff_mem _).1 (Ideal.le_of_dvd hpow))
  exact ⟨𝔮, α, hcop, hα_ne, h𝔮.symm⟩

end MovingLemma

/-! ## §2. Exact `homTangent` Compatibility with Global Integral `tangentMapₗ` -/

section HomTangentBridge

open New.Arakelov (genericBase intBaseOfRingHom tangentMapₗ genDualBase_eq
  fderiv_chart_comp_hom_eq_mulVec)

/-- **Complex-fibre `homTangent` of a base-changed integral morphism equals `emb(tangentMapₗ)`:**
Let `S : MarkedPrincipalCMStage P s TM.K` and let `A_L, B_L / Spec (𝓞 L)` be base changes of
`S.principal.group` along `inc : TM.K →+* L` and `inc' : TM.K →+* L`, with pulled-back charts
`w_A = pullChart pA w` and `w_B = pullChart pB w`. For ANY integral additive morphism `φ : A_L ⟶ B_L`
over `Spec (𝓞 L)` and ANY embedding `emb : L →ₐ[ℚ] ℂ`, if `φ_emb` is the induced complex-fibre
morphism from `(S.principal.group)_{emb ∘ inc}` to `(S.principal.group)_{emb ∘ inc'}` commuting
with the base-change projections (`φ_emb ≫ c' = c ≫ φ` on complex points), then
`(S.reciprocityPeriods powers hw dual (emb ∘ inc)).val.homTangent (emb ∘ inc') φ_emb z`
equals `((LinearMap.toMatrix' (tangentMapₗ φ w_B hzA hzB (genDualBase_eq L))).map emb).mulVec z`! -/
theorem homTangent_eq_mulVec_of_integral_morphism
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (inc inc' : TM.K →+* L)
    {A_L B_L : Over (Spec (of (𝓞 L)))} [AddObj A_L] [AddObj B_L]
    {pA : (Over.map (intBaseOfRingHom inc)).obj A_L ⟶ S.principal.group}
    {pB : (Over.map (intBaseOfRingHom inc')).obj B_L ⟶ S.principal.group}
    (hbcA : IsGroupBaseChange (intBaseOfRingHom inc) (R := ℤ) pA)
    (hbcB : IsGroupBaseChange (intBaseOfRingHom inc') (R := ℤ) pB)
    {O : Type} [Ring O] [ModuleObj O A_L] [ModuleObj O B_L]
    {mA mB : O → Matrix (P.Φ s) (P.Φ s) (of L)}
    (hzA : IsLieChart A_L (genericBase L) (pA.left ⁻¹ᵁ U) (pullChart pA w) mA)
    (hzB : IsLieChart B_L (genericBase L) (pB.left ⁻¹ᵁ U) (pullChart pB w) mB)
    (φ : A_L ⟶ B_L) [IsAdditive φ]
    (emb : L →ₐ[ℚ] ℂ)
    (φ_emb : (Over.pullback (complexBase (emb.toRingHom.comp inc))).obj S.principal.group ⟶
      (Over.pullback (complexBase (emb.toRingHom.comp inc'))).obj S.principal.group)
    (hφ_compat :
      let η := emb.toRingHom.comp inc
      let η' := emb.toRingHom.comp inc'
      let T := (S.reciprocityPeriods powers hw dual η).val
      ∃ eA : (P.Φ s → ℂ) →+ (Over.mk (New.Arakelov.complexBase emb.toRingHom) ⟶ A_L),
        HolomorphicAt (fun v ↦ (eA v).left) 0 ∧
        (∀ v, (eA v).left ≫ pA.left =
          (T.uniformisation.expMap v).left ≫
            ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left) ∧
        (∀ v, (eA v ≫ φ).left ≫ pB.left =
          (T.uniformisation.expMap v ≫ φ_emb).left ≫
            ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left))
    (z : P.Φ s → ℂ) :
    let η := emb.toRingHom.comp inc
    let η' := emb.toRingHom.comp inc'
    (S.reciprocityPeriods powers hw dual η).val.homTangent η' φ_emb z =
      ((LinearMap.toMatrix' (tangentMapₗ φ (pullChart pB w) hzA hzB
        (genDualBase_eq L))).map emb.toRingHom).mulVec z := by
  intro η η'
  let _ := hbcA
  let _ := hbcB
  let T := (S.reciprocityPeriods powers hw dual η).val
  obtain ⟨eA, heA_hol, heA_src, heA_dst⟩ := hφ_compat
  have hchain := fderiv_chart_comp_hom_eq_mulVec φ hzA hzB emb.toRingHom eA heA_hol z
  -- Identify `PointFn.ofSection (pullChart pB w j) _ (eA v ≫ φ).left` with `PointFn.ofSection (w j) _ ...`!
  have hLHS : T.homTangent η' φ_emb z =
      fun j ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (pullChart pB w j) (of ℂ) (eA v ≫ φ).left) 0 z := by
    funext j
    change fderiv ℂ (fun v ↦ PointFn.ofSection (w j) (of ℂ)
      ((T.uniformisation.expMap v ≫ φ_emb).left ≫
        ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left)) 0 z = _
    have hfun : (fun v ↦ PointFn.ofSection (w j) (of ℂ)
        ((T.uniformisation.expMap v ≫ φ_emb).left ≫
          ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left)) =
        (fun v ↦ PointFn.ofSection (pullChart pB w j) (of ℂ) (eA v ≫ φ).left) := by
      funext v
      rw [← heA_dst v]
      exact (New.ofSection_pull (p := pB) (w j) (of ℂ) (eA v ≫ φ).left).symm
    rw [hfun]
  -- Identify `fderiv ℂ (PointFn.ofSection (pullChart pA w i) _ (eA v).left) 0 z = z i` via `T.deriv`!
  have hRHS_vec :
      (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (pullChart pA w i) (of ℂ) (eA v).left) 0 z) = z := by
    funext i
    have hfun : (fun v ↦ PointFn.ofSection (pullChart pA w i) (of ℂ) (eA v).left) =
        (fun v ↦ PointFn.ofSection (w i) (of ℂ)
          (markedExpMap (M := S.principal.model S.parallelogram) T.uniformisation v).left) := by
      funext v
      rw [New.ofSection_pull (p := pA) (w i) (of ℂ) (eA v).left, heA_src v]
      have hpt : (markedExpMap (M := S.principal.model S.parallelogram) T.uniformisation v).left =
          (T.uniformisation.expMap v).left ≫
            ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left :=
        complexPointEquiv_left (M := S.principal.model S.parallelogram)
          (New.Variety.isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (complexBase η)) _
      rw [hpt]
    rw [hfun]
    change New.Arakelov.chartDeriv w η
      (markedExpMap (M := S.principal.model S.parallelogram) T.uniformisation) z i = z i
    simpa [Matrix.one_mulVec] using congrFun (T.deriv z) i
  change T.homTangent η' φ_emb z = _
  rw [hLHS, hchain, hRHS_vec]

private lemma mulVec_map_toMatrix'_single {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : Type} [Field L] (T : (ι → L) →ₗ[L] (ι → L)) (i₀ j : ι) (c : L)
    (htan : T (Pi.single i₀ 1) = Pi.single j c) (emb : L →+* ℂ) :
    ((LinearMap.toMatrix' T).map emb).mulVec (Pi.single i₀ 1) = Pi.single j (emb c) := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, LinearMap.toMatrix'_apply]
  rw [Finset.sum_eq_single i₀]
  · rw [Pi.single_eq_same, mul_one, htan]
    by_cases hrj : r = j
    · subst hrj; simp
    · simp [Pi.single_eq_of_ne hrj]
  · intro l _ hl; simp [Pi.single_eq_of_ne hl]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- **Coordinate-axis corollary:** if `tangentMapₗ φ` sends `Pi.single i₀ 1 ↦ Pi.single j c_φ`,
then `homTangent` sends `Pi.single i₀ 1 ↦ Pi.single j (emb c_φ)` at EVERY `emb : L →ₐ[ℚ] ℂ`! -/
theorem homTangent_single_eq_single_of_tangentMap
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (inc inc' : TM.K →+* L)
    {A_L B_L : Over (Spec (of (𝓞 L)))} [AddObj A_L] [AddObj B_L]
    {pA : (Over.map (intBaseOfRingHom inc)).obj A_L ⟶ S.principal.group}
    {pB : (Over.map (intBaseOfRingHom inc')).obj B_L ⟶ S.principal.group}
    (hbcA : IsGroupBaseChange (intBaseOfRingHom inc) (R := ℤ) pA)
    (hbcB : IsGroupBaseChange (intBaseOfRingHom inc') (R := ℤ) pB)
    {O : Type} [Ring O] [ModuleObj O A_L] [ModuleObj O B_L]
    {mA mB : O → Matrix (P.Φ s) (P.Φ s) (of L)}
    (hzA : IsLieChart A_L (genericBase L) (pA.left ⁻¹ᵁ U) (pullChart pA w) mA)
    (hzB : IsLieChart B_L (genericBase L) (pB.left ⁻¹ᵁ U) (pullChart pB w) mB)
    (φ : A_L ⟶ B_L) [IsAdditive φ]
    (i₀ j : P.Φ s) (c_φ : L)
    (htan : tangentMapₗ φ (pullChart pB w) hzA hzB (genDualBase_eq L) (Pi.single i₀ 1) =
      Pi.single j c_φ)
    (emb : L →ₐ[ℚ] ℂ)
    (φ_emb : (Over.pullback (complexBase (emb.toRingHom.comp inc))).obj S.principal.group ⟶
      (Over.pullback (complexBase (emb.toRingHom.comp inc'))).obj S.principal.group)
    (hφ_compat :
      let η := emb.toRingHom.comp inc
      let η' := emb.toRingHom.comp inc'
      let T := (S.reciprocityPeriods powers hw dual η).val
      ∃ eA : (P.Φ s → ℂ) →+ (Over.mk (New.Arakelov.complexBase emb.toRingHom) ⟶ A_L),
        HolomorphicAt (fun v ↦ (eA v).left) 0 ∧
        (∀ v, (eA v).left ≫ pA.left =
          (T.uniformisation.expMap v).left ≫
            ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left) ∧
        (∀ v, (eA v ≫ φ).left ≫ pB.left =
          (T.uniformisation.expMap v ≫ φ_emb).left ≫
            ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left)) :
    let η := emb.toRingHom.comp inc
    let η' := emb.toRingHom.comp inc'
    (S.reciprocityPeriods powers hw dual η).val.homTangent η' φ_emb (Pi.single i₀ 1) =
      Pi.single j (emb c_φ) :=
  (homTangent_eq_mulVec_of_integral_morphism S powers hw dual inc inc' hbcA hbcB hzA hzB φ emb
    φ_emb hφ_compat (Pi.single i₀ 1)).trans
    (mulVec_map_toMatrix'_single (tangentMapₗ φ (pullChart pB w) hzA hzB (genDualBase_eq L))
      i₀ j c_φ htan emb.toRingHom)

end HomTangentBridge

/-! ## §3. Norm-Identity-Free & Row-Representative `MarkedPolarizedEndpoint` Discharge -/

section PolarizedEndpointUpgrade

open New.Arakelov (genericBase intDualBase lieLattice lieCoords IsIntegralTangent
  lieLattice_fg faltingsHeight iterProd)

/-- **Row-representative constancy reduction (reduces `[E_s : F] * [k : ℚ]` comparisons to `[k : ℚ]`):**
If a place-indexed function `F : P.Φ s → ℝ` is constant within every `k`-row (`P.placeRow s τ₁ = P.placeRow s τ₂`)
AND takes the same value across all `k`-rows `ρ : InfinitePlace k`, then `F` is constant on ALL of `P.Φ s`!
In particular, for `k = ℚ`, `Subsingleton (InfinitePlace ℚ)` discharges the cross-row clause vacuously! -/
theorem const_of_withinRow_and_rowReps
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (F : P.Φ s → ℝ)
    (h_within : ∀ τ₁ τ₂ : P.Φ s, P.placeRow s τ₁ = P.placeRow s τ₂ → F τ₁ = F τ₂)
    (τ₀ : P.Φ s)
    (h_rows : ∀ ρ : InfinitePlace k, ∃ τ : P.Φ s, P.placeRow s τ = ρ ∧ F τ = F τ₀)
    (τ₁ τ₂ : P.Φ s) :
    F τ₁ = F τ₂ := by
  obtain ⟨τ₁', hρ₁, hF₁⟩ := h_rows (P.placeRow s τ₁)
  obtain ⟨τ₂', hρ₂, hF₂⟩ := h_rows (P.placeRow s τ₂)
  calc F τ₁ = F τ₁' := h_within τ₁ τ₁' hρ₁.symm
    _ = F τ₀ := hF₁
    _ = F τ₂' := hF₂.symm
    _ = F τ₂ := h_within τ₂' τ₂ hρ₂

/-- **For `k = ℚ`, within-row constancy (`Gal(P.E s / P.F)`) ALONE implies full constancy on `P.Φ s`!** -/
theorem const_rat_of_withinRow (P : Parameters ℚ) (s : ℕ) (F : P.Φ s → ℝ)
    (h_within : ∀ τ₁ τ₂ : P.Φ s, P.placeRow s τ₁ = P.placeRow s τ₂ → F τ₁ = F τ₂)
    (τ₁ τ₂ : P.Φ s) :
    F τ₁ = F τ₂ :=
  h_within τ₁ τ₂ (Subsingleton.elim _ _)

/-- **Direct norm-identity-free discharge of `MarkedPolarizedAverage` for ONE integral `q`-polarized
CM isogeny `φ : A_L ⟶ B_L` over `Spec (𝓞 L)`:**
Eliminates the arithmetic norm hypothesis `|(Algebra.norm ℚ a : ℝ)| ^ 2 = (q : ℝ) ^ Module.finrank ℚ L`
completely via `span_eigenTangent_eq_map_kernelIdeal` + `abs_norm_sq_eq_pow_finrank_of_span_natCast_eq_mul_star`! -/
theorem avg_log_scale_eq_of_integral_polarized_isogeny
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    {L : IntermediateField ℚ ℂ} [NumberField L] (inc : TM.K ≤ L)
    (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (i₀ j : P.Φ s)
    {A_L B_L : Over (Spec (of (𝓞 L)))} [AddObj A_L] [AddObj B_L]
    [ModuleObj (𝓞 (P.E s)) A_L] [ModuleObj (𝓞 (P.E s)) B_L]
    {VA : A_L.left.Opens} {zA : P.Φ s → Γ(A_L.left, VA)}
    {mA : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of L)}
    {VB : B_L.left.Opens} {zB : P.Φ s → Γ(B_L.left, VB)}
    {mB : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of L)}
    (hzA : IsLieChart A_L (genericBase L) VA zA mA)
    (hzB : IsLieChart B_L (genericBase L) VB zB mB)
    (emb_i₀ : P.E s →+* L)
    (hmA_col : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), (mA a τ i₀ : L) = if τ = i₀ then emb_i₀ (a : P.E s) else 0)
    (hmB_col : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), (mB a τ j : L) = if τ = j then emb_i₀ (a : P.E s) else 0)
    (heigA : ∀ x : L, (Pi.single i₀ x : P.Φ s → L) ∈ lieLattice A_L zA ↔ x ∈ integralClosure ℤ L)
    (heigB : ∀ x : L, (Pi.single j x : P.Φ s → L) ∈ lieLattice B_L zB ↔ x ∈ integralClosure ℤ L)
    (φ : A_L ⟶ B_L) [IsAdditive φ] (c_φ : L) (hc_ne : c_φ ≠ 0)
    (hφ_tan : ∀ y : Over.mk (intDualBase L) ⟶ A_L,
      IsIntegralTangent A_L y →
      lieCoords A_L zA y = Pi.single i₀ 1 →
      lieCoords B_L zB (y ≫ φ) = Pi.single j c_φ)
    {q : ℕ} (hq : q ≠ 0) {𝔨 : Ideal (𝓞 (P.E s))} (h𝔨 : 𝔨 ≠ ⊥)
    (hq_span : Ideal.span {(q : 𝓞 (P.E s))} = 𝔨 * Ideal.map (starRingEquivO (P.E s)).toRingHom 𝔨)
    (h_comp : ∀ p : ℕ, p.Prime →
      ∃ (𝔮 : Ideal (𝓞 (P.E s))) (α : 𝓞 (P.E s))
        (ψ : B_L ⟶ A_L) (_ : IsAdditive ψ)
        (ψ' : A_L ⟶ B_L) (_ : IsAdditive ψ') (c_ψ c_ψ' : L),
        p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
        φ ≫ ψ = α • 𝟙 A_L ∧ ψ ≫ ψ' = (𝔮.absNorm : 𝓞 (P.E s)) • 𝟙 B_L ∧
        (∀ (y : Over.mk (intDualBase L) ⟶ B_L) (x : L),
          IsIntegralTangent B_L y →
          lieCoords B_L zB y = Pi.single j x →
          lieCoords A_L zA (y ≫ ψ) = Pi.single i₀ (c_ψ * x)) ∧
        (∀ (y : Over.mk (intDualBase L) ⟶ A_L) (x : L),
          IsIntegralTangent A_L y →
          lieCoords A_L zA y = Pi.single i₀ x →
          lieCoords B_L zB (y ≫ ψ') = Pi.single j (c_ψ' * x)))
    (hgeom : ∀ emb : L →ₐ[ℚ] ℂ,
      let η := (emb.comp (IntermediateField.inclusion inc)).toRingHom
      let η' := ((r emb).comp (IntermediateField.inclusion inc)).toRingHom
      ∃ f : (Over.pullback (complexBase η)).obj S.principal.group ⟶
          (Over.pullback (complexBase η')).obj S.principal.group,
        IsAdditive f ∧
        Pic.pull f.left (S.principal.line.pull
          ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left).picClass =
          q • (S.principal.line.pull
            ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left).picClass ∧
        (S.reciprocityPeriods powers hw dual η).val.homTangent η' f (Pi.single i₀ 1) =
          Pi.single j (emb c_φ)) :
    let μ (η : TM.K →ₐ[ℚ] ℂ) (τ : P.Φ s) :=
      Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale τ‖ ^ 2)
    avgOverComplexEmbs TM.K (fun η ↦ μ η j) = avgOverComplexEmbs TM.K (fun η ↦ μ η i₀) := by
  intro μ
  have hnorm : |(Algebra.norm ℚ c_φ : ℝ)| ^ 2 = (q : ℝ) ^ Module.finrank ℚ L := by
    obtain ⟨hc_int, hc_span⟩ := span_eigenTangent_eq_map_kernelIdeal hzA hzB i₀ j emb_i₀
      hmA_col hmB_col heigA heigB φ c_φ hc_ne hφ_tan h𝔨 h_comp
    have h1 := abs_norm_sq_eq_pow_finrank_of_span_natCast_eq_mul_star (L := L) emb_i₀ h𝔨 hq_span hc_span
    exact h1
  have hsub := S.avg_log_scale_sub_of_polarizedHom powers hw dual inc r q hq c_φ hc_ne i₀ j hgeom
  have arith := congrArg Real.log hnorm
  rw [Real.log_pow, Real.log_pow] at arith
  have normlog : 2 / (Module.finrank ℚ L : ℝ) * Real.log |(Algebra.norm ℚ c_φ : ℝ)| = Real.log q := by
    have pos : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    field_simp [pos]
    simpa only [Nat.cast_ofNat, mul_comm] using arith
  have hzero : avgOverComplexEmbs TM.K (fun η ↦ μ η j) - avgOverComplexEmbs TM.K (fun η ↦ μ η i₀) = 0 :=
    hsub.trans (by rw [normlog, sub_self])
  exact sub_eq_zero.mp hzero

private theorem stage_raw_and_avg_of_integralPolarizedIsogenies_rowReps
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hvac : S.chart.sectionFunction S.principal.section = TM.F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (h_eig : ∀ (τ : P.Φ s) (y : TM.K),
      Pi.single τ y ∈ lieLattice S.principal.group w ↔
        y ∈ (algebraMap (𝓞 TM.K) TM.K).range)
    (h_rows : ∀ Q : Ideal (𝓞 TM.K), Q.IsMaximal →
      ERH.MarkedCotangent.HasSeparatingRowsAt
        (S.cmEmbedding hw dual) (lieLattice S.principal.group w)
        (S.lieLattice_stable hw dual) Q)
    (h_prod : ∃ (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ) (m_pow : ℕ) (_ : 0 < m_pow)
      (e_prod :
        iterProd ((Over.pullback (New.Arakelov.complexBase TM.K.val.toRingHom)).obj S.principal.group) (m_pow - 1) ≅
        iterProd ((Over.pullback (New.Arakelov.complexBase σ_bot)).obj (M_bot.A P.vacuumBottomCMType))
          (Module.finrank P.F (P.E s) * m_pow - 1)),
      IsAdditive e_prod.hom)
    (h_within :
      let μ (η : TM.K →ₐ[ℚ] ℂ) (τ : P.Φ s) :=
        Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale τ‖ ^ 2)
      ∀ τ₁ τ₂ : P.Φ s, P.placeRow s τ₁ = P.placeRow s τ₂ →
        avgOverComplexEmbs TM.K (fun η ↦ μ η τ₁) = avgOverComplexEmbs TM.K (fun η ↦ μ η τ₂))
    (i₀ : P.Φ s)
    (h_rowReps : ∀ ρ : InfinitePlace k, ∃ j : P.Φ s, P.placeRow s j = ρ ∧
      ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (inc : TM.K ≤ L)
        (r : Equiv.Perm (L →ₐ[ℚ] ℂ))
        (A_L B_L : Over (Spec (of (𝓞 L)))) (_ : AddObj A_L) (_ : AddObj B_L)
        (_ : ModuleObj (𝓞 (P.E s)) A_L) (_ : ModuleObj (𝓞 (P.E s)) B_L)
        (VA : A_L.left.Opens) (zA : P.Φ s → Γ(A_L.left, VA))
        (mA : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of L))
        (VB : B_L.left.Opens) (zB : P.Φ s → Γ(B_L.left, VB))
        (mB : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of L))
        (_ : IsLieChart A_L (genericBase L) VA zA mA)
        (_ : IsLieChart B_L (genericBase L) VB zB mB)
        (emb_i₀ : P.E s →+* L),
        (∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), (mA a τ i₀ : L) = if τ = i₀ then emb_i₀ (a : P.E s) else 0) ∧
        (∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), (mB a τ j : L) = if τ = j then emb_i₀ (a : P.E s) else 0) ∧
        (∀ x : L, (Pi.single i₀ x : P.Φ s → L) ∈ lieLattice A_L zA ↔ x ∈ integralClosure ℤ L) ∧
        (∀ x : L, (Pi.single j x : P.Φ s → L) ∈ lieLattice B_L zB ↔ x ∈ integralClosure ℤ L) ∧
        ∃ (φ : A_L ⟶ B_L) (_ : IsAdditive φ) (c_φ : L) (_ : c_φ ≠ 0)
          (q : ℕ) (_ : q ≠ 0) (𝔨 : Ideal (𝓞 (P.E s))) (_ : 𝔨 ≠ ⊥),
          Ideal.span {(q : 𝓞 (P.E s))} = 𝔨 * Ideal.map (starRingEquivO (P.E s)).toRingHom 𝔨 ∧
          (∀ y : Over.mk (intDualBase L) ⟶ A_L,
            IsIntegralTangent A_L y →
            lieCoords A_L zA y = Pi.single i₀ 1 →
            lieCoords B_L zB (y ≫ φ) = Pi.single j c_φ) ∧
          (∀ p : ℕ, p.Prime →
            ∃ (𝔮 : Ideal (𝓞 (P.E s))) (α : 𝓞 (P.E s))
              (ψ : B_L ⟶ A_L) (_ : IsAdditive ψ)
              (ψ' : A_L ⟶ B_L) (_ : IsAdditive ψ') (c_ψ c_ψ' : L),
              p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
              φ ≫ ψ = α • 𝟙 A_L ∧ ψ ≫ ψ' = (𝔮.absNorm : 𝓞 (P.E s)) • 𝟙 B_L ∧
              (∀ (y : Over.mk (intDualBase L) ⟶ B_L) (x : L),
                IsIntegralTangent B_L y →
                lieCoords B_L zB y = Pi.single j x →
                lieCoords A_L zA (y ≫ ψ) = Pi.single i₀ (c_ψ * x)) ∧
              (∀ (y : Over.mk (intDualBase L) ⟶ A_L) (x : L),
                IsIntegralTangent A_L y →
                lieCoords A_L zA y = Pi.single i₀ x →
                lieCoords B_L zB (y ≫ ψ') = Pi.single j (c_ψ' * x))) ∧
          (∀ emb : L →ₐ[ℚ] ℂ,
            let η := (emb.comp (IntermediateField.inclusion inc)).toRingHom
            let η' := ((r emb).comp (IntermediateField.inclusion inc)).toRingHom
            ∃ f : (Over.pullback (complexBase η)).obj S.principal.group ⟶
                (Over.pullback (complexBase η')).obj S.principal.group,
              IsAdditive f ∧
              Pic.pull f.left (S.principal.line.pull
                ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left).picClass =
                q • (S.principal.line.pull
                  ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left).picClass ∧
              (S.reciprocityPeriods powers hw dual η).val.homTangent η' f (Pi.single i₀ 1) =
                Pi.single j (emb c_φ))) :
    let μ (η : TM.K →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ :=
      Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale τ‖ ^ 2)
    (∀ i, avgOverComplexEmbs TM.K (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s TM.s_upper TM.K μ := by
  let μ (η : TM.K →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ :=
    Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale τ‖ ^ 2)
  obtain ⟨σ_bot, m_pow, hm_pow, e_prod, he_prod⟩ := h_prod
  have h_fg : (lieLattice S.principal.group w).FG := by
    let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
    exact lieLattice_fg powers.relativeDimension hw
  have h_integ : ∀ i : P.Φ s, (Pi.single i 1 : P.Φ s → TM.K) ∈ lieLattice S.principal.group w :=
    fun i ↦ (h_eig i 1).2 ⟨1, map_one _⟩
  have h_idx : 2 * Real.log ((Submodule.span (𝓞 TM.K) (Set.range fun i : P.Φ s ↦
      (Pi.single i 1 : P.Φ s → TM.K))).toAddSubgroup.relIndex
        (lieLattice S.principal.group w).toAddSubgroup : ℝ) / Module.finrank ℚ TM.K =
      ERH.MarkedCotangent.stageDiscrCorrection P s :=
    ERH.MarkedCotangent.h_idx_of_separatingRows P s (S.cmEmbedding hw dual) (fun _ _ ↦ rfl)
      (lieLattice S.principal.group w) h_fg (S.lieLattice_stable hw dual) h_rows h_eig
  have h_stage : faltingsHeight S.principal.group =
      (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType :=
    S.faltingsHeight_eq_of_complex_stableProductIso powers M_bot hw dual σ_bot hm_pow
      e_prod he_prod
  obtain ⟨_, raw, det⟩ := S.raw_and_detHeight powers hvac M_bot hw dual h_integ h_idx h_stage
  have hμ_const : ∀ τ₁ τ₂ : P.Φ s,
      avgOverComplexEmbs TM.K (fun η ↦ μ η τ₁) = avgOverComplexEmbs TM.K (fun η ↦ μ η τ₂) := by
    refine const_of_withinRow_and_rowReps P s (fun τ ↦ avgOverComplexEmbs TM.K (fun η ↦ μ η τ))
      h_within i₀ fun ρ ↦ ?_
    obtain ⟨j, hρ, L, hNF, inc, r, A_L, B_L, hAddA, hAddB, hModA, hModB,
      VA, zA, mA, VB, zB, mB, hzA, hzB, emb_i₀, hmA_col, hmB_col, heigA, heigB,
      φ, hAddφ, c_φ, hc_ne, q, hq, 𝔨, h𝔨, hq_span, hφ_tan, h_comp, hgeom⟩ := h_rowReps ρ
    let _ := hNF; let _ := hAddA; let _ := hAddB; let _ := hModA; let _ := hModB; let _ := hAddφ
    exact ⟨j, hρ, avg_log_scale_eq_of_integral_polarized_isogeny S powers hw dual inc r i₀ j
      hzA hzB emb_i₀ hmA_col hmB_col heigA heigB φ c_φ hc_ne hφ_tan hq h𝔨 hq_span h_comp hgeom⟩
  exact ⟨fun i ↦
    ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s M_bot hAvg μ hμ_const det i, raw⟩

private theorem eventually_of_atStage
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} (TM : ∀ s : ℕ, ERH.ThetaModel P s) {s₁ : ℕ}
    (atStage : ∀ s : ℕ, s₁ ≤ s →
      ∃ μ : ((TM s).K →ₐ[ℚ] ℂ) → P.Φ s → ℝ,
        (∀ i, avgOverComplexEmbs (TM s).K (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (TM s).K μ) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  have hEx (s : ℕ) : ∃ μ : ((TM s).K →ₐ[ℚ] ℂ) → P.Φ s → ℝ, s₁ ≤ s →
      (∀ i, avgOverComplexEmbs (TM s).K (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (TM s).K μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨μ, h1, h2⟩ := atStage s hs
      exact ⟨μ, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose μ hμ using hEx
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM)
    (fun s ↦ (TM s).K) μ (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

/-- **UPGRADED END-TO-END `MarkedPolarizedEndpoint` CALLER (ZERO assumed norm identity `|Nm a|² = q^[L:ℚ]`):**
Replaces the assumed norm identity `|(Algebra.norm ℚ a : ℝ)| ^ 2 = (q : ℝ) ^ Module.finrank ℚ L` in
`carbon-5`'s `MarkedPolarizedEndpoint.eventually_hasOneSidedConjugateDatum_of_polarizedReciprocity_separatingRows`
with the actual integral `q`-polarized CM isogeny `φ : A_L ⟶ B_L` + prime-to-`p` complementary
isogenies `(ψ, ψ')` — AND reduces `∀ j : P.Φ s` to within-row constancy + `[k : ℚ]` row
representatives (`∀ ρ : InfinitePlace k`)! -/
theorem eventually_hasOneSidedConjugateDatum_of_integralPolarizedIsogenies_rowReps
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (genericBase T.K) U w m)
          (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
            (fun p ↦ T.s_upper p.1 * x p.1) = x),
          (∀ (τ : P.Φ s) (y : T.K),
            Pi.single τ y ∈ lieLattice M.group w ↔
              y ∈ (algebraMap (𝓞 T.K) T.K).range) ∧
          (∀ Q : Ideal (𝓞 T.K), Q.IsMaximal →
            ERH.MarkedCotangent.HasSeparatingRowsAt
              (S.cmEmbedding hw dual) (lieLattice M.group w)
              (S.lieLattice_stable hw dual) Q) ∧
          (∃ (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ) (m_pow : ℕ) (_ : 0 < m_pow)
            (e_prod :
              iterProd ((Over.pullback (New.Arakelov.complexBase T.K.val.toRingHom)).obj M.group) (m_pow - 1) ≅
              iterProd ((Over.pullback (New.Arakelov.complexBase σ_bot)).obj (M_bot.A P.vacuumBottomCMType))
                (Module.finrank P.F (P.E s) * m_pow - 1)),
            IsAdditive e_prod.hom) ∧
          (let μ (η : T.K →ₐ[ℚ] ℂ) (τ : P.Φ s) :=
            Real.log (‖(S.reciprocityWeil (powers s) hw dual η.toRingHom).scale τ‖ ^ 2)
           (∀ τ₁ τ₂ : P.Φ s, P.placeRow s τ₁ = P.placeRow s τ₂ →
             avgOverComplexEmbs T.K (fun η ↦ μ η τ₁) = avgOverComplexEmbs T.K (fun η ↦ μ η τ₂)) ∧
           ∃ i₀ : P.Φ s, ∀ ρ : InfinitePlace k, ∃ j : P.Φ s, P.placeRow s j = ρ ∧
             ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (inc : T.K ≤ L)
               (r : Equiv.Perm (L →ₐ[ℚ] ℂ))
               (A_L B_L : Over (Spec (of (𝓞 L)))) (_ : AddObj A_L) (_ : AddObj B_L)
               (_ : ModuleObj (𝓞 (P.E s)) A_L) (_ : ModuleObj (𝓞 (P.E s)) B_L)
               (VA : A_L.left.Opens) (zA : P.Φ s → Γ(A_L.left, VA))
               (mA : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of L))
               (VB : B_L.left.Opens) (zB : P.Φ s → Γ(B_L.left, VB))
               (mB : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of L))
               (_ : IsLieChart A_L (genericBase L) VA zA mA)
               (_ : IsLieChart B_L (genericBase L) VB zB mB)
               (emb_i₀ : P.E s →+* L),
               (∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), (mA a τ i₀ : L) = if τ = i₀ then emb_i₀ (a : P.E s) else 0) ∧
               (∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), (mB a τ j : L) = if τ = j then emb_i₀ (a : P.E s) else 0) ∧
               (∀ x : L, (Pi.single i₀ x : P.Φ s → L) ∈ lieLattice A_L zA ↔ x ∈ integralClosure ℤ L) ∧
               (∀ x : L, (Pi.single j x : P.Φ s → L) ∈ lieLattice B_L zB ↔ x ∈ integralClosure ℤ L) ∧
               ∃ (φ : A_L ⟶ B_L) (_ : IsAdditive φ) (c_φ : L) (_ : c_φ ≠ 0)
                 (q : ℕ) (_ : q ≠ 0) (𝔨 : Ideal (𝓞 (P.E s))) (_ : 𝔨 ≠ ⊥),
                 Ideal.span {(q : 𝓞 (P.E s))} = 𝔨 * Ideal.map (starRingEquivO (P.E s)).toRingHom 𝔨 ∧
                 (∀ y : Over.mk (intDualBase L) ⟶ A_L,
                   IsIntegralTangent A_L y →
                   lieCoords A_L zA y = Pi.single i₀ 1 →
                   lieCoords B_L zB (y ≫ φ) = Pi.single j c_φ) ∧
                 (∀ p : ℕ, p.Prime →
                   ∃ (𝔮 : Ideal (𝓞 (P.E s))) (α : 𝓞 (P.E s))
                     (ψ : B_L ⟶ A_L) (_ : IsAdditive ψ)
                     (ψ' : A_L ⟶ B_L) (_ : IsAdditive ψ') (c_ψ c_ψ' : L),
                     p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
                     φ ≫ ψ = α • 𝟙 A_L ∧ ψ ≫ ψ' = (𝔮.absNorm : 𝓞 (P.E s)) • 𝟙 B_L ∧
                     (∀ (y : Over.mk (intDualBase L) ⟶ B_L) (x : L),
                       IsIntegralTangent B_L y →
                       lieCoords B_L zB y = Pi.single j x →
                       lieCoords A_L zA (y ≫ ψ) = Pi.single i₀ (c_ψ * x)) ∧
                     (∀ (y : Over.mk (intDualBase L) ⟶ A_L) (x : L),
                       IsIntegralTangent A_L y →
                       lieCoords A_L zA y = Pi.single i₀ x →
                       lieCoords B_L zB (y ≫ ψ') = Pi.single j (c_ψ' * x))) ∧
                 (∀ emb : L →ₐ[ℚ] ℂ,
                   let η := (emb.comp (IntermediateField.inclusion inc)).toRingHom
                   let η' := ((r emb).comp (IntermediateField.inclusion inc)).toRingHom
                   ∃ f : (Over.pullback (complexBase η)).obj M.group ⟶
                       (Over.pullback (complexBase η')).obj M.group,
                     IsAdditive f ∧
                     Pic.pull f.left ((D₀ s).line.pull
                       ((Over.mapPullbackAdj (complexBase η')).counit.app M.group).left).picClass =
                       q • ((D₀ s).line.pull
                         ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left).picClass ∧
                     (S.reciprocityPeriods (powers s) hw dual η).val.homTangent η' f (Pi.single i₀ 1) =
                       Pi.single j (emb c_φ)))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper :=
  eventually_of_atStage TM fun s hs ↦ by
    obtain ⟨action, cm, U, w, m, hw, dual, h_eig, h_rows, h_prod, h_within, i₀, h_rowReps⟩ :=
      h_geom s hs
    exact ⟨_, stage_raw_and_avg_of_integralPolarizedIsogenies_rowReps (TM s)
      ⟨D₀ s, action, (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s),
        u s, lat s, cm, (powers s).signedDivisor (lat s)
          ((D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s))⟩
      (powers s) (hvac s) M_bot hAvg hw dual h_eig h_rows h_prod h_within i₀ h_rowReps⟩

end PolarizedEndpointUpgrade

end ERH.MarkedPolarizedConstancy

end
