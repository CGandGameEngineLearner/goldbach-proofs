import Conjectures.Liuxiv.UnipotentPeriodAverage

/-!
# Invariant probability on compact unipotent quotients

Liu, 2612.0205v1, pp. 141 and 145. Work on a compact homogeneous space
without a normality hypothesis. A transitive compact subgroup supplies a
probability. Uniqueness lets us compare with any larger compact subgroup.
-/

noncomputable section
namespace Liuxiv.UnipotentQuotientMeasure

open MeasureTheory UnipotentPeriodAverage

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

section Orbit

variable [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  (m : Measure G) [IsProbabilityMeasure m] [m.IsMulLeftInvariant]
  (x : X) (h : ∀ y : X, ∃ g : G, g • x = y)

omit [TopologicalSpace X] [ContinuousSMul G X] [CompactSpace G] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure m] in
include h in
/-- Left invariance suffices because the integrand uses the inverse. -/
theorem inverse_average (f : X → ℝ) (y : X) :
    (∫ g, f (g⁻¹ • y) ∂m) = ∫ g, f (g⁻¹ • x) ∂m := by
  obtain ⟨a,rfl⟩ := h y
  have he := integral_mul_left_eq_self (μ := m) (fun g : G => f (g⁻¹ • x)) a⁻¹
  simpa only [mul_inv_rev, inv_inv, mul_smul] using he

include h in
theorem orbit_integral (ν : Measure X) [IsProbabilityMeasure ν] [SMulInvariantMeasure G X ν]
    (f : X → ℝ) (hf : Continuous f) :
    (∫ y, f y ∂ν) = ∫ g, f (g⁻¹ • x) ∂m := by
  have hc : Continuous (Function.uncurry (fun (g : G) (y : X) => f (g⁻¹ • y))) :=
    hf.comp (continuous_fst.inv.smul continuous_snd)
  have e := integral_integral_swap_of_hasCompactSupport (μ := m) (ν := ν)
    hc (HasCompactSupport.of_compactSpace _)
  have ev (g : G) : (∫ y, f (g⁻¹ • y) ∂ν) = ∫ y, f y ∂ν := integral_smul_eq_self _
  simp_rw [ev, inverse_average m x h f] at e
  simpa using e


end Orbit

section Compact

variable [CompactSpace G] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] (x : X)

/-- Regular invariant probabilities on a transitive compact space coincide. -/
theorem transitive_unique (h : ∀ y : X, ∃ g : G, g • x = y)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.Regular] [ν.Regular] [SMulInvariantMeasure G X μ] [SMulInvariantMeasure G X ν] :
    μ = ν := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let S : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let m := Measure.haarMeasure S
  have : IsProbabilityMeasure m := ⟨Measure.haarMeasure_self (K₀ := S)⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact (orbit_integral m x h μ f f.continuous).trans
    (orbit_integral m x h ν f f.continuous).symm

omit [CompactSpace X] in
theorem compact_probability :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧ SMulInvariantMeasure G X μ ∧
      ((∀ y : X, ∃ g : G, g • x = y) → μ.IsOpenPosMeasure) := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let S : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let m := Measure.haarMeasure S
  let p : G → X := fun g => g • x
  have hp : Continuous p := continuous_id.smul continuous_const
  have prob : IsProbabilityMeasure (m.map p) := by
    constructor
    rw [Measure.map_apply hp.measurable MeasurableSet.univ, Set.preimage_univ]
    exact Measure.haarMeasure_self (K₀ := S)
  have hreg : (m.map p).InnerRegular := Measure.InnerRegular.map_of_continuous hp
  refine ⟨_,prob,inferInstance,?_,fun hs => hp.isOpenPosMeasure_map hs⟩
  constructor
  intro g A ha
  have ha' := (continuous_const_smul g : Continuous fun y : X => g • y).measurable ha
  rw [Measure.map_apply hp.measurable ha', Measure.map_apply hp.measurable ha]
  have he : p ⁻¹' ((fun y => g • y) ⁻¹' A) = (fun t => g * t) ⁻¹' (p ⁻¹' A) := by
    ext t
    simp only [Set.mem_preimage, p, mul_smul]
  rw [he, measure_preimage_mul]

end Compact


section Enlarge

variable [MeasurableSpace X] (μ : Measure X)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X] in
theorem restrict_subgroup (H K : Subgroup G) (hle : H ≤ K) [SMulInvariantMeasure K X μ] :
    SMulInvariantMeasure H X μ := by
  constructor
  intro a s _
  exact measure_preimage_smul μ (⟨a.val,hle a.property⟩ : K) s

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X] in
theorem restrict_group (H : Subgroup G) [SMulInvariantMeasure G X μ] :
    SMulInvariantMeasure H X μ := by
  constructor
  intro a s _
  exact measure_preimage_smul μ a.val s

variable [BorelSpace X] [CompactSpace X] [T2Space X]
  (x : X) (K : Subgroup G) (hk : IsCompact (K : Set G))
  (ho : ∀ y : X, ∃ k : K, k • x = y)
  (he : UnipotentPeriodAverage.CompactExhaustion G)

include x hk ho he in
theorem promote [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure K X μ] :
    SMulInvariantMeasure G X μ := by
  constructor
  intro g s _
  obtain ⟨U,_,hu,hg⟩ := he _ (hk.insert g)
  have hle : K ≤ U := fun z hz => hg (Set.mem_insert_of_mem _ hz)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have : CompactSpace U := isCompact_iff_compactSpace.mp hu
  obtain ⟨ν,hν,hr,hi,_⟩ := compact_probability (G := U) x
  have : SMulInvariantMeasure K X ν := restrict_subgroup ν K U hle
  have heq := transitive_unique x ho μ ν
  rw [heq]
  exact measure_preimage_smul ν (⟨g,hg (Set.mem_insert _ _)⟩ : U) s

include hk ho he in
theorem unique_probability :
    ∃! μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧ SMulInvariantMeasure G X μ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨ν,hν,hr,hi,_⟩ := compact_probability (G := K) x
  refine ⟨ν, ⟨hν,hr,promote ν x K hk ho he⟩, ?_⟩
  rintro μ ⟨hm,hreg,hinv⟩
  have : SMulInvariantMeasure K X μ := restrict_group μ K
  exact transitive_unique x ho μ ν

end Enlarge

section Quotient

variable (Γ : Subgroup G) [CompactSpace (G ⧸ Γ)]
  (he : UnipotentPeriodAverage.CompactExhaustion G)

include he in
theorem transitive_compact :
    ∃ K : Subgroup G, IsCompact (K : Set G) ∧
      ∀ y : G ⧸ Γ, ∃ k : K, k • (QuotientGroup.mk 1 : G ⧸ Γ) = y := by
  obtain ⟨K,hk,hr⟩ := compact_representatives Γ he
  refine ⟨K,hk,?_⟩
  intro y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨γ,hγ,k,hx⟩ := hr x⁻¹
  have heq : x = k.val⁻¹ * γ⁻¹ := by rw [← mul_inv_rev, ← hx, inv_inv]
  refine ⟨k⁻¹, ?_⟩
  change (QuotientGroup.mk (k.val⁻¹ * 1) : G ⧸ Γ) = QuotientGroup.mk x
  rw [mul_one, heq, QuotientGroup.mk_mul_of_mem _ (Γ.inv_mem hγ)]

variable [T2Space (G ⧸ Γ)] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]

include he in
theorem quotient_probability :
    ∃! μ : Measure (G ⧸ Γ), IsProbabilityMeasure μ ∧ μ.Regular ∧
      SMulInvariantMeasure G (G ⧸ Γ) μ := by
  obtain ⟨K,hk,ho⟩ := transitive_compact Γ he
  exact unique_probability _ K hk ho he


/-- The canonical measure for the right-translation convention of the period average. -/
def probability : Measure (G ⧸ Γ) := (quotient_probability Γ he).exists.choose

theorem probability_spec :
    IsProbabilityMeasure (probability Γ he) ∧ (probability Γ he).Regular ∧
      SMulInvariantMeasure G (G ⧸ Γ) (probability Γ he) :=
  (quotient_probability Γ he).exists.choose_spec

theorem eq_probability (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [μ.Regular]
    [SMulInvariantMeasure G (G ⧸ Γ) μ] : μ = probability Γ he :=
  (quotient_probability Γ he).unique ⟨inferInstance,inferInstance,inferInstance⟩
    (probability_spec Γ he)

theorem probability_positive : (probability Γ he).IsOpenPosMeasure := by
  obtain ⟨K,hk,ho⟩ := transitive_compact Γ he
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨μ,hm,hr,hi,hp⟩ := compact_probability (G := K) (QuotientGroup.mk 1 : G ⧸ Γ)
  have := promote μ _ K hk ho he
  rw [← eq_probability Γ he μ]
  exact hp ho

theorem full_support : (probability Γ he).support = Set.univ := by
  have := probability_positive Γ he
  exact Measure.support_eq_univ

theorem canonical_normalized :
    Normalized Γ (UnipotentPeriodAverage.average Γ (probability Γ he)) := by
  obtain ⟨_,_,_⟩ := probability_spec Γ he
  exact average_normalized Γ _

theorem average_unique (M : (G → ℂ) → ℂ) (hM : Normalized Γ M) (f : G → ℂ) (hf : Smooth Γ f) :
    M f = UnipotentPeriodAverage.average Γ (probability Γ he) f :=
  Normalized.unique Γ f he hf hM (canonical_normalized Γ he)

theorem continuous_ae_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f g : G ⧸ Γ → Y) (hf : Continuous f) (hg : Continuous g) :
    f =ᵐ[probability Γ he] g ↔ f = g := by
  have := probability_positive Γ he
  exact hf.ae_eq_iff_eq _ hg

end Quotient

section Pushforward
variable {A B : Type*} [Group A] [Group B] (Γ : Subgroup A) (Δ : Subgroup B)
  (q : A →* B) (hq : Γ ≤ Δ.comap q)

/-- The map on homogeneous spaces, with no normality condition. -/
def project : A ⧸ Γ → B ⧸ Δ :=
  Quotient.map' q (by
    intro a b hab
    apply QuotientGroup.leftRel_apply.mpr
    rw [← map_inv, ← map_mul]
    exact hq (QuotientGroup.leftRel_apply.mp hab))

theorem project_mk (a : A) :
    project Γ Δ q hq (QuotientGroup.mk a) = QuotientGroup.mk (q a) := rfl

theorem project_smul (a : A) (z : A ⧸ Γ) :
    project Γ Δ q hq (a • z) = q a • project Γ Δ q hq z := by
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective z
  change (QuotientGroup.mk (q (a * b)) : B ⧸ Δ) = QuotientGroup.mk (q a * q b)
  rw [map_mul]

variable [TopologicalSpace A] [TopologicalSpace B]

theorem project_continuous (hc : Continuous q) : Continuous (project Γ Δ q hq) := by
  apply (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp hc

include hq in
theorem smooth_pullback (hc : Continuous q) (f : B → ℂ) (hf : Smooth Δ f) :
    Smooth Γ (f ∘ q) := by
  refine ⟨hf.1.comp_continuous hc, ?_⟩
  intro a ha x
  simpa only [Function.comp_apply, map_mul] using hf.2 (q a) (hq ha) (q x)

theorem quotient_pullback (hc : Continuous q) (f : B → ℂ) (hf : Smooth Δ f) :
    quotientFunction Γ (f ∘ q) = (quotientFunction Δ f) ∘ project Γ Δ q hq := by
  funext z
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective z
  simp only [quotientFunction_mk Γ (smooth_pullback Γ Δ q hq hc f hf), Function.comp_apply,
    project_mk, quotientFunction_mk Δ hf, map_inv]

variable [IsTopologicalGroup A] [IsTopologicalGroup B]
  [CompactSpace (A ⧸ Γ)] [CompactSpace (B ⧸ Δ)]
  [T2Space (A ⧸ Γ)] [T2Space (B ⧸ Δ)]
  [MeasurableSpace (A ⧸ Γ)] [MeasurableSpace (B ⧸ Δ)]
  [BorelSpace (A ⧸ Γ)] [BorelSpace (B ⧸ Δ)]
  (hA : UnipotentPeriodAverage.CompactExhaustion A)
  (hB : UnipotentPeriodAverage.CompactExhaustion B)

theorem probability_map (hc : Continuous q) (hs : Function.Surjective q) :
    (probability Γ hA).map (project Γ Δ q hq) = probability Δ hB := by
  let p := project Γ Δ q hq
  have hp := project_continuous Γ Δ q hq hc
  obtain ⟨hm,hr,hi⟩ := probability_spec Γ hA
  have : IsProbabilityMeasure ((probability Γ hA).map p) := by
    constructor
    rw [Measure.map_apply hp.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have : ((probability Γ hA).map p).InnerRegular :=
    Measure.InnerRegular.map_of_continuous hp
  have : SMulInvariantMeasure B (B ⧸ Δ) ((probability Γ hA).map p) := by
    constructor
    intro b s h
    obtain ⟨a,rfl⟩ := hs b
    have h' := (continuous_const_smul (q a) : Continuous fun z : B ⧸ Δ => q a • z).measurable h
    rw [Measure.map_apply hp.measurable h', Measure.map_apply hp.measurable h]
    have e : p ⁻¹' ((fun z => q a • z) ⁻¹' s) = (fun y => a • y) ⁻¹' (p ⁻¹' s) := by
      ext y
      simp only [Set.mem_preimage, p, project_smul]
    rw [e, measure_preimage_smul]
  exact eq_probability Δ hB _


theorem project_preserving (hc : Continuous q) (hs : Function.Surjective q) :
    MeasurePreserving (project Γ Δ q hq) (probability Γ hA) (probability Δ hB) :=
  ⟨(project_continuous Γ Δ q hq hc).measurable, probability_map Γ Δ q hq hA hB hc hs⟩

include hq in
theorem average_pullback (hc : Continuous q) (hs : Function.Surjective q)
    (f : B → ℂ) (hf : Smooth Δ f) :
    UnipotentPeriodAverage.average Γ (probability Γ hA) (f ∘ q) =
      UnipotentPeriodAverage.average Δ (probability Δ hB) f := by
  unfold UnipotentPeriodAverage.average
  rw [quotient_pullback Γ Δ q hq hc f hf, ← probability_map Γ Δ q hq hA hB hc hs]
  exact (integral_map (project_continuous Γ Δ q hq hc).aemeasurable
    (quotientFunction_lc Δ hf).continuous.aestronglyMeasurable).symm

include hq in
theorem period_pullback (hc : Continuous q) (hs : Function.Surjective q)
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (ι : B →* H) (χ : B →* ℂ) (φ : H → ℂ)
    (hi : Continuous ι) (hχ : IsLocallyConstant χ) (hf : IsLocallyConstant φ)
    (ht : ∀ γ ∈ Δ, χ γ = 1) (hr : ∀ γ ∈ Δ, ∀ z, φ (ι γ * z) = φ z) (z : H) :
    period Γ (ι.comp q) (χ.comp q) φ (probability Γ hA) z =
      period Δ ι χ φ (probability Δ hB) z :=
  average_pullback Γ Δ q hq hA hB hc hs _ (integrand_smooth Δ ι χ φ hi hχ hf ht hr z)

end Pushforward
end Liuxiv.UnipotentQuotientMeasure
end
