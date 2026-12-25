module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.EvalEqZero

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.RestrictSupportMonomialMemRestrictTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def prodGt (I : ProjectiveVarietiesCondition dep) : DualSubmoduleDepCarrier p dep K N := (lcoeff K I).comp (submoduleDep_5 p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem prodGtEqDep (I : ProjectiveVarietiesCondition dep) (Q : submoduleDep_5 p dep K N) : prodGt p K N I Q = (Q : idealMvPowerSeries K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem valueEqZero_797 {M : Submodule K (idealMvPowerSeries K dep)} {φ : DualSubmoduleDepCarrier p dep K N} :
    φ ∈ natDegreeEqPolynomial p dep K N M ↔ ∀ Q : submoduleDep_5 p dep K N, (Q : idealMvPowerSeries K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomialMemDep_5 {I : ProjectiveVarietiesCondition dep} (hI : asIdealEqP p 1 I < N) : (monomial I 1 : idealMvPowerSeries K dep) ∈ submoduleDep_5 p dep K N :=
  (monomial_mem_restrictSupport K).2 (Or.inl hI)

omit [DecidableEq ι] in
theorem depStrictBound (N : ℝ) : {I : ProjectiveVarietiesCondition dep | asIdealEqP p 1 I < N}.Finite :=
  (depBound_4 (p := p) N).subset fun a (h : asIdealEqP p 1 a < N) => (h.le : asIdealEqP p 1 a ≤ N)

omit [DecidableEq ι] in
theorem sumIdentity_274 (φ : DualSubmoduleDepCarrier p dep K N) :
    φ = ∑ I ∈ (depStrictBound (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, monomialMemDep_5 ((depStrictBound N).mem_toFinset.1 I.2)⟩ • prodGt p K N I.1 := by
  refine LinearMap.ext fun Q => ?_
  have hQ : Q = ∑ I ∈ (depStrictBound (p := p) (dep := dep) N).toFinset.attach,
      (Q : idealMvPowerSeries K dep).coeff I.1 • (⟨monomial I.1 1, monomialMemDep_5 ((depStrictBound N).mem_toFinset.1 I.2)⟩ :
        submoduleDep_5 p dep K N) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_attach _ fun I => (monomial I ((Q : idealMvPowerSeries K dep).coeff I) : idealMvPowerSeries K dep)]
    conv_lhs => rw [(Q : idealMvPowerSeries K dep).as_sum]
    refine Finset.sum_subset (fun I hI => (Set.Finite.mem_toFinset _).2 (depIffSupport_4.1 Q.2 I hI)) fun I _ hI => ?_
    rw [notMem_support_iff.1 hI, map_zero]
  conv_lhs => rw [hQ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, prodGtEqDep, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
theorem depEqSubmodule (U : Set (ProjectiveVarietiesCondition dep)) :
    natDegreeEqPolynomial p dep K N (restrictSupport K U) = Submodule.span K (prodGt p K N '' Uᶜ) := by
  apply le_antisymm
  · intro φ hφ
    rw [sumIdentity_274 φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · rw [valueEqZero_797.1 hφ _ ((monomial_mem_restrictSupport K).2 (Or.inl hI)), zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    refine valueEqZero_797.2 fun Q hQ => ?_
    rw [prodGtEqDep]
    by_contra h
    exact hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem depEqBot : natDegreeEqPolynomial p dep K N (submoduleDep_6 p dep K 1 N) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  exact LinearMap.ext fun Q => valueEqZero_797.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem depEqTop : natDegreeEqPolynomial p dep K N (submoduleDep_3 p dep K 1 N) = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  refine valueEqZero_797.2 fun Q hQ => ?_
  have : Q = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_zero, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun a ha => absurd (depIffSupport_4.1 Q.2 a ha) (not_lt.2 (depIffSupport_3.1 hQ a ha))
  rw [this, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem depIdentity_28 {u u' : Module.End K (submoduleDep_5 p dep K N)} {g : idealMvPowerSeries K dep →ₗ[K] idealMvPowerSeries K dep}
    (hu : ∀ Q, (u Q : idealMvPowerSeries K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q) (M : Submodule K (idealMvPowerSeries K dep)) :
    (natDegreeEqPolynomial p dep K N M).map u.dualMap = natDegreeEqPolynomial p dep K N (M.comap g) := by
  apply le_antisymm
  · rintro _ ⟨φ, hφ, rfl⟩
    refine valueEqZero_797.2 fun Q hQ => valueEqZero_797.1 hφ (u Q) ?_
    rwa [hu]
  · intro ψ hψ
    refine ⟨u'.dualMap ψ, valueEqZero_797.2 fun Q hQ => valueEqZero_797.1 hψ (u' Q) ?_, LinearMap.ext fun Q => ?_⟩
    · rwa [Submodule.mem_comap, ← hu, h]
    · simp only [LinearMap.dualMap_apply, h']

def mapDomainInProof (p : ℕ) (a : ProjectiveVarietiesCondition dep) : ι → ℕ := mapDomainEqDegree p (a.mapDomain evalEqZero_8)

variable (p dep) in
def depInProof_15 (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem depIdentity_19 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) : asIdealEqP p ω a = depInProof_15 p dep ω (mapDomainEqDegree p a) := depIdentity ω a

omit [Fintype ι] [DecidableEq ι] in
theorem mapDomainDep (a : ProjectiveVarietiesCondition dep) : (a.mapDomain (evalEqZero_8 (dep := dep))).mapDomain evalEqZero_8 = a := by
  rw [← Finsupp.mapDomain_comp]
  have : (evalEqZero_8 ∘ evalEqZero_8 : elimInr dep → elimInr dep) = id := funext vIdentity_10
  rw [this, Finsupp.mapDomain_id]

theorem depIdentity_30 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) : finsuppWeight p ω a = depInProof_15 p dep ω (mapDomainInProof p a) := by
  rw [mapDomainInProof, ← depIdentity_19, ← mapDomainIdentity_2, mapDomainDep]

omit [Fact p.Prime] [Fintype ι] in
theorem addIdentity_15 (a b : ProjectiveVarietiesCondition dep) : mapDomainEqDegree p (a + b) = mapDomainEqDegree p a + mapDomainEqDegree p b := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem depEqZero : mapDomainEqDegree p (0 : ProjectiveVarietiesCondition dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem finsuppEqSingle (v : elimInr dep) (s : ℕ) : mapDomainEqDegree p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  rw [mapDomainEqDegree, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

omit [Fact p.Prime] [Fintype ι] in
theorem mapDomainIdentity_3 (a b : ProjectiveVarietiesCondition dep) : mapDomainInProof p (a + b) = mapDomainInProof p a + mapDomainInProof p b := by
  rw [mapDomainInProof, Finsupp.mapDomain_add, addIdentity_15, mapDomainInProof, mapDomainInProof]

omit [Fact p.Prime] [Fintype ι] in
theorem mapDomainEqZero : mapDomainInProof p (0 : ProjectiveVarietiesCondition dep) = 0 := by
  rw [mapDomainInProof, Finsupp.mapDomain_zero, depEqZero]

omit [Fact p.Prime] [Fintype ι] in
theorem mapDomainEqSingle (v : elimInr dep) (s : ℕ) :
    mapDomainInProof p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (evalEqZero_8 v).1.2 * s) := by
  rw [mapDomainInProof, Finsupp.mapDomain_single, finsuppEqSingle]
  rfl

omit [DecidableEq ι] in
theorem depStrictBound_2 (N : ℝ) : {a : ProjectiveVarietiesCondition dep | finsuppWeight p 1 a < N}.Finite := by
  refine ((depStrictBound (p := p) (dep := dep) N).image (Finsupp.mapDomain evalEqZero_8)).subset fun a ha => ?_
  refine ⟨a.mapDomain evalEqZero_8, ?_, mapDomainDep a⟩
  rwa [Set.mem_ofPred_eq, ← mapDomainIdentity_2, mapDomainDep]

omit [DecidableEq ι] in
theorem depInProof_83 (N : ℝ) : Module.Finite K (submoduleDep_13 p dep K 1 N) :=
  have := (depStrictBound_2 (p := p) (dep := dep) N).to_subtype
  Module.Finite.of_basis (basisRestrictSupport K _)

theorem finrankIdentity_38 (N : ℝ) : Module.finrank K (submoduleDep_13 p dep K 1 N) = Module.finrank K (DualSubmoduleDepCarrier p dep K N) := by
  rw [finrankEqDep_2]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)

theorem linearMapEqDep (π : idealMvPowerSeries K dep →ₗ[K] DualSubmoduleDepCarrier p dep K N) (hlt : (submoduleDep_13 p dep K 1 N).map π = ⊤)
    (hgeImpl : (submoduleDep_9 p dep K 1 N).map π = ⊥) : LinearMap.ker π = submoduleDep_9 p dep K 1 N := by
  classical
  have hle : submoduleDep_9 p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 hgeImpl
  refine le_antisymm (fun φ hφ => ?_) hle
  have := depInProof_83 (p := p) (dep := dep) (K := K) N
  have hinj : Function.Injective (π.domRestrict (submoduleDep_13 p dep K 1 N)) := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrankIdentity_38 N), ← LinearMap.range_eq_top,
      LinearMap.range_domRestrict, hlt]
  have hsup : submoduleDep_13 p dep K 1 N ⊔ submoduleDep_9 p dep K 1 N = ⊤ := by
    rw [submoduleDep_13, submoduleDep_9, restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      ← restrictSupport_eq_span, ← restrictSupport_univ]
    congr 1
    ext a
    simpa using lt_or_ge _ _
  obtain ⟨φ₁, h₁, φ₂, h₂, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : φ ∈ _ ⊔ _)
  have h0 : π φ₁ = 0 := by
    rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.1 (hle h₂), add_zero] at hφ
    exact hφ
  have : (⟨φ₁, h₁⟩ : submoduleDep_13 p dep K 1 N) = 0 := hinj (by rw [map_zero]; exact h0)
  rw [show φ₁ = 0 from congrArg Subtype.val this, zero_add]
  exact h₂

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.RestrictSupportMonomialMemRestrictTheory
