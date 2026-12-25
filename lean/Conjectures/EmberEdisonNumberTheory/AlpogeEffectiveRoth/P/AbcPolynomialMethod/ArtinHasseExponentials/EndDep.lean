module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.Gen

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.RestrictSupportMonomialMemRestrictTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

theorem valueEqZero_377 {I : ProjectiveVarietiesCondition dep} (hI : N ≤ asIdealEqP p 1 I) (Q : submoduleDep_5 p dep K N) : D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨b, hb, hab⟩ := addIdentity_12 ha
  have h1 : asIdealEqP p 1 b = asIdealEqP p 1 (a + I) := by rw [depIdentity_19, depIdentity_19, hab, addIdentity_15]
  have h2 := depIffSupport_4.1 Q.2 b hb
  have h3 := degreeNonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [mLeAdd] at h1
  linarith

theorem castPosOutLe {I : ProjectiveVarietiesCondition dep} {l : ι} (h : p ^ dep l ≤ mapDomainEqDegree p I l) : (p : ℝ) ≤ asIdealEqP p 1 I := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [depIdentity]
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => by simp only [Pi.one_apply]; positivity) (Finset.mem_univ l))
  have h' : (p : ℝ) ^ dep l ≤ mapDomainEqDegree p I l := by exact_mod_cast h
  rw [Pi.one_apply, one_mul, le_div_iff₀ (pow_pos hp _), mul_comm]
  exact mul_le_mul_of_nonneg_right h' hp.le

section image
variable {A : Type} [CommRing A] [Algebra K A] {T : idealMvPowerSeries A dep} {ν : ι → ℕ → A}

theorem restrictSupportEqDep (h : DepConstantCoeffDepData p T) (hν : ∀ l i, ν l i ∈ submoduleInProof_113 p K T (Pi.single l (p ^ i)))
    (hT : IsLocalRingIdealCondition p K ν T) (ε : A →ₗ[K] DualSubmoduleDepCarrier p dep K N) (hε : ∀ I, ε (T.coeff I) = prodGt p K N I) (S : (ι → ℕ) → Prop) :
    (restrictSupport K {a : ProjectiveVarietiesCondition dep | S (mapDomainInProof p a)}).map (ε.comp (gen dep K ν).toLinearMap) =
      natDegreeEqPolynomial p dep K N (restrictSupport K {a : ProjectiveVarietiesCondition dep | ¬ S (mapDomainEqDegree p a)}) := by
  rw [depEqSubmodule]
  apply le_antisymm
  · rw [restrictSupport_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine (Submodule.map_span_le ε _ _).2 ?_ ⟨_, genMembership_4 h hν a, rfl⟩
    rintro _ ⟨I, hI, rfl⟩
    rw [hε]
    exact Submodule.subset_span ⟨I, fun h => h (hI ▸ ha), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    obtain ⟨φ, hφ, hSubEqMul⟩ := hT I
    refine ⟨φ, restrictSupport_mono K (fun a ha => ?_) hφ, ?_⟩
    · rw [Set.mem_ofPred_eq, show mapDomainInProof p a = mapDomainEqDegree p I from ha]
      exact not_not.1 hI
    · rw [LinearMap.comp_apply, hSubEqMul, hε]
end image

variable (p K N) in
def endDep : Module.End K (submoduleDep_5 p dep K N) →ₗ[K] DualSubmoduleDepCarrier p dep K N := LinearMap.llcomp K _ _ _ (prodGt p K N 0)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem endDepEqDualMap (u u' : Module.End K (submoduleDep_5 p dep K N)) :
    endDep p K N (u * u') = u'.dualMap (endDep p K N u) := rfl

theorem submoduleEqDep [CharP K p] [Infinite K] {c : ℕ → ℕ} (hc : WittVectorRangeCoeffToZModData p c) (hN : N ≤ p) :
    ∃ π : idealMvPowerSeries K dep →ₗ[K] DualSubmoduleDepCarrier p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : ProjectiveVarietiesCondition dep | S (mapDomainInProof p a)}).map π =
        natDegreeEqPolynomial p dep K N (restrictSupport K {a : ProjectiveVarietiesCondition dep | ¬ S (mapDomainEqDegree p a)})) ∧
      ∀ (z : ι → ℤ) (B M : Submodule K (idealMvPowerSeries K dep)), B.map π = natDegreeEqPolynomial p dep K N M →
        (B.map (LinearMap.mulLeft K (depInProof_23 p dep c K z))).map π =
          natDegreeEqPolynomial p dep K N (M.comap (algebraicIndependentEqZero dep K (wittVector_2 p K z)).toLinearMap) := by
  obtain ⟨t, ht, hRangeEqBy, htrImpl⟩ := fNeSubalgebra (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, hAlgebraMapEqAeval_2, hvalImpl⟩ := ht.injectiveIdentity_3
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hzeroImpl : ∀ I l i, dep l ≤ i → p ^ i ≤ mapDomainEqDegree p I l → T.coeff I = 0 := fun I l i hi h => by
    apply hf
    rw [hAlgebraMapEqAeval_2, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [hRangeEqBy]
    exact valueEqZero_377 (hN.trans (castPosOutLe ((Nat.pow_le_pow_right hp1 hi).trans h))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, hprodImpl⟩ := hT.appIdentity_2 hc K (Finset.univ.sup dep) fun I l => hzeroImpl I l _ (hM l)
  have realInProof_32 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact hzeroImpl I l i hi (by rw [hI, Pi.single_eq_same])
  have hgr : IsLocalRingIdealCondition p K ν T := hprodImpl ▸ prodMemRange hp realInProof_32 _
  have hε : ∀ I, ((endDep p K N).comp f.toLinearMap) (T.coeff I) = prodGt p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hAlgebraMapEqAeval_2, prodGtEqDep, ← constantCoeffEqCoeff (p := p), ← hRangeEqBy]
    rfl
  refine ⟨_, restrictSupportEqDep hT hν hgr _ hε, fun z B M hB => ?_⟩
  have he : f (gen dep K ν (depInProof_23 p dep c K z)) = val t (wittVector_2 p K z) := by
    rw [genEqDep hc.zero realInProof_32 hM, ← hprodImpl, ← hvalImpl, Pt.wittVectorIdentity_4]
  have hinv : ∀ y y' : Pt p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' h Q => by
    apply Subtype.ext
    rw [htrImpl, htrImpl, ← trdegIdentity_2, h, depEqAlgHom, AlgHom.id_apply]
  rw [← depIdentity_28 (htrImpl (wittVector_2 p K z)) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, endDepEqDualMap]

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.RestrictSupportMonomialMemRestrictTheory
