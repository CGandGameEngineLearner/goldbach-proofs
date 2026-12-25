module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittGroupRepresentations.AevalEqPolynomial
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittGroupRepresentations.AffineHeight

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.EndSpecialLinearGroupRangeRatFunc
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem pEqQ_14 [Infinite K] {P Q : idealMvPowerSeries K dep} (h : ∀ y : Pt p ι K, ev K dep y P = ev K dep y Q) : P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : Pt p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hy : ev K dep y = aeval x := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, aeval_X]
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h y
  rwa [hy] at this

section rep
variable {E : Type} [Ring E] [Algebra K E] {t : ProjectiveVarietiesCondition dep →₀ E}

def mNePolynomial (t : ProjectiveVarietiesCondition dep →₀ E) (φ : Module.Dual K E) : idealMvPowerSeries K dep := ∑ I ∈ t.support, monomial I (φ (t I))

theorem coeffEqGetD (φ : Module.Dual K E) (I : ProjectiveVarietiesCondition dep) : (mNePolynomial t φ).coeff I = φ (t I) := by
  classical
  rw [mNePolynomial, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]

theorem supportInclusion_2 (φ : Module.Dual K E) : (mNePolynomial t φ).support ⊆ t.support := fun I hI => by
  rw [mem_support_iff, coeffEqGetD] at hI
  exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h, map_zero])

omit [Fact p.Prime] in
theorem algebraMapIdentity_50 (φ : Module.Dual K E) (y : Pt p ι K) : ev K dep y (mNePolynomial t φ) = φ (val t y) := by
  rw [supportIdentity_7 y _ (supportInclusion_2 φ), val, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun I _ => by rw [coeffEqGetD, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem algebraMapEqY_3 (y : Pt p ι K) : Pt.map (algebraMap K K) y = y := by
  funext l
  ext j
  simp [Pt.map]

theorem exists_liftImpl {A : Type} [CommRing A] (t : ProjectiveVarietiesCondition dep →₀ E) (f : A →+* E) (hf : Function.Injective f)
    (h : ∀ I, ∃ a, f a = t I) : ∃ T : idealMvPowerSeries A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  have hT : ∀ I, f ((∑ L ∈ t.support, monomial L (a L) : idealMvPowerSeries A dep).coeff I) = t I := fun I => by
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hI
    · exact ha I
    · rw [Finsupp.notMem_support_iff.mp hI, map_zero]
  refine ⟨_, fun I hI => Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (hf ?_), hT⟩
  rw [hT, h0, map_zero]

variable [Infinite K]

theorem depEqLinearMap (h : SubmoduleFinrankBoundCondition p K t) (φ : Module.Dual K E) (y : Pt p ι K) :
    algebraicIndependentEqZero dep K y (mNePolynomial t φ) = mNePolynomial t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  pEqQ_14 (p := p) fun x => by
    rw [depIdentity_13, algebraMapEqY_3, algebraMapIdentity_50, algebraMapIdentity_50, h.add]
    rfl

theorem linearMapIdentity_27 (h : SubmoduleFinrankBoundCondition p K t) (φ : Module.Dual K E) (J : ProjectiveVarietiesCondition dep) :
    D p K J (mNePolynomial t φ) = mNePolynomial t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  pEqQ_14 (p := p) fun y => by
    rw [← depIdentity_14, depEqLinearMap h, coeffEqGetD, algebraMapIdentity_50]
    rfl

theorem mulEqSupport (h : SubmoduleFinrankBoundCondition p K t) (I J : ProjectiveVarietiesCondition dep) : t I * t J = ∑ L ∈ t.support, aevalEqPolynomial_2 p I J L • t L := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h1 := coeffIdentity_32 (p := p) I J (mNePolynomial t φ) (supportInclusion_2 φ)
  rw [linearMapIdentity_27 h, coeffEqGetD] at h1
  rw [map_sub, map_sum, sub_eq_zero]
  refine h1.trans (Finset.sum_congr rfl fun L _ => ?_)
  rw [coeffEqGetD, map_zsmul]

end rep

section regular
variable [Fintype ι] [DecidableEq ι]

theorem depMembership_28 {γ : ℝ} {Q : idealMvPowerSeries K dep} (I : ProjectiveVarietiesCondition dep) (h : Q ∈ submoduleDep_6 p dep K 1 γ) :
    D p K I Q ∈ submoduleDep_6 p dep K 1 (γ - asIdealEqP p 1 I) := by
  refine depIffSupport_4.mpr fun a ha => ?_
  obtain ⟨b, hb, hw⟩ := addIdentity_12 ha
  have hdegImpl : asIdealEqP p 1 b = asIdealEqP p 1 a + asIdealEqP p 1 I := by
    rw [← mLeAdd, depIdentity, depIdentity, hw]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [mapDomainEqDegree, map_add, Pi.add_apply]
  have := depIffSupport_4.mp h b hb
  linarith

theorem depMembership_34 {N : ℝ} (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) (h : Q ∈ submoduleDep_5 p dep K N) : D p K I Q ∈ submoduleDep_5 p dep K N := by
  refine depIffSupport_4.mpr fun a ha => ?_
  have h1 := depIffSupport_4.mp (depMembership_28 I h) a ha
  have h2 : 0 ≤ asIdealEqP p 1 I := degreeNonneg (fun _ => zero_le_one) I
  linarith

theorem valueEqZero_780 {N : ℝ} {I : ProjectiveVarietiesCondition dep} (hI : N < asIdealEqP p 1 I) {Q : idealMvPowerSeries K dep} (h : Q ∈ submoduleDep_5 p dep K N) :
    D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := depIffSupport_4.mp (depMembership_28 I h) a ha
  have h2 : 0 ≤ asIdealEqP p 1 a := degreeNonneg (fun _ => zero_le_one) a
  linarith

variable (p dep K) in
def idealMemAdjoin (N : ℝ) : ProjectiveVarietiesCondition dep →₀ Module.End K (submoduleDep_5 p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (depMembership_34 I)) <|
    (depBound_4 (p := p) N).subset fun I hI => by
      by_contra hlt
      exact hI (LinearMap.ext fun Q => Subtype.ext (valueEqZero_780 (not_le.mp hlt) Q.2))

theorem depIdentity_39 {N : ℝ} (I : ProjectiveVarietiesCondition dep) (Q : submoduleDep_5 p dep K N) : (idealMemAdjoin p dep K N I Q : idealMvPowerSeries K dep) = D p K I Q := rfl

theorem depEqPow {N : ℝ} (I : ProjectiveVarietiesCondition dep) (k : ℕ) (Q : submoduleDep_5 p dep K N) :
    ((idealMemAdjoin p dep K N I ^ k) Q : idealMvPowerSeries K dep) = (D p K I ^ k) Q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, depIdentity_39, ih]

theorem depIdentity_46 {N : ℝ} (y : Pt p ι K) (Q : submoduleDep_5 p dep K N) :
    (val (idealMemAdjoin p dep K N) y Q : idealMvPowerSeries K dep) = algebraicIndependentEqZero dep K y Q := by
  have hs : (isRelPrimeBind p dep K (Q : idealMvPowerSeries K dep)).support ⊆ (idealMemAdjoin p dep K N).support := fun I hI => by
    rw [mem_support_iff, ← pderivIdentity_2, ← depIdentity_39] at hI
    exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h]; rfl)
  rw [algebraicIndependentEqZero, add_comm, aevalIdentity_10 _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [depEqQ, ← algebraMap_eq, depEqAlgebraMap, LinearMap.smul_apply, Submodule.coe_smul, depIdentity_39, mul_comm,
    Algebra.smul_def]

theorem depInProof_56 (N : ℝ) : SubmoduleFinrankBoundCondition p K (idealMemAdjoin p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext (by rw [depIdentity_39, depEqOne]; rfl)
  add y y' := LinearMap.ext fun Q => Subtype.ext (by rw [Module.End.mul_apply, depIdentity_46, depIdentity_46, depIdentity_46, trdegIdentity_2])

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem qMemDep_8 (Q : idealMvPowerSeries K dep) : ∃ N : ℝ, Q ∈ submoduleDep_5 p dep K N := by
  obtain ⟨M, hM⟩ := (Q.support.image (asIdealEqP p 1)).bddAbove
  refine ⟨M + 1, fun a ha => ?_⟩
  have : asIdealEqP p 1 a ≤ M := hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
  exact lt_of_le_of_lt this (lt_add_one M)

end regular

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.EndSpecialLinearGroupRangeRatFunc
