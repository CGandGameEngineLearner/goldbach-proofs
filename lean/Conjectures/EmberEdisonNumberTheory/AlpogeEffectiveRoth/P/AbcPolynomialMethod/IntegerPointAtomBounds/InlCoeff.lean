import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.ExplicitBounds2

open scoped BigOperators Pointwise
noncomputable section
namespace ExplicitBounds.IntegerPointReduction
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {ι κ φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]

section WittVector

variable {S : Type} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ}

private theorem wittVector_34 (c : ℤ) : WittVectorDegrees.AnalyticAtCondition Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using WittVectorDegrees.AnalyticAtCondition.aevalIff
  | succ i ih => simpa using ih.add WittVectorDegrees.AnalyticAtCondition.ackMembership
  | pred i ih => simpa [sub_eq_add_neg] using ih.add WittVectorDegrees.AnalyticAtCondition.ackMembership.existsCharZeroIsAlgClosed

private theorem finsuppGtPow {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ)
    (γ : σ → ℤ) (h : ∀ v ∈ t, WittVectorDegrees.AnalyticAtCondition Φ (γ v) m (f v)) :
    WittVectorDegrees.AnalyticAtCondition Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using WittVectorDegrees.AnalyticAtCondition.ackMembership
  | insert v t hvImpl ih =>
    rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

end WittVector

section AbsoluteValueMatrixCondition_7

variable (p) (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

private def prodInrInl (N : ℤ) : Set (ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) :=
  {a | (prodInProof p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = inrInl_7 ∧ 0 < v.1.2}

private def restrictSupportToAddSubgroup_2 : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) where
  F N := (restrictSupport K (prodInrInl (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    have h : (1 : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) ∈ restrictSupport K 0 := by
      rw [restrictSupport_zero]
      exact Submodule.one_le.1 le_rfl
    refine restrictSupport_mono (R := K) ?_ h
    rintro _ rfl
    simp [prodInrInl, prodInProof]
  mul {x y f g} hf hg := by
    have hfg : f * g ∈ restrictSupport K (prodInrInl (ι := ι) (φ := φ) (s := s) p n k τ x +
        prodInrInl p n k τ y) := by
      rw [restrictSupport_add]
      exact Submodule.mul_mem_mul hf hg
    refine restrictSupport_mono (R := K) ?_ hfg
    rintro _ ⟨a, ⟨ha₁, ha₂⟩, b, ⟨hb₁, hb₂⟩, rfl⟩
    refine ⟨by simpa [prodInProof] using add_le_add ha₁ hb₁, fun v hvImpl => ?_⟩
    by_cases h : a v = 0
    · exact hb₂ v (by simpa [h] using hvImpl)
    · exact ha₂ v h

variable {p K n k τ}

omit [Fact p.Prime] in
private theorem supportIff_9 {N : ℤ} {F : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)} :
    F ∈ (restrictSupportToAddSubgroup_2 p K n k τ).F N ↔
      ∀ a ∈ F.support, a ∈ prodInrInl (ι := ι) (φ := φ) (s := s) p n k τ N :=
  (mem_restrictSupport_iff _).trans ⟨fun h _ ha => h ha, fun h a ha => h a ha⟩

omit [Fact p.Prime] in
private theorem monotoneInProof_85 :
    Monotone (restrictSupportToAddSubgroup_2 (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy F hF
  rw [supportIff_9] at hF ⊢
  exact fun a ha => ⟨(hF a ha).1.trans hxy, (hF a ha).2⟩

omit [Fact p.Prime] in
private theorem wittVectorCoeffMk (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (restrictSupportToAddSubgroup_2 (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (wittVector_53 p K n) := by
  classical
  intro j _
  rw [wittVector_53, WittVector.coeff_mk]
  split_ifs with h
  · rw [supportIff_9]
    intro a ha
    obtain rfl : a =
        Finsupp.single (⟨(inrInl_7, j), h.2⟩ : elimInr (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) 1 :=
      Finset.mem_singleton.1 (support_monomial_subset ha)
    refine ⟨?_, fun v hvImpl => ?_⟩
    · change (prodInProof p n k τ (Finsupp.single _ 1) : ℤ) ≤ 1 * (p : ℤ) ^ j
      rw [prodInProof]
      erw [Finsupp.weight_single]
      simp [inlInr_45, inrInl_7]
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 hvImpl
    exact ⟨rfl, h.1⟩
  · exact zero_mem _

theorem coeffRestrictSupport (K : Type) [Field K] (n k : ℕ)
    (τ : ι → ℝ) (m : ℕ) {j : ℕ} (hj : j < n) :
    (wittVector_48 (ι := ι) (φ := φ) (s := s) p K n m).coeff j ∈
      addSubgroupMvPolynomial_2 p K n k τ ((n - 1) * p ^ j) ⊓
        restrictSupport K {a : ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) |
          ∀ v, a v ≠ 0 → v.1.1 = inrInl_7 ∧ 0 < v.1.2} := by
  have hb : WittVectorDegrees.AnalyticAtCondition (restrictSupportToAddSubgroup_2 (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) j
      (wittVector_48 p K n m) := by
    refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun i hi => ?_
    have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
      have := Finset.mem_range.1 hi
      omega
    exact ((wittVector_34 _).mul (((wittVectorCoeffMk j).pow i).mono monotoneInProof_85
      (by simpa using hi'))).of_eqImpl (zero_add _)
  have h := supportIff_9.1 (hb j le_rfl)
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff _).2 fun a ha => ?_,
    (mem_restrictSupport_iff _).2 fun a ha => (h a ha).2⟩
  exact_mod_cast (h a ha).1

end AbsoluteValueMatrixCondition_7

section Relation

variable (p) (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

private def inlInr_46 (v : elimInr (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) : ℤ :=
  (inlInr_45 n k τ v.1.1 * p ^ v.1.2 : ℕ)

private def weightedHomogeneousSubmoduleInlInr : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
    (inlInr_46 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := isWeightedHomogeneous_one _ _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

variable {p K n k τ}

omit [Fact p.Prime] in
private theorem fMembership_45 {F : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)}
    {N : ℕ} (h : F ∈ (weightedHomogeneousSubmoduleInlInr p K n k τ).F N) : F ∈ submoduleInProof_237 p K n k τ N :=
  (mem_restrictSupport_iff _).2 fun a ha => by
    have h' := h (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, inlInr_46, nsmul_eq_mul] at h'
    change Finsupp.weight _ a = N
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact_mod_cast h'

omit [Fact p.Prime] in
private theorem univGt (l : ExplicitBoundsCarrier_3 ι φ s) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (weightedHomogeneousSubmoduleInlInr p K n k τ) (inlInr_45 n k τ l) m
      (aevalIdentity p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) K l) := by
  intro j _
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs with h
  · change IsWeightedHomogeneous (inlInr_46 p n k τ) _ _
    convert isWeightedHomogeneous_X K (inlInr_46 p n k τ)
      (⟨(l, j), h⟩ : elimInr (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) using 1
    simp [inlInr_46]
  · exact zero_mem _

end Relation

theorem inlCoeff_3 (n k : ℕ)
    (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : κ) {j : ℕ}
    (hj : j < n) :
    (subfieldInProof_35 (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈
      submoduleInProof_237 p (ResidueGeometry.PrimeFieldClosure p) n k τ (supportSup_4 (explicitBounds_20 n k τ) (ρ i) * p ^ j) := by
  classical
  refine fMembership_45 ?_
  have key : WittVectorDegrees.AnalyticAtCondition (weightedHomogeneousSubmoduleInlInr p (ResidueGeometry.PrimeFieldClosure p) n k τ)
      (supportSup_4 (explicitBounds_20 n k τ) (ρ i) : ℤ) j
      (subfieldInProof_35 (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [subfieldInProof_35, mvPolynomialInProof_147, aevalIdentity_19, map_sum]
    refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun a ha => ?_
    have hwt : Finsupp.weight (explicitBounds_20 n k τ) a ≤ supportSup_4 (explicitBounds_20 n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (explicitBounds_20 n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine ((wittVector_34 _).mul (finsuppGtPow _ _ _ (fun v => (inlInr_45 n k τ v : ℤ))
      fun v _ => univGt v j)).of_eqImpl ?_
    have hw : Finsupp.weight (inlInr_45 (φ := φ) (s := s) n k τ)
        (Finsupp.mapDomain Sum.inl a + Finsupp.single inrInl_7
          (supportSup_4 (explicitBounds_20 n k τ) (ρ i) - Finsupp.weight (explicitBounds_20 n k τ) a)) =
        supportSup_4 (explicitBounds_20 n k τ) (ρ i) := by
      rw [map_add, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]),
        Finsupp.weight_single]
      change Finsupp.weight (explicitBounds_20 n k τ) a + (_ - _) • 1 = _
      rw [smul_eq_mul, mul_one]
      omega
    have hsum (S : ExplicitBoundsCarrier_3 ι φ s →₀ ℕ) :
        ∑ v ∈ S.support, (S v : ℤ) * (inlInr_45 n k τ v : ℤ) =
          (Finsupp.weight (inlInr_45 n k τ) S : ℤ) := by
      rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, Nat.cast_mul]
    rw [zero_add, hsum, hw]
  simpa using key j le_rfl

end ExplicitBounds.IntegerPointReduction
