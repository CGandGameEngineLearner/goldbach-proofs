module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.WittVectorIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.SubmoduleZModEqMatrix
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.DistBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FinrankIdentityLowRange

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.IioEqRangeMapValEmbeddingUnivTheory
open RadialMetricAction ResidueGeometry SupportSingleSubsetIsDenseTheory
variable {p m : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {γ : ℝ → ℝ≥0} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {d : ℕ}
  {N C C' : subringInProof_5 p m}

theorem lowEqAdd (d : ℕ) : low p m d = wittVector_3 (1 : stableGLModPow p m) fun _ : Fin d => m + 1 := by
  ext a
  rw [valueEqZero_195 fun _ => le_rfl, low, Finsupp.mem_supported']
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and, Set.mem_Iio, not_lt]
  rfl

theorem lowBound_3 {d d' : ℕ} (h : d ≤ d') : low p m d ≤ low p m d' :=
  Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem disjointLow (d : ℕ) : Disjoint (low p m d) (.span _ {basisVec d}) :=
  (isComplLow d).disjoint.mono_right (Submodule.span_mono (by rintro _ rfl; exact ⟨d, Set.self_mem_Ici, rfl⟩))

theorem lowEqSpan (h : basisVec d ∈ C) : C ⊓ low p m (d + 1) = .span _ {basisVec d} ⊔ C ⊓ low p m d := by
  have e : low p m (d + 1) = .span _ {basisVec d} ⊔ low p m d := by
    rw [low, low, show Set.Iio (d + 1) = {d} ∪ Set.Iio d by ext; simp, Finsupp.supported_union,
      Finsupp.supported_eq_span_single _ {d}, Set.image_singleton]
  rw [e, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h), inf_comm]

theorem lowIdentity_10 (h : ∀ l, d ≤ l → basisVec l ∈ C) (h' : ∀ l, d ≤ l → basisVec l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e : C ⊔ C' = (C ⊓ low p m d ⊔ C' ⊓ low p m d) ⊔ signIdentity 1 d := by
    rw [sup_sup_distrib_right, ← cEqLow h, ← cEqLow h']
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right), (isComplLow d).symm.inf_eq_bot, sup_bot_eq]

theorem botIdentity_24 (h : N.FG) (C : subringInProof_5 p m) : logbToAddSubgroup N C = logbToAddSubgroup N ⊥ - logbToAddSubgroup (N ⊓ C) ⊥ := by
  rw [nIdentity_11 bot_le (inf_le_left : N ⊓ C ≤ N) (.inl h), addSubgroupInfRelIndexLeftEq, add_sub_cancel_right]

theorem topEqLow (h : ∀ l, d ≤ l → basisVec l ∈ C) : logbToAddSubgroup ⊤ C = logbToAddSubgroup (low p m d) ⊥ - logbToAddSubgroup (C ⊓ low p m d) ⊥ := by
  have top : low p m d ⊔ C = ⊤ :=
    top_le_iff.1 ((isComplLow d).sup_eq_top.ge.trans (sup_le_sup_left (le_sup_right.trans (cEqLow h).ge) _))
  rw [← top, submoduleSupToAddSubgroupEq, botIdentity_24 (lowInProof d), inf_comm]

theorem measurePrimeEqLam (hγ : IsWindowRangeWeight p γ) (le : ∀ μ, γ μ ≤ lam) :
    weightInner p γ γ + weightInner p γ (lam • indicatorPrime p - γ) = lam * weightMass p γ := by
  rw [← measurePrimeIdentity hγ.1 ((filterIndicatorPrime.smul lam).intermediateFieldGt hγ.1.1).1 hγ.1, weightInner, weightMass, ← MeasureTheory.integral_const_mul]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ windowRange p
  · simp [indicatorPrime, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]

theorem submoduleZModSubmoduleSubfield (l : ℕ) : IsUniformLocal (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) := finrankIdentity_8 ι 1 l

theorem submoduleSubfieldGt (s : Finset ℕ) : MutuallyIndependent fun l : s => isHomogeneousIdentity ι (basisVec l : VectorModPow p m) :=
  (iffCardSubmoduleIndep.1 (RenamingSupportSingleSubsetTheory.embeddingSubtypeGt ι (1 : stableGLModPow p m) s)).2

theorem submoduleMatrixSubmoduleSize_2 {l : ℕ} (h : l < d) {y : W.M.F} (hy : IsFixedByStabilizer (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) y) :
    IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (m + 1)) ι d)) y :=
  hy.mono (submoduleSize_2 (dependsOnRangeImage ι (Finsupp.support_single_subset.trans (by simpa using h))))

theorem rangeImageIdentity (q d : ℕ) : coordIndices q ι (d + 1) = coordIndices q ι d ∪ imageInjective q ι {d} := by
  rw [coordIndices, coordIndices, ← Finset.image_union, Finset.range_add_one, Finset.insert_eq, Finset.union_comm]

theorem disjointRangeImage (q d : ℕ) : Disjoint (coordIndices q ι d) (imageInjective q ι {d}) := disjointImageInjective (by simp)

theorem indepSubmoduleSubfield (d : ℕ) : Indep (isHomogeneousIdentity ι (basisVec d : VectorModPow p m)) (submoduleSize (coordIndices (p ^ (m + 1)) ι d)) :=
  indepInProof (dependsOnImageInjective ι (s := {d}) Finsupp.support_single_subset) (dependsOnSubmoduleSize _)
    (disjointRangeImage _ d).symm

theorem submoduleSubfieldEqSubmoduleSize (d : ℕ) : entropyFiltration W (isHomogeneousIdentity ι (basisVec d : VectorModPow p m)) = entropyFiltration W (submoduleSize (imageInjective (p ^ (m + 1)) ι {d})) := by
  rw [submoduleSizeEqSpan_2, SupportSingleSubsetIsDenseTheory.spanIdentity_8, isHomogeneousIdentity, finsuppEqCoord, ← (coordInProof (logHeightLeLog p m) _).top, topEqSubmoduleSize_2]

variable [W.IsDense]

theorem elimStepConditionEq {I : Finset MixedAlphabetIndex} {x y : W.M.F} (hx : RenamingDisjointCondition I x) (hy : RenamingDisjointCondition I y) (c : ℝ≥0) :
    x ⊞₂ (y ⊞₂ c • negCoordinateFiltration W I) = x ⊞₂ y ⊞₂ c • negCoordinateFiltration W I :=
  (RadialMetricAction.IdealIndRenameBindData.elimInProof (valueEqZero_12 (spanRangeEqZero I) c) ((submoduleSize_6 hx).stepCondition c) ((submoduleSize_6 hy).stepCondition c)).symm

theorem matrixConditionSpan_2 {x : ℕ → W.M.F} (hx : ∀ l, IsPolarToInvariants (x l) ∧ IsFixedByStabilizer (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) (x l)) (d : ℕ) :
    IsPolarToInvariants (boxSum (Finset.range d) x) ∧ IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (m + 1)) ι d)) (boxSum (Finset.range d) x) :=
  ⟨(matrixConditionEqMatrix_2 (Z := fun l => isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) (submoduleSubfieldGt _) fun l _ => matrixConditionSubmodule (hx l).1 (hx l).2).1,
    (submoduleMatrixIsClosed _).1.spanInProof fun l hl => submoduleMatrixSubmoduleSize_2 (Finset.mem_range.1 hl) (hx l).2⟩

variable (S : PrimePowerFiltrationSystem D) (hγ : IsWindowRangeWeight p γ)
include hγ

theorem submoduleMatrixSubmoduleSize (h : N ≤ low p m d) : IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (m + 1)) ι d)) (S.wittVector_4 γ ι N) :=
  (S.matrixConditionEqBot hγ (leLowIff (lowInProof d) h)).2.1.mono (submoduleSize_2 (dependsOnSubmoduleZMod h))

theorem rangeImageWittVector (h : N ≤ low p m d) : RenamingDisjointCondition (coordIndices (p ^ (m + 1)) ι d) (S.wittVector_4 γ ι N) :=
  (submoduleMatrixSubmoduleSize S hγ h).renamingZIdentity (dependsOnSubmoduleSize _)

theorem coneInProof_11 {n : ℕ} {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) : IsPolarToInvariants (S.G γ n n E) ∧ IsFixedByStabilizer E (S.G γ n n E) :=
  ⟨(S.eqvReflSubmoduleMatrix hγ le_rfl).isCentered E hE, (S.eqvReflSubmoduleMatrix hγ le_rfl).eqv.aevalEqU hE⟩

theorem coneLam {n : ℕ} {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) (lam : ℝ≥0) :
    IsPolarToInvariants (S.co γ lam n E) ∧ IsFixedByStabilizer E (S.co γ lam n E) :=
  ⟨(S.lamInProof_15 hγ lam n).isCentered E hE, (S.lamInProof_15 hγ lam n).eqv.aevalEqU hE⟩

theorem lamInProof_25 (le : ∀ μ, γ μ ≤ lam) {n : ℕ} {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    SubmoduleTopMatrixConditionFixData E (S.G γ n n E) (S.co γ lam n E) :=
  ⟨(coneInProof_11 S hγ hE).1, (coneLam S hγ hE lam).1, S.lamIdentity_10 hγ le hE ▸ (matrixCondition hE.1).smul lam, (coneInProof_11 S hγ hE).2,
    (coneLam S hγ hE lam).2⟩

theorem wittVectorEqSpan (d : ℕ) : S.wittVector_4 γ ι (low p m d) =
    boxSum (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) := by
  have flat : FixCondition (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) :=
    flatMem (Z := fun l => isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) (submoduleSubfieldGt _) fun l _ => coneInProof_11 S hγ (submoduleZModSubmoduleSubfield l)
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ] at flat ⊢
  rw [flat.map, lowEqAdd, S.wittVectorIdentity_6 hγ fun _ => le_rfl]
  rfl

theorem wittVectorEqSubmoduleSubfield (h : N ≤ low p m d) :
    S.wittVector_4 γ ι (.span _ {basisVec d} ⊔ N) = S.G γ (m + 1) (m + 1) (isHomogeneousIdentity ι (basisVec d : VectorModPow p m)) ⊞₂ S.wittVector_4 γ ι N := by
  rw [← S.wittVectorEqAdd hγ (show SubgroupZModFinrankIdentityCondition (basisVec d : VectorModPow p m) from finrankIdentity_4 1 d) le_rfl, addEqSpan,
    S.wittVectorIdentity_15 hγ (Submodule.fg_span_singleton _) (leLowIff (lowInProof d) h),
    ((disjointLow d).symm.mono_right h).eq_bot, S.wittVectorEqZero hγ, boxEqTop]

theorem wittVectorEqLam (le : ∀ μ, γ μ ≤ lam) (d : ℕ) :
    S.wittVector_4 γ ι (low p m d) ⊞₂ boxSum (Finset.range d) (fun l => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) =
      lam • entropyFiltration W (submoduleSize (coordIndices (p ^ (m + 1)) ι d)) := by
  rw [wittVectorEqSpan S hγ, submoduleSizeEqSpan ι (submoduleEqElim d : stableGL.ActsBelow (1 : stableGLModPow p m) d), spanIdentity_3,
    (matrixConditionEqMatrix_2 (Z := fun l => isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) (submoduleSubfieldGt _) fun l _ => lamInProof_25 S hγ le (submoduleZModSubmoduleSubfield l)).2.2]
  exact SupportSingleSubsetIsDenseTheory.spanIdentity fun l _ => S.lamIdentity_10 hγ le (submoduleZModSubmoduleSubfield l)

theorem measurePrimeLeMatrix (h : N ≤ low p m d) : weightInner p γ (lam • indicatorPrime p - γ) * logbToAddSubgroup N ⊥ ≤
    conePairing (S.wittVector_4 γ ι N) (boxSum (Finset.range d) fun l => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) := by
  have hγ' : IsWindowRangeWeight p (lam • indicatorPrime p - γ) := (filterIndicatorPrime.smul lam).intermediateFieldGt hγ.1.1
  have evalMemPow_2 : ∀ l, IsPolarToInvariants (lam • sumMemSubmodule_2 D (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) ∧
      IsFixedByStabilizer (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) (lam • sumMemSubmodule_2 D (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) := fun l =>
    ⟨((PrimePowerFiltrationSystem.spanRange_18 (D := D) _).isCentered _ (submoduleZModSubmoduleSubfield l)).smul lam,
      (submoduleMatrixIsClosed _).1.smul lam _ ((PrimePowerFiltrationSystem.spanRange_18 (D := D) _).eqv.aevalEqU (submoduleZModSubmoduleSubfield l))⟩
  have addIdentity_11 : ∀ E, S.G (lam • indicatorPrime p - γ) (m + 1) (m + 1) E ⊞₂ lam • sumMemSubmodule_2 D (m + 1) E = S.co γ lam (m + 1) E :=
    fun E => by rw [S.addIdentityFilterEq_2]; rfl
  have split := (matrixConditionEqMatrix_2 (s := Finset.range d) (Z := fun l => isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) (submoduleSubfieldGt _) fun l _ =>
    ⟨(coneInProof_11 S hγ' (submoduleZModSubmoduleSubfield l)).1, (evalMemPow_2 l).1, addIdentity_11 _ ▸ (coneLam S hγ (submoduleZModSubmoduleSubfield l) lam).1,
      (coneInProof_11 S hγ' (submoduleZModSubmoduleSubfield l)).2, (evalMemPow_2 l).2⟩).2.2
  simp only [addIdentity_11] at split
  rw [← split, ← wittVectorEqSpan S hγ', ← S.matrixEqBot_2 hγ hγ' h]
  exact (le_add_of_nonneg_right
    (S.matrixNonneg_23 hγ (leLowIff (lowInProof d) h) ⟨_, (matrixConditionSpan_2 evalMemPow_2 d).2⟩)).trans (matrixBound _ _ _)

end ArithmeticProofFramework.PrimePowerModules.IioEqRangeMapValEmbeddingUnivTheory
