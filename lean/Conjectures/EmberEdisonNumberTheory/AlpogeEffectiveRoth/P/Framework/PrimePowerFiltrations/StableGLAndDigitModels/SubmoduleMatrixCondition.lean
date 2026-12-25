module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.EqvEqv
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Congr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.LevelLift
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

theorem powBoundInProof_21 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem zModGt_6 {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : MixedSampleSpace → R} (h : IsUniformLocal (pairVariables E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) : IsUniformLocal (pairVariables (natDegreeNeEval (g 0) ![E₁, E₂]) (natDegreeNeEval (g 1) ![E₁, E₂])) := by
  have bij : Function.Bijective g.mulVec :=
    Finite.injective_iff_bijective.1 (Matrix.mulVec_injective_of_isUnit hg)
  exact (equivOfBijective (finTwoArrowEquivFinCasesGt_2 h) bij).comp (uniqueApplySymmApply (finTwoArrowEquiv R))

section EtaleCoordinates
variable [W.IsDense] (D : PrimeDigitModel W) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))}
theorem isUnitEqDomain (hp : 3 ≤ p) (h : IsUniformLocal (pairVariables E₁ E₂)) {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) (hγ' : ∀ i, IsBoundedWeight p (γ' i)) :
    IsAsymptotic (truncEntropySum W (j + 1) E₁ ⊞₂ truncEntropySum W (j + 1) E₂)
      (digitFiltration D (j + 1) γ (natDegreeNeEval (g 0) ![E₁, E₂]) ⊞₂ digitFiltration D (j + 1) γ' (natDegreeNeEval (g 1) ![E₁, E₂]))
      (digitFiltration D (j + 1) γ (natDegreeNeEval_2 (digitAt p 0 (g 0 0)) (digitAt p 0 (g 0 1)) E₁ E₂) ⊞₂
        digitFiltration D (j + 1) γ' (natDegreeNeEval_2 (digitAt p 0 (g 1 0)) (digitAt p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u, u', -⟩ := indepIff.1 (zModGt_6 h hg)
  have coneAckMembershipNe : ∀ α i, IsBoundedWeight p (![γ, γ'] α i) := Fin.forall_fin_two.2 ⟨hγ, hγ'⟩
  have := chartImpl (D := D) (finTwoArrowEquivFinCasesGt_2 h) g hg ![γ, γ'] coneAckMembershipNe
    (fun α => digitFiltration D (j + 1) (![γ, γ'] α) (natDegreeNeEval (g α) ![E₁, E₂]))
    (fun α => (spanRange_5 (coneAckMembershipNe α)).eqv.aevalEqU ((Fin.forall_fin_two (p := fun α => IsUniformLocal (natDegreeNeEval (g α) ![E₁, E₂]))).2
      ⟨u, u'⟩ α)) (fun _ => leAntisymmTransEq _ _) hp
  rw [spanUniv_4, spanIdentity_6, spanIdentity_6, spanIdentity_6] at this
  have e : ∀ α (γ : ℕ → ℝ → ℝ≥0), (boxSum (Finset.range (j + 1)) fun i => D.weightedFiltration (γ i) (submoduleZMod_14 i (g α) ![E₁, E₂])) =
      digitFiltration D (j + 1) γ (natDegreeNeEval_2 (digitAt p 0 (g α 0)) (digitAt p 0 (g α 1)) E₁ E₂) := fun α γ => spanIdentity fun i hi => by
    rw [zModIdentity_14 _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [submoduleZMod_14, natDegreeNeEval]
  rwa [e, e] at this

theorem matrixGtAdd_2 (hp : 3 ≤ p) (h : IsUniformLocal (pairVariables E₁ E₂)) : IsAsymptotic (truncEntropySum W (j + 1) E₁ ⊞₂ truncEntropySum W (j + 1) E₂)
    (entropyFiltration W fun ω => E₁ ω + E₂ ω) (entropyFiltration W (natDegreeNeEval_2 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
  have hg : IsUnit (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp
  have one : digitAt p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    have : Fact (1 < p ^ (j + 1)) := ⟨powBoundInProof_21 p j⟩
    simp [digitAt, ZMod.val_one]
  have zero : digitAt p 0 (0 : ZMod (p ^ (j + 1))) = 0 := by simp [digitAt]
  obtain ⟨u, u', -⟩ := indepIff.1 (zModGt_6 h hg)
  have := isUnitEqDomain D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => IsBoundedWeight.const 1) fun _ => IsBoundedWeight.const 0
  have e : natDegreeNeEval_2 0 1 E₁ E₂ = E₂ := funext fun ω => by simp [natDegreeNeEval_2]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one, zero, e] at this
  rw [valueEqZero_78 D u', valueEqZero_78 D (indepIff.1 h).2.1, boxEqTop, boxEqTop, spanRangeIdentity_2 u,
    spanRangeIdentity_2 (indepIff.1 (zModInjectiveIffBijective one_ne_zero 1 h)).1] at this
  convert this using 2
  funext ω
  simp [natDegreeNeEval]
end EtaleCoordinates

abbrev oneLeMulOfOneLeOfOneLe_2 (p j l : ℕ) : MixedAlphabetIndex := coordIndex (p ^ (j + 1)) (evenEmbedding l)
abbrev submoduleZMod_6 (p j l : ℕ) : MixedSampleSpace → ZMod (p ^ (j + 1)) := evenForm (basisVec l : VectorModPow p j)
def flatInProof (p j a b : ℕ) : Finset MixedAlphabetIndex := {oneLeMulOfOneLeOfOneLe_2 p j a} ∪ {oneLeMulOfOneLeOfOneLe_2 p j b}

omit [Fact p.Prime] in
theorem iffInjectivePrime {a b : ℕ} : oneLeMulOfOneLeOfOneLe_2 p j a = oneLeMulOfOneLeOfOneLe_2 p j b ↔ a = b :=
  ⟨fun h => evenEmbedding.injective (congrArg Prod.snd h), fun h => h ▸ rfl⟩
omit [Fact p.Prime] in
theorem submoduleZModEqCoord (l : ℕ) : submoduleZMod_6 p j l = coordVar _ (evenEmbedding l) := finsuppEqCoord _ l
theorem zModEqFinsupp (l : ℕ) : reduceModP (basisVec l : VectorModPow p j) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (j + 1)) := ⟨powBoundInProof_21 p j⟩
  simp [reduceModP, digitAt, ZMod.val_one]
theorem zModNeZero_2 (l : ℕ) : reduceModP (basisVec l : VectorModPow p j) ≠ 0 := by simp [zModEqFinsupp]
theorem generalPositionSubmoduleZMod_2 (l : ℕ) : GeneralPositionImpl {oneLeMulOfOneLeOfOneLe_2 p j l} (submoduleZMod_6 p j l) :=
  ⟨submoduleZMod_15 (zModNeZero_2 l), submoduleZModEqCoord (p := p) (j := j) l ▸ coordInProof (powBoundInProof_21 p j) _⟩
theorem generalPositionSubmoduleZMod {a b : ℕ} (h : a ≠ b) : GeneralPositionImpl (flatInProof p j a b) (pairVariables (submoduleZMod_6 p j a) (submoduleZMod_6 p j b)) :=
  (generalPositionSubmoduleZMod_2 a).evalEqZero (generalPositionSubmoduleZMod_2 b) (by simpa [iffInjectivePrime] using h)
omit [Fact p.Prime] in
theorem disjointInProof_3 {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) : Disjoint (flatInProof p j a b) (flatInProof p j c d) := by
  simp only [flatInProof, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_singleton, ne_eq, iffInjectivePrime]
  tauto

structure SubmoduleMatrixCondition_3 (W : ResidueGaussianGeometry p) (j d : ℕ) (Ξ hyInProof_2 : W.M.F) : Prop where
  topInProof : L2Filtration.IsOpposite Ξ hyInProof_2
  inv : ∀ x : W.M.F, IsRenamingInvariant x → L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 x ∧ conePairing Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, RenamingDisjointCondition (flatInProof p j a b) x → RenamingDisjointCondition (flatInProof p j a b) y →
    asymptoticDist Ξ x y = asymptoticDist (truncEntropySum W (j + 1) (submoduleZMod_6 p j a) ⊞₂ truncEntropySum W (j + 1) (submoduleZMod_6 p j b)) x y
  zMod_3 : ∀ (D : PrimeDigitModel W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, IsBoundedWeight p (γ i)) → ∀ L, IsUniformLocal L →
    (∀ i < j + 1, IsDeterminedBy (digitAt p i ∘ L) fun ω (α : Fin d) => digitAt p i (submoduleZMod_6 p j α ω)) →
    L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (digitFiltration D (j + 1) γ L)
  neg : ∀ I ⊆ coordIndices (p ^ (j + 1)) evenEmbedding d, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (negCoordinateFiltration W I)

variable [W.IsDense]
theorem matrixConditionMatrix {n : ℕ} {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) : IsPolarToInvariants (truncEntropySum W n E) ∧ IsFixedByStabilizer E (truncEntropySum W n E) := by
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
  obtain ⟨E', -, i⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeIdentity i.symm
  exact (matrixSpanRange (D := D) hE hB).2.1

theorem existsSubmoduleZModSubgroupZMod (W : ResidueGaussianGeometry p) [W.IsDense] (j d : ℕ) : ∃ Ξ hyInProof_2, SubmoduleMatrixCondition_3 W j d Ξ hyInProof_2 := by
  have hE : IsUniformLocal fun ω (α : Fin d) => submoduleZMod_6 p j α ω := submoduleZModGt (1 : stableGLModPow p j) Fin.valEmbedding
  have hB : (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (j + 1)) evenEmbedding d)).Is fun ω (α : Fin d) => submoduleZMod_6 p j α ω := by
    simpa only [submoduleZModEqCoord] using rangeImageGtCoord evenEmbedding (powBoundInProof_21 p j) d
  obtain ⟨hyInProof_2, topInProof, powerSeriesCoeff_13, submoduleMatrix_218, -, zMod_3⟩ := existsSpanUnivMatrixCondition_2 (W := W) hE hB
  have xiImpl : ∀ l, IsPolarToInvariants (truncEntropySum W (j + 1) (submoduleZMod_6 p j l)) ∧ IsFixedByStabilizer (submoduleZMod_6 p j l) (truncEntropySum W (j + 1) (submoduleZMod_6 p j l)) := fun l =>
    matrixConditionMatrix (generalPositionSubmoduleZMod_2 l).valuationIdentity_2
  have hFlat : ∀ (D : PrimeDigitModel W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, IsBoundedWeight p (γ i)) → ∀ L, IsUniformLocal L →
      (∀ i < j + 1, IsDeterminedBy (ResidueGeometry.digitAt p i ∘ L) fun ω (α : Fin d) => ResidueGeometry.digitAt p i (submoduleZMod_6 p j α ω)) →
      L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (j + 1) fun α : Fin d => submoduleZMod_6 p j α) hyInProof_2 (digitFiltration D (j + 1) γ L) := fun D γ hγ L hL h =>
    (evalIffSmul topInProof).spanInProof fun i hi => zMod_3 i (Finset.mem_range.1 hi) _
      (((D.eqv _ (hγ i)).aevalEqU (hL.comp (zModZMod (Finset.mem_range.1 hi)))).mono (h i (Finset.mem_range.1 hi)))
  refine ⟨_, hyInProof_2, topInProof, fun x hx => ?_, fun a ha b hb hab x y hx hy => ?_, hFlat, fun I hI => ?_⟩
  · have := matrixIdentity_97 topInProof ⟨powerSeriesCoeff_13.1, powerSeriesCoeff_13.2.monoSubsetUnionLeft⟩ ⟨submoduleMatrix_218.1, submoduleMatrix_218.2.monoSubsetUnionLeft⟩ hx
    exact ⟨this.1, this.2.1⟩
  · obtain ⟨𝒦, flat, mem, topInProof_2⟩ := matrixConditionMembership (iffCardSubmoduleIndep.1 hE).2 fun α : Fin d => xiImpl α
    let s : Finset (Fin d) := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩
    have cone : SmulBoxSpanDisjointUnionRightData 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have hNeInProof : (⟨b, hb⟩ : Fin d) ≠ ⟨a, ha⟩ := by simpa using hab.symm
    have e : Finset.univ = insert ⟨a, ha⟩ (insert ⟨b, hb⟩ s) := by
      rw [Finset.insert_erase (by simpa using hNeInProof), Finset.insert_erase (Finset.mem_univ _)]
    rw [spanUniv_4, e, spanIdentity_4 flat (by simp [s, hNeInProof.symm]) fun i _ => mem i,
      spanIdentity_4 flat (by simp [s]) fun i _ => mem i,
      ← flat.elimInProof (mem _) (mem _) (cone.spanInProof fun i _ => mem i)]
    refine distMeasureIdentity_3 (J := s.image fun α : Fin d => oneLeMulOfOneLeOfOneLe_2 p j α) ?_ (topInProof_2 _ (cone.spanInProof fun i _ => mem i))
      ((isClosedInProof _).1.spanInProof fun α hα => ((generalPositionSubmoduleZMod_2 α).renamingZIdentity (xiImpl α).2).mono
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((isClosedInProof _).1.box _ (((generalPositionSubmoduleZMod_2 a).renamingZIdentity (xiImpl a).2).mono Finset.subset_union_left) _
        (((generalPositionSubmoduleZMod_2 b).renamingZIdentity (xiImpl b).2).mono Finset.subset_union_right)) hx hy
    simp +contextual [iffInjectivePrime, s, Fin.ext_iff]
  · obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
    have all : L2Filtration.PairingsCancelOnSteps _ hyInProof_2 (negCoordinateFiltration W (coordIndices (p ^ (j + 1)) evenEmbedding d)) := (topInProof.sEqStep _).2 (by
      rw [← oneSmulDisjointEq, ← RadialMetricAction.IdealIndRenameBindData.matrixIdentity_15 (topEqZero _) (topInProof_4 powerSeriesCoeff_13.2).symm (topInProof_4 submoduleMatrix_218.2).symm, topInProof,
        matrixEqZero])
    have step : ∀ J ⊆ coordIndices (p ^ (j + 1)) evenEmbedding d, Disjoint I J →
        L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (j + 1) fun α : Fin d => submoduleZMod_6 p j α) hyInProof_2 (negCoordinateFiltration W (I ∪ J)) →
        L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (j + 1) fun α : Fin d => submoduleZMod_6 p j α) hyInProof_2 (negCoordinateFiltration W I) := fun J => by
      induction J using Finset.induction_on with
      | empty => simp
      | insert n J hn ih =>
        intro sub hd h
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (sub (Finset.mem_insert_self _ _))
        rw [Finset.disjoint_insert_right] at hd
        refine ih ((Finset.subset_insert _ _).trans sub) hd.2 ?_
        rw [(generalPositionSubmoduleZMod_2 (p := p) (j := j) l).unionIdentity (by simp [hn, hd.1]), ← spanRangeIdentity_2 (D := D) (generalPositionSubmoduleZMod_2 l).valuationIdentity_2]
        refine (evalIffSmul topInProof).box _ (hFlat D _ (fun _ => IsBoundedWeight.const 1) _ (generalPositionSubmoduleZMod_2 l).valuationIdentity_2
          fun i _ _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩) _ ?_
        rwa [Finset.union_assoc, Finset.union_comm J, ← Finset.insert_eq]
    exact step (_ \ I) Finset.sdiff_subset Finset.disjoint_sdiff (by rwa [Finset.union_sdiff_of_subset hI])

end ArithmeticProofFramework.ResidueGeometry.LevelLift
