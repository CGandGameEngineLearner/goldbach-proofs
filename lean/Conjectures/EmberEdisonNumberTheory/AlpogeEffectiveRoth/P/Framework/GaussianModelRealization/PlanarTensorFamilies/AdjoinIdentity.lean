module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.Target

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SizedPrimeCondition

variable {F F' : Flat} {I I' : Finset BinaryIndex} {r : CardMonoCondition (SubmoduleFinrankBoundCondition_2 I × SubmoduleFinrankBoundCondition_2 I') (SubmoduleFinrankBoundCondition_2 I × SubmoduleFinrankBoundCondition_2 I')}

abbrev DualNumberFilterCondition_2 (F F' : Flat) (I I' : Finset BinaryIndex) (r : CardMonoCondition (SubmoduleFinrankBoundCondition_2 I × SubmoduleFinrankBoundCondition_2 I') (SubmoduleFinrankBoundCondition_2 I × SubmoduleFinrankBoundCondition_2 I')) : Prop :=
  TagMatrixCondition_3 F (dualNumber_2 : Filter (ℕ × ValuationBoundUltrafilterCarrier)) 1 (fun c z => (cMFieldProperties_4 F' I c.1 z).mul (cMFieldProperties_4 F' I' c.2 z))
    (fun k z => (evalEqZero_3 F I k.1 z).mul (evalEqZero_3 F I' k.2 z)) r

theorem maxIdentityMaxSelfGt {S C C' : Type} {𝒰 : Filter S} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
    {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {u' : C' → ∀ σ, mvPolynomialMatrix (ℬ σ)} (h : TendstoIdealMembershipCondition 𝒰 u) (h' : TendstoIdealMembershipCondition 𝒰 u') :
    TendstoIdealMembershipCondition 𝒰 fun (c : C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [mvPolynomialMatrix.maxIdentity_4, max_self] using (h c.1).max (h' c.2)

theorem existsDualNumberOnePos_2 (hm : ExpMulCondition F F') (hF : F.IsPositivelyHomogeneous) (hF' : F'.IsPositivelyHomogeneous) (I I' : Finset BinaryIndex) :
    ∃ r, DualNumberFilterCondition_2 F F' I I' r ∧ r.LocSubmoduleCondition_2 := by
  refine existsDataAtToNNReal F dualNumber_2 one_pos _ _ (maxIdentityMaxSelfGt dualNumberFilter_4 dualNumberFilter_4)
    (maxIdentityMaxSelfGt dualNumberFilter dualNumberFilter) fun c k => ?_
  obtain ⟨B, hB⟩ := dualNumberLeB hm hF hF' c.1 k.1
  obtain ⟨B', hB'⟩ := dualNumberLeB hm hF hF' c.2 k.2
  refine ⟨B * B', ?_⟩
  filter_upwards [hB, hB'] with z hB hB'
  rw [mulIdentity_69]
  exact mul_le_mul hB hB' (kroneckerMapTraceEnd.valueNonneg_16 F 1 _) ((kroneckerMapTraceEnd.valueNonneg_16 F 1 _).trans hB)

theorem DualNumberFilterCondition_2.matrixGeneralLinearGroup (hm : ExpMulCondition F F') (h : DualNumberFilterCondition_2 F F' I I' r) : DualNumberFilterCondition_2 F' F I I' r.matrixGeneralLinearGroup := by
  have h' : TagMatrixCondition_3 F' (dualNumber_2 : Filter (ℕ × ValuationBoundUltrafilterCarrier)) 1 (fun k z => ((evalEqZero_3 F I k.1 z).mul (evalEqZero_3 F I' k.2 z)).matrixGeneralLinearGroup)
      (fun c z => ((cMFieldProperties_4 F' I c.1 z).mul (cMFieldProperties_4 F' I' c.2 z)).matrixGeneralLinearGroup) r.matrixGeneralLinearGroup := TagMatrixCondition_3.matrixGeneralLinearGroup hm @h
  simp only [eqvEq_2, eIdentityEq] at h'
  exact @h'

theorem DualNumberFilterCondition_2.extendCondAevalIff_2 (hF : F.IsPositivelyHomogeneous) (h : DualNumberFilterCondition_2 F F' I I' r) {x : PartitionPath BinaryIndex} (hx : TagCondition I x)
    (hσ : 0 < valuationBound_22 I x) (b : ℝ) (k : SubmoduleFinrankBoundCondition_2 I') : r.TagMatrixCondition_2 (inrExtendCond_2 I x b, k) (extendCond I PartitionPath.zero, k) := by
  rw [inrIdentity_7 hx hσ]
  exact TagMatrixCondition_3.extendCondAevalIff_2 F one_pos @h dualNumberFilter (Eventually.of_forall fun z => (extendCondAevalIff z).2) (inrNonpos hF _) k

theorem DualNumberFilterCondition_2.extendCondAevalIff_3 (hF : F.IsPositivelyHomogeneous) (h : DualNumberFilterCondition_2 F F' I I' r) {x : PartitionPath BinaryIndex} (hx : TagCondition I' x)
    (hσ : 0 < valuationBound_22 I' x) (b : ℝ) (k : SubmoduleFinrankBoundCondition_2 I) : r.TagMatrixCondition_2 (k, inrExtendCond_2 I' x b) (k, extendCond I' PartitionPath.zero) := by
  rw [inrIdentity_7 hx hσ]
  exact TagMatrixCondition_3.extendCondAevalIff_3 F one_pos @h dualNumberFilter (Eventually.of_forall fun z => (extendCondAevalIff z).2) (inrNonpos hF _) k

theorem pEqQ_36 {S : Type} {𝒰 : Filter S} [𝒰.NeBot] {P Q : S → ℝ} {p q : ℝ} (hP : Tendsto P 𝒰 (𝓝 p))
    (hQ : Tendsto Q 𝒰 (𝓝 q)) (h : ∀ η > (1 : ℝ), ∀ᶠ σ in 𝒰, P σ ≤ η * Q σ ∧ Q σ ≤ η * P σ) : p = q := by
  have key : ∀ {p q : ℝ}, (∀ η > (1 : ℝ), p ≤ η * q) → p ≤ q := fun {p q} hpq => by
    have hlim : Tendsto (fun η : ℝ => η * q) (𝓝[>] 1) (𝓝 (1 * q)) :=
      (tendsto_id.mul_const q).mono_left nhdsWithin_le_nhds
    rw [one_mul] at hlim
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hpq)
  exact le_antisymm
    (key fun η hη => le_of_tendsto_of_tendsto hP (hQ.const_mul η) ((h η hη).mono fun _ h => h.1))
    (key fun η hη => le_of_tendsto_of_tendsto hQ (hP.const_mul η) ((h η hη).mono fun _ h => h.2))

section cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)}
  {a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)}

def adjoinIdentity_11 (F : Flat) (I I' : Finset BinaryIndex) (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (adjoinIdentity 1 (fun k => (cMFieldProperties_2 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (cMFieldProperties_2 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1

def adjoinIdentity_13 (F : Flat) (I I' : Finset BinaryIndex) (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (adjoinIdentity 1 (fun k => ((cMFieldProperties_2 I j (b k).c.1).mul (cMFieldProperties_2 I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((cMFieldProperties_2 I j (a i).c.1).mul (cMFieldProperties_2 I' j (a i).c.2)).up (a i).h) m).ex F 1

variable (m : Matrix κ ι ℚ) (hb : ∀ k, TagCondition I (b k).c.1 ∧ TagCondition I' (b k).c.2)
  (ha : ∀ i, TagCondition I (a i).c.1 ∧ TagCondition I' (a i).c.2)
include hb ha

theorem tendstoGtTag_2 {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h₀ : TagMatrixCondition_4 F r₀) : Tendsto (adjoinIdentity_11 F I I' b a m) elimDistinct
    (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  have h := h₀ (I ∪ I') (Tag.map (fun p : PartitionPath BinaryIndex × PartitionPath BinaryIndex => p.1.add p.2) ∘ b)
    (Tag.map (fun p : PartitionPath BinaryIndex × PartitionPath BinaryIndex => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2
  exact h.congr fun _ => rfl

theorem DualNumberFilterCondition_2.tendstoGtAdjoinIdentity_2 (h : DualNumberFilterCondition_2 F F' I I' r) :
    Tendsto (fun z : ℕ × ValuationBoundUltrafilterCarrier => adjoinIdentity_13 F I I' b a m z.2.2.2) dualNumber_2
      (𝓝 (r.N (Tag.map (Prod.map (extendCond I) (extendCond I')) ∘ b) (Tag.map (Prod.map (extendCond I) (extendCond I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => leAntisymmEq one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, Prod.map, extendCondIdentity (hb k).1, extendCondIdentity (hb k).2, one_mul]
    exact eqvInProof_2 _
  · simp only [Function.comp, Tag.map, Prod.map, one_mul]
    exact eqvInProof_11 (eqvInProof_19 (extendCondEqv (ha i).1 z) (extendCondEqv (ha i).2 z)) _

theorem adjoinIdentityBound_12 (hd : Disjoint I I') {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    adjoinIdentity_11 F I I' b a m j ≤ η * adjoinIdentity_13 F I I' b a m j ∧ adjoinIdentity_13 F I I' b a m j ≤ η * adjoinIdentity_11 F I I' b a m j :=
  atTopInProof_2 F hd b a m hb ha hη

theorem DualNumberFilterCondition_2.tagIdentity_2 {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : DualNumberFilterCondition_2 F F' I I' r) (h₀ : TagMatrixCondition_4 F r₀)
    (hd : Disjoint I I') :
    r.N (Tag.map (Prod.map (extendCond I) (extendCond I')) ∘ b) (Tag.map (Prod.map (extendCond I) (extendCond I')) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m := by
  have hP := (tendstoGtTag_2 m hb ha h₀).comp tendstoGtDualNumber
  have hQ := DualNumberFilterCondition_2.tendstoGtAdjoinIdentity_2 m hb ha @h
  refine NNReal.coe_injective (pEqQ_36 hP hQ fun η hη => ?_).symm
  filter_upwards [tendstoGtDualNumber_2.eventually (adjoinIdentityBound_12 (F := F) m hb ha hd hη)] with z hz
  rwa [Function.comp_apply]

end cover

theorem dualNumberFilter_6 (I I' : Finset BinaryIndex) :
    ∀ᶠ z in (dualNumber_2 : Filter (ℕ × ValuationBoundUltrafilterCarrier)), Nonempty (UniformDyadicSample I z.2.2.2) ∧ Nonempty (UniformDyadicSample I' z.2.2.2) :=
  ((dualNumberFilter_2 I).mono fun _ => UniformDyadicSample.nonempty_of_isPushforward).and ((dualNumberFilter_2 I').mono fun _ => UniformDyadicSample.nonempty_of_isPushforward)

theorem IndepCondition.hFExistsFlat {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (S : IndepCondition F F' r₀) (hd : Disjoint I I') :
    Nonempty (MatrixTagMatrixData r₀ I I') := by
  obtain ⟨submoduleValuationSubring, hA, hsA⟩ := existsDualNumberOnePos S.mirror S.evalDistinct_2 S.mirrorInProof_2 I
  obtain ⟨arithmeticConstantTuple, hB, hsB⟩ := existsDualNumberOnePos S.mirror S.evalDistinct_2 S.mirrorInProof_2 I'
  obtain ⟨r, h, hs⟩ := existsDualNumberOnePos_2 S.mirror S.evalDistinct_2 S.mirrorInProof_2 I I'
  have h' : DualNumberFilterCondition_2 F' F I I' r.matrixGeneralLinearGroup := DualNumberFilterCondition_2.matrixGeneralLinearGroup S.mirror @h
  exact ⟨{
    A := S.valuationEqAlgebraMap @hA hsA
    B := S.valuationEqAlgebraMap @hB hsB
    r := r
    matrixInProof_95 := hs
    mul := TagMatrixCondition_3.mul F one_pos @hA @hB @h dualNumberFilter_4 dualNumberFilter dualNumberFilter_4 dualNumberFilter
      (dualNumberFilter_6 I I')
    agree := fun _ _ m hb ha => DualNumberFilterCondition_2.tagIdentity_2 m hb ha @h S.mirrorInProof hd
    aevalIff_25 := fun _ b u hx hσ => PreorderMatrixColTagData.TagMatrixCondition_2.tagTranspose (DualNumberFilterCondition_2.extendCondAevalIff_2 S.mirrorInProof_2 @h' hx hσ (-b) u)
    aevalIff_28 := fun _ b u hx hσ => PreorderMatrixColTagData.TagMatrixCondition_2.tagTranspose (DualNumberFilterCondition_2.extendCondAevalIff_3 S.mirrorInProof_2 @h' hx hσ (-b) u)
    extendCondAevalIff_2 := fun _ b τ hx hσ => DualNumberFilterCondition_2.extendCondAevalIff_2 S.evalDistinct_2 @h hx hσ b τ
    extendCondAevalIff_3 := fun _ b τ hx hσ => DualNumberFilterCondition_2.extendCondAevalIff_3 S.evalDistinct_2 @h hx hσ b τ }⟩

end ArithmeticProofFramework.FlatRealization.SizedPrimeCondition
