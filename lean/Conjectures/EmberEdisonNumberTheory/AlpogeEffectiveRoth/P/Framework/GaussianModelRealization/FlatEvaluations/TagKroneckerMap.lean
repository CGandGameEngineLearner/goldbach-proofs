module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.IdealMemAdjoin
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.SignIdentityWittVectorCondition

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory

variable {I I' J : Finset BinaryIndex} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset BinaryIndex) (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ)
    (j : ℕ) : ℝ :=
  (adjoinIdentity 1 (fun k => (cMFieldProperties_2 I j (b k).c).up (-(b k).h)) (fun i => (cMFieldProperties_2 I j (a i).c).up (a i).h) m).ex F 1

theorem elimDistinctLeAtTop : (elimDistinct : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem tagEq {A B : Type} (e : mvPolynomialMatrix A) (f : mvPolynomialMatrix B) (c : ℝ) : (e.mul f).up c = (e.up c).mul f := by
  simp only [mvPolynomialMatrix.mul, mvPolynomialMatrix.up]
  congr 1
  ring

private theorem uLeV_3 {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 (1 * v)) :=
    (tendsto_id.mul_const v).mono_left nhdsWithin_le_nhds
  rw [one_mul] at this
  exact ge_of_tendsto this (eventually_nhdsWithin_of_forall h)

private theorem tendstoGtAevalIff (I' : Finset BinaryIndex) {b : κ → Tag (PartitionPath BinaryIndex)} {a : ι → Tag (PartitionPath BinaryIndex)}
    {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) elimDistinct (𝓝 v)) :
    Tendsto (fun j => (adjoinIdentity 1 (fun k : κ × Unit => ((cMFieldProperties_2 I j (b k.1).c).mul (cMFieldProperties_2 I' j .zero)).up (-(b k.1).h))
      (fun i : ι × Unit => ((cMFieldProperties_2 I j (a i.1).c).mul (cMFieldProperties_2 I' j .zero)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) elimDistinct (𝓝 v) := by
  let R : ℕ → ℝ := fun j => ∑ k, (cMFieldProperties_2 I j (b k).c).idealMembership + ∑ i, (cMFieldProperties_2 I j (a i).c).idealMembership
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum univ fun k _ => tendstoGtAtTop_12 I (b k).c).add
      (tendsto_finsetSum univ fun i _ => tendstoGtAtTop_12 I (a i).c)
  have hupImpl := h.mul ((((hR.mono_left elimDistinctLeAtTop).const_mul 7).mul_const
    (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1).rexp
  simp only [mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one v] at hupImpl
  have key : ∀ᶠ j in (elimDistinct : Filter ℕ), max #I #I' ≤ j := (eventually_ge_atTop _).filter_mono elimDistinctLeAtTop
  have both : ∀ᶠ j in (elimDistinct : Filter ℕ), _ := key.mono fun j hj => by
    have := UniformDyadicSample.nonempty_of_isPushforward (max_le_iff.1 hj).1
    have := UniformDyadicSample.nonempty_of_isPushforward (max_le_iff.1 hj).2
    have hb : 0 ≤ ∑ k, (cMFieldProperties_2 I j (b k).c).idealMembership := sum_nonneg fun _ _ => mvPolynomialMatrix.valueNonneg_30 _
    have ha : 0 ≤ ∑ i, (cMFieldProperties_2 I j (a i).c).idealMembership := sum_nonneg fun _ _ => mvPolynomialMatrix.valueNonneg_30 _
    have hp : (mvPolynomialMatrix.subInProof_9 (UniformDyadicSample I' j)).idealMembership ≤ R j := (idealMembershipEqZero _).trans_le (add_nonneg hb ha)
    have H := adjoinIdentityMatrix F (s := 1) (R := R j) one_pos (fun k => (cMFieldProperties_2 I j (b k).c).up (-(b k).h))
      (fun i => (cMFieldProperties_2 I j (a i).c).up (a i).h) m (fun _ : Unit => mvPolynomialMatrix.subInProof_9 (UniformDyadicSample I' j))
      (fun _ : Unit => mvPolynomialMatrix.subInProof_9 _) 1 (add_nonneg hb ha)
      (fun k => (single_le_sum (f := fun k => (cMFieldProperties_2 I j (b k).c).idealMembership) (fun _ _ => mvPolynomialMatrix.valueNonneg_30 _)
        (mem_univ k)).trans (le_add_of_nonneg_right ha))
      (fun i => (single_le_sum (f := fun i => (cMFieldProperties_2 I j (a i).c).idealMembership) (fun _ _ => mvPolynomialMatrix.valueNonneg_30 _)
        (mem_univ i)).trans (le_add_of_nonneg_left hb)) (fun _ => hp) fun _ => hp
    simp only [adjoinIdentityIdentity, oneIdentity_13 F zero_le_one, mul_one] at H
    exact H
  simp only [tagEq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hupImpl (both.mono fun j hj => hj.1.trans ?_)
    (both.mono fun j hj => le_trans ?_ (hj.2.trans_eq (by simp only [val, Fintype.card_prod])))
  · exact kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixComapSubmodule (fun _ => (mvPolynomialMatrix.ZXCondition.reflImpl _).mul aevalIff_13.2)
      (fun _ => (mvPolynomialMatrix.ZXCondition.reflImpl _).mul aevalIff_13.2) _) one_pos
  · exact kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixComapSubmodule (fun _ => (mvPolynomialMatrix.ZXCondition.reflImpl _).mul aevalIff_13.1)
      (fun _ => (mvPolynomialMatrix.ZXCondition.reflImpl _).mul aevalIff_13.1) _) one_pos

private theorem vIdentity_42 (hd : Disjoint I I') {b : κ → Tag (PartitionPath BinaryIndex)} {a : ι → Tag (PartitionPath BinaryIndex)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, TagCondition I (b k).c) (ha : ∀ i, TagCondition I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) elimDistinct (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) elimDistinct (𝓝 v')) : v' = v := by
  have hQ := tendstoGtAevalIff I' h
  have cover := fun η (hη : 1 < η) => (atTopInProof_2 F hd (fun k : κ × Unit => ⟨((b k.1).c, .zero), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .zero), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
    (fun k => ⟨hb k.1, aevalIff_10 I'⟩) (fun i => ⟨ha i.1, aevalIff_10 I'⟩) hη).filter_mono elimDistinctLeAtTop
  simp only [(aevalIffEqX _).1] at cover
  exact le_antisymm
    (uLeV_3 fun η hη => le_of_tendsto_of_tendsto h' (hQ.const_mul η) ((cover η hη).mono fun _ H => H.1))
    (uLeV_3 fun η hη => le_of_tendsto_of_tendsto hQ (h'.const_mul η) ((cover η hη).mono fun _ H => H.2))

set_option warn.classDefReducibility false in
open Classical in
def aevalIff_42 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : PartitionPath BinaryIndex := if TagCondition I x then x else .zero

theorem aevalIff_41 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : TagCondition I (aevalIff_42 I x) := by
  unfold aevalIff_42
  split_ifs with h
  exacts [h, aevalIff_10 I]

theorem aevalIffEqX_3 {x : PartitionPath BinaryIndex} (h : TagCondition I x) : aevalIff_42 I x = x := by classical exact ite_eq_left h

structure FlatLimTagData (F : Flat) (I : Finset BinaryIndex) (r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ), Tendsto (val F I (Tag.map (aevalIff_42 I) ∘ b) (Tag.map (aevalIff_42 I) ∘ a) m) elimDistinct (𝓝 (r.N b a m))

theorem existsElimDistinctFilter_2 (F : Flat) (I : Finset BinaryIndex) : ∃ r, FlatLimTagData F I r ∧ r.LocSubmoduleCondition_2 := by
  have hs : TendstoIdealMembershipCondition (elimDistinct : Filter ℕ) fun c j => cMFieldProperties_2 I j (aevalIff_42 I c) := fun c =>
    (tendstoGtAtTop_12 I _).mono_left elimDistinctLeAtTop
  obtain ⟨r, hr, hr'⟩ := existsDataAtToNNReal F elimDistinct one_pos _ _ hs hs fun c k =>
    (atTopLeB F (aevalIff_41 I c) (aevalIff_41 I k) one_pos).imp fun _ h => h.filter_mono elimDistinctLeAtTop
  refine ⟨r, ⟨fun b a m => ?_⟩, hr'⟩
  have := hr b a m
  simp only [one_mul] at this
  exact this

omit [Fintype ι] in
private theorem tagEqA {a : ι → Tag (PartitionPath BinaryIndex)} (ha : ∀ i, TagCondition I (a i).c) : Tag.map (aevalIff_42 I) ∘ a = a :=
  funext fun i => Tag.ext (aevalIffEqX_3 (ha i)) rfl

theorem FlatLimTagData.tendstoGtAtTop_5 {r} (h : FlatLimTagData F I r) {b : κ → Tag (PartitionPath BinaryIndex)} {a : ι → Tag (PartitionPath BinaryIndex)}
    (hb : ∀ k, TagCondition I (b k).c) (ha : ∀ i, TagCondition I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) elimDistinct (𝓝 (r.N b a m)) := by
  have := h.lim b a m
  rwa [tagEqA hb, tagEqA ha] at this

theorem FlatLimTagData.tendstoElimDistinct {r} (h : FlatLimTagData F J r) (hJImpl : I ⊆ J) {b : κ → Tag (PartitionPath BinaryIndex)}
    {a : ι → Tag (PartitionPath BinaryIndex)} (hb : ∀ k, TagCondition I (b k).c) (ha : ∀ i, TagCondition I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) elimDistinct (𝓝 (r.N b a m)) := by
  obtain ⟨r', hr', -⟩ := existsElimDistinctFilter_2 F I
  obtain ⟨I', hd, rfl⟩ : ∃ I', Disjoint I I' ∧ I ∪ I' = J := ⟨J \ I, disjoint_sdiff, union_sdiff_of_subset hJImpl⟩
  have hm : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext k i
    simp
  have H := h.tendstoGtAtTop_5 (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => (hb k.1).mono hJImpl) (fun i => (ha i.1).mono hJImpl) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
  have H' : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ)) = r.N b a m :=
    hm ▸ r.reindexImpl b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← H', vIdentity_42 hd hb ha (hr'.tendstoGtAtTop_5 hb ha m) H]
  exact hr'.tendstoGtAtTop_5 hb ha m

private theorem aevalIffIdentity_15 (x : PartitionPath BinaryIndex) : ∃ I x', TagCondition I x' ∧ ∀ J, I ⊆ J → aevalIff_42 J x = x' := by
  by_cases h : ∃ I, TagCondition I x
  · obtain ⟨I, h⟩ := h
    exact ⟨I, x, h, fun J hJImpl => aevalIffEqX_3 (h.mono hJImpl)⟩
  · classical
    exact ⟨∅, .zero, aevalIff_10 _, fun J _ => ite_eq_right fun H => h ⟨J, H⟩⟩

private theorem atTopEqV {r : Finset BinaryIndex → CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : ∀ J, FlatLimTagData F J (r J))
    (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ) :
    ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose submoduleHb submoduleInProof_41 hb hb' using fun k => aevalIffIdentity_15 (b k).c
  choose Ia xa ha ha' using fun i => aevalIffIdentity_15 (a i).c
  let I := univ.biUnion submoduleHb ∪ univ.biUnion Ia
  have constantCoeffEqAdd : ∀ k, submoduleHb k ⊆ I := fun k => (subset_biUnion_of_mem submoduleHb (mem_univ k)).trans subset_union_left
  have mulBoundInProof : ∀ i, Ia i ⊆ I := fun i => (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (PartitionPath BinaryIndex) := fun k => ⟨submoduleInProof_41 k, (b k).h⟩
  let a' : ι → Tag (PartitionPath BinaryIndex) := fun i => ⟨xa i, (a i).h⟩
  have pb : ∀ k, TagCondition I (b' k).c := fun k => (hb k).mono (constantCoeffEqAdd k)
  have pa : ∀ i, TagCondition I (a' i).c := fun i => (ha i).mono (mulBoundInProof i)
  refine ⟨(r I).N b' a' m, (eventually_ge_atTop I).mono fun J hJImpl => NNReal.coe_injective ?_⟩
  have evalIdentity : Tag.map (aevalIff_42 J) ∘ b = b' := funext fun k => Tag.ext (hb' k J ((constantCoeffEqAdd k).trans hJImpl)) rfl
  have singleIdentity : Tag.map (aevalIff_42 J) ∘ a = a' := funext fun i => Tag.ext (ha' i J ((mulBoundInProof i).trans hJImpl)) rfl
  have h₁ := (h J).lim b a m
  rw [evalIdentity, singleIdentity] at h₁
  exact (tendsto_nhds_unique h₁ ((h J).tendstoGtAtTop_5 (fun k => (pb k).mono hJImpl) (fun i => (pa i).mono hJImpl) m)).trans
    (tendsto_nhds_unique ((h J).tendstoElimDistinct hJImpl pb pa m) ((h I).tendstoGtAtTop_5 pb pa m))

theorem existsUltrafilterOfLe (F : Flat) : ∃ r, TagMatrixCondition_4 F r ∧ r.LocSubmoduleCondition_2 := by
  choose r hr hs using existsElimDistinctFilter_2 F
  have h𝒰 := Ultrafilter.of_le (atTop : Filter (Finset BinaryIndex))
  obtain ⟨r', hr'⟩ := PreorderMatrixColTagData.existsTendstoFilter (Ultrafilter.of atTop) r fun b a => by
    obtain ⟨v, hvImpl⟩ := atTopEqV hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (hvImpl.filter_mono h𝒰).mono fun J hJImpl => (congrArg NNReal.toReal hJImpl).le⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
      (m : Matrix κ ι ℚ), ∀ᶠ J in atTop, r'.N b a m = (r J).N b a m := fun b a m => by
    obtain ⟨v, hvImpl⟩ := atTopEqV hr b a m
    rw [tendsto_nhds_unique (hr' b a m) (tendsto_const_nhds.congr' ((hvImpl.filter_mono h𝒰).mono fun _ h => h.symm))]
    exact hvImpl.mono fun _ h => h.symm
  refine ⟨r', fun I ι κ _ _ b a m hb ha => ?_, fun b a m c => ?_, fun b a m c => ?_⟩
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (eventually_ge_atTop I)).exists
    exact h₁ ▸ (hr J).tendstoElimDistinct h₂ hb ha m
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key b (Tag.up c ∘ a) m)).exists
    rw [h₁, h₂, (hs J).col]
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key (Tag.up c ∘ b) a m)).exists
    rw [h₁, h₂, (hs J).row]

theorem tagTranspose_3 {F F' : Flat} (hm : ExpMulCondition F F') {r} (h : TagMatrixCondition_4 F r) : TagMatrixCondition_4 F' r.matrixGeneralLinearGroup := by
  intro I ι κ _ _ b a m hb ha
  rw [PreorderMatrixColTagData.tagIdentity]
  refine (h I (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [transposeIdentity hm]
  simp only [Function.comp, Tag.existsCharZeroIsAlgClosed, neg_neg]
  exact le_antisymm
    (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixComapSubmodule (fun _ => eqvInProof_12.2.up le_rfl) (fun _ => eqvInProof_12.2.up le_rfl) _) one_pos)
    (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixComapSubmodule (fun _ => eqvInProof_12.1.up le_rfl) (fun _ => eqvInProof_12.1.up le_rfl) _) one_pos)

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
