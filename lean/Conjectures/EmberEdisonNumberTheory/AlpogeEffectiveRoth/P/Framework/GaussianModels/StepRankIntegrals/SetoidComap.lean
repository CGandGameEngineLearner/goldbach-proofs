module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ApproxDivLeDivRight
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.IoiIicInterIoi

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace ArithmeticProofFramework.ClassDefReducibilityWarnTheory
open PartitionPath ContinuousDifferentiableCondition
set_option warn.classDefReducibility false

section General
variable {N N' : Type} [CoordinateAlphabet N] [DecidableEq N] [CoordinateAlphabet N'] [DecidableEq N'] {I : Finset N}
  {J : Finset N'} {x : PartitionPath N} {A A' : SampleSpace N' → SampleSpace N}

def setoidComap (A : SampleSpace N' → SampleSpace N) (x : PartitionPath N) : PartitionPath N' := aevalEqRange fun t => Setoid.comap A (x t)

omit [DecidableEq N] [DecidableEq N'] in
theorem monotoneSetoid (A : SampleSpace N' → SampleSpace N) : Monotone (Setoid.comap A : SamplePartition N → SamplePartition N') :=
  fun _ _ h _ _ e => h e

omit [DecidableEq N] in
theorem setoidComap_3 (h : x.IsFiltrationOn I) (hA : coordinatePartition J ≤ Setoid.comap A (coordinatePartition I)) :
    (setoidComap A x).IsNonnegativeFiltration ∧ (setoidComap A x).IsFiltrationOn J := by
  refine negIteEqLeft ((monotoneSetoid A).comp h.mono) ?_ (fun t => ?_) (h.high.imp fun t ht => ?_)
    fun t ht => hA.trans (monotoneSetoid A (h.pos t ht))
  · have := h.finite.image (Setoid.comap A)
    rwa [← Set.range_comp] at this
  · obtain ⟨ε, hε, e⟩ := h.left t
    exact ⟨ε, hε, fun s hs => by rw [e s hs]⟩
  · rw [ht]; rfl

theorem restrictEqA (I : Finset N) (b : (n : I) → Fin (CoordinateAlphabet.size (n : N))) :
    (fun n : I => extendByZero I b n) = b := funext fun n => dite_eq_left n.2

theorem valuationBoundIff_4 {ω : SampleSpace N} {b : (n : I) → Fin (CoordinateAlphabet.size (n : N))} :
    coordinatePartition I ω (extendByZero I b) ↔ (fun n : I => ω n) = b := by
  rw [coordinatePartition, Setoid.ker_def, restrictEqA]

theorem valuationBoundGt (I : Finset N) (ω : SampleSpace N) : coordinatePartition I ω (extendByZero I fun n => ω n) :=
  valuationBoundIff_4.2 rfl

omit [DecidableEq N] in
theorem setoidEqQuotient_2 (J : Finset N') (A : SampleSpace N' → SampleSpace N) (Y : SamplePartition N) :
    partitionEntropy J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (extendByZero J a)) := by
  rw [sizeGtQuotient]
  exact leAntisymmUnfoldEq fun a b => Quotient.eq.trans (Quotient.eq (r := Setoid.comap A Y)).symm

omit [DecidableEq N] in
theorem setoidEqQuotient (J : Finset N') (A A' : SampleSpace N' → SampleSpace N) (Y : SamplePartition N) :
    partitionEntropy J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - partitionEntropy J (Setoid.comap A' Y) =
      negMulLogInProof_2 (fun a => Quotient.mk Y (A (extendByZero J a))) fun a => Quotient.mk Y (A' (extendByZero J a)) := by
  rw [negMulLogInProof_2, setoidEqQuotient_2 J A', sizeGtQuotient]
  congr 1
  refine leAntisymmUnfoldEq fun a b => ?_
  rw [Prod.mk.injEq, Quotient.eq, Quotient.eq, Quotient.eq]
  rfl

theorem sizeLeCompletionIdentity (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : SampleSpace N' → SampleSpace N) (Y : SamplePartition N), Y.IsSupportedOn I → sizeInProof_3 J (fun ω => ¬ coordinatePartition I (A ω) (A' ω)) ≤ δ →
      completionIdentity J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, h⟩ := existsContContinuous (Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : N))))
    (show 0 < (ε / 2) ^ 2 by positivity)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have mulMemOfReal : ∀ A A' : SampleSpace N' → SampleSpace N, sizeInProof_3 J (fun ω => ¬ coordinatePartition I (A ω) (A' ω)) ≤ δ →
      √(partitionEntropy J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - partitionEntropy J (Setoid.comap A' Y)) ≤ ε / 2 := by
    intro A A' hp
    rw [Real.sqrt_le_iff, setoidEqQuotient]
    refine ⟨by positivity, h _ _ (Finset.univ.image fun b => Quotient.mk Y (extendByZero I b)) Finset.card_image_le
      (fun a => Finset.mem_image.2 ⟨_, Finset.mem_univ _, (Quotient.sound (hY (valuationBoundGt I _))).symm⟩)
      ((measureRealMonoSubmoduleLe fun a ne e => ne (Quotient.sound (hY e))).trans hp)⟩
  have h₁ := mulMemOfReal A A' hp
  have h₂ := mulMemOfReal A' A ((measureRealMonoSubmoduleLe fun a ne e => ne ((coordinatePartition I).symm e)).trans hp)
  rw [inf_comm] at h₂
  rw [completionIdentity]
  linarith

theorem distBound_82 (m : GaussianSeedModel N') (h : x.IsFiltrationOn I) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : SampleSpace N' → SampleSpace N), coordinatePartition J ≤ Setoid.comap A (coordinatePartition I) → coordinatePartition J ≤ Setoid.comap A' (coordinatePartition I) →
      sizeInProof_3 J (fun ω => ¬ coordinatePartition I (A ω) (A' ω)) ≤ δ → dist (m.F (setoidComap A x)) (m.F (setoidComap A' x)) ≤ ε := by
  obtain ⟨T, hT⟩ := h.high
  have pos : 0 < max T 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, close⟩ := sizeLeCompletionIdentity (N' := N') I (div_pos hε pos)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  rw [← mul_div_cancel₀ ε pos.ne']
  refine distLeMul_28 m (setoidComap_3 h hA).1 (setoidComap_3 h hA').1 (setoidComap_3 h hA).2 (setoidComap_3 h hA').2
    pos.le (fun t ht => ?_) fun t ht => ?_
  · have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h.mono ((le_max_left _ _).trans ht.le)))
    rw [setoidComap, setoidComap, iteEqRightNotGeEq _ (pos.trans ht), iteEqRightNotGeEq _ (pos.trans ht), this]
    rfl
  · rw [setoidComap, setoidComap, iteEqRightNotGeEq _ ht, iteEqRightNotGeEq _ ht]
    exact close J A A' _ (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem setoidComapIdentity (A : SampleSpace N' → SampleSpace N) (g : Equiv.Perm (SampleSpace N')) (x : PartitionPath N) :
    (setoidComap A x).move g = setoidComap (A ∘ g.symm) x := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp only [PartitionPath.move, setoidComap, aevalEqRange, ht, ite_true]
    exact (ElimCondition.elimInr_8 g).map_bot
  · rw [PartitionPath.move, setoidComap, setoidComap, iteEqRightNotGeEq _ ht, iteEqRightNotGeEq _ ht]; rfl

theorem setoidComap_2 (J : Finset N') (A : SampleSpace N' → SampleSpace N) {Y : SamplePartition N} (hY : Y.IsSupportedOn I) :
    partitionEntropy J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : N)))) := by
  rw [setoidEqQuotient_2]
  refine (leAntisymmLe (Z := fun a (n : I) => A (extendByZero J a) n) fun a b e => Quotient.sound (hY e)).trans ?_
  exact logBound_3 _

theorem valuationBoundEqIoc (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) {x' : PartitionPath N} (hx' : x'.IsNonnegativeFiltration) (h' : x'.IsFiltrationOn I) {L : ℝ}
    (hL : ∀ t, 0 < t → partitionEntropy I (x t) ≤ L) :
    entropyProfilePairing I x x' = ∫ r in Set.Ioc 0 L, sSup (aevalEqZero_3 I x r) * sSup (aevalEqZero_3 I x' r) := by
  have off : ∀ L : ℝ, (∀ t, 0 < t → partitionEntropy I (x t) ≤ L) →
      ∫ r in Set.Ioi 0, sSup (aevalEqZero_3 I x r) * sSup (aevalEqZero_3 I x' r) =
        ∫ r in Set.Ioc 0 L, sSup (aevalEqZero_3 I x r) * sSup (aevalEqZero_3 I x' r) := fun L hL => by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun r hr => ?_
    have lt : L < r := not_le.1 fun le => hr.2 ⟨hr.1, le⟩
    have : aevalEqZero_3 I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => ((hL t ht.1).trans_lt lt).not_ge ht.2
    simp [this]
  rw [← off L hL, off _ fun t ht => quotientSoundLe I (h.pos t ht), entropyProfilePairing,
    intervalIntegral.integral_of_le (valueNonneg_43 _ _)]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by
    simp only [submoduleIdentity_20 hx h hr.1, submoduleIdentity_20 hx' h' hr.1]

theorem antitoneOnGtSSup (h : x.IsFiltrationOn I) : AntitoneOn (fun r => sSup (aevalEqZero_3 I x r)) (Set.Ioi 0) :=
  fun r hr _ _ le => Real.sSup_le
    (fun _ ht => le_csSup (bddAboveInProof h hr) ⟨ht.1, le.trans ht.2⟩) (sSupNonneg r)

theorem sSupLeT (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (aevalEqZero_3 I x r) ≤ T := Real.sSup_le (fun _ ht => tBound_6 h hT hr ht) h₀

theorem sizeIdentity_11 (A : SampleSpace N' → SampleSpace N) (hA' : coordinatePartition J ≤ Setoid.comap A' (coordinatePartition I)) :
    ∃ h, Renaming h J ∧ sizeInProof_3 J (fun ω => ¬ coordinatePartition I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (CoordinateAlphabet.size (n : N)), |degreeOfEqMinpoly (fun a => (fun n : I => A (extendByZero J a) n) = b) -
        degreeOfEqMinpoly fun a => (fun n : I => A' (extendByZero J a) n) = b| := by
  obtain ⟨e, he⟩ := sumIdentity_118 (fun a (n : I) => A (extendByZero J a) n) fun a (n : I) => A' (extendByZero J a) n
  obtain ⟨h, supportEqAlgebraMap, hh⟩ := moveIdentity_8 J e
  have key : ∀ a, ¬ coordinatePartition I (A (extendByZero J a)) (A' (h (extendByZero J a))) →
      (fun n : I => A' (extendByZero J (e a)) n) ≠ fun n : I => A (extendByZero J a) n := fun a ne eq => by
    have h₁ : coordinatePartition J (h (extendByZero J a)) (extendByZero J (e a)) :=
      valuationBoundIff_4.2 (funext fun n => by rw [hh, restrictEqA])
    have h₂ : coordinatePartition I (A' (extendByZero J (e a))) (A (extendByZero J a)) := eq
    exact ne ((coordinatePartition I).symm ((coordinatePartition I).trans (hA' h₁) h₂))
  exact ⟨h⁻¹, supportEqAlgebraMap.fderivIdentity, (measureRealMonoSubmoduleLe key).trans he⟩
end General

variable {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}

theorem pullEqApprox (k : ℕ) (x : PartitionPath MixedAlphabetIndex) : x.pull k = setoidComap (MixedAlphabetIndex.approx k) x := rfl

theorem pullSubmoduleCard (k : ℕ) (h : x.IsFiltrationOn I) : (x.pull k).IsNonnegativeFiltration ∧ (x.pull k).IsFiltrationOn (MixedAlphabetIndex.submoduleCard_2 k I) :=
  setoidComap_3 h (valuationBoundLeSetoid subset_rfl)

theorem tendstoApprox (I : Finset MixedAlphabetIndex) (b : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) :
    Tendsto (fun k => degreeOfEqMinpoly fun a => (fun n : I => MixedAlphabetIndex.approx k (extendByZero (MixedAlphabetIndex.submoduleCard_2 k I) a) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))))) :=
  (tendstoSize I (extendByZero I b)).congr fun _ => propextSubmoduleEq fun _ => valuationBoundIff_4

theorem tendstoApprox_2 {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} (hg : Renaming g I)
    (b : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) :
    Tendsto (fun k => degreeOfEqMinpoly fun a => (fun n : I => g.symm (MixedAlphabetIndex.approx k (extendByZero (MixedAlphabetIndex.submoduleCard_2 k I) a)) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))))) := by
  refine (tendstoSize I (g (extendByZero I b))).congr fun k => propextSubmoduleEq fun a => .trans ?_ valuationBoundIff_4
  exact ⟨fun e => by simpa using hg.fderivIdentity.2 _ _ e, fun e => by simpa using hg.2 _ _ e⟩

theorem tendstoGtSubmoduleCard_2 {Y : SamplePartition MixedAlphabetIndex} (hY : Y.IsSupportedOn I) :
    Tendsto (fun k => partitionEntropy (MixedAlphabetIndex.submoduleCard_2 k I) (Setoid.comap (MixedAlphabetIndex.approx k) Y)) atTop (𝓝 (partitionEntropy I Y)) := by
  rw [sizeGtQuotient I Y]
  refine (tendstoGtAtTop_18 _ (tendstoApprox I) fun b => Quotient.mk Y (extendByZero I b)).congr fun k => ?_
  rw [setoidEqQuotient_2]
  congr 1
  exact funext fun a => (Quotient.sound (hY (valuationBoundGt I _))).symm

theorem submoduleCardIdentity (h : x.IsFiltrationOn I) {r : ℝ} (hr : r ∉ partitionEntropy I '' Set.range x) :
    ∀ᶠ k in atTop, aevalEqZero_3 (MixedAlphabetIndex.submoduleCard_2 k I) (x.pull k) r = aevalEqZero_3 I x r := by
  have : ∀ Y ∈ Set.range x, ∀ᶠ k in atTop, SamplePartition.IsSupportedOn Y I →
      (r ≤ partitionEntropy (MixedAlphabetIndex.submoduleCard_2 k I) (Setoid.comap (MixedAlphabetIndex.approx k) Y) ↔ r ≤ partitionEntropy I Y) := fun Y hY => by
    by_cases on : SamplePartition.IsSupportedOn Y I
    · rcases lt_or_gt_of_ne (show r ≠ partitionEntropy I Y from fun e => hr ⟨Y, hY, e.symm⟩) with lt | gt
      · exact ((tendstoGtSubmoduleCard_2 on).eventually_const_lt lt).mono fun k hk _ => iff_of_true hk.le lt.le
      · exact ((tendstoGtSubmoduleCard_2 on).eventually_lt_const gt).mono fun k hk _ =>
          iff_of_false hk.not_ge gt.not_ge
    · exact .of_forall fun k hcovInProof => absurd hcovInProof on
  refine ((eventually_all_finite h.finite).2 this).mono fun k hk => Set.ext fun t => ?_
  refine and_congr_right fun ht => ?_
  rw [pullEqApprox, setoidComap, iteEqRightNotGeEq _ ht]
  exact hk _ ⟨t, rfl⟩ (h.pos t ht)

theorem coeffDistinct (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨t, ht⟩ := h.high
  obtain ⟨t', ht'⟩ := h'.high
  refine ⟨max 1 (max t t'), lt_max_of_lt_left one_pos, top_le_iff.1 (ht.ge.trans (h.mono ?_)),
    top_le_iff.1 (ht'.ge.trans (h'.mono ?_))⟩ <;> simp

theorem tendstoGtSubmoduleCard (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) :
    Tendsto (fun k => entropyProfilePairing (MixedAlphabetIndex.submoduleCard_2 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (entropyProfilePairing I x x')) := by
  set L := Real.log (Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))))
  obtain ⟨T, hT, top, top'⟩ := coeffDistinct h h'
  have bound : ∀ {y : PartitionPath MixedAlphabetIndex}, y.IsFiltrationOn I → y T = ⊤ → ∀ k r, 0 < r →
      |sSup (aevalEqZero_3 (MixedAlphabetIndex.submoduleCard_2 k I) (y.pull k) r)| ≤ T := fun hy e k r hr => by
    rw [abs_of_nonneg (sSupNonneg r)]
    exact sSupLeT (pullSubmoduleCard k hy).2.mono hT.le (by rw [pullEqApprox, setoidComap, iteEqRightNotGeEq _ hT, e]; rfl) hr
  have measurableGtENNReal : ∀ {y : PartitionPath MixedAlphabetIndex}, y.IsFiltrationOn I → ∀ k, AEStronglyMeasurable
      (fun r => sSup (aevalEqZero_3 (MixedAlphabetIndex.submoduleCard_2 k I) (y.pull k) r)) (volume.restrict (Set.Ioc 0 L)) := fun hy k =>
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((antitoneOnGtSSup (pullSubmoduleCard k hy).2).mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable
  rw [valuationBoundEqIoc (L := L) hx h hx' h' fun t ht => setoidComap_2 I id (h.pos t ht)]
  simp only [fun k => valuationBoundEqIoc (L := L) (pullSubmoduleCard k h).1 (pullSubmoduleCard k h).2 (pullSubmoduleCard k h').1
    (pullSubmoduleCard k h').2 fun t ht => by rw [pullEqApprox, setoidComap, iteEqRightNotGeEq _ ht]; exact setoidComap_2 _ _ (h.pos t ht)]
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T) (fun k => (measurableGtENNReal h k).mul (measurableGtENNReal h' k))
    (integrableOn_const (by simp)) (fun k => ?_) ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bound h top k r hr.1) (bound h' top' k r hr.1) (abs_nonneg _) hT.le
  · have null := ((h.finite.image (partitionEntropy I)).union (h'.finite.image (partitionEntropy I))).countable.ae_notMem
      (volume.restrict (Set.Ioc 0 L))
    refine null.mono fun r hr => tendsto_const_nhds.congr' ?_
    rw [Set.mem_union, not_or] at hr
    filter_upwards [submoduleCardIdentity h hr.1, submoduleCardIdentity h' hr.2] with k e e'
    rw [e, e']

theorem equivGtSize {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (SampleSpace BinaryIndex), (∀ k, Renaming (h k) (MixedAlphabetIndex.submoduleCard_2 k I)) ∧
      Tendsto (fun k => sizeInProof_3 (MixedAlphabetIndex.submoduleCard_2 k I) fun ω =>
        ¬ coordinatePartition I (g.symm (MixedAlphabetIndex.approx k ω)) (MixedAlphabetIndex.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h supportEqAlgebraMap le using fun k => sizeIdentity_11 (g.symm ∘ MixedAlphabetIndex.approx k)
    (valuationBoundLeSetoid (k := k) (I := I) subset_rfl)
  have lim := tendsto_finsetSum Finset.univ fun b _ =>
    ((tendstoApprox_2 hg b).sub (tendstoApprox I b)).abs
  rw [sub_self, abs_zero, Finset.sum_const_zero] at lim
  exact ⟨h, supportEqAlgebraMap, squeeze_zero (fun k => valueNonneg_6 _) le lim⟩

end ArithmeticProofFramework.ClassDefReducibilityWarnTheory
