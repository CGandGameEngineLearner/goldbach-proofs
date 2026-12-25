module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.PrimeDigitModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.OrderDualCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
open RadialMetricAction
variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all : ℕ ↪ ℕ := Function.Embedding.refl ℕ
def supportEqAlgebraMap (g : eventuallyFixingGL p) : mixedRenamingGroup := stableGLToRenaming p all g
theorem locEqAll (g : eventuallyFixingGL p) (d : FpSpace p) : moveVar (supportEqAlgebraMap g) (linearForm p all d) = linearForm p all (g.1 d) :=
  matrixZModIdentity_2 all hp.out.two_le g d

theorem dMemSubmodule {d : FpSpace p} (h : IsSupportedBelow p i d) : d ∈ Submodule.span (ZMod p) (e p '' Set.Iio i) := by
  have : d ∈ Finsupp.supported (ZMod p) (ZMod p) (Set.Iio i) := fun l hl => Finset.mem_range.1 (h hl)
  rwa [Finsupp.supported_eq_span_single] at this
theorem zModSubmodule {g : eventuallyFixingGL p} (hg : stableGL.ActsBelow (R := ZMod p) g i) {d : FpSpace p} (h : IsSupportedBelow p i d) : IsSupportedBelow p i (g.1 d) := by
  have : Submodule.span (ZMod p) (e p '' Set.Iio i) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (Finset.range i)).comap g.1.toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hg.2 l hl)
  exact this (dMemSubmodule h)

structure SupportMonomialCondition (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m
theorem SupportMonomialCondition.nonempty_of_isPushforward (i : ℕ) (u u' : ℕ ↪ ℕ) : Nonempty (SupportMonomialCondition i u u') := by
  induction i with
  | zero => exact ⟨1, .of_forall fun _ => rfl, by simp⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨Equiv.swap (c.σ (u i)) (u' i) * c.σ, (c.fin.and (equivEqN (c.σ (u i)) (u' i))).mono fun n hn => ?_,
      fun m hm => ?_⟩
    · rw [Equiv.Perm.mul_apply, hn.1, hn.2]
    · rcases (Nat.lt_succ_iff.1 hm).eq_or_lt with rfl | hm
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hm.ne)
          (by rw [c.eq m hm]; simpa using hm.ne), c.eq m hm]
def SupportMonomialCondition.existsCastSubmatrix (c : SupportMonomialCondition i u u') (p : ℕ) [Fact p.Prime] : eventuallyFixingGL p := subgroupZMod_18 c.σ c.fin
theorem SupportMonomialCondition.subgroupZModZModEq (c : SupportMonomialCondition i u u') (n : ℕ) : (c.existsCastSubmatrix p).1 (e p n) = e p (c.σ n) := subgroupZMod_9 _ _ n
theorem SupportMonomialCondition.zModIdentity_102 (c : SupportMonomialCondition i u u') {d : FpSpace p} (h : IsSupportedBelow p i d) : (c.existsCastSubmatrix p).1 (zMod_14 u d) = zMod_14 u' d :=
  LinearMap.eqOn_span' (f := (c.existsCastSubmatrix p).1.toLinearMap ∘ₗ zMod_14 u) (g := zMod_14 u')
    (by rintro _ ⟨m, hm, rfl⟩; simp [c.subgroupZModZModEq, c.eq m hm]) (dMemSubmodule h)
theorem valueEqZero_430 {φ : FpDual p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n : ℕ} (hn : ∀ m < i, u m ≠ n) :
    finsuppLcomapDomain u φ (e p n) = 0 := by
  by_cases h' : n ∈ Set.range u
  · obtain ⟨m, rfl⟩ := h'
    rw [← zModIdentity_10, zModIdentity_18, h m (not_lt.1 fun hm => hn m hm rfl)]
  · exact valueEqZero_183 φ h'
theorem SupportMonomialCondition.surjectiveUsiEq (c : SupportMonomialCondition i u u') {φ : FpDual p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    toLinearMapOnePoint (c.existsCastSubmatrix p) (finsuppLcomapDomain u φ) = finsuppLcomapDomain u' φ := inlIdentityEqZero fun n => by
  obtain ⟨n, rfl⟩ := c.σ.surjective n
  have : toLinearMapOnePoint (c.existsCastSubmatrix p) (finsuppLcomapDomain u φ) (e p (c.σ n)) = finsuppLcomapDomain u φ (e p n) := by simp [← c.subgroupZModZModEq]
  rw [this]
  by_cases hn : ∃ m < i, u m = n
  · obtain ⟨m, hm, rfl⟩ := hn
    rw [c.eq m hm, ← zModIdentity_10, ← zModIdentity_10, zModIdentity_18, zModIdentity_18]
  · rw [valueEqZero_430 h (by simpa using hn), valueEqZero_430 h fun m hm e => hn ⟨m, hm, ?_⟩]
    exact c.σ.injective ((c.eq m hm).trans e)

omit hp in
theorem injectiveGt_2 : Function.Injective (coordIndex p) := fun _ _ e => congrArg Prod.snd e
theorem valuationBoundIffCoord (S : Finset ℕ) (ω ω' : MixedSampleSpace) :
    coordinatePartition (S.image (coordIndex p)) ω ω' ↔ ∀ l ∈ S, coordVar p l ω = coordVar p l ω' := by
  rw [ElimCondition.valuationBoundIff, Finset.forall_mem_image]
  refine forall₂_congr fun l _ => ?_
  have : Setoid.ker (coordVar p l) = coordinatePartition {coordIndex p l} := coordInProof hp.out.two_le l
  rw [← Setoid.ker_def, this, ElimCondition.valuationBoundIff]
  simp
theorem SupportMonomialCondition.valuationBoundIdentity (c : SupportMonomialCondition i u u') (S : Finset ℕ) :
    (coordinatePartition (S.image (coordIndex p))).move (supportEqAlgebraMap (c.existsCastSubmatrix p)).1 = coordinatePartition ((S.image c.σ).image (coordIndex p)) := by
  have coord : ∀ l ω, coordVar p l ((supportEqAlgebraMap (c.existsCastSubmatrix p)).1.symm ω) = coordVar p (c.σ l) ω := fun l ω => by
    have := congrFun (locEqAll (c.existsCastSubmatrix p) (e p l)) ω
    rwa [c.subgroupZModZModEq, e, e, finsuppEqCoord, finsuppEqCoord] at this
  ext ω ω'
  simp only [ElimCondition.elimInrIff, valuationBoundIffCoord, Finset.forall_mem_image, coord]
theorem SupportMonomialCondition.imageIdentity_2 (c : SupportMonomialCondition i u u') (S : Finset ℕ) :
    (outsidePartition (S.image (coordIndex p))).move (supportEqAlgebraMap (c.existsCastSubmatrix p)).1 = outsidePartition ((S.image c.σ).image (coordIndex p)) := by
  obtain ⟨n, hn, hS⟩ := ((stableGL.atTopSubgroup (R := ZMod p) (c.existsCastSubmatrix p)).and
    (tendsto_finset_range.eventually_ge_atTop S)).exists
  have supportEqAlgebraMap : Renaming (supportEqAlgebraMap (c.existsCastSubmatrix p)).1 ((Finset.range n).image (coordIndex p)) := renamingMatrixZMod all hp.out.two_le hn
  have keep : (Finset.range n).image c.σ = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun l hl => ?_)
      (Finset.card_image_of_injective _ c.σ.injective).ge
    have := hn.2 l (Finset.mem_range.1 hl)
    rw [← e, c.subgroupZModZModEq] at this
    exact this (by simp [e])
  have split : ∀ S ⊆ Finset.range n, outsidePartition (S.image (coordIndex p)) =
      coordinatePartition ((Finset.range n \ S).image (coordIndex p)) ⊓ outsidePartition ((Finset.range n).image (coordIndex p)) := fun S hS => by
    rw [← valuationBoundIdentity_20, ← Finset.image_sdiff _ _ injectiveGt_2, Finset.sdiff_sdiff_eq_self hS]
  rw [split S hS, split _ ((Finset.image_subset_image hS).trans keep.le), SamplePartition.moveIdentity_7, supportEqAlgebraMap.valuationBoundIdentity.2, c.valuationBoundIdentity,
    Finset.image_sdiff _ _ c.σ.injective, keep]
theorem SupportMonomialCondition.move (c : SupportMonomialCondition i u u') : (coordinatePartition (coordIndices p u i)).move (supportEqAlgebraMap (c.existsCastSubmatrix p)).1 = coordinatePartition (coordIndices p u' i) ∧
    (outsidePartition (coordIndices p u i)).move (supportEqAlgebraMap (c.existsCastSubmatrix p)).1 = outsidePartition (coordIndices p u' i) := by
  have evalDistinct : ∀ u : ℕ ↪ ℕ, coordIndices p u i = ((Finset.range i).image u).image (coordIndex p) := fun u => by
    rw [Finset.image_image]; rfl
  have : ((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 hm)
  rw [evalDistinct, evalDistinct, ← this]
  exact ⟨c.valuationBoundIdentity _, c.imageIdentity_2 _⟩
omit hp in
theorem disjointInProof (h : Disjoint (Set.range u) (Set.range u')) : Disjoint (coordIndices p u i) (coordIndices p u' i) := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', injectiveGt_2 e⟩

theorem linearIndependentUniqueIffLinear (ι : ℕ ↪ ℕ) {d : FpSpace p} (hd : d ≠ 0) : IsUniformLocal (linearForm p ι d) :=
  (signIdentityEquivFinGt ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd)).comp
    (uniqueApplySymmApply (Equiv.funUnique Unit _))
theorem dependsOnSubmoduleZMod_2 (ι : ℕ ↪ ℕ) (φ : FpDual p) : DependsOn (kerFormValues ι i φ) (coordIndices p ι i : Set MixedAlphabetIndex) :=
  fun _ _ h => funext fun d => dependsOnRangeImage ι d.2.1 h

theorem submoduleConditionIdentity_2 {K : Type} [Field K] {W : GaussianGeometry K} {Y : SamplePartition MixedAlphabetIndex} {I : Finset MixedAlphabetIndex} (h : Y.IsSupportedOn I) :
    W.F (.negativeStep Y I) = W.F (.F Y) ⊞₂ negCoordinateFiltration W I := by
  have on := PartitionPath.submoduleCondition_2 h
  have lift : (PartitionPath.negativeStep Y I).lift ((1 : ℝ≥0) : ℝ) I = .F Y := by
    funext t
    simp only [PartitionPath.lift, PartitionPath.restrict, PartitionPath.negativeStep, PartitionPath.F, NNReal.coe_one, tsub_le_iff_right, neg_add_cancel, zero_add]
    split_ifs
    · rw [bot_sup_eq]
      refine le_bot_iff.1 fun a b e => funext fun n => ?_
      by_cases hn : n ∈ I
      exacts [ElimCondition.valuationBoundIff.1 e.1 n hn, ElimCondition.iffElimCondition.1 e.2 n hn]
    · refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
      have isOpenMemTarget : coordinatePartition I a fun n => if n ∈ I then a n else b n := ElimCondition.valuationBoundIff.2 fun n hn => (ite_eq_left hn).symm
      exact (Y ⊓ outsidePartition I ⊔ coordinatePartition I).trans' (le_sup_right (a := Y ⊓ outsidePartition I) isOpenMemTarget) (le_sup_left (b := coordinatePartition I)
        ⟨Y.trans' (Y.symm' (h isOpenMemTarget)) e, ElimCondition.iffElimCondition.2 fun n hn => ite_eq_right hn⟩)
    · exact top_sup_eq _
  have comapBound := W.valuationBound_40 on (PartitionPath.aevalIff_6 (I := ∅)) (Finset.disjoint_empty_right I)
  rw [PartitionPath.aevalIffEqX, (W.valuationBound_30 I).sEqStep] at comapBound
  rw [← lift, W.lift 1 I _ on, one_smul, boxMidIdentityEq (W.F (.F _))]
  exact (IdealIndRenameBindData.equivEqZero (W.valuationBound_30 I) comapBound).symm

variable {W : ResidueGaussianGeometry p} (D : PrimeDigitModel W)
theorem allIdentity {d : FpSpace p} (hd : d ≠ 0) : (D.B all).F 1 d = entropyFiltration W (linearForm p all d) :=
  (D.link all 1 d (IsBoundedWeight.const 1) hd).trans (D.one _ (linearIndependentUniqueIffLinear all hd))
theorem allIdentity_3 (g : eventuallyFixingGL p) {d : FpSpace p} (hd : d ≠ 0) : supportEqAlgebraMap g • (D.B all).F 1 d = (D.B all).F 1 (g.1 d) := by
  rw [allIdentity D hd, allIdentity D (by simpa using hd), locIdentity _ (linearIndependentUniqueIffLinear all hd).1, locEqAll]
theorem allIdentity_2 (g : eventuallyFixingGL p) {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) :
    supportEqAlgebraMap g • (D.B all).H 1 φ = (D.B all).H 1 (toLinearMapOnePoint g φ) := by
  obtain ⟨n, ⟨hg, hg'⟩, h₁, h₂⟩ := (((stableGL.atTopSubgroup (R := ZMod p) g).and (stableGL.atTopSubgroup (R := ZMod p) g⁻¹)).and
    ((eventually_forall_ge_atTop.2 hφ.2).and (eventually_forall_ge_atTop.2 (hφ.toLinearMapOnePoint g).2))).exists
  have supportEqAlgebraMap : Renaming (supportEqAlgebraMap g).1 (coordIndices p all n) := renamingMatrixZMod all hp.out.two_le hg
  have neg : DisjointLeftFactTheory.supportEqAlgebraMap g • negCoordinateFiltration W (coordIndices p all n) = negCoordinateFiltration W (coordIndices p all n) :=
    (FamElimInrDepNilData.subIdentityBackEq (B := ⟨_, _⟩) (B' := .cardLeMul _) supportEqAlgebraMap.valuationBoundIdentity.2).trans (one_smul _ _)
  have val : ∀ ω d, moveVar (DisjointLeftFactTheory.supportEqAlgebraMap g) (kerFormValues all n φ) ω d = linearForm p all (g.1 d) ω := fun ω d =>
    congrFun (locEqAll g d) ω
  rw [D.H_one all φ n h₁ hφ.1, D.H_one all _ n h₂ (hφ.toLinearMapOnePoint g).1, isometrySmulLipschitzWithEq, neg, locIdentity _ ⟨_, dependsOnSubmoduleZMod_2 all φ⟩]
  refine congrArg (· ⊞₂ _) (leAntisymmSetoidBoundEq (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, zModSubmodule hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, zModSubmodule hg' d.2.1, d.2.2⟩
    rwa [val, val, LinearEquiv.apply_symm_apply] at this

structure FilterLocalRangeImageAllEventually (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  filterLocal : ∃ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn (coordIndices p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : SupportMonomialCondition i u u'), supportEqAlgebraMap (c.existsCastSubmatrix p) • y u = y u'
theorem FilterLocalRangeImageAllEventually.rangeImageIdentity_2 {y : (ℕ ↪ ℕ) → W.M.F} (h : FilterLocalRangeImageAllEventually i y) (u : ℕ ↪ ℕ) :
    ∃ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn (coordIndices p u i) ∧ W.F x = y u := by
  obtain ⟨x, on, hx⟩ := h.filterLocal
  obtain ⟨c⟩ := SupportMonomialCondition.nonempty_of_isPushforward i all u
  exact ⟨_, on.move c.move.1 c.move.2, by rw [← moveIdentity_2 _ ⟨_, on⟩, hx, h.carry]⟩

theorem allGt_2 {d : FpSpace p} (hd : d ≠ 0) : ∀ᶠ i in atTop, FilterLocalRangeImageAllEventually i fun u => (D.B all).F 1 (zMod_14 u d) := by
  filter_upwards [tendsto_finset_range.eventually_ge_atTop d.support] with i hi
  refine ⟨⟨_, PartitionPath.zeroLeOneMove (dependsOnIffElimInr.1 (dependsOnRangeImage all hi)), ?_⟩, fun u u' c => ?_⟩
  · rw [show zMod_14 all d = d from Finsupp.mapDomain_id, allIdentity D hd, entropyFiltration]
  · rw [allIdentity_3 D _ (zModNeZero_5 hd), c.zModIdentity_102 hi]
theorem allGt {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) : ∀ᶠ i in atTop, FilterLocalRangeImageAllEventually i fun u => (D.B all).H 1 (finsuppLcomapDomain u φ) := by
  filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with i hi
  refine ⟨⟨_, PartitionPath.submoduleCondition_2 (dependsOnIffElimInr.1 (dependsOnSubmoduleZMod_2 all φ)), ?_⟩, fun u u' c => ?_⟩
  · have : finsuppLcomapDomain all φ = φ := inlIdentityEqZero fun n => (congrArg _ (zModIdentity_10 all n).symm).trans (zModIdentity_18 all φ _)
    rw [this, D.H_one all φ i hi hφ.1, submoduleConditionIdentity_2 (dependsOnIffElimInr.1 (dependsOnSubmoduleZMod_2 all φ)), entropyFiltration]
  · rw [allIdentity_2 D _ (hφ.finsuppLcomapDomain u), c.surjectiveUsiEq hi]

end ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
