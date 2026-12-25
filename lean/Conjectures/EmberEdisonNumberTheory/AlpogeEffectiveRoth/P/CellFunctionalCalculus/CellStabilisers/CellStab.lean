module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.UnivLeAdd
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellStabilisers.StabCell
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SummableGtStep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K] {M M' : FiniteMassSubmoduleSystem.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

structure MeasurableSetRangeCountableCellData {β : Type} (f : X → β) : Prop where
  measurableGtENNReal : ∀ k, MeasurableSet (f ⁻¹' {k})
  logLeFinrank : (Set.range f).Countable
namespace MeasurableSetRangeCountableCellData
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem measurableSetInProof_14 (hf : MeasurableSetRangeCountableCellData f) (T : Set β) : MeasurableSet (f ⁻¹' T) :=
  IUnionIicEqIioOfLtOfTendstoSumTheory.measurableSetInProof_9 hf.measurableGtENNReal hf.logLeFinrank T
theorem const (k : β) : MeasurableSetRangeCountableCellData fun _ : X => k :=
  ⟨fun j => MeasurableSet.const (k ∈ ({j} : Set β)), (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : MeasurableSetRangeCountableCellData f) {h : Y → X} (hh : Measurable h) : MeasurableSetRangeCountableCellData (f ∘ h) :=
  ⟨fun k => hh (hf.measurableGtENNReal k), hf.logLeFinrank.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : MeasurableSetRangeCountableCellData f) (φ : β → γ) : MeasurableSetRangeCountableCellData fun x => φ (f x) :=
  ⟨fun k => hf.measurableSetInProof_14 (φ ⁻¹' {k}), (hf.logLeFinrank.image φ).mono (Set.range_comp φ f).le⟩
private theorem evalEqZero (hf : MeasurableSetRangeCountableCellData f) (hg : MeasurableSetRangeCountableCellData g) : MeasurableSetRangeCountableCellData fun x => (f x, g x) :=
  ⟨fun k => (Set.mk_preimage_prod f g ▸ (hf.measurableGtENNReal k.1).inter (hg.measurableGtENNReal k.2) :
      MeasurableSet ((fun x => (f x, g x)) ⁻¹' {k.1} ×ˢ {k.2})).congr (by rw [Set.singleton_prod_singleton]),
    (hf.logLeFinrank.prod hg.logLeFinrank).mono (Set.range_subset_iff.2 fun x =>
      Set.mk_mem_prod (Set.mem_range_self x) (Set.mem_range_self x))⟩
theorem map₂ (hf : MeasurableSetRangeCountableCellData f) (hg : MeasurableSetRangeCountableCellData g) (φ : β → γ → δ) : MeasurableSetRangeCountableCellData fun x => φ (f x) (g x) :=
  (hf.evalEqZero hg).map fun k => φ k.1 k.2
theorem coeffFinsupp {h : X → ℤ} (hh : Measurable h) : MeasurableSetRangeCountableCellData h :=
  ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem indicatorInProof {E : Set X} (hE : MeasurableSet E) : MeasurableSetRangeCountableCellData (E.indicator (1 : X → K)) := by
  classical
  have prop : MeasurableSetRangeCountableCellData fun x => x ∈ E :=
    ⟨fun k => measurable_mem.2 hE (measurableSet_singleton k), Set.to_countable _⟩
  exact prop.map fun q => if q then (1 : K) else 0
end MeasurableSetRangeCountableCellData

section Cell
variable (C : MeasurableSpaceMeasureFinCellData X (M.Sub Unit))
private theorem existsSpanUniv {e : Set X → mvPolynomialMatrix M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → integrableGtNorm (e E) = C.cell E) {f : X → K} (hf : MeasurableSetRangeCountableCellData f) :
    ∃ u : mvPolynomialMatrix M, ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E := by
  obtain ⟨u, hu⟩ := FiniteMassSubmoduleSystem.tendstoGtAtTop_16 (fun k => k • e (f ⁻¹' {k}))
    ((IUnionIicEqIioOfLtOfTendstoSumTheory.summableGtReal C.ν hf.measurableGtENNReal).of_nonneg_of_le (fun _ => FiniteMassSubmoduleSystem.valueNonneg_36 _) fun k =>
      (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe ((SubmoduleSystem.Sub.smulMemLe k _ ⊤).trans (image _ (hf.measurableGtENNReal k)).le)).trans
        (C.hCellEqReal _ (hf.measurableGtENNReal k)).le)
  refine ⟨u, fun k E hE h => (sub_eq_zero.1 (fEqZero_3 hu
    ((eventually_ge_atTop {k}).mono fun s hk => ?_))).symm⟩
  have empty : e ∅ = 0 := botIff.1 ((image _ .empty).trans C.cellEqBot)
  have sum : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (Finset.singleton_subset_iff.1 hk) fun j _ hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.measurableGtENNReal k) hE, Set.inter_eq_right.2 (show E ⊆ f ⁻¹' {k} from h)]
    have emptyCell : f ⁻¹' ({j} : Set K) ∩ E = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have hfj : f x = j := hx.1
      exact hj (hfj.symm.trans (h x hx.2))
    rw [smul_mul_assoc, ← inter _ _ (hf.measurableGtENNReal j) hE, emptyCell, empty,
      _root_.smul_zero]
  rw [← sum, ← sub_mul]
  exact (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).1
theorem valueEqZero_317 : ∃ F : (X → K) → mvPolynomialMatrix M, F 1 = 1 ∧
    (∀ f g, MeasurableSetRangeCountableCellData f → MeasurableSetRangeCountableCellData g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, MeasurableSetRangeCountableCellData f → F (a • f) = a • F f) ∧
    (∀ f, MeasurableSetRangeCountableCellData f → integrableGtNorm (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ MeasurableSetRangeCountableCellData f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := FiniteMassSubmoduleSystem.submoduleSystemLeS C
  choose u hu using fun f (hf : MeasurableSetRangeCountableCellData f) => existsSpanUniv C inter image hf
  let F : (X → K) → mvPolynomialMatrix M := fun f => if hf : MeasurableSetRangeCountableCellData f then u f hf else 0
  have spec : ∀ {f}, MeasurableSetRangeCountableCellData f → ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → F f * e E = k • e E :=
    fun {f} hf => by simpa only [F, dite_eq_left hf] using hu f hf
  have top : ∀ {β : Type} {q : X → β}, MeasurableSetRangeCountableCellData q → ⨆ k, integrableGtNorm (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.measurableGtENNReal k)).trans (IUnionIicEqIioOfLtOfTendstoSumTheory.cellEqTop C hq.measurableGtENNReal hq.logLeFinrank)
  refine ⟨F, ?_, fun f g hf hg => ?_, fun a f hf => IUnionIicEqIioOfLtOfTendstoSumTheory.uEqV_3 (top hf) fun k => ?_, fun f hf => ?_,
    fun f hf => dite_eq_right hf⟩
  · simpa [univ] using spec (f := 1) (.const 1) 1 _ .univ fun _ _ => rfl
  · have measurableGtENNReal := (hf.evalEqZero hg).measurableGtENNReal
    have fst := fun k => spec hf k.1 _ (measurableGtENNReal k) fun _ hx => congrArg Prod.fst hx
    have snd := fun k => spec hg k.2 _ (measurableGtENNReal k) fun _ hx => congrArg Prod.snd hx
    refine ⟨IUnionIicEqIioOfLtOfTendstoSumTheory.uEqV_3 (top (hf.evalEqZero hg)) fun k => ?_, IUnionIicEqIioOfLtOfTendstoSumTheory.uEqV_3 (top (hf.evalEqZero hg)) fun k => ?_⟩
    · rw [mul_assoc, snd, mul_smul_comm, fst, smul_smul, mul_comm k.2]
      exact spec (hf.map₂ hg (· * ·)) _ _ (measurableGtENNReal k) fun _ hx => congrArg (fun k : K × K => k.1 * k.2) hx
    · rw [add_mul, fst, snd, ← add_smul]
      exact spec (hf.map₂ hg (· + ·)) _ _ (measurableGtENNReal k) fun _ hx => congrArg (fun k : K × K => k.1 + k.2) hx
  · rw [smul_mul_assoc, spec hf k _ (hf.measurableGtENNReal k) fun _ hx => hx, smul_smul]
    exact spec (hf.map (a * ·)) _ _ (hf.measurableGtENNReal k) fun _ hx => congrArg (a * ·) hx
  · have cells := IUnionIicEqIioOfLtOfTendstoSumTheory.cellIdentity_4 C hf.measurableGtENNReal hf.logLeFinrank {0}ᶜ
    rw [integrableGtNorm, ← top hf, FiniteMassSubmoduleSystem.subIdentity_11]
    refine (iSup_congr fun k => ?_).trans cells.symm
    rw [← mulIdentity_48, spec hf k _ (hf.measurableGtENNReal k) fun _ hx => hx]
    by_cases hk : k = 0
    · simp [hk, botIff]
    · rw [IUnionIicEqIioOfLtOfTendstoSumTheory.leAntisymmSubmoduleSystemEq hk, iSup_pos (Set.mem_compl_singleton_iff.2 hk), integrableGtNorm, image _ (hf.measurableGtENNReal k)]
def addIdentity_57 (f : X → K) : mvPolynomialMatrix M := (valueEqZero_317 C).choose f
variable {C} {f g : X → K}
theorem addIdentityEqOne : addIdentity_57 C 1 = 1 := (valueEqZero_317 C).choose_spec.1
theorem addIdentityIdentity (hf : MeasurableSetRangeCountableCellData f) (hg : MeasurableSetRangeCountableCellData g) : addIdentity_57 C (f * g) = addIdentity_57 C f * addIdentity_57 C g :=
  ((valueEqZero_317 C).choose_spec.2.1 f g hf hg).1
theorem addIdentity_89 (hf : MeasurableSetRangeCountableCellData f) (hg : MeasurableSetRangeCountableCellData g) : addIdentity_57 C (f + g) = addIdentity_57 C f + addIdentity_57 C g :=
  ((valueEqZero_317 C).choose_spec.2.1 f g hf hg).2
theorem cellEq (a : K) (hf : MeasurableSetRangeCountableCellData f) : addIdentity_57 C (a • f) = a • addIdentity_57 C f := (valueEqZero_317 C).choose_spec.2.2.1 a f hf
theorem cellIdentity_8 (hf : MeasurableSetRangeCountableCellData f) : integrableGtNorm (addIdentity_57 C f) = C.cell {x | f x ≠ 0} := (valueEqZero_317 C).choose_spec.2.2.2.1 f hf
private theorem valueEqZero_616 (hf : ¬ MeasurableSetRangeCountableCellData f) : addIdentity_57 C f = 0 := (valueEqZero_317 C).choose_spec.2.2.2.2 f hf
theorem subEqReal (hf : MeasurableSetRangeCountableCellData f) (hg : MeasurableSetRangeCountableCellData g) : FiniteMassSubmoduleSystem.finrankLeMinpoly (addIdentity_57 C f - addIdentity_57 C g) = C.ν.real {x | f x ≠ g x} := by
  have simp : MeasurableSetRangeCountableCellData (f - g) := hf.map₂ hg (· - ·)
  have sub : addIdentity_57 C f - addIdentity_57 C g = addIdentity_57 C (f - g) := by rw [sub_eq_iff_eq_add, ← addIdentity_89 simp hg, sub_add_cancel]
  rw [sub, ← stabEq, cellIdentity_8 simp, ← FiniteMassSubmoduleSystem.subCardEq, C.hCellEqReal {x | (f - g) x ≠ 0} (simp.measurableSetInProof_14 {0}ᶜ)]
  exact congrArg _ (Set.ext fun x => sub_ne_zero)

section cellInProof_8
variable {E E' : Set X}
private theorem indicatorIdentity_18 (hE : MeasurableSet E) (hEImpl : MeasurableSet E') :
    addIdentity_57 C (E.indicator (1 : X → K)) * addIdentity_57 C (E'.indicator 1) = addIdentity_57 C ((E ∩ E').indicator 1) := by
  rw [← addIdentityIdentity (.indicatorInProof hE) (.indicatorInProof hEImpl), Set.inter_indicator_one]
private theorem indicatorIdentity_26 (hE : MeasurableSet E) :
    addIdentity_57 C (E.indicator (1 : X → K)) * addIdentity_57 C (E.indicator 1) = addIdentity_57 C (E.indicator 1) := by
  rw [indicatorIdentity_18 hE hE, Set.inter_self]
private theorem indicatorIdentity_21 (hE : MeasurableSet E) :
    1 - addIdentity_57 C (E.indicator (1 : X → K)) = addIdentity_57 C (Eᶜ.indicator 1) := by
  rw [sub_eq_iff_eq_add, ← addIdentity_89 (.indicatorInProof hE.compl) (.indicatorInProof hE), Set.indicator_compl_add_self, addIdentityEqOne]
private theorem cellIdentity_11 (hE : MeasurableSet E) : integrableGtNorm (addIdentity_57 C (E.indicator (1 : X → K))) = C.cell E := by
  rw [cellIdentity_8 (.indicatorInProof hE)]
  exact congrArg _ (Set.support_indicator.trans (by rw [Function.support_one, Set.inter_univ]))
private theorem indicatorIdentity_23 (hf : MeasurableSetRangeCountableCellData f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    addIdentity_57 C f * addIdentity_57 C (E.indicator 1) = k • addIdentity_57 C (E.indicator 1) := by
  rw [← addIdentityIdentity hf (.indicatorInProof hE), ← cellEq k (.indicatorInProof hE)]
  refine congrArg _ (funext fun x => ?_)
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem uEqV_11 {β : Type} {q : X → β} (hq : MeasurableSetRangeCountableCellData q) {u v : mvPolynomialMatrix M}
    (h : ∀ k, u * addIdentity_57 C ((q ⁻¹' {k}).indicator 1) = v * addIdentity_57 C ((q ⁻¹' {k}).indicator 1)) : u = v :=
  IUnionIicEqIioOfLtOfTendstoSumTheory.uEqV_3 ((iSup_congr fun k => cellIdentity_11 (hq.measurableGtENNReal k)).trans (IUnionIicEqIioOfLtOfTendstoSumTheory.cellEqTop C hq.measurableGtENNReal hq.logLeFinrank)) h
end cellInProof_8

private theorem tendstoGtIndicator (hf : MeasurableSetRangeCountableCellData f) : Tendsto (fun s : Finset K =>
    FiniteMassSubmoduleSystem.finrankLeMinpoly (addIdentity_57 C f - ∑ k ∈ s, k • addIdentity_57 C ((f ⁻¹' {k}).indicator 1))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => FiniteMassSubmoduleSystem.valueNonneg_36 _) (fun s => ?_) (IUnionIicEqIioOfLtOfTendstoSumTheory.tendstoGtCell C hf.measurableGtENNReal hf.logLeFinrank)
  have measurableGtENNReal := (hf.measurableSetInProof_14 (s : Set K)).compl
  have sumMemSubmodule_2 : addIdentity_57 C f - ∑ k ∈ s, k • addIdentity_57 C ((f ⁻¹' {k}).indicator 1) =
      addIdentity_57 C f * addIdentity_57 C ((f ⁻¹' (s : Set K))ᶜ.indicator 1) := uEqV_11 hf fun j => by
    have zero : addIdentity_57 C ((∅ : Set X).indicator (1 : X → K)) = 0 := botIff.1 ((cellIdentity_11 .empty).trans C.cellEqBot)
    have supportIdentity : ∀ k ≠ j, k • addIdentity_57 C ((f ⁻¹' {k}).indicator 1) * addIdentity_57 C ((f ⁻¹' {j}).indicator 1) = 0 := fun k hk => by
      rw [smul_mul_assoc, indicatorIdentity_18 (hf.measurableGtENNReal k) (hf.measurableGtENNReal j), ← Set.preimage_inter,
        (Set.disjoint_singleton.2 hk).inter_eq, Set.preimage_empty, zero, _root_.smul_zero]
    rw [sub_mul, Finset.sum_mul, mul_assoc, indicatorIdentity_18 measurableGtENNReal (hf.measurableGtENNReal j), ← Set.preimage_compl, ← Set.preimage_inter]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single_of_mem j hj fun k _ => supportIdentity k, smul_mul_assoc, indicatorIdentity_26 (hf.measurableGtENNReal j),
        indicatorIdentity_23 hf (hf.measurableGtENNReal j) fun _ hx => hx, sub_self, Set.inter_singleton_of_notMem (not_not.2 hj),
        Set.preimage_empty, zero, mul_zero]
    · rw [Finset.sum_eq_zero fun k hk => supportIdentity k (ne_of_mem_of_not_mem hk hj), sub_zero,
        Set.inter_singleton_of_mem hj]
  rw [sumMemSubmodule_2, ← cellIdentity_11 (K := K) measurableGtENNReal]
  exact (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).2
private theorem tBound_11 (hf : MeasurableSetRangeCountableCellData f) {S T : M.Sub Unit}
    (h : ∀ k, S.subInProof_3 (addIdentity_57 C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.subInProof_3 (addIdentity_57 C f) ≤ T :=
  IUnionIicEqIioOfLtOfTendstoSumTheory.tBound_5 (tendstoGtIndicator hf) fun _ =>
    SubmoduleSystem.Sub.sumLeB fun k _ => (SubmoduleSystem.Sub.smulMemLe k _ S).trans (h k)
private theorem iffMeasurableSetStab {S : M.Sub Unit} :
    C.MeasurableSetCellCondition S ↔ ∀ E, MeasurableSet E → Stab (addIdentity_57 C (E.indicator 1)) S :=
  forall₂_congr fun E hE => by
    rw [← cellIdentity_11 (K := K) hE, ← cellIdentity_11 (K := K) hE.compl, ← indicatorIdentity_21 hE]
    exact (SubmoduleSystem.subIff_10 (indicatorIdentity_26 hE) S).symm
theorem stabInProof_11 {S : M.Sub Unit} (hS : C.MeasurableSetCellCondition S) (f : X → K) : Stab (addIdentity_57 C f) S := by
  by_cases hf : MeasurableSetRangeCountableCellData f
  · exact tBound_11 hf fun k => iffMeasurableSetStab.1 hS _ (hf.measurableGtENNReal k)
  · exact valueEqZero_616 (C := C) hf ▸ Stab.aevalIff S
theorem measurableSetStab {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stab (addIdentity_57 C (E.indicator 1)) S) : C.MeasurableSetCellCondition S :=
  iffMeasurableSetStab.2 h
private theorem commuteInProof_33 {φ : mvPolynomialMatrix M} (h : ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f : X → K) :
    Commute (addIdentity_57 C f) φ := by
  by_cases hf : MeasurableSetRangeCountableCellData f
  · refine uEqV_11 (C := C) hf fun k => ?_
    have comm : Commute (addIdentity_57 C ((f ⁻¹' {k}).indicator 1)) φ := IUnionIicEqIioOfLtOfTendstoSumTheory.commuteInProof_8 (indicatorIdentity_26 (hf.measurableGtENNReal k))
      (by rw [cellIdentity_11 (hf.measurableGtENNReal k)]; exact h _ (hf.measurableGtENNReal k))
      (by rw [indicatorIdentity_21 (hf.measurableGtENNReal k), cellIdentity_11 (hf.measurableGtENNReal k).compl]; exact h _ (hf.measurableGtENNReal k).compl)
    have const := indicatorIdentity_23 (C := C) hf (hf.measurableGtENNReal k) fun _ hx => hx
    rw [mul_assoc, ← comm.eq, ← mul_assoc, const, mul_assoc, const, smul_mul_assoc, mul_smul_comm, comm.eq]
  · exact valueEqZero_616 (C := C) hf ▸ Commute.zero_left _
private theorem idemMeasurableSetEq (ψ : mvPolynomialMatrix M →ₐ[K] mvPolynomialMatrix M') {C' : MeasurableSpaceMeasureFinCellData Y (M'.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → integrableGtNorm (ψ (addIdentity_57 C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf : MeasurableSetRangeCountableCellData f) :
    ψ (addIdentity_57 C f) = addIdentity_57 C' (f ∘ h) := by
  have idem : ∀ E, MeasurableSet E → ψ (addIdentity_57 C (E.indicator 1)) = addIdentity_57 C' ((h ⁻¹' E).indicator 1) := fun E hE =>
    SubmoduleSystem.eIdentity_7 (by rw [← map_mul, indicatorIdentity_26 hE]) (indicatorIdentity_26 (hh hE)) ((cell E hE).trans (cellIdentity_11 (hh hE)).symm)
      (by
        rw [← map_one ψ, ← map_sub, indicatorIdentity_21 hE, map_one, indicatorIdentity_21 (hh hE)]
        exact (cell _ hE.compl).trans (cellIdentity_11 (hh hE).compl).symm)
  refine uEqV_11 (C := C') (hf.comp hh) fun k => ?_
  rw [indicatorIdentity_23 (hf.comp hh) ((hf.comp hh).measurableGtENNReal k) fun _ hx => hx, Set.preimage_comp, ← idem _ (hf.measurableGtENNReal k),
    ← map_mul, indicatorIdentity_23 hf (hf.measurableGtENNReal k) fun _ hx => hx, _root_.map_smul]
private theorem algHomCellIdentityEq {C' : MeasurableSpaceMeasureFinCellData Y (M.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → C.cell E = C'.cell (h ⁻¹' E)) (hf : MeasurableSetRangeCountableCellData f) : addIdentity_57 C f = addIdentity_57 C' (f ∘ h) :=
  idemMeasurableSetEq (AlgHom.id K _) hh (fun E hE => (cellIdentity_11 hE).trans (cell E hE)) hf
theorem measurableSpaceGenerateFrom {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (measurableGtENNReal : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.F} {c : ℝ}
    (h : ∀ E ∈ 𝒜, LocSubmoduleCondition_2 (addIdentity_57 C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : LocSubmoduleCondition_2 (addIdentity_57 C f) x y c := by
  have le : MeasurableSpace.generateFrom 𝒜 ≤ ‹MeasurableSpace X› := MeasurableSpace.generateFrom_le measurableGtENNReal
  refine fun a => tBound_11 ⟨fun k => le _ (hf' k), hf⟩ fun k => ?_
  obtain ⟨ε, lim, pos⟩ : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, 0 < ε n :=
    ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat, fun _ => Nat.one_div_pos_of_nat⟩
  choose A mem small using fun n => exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (mα := .generateFrom 𝒜) (μ := C.ν.trim le) ring
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2 univ, by simp⟩ rfl (hf' k)
    (ENNReal.ofReal_pos.2 (pos n))
  refine IUnionIicEqIioOfLtOfTendstoSumTheory.tBound_5 (squeeze_zero (fun _ => FiniteMassSubmoduleSystem.valueNonneg_36 _) (fun n => ?_) lim) fun n => h _ (mem n) a
  rw [subEqReal (.indicatorInProof (le _ (hf' k))) (.indicatorInProof (measurableGtENNReal _ (mem n)))]
  refine ENNReal.toReal_le_of_le_ofReal (pos n).le
    (((measure_mono fun x hx => ?_).trans (le_trim le)).trans (small n).le)
  by_cases h₁ : x ∈ f ⁻¹' {k} <;> by_cases h₂ : x ∈ A n <;> simp_all [Set.mem_symmDiff]
end Cell

@[ext] structure MatrixZModCondition (M : FiniteMassSubmoduleSystem.{0} K) where
  up : M.F
  totalDegreeIffEval : M.F
  topInProof : L2Filtration.IsOpposite up totalDegreeIffEval

namespace MatrixZModCondition
variable (n m : MatrixZModCondition M)
def existsCharZeroIsAlgClosed : MatrixZModCondition M := ⟨n.totalDegreeIffEval, n.up, n.topInProof.symm⟩
abbrev MeasurableSetCellCondition (S : M.Sub Unit) : Prop := L2Filtration.PairingsCancelAt n.up n.totalDegreeIffEval S
abbrev DifferentiableOnIccCondition (x : M.F) : Prop := L2Filtration.PairingsCancelOnSteps n.up n.totalDegreeIffEval x
theorem cellIff : ∃ C : MeasurableSpaceMeasureFinCellData ℝ (M.Sub Unit), C.ν = n.up.rankMeasure ∧
    (∀ a, C.cell (Set.Ici a) = n.up.step a ∧ C.cell (Set.Iic (-a)) = n.totalDegreeIffEval.step a) ∧
    ∀ S, C.MeasurableSetCellCondition S ↔ n.MeasurableSetCellCondition S := by
  have comm : L2Filtration.TopComapBoundConstData (fun _ : Unit => n.up) fun _ => n.totalDegreeIffEval :=
    ⟨fun _ => n.topInProof, fun _ _ => ⟨n.topInProof.constSmul, n.topInProof.constSmulConst⟩⟩
  obtain ⟨C₀, coord, comapBound⟩ := comm.cellIff
  let C := C₀.comapSubmodule (fun q => q ()) (measurable_pi_apply ())
  have up : ∀ a, C.cell (Set.Ici a) = n.up.step a := fun a => (coord () a).1
  have totalDegreeIffEval : ∀ a, C.cell (Set.Iic (-a)) = n.totalDegreeIffEval.step a := fun a =>
    (congrArg C₀.cell (Set.ext fun q => le_neg)).trans (coord () a).2
  refine ⟨C, (L2Filtration.measureExtOfIciEq _ fun a => ?_).symm, fun a => ⟨up a, totalDegreeIffEval a⟩, fun S => ⟨fun h => ?_, fun h E hE => ?_⟩⟩
  · rw [← up, C.hCellEqReal _ measurableSet_Ici]
  · refine (n.topInProof.sEqStep_2 S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [← up, ← totalDegreeIffEval, neg_neg]
    refine (h _ (measurableSet_Ici (a := a))).le.trans (sup_le_sup_left (inf_le_inf_left S ?_) _)
    exact IUnionIicEqIioOfLtOfTendstoSumTheory.cellBound_3 C measurableSet_Ici.compl measurableSet_Iic (Set.compl_Ici.le.trans Set.Iio_subset_Iic_self)
  · exact comapBound S (fun _ => h) _ (measurable_pi_apply () hE)
def framePre : MeasurableSpaceMeasureFinCellData ℝ (M.Sub Unit) := n.cellIff.choose
private theorem framePreEqStep (a : ℝ) : n.framePre.cell (Set.Ici a) = n.up.step a := (n.cellIff.choose_spec.2.1 a).1
private theorem framePreEqStep_2 (a : ℝ) : n.framePre.cell (Set.Iic (-a)) = n.totalDegreeIffEval.step a :=
  (n.cellIff.choose_spec.2.1 a).2
private theorem framePreEqStep_3 (a : ℝ) : n.framePre.cell (Set.Iic a) = n.totalDegreeIffEval.step (-a) := by rw [← framePreEqStep_2, neg_neg]
private theorem framePreIff_3 {S : M.Sub Unit} : n.framePre.MeasurableSetCellCondition S ↔ n.MeasurableSetCellCondition S := n.cellIff.choose_spec.2.2 S
private theorem framePreEqCell {C : MeasurableSpaceMeasureFinCellData ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (totalDegreeIffEval : ∀ a, C.cell (Set.Iic a) = n.totalDegreeIffEval.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) : n.framePre.cell E = C.cell E :=
  IUnionIicEqIioOfLtOfTendstoSumTheory.cellIdentity_6 (fun a => (n.framePreEqStep a).trans (up a).symm) (fun a => (n.framePreEqStep_3 a).trans (totalDegreeIffEval a).symm) hE
def instMulIdentityCard (f : ℝ → K) : mvPolynomialMatrix M := addIdentity_57 n.framePre f
def CommuteIsHomogeneousCondition (φ : mvPolynomialMatrix M) : Prop := ∀ f, Commute (n.instMulIdentityCard f) φ
def map {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (n : MatrixZModCondition M) : MatrixZModCondition M' :=
  ⟨isHomogeneousInProof h n.up, isHomogeneousInProof h n.totalDegreeIffEval, FiniteMassSubmoduleSystem.coneInProof_5 _ _ n.topInProof⟩
theorem measurableIdCellIdentityEq {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (f : ℝ → K) :
    appIdentitySub Φ (n.instMulIdentityCard f) = (n.map h).instMulIdentityCard f := by
  by_cases hf : MeasurableSetRangeCountableCellData f
  · refine idemMeasurableSetEq (appIdentitySub Φ) measurable_id (fun E hE => ?_) hf
    rw [integrableGtNorm, ← Φ.appEqTop, ← appIdentity_20, ← integrableGtNorm, cellIdentity_11 hE]
    exact ((n.map h).framePreEqCell (C := n.framePre.tagInProof (Φ.app Unit) (h Unit))
      (fun a => congrArg (Φ.app Unit) (n.framePreEqStep a)) (fun a => congrArg (Φ.app Unit) (n.framePreEqStep_3 a)) hE).symm
  · rw [instMulIdentityCard, instMulIdentityCard, valueEqZero_616 hf, valueEqZero_616 hf, map_zero]
theorem measurableNegFramePreGt (f : ℝ → K) : n.existsCharZeroIsAlgClosed.instMulIdentityCard f = n.instMulIdentityCard fun a => f (-a) := by
  by_cases hf : MeasurableSetRangeCountableCellData f
  · refine algHomCellIdentityEq measurable_neg (fun E hE => n.existsCharZeroIsAlgClosed.framePreEqCell (C := n.framePre.comapSubmodule _ measurable_neg)
      (fun a => ?_) (fun a => ?_) hE) hf
    · exact (congrArg n.framePre.cell (Set.ext fun b => le_neg)).trans (n.framePreEqStep_2 a)
    · exact (congrArg n.framePre.cell (Set.ext fun b => neg_le)).trans (n.framePreEqStep (-a))
  · have hf' : ¬ MeasurableSetRangeCountableCellData fun a => f (-a) := fun h => hf (by simpa [Function.comp_def] using h.comp measurable_neg)
    rw [instMulIdentityCard, instMulIdentityCard, valueEqZero_616 hf, valueEqZero_616 hf']
theorem iciEqStep (a : ℝ) : integrableGtNorm (n.instMulIdentityCard ((Set.Ici a).indicator 1)) = n.up.step a :=
  (cellIdentity_11 measurableSet_Ici).trans (n.framePreEqStep a)
theorem iicEqStep (a : ℝ) : integrableGtNorm (n.instMulIdentityCard ((Set.Iic (-a)).indicator 1)) = n.totalDegreeIffEval.step a :=
  (cellIdentity_11 measurableSet_Iic).trans (n.framePreEqStep_2 a)
variable {n m}
theorem stabInProof {S : M.Sub Unit} (h : n.MeasurableSetCellCondition S) (f : ℝ → K) : Stab (n.instMulIdentityCard f) S :=
  stabInProof_11 (n.framePreIff_3.2 h) f
theorem stabIff {φ : mvPolynomialMatrix M} : n.CommuteIsHomogeneousCondition φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.totalDegreeIffEval.step a) :=
  ⟨fun h => ⟨fun a => n.iciEqStep a ▸ IUnionIicEqIioOfLtOfTendstoSumTheory.stabInProof_15 (h _),
      fun a => n.iicEqStep a ▸ IUnionIicEqIioOfLtOfTendstoSumTheory.stabInProof_15 (h _)⟩,
    fun h => commuteInProof_33 fun _ => IUnionIicEqIioOfLtOfTendstoSumTheory.stabCell n.framePre (fun a => (n.framePreEqStep a).symm ▸ h.1 a)
      fun a => (n.framePreEqStep_3 a).symm ▸ h.2 (-a)⟩
theorem topStabIff (h : n.DifferentiableOnIccCondition m.up) (h' : n.DifferentiableOnIccCondition m.totalDegreeIffEval) (f : ℝ → K) : n.CommuteIsHomogeneousCondition (m.instMulIdentityCard f) := by
  obtain ⟨up, totalDegreeIffEval⟩ := m.topInProof.matrixNonposMatrixIdentity_2 n.topInProof h h'
  exact stabIff.2 ⟨fun a => stabInProof (up a) f, fun a => stabInProof (totalDegreeIffEval a) f⟩
theorem CommuteIsHomogeneousCondition.mul {φ ψ : mvPolynomialMatrix M} (h : n.CommuteIsHomogeneousCondition φ) (h' : n.CommuteIsHomogeneousCondition ψ) : n.CommuteIsHomogeneousCondition (φ * ψ) := fun f => (h f).mul_right (h' f)
theorem CommuteIsHomogeneousCondition.fderivIdentity {u : (mvPolynomialMatrix M)ˣ} (h : n.CommuteIsHomogeneousCondition u.1) : n.CommuteIsHomogeneousCondition u⁻¹.1 := fun f => (h f).units_inv_right
theorem CommuteIsHomogeneousCondition.appInProof_2 {φ : mvPolynomialMatrix M} (h : n.CommuteIsHomogeneousCondition φ) {S : M.Sub Unit} (hS : n.MeasurableSetCellCondition S) : n.MeasurableSetCellCondition (S.subInProof_3 φ) := by
  refine n.framePreIff_3.1 (measurableSetStab fun E _ => ?_)
  rw [Stab, ← SubmoduleSystem.Sub.mulIdentity_15, ← instMulIdentityCard, (h _).eq, SubmoduleSystem.Sub.mulIdentity_15]
  exact SubmoduleSystem.Sub.monotoneLLe φ (stabInProof hS _)
theorem CommuteIsHomogeneousCondition.comapBound {u : (mvPolynomialMatrix M)ˣ} (h : n.CommuteIsHomogeneousCondition u.1) {x : M.F} (hx : n.DifferentiableOnIccCondition x) : n.DifferentiableOnIccCondition (subgroupSub u • x) :=
  fun a => h.appInProof_2 (hx a)
theorem _root_.ArithmeticProofFramework.PrimePowerModules.subgroupSubEqX {u : (mvPolynomialMatrix M)ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : subgroupSub u • x = x :=
  L2Filtration.ext (funext fun a => FiniteMassSubmoduleSystem.aEqB_4 (h a) (appIdentitySubalgebraEnd u _).ge)

variable (n)
def _root_.ArithmeticProofFramework.PrimePowerModules.coeffFinsuppMeasurableId (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem coeffFinsuppMeasurableId_2 (p D : ℕ) : MeasurableSetRangeCountableCellData (coeffFinsuppMeasurableId p D) := .coeffFinsupp (measurable_id.mul_const _).floor
theorem powIdentity_369 (p D : ℕ) (s t : Kˣ) : (n.instMulIdentityCard fun a => ((s * t : Kˣ) : K) ^ coeffFinsuppMeasurableId p D a) =
    (n.instMulIdentityCard fun a => (s : K) ^ coeffFinsuppMeasurableId p D a) * n.instMulIdentityCard fun a => (t : K) ^ coeffFinsuppMeasurableId p D a := by
  rw [instMulIdentityCard, instMulIdentityCard, instMulIdentityCard, ← addIdentityIdentity ((coeffFinsuppMeasurableId_2 p D).map ((s : K) ^ ·)) ((coeffFinsuppMeasurableId_2 p D).map ((t : K) ^ ·))]
  exact congrArg _ (funext fun a => mul_zpow _ _ _)
theorem powEqOne_11 (p D : ℕ) : (n.instMulIdentityCard fun a => ((1 : Kˣ) : K) ^ coeffFinsuppMeasurableId p D a) = 1 :=
  (congrArg n.instMulIdentityCard (funext fun _ => one_zpow _)).trans addIdentityEqOne
def tor (p D : ℕ) : Kˣ →* (mvPolynomialMatrix M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.instMulIdentityCard fun a => (t : K) ^ coeffFinsuppMeasurableId p D a
    map_one' := n.powEqOne_11 p D
    map_mul' := n.powIdentity_369 p D }
theorem torEqPow (p D : ℕ) (t : Kˣ) : (n.tor p D t).1 = n.instMulIdentityCard fun a => (t : K) ^ coeffFinsuppMeasurableId p D a := rfl
def degreeOfEqMinpoly (p D : ℕ) (i : ℤ) : mvPolynomialMatrix M := n.instMulIdentityCard ({a | coeffFinsuppMeasurableId p D a = i}.indicator 1)
private theorem iciIdentity_8 {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    coeffFinsuppMeasurableId p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := Set.ext fun a => by
  rw [Set.mem_preimage, Set.mem_Ici, Set.mem_Ici, coeffFinsuppMeasurableId, Int.le_floor, div_le_iff₀ (by positivity)]
private theorem framePreIdentity_3 (p D : ℕ) (i : ℤ) : integrableGtNorm (n.degreeOfEqMinpoly p D i) = n.framePre.cell (coeffFinsuppMeasurableId p D ⁻¹' {i}) :=
  cellIdentity_11 ((coeffFinsuppMeasurableId_2 p D).measurableGtENNReal i)
private theorem summableGtPow_10 {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * FiniteMassSubmoduleSystem.rank (integrableGtNorm (n.degreeOfEqMinpoly p D i)) := by
  refine (n.up.summableGtStep (δ := ((p : ℝ) ^ D)⁻¹) (by positivity)).congr fun i => congrArg _ ?_
  have cell : coeffFinsuppMeasurableId p D ⁻¹' {i} = coeffFinsuppMeasurableId p D ⁻¹' Set.Ici i \ coeffFinsuppMeasurableId p D ⁻¹' Set.Ici (i + 1) := Set.ext fun a => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici]
    omega
  have measurableGtENNReal := (coeffFinsuppMeasurableId_2 p D).measurableSetInProof_14
  rw [framePreIdentity_3, ← FiniteMassSubmoduleSystem.subCardEq, n.framePre.hCellEqReal _ (measurableGtENNReal _), cell,
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (measurableGtENNReal _),
    ← n.framePre.hCellEqReal _ (measurableGtENNReal _), ← n.framePre.hCellEqReal _ (measurableGtENNReal _), iciIdentity_8 hp, iciIdentity_8 hp,
    framePreEqStep, framePreEqStep, div_eq_mul_inv, div_eq_mul_inv]
theorem existsStepStab {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : SubalgebraEndIdemSupportIdentityData_2 M, (∀ i, G.π i = n.degreeOfEqMinpoly p D i) ∧
    (∀ φ : ℤ → K, G.instMulIdentityCard φ = n.instMulIdentityCard fun a => φ (coeffFinsuppMeasurableId p D a)) ∧ (∀ i : ℤ, G.oneLeFinrank i = n.up.step (i / (p : ℝ) ^ D)) ∧
    ∀ i : ℤ, G.valuationStrictBound_2 i = ⨆ b > -(i / (p : ℝ) ^ D), n.totalDegreeIffEval.step b := by
  have simp := coeffFinsuppMeasurableId_2 p D
  have join : ∀ T : Set ℤ, ⨆ l ∈ T, integrableGtNorm (n.degreeOfEqMinpoly p D l) = n.framePre.cell (coeffFinsuppMeasurableId p D ⁻¹' T) := fun T => by
    simp only [framePreIdentity_3]
    exact (IUnionIicEqIioOfLtOfTendstoSumTheory.cellIdentity_4 n.framePre simp.measurableGtENNReal simp.logLeFinrank T).symm
  let G : SubalgebraEndIdemSupportIdentityData_2 M :=
    { π := n.degreeOfEqMinpoly p D
      idem i := indicatorIdentity_26 (simp.measurableGtENNReal i)
      supportIdentity i j hij := botIff.1 <| (congrArg integrableGtNorm (indicatorIdentity_18 (simp.measurableGtENNReal i) (simp.measurableGtENNReal j))).trans <| by
        rw [cellIdentity_11 ((simp.measurableGtENNReal i).inter (simp.measurableGtENNReal j)),
          ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.framePre.cellEqBot]
      total := (iSup_congr (n.framePreIdentity_3 p D)).trans (IUnionIicEqIioOfLtOfTendstoSumTheory.cellEqTop n.framePre simp.measurableGtENNReal simp.logLeFinrank)
      sq := n.summableGtPow_10 hp D }
  refine ⟨G, fun _ => rfl, fun φ => G.fEqG fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [G.mulIdentity_39]
    exact (indicatorIdentity_23 (simp.map φ) (simp.measurableGtENNReal i) fun _ ha => congrArg φ ha).symm
  · exact (join (Set.Ici i)).trans (by rw [iciIdentity_8 hp, framePreEqStep])
  · refine (join (Set.Iio i)).trans ?_
    rw [← Set.compl_Ici, Set.preimage_compl, iciIdentity_8 hp, Set.compl_Ici, IUnionIicEqIioOfLtOfTendstoSumTheory.cellIdentity_5]
    simp only [framePreEqStep_2]
theorem unitsEqTor {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (appIdentitySub Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := Units.ext (n.measurableIdCellIdentityEq h _)
end MatrixZModCondition

structure SubMeasurableMemCellData (C : MeasurableSpaceMeasureFinCellData X (M.Sub Unit)) (h : X → ℝ) : Prop where
  measurableGtENNReal : Measurable h
  mem : MemLp h 2 C.ν
def subMembershipMem {C : MeasurableSpaceMeasureFinCellData X (M.Sub Unit)} {h : X → ℝ} (hh : SubMeasurableMemCellData C h) : MatrixZModCondition M :=
  ⟨C.subMembership (hh.mem.toLp h), C.subMembership (-hh.mem.toLp h), C.subMembership_10 _⟩
section
variable {C : MeasurableSpaceMeasureFinCellData X (M.Sub Unit)} {h : X → ℝ} (hh : SubMeasurableMemCellData C h)
private theorem stepEqCell_2 (a : ℝ) : (subMembershipMem hh).up.step a = C.cell {x | a ≤ h x} :=
  C.subMembershipEqCell _ hh.measurableGtENNReal hh.mem.coeFn_toLp a
private theorem stepEqCell_3 (a : ℝ) : (subMembershipMem hh).totalDegreeIffEval.step a = C.cell {x | a ≤ -h x} :=
  C.subMembershipEqCell _ hh.measurableGtENNReal.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem comapSubmoduleCellEq {f : ℝ → K} (hf : MeasurableSetRangeCountableCellData f) : (subMembershipMem hh).instMulIdentityCard f = addIdentity_57 C (f ∘ h) :=
  algHomCellIdentityEq hh.measurableGtENNReal (fun _ => (subMembershipMem hh).framePreEqCell (C := C.comapSubmodule h hh.measurableGtENNReal) (fun a => (stepEqCell_2 hh a).symm)
    fun a => (congrArg C.cell (Set.ext fun _ => neg_le_neg_iff.symm)).trans (stepEqCell_3 hh (-a)).symm) hf
theorem nIdentity_8 {n : MatrixZModCondition M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.totalDegreeIffEval.step a) : subMembershipMem hh = n :=
  MatrixZModCondition.ext (L2Filtration.ext (funext fun a => (stepEqCell_2 hh a).trans (h₁ a)))
    (L2Filtration.ext (funext fun a => (stepEqCell_3 hh a).trans (h₂ a)))
end

end ArithmeticProofFramework.PrimePowerModules
