module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellStabilisers.CellStab
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellStabilisers.Periodic

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry GenerateFromOneDivMulCancelTheory
variable {K : Type} [Field K] {M M' : FiniteMassSubmoduleSystem.{0} K} {X : Type} [MeasurableSpace X]

def PderivGtCondition {β : Type} (p D : ℕ) (f : ℝ → β) : Prop := ∀ a, f (a + 1 / (p : ℝ) ^ D) = f a

private theorem PderivGtCondition.polynomialIdentityIdentity_68 {β : Type} {p D : ℕ} {f : ℝ → β} (hf : PderivGtCondition p D f) (a : ℝ) : f (polynomialIdentity p D a) = f a :=
  polynomialIdentityIdentity_16 hf a

def MatrixZModCondition.TorCondition (N : MatrixZModCondition M) (p D : ℕ) (c : ℝ) (y : M.F) : Prop :=
  ∀ f : ℝ → K, MeasurableSetRangeCountableCellData f → PderivGtCondition p D f → LocSubmoduleCondition_2 (N.instMulIdentityCard f) y y (c / (p : ℝ) ^ D)

namespace MatrixZModCondition.TorCondition
variable {N N' : MatrixZModCondition M} {p D : ℕ} {c c' : ℝ} {y y' : M.F}
theorem zeroDivStab (h : N.DifferentiableOnIccCondition y) : N.TorCondition p D 0 y := fun f _ _ => by
  rw [zero_div]
  exact LocSubmoduleCondition_2.subZeroSubmoduleSystem fun a => stabInProof (h a) f
theorem mono (h : N.TorCondition p D c y) (hc : c ≤ c') : N.TorCondition p D c' y :=
  fun f hf hp => (h f hf hp).mono (div_le_div_of_nonneg_right hc (by positivity))
theorem existsCharZeroIsAlgClosed (h : N.TorCondition p D c y) : N.existsCharZeroIsAlgClosed.TorCondition p D c y := fun f hf hp => by
  rw [measurableNegFramePreGt]
  refine h _ (hf.comp measurable_neg) fun a => ?_
  rw [← hp (-(a + _)), neg_add, neg_add_cancel_right]
theorem box (h : N.TorCondition p D c y) (h' : N.TorCondition p D c' y') : N.TorCondition p D (c + c') (y ⊞₂ y') := fun f hf hp => by
  rw [add_div]
  exact (h f hf hp).box (h' f hf hp)
theorem isOpenMemTarget (h : N.TorCondition p D c y) (h' : CondSuccCondition y y' (c' / (p : ℝ) ^ D)) : N.TorCondition p D (c + 2 * c') y' := fun f hf hp =>
  (((h f hf hp).addCommSubSub h'.symm).subSubSubgroupSub h').mono (le_of_eq (by ring))
theorem mvPolynomialIdentity (h : N.TorCondition p D c y) {u : (mvPolynomialMatrix M)ˣ} (hu : N.CommuteIsHomogeneousCondition u.1) : N.TorCondition p D c (subgroupSub u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem isHomogeneousIff_2 {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) : (N.map h).TorCondition p D c (isHomogeneousInProof h y) ↔ N.TorCondition p D c y := by
  simp only [MatrixZModCondition.TorCondition, ← measurableIdCellIdentityEq, isHomogeneousIff_3]
theorem equivEqZero (hy : N'.DifferentiableOnIccCondition y) (h₁ : N'.DifferentiableOnIccCondition N.up) (h₂ : N'.DifferentiableOnIccCondition N.totalDegreeIffEval) (h : N.TorCondition p D c (y ⊞₂ N'.up)) :
    N.TorCondition p D c y :=
  fun f hf hp => (h f hf hp).equivEqZero N'.topInProof hy hy (stabIff.1 (topStabIff h₁ h₂ f)).2
end MatrixZModCondition.TorCondition

section Cell
variable {C : MeasurableSpaceMeasureFinCellData X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : SubMeasurableMemCellData C h₁) (H₂ : SubMeasurableMemCellData C h₂) {p D : ℕ} {c c' : ℝ} {y : M.F}
include H₁ H₂ in
theorem SubMeasurableMemCellData.add : SubMeasurableMemCellData C (h₁ + h₂) := ⟨H₁.measurableGtENNReal.add H₂.measurableGtENNReal, H₁.mem.add H₂.mem⟩
include H₁ in
theorem SubMeasurableMemCellData.mul (a : ℝ) : SubMeasurableMemCellData C fun x => a * h₁ x := ⟨H₁.measurableGtENNReal.const_mul a, H₁.mem.const_mul a⟩
theorem powGt_18 (F₁ : (subMembershipMem H₁).TorCondition p D c y) (F₂ : (subMembershipMem H₂).TorCondition p D c' y) {φ : ℝ × ℝ → K} (hφ : MeasurableSetRangeCountableCellData φ)
    (p₁ : ∀ b, PderivGtCondition p D fun a => φ (a, b)) (p₂ : ∀ a, PderivGtCondition p D fun b => φ (a, b)) :
    LocSubmoduleCondition_2 (addIdentity_57 C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  let S : Set (X → K) := {u | ∃ f g : ℝ → K, (MeasurableSetRangeCountableCellData f ∧ PderivGtCondition p D f) ∧ (MeasurableSetRangeCountableCellData g ∧ PderivGtCondition p D g) ∧ u = f ∘ h₁ * g ∘ h₂}
  have one : MeasurableSetRangeCountableCellData (1 : ℝ → K) ∧ PderivGtCondition p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have mul : ∀ {f g : ℝ → K}, MeasurableSetRangeCountableCellData f ∧ PderivGtCondition p D f → MeasurableSetRangeCountableCellData g ∧ PderivGtCondition p D g → MeasurableSetRangeCountableCellData (f * g) ∧ PderivGtCondition p D (f * g) :=
    fun hf hg => ⟨hf.1.map₂ hg.1 (· * ·), fun a => congrArg₂ (· * ·) (hf.2 a) (hg.2 a)⟩
  have ind : ∀ T : Set ℝ, MeasurableSet T →
      MeasurableSetRangeCountableCellData (T.indicator (1 : ℝ → K) ∘ polynomialIdentity p D) ∧ PderivGtCondition p D (T.indicator (1 : ℝ → K) ∘ polynomialIdentity p D) :=
    fun T hT => ⟨(MeasurableSetRangeCountableCellData.indicatorInProof hT).comp (measurablePolynomialIdentity p D),
      fun a => congrArg (T.indicator 1) (periodicPolynomialIdentity p D a)⟩
  have e : (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (polynomialIdentity p D (h₁ x), polynomialIdentity p D (h₂ x)) :=
    funext fun x => (((p₁ _).polynomialIdentityIdentity_68 _).trans ((p₂ _).polynomialIdentityIdentity_68 _)).symm
  rw [e]
  refine submoduleSpanInProof_10 (S := S) ⟨1, 1, one, one, (mul_one _).symm⟩ ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨f, g, hf, hg, rfl⟩ _ ⟨f', g', hf', hg', rfl⟩
    exact ⟨f * f', g * g', mul hf hf', mul hg hg', mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    exact (hf.1.comp H₁.measurableGtENNReal).map₂ (hg.1.comp H₂.measurableGtENNReal) (· * ·)
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    rw [addIdentityIdentity (hf.1.comp H₁.measurableGtENNReal) (hg.1.comp H₂.measurableGtENNReal), ← comapSubmoduleCellEq H₁ hf.1, ← comapSubmoduleCellEq H₂ hg.1, add_div]
    exact (F₁ f hf.1 hf.2).mul (F₂ g hg.1 hg.2)
  · refine Measurable.prodMk (m := .generateFrom (indicatorSubmodule S)) (measurableGenerateFrom fun T hT => ?_)
      (measurableGenerateFrom fun T hT => ?_)
    · exact ⟨_, 1, ind T hT, one, (mul_one _).symm⟩
    · exact ⟨1, _, one, ind T hT, (one_mul _).symm⟩
theorem measurableFstMeasurableSnd (F₁ : (subMembershipMem H₁).TorCondition p D c y) (F₂ : (subMembershipMem H₂).TorCondition p D c' y) : (subMembershipMem (H₁.add H₂)).TorCondition p D (c + c') y := by
  intro f hf hp
  rw [comapSubmoduleCellEq _ hf]
  have hφ : MeasurableSetRangeCountableCellData fun q : ℝ × ℝ => f (q.1 + q.2) := hf.comp (measurable_fst.add measurable_snd)
  have p₁ : ∀ b, PderivGtCondition p D fun a => f (a + b) := fun b a => by
    simp only
    rw [add_right_comm, hp]
  have p₂ : ∀ a, PderivGtCondition p D fun b => f (a + b) := fun a b => by
    simp only
    rw [← add_assoc, hp]
  have h := powGt_18 H₁ H₂ F₁ F₂ hφ p₁ p₂
  exact h
theorem torInProof (hp : p ≠ 0) (F₁ : (subMembershipMem H₁).TorCondition p D c y) (F₂ : (subMembershipMem H₂).TorCondition p D c' y) (t : Kˣ) :
    CondSuccCondition (subgroupSub ((subMembershipMem (H₁.add H₂)).tor p D t) • y) (subgroupSub ((subMembershipMem H₁).tor p D t * (subMembershipMem H₂).tor p D t) • y)
      ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero D (by exact_mod_cast hp)
  let ψ : ℝ × ℝ → Kˣ := fun q => t ^ (coeffFinsuppMeasurableId p D (q.1 + q.2) - coeffFinsuppMeasurableId p D q.1 - coeffFinsuppMeasurableId p D q.2)
  have hψ : MeasurableSetRangeCountableCellData ψ := (MeasurableSetRangeCountableCellData.coeffFinsupp ((((measurableInProof_13 p D).comp measurable_add).sub
    ((measurableInProof_13 p D).comp measurable_fst)).sub ((measurableInProof_13 p D).comp measurable_snd))).map (t ^ ·)
  have p₁ : ∀ b, PderivGtCondition p D fun a => ψ (a, b) := fun b a => by
    simp only [ψ]
    rw [add_right_comm, powEqAdd_4 hq, powEqAdd_4 hq, add_sub_add_right_eq_sub]
  have p₂ : ∀ a, PderivGtCondition p D fun b => ψ (a, b) := fun a b => by
    simp only [ψ]
    rw [← add_assoc, powEqAdd_4 hq, powEqAdd_4 hq, sub_right_comm, add_sub_add_right_eq_sub, sub_right_comm]
  have sh := fun g : Kˣ → K => powGt_18 H₁ H₂ F₁ F₂ (hψ.map g) (fun b a => congrArg g (p₁ b a))
    fun a b => congrArg g (p₂ a b)
  have hψ' : MeasurableSetRangeCountableCellData fun x => ψ (h₁ x, h₂ x) := hψ.comp (H₁.measurableGtENNReal.prodMk H₂.measurableGtENNReal)
  have tor : MeasurableSetRangeCountableCellData fun a => (t : K) ^ coeffFinsuppMeasurableId p D a := (coeffFinsuppMeasurable p D).map ((t : K) ^ ·)
  set T := (subMembershipMem H₁).tor p D t * (subMembershipMem H₂).tor p D t with hT
  obtain ⟨u, hu⟩ : ∃ u, (subMembershipMem (H₁.add H₂)).tor p D t = T * u := ⟨_, (mul_inv_cancel_left T _).symm⟩
  have hu' : u.1 = addIdentity_57 C fun x => ψ (h₁ x, h₂ x) := by
    rw [← T.mul_right_inj, ← Units.val_mul, ← hu, hT, Units.val_mul]
    simp only [MatrixZModCondition.torEqPow]
    rw [comapSubmoduleCellEq _ tor, comapSubmoduleCellEq _ tor, comapSubmoduleCellEq _ tor, ← addIdentityIdentity (tor.comp H₁.measurableGtENNReal) (tor.comp H₂.measurableGtENNReal),
      ← addIdentityIdentity (by exact (tor.comp H₁.measurableGtENNReal).map₂ (tor.comp H₂.measurableGtENNReal) (· * ·)) (hψ'.map Units.val)]
    congr 1
    funext x
    simp only [ψ, Pi.mul_apply, Pi.add_apply, Function.comp_apply, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  rw [hu, map_mul, mul_smul]
  refine CondSuccCondition.smul _ (subgroupSubIff.2 ?_)
  rw [unitsInvEqOfMulEqOneRightGt hψ' hu', hu']
  exact ⟨sh Units.val, sh fun s => ((s⁻¹ : Kˣ) : K)⟩
theorem powNeZeroMeasurableId (hp : p ≠ 0) (e : ℕ) (F : (subMembershipMem (H₁.mul ((p : ℝ) ^ e))).TorCondition p D c y) :
    (subMembershipMem H₁).TorCondition p (D + e) (c * (p : ℝ) ^ e) y := by
  intro f hf hper
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e (by exact_mod_cast hp)
  have hg : MeasurableSetRangeCountableCellData (f ∘ fun b => b / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have h := F _ hg fun b => by
    rw [Function.comp_apply, add_div, div_div, ← pow_add]
    exact hper _
  have e₁ : (f ∘ fun b => b / (p : ℝ) ^ e) ∘ (fun x => (p : ℝ) ^ e * h₁ x) = f ∘ h₁ :=
    funext fun x => congrArg f (mul_div_cancel_left₀ _ hq)
  rw [comapSubmoduleCellEq _ hg, e₁] at h
  rw [comapSubmoduleCellEq _ hf, pow_add, mul_div_mul_right _ _ hq]
  exact h
end Cell

theorem outPrime_12 (p : ℕ) [Fact p.Prime] [CharP K p] {N : MatrixZModCondition M} {y : M.F}
    (h : ∀ j i : ℕ, LocSubmoduleCondition_2 (N.instMulIdentityCard fun a => stabInProof_2 K (-1) (-1) i (coeffFinsuppMeasurableId p j a)) y y (i / (p : ℝ) ^ j)) (D : ℕ) :
    N.TorCondition p D 1 y := by
  intro f hf hper
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have simp : ∀ (j : ℕ) (g : ℤ → K), MeasurableSetRangeCountableCellData (g ∘ coeffFinsuppMeasurableId p j) := fun j g => (coeffFinsuppMeasurable p j).map g
  rw [show f = f ∘ polynomialIdentity p D from funext fun a => (hper.polynomialIdentityIdentity_68 a).symm]
  refine submoduleSpanInProof_10 (S := periodicInProof_2 K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (periodicMembership (by omega) D) ?_ ?_
    (measurableGenerateFrom_2 hp D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact simp _ g
  rintro _ ⟨k, g, hg, rfl⟩
  let S : Set (ℝ → K) := {u | ∃ i < p ^ k, u = stabInProof_2 K (-1) (-1) i ∘ coeffFinsuppMeasurableId p (D + k)}
  refine (submoduleSpanInduction_5 (S := S) ?_ ?_ ?_).2
  · rintro _ ⟨i, -, rfl⟩
    exact simp _ _
  · rintro _ ⟨i, hi, rfl⟩
    refine (h (D + k) i).mono ?_
    have hi' : (i : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast hi.le
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, mul_comm]
    gcongr
  · obtain ⟨co, hcoImpl⟩ := rangeIdentity_71 p k hg
    have e : g ∘ coeffFinsuppMeasurableId p (D + k) = ∑ i ∈ Finset.range (p ^ k), co i • stabInProof_2 K (-1) (-1) i ∘ coeffFinsuppMeasurableId p (D + k) :=
      funext fun a => by simp [hcoImpl]
    rw [e]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def AtTopOfForallCondition (N : MatrixZModCondition M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.F) : Prop := ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.TorCondition p D c (y D i)
namespace AtTopOfForallCondition
variable {N N' : MatrixZModCondition M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.F}
theorem zeroDivStab (h : ∀ D i, N.DifferentiableOnIccCondition (y D i)) : AtTopOfForallCondition N p y :=
  ⟨0, .of_forall fun D i => .zeroDivStab (h D i)⟩
theorem existsCharZeroIsAlgClosed (h : AtTopOfForallCondition N p y) : AtTopOfForallCondition N.existsCharZeroIsAlgClosed p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).existsCharZeroIsAlgClosed
theorem box (h : AtTopOfForallCondition N p y) (h' : AtTopOfForallCondition N p y') : AtTopOfForallCondition N p fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun _ hD i => (hD.1 i).box (hD.2 i)⟩
theorem hcAnd (h : AtTopOfForallCondition N p y) (h' : AtTopCondition p y y') : AtTopOfForallCondition N p y' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + 2 * c', (hc.and hc').mono fun _ hD i => (hD.1 i).isOpenMemTarget (hD.2 i)⟩
theorem mvPolynomialIdentity (h : AtTopOfForallCondition N p y) {u : ℕ → ι → (mvPolynomialMatrix M)ˣ} (hu : ∀ D i, N.CommuteIsHomogeneousCondition (u D i).1) :
    AtTopOfForallCondition N p fun D i => subgroupSub (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).mvPolynomialIdentity (hu D i)
theorem comp (h : AtTopOfForallCondition N p y) (f : ℕ → ι' → ι) : AtTopOfForallCondition N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem finiteRangeBddAbove {J : Type} [Finite J] (f : ι → J) (h : ∀ j, AtTopOfForallCondition N p fun D (i : {i // f i = j}) => y D i) :
    AtTopOfForallCondition N p y := by
  choose c hc using h
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨b, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono (hb ⟨_, rfl⟩)⟩
end AtTopOfForallCondition

end ArithmeticProofFramework.PrimePowerModules
