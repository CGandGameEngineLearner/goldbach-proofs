module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellStabilisers.CellStab

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.GenerateFromOneDivMulCancelTheory
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def indicatorSubmodule {X : Type} (S : Set (X → K)) : Set (Set X) := {E | E.indicator 1 ∈ Submodule.span K S}

theorem mulMemSubmodule_23 {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) {f g : X → K}
    (hf : f ∈ Submodule.span K S) (hg : g ∈ Submodule.span K S) : f * g ∈ Submodule.span K S := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul a ha b hb

theorem isSetRingIndicatorSubmodule {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) :
    IsSetRing (indicatorSubmodule S) where
  empty_mem := by
    show _ ∈ Submodule.span K S
    rw [Set.indicator_empty]
    exact Submodule.zero_mem _
  union_mem := by
    intro E F hE hF
    have e : (E ∪ F).indicator (1 : X → K) = E.indicator 1 + F.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext x
      by_cases h₁ : x ∈ E <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hE hF) (mulMemSubmodule_23 mul hE hF)
  sdiff_mem := by
    intro E F hE hF
    have e : (E \ F).indicator (1 : X → K) = E.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext x
      by_cases h₁ : x ∈ E <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ hE (mulMemSubmodule_23 mul hE hF)

variable {C : MeasurableSpaceMeasureFinCellData X (M.Sub Unit)} {x y : M.F} {c : ℝ}

theorem submoduleSpanInduction_5 {S : Set (X → K)} (simp : ∀ f ∈ S, MeasurableSetRangeCountableCellData f) (sh : ∀ f ∈ S, LocSubmoduleCondition_2 (addIdentity_57 C f) x y c)
    {f : X → K} (hf : f ∈ Submodule.span K S) : MeasurableSetRangeCountableCellData f ∧ LocSubmoduleCondition_2 (addIdentity_57 C f) x y c := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact ⟨simp f hf, sh f hf⟩
  | zero =>
    have h0 : MeasurableSetRangeCountableCellData (0 : X → K) := MeasurableSetRangeCountableCellData.const 0
    refine ⟨h0, ?_⟩
    have : addIdentity_57 C (0 : X → K) = 0 := by simpa using cellEq (C := C) (0 : K) h0
    rw [this]
    exact LocSubmoduleCondition_2.aevalIff
  | add f g _ _ hf hg =>
    refine ⟨hf.1.map₂ hg.1 (· + ·), ?_⟩
    rw [addIdentity_89 hf.1 hg.1]
    exact hf.2.add hg.2
  | smul a f _ hf =>
    refine ⟨hf.1.map (a • ·), ?_⟩
    rw [cellEq a hf.1]
    exact hf.2.smul a

theorem submoduleSpanInProof_10 {S : Set (X → K)} (one : 1 ∈ S) (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (simp : ∀ f ∈ S, MeasurableSetRangeCountableCellData f) (sh : ∀ f ∈ S, LocSubmoduleCondition_2 (addIdentity_57 C f) x y c)
    {r : X → Y} (hr : Measurable[.generateFrom (indicatorSubmodule S)] r) {g : Y → K} (hg : MeasurableSetRangeCountableCellData g) :
    LocSubmoduleCondition_2 (addIdentity_57 C (g ∘ r)) x y c := by
  refine measurableSpaceGenerateFrom (isSetRingIndicatorSubmodule mul) ?_ ?_ ?_ ?_ fun k => hr (hg.measurableGtENNReal k)
  · show _ ∈ Submodule.span K S
    rw [Set.indicator_univ]
    exact Submodule.subset_span one
  · intro E hE
    have h := (submoduleSpanInduction_5 simp sh hE).1.measurableGtENNReal 1
    convert h using 1
    ext a
    by_cases ha : a ∈ E <;> simp [ha]
  · exact fun E hE => (submoduleSpanInduction_5 simp sh hE).2
  · exact hg.logLeFinrank.mono (Set.range_comp_subset_range r g)

theorem measurableGenerateFrom {X : Type} {S : Set (X → K)} {r : X → Y}
    (h : ∀ T, MeasurableSet T → (r ⁻¹' T).indicator 1 ∈ S) : Measurable[.generateFrom (indicatorSubmodule S)] r :=
  fun T hT => MeasurableSpace.measurableSet_generateFrom (Submodule.subset_span (h T hT))

theorem unitsInvEqOfMulEqOneRightGt {f : X → Kˣ} (hf : MeasurableSetRangeCountableCellData f) {u : (mvPolynomialMatrix M)ˣ} (hu : u.1 = addIdentity_57 C fun a => f a) :
    u⁻¹.1 = addIdentity_57 C fun a => ((f a)⁻¹ : Kˣ) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hu, ← addIdentityIdentity (hf.map Units.val) (hf.map fun t => ((t⁻¹ : Kˣ) : K)), ← addIdentityEqOne (C := C)]
  congr 1
  funext a
  simp

theorem measurableInProof_13 (p D : ℕ) : Measurable (coeffFinsuppMeasurableId p D) := (measurable_id.mul_const _).floor

theorem coeffFinsuppMeasurable (p D : ℕ) : MeasurableSetRangeCountableCellData (coeffFinsuppMeasurableId p D) := MeasurableSetRangeCountableCellData.coeffFinsupp (measurableInProof_13 p D)

theorem powEqAdd_4 {p : ℕ} {D : ℕ} (hp : (p : ℝ) ^ D ≠ 0) (a : ℝ) :
    coeffFinsuppMeasurableId p D (a + 1 / (p : ℝ) ^ D) = coeffFinsuppMeasurableId p D a + 1 := by
  rw [coeffFinsuppMeasurableId, coeffFinsuppMeasurableId, add_mul, one_div_mul_cancel hp, Int.floor_add_one]

def polynomialIdentity (p D : ℕ) (a : ℝ) : ℝ := a - coeffFinsuppMeasurableId p D a * (1 / (p : ℝ) ^ D)

theorem measurablePolynomialIdentity (p D : ℕ) : Measurable (polynomialIdentity p D) :=
  measurable_id.sub (((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (measurableInProof_13 p D)).mul_const _)

theorem periodicPolynomialIdentity (p D : ℕ) : Function.Periodic (polynomialIdentity p D) (1 / (p : ℝ) ^ D) := by
  intro a
  by_cases hp : (p : ℝ) ^ D = 0
  · simp [hp]
  · rw [polynomialIdentity, polynomialIdentity, powEqAdd_4 hp]
    push_cast
    ring

theorem polynomialIdentityIdentity_16 {β : Type} {p D : ℕ} {f : ℝ → β} (hf : Function.Periodic f (1 / (p : ℝ) ^ D)) (a : ℝ) :
    f (polynomialIdentity p D a) = f a := hf.sub_int_mul_eq _

end ArithmeticProofFramework.PrimePowerModules.GenerateFromOneDivMulCancelTheory
