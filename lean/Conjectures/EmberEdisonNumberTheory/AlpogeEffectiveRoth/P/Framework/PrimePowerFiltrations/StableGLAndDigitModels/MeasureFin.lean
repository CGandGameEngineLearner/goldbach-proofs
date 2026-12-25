module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.AevalIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.OrderDualCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
open RadialMetricAction PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {L : Type}

theorem linearIndependentZMod_3 {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [h] using congrArg (coordFunctional p i) hst, by simpa [h.symm] using congrArg (coordFunctional p j) hst⟩

theorem genInProof_6 {X Y : PointHyperplaneModel a} (h : Compatible X Y) (i j : ℕ) : Y.IsBalancedAt i (X.f j) ∧ Y.IsBalancedAt i (X.h j) := by
  rcases eq_or_ne i j with rfl | ne
  · exact ⟨h.impTopSmulEq (eventuallyGtAtTopMono i) (by simp) (valueNeZero_3 i) (.inr ⟨1, (one_smul _ _).symm⟩),
      h.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono i) (by simp) (eventuallyGtAtTopMono i) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
  · exact ⟨h.impTopSmulEq (eventuallyGtAtTopMono i) (by simp) (valueNeZero_3 j) (.inl (by simp [ne])),
      h.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono i) (by simp) (eventuallyGtAtTopMono j) (.inl (by simp [ne.symm]))⟩

section Block
variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : OrderDualCondition t) {δ : eventuallyFixingGL p →* eventuallyFixingGL p} (hδ : ZModRangeCondition t Finset.univ δ)
include ht hδ
theorem memUnivRootIffGt (X : PointHyperplaneModel a) (l : L) :
    IsPointHyperplaneModel (a.comp δ) (fun d => X.F (zMod_14 (t l) d)) fun φ => X.H (finsuppLcomapDomain (t l) φ) :=
  { zModGt_40 X (t l) with
    smul_F g d hd := by rw [Action.subAppEq, X.smul_F _ _ (zModNeZero_5 hd), (hδ g).1 l (Finset.mem_univ l)]
    smul_H g φ hφ := (X.smul_H _ _ (hφ.finsuppLcomapDomain _)).trans (congrArg X.H (hδ.toLinearMapOnePoint ht g l φ)) }
def elimEqMatrix (X : PointHyperplaneModel a) (l : L) : PointHyperplaneModel (a.comp δ) := (memUnivRootIffGt ht hδ X l).toModel
theorem coeffIdentityGenEq (X : PointHyperplaneModel a) (l : L) (i : ℕ) : (elimEqMatrix ht hδ X l).f i = X.f (t l i) := coeffIdentity_10 X (t l) i
theorem genEq (X : PointHyperplaneModel a) (l : L) (i : ℕ) : (elimEqMatrix ht hδ X l).h i = X.h (t l i) := finrankBoundIdentity_2 X (t l) i
theorem genEqGen {X Y : PointHyperplaneModel a} (h : Compatible X Y) (l l' : L) : Compatible (elimEqMatrix ht hδ X l) (elimEqMatrix ht hδ Y l') := by
  simp only [Compatible, IsBalancedAt, coeffIdentityGenEq, genEq]
  exact ⟨(genInProof_6 h _ _).1, (genInProof_6 h _ _).2, (genInProof_6 h _ _).1, (genInProof_6 h _ _).2⟩
theorem disjointLeftBlockEq [DecidableEq L] {X Y : PointHyperplaneModel a} (h : Compatible X Y) (l l' : L) :
    pairing (elimEqMatrix ht hδ X l) (elimEqMatrix ht hδ Y l') = if l = l' then pairing X Y else 0 := by
  rw [pairing, coeffIdentityGenEq, coeffIdentityGenEq]
  split_ifs with e
  · exact e ▸ h.matrixEqIntegral (valueNeZero_3 _)
  · exact h.matrixEqZero_26 (linearIndependentZMod_3 fun e' => Set.disjoint_left.1 (ht e) ⟨0, rfl⟩ ⟨0, e'.symm⟩)
end Block

section Products
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : BoundedWeight (p := p) → X}
  (hf : ∀ γ γ', conePairing (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
include supp hf
theorem matrixIntegralAddEq {γ γ' bsInProof_2 : BoundedWeight} (h : ∀ μ, bsInProof_2.1 μ = γ.1 μ + γ'.1 μ) : f bsInProof_2 = f γ ⊞₂ f γ' := by
  have add : ∀ η, conePairing (f η) (f bsInProof_2) = conePairing (f η) (f γ) + conePairing (f η) (f γ') := fun η => by
    rw [hf, hf, hf, ← integral_add (integrableGtGaussianReal supp η.2 γ.2) (integrableGtGaussianReal supp η.2 γ'.2)]
    simp only [h, NNReal.coe_add, mul_add]
  have sq : radius (f γ ⊞₂ f γ') ^ 2 = radius (f bsInProof_2) ^ 2 := by
    rw [powEqMatrix, ← matrixEqPow, ← matrixEqPow, ← matrixEqPow, add, matrixIdentity (f bsInProof_2), matrixIdentity (f bsInProof_2), add, add,
      matrixIdentity (f γ') (f γ)]
    ring
  exact wIdentity ((sq_le_sq₀ (valueNonneg _) (valueNonneg _)).1 sq.ge) (by rw [sq, ← matrixEqPow, add])
omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem matrixIntegralConstMulEq {c : ℝ≥0} {γ γ' : BoundedWeight} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have mul : ∀ η, conePairing (f η) (f γ') = c * conePairing (f η) (f γ) := fun η => by
    rw [hf, hf, ← integral_const_mul]
    simp only [h, NNReal.coe_mul, mul_left_comm]
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, matrixIdentity_9, matrixIdentity_2, mul, matrixIdentity (f γ'), mul]
  ring
end Products

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def measureFin (P : BoundedWeight (p := p) → PointHyperplaneModel a) (m : Measure ℝ) [fin : IsFiniteMeasure m]
    (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : ∀ γ γ', Compatible (P γ) (P γ'))
    (hip : ∀ γ γ', pairing (P γ) (P γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
    (placeInProof : ∀ (I : Set ℝ) (γ : BoundedWeight), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (P γ).IsStarExtremal) :
    SpectralRepresentation (P (.const 1)) :=
  have hMatrixIdentity_9 := fun γ γ' => ((hc γ γ').matrixEqIntegral_3 (eventuallyGtAtTopMono 0)).trans (hip γ γ')
  { m := m, fin := fin, supp := supp, ofWeight := P, pairing_ofWeight_eq_integral := hip, one := ⟨rfl, rfl⟩, isStarExtremal_indicator := placeInProof
    add γ γ' _ h := ⟨hc γ γ', matrixIntegralAddEq supp hip h, matrixIntegralAddEq supp hMatrixIdentity_9 h⟩
    smul _ _ _ h := ⟨matrixIntegralConstMulEq hip h, matrixIntegralConstMulEq hMatrixIdentity_9 h⟩ }

variable [IsAlgClosed K]
private theorem existsFoldrBox (hM : M.mass = 1) (X₀ : PointHyperplaneModel a) (Y : L → PointHyperplaneModel a) (hc : ∀ i j, Compatible (Y i) (Y j))
    {s : List L} (hs : s.Nodup) : ∃ Z : PointHyperplaneModel a, (∀ d, Z.F d = (s.map fun i => (Y i).F d).foldr (· ⊞₂ ·) 0) ∧
      (∀ φ, Z.H φ = (s.map fun i => (Y i).H φ).foldr (· ⊞₂ ·) 0) ∧
      (∀ V, (∀ i, Compatible (Y i) V) → Compatible Z V ∧ pairing Z V = (s.map fun i => pairing (Y i) V).sum) ∧
      ((∀ i j, i ≠ j → pairing (Y i) (Y j) = 0) → (∀ i, (Y i).IsStarExtremal) → Z.IsStarExtremal) := by
  induction s with
  | nil =>
    refine ⟨(0 : ℝ≥0) • X₀, by simp, by simp, fun V _ => ⟨?_, by simp [pairing, PointHyperplaneModel.f]⟩, fun _ _ => mulZeroValueNonnegGe hM X₀⟩
    have : V.IsBalancedAt 0 0 := (V.antipodal.sEqStep 0).2 (by simp)
    simp only [Compatible, nullConditionEq, smulEqEq, RadialMetricAction.valueEqZero_3, this, and_self]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.1 hs
    obtain ⟨Z, hF, hH, hV, hU⟩ := ih hs
    obtain ⟨matrixInProof_81, hMatrix_43⟩ := hV (Y i) fun j => hc j i
    have sum := boxConditionBox matrixInProof_81.symm
    refine ⟨(Y i).box Z matrixInProof_81.symm, fun d => congrArg ((Y i).F d ⊞₂ ·) (hF d), fun φ => congrArg ((Y i).H φ ⊞₂ ·) (hH φ),
      fun V h => ⟨sum.topBoxCondition (h i) (hV V h).1, ?_⟩, fun supportIdentity placeInProof => IsStarExtremal.mprInProof hM sum ?_ (placeInProof i) (hU supportIdentity placeInProof)⟩
    · rw [sum.tendstoGtAtTop_4 (h i) (hV V h).1, (hV V h).2, List.map_cons, List.sum_cons]
    · rw [pairing, matrixIdentity]
      refine hMatrix_43.trans (List.sum_eq_zero fun x hx => ?_)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact supportIdentity j i fun e => hi (e ▸ hj)

theorem existsSpanUniv [Fintype L] (hM : M.mass = 1) (X₀ : PointHyperplaneModel a) (Y : L → PointHyperplaneModel a)
    (hc : ∀ i j, Compatible (Y i) (Y j)) : ∃ Z : PointHyperplaneModel a, (∀ d, Z.F d = boxSum Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = boxSum Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, Compatible (Y i) V) → Compatible Z V ∧ pairing Z V = ∑ i, pairing (Y i) V) ∧
      ((∀ i j, i ≠ j → pairing (Y i) (Y j) = 0) → (∀ i, (Y i).IsStarExtremal) → Z.IsStarExtremal) := by
  simpa only [Finset.sum_map_toList, boxSum] using existsFoldrBox hM X₀ Y hc (Finset.nodup_toList Finset.univ)

end ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
