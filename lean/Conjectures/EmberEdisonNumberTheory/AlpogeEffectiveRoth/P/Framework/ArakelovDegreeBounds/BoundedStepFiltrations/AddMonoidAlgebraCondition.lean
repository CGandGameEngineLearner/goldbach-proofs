module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.IncLift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.IsAdmissibleWindow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
open RadialMetricAction

theorem addBound_5 {A B B' : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : eventProbability A ≤ eventProbability B + eventProbability B' :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | B' ω}) fun ω hω => h ω hω).trans (measureReal_union_le _ _)

theorem eIdentity {Γ : Type} (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar g⁻¹ (moveVar g Z) = Z := by
  funext ω
  change Z (g.1.symm (g.1 ω)) = Z ω
  rw [Equiv.symm_apply_apply]

theorem shiftZMod {m : ℕ} [NeZero m] {E₁ E₂ : MixedSampleSpace → ZMod m} (h : IsUniformLocal (pairVariables E₁ E₂)) (c : ℤ) : IsUniformLocal (isHomogeneousMemAlgebraMap E₁ E₂ c) := by
  obtain ⟨h₁, -, hi⟩ := indepIff.1 h
  exact (Indep.mvPolynomialDvdAeval h₁ hi fun z => Equiv.addRight ((c : ZMod m) * z)).1

theorem locInProof_18 {s : Sc} {m : ℕ} [NeZero m] {E : MixedSampleSpace → ZMod m} {V : MixedSampleSpace → ℤ} {g : mixedRenamingGroup} (h : FilterPrimesPrimesCondition s E (moveVar g V))
    (hV : Loc V) : FilterPrimesPrimesCondition s (moveVar g⁻¹ E) V := by
  simpa only [eIdentity] using h.locInProof (hV.locInProof g) g⁻¹

theorem locInProof_15 {s : Sc} (hJImpl : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : MixedSampleSpace → ZMod m} {X Y : MixedSampleSpace → ℤ} {g : mixedRenamingGroup} {v : ℤ}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (h : eventProbability (fun ω => E₁ ω ≠ submoduleInProof_2 _ X ω ∨ E₂ ω ≠ submoduleInProof_2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : eventProbability (fun ω => moveVar g (pairVariables X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    FilterPrimesPrimesCondition s (isHomogeneousMemAlgebraMap E₁ E₂ v) (moveVar g X) ∧ FilterPrimesPrimesCondition s E₂ (moveVar g Y) := by
  have hJ0Impl : 0 < s.J := by linarith
  have four : 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 :=
    calc 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 = 4 * s.J⁻¹ * s.J⁻¹ ^ 4 := by ring
      _ ≤ s.J * s.J⁻¹ * s.J⁻¹ ^ 4 := by gcongr
      _ = s.J⁻¹ ^ 4 := by rw [mul_inv_cancel₀ hJ0Impl.ne', one_mul]
  have key : ∀ B : MixedSampleSpace → Prop, (∀ ω, E₁ ω = submoduleInProof_2 m X ω → E₂ ω = submoduleInProof_2 m Y ω → moveVar g X ω = X ω + v * Y ω →
      moveVar g Y ω = Y ω → ¬ B ω) → eventProbability B ≤ s.J⁻¹ ^ 4 := fun B hB => by
    refine (addBound_5 fun ω hω => ?_).trans ((add_le_add h hg).trans four)
    by_contra hNeInProof
    simp only [not_or, not_not, Prod.ext_iff] at hNeInProof
    exact hB ω hNeInProof.1.1 hNeInProof.1.2 hNeInProof.2.1 hNeInProof.2.2 hω
  refine ⟨⟨shiftZMod hE v, key _ fun ω h₁ h₂ h₃ _ => ?_⟩, (indepIff.1 hE).2.1, key _ fun ω _ h₂ _ h₄ => ?_⟩
  · simp only [isHomogeneousMemAlgebraMap, submoduleInProof_2, h₁, h₂, h₃, not_not]
    push_cast
    rfl
  · simp only [submoduleInProof_2, h₂, h₄, not_not]

theorem powNonneg {C₀ : ℕ} {J ε : ℝ} {Q : submoduleInProof_12 C₀ J → Prop} (h : EvalGtNcardCondition ε Q) (hn : 0 < instProperSpaceMatrix C₀ J) : 0 ≤ ε := by
  obtain ⟨b, hb, -⟩ := h
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hb) (by exact_mod_cast hn)

theorem spanLeCard {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y : X) : radius (x ⊞₂ y) ≤ radius x + radius y := by
  simpa only [boxEqTop, radius] using distBound x y 0 0

theorem subLeDist_9 {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) : |radius x - radius y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem distIdentity_7 {L : Type*} [CompleteRankLattice L] (hm : totalRank L = 1) (y : L2Filtration L) : dist y.shiftByNegFirstMoment y = |y.firstMoment| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), L2Filtration.distIdentity_12 hm, L2Filtration.midEq hm, L2Filtration.valueEqZero_13 hm]
  simp

structure AddMonoidAlgebraCondition (η l : ℝ) : Prop where
  pos : 0 < η
  small : η < 1 / 4
  hLe_7 : η / 2 ≤ windowMass η
  expBound_2 : windowMass η ≤ η
  expBound_4 : Real.exp (windowMass η) ≤ 1 + η
  mulBoundInProof_2 : l / 2 ≤ lo η l
  lo_le : lo η l ≤ l
  len : hiEnd η l - lo η l ≤ (1 + η) * lo η l * windowMass η

theorem subInProof {η l : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 0 ≤ l) : AddMonoidAlgebraCondition η l := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨h₁, h₂, h₃⟩ := IsAdmissibleWindow.expBound_2 (p := 7) (η := η) (l := 2) ⟨le_rfl, h0, h4, le_rfl, by norm_num⟩
  have hlo : l / 2 ≤ lo η l := by unfold lo; nlinarith
  refine ⟨h0, h4, h₁, h₂, h₃, hlo, by unfold lo; nlinarith, ?_⟩
  have hw : 0 ≤ windowMass η := by linarith
  have hhi : hiEnd η l = lo η l * Real.exp (windowMass η) := by
    have : 0 < 1 - η / 4 := by linarith
    have h₀ := h0.le
    rw [windowMass, Real.exp_log (by positivity), hiEnd, lo, mul_assoc, mul_div_cancel₀ _ this.ne']
  have hexpImpl : Real.exp (windowMass η) - 1 ≤ Real.exp (windowMass η) * windowMass η := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-windowMass η)) (Real.exp_pos (windowMass η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  calc hiEnd η l - lo η l = lo η l * (Real.exp (windowMass η) - 1) := by rw [hhi]; ring
    _ ≤ lo η l * ((1 + η) * windowMass η) := by
        gcongr
        · linarith
        · exact hexpImpl.trans (by gcongr)
    _ = _ := by ring

theorem arithmeticSubIff_2 : ∀ᶠ s : Sc in subIff_2, AddMonoidAlgebraCondition s.subringMembership s.lam := by
  filter_upwards [evalEqDep 3, cLeLam 0] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine subInProof (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith

theorem arithmeticSubIff_5 : ∀ᶠ s : Sc in subIff_2, s.t⁻¹ / 2 ≤ √(windowMass s.subringMembership) ∧ √(windowMass s.subringMembership) ≤ s.t⁻¹ := by
  filter_upwards [arithmeticSubIff_2, evalEqDep 1] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.subringMembership = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.expBound_2⟩⟩
  have := h.hLe_7
  rw [e] at this ⊢
  nlinarith

theorem lamNonneg : ∀ᶠ s : Sc in subIff_2, 0 ≤ (1 + 3 / √s.t) * lo s.subringMembership s.lam * windowMass s.subringMembership ∧
    (1 + 3 / √s.t) * lo s.subringMembership s.lam * windowMass s.subringMembership ≤ s.lam := by
  filter_upwards [arithmeticSubIff_2, evalEqDep 1, cLeLam 0] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.subringMembership s.lam := by linarith [h.mulBoundInProof_2]
  have h₄ : 0 ≤ windowMass s.subringMembership := by linarith [h.hLe_7, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.subringMembership s.lam * windowMass s.subringMembership ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.expBound_2, h.small]
    _ = s.lam := by ring

section ValuationMvPolynomialCondition
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n j : ℕ} {lam η α : ℝ} (T : TowerConstantsImpl W n lam η)

theorem addIdentity_35 (j : ℕ) : T.ValuationMvPolynomialCondition j 1 = T.G (j + 1) := by
  funext E
  simp [TowerConstantsImpl.ValuationMvPolynomialCondition, toNNRealInProof_10]

theorem icc_5 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : IsCenteredEquivariant (T.ValuationMvPolynomialCondition j α) := T.zModGt_2 j hj α hα
theorem loLe (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Le (T.ValuationMvPolynomialCondition j α) (entropyFiltration W) := T.zModGt_5 j hj α hα

theorem mulBoundInProof_12 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ windowMass η) {E} (hE : IsUniformLocal E) :
    radius (T.ValuationMvPolynomialCondition j α E) ≤ √(n * windowMass η) := by
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.toNNRealEqPow j hj α hα E hE).2.1.trans (by gcongr))

theorem lamBound_19 (hj : j ≤ n) (hw : 0 ≤ windowMass η) {E} (hE : IsUniformLocal E) : radius (T.G j E) ≤ √(n * windowMass η) :=
  Real.le_sqrt_of_sq_le ((T.hPowEqMul j hj E hE).1.trans_le (by gcongr))

theorem distEqMul (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : IsUniformLocal E) :
    dist (T.ValuationMvPolynomialCondition j α E) (T.G (j + 1) E) = (1 - α) * √(windowMass η) := by
  have h := congrArg (√·) (T.toNNRealEqPow j hj α hα E hE).2.2
  have h₁ : 0 ≤ 1 - α := sub_nonneg.2 hα.2
  simpa only [TowerConstantsImpl.ValuationMvPolynomialCondition, Real.sqrt_sq dist_nonneg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h₁] using h
end ValuationMvPolynomialCondition

end ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
