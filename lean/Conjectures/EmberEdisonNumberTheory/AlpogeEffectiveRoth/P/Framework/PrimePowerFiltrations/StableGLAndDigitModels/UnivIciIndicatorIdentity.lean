module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.Reindex

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W)
namespace PrimeDigitModel
variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, IsBoundedWeight p (β α))
  {E : Option σ → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω o => E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

def univIciIndicatorIdentity (β : σ → ℝ → ℝ≥0) (E : Option σ → MixedSampleSpace → ZMod p) (a : ℝ) (γ : ℝ → ℝ≥0) : ℝ :=
  L2Filtration.univIci (D.weightedFiltration γ (E none)) (D.boundedDegreeMembership β fun α => E (some α)) a

include hβ hE
omit [W.IsDense] in
private theorem submoduleMatrixGt_2 : IsFixedByStabilizer (fun ω α => E (some α) ω) (D.boundedDegreeMembership β fun α => E (some α)) :=
  D.submoduleMatrixGt_3 hβ (hE.reindexImpl (Option.some_injective σ))

omit [W.IsDense] in
theorem hEActEqEq (hγ : IsBoundedWeight p γ) {E' : Option σ → MixedSampleSpace → ZMod p} (hEImpl : IsUniformLocal fun ω o => E' o ω) :
    D.univIciIndicatorIdentity β E a γ = D.univIciIndicatorIdentity β E' a γ := by
  obtain ⟨g, hg⟩ := hE.algebraicNumbersEqConj hEImpl
  rw [univIciIndicatorIdentity, ← actEq g, D.eqv γ hγ g _ (hE.ackMembership none), D.locIdentity_13 g hβ (hE.reindexImpl (Option.some_injective σ))]
  simp only [hg, univIciIndicatorIdentity]

private theorem repGt_4 (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') :
    ∃ (ν : Measure (Bool ⊕ σ → ℝ)) (_ : IsFiniteMeasure ν) (Φ : L2Filtration.Flat (W.M.Sub Unit) ν) (f f' g : _ → ℝ),
      Φ.Rep f (D.weightedFiltration γ (E none)) ∧ Φ.Rep f' (D.weightedFiltration γ' (E none)) ∧ Φ.Rep g (D.boundedDegreeMembership β fun α => E (some α)) := by
  obtain ⟨ν, fin, Φ, rep⟩ := D.isFiniteMeasureGtIndicatorIdentity hE (J := Bool ⊕ σ) (Sum.elim (fun _ => none) some)
    (Sum.elim (fun b => cond b γ γ') β) (by rintro (⟨_ | _⟩ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, fin, Φ, _, _, _, rep (.inl true), rep (.inl false), repGtSpan _ fun α => rep (.inr α)⟩

theorem powIdentity_171 (hγ : IsBoundedWeight p γ) (c : ℝ≥0) : D.univIciIndicatorIdentity β E a (c • γ) = c ^ 2 * D.univIciIndicatorIdentity β E a γ := by
  obtain ⟨ν, _, Φ, f, -, g, ratFuncEqTop, -, coeffIffRange⟩ := D.repGt_4 hβ hE hγ hγ
  rw [univIciIndicatorIdentity, D.smul hγ (hE.ackMembership none), L2Filtration.Flat.univIciIdentity ratFuncEqTop coeffIffRange, univIciIndicatorIdentity]

theorem distIndicatorIdentity (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') :
    |√(D.univIciIndicatorIdentity β E a γ) - √(D.univIciIndicatorIdentity β E a γ')| ≤ dist (D.weightedFiltration γ (E none)) (D.weightedFiltration γ' (E none)) := by
  obtain ⟨ν, _, Φ, f, f', g, ratFuncEqTop, hRepGt, coeffIffRange⟩ := D.repGt_4 hβ hE hγ hγ'
  exact L2Filtration.Flat.univIciDist ratFuncEqTop hRepGt coeffIffRange a

theorem addIdentity_331 (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.univIciIndicatorIdentity β E a (γ + γ') = D.univIciIndicatorIdentity β E a γ + D.univIciIndicatorIdentity β E a γ' := by
  obtain ⟨ν, _, Φ, f, f', g, ratFuncEqTop, hRepGt, coeffIffRange⟩ := D.repGt_4 hβ hE hγ hγ'
  have sumMemSubmodule_2 := D.submoduleMatrixGt_2 hβ hE
  rw [univIciIndicatorIdentity, D.add hγ hγ' (hE.ackMembership none)]
  refine D.indicatorIdentityIdentity_4 hγ (hE.ackMembership none) hE.1 (D.submoduleMatrixGtIndicatorIdentity hγ' hE none)
    (sumMemSubmodule_2.mono fun _ _ e => funext fun α => congrFun e (some α)) ?_
    (D.matrixEqZero_20 hγ hE (fun α => Option.some_ne_none α) sumMemSubmodule_2) ratFuncEqTop hRepGt coeffIffRange a
  simp only [D.lowIdentity hγ hγ' (hE.ackMembership none), ← NNReal.coe_mul, h, NNReal.coe_zero, integral_zero]

theorem stepIdentity_59 : D.univIciIndicatorIdentity β E a 1 = val ((D.boundedDegreeMembership β fun α => E (some α)).step a) * Real.log p := by
  rw [univIciIndicatorIdentity, D.one _ (hE.ackMembership none),
    L2Filtration.univIciEqStep (stepIdentity_24 (hE.indepGt_4 fun α => Option.some_ne_none α) (D.submoduleMatrixGt_2 hβ hE)),
    radius_sq_entropyFiltration_eq_entropy (hE.ackMembership none).1, (hE.ackMembership none).H, ZMod.card]

private abbrev simpleFuncInProof (σ : Type) : Option σ → ℕ
  | none => 2
  | some _ => 1

theorem aevalIdentityIdentity_57 (hγ : IsBoundedWeight p γ) : D.univIciIndicatorIdentity β E a (γ ∘ aevalIdentity_12 p √2) = D.univIciIndicatorIdentity β E a γ := by
  have hr : IsBoundedWeight p (γ ∘ aevalIdentity_12 p √2) := hγ.aevalIdentity_12 (Real.sqrt_pos.2 two_pos)
  obtain ⟨E', hEImpl⟩ := zModGt_7 p (Σ o, Fin (simpleFuncInProof σ o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.existsSubalgebraAlgebraicIndependent (simpleFuncInProof σ) (by rintro (_ | _) <;> simp) hE hEImpl
  let i : Fin 2 → Option σ → Σ o, Fin (simpleFuncInProof σ o) := fun l o => o.elim ⟨none, l⟩ fun α => ⟨some α, 0⟩
  have hi : ∀ l, Function.Injective (i l) := fun l =>
    Function.LeftInverse.injective (g := Sigma.fst) (by rintro (_ | _) <;> rfl)
  have valuationIdentity_2 := fun l => hEImpl.reindexImpl (hi l)
  set y := D.boundedDegreeMembership β fun α => E' ⟨some α, 0⟩ with hy
  have xEqZero : IsFixedByStabilizer (fun ω α => E' ⟨some α, 0⟩ ω) y := D.submoduleMatrixGt_2 hβ (valuationIdentity_2 0)
  have transfer : D.univIciIndicatorIdentity β E a γ = L2Filtration.univIci ((NNReal.sqrt 2)⁻¹ • boxSum Finset.univ fun l : Fin 2 =>
      D.weightedFiltration (γ ∘ aevalIdentity_12 p √2) (E' ⟨none, l⟩)) y a := by
    have left : FiniteMassSubmoduleSystem.mapFiltration φ hφ (boxSum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = D.boundedDegreeMembership β fun α => E (some α) := by
      rw [spanIdentity_16]
      exact congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).1)
    have right : FiniteMassSubmoduleSystem.mapFiltration ψ hψ (boxSum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
      rw [spanIdentity_16]
      refine congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).2.trans ?_)
      simpa [boxSum] using D.indicatorIdentityIdentity_3 (hβ α) (hEImpl.ackMembership _) (q := 1) (n := 0) rfl
    rw [univIciIndicatorIdentity, ← (hx none ⟨γ, hγ⟩).1, ← left, measureUnivEq, ← measureUnivEq ψ hψ, right, (hx none ⟨γ, hγ⟩).2]
    simp only [Nat.cast_ofNat]
  obtain ⟨ν, _, Φ, rep⟩ := D.isFiniteMeasureGtIndicatorIdentity hEImpl id (fun j => j.1.elim (γ ∘ aevalIdentity_12 p √2) β)
    (by rintro ⟨_ | α, l⟩; exacts [hr, hβ α])
  have ry : Φ.Rep _ y := repGtSpan _ fun α => rep ⟨some α, 0⟩
  have submatrixInProof : ∀ l : Fin 2, Φ.Rep (fun ω => ω ⟨none, l⟩) (D.weightedFiltration (γ ∘ aevalIdentity_12 p √2) (E' ⟨none, l⟩)) := fun l => rep ⟨none, l⟩
  have r₀ := submatrixInProof 0
  have r₁ := submatrixInProof 1
  have sumMembership_55 := repGtSpan Finset.univ submatrixInProof
  have two : (boxSum Finset.univ fun l : Fin 2 => D.weightedFiltration (γ ∘ aevalIdentity_12 p √2) (E' ⟨none, l⟩)) =
      D.weightedFiltration (γ ∘ aevalIdentity_12 p √2) (E' ⟨none, 0⟩) ⊞₂ D.weightedFiltration (γ ∘ aevalIdentity_12 p √2) (E' ⟨none, 1⟩) :=
    L2Filtration.Flat.isomorphicImpl (by simpa only [Fin.sum_univ_two] using sumMembership_55) (Φ.add r₀ r₁)
  have supportIdentity : conePairing (D.weightedFiltration (γ ∘ aevalIdentity_12 p √2) (E' ⟨none, 0⟩)) (D.weightedFiltration (γ ∘ aevalIdentity_12 p √2) (E' ⟨none, 1⟩)) = 0 :=
    D.matrixEqZero_20 hr hEImpl (i := fun _ : Unit => ⟨none, 1⟩) (by simp)
      (((D.eqv _ hr).aevalEqU (hEImpl.ackMembership _)).mono fun _ _ e => congrFun e ())
  rw [transfer, two, L2Filtration.Flat.univIciIdentity (Φ.add r₀ r₁) ry, D.indicatorIdentityIdentity_4 hr (hEImpl.ackMembership _) hEImpl.1 (D.submoduleMatrixGtIndicatorIdentity hr hEImpl _)
    (xEqZero.mono fun _ _ e => funext fun α => congrFun e _) supportIdentity (D.matrixEqZero_20 hr hEImpl (by simp) xEqZero) r₀ r₁ ry]
  have e₀ := D.hEActEqEq hβ hE a hr (valuationIdentity_2 0)
  have e₁ := D.hEActEqEq hβ hE a hr (valuationIdentity_2 1)
  change _ = _ * (D.univIciIndicatorIdentity β (fun o => E' (i 0 o)) a _ + D.univIciIndicatorIdentity β (fun o => E' (i 1 o)) a _)
  rw [← e₀, ← e₁, NNReal.coe_inv, inv_pow, ← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_ofNat]
  ring

omit hβ in
private theorem indicatorIdentityEqReal {I : Set ℝ} (hI : MeasurableSet I) :
    radius (D.weightedFiltration (I.indicator 1) (E none)) ^ 2 = D.m.real I := by
  have coneAckMembershipNe : IsBoundedWeight p (I.indicator 1) := (IsBoundedWeight.const 1).indicatorInProof hI
  rw [← matrixEqPow, D.lowIdentity coneAckMembershipNe coneAckMembershipNe (hE.ackMembership none), ← integral_indicator_one hI]
  congr 1
  ext μ
  by_cases hμ : μ ∈ I <;> simp [hμ]

theorem indicatorEqStep (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.univIciIndicatorIdentity β E a (I.indicator 1) = val ((D.boundedDegreeMembership β fun α => E (some α)).step a) * D.m.real I := by
  have := D.isFiniteMeasureInProof
  have coneAckMembershipNe : ∀ {I : Set ℝ}, MeasurableSet I → IsBoundedWeight p (I.indicator 1) := (IsBoundedWeight.const 1).indicatorInProof
  have le : ∀ I, MeasurableSet I → D.univIciIndicatorIdentity β E a (I.indicator 1) ≤ D.m.real I := fun I hI =>
    (L2Filtration.univIciLePow _ _ _).trans_eq (D.indicatorIdentityEqReal hE hI)
  obtain ⟨ν, _, hν⟩ := realIdentity_4 D.m (fun I => D.univIciIndicatorIdentity β E a (I.indicator 1))
    (fun _ _ => L2Filtration.univIciNonneg _ _ _) le fun I I' hI hI' hd => by
      rw [Set.indicator_union_of_disjoint hd, ← D.addIdentity_331 hβ hE a (coneAckMembershipNe hI) (coneAckMembershipNe hI') fun μ => by
        rw [← Set.inter_indicator_mul, hd.inter_eq, Set.indicator_empty]]
      rfl
  have total := hν _ .univ
  rw [Set.indicator_univ, D.stepIdentity_59 hβ hE] at total
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, val ((D.boundedDegreeMembership β fun α => E (some α)).step a) = s := ⟨⟨_, CompleteRankLattice.padicValRatNonneg _⟩, rfl⟩
  rw [hs] at total ⊢
  rw [← hν I hI]
  rcases eq_or_ne s 0 with rfl | h0
  · exact le_antisymm ((measureReal_mono I.subset_univ).trans_eq (by simpa using total))
      (by simp)
  have supp : ν (Set.Ico 1 (p : ℝ))ᶜ = 0 := (measureReal_eq_zero_iff).1 (le_antisymm (by
    rw [hν _ measurableSet_Ico.compl]
    exact (le _ measurableSet_Ico.compl).trans_eq ((measureReal_eq_zero_iff).2 D.icoEqZero)) measureReal_nonneg)
  have inv : ν.map (aevalIdentity_12 p √2) = ν := Measure.ext fun I hI => (measureReal_eq_measureReal_iff).1 (by
    rw [map_measureReal_apply (measurableAevalIdentity _) hI, hν _ (measurableAevalIdentity _ hI), hν _ hI,
      ← D.aevalIdentityIdentity_57 hβ hE a (coneAckMembershipNe hI)]
    rfl)
  have eq := mEqMeasure hp (s⁻¹ • ν) (by rw [Measure.smul_apply, supp, _root_.smul_zero])
    (by rw [measureReal_nnreal_smul_apply, total, NNReal.coe_inv, inv_mul_cancel_left₀ (NNReal.coe_ne_zero.2 h0)])
    (by rw [Measure.map_smul _ (measurableAevalIdentity _).aemeasurable, inv])
  rw [D.measureIdentity_2 hp, ← eq, measureReal_nnreal_smul_apply, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

private theorem stepIdentity_56 (hp : 3 ≤ p) (f : SimpleFunc ℝ ℝ≥0) :
    D.univIciIndicatorIdentity β E a f = val ((D.boundedDegreeMembership β fun α => E (some α)).step a) * radius (D.weightedFiltration f (E none)) ^ 2 := by
  induction f using SimpleFunc.induction with
  | @const c I hI =>
    have e : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) = c • I.indicator 1 := by
      ext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    have coneAckMembershipNe : IsBoundedWeight p (I.indicator 1) := (IsBoundedWeight.const 1).indicatorInProof hI
    rw [e, D.powIdentity_171 hβ hE a coneAckMembershipNe, D.smul coneAckMembershipNe (hE.ackMembership none), valuationIdentity_3, mul_pow, D.indicatorIdentityEqReal hE hI,
      D.indicatorEqStep hβ hE a hp hI]
    ring
  | @add f g hd hf hg =>
    have pf : IsBoundedWeight p f := measurableFiniteRange f
    have subringInProof_22 : IsBoundedWeight p g := measurableFiniteRange g
    have zero : ∀ μ, f μ * g μ = 0 := fun μ => by
      by_contra h
      exact Set.disjoint_left.1 hd (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
    rw [SimpleFunc.coe_add, D.addIdentity_331 hβ hE a pf subringInProof_22 zero, hf, hg, D.add pf subringInProof_22 (hE.ackMembership none), powEqMatrix,
      D.lowIdentity pf subringInProof_22 (hE.ackMembership none)]
    simp only [← NNReal.coe_mul, zero, NNReal.coe_zero, integral_zero]
    ring

theorem stepIdentity_17 (hp : 3 ≤ p) (hγ : IsBoundedWeight p γ) :
    D.univIciIndicatorIdentity β E a γ = val ((D.boundedDegreeMembership β fun α => E (some α)).step a) * radius (D.weightedFiltration γ (E none)) ^ 2 := by
  have := D.isFiniteMeasureInProof
  obtain ⟨f, hf⟩ := hγ.simpleFuncGeTendsto D.icoEqZero
  have isOpenMemTarget : Tendsto (fun n => dist (D.weightedFiltration (f n) (E none)) (D.weightedFiltration γ (E none))) atTop (𝓝 0) := by
    simpa only [← D.distEqSubmodule (measurableFiniteRange _) hγ (hE.ackMembership none), Real.sqrt_sq dist_nonneg, Real.sqrt_zero]
      using hf.sqrt
  have hTendstoGtLam_3 : Tendsto (fun n => √(D.univIciIndicatorIdentity β E a (f n))) atTop (𝓝 √(D.univIciIndicatorIdentity β E a γ)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => D.distIndicatorIdentity hβ hE a (measurableFiniteRange _) hγ) isOpenMemTarget)
  have hTendstoIffDistTendstoZeroIdentity_2 := ((((tendsto_iff_dist_tendsto_zero.2 isOpenMemTarget).dist (tendsto_const_nhds (x := 0))).pow 2).const_mul
    (val ((D.boundedDegreeMembership β fun α => E (some α)).step a))).sqrt
  simp only [D.stepIdentity_56 hβ hE a hp] at hTendstoGtLam_3
  exact (Real.sqrt_inj (L2Filtration.univIciNonneg _ _ _) (mul_nonneg (CompleteRankLattice.padicValRatNonneg _) (sq_nonneg _))).1
    (tendsto_nhds_unique hTendstoGtLam_3 hTendstoIffDistTendstoZeroIdentity_2)
end PrimeDigitModel

end ArithmeticProofFramework.ResidueGeometry
