module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.PrimeDigitModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.AevalIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ExpAddCircle
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ExistsSub
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense]

omit [W.IsDense] in
private theorem exists_etaleChart (D : PrimeDigitModel W) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod p}
    (hE : IsUniformLocal fun ω α => E α ω) {n : σ → ℕ} (hn : Function.Injective n) :
    ∃ g : mixedRenamingGroup, ∀ γ, IsBoundedWeight p γ → ∀ α, g • D.weightedFiltration γ (coordVar p (n α)) = D.weightedFiltration γ (E α) := by
  have names := coordGt (Fact.out : p.Prime).two_le ⟨n, hn⟩
  obtain ⟨g, hg⟩ := conj' names.1 hE.1 fun c => (names.2 c).trans (hE.2 c).symm
  exact ⟨g, fun γ hγ α => (D.eqv γ hγ g _ ((iffCardSubmoduleIndep.1 names).1 α)).trans
    (congrArg _ (funext fun ω => congrFun (congrFun hg ω) α))⟩

set_option linter.unusedSectionVars false in
theorem PrimeDigitModel.existsSubalgebraAlgebraicIndependent (D : PrimeDigitModel W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → MixedSampleSpace → ZMod p} {E' : (Σ α, Fin (q α)) → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω α => E α ω)
    (hEImpl : IsUniformLocal fun ω a => E' a ω) : ∃ (M₀ : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleSystem.Hom W.M.toSubmoduleSystem)
      (hφ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
      (hψ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (ψ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // IsBoundedWeight p γ} → M₀.F), L2Filtration.TopComapBoundConstData x x' ∧ ∀ α γ,
        FiniteMassSubmoduleSystem.mapFiltration φ hφ (x (α, γ)) = D.weightedFiltration γ.1 (E α) ∧ FiniteMassSubmoduleSystem.mapFiltration ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => D.weightedFiltration (γ.1 ∘ aevalIdentity_12 p √(q α)) (E' ⟨α, l⟩) := by
  obtain ⟨s, hs⟩ := DisjointLeftFactTheory.existsExistsInjectiveNatPair σ
  obtain ⟨t, ht⟩ := DisjointLeftFactTheory.existsExistsInjectiveNatPair (Σ α, Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, h⟩ := DisjointLeftFactTheory.existsSub_3 hq hs ht D
  obtain ⟨g, hg⟩ := exists_etaleChart D hE hs.injectiveAlgebraMap
  obtain ⟨g', hg'⟩ := exists_etaleChart D hEImpl ht.injectiveAlgebraMap
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.rank_act g Unit _).trans (hφ S),
    fun S => (W.rank_act g' Unit _).trans (hψ S), x, x', comm, fun α γ => ⟨?_, ?_⟩⟩
  · exact (congrArg (g • ·) (h α γ).1).trans (hg _ γ.2 α)
  · refine (congrArg (g' • ·) (h α γ).2).trans ?_
    have pos : 0 < √(q α) := Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α))
    simp only [smul_comm g', spanIdentity_2, hg' _ (DisjointLeftFactTheory.aevalIdentity_72 γ.2 pos)]
theorem mEqMeasure (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (aevalIdentity_12 p √2) = m) : m = logMeasure p :=
  DisjointLeftFactTheory.mEqMeasure_2 hp m h0 h1 h

private theorem coordInProof_17 (n : ℕ) : IsUniformLocal (coordVar p n) :=
  (iffCardSubmoduleIndep.1 (coordGt (Fact.out : p.Prime).two_le ⟨fun _ : Unit => n, fun _ _ _ => rfl⟩)).1 ()
private theorem coordGt_2 : IsUniformLocal fun ω (l : Fin 2) => coordVar p l ω :=
  coordGt (Fact.out : p.Prime).two_le Fin.valEmbedding

private theorem spanEqIntegral (D : PrimeDigitModel W) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) :
    radius (boxSum Finset.univ fun l : Fin 2 => D.weightedFiltration γ (coordVar p l)) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat coordGt_2
  have supportIdentity : conePairing (D.weightedFiltration γ (coordVar p 0)) (D.weightedFiltration γ (coordVar p 1)) = 0 := by
    have := (D.B DisjointLeftFactTheory.all).matrixEqZero_7 hγ hγ (DisjointLeftFactTheory.linearIndependentZMod_3 zero_ne_one)
    rwa [D.link _ _ _ hγ (valueNeZero_3 _), D.link _ _ _ hγ (valueNeZero_3 _), e, e, finsuppEqCoord, finsuppEqCoord] at this
  have sumMemSubmodule_2 : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
  rw [flat.spanIdentity_6 zero_ne_one fun l => mem γ l hγ, sumMemSubmodule_2, spanEqZero, boxEqTop, powEqMatrix, ← matrixEqPow, ← matrixEqPow,
    D.lowIdentity hγ hγ (coordInProof_17 _), D.lowIdentity hγ hγ (coordInProof_17 _)]
  exact (congrArg (_ + 2 * ·) supportIdentity).trans (by ring)

private theorem integralEqAevalIdentity_2 (D : PrimeDigitModel W) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) :
    ∫ μ, (γ μ * γ μ : ℝ) ∂D.m = ∫ μ, (γ (aevalIdentity_12 p √2 μ) * γ (aevalIdentity_12 p √2 μ) : ℝ) ∂D.m := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, h⟩ := D.existsSubalgebraAlgebraicIndependent (fun _ : Unit => 2) (fun _ => two_pos) (E := fun _ => coordVar p 0)
    (E' := fun a => coordVar p a.2) ((coordInProof_17 0).comp (uniqueApplySymmApply (Equiv.funUnique Unit _).symm))
    (coordGt_2.comp (uniqueApplySymmApply ((Equiv.uniqueSigma fun _ : Unit => Fin 2).symm.arrowCongr (Equiv.refl _))))
  have e := congrArg (· ^ 2) ((coneIdentity_4 φ hφ (x ((), ⟨γ, hγ⟩))).trans (coneIdentity_4 ψ hψ _).symm)
  rw [(h () ⟨γ, hγ⟩).1, (h () ⟨γ, hγ⟩).2] at e
  simp only [Nat.cast_ofNat] at e
  rw [← matrixEqPow, D.lowIdentity hγ hγ (coordInProof_17 0), valuationIdentity_3, mul_pow, spanEqIntegral D (DisjointLeftFactTheory.aevalIdentity_72 hγ (by positivity))] at e
  simpa using e

theorem PrimeDigitModel.measureIdentity_2 (D : PrimeDigitModel W) (hp : 3 ≤ p) : D.m = logMeasure p := by
  obtain ⟨fin, supp, mass⟩ := D.isFiniteMeasureEqReal
  refine mEqMeasure hp D.m supp mass (Measure.ext fun A hA => ?_)
  have sq : ∀ μ, ((A.indicator fun _ => (1 : ℝ≥0)) μ * (A.indicator fun _ => (1 : ℝ≥0)) μ : ℝ) =
      A.indicator 1 μ := fun μ => by by_cases h : μ ∈ A <;> simp [h]
  have := integralEqAevalIdentity_2 D ((IsBoundedWeight.const 1).indicatorInProof hA)
  simp only [sq] at this
  rw [integral_indicator_one hA] at this
  rw [Measure.map_apply (DisjointLeftFactTheory.measurableAevalIdentity _) hA, ← measureReal_eq_measureReal_iff, this,
    ← integral_indicator_one (DisjointLeftFactTheory.measurableAevalIdentity _ hA)]
  rfl

end ArithmeticProofFramework.ResidueGeometry
