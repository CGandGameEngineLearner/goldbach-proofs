module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.SubgroupZMod
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.AtTopMeasureCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.ComputableSizedCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingPosTheory
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel PerfectRingInftyTheory PerfectRingInfiniteTheory
variable {ι : Type} (𝒢 : ι → PointHyperplaneModel a) {X : PointHyperplaneModel a}

structure SubalgebraEndTopIntIdemData {η ε : ℝ} (Φ : ZModTailDistSigData X η) (Φ' : ZModTailDistSigData X ε) (D : FiniteMassSubmoduleSystem.LaxHom M M) : Prop where
  H₀ : Φ'.H₀ = D.mapFiltration Φ.H₀
  fix : ∀ x, (∀ i, (𝒢 i).IsBalancedAt 0 x) → D.mapFiltration x = x
  intermediateFieldAlgebraicNumbers : ∀ δ, Φ.DerivationIntermediateFieldCondition δ → Φ'.DerivationIntermediateFieldCondition δ
variable {𝒢}
namespace SubalgebraEndTopIntIdemData
variable {η η' ε : ℝ} {Φ : ZModTailDistSigData X η} {Φ₁ : ZModTailDistSigData X η'} {Φ' : ZModTailDistSigData X ε} {D D' : FiniteMassSubmoduleSystem.LaxHom M M}
theorem reflImpl (Φ : ZModTailDistSigData X η) : SubalgebraEndTopIntIdemData 𝒢 Φ Φ (SubAppZModLeComapData.reflImpl a).valueNonnegPolynomialLe.toLaxHom := ⟨rfl, fun _ _ => rfl, fun _ h => h⟩
theorem trans (h : SubalgebraEndTopIntIdemData 𝒢 Φ Φ₁ D) (h' : SubalgebraEndTopIntIdemData 𝒢 Φ₁ Φ' D') : SubalgebraEndTopIntIdemData 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀, FiniteMassSubmoduleSystem.LaxHom.subAppEq]
  fix x hx := by rw [FiniteMassSubmoduleSystem.LaxHom.subAppEq, h.fix x hx, h'.fix x hx]
  intermediateFieldAlgebraicNumbers δ hδ := h'.intermediateFieldAlgebraicNumbers δ (h.intermediateFieldAlgebraicNumbers δ hδ)
variable (h : SubalgebraEndTopIntIdemData 𝒢 Φ Φ' D)
include h
theorem matrixNonpos {x : M.F} (hx : ∀ i, (𝒢 i).IsBalancedAt 0 x) (y : M.F) : conePairing y x ≤ conePairing (D.mapFiltration y) x := by
  simpa only [h.fix x hx] using matrixBound_10 D y x
theorem distLeMul_8 {x x' : M.F} (hx : ∀ i, (𝒢 i).IsBalancedAt 0 x ∧ (𝒢 i).IsBalancedAt 0 x') :
    polynomialMvPolynomial_2 x x' Φ'.H₀ ≤ polynomialMvPolynomial_2 x x' Φ.H₀ := by
  rw [polynomialMvPolynomial_2, polynomialMvPolynomial_2, h.H₀]
  linarith [h.matrixNonpos (fun i => (hx i).1) Φ.H₀, h.matrixNonpos (fun i => (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, Compatible X (𝒢 i)) (hV : polynomialMvPolynomial_2 X.V X.V' Φ.H₀ ≤ 0) : Φ'.sig = D.mapFiltration Φ.sig := by
  have V := h.fix X.V fun i => (topStep (hc i)).1
  have V' := h.fix X.V' fun i => (topStep (hc i)).2
  have comapBoundZeroLeOneLe := matrixIdentity_36 D (by rw [V, V']; exact X.zeroNeOneSub) (X.zeroNeOneSub.comapBoundHA (neg_nonpos.1 hV))
  rw [ZModTailDistSigData.sig, ZModTailDistSigData.sig, antisymmMatrixBoundEq D (by rw [matrixEq, matrixIdentity_2, matrixIdentity_2, comapBoundZeroLeOneLe.2.2]), matrixEq, V',
    h.H₀]
end SubalgebraEndTopIntIdemData

variable [IsAlgClosed K] (hM : M.mass = 1) (hc : ∀ i, Compatible X (𝒢 i))
include hM hc
theorem existsCutSmall (i : ι) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : ZModTailDistSigData X η,
    ∃ (Φ' : ZModTailDistSigData X ε) (D : FiniteMassSubmoduleSystem.LaxHom M M), SubalgebraEndTopIntIdemData 𝒢 Φ Φ' D ∧ polynomialMvPolynomial_2 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := ZModTailDistSigData.pderivEqAeval hM X hε
  obtain ⟨κ, small, hκ⟩ := ((toSubmoduleBound_3 (E := fun κ => 2 * κ * (radius X.onePointInfty_3 + ε)) (by fun_prop) (by simp)
    hδ).and self_mem_nhdsWithin).exists
  have hκ : 0 < κ := hκ
  have cellInProof : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j, hj⟩ := (cellInProof.eventually (eventually_le_nhds (half_pos hκ))).exists
  obtain ⟨ϱ, hLamBound_3⟩ := ((L2Filtration.tendstoGtDist_2 ((𝒢 i).f 0)).eventually (eventually_le_nhds (half_pos hκ))).exists
  have valuationBound_2 := supportMonomialTop hM (𝒢 i) j (θ := 0) ⟨le_rfl, zero_lt_one⟩ ϱ
  set c := supportMonomial_3 p (𝒢 i).antipodal j 0 ϱ
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, intermediateFieldAlgebraicNumbers⟩ := cut Φ c valuationBound_2.inv fun n _ =>
    ⟨valuationBound_2.comapBound _ (eqOrNeInl (hc i) n).1, valuationBound_2.comapBound _ (eqOrNeInl (hc i) n).2⟩
  refine ⟨Φ', c.valueNonnegPolynomialLe, ⟨hH _, fun x hx => yIdentity_11 c (valuationBound_2.comapBound x (hx i)), intermediateFieldAlgebraicNumbers⟩, ?_⟩
  have comapBoundZeroLeOneLe : L2Filtration.PairingsCancelOnSteps c.z c.z' Φ'.H₀ := by
    rw [ZModTailDistSigData.H₀, hH]
    exact fun _ => c.topIntSub _
  refine (valuationBound_2.distLeMul_8 comapBoundZeroLeOneLe).trans (le_trans ?_ small)
  gcongr
  · exact valueNonneg _
  · linarith
  · exact addBound_189 Φ'
theorem existsSubalgebraEndSubmoduleSystem (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ Φ : ZModTailDistSigData X η, ∃ (Φ' : ZModTailDistSigData X ε) (D : FiniteMassSubmoduleSystem.LaxHom M M), SubalgebraEndTopIntIdemData 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, polynomialMvPolynomial_2 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, .reflImpl Φ, by simp⟩⟩
  | cons i s _ ih =>
    obtain ⟨η₁, hη₁, last⟩ := existsCutSmall hM hc i hε hδ
    obtain ⟨η, hη, first⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, cut, small⟩ := first Φ
    obtain ⟨Φ', D', hFilterIff, qNeAeval⟩ := last Φ₁
    refine ⟨Φ', _, cut.trans hFilterIff, (Finset.forall_mem_cons _ _).2 ⟨qNeAeval, fun k hk => ?_⟩⟩
    exact (hFilterIff.distLeMul_8 fun m => eqOrNeInl (h k m) 0).trans (small k hk)

end ArithmeticProofFramework.ResidueGeometry.PerfectRingPosTheory
