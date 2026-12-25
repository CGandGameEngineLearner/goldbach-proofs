module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.FinUniv
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.InrNeInlInlNeInr

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

namespace DistGtValuationSubringFilterDepth
variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)
theorem infUniv (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valuationSubringInProof.inf u).SubringLamCondition R) {w w' : ℕ → ℝ}
    (hw : R.FilterLogCondition w) (hw' : R.FilterLogCondition w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toConeActMulActionDepthData.MatrixTranslateIsSymmPhaseCases (.inf u) Set.univ w w' := by
  intro σ _ _ Z z α γ x hNeInProof hZImpl hα hγ _ hx
  subst hα hγ
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => x (α, j), fun j => x (γ, j)]
  rw [valuationSubringInProof.finInf, one_smul]
  refine dist_le_zero.1 (W.toConeActMulActionDepthData.distLeE_2 h _ _ 0
    √(∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨C, -, -, hC⟩ := UltrafilterFilterAtTopUniformOnData.elimGt_3 hZImpl.1 fun k : Fin m × Fin 2 => UltrafilterLamPlaceClsData.logInProof_73 hw hw' h2 k.2
  have hElimGt : R.LocMeasureCondition_2 (Sum.elim Z C) _ := hC (fun β _ v => v β) z hZImpl
  have hUpdateIdentity_2 := UltrafilterLamPlaceClsData.updateInProof_4 hElimGt (Sum.inl_injective.ne hNeInProof) (by
    filter_upwards [h2, UltrafilterLamPlaceClsData.logNonneg_10] with i h₁ h₂
    change z γ i + Real.log (R.J i) ≤ z α i
    linarith [Real.log_natCast_nonneg (u i)])
  have evalEqZero_3 := ConeActMulActionDepthData.FamImpl.famInProof_2 hElimGt
  have instFam := ConeActMulActionDepthData.FamImpl.famInProof_2 hUpdateIdentity_2
  have clean := @W.univInProof_4 R a b c hn _ h (h.2.2 u rfl)
  refine ⟨_, inferInstance, _, _, UltrafilterLamPlaceClsData.ext m x, UltrafilterLamPlaceClsData.ext m x, UltrafilterLamPlaceClsData.mvPolynomialIffAeval_2 σ y, UltrafilterLamPlaceClsData.mvPolynomialIffAeval_2 σ y, instFam, evalEqZero_3,
    clean _ _ hUpdateIdentity_2 fun _ => trivial, clean _ _ hElimGt fun _ => trivial, ?_, UltrafilterLamPlaceClsData.inlIdentity_28 _ evalEqZero_3 x,
    UltrafilterLamPlaceClsData.updateIdentity_11 _ evalEqZero_3 instFam y, fun l => ?_, fun l l' e => ?_, fun l => dist_le_zero.2 ?_⟩
  · rw [UltrafilterLamPlaceClsData.inlIdentity_28 _ instFam, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [MetricSpaceZeroMulActionCombClass.powEqFinrank, UltrafilterLamPlaceClsData.matrixEqMin_10 _ instFam, ite_eq_left rfl]
  · exact (UltrafilterLamPlaceClsData.matrixEqMin_10 _ instFam y l l').trans (ite_eq_right e)
  · refine UltrafilterLamPlaceClsData.infIdentity_4 W hn h (UltrafilterLamPlaceClsData.elimGtLog hNeInProof h1 h2 l) hElimGt ?_ (fun j => ?_) fun j => ?_
    · simpa [UltrafilterLamPlaceClsData.ext, UltrafilterLamPlaceClsData.mvPolynomialIffAeval_2, y] using hx
    · simp [UltrafilterLamPlaceClsData.ext, UltrafilterLamPlaceClsData.mvPolynomialIffAeval_2, y]
    · simp [UltrafilterLamPlaceClsData.ext, UltrafilterLamPlaceClsData.mvPolynomialIffAeval_2, y]
theorem univInProof_8 (hn : 0 < R.n) {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) {w w' : ℕ → ℝ} (hw : R.FilterLogCondition w)
    (hw' : R.FilterLogCondition w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toConeActMulActionDepthData.MatrixTranslateIsSymmPhaseCases 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.finUniv hn h hd hw hw' h1 h2
  | inf u => exact W.infUniv hn h hw hw' h1 h2
end DistGtValuationSubringFilterDepth

end ArithmeticProofFramework.Ultralimits
