module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.EventuallyLeConstBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.InfIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

open ConeActMulActionDepthData

private theorem logLeExp_2 {R : UltrafilterFilterAtTopUniformOnData} {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hw : R.FilterLogCondition w) (hw' : R.FilterLogCondition w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.FilterLogCondition (fun i => w' i + 2 * Real.log (R.J i)) ∧
      R.FilterLogCondition (fun i => w' i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (w' i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  have hJImpl := (UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R)).eventually_ge_atTop 1
  have logBound_33 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) ∧ 0 ≤ Real.log (u i) :=
    hJImpl.mono fun i hi => ⟨Real.log_nonneg hi, Real.log_natCast_nonneg _⟩
  refine ⟨AsymptoticsUpdateTheory.filterUpwardsHw hw hw' ?_, AsymptoticsUpdateTheory.filterUpwardsHw hw hw' ?_, ?_, ?_⟩
  · filter_upwards [logBound_33, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [logBound_33, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [hJImpl, logBound_33, h2] with i h₁ h₀ h₂
    nth_rw 1 [← Real.exp_log (one_pos.trans_le h₁)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · filter_upwards [hJImpl, hu, logBound_33, h2] with i h₁ hu h₀ h₂
    rw [← Real.exp_log (one_pos.trans_le h₁), ← Real.exp_log (x := u i) (by positivity), ← Real.exp_add,
      ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

namespace DistGtValuationSubringFilterDepth
variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)
theorem updateIdentity_12 (hn : 0 < R.n) {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → submoduleProjectiveVarieties} {z} (hZImpl : R.LocMeasureCondition_2 Z z) {α γ : σ} (hNeInProof : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.FilterLogCondition fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.natDegreeIdentity (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := AsymptoticsUpdateTheory.isCMConditionGt hZImpl hNeInProof h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact AsymptoticsUpdateTheory.finIdentity_4 W hn h hZImpl hNeInProof hP hw
  | inf u => exact AsymptoticsUpdateTheory.infIdentity_3 W hn h hZImpl hNeInProof hP hw

private theorem finIdentity_6 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valuationSubringInProof.fin u).SubringLamCondition R) (hd : 0 < (valuationSubringInProof.fin u).depth R) {σ : Type}
    [Fintype σ] [DecidableEq σ] {V : σ → submoduleProjectiveVarieties} {v} (hV : R.LocMeasureCondition_2 V v) {α γ ξ : σ} (hNeInProof_3 : α ≠ γ) (hNeInProof_15 : α ≠ ξ)
    (hNeInProof_21 : ξ ≠ γ) (hξ : v ξ = fun i => v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) (statement_eq_proof_type : ∀ j, w (ξ, j) = w (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + coeffEqSupport u • V γ)) w) = W.ν (.fin u) (W.K V w) := by
  obtain ⟨-, hLevels_2, hLevels_5, hLevels_3⟩ := logLeExp_2 (u := u) h.1 (hV.2.1 α) (hV.2.1 γ) h2
  have hx : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ v γ i := h1.mono fun i hi => ⟨congrFun hξ i, hi⟩
  have hLogIdentity_344 : R.FilterLogCondition fun i => v ξ i + Real.log (u i) := by rwa [hξ]
  have hw' : SubMembershipCondition (fun j => w (ξ, j)) fun j => w (γ, j) := by simpa only [statement_eq_proof_type] using hw
  have levels : ∀ l, subMembership (fun j => w (α, j)) l ≤ subMembership (fun j => w (ξ, j)) l := fun l => by simp only [statement_eq_proof_type, le_rfl]
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : uniformOnInProof) i ≠ 0 := by simp
  have hUpdateIdentity_6 := AsymptoticsUpdateTheory.updateInProof hV hNeInProof_15 (χ := -1) (by simpa [hξ] using hLevels_5)
  have hUpdateIdentity_7 := AsymptoticsUpdateTheory.updateInProof hV hNeInProof_3 (χ := coeffEqSupport u) (by simpa using hLevels_3)
  set V₁ := Function.update V α (V α + (-1 : uniformOnInProof) • V ξ) with hV₁
  set V₂ := Function.update V α (V α + coeffEqSupport u • V γ) with hV₂
  have size₁ : R.MeasureUniformOnCondition ((1 : uniformOnInProof) • V α + (-1 : uniformOnInProof) • V ξ) (v α) := by simpa [hV₁] using hUpdateIdentity_6.addGtLog α
  have size₂ : R.MeasureUniformOnCondition (V α + coeffEqSupport u • V γ) (v α) := by simpa [hV₂] using hUpdateIdentity_7.addGtLog α
  have evalEqZero_3 := (FamImpl.famInProof_2 hUpdateIdentity_6).mvPolynomialDvdAeval hNeInProof_21 (β := 1) (χ := coeffEqSupport u) (UltrafilterFilterAtTopUniformOnData.cGt 1) one
    ⟨_, by simpa using (AsymptoticsUpdateTheory.isCMConditionGt (u := u) hUpdateIdentity_6 hNeInProof_21 h.1 hd hx hLogIdentity_344).addGtLog_3 ()⟩
  rw [one_smul] at evalEqZero_3
  set V₃ := Function.update V₁ ξ (V₁ ξ + coeffEqSupport u • V₁ γ) with hV₃
  have sum : (1 : uniformOnInProof) • V₃ α + (1 : uniformOnInProof) • V₃ ξ = V α + coeffEqSupport u • V γ := by
    simp [hV₃, hV₁, hNeInProof_15, hNeInProof_15.symm, hNeInProof_3.symm]
  have last : Function.update V₃ α (V α + coeffEqSupport u • V γ) = Function.update V₂ ξ (V₂ ξ + coeffEqSupport u • V₂ γ) := by
    simp [hV₃, hV₁, hV₂, hNeInProof_15.symm, hNeInProof_3.symm, Function.update_comm hNeInProof_15]
  have hUpdateIdentityIdentity := W.updateIdentity_2 V α ξ 1 (-1) w hNeInProof_15 (FamImpl.famInProof_2 hV).1 hV.cardCompTendsto (UltrafilterFilterAtTopUniformOnData.cGt 1)
    (UltrafilterFilterAtTopUniformOnData.cGt (-1)) one ⟨_, size₁⟩ levels
  have hUpdateIdentityIdentity_2 := W.updateIdentity_2 V₃ α ξ 1 1 w hNeInProof_15 evalEqZero_3.1 evalEqZero_3.2 (UltrafilterFilterAtTopUniformOnData.cGt 1) (UltrafilterFilterAtTopUniformOnData.cGt 1) one
    ⟨_, sum ▸ size₂⟩ levels
  rw [one_smul] at hUpdateIdentityIdentity
  rw [sum, last] at hUpdateIdentityIdentity_2
  calc W.ν (.fin u) (W.K V₂ w) = W.ν _ (W.K (Function.update V₂ ξ (V₂ ξ + coeffEqSupport u • V₂ γ)) w) :=
        (W.updateIdentity_12 hn h hd hUpdateIdentity_7 hNeInProof_21 hx hLogIdentity_344 w hw').symm
    _ = W.ν _ (W.K V₃ w) := by rw [hUpdateIdentityIdentity_2]
    _ = W.ν _ (W.K V₁ w) := W.updateIdentity_12 hn h hd hUpdateIdentity_6 hNeInProof_21 hx hLogIdentity_344 w hw'
    _ = W.ν _ (W.K V w) := by rw [hUpdateIdentityIdentity]

theorem finUniv (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valuationSubringInProof.fin u).SubringLamCondition R) (hd : 0 < (valuationSubringInProof.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.FilterLogCondition w) (hw' : R.FilterLogCondition w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toConeActMulActionDepthData.MatrixTranslateIsSymmPhaseCases (.fin u) Set.univ w w' := by
  intro σ _ _ Z z α γ y hNeInProof hZImpl hα hγ _ hy
  subst hα hγ
  obtain ⟨realInProof_15, -, -, hLevels_3⟩ := logLeExp_2 (u := u) h.1 hw hw' h2
  refine dist_le_zero.1 (W.toConeActMulActionDepthData.distLeE_2 h _ _ 0
    √(∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := UltrafilterFilterAtTopUniformOnData.elimGt_3 hZImpl.1 (w := fun _ : Fin m => fun i => z γ i + 2 * Real.log (R.J i))
    fun _ => realInProof_15
  have hElimGt := hX (fun δ _ x => x δ) z hZImpl
  have hUpdateIdentity_2 := AsymptoticsUpdateTheory.updateInProof hElimGt (α := .inl α) (γ := .inl γ) (by simpa) (χ := coeffEqSupport u) (by simpa using hLevels_3)
  set V := Sum.elim (fun δ i ω => Z δ i ω) X with hV
  set V' := Function.update V (.inl α) (V (.inl α) + coeffEqSupport u • V (.inl γ)) with hV'
  have evalEqZero_3 := FamImpl.famInProof_2 hElimGt
  have instFam := FamImpl.famInProof_2 hUpdateIdentity_2
  let A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun δ => y (δ, p.2)) 0 p.1
  let B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun l p => if p.1 = .inr l then y (α, p.2) else 0
  have hRangeEmbedding : ∀ p : (σ ⊕ Fin m) × Fin R.n, p.1 ∉ Set.range (Function.Embedding.inl : σ ↪ σ ⊕ Fin m) → A p = 0 := by
    rintro ⟨δ | l, j⟩ hp
    exacts [absurd ⟨δ, rfl⟩ hp, rfl]
  have restrict : V' ∘ Function.Embedding.inl = Function.update Z α (Z α + coeffEqSupport u • Z γ) :=
    Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
  refine ⟨σ ⊕ Fin m, inferInstance, V', V, A, A, B, B, instFam, evalEqZero_3, W.univInProof_4 hn h hd _ _ hUpdateIdentity_2 fun _ => trivial,
    W.univInProof_4 hn h hd _ _ hElimGt fun _ => trivial, ?_, W.locLamGt V _ A evalEqZero_3.1 evalEqZero_3.2 hRangeEmbedding, fun l => ?_, fun l => ?_,
    fun l l' hl => ?_, fun l => ?_⟩
  · rw [W.locLamGt V' _ A instFam.1 instFam.2 hRangeEmbedding, restrict]
    rfl
  · rw [W.toConeActMulActionDepthData.iteEqRightIteEqLeftGt instFam (.inr l) fun j => y (α, j), W.toConeActMulActionDepthData.iteEqRightIteEqLeftGt evalEqZero_3 (.inr l) fun j => y (α, j)]
    simp [hV']
  · rw [W.toConeActMulActionDepthData.iteEqRightIteEqLeftGt instFam (.inr l) fun j => y (α, j)]
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [MetricSpaceZeroMulActionCombClass.powEqFinrank, W.toConeActMulActionDepthData.matrixEqMin (FamImpl.famInProof_2 (hUpdateIdentity_2.addGtLog (.inr l))), Fintype.sum_unique]
  · refine (W.toConeActMulActionDepthData.matrixEqMin instFam _ _).trans (Finset.sum_eq_zero fun δ _ => ?_)
    by_cases hδ : δ = .inr l
    · simp [B, hδ, hl]
    · simp [B, hδ]
  · refine (dist_eq_zero.2 (finIdentity_6 W hn h hd hElimGt (α := .inl α) (γ := .inl γ) (ξ := .inr l) (by simpa)
      (by simp) (by simp) rfl h1 h2 ?_ fun j => ?_)).le
    · simpa [A, B] using hy
    · simp [A, B]
end DistGtValuationSubringFilterDepth

end ArithmeticProofFramework.Ultralimits
