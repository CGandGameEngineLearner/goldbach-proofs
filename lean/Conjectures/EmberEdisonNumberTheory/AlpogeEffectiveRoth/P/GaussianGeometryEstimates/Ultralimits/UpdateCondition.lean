module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.ZeroSmulLast
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.DistBound2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

theorem UltrafilterFilterAtTopUniformOnData.LocMeasureCondition_2.monoOfForall {R : UltrafilterFilterAtTopUniformOnData} {σ : Type} [Fintype σ] {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) {α γ : σ}
    (hNeInProof : α ≠ γ) {u : uniformOnInProof}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.MeasureUniformOnCondition (Z α + u • Z γ) (z α) := by
  refine (UltrafilterFilterAtTopUniformOnData.addGt_9 (h.addGtLog α) (V := Z ∘ fun _ : Unit => γ) (fun _ => h.1 γ) (h.measureGtMono α _ fun _ => hNeInProof.symm)
    (fun i v => u i * v ()) ⟨1, ?_⟩).1
  refine UltrafilterFilterAtTopUniformOnData.FilterRealCondition.mono' (h.addGtLog γ).finitePlaceEqFinrank (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
  filter_upwards [hu, UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_gt_atTop 0] with i hi hJImpl
  refine MeasureTheory.measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq, ← not_le] at hω ⊢
  refine fun small => hω ?_
  rw [Int.cast_mul, abs_mul, one_mul, le_div_iff₀' hJImpl, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left small (by positivity)).trans hi

namespace ConeActMulActionDepthData
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R) {𝔭 : valuationSubringInProof} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → submoduleProjectiveVarieties}

def HZCondition (𝔭 : valuationSubringInProof) (x z : W.X) : Prop := ∀ p, W.limUnderAtTop 𝔭 x p + W.limUnderAtTop 𝔭 z p ≤ W.limUnderAtTop 𝔭 (x ⊞ z) p

theorem powBoundInProof_572 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {x z : W.X} {ς : ℝ≥0} (renamingInProof_10 : 0 < ς) (h : W.HZCondition 𝔭 x (ς • z)) :
    W.contDiffAtEqFderiv 𝔭 z x ≤ ς * (idealEqLog z ^ 2 / 2) := by
  have col := h (W.ν 𝔭 x)
  have self := W.powIdentity_77 hWeightedHomogeneousComponent 1 x
  have evalBoundInProof := W.lamLeDist hWeightedHomogeneousComponent (x ⊞ ς • z) (W.ν 𝔭 x) (W.ν 𝔭 0)
  have norm := MetricSpaceZeroMulActionCombClass.hMatrixIdentity x (ς • z)
  rw [one_smul, NNReal.coe_one, one_mul] at self
  rw [W.valueEqZero_54 _ _ hWeightedHomogeneousComponent, W.hDistIdentity_3 _ _ hWeightedHomogeneousComponent] at evalBoundInProof
  rw [← MetricSpaceZeroMulActionCombClass.powEqFinrank, ← MetricSpaceZeroMulActionCombClass.powEqFinrank, ← MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.valuationIdentity_3, MetricSpaceZeroMulActionCombClass.matrixIdentity_90] at norm
  rw [W.natAbsEqMul _ _ _ _ hWeightedHomogeneousComponent, self] at col
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 renamingInProof_10)
  rw [contDiffAtEqFderiv]
  nlinarith [sq_nonneg (idealEqLog (x ⊞ ς • z) - idealEqLog x)]

theorem continuousContinuousId (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hZImpl : FamImpl R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.HZCondition 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.HZCondition 𝔭 (W.K Z a) (W.K Z b) := fun p => by
  have limUnderAtTop : Continuous fun x => W.limUnderAtTop 𝔭 x p := (W.continuousGt_3 hWeightedHomogeneousComponent).comp (continuous_id.prodMk continuous_const)
  have fst := (W.continuousInProof_12 hZImpl).comp (continuous_fst (Y := σ × Fin R.n → ℝ≥0))
  have snd := (W.continuousInProof_12 hZImpl).comp (continuous_snd (X := σ × Fin R.n → ℝ≥0))
  have closed : IsClosed {c : (σ × Fin R.n → ℝ≥0) × (σ × Fin R.n → ℝ≥0) |
      W.limUnderAtTop 𝔭 (W.K Z c.1) p + W.limUnderAtTop 𝔭 (W.K Z c.2) p ≤
        W.limUnderAtTop 𝔭 (W.K Z c.1 ⊞ W.K Z c.2) p} :=
    isClosed_le ((limUnderAtTop.comp fst).add (limUnderAtTop.comp snd))
      (limUnderAtTop.comp (MetricSpaceZeroMulActionCombClass.continuousGt.comp (fst.prodMk snd)))
  exact closure_minimal (s := T ×ˢ T) (fun c hc => h c.1 hc.1 c.2 hc.2 p) closed
    (hT.prod hT (a, b))

theorem rangeInProof_36 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hZImpl : FamImpl R Z) (h : ∀ a b, W.HZCondition 𝔭 (W.K Z a) (W.K Z b)) :
    W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.valueNonneg_101 hWeightedHomogeneousComponent _ _)
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (idealEqLog (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) :=
    ((NNReal.continuous_coe.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ς renamingInProof_10 => W.powBoundInProof_572 hWeightedHomogeneousComponent renamingInProof_10 ?_)
  rw [← W.combIdentityFamEq hZImpl]
  exact h _ _

theorem rangeInProof_61 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {g : ProjectiveVarietiesImpl} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z))) : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg, ← hg, W.subgroupEquivMatrixIdentityEq hWeightedHomogeneousComponent]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

theorem rangeInProof_37 (hZImpl : FamImpl R Z) (e : τ ≃ σ) (h : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z))) :
    W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K (Z ∘ e))) := by
  have sub : Set.range (W.K (Z ∘ e)) ⊆ Set.range (W.K Z) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fun p => a (e.symm p.1, p.2), by simpa using (W.toEmbeddingAbsurdGt hZImpl e fun p => a (e.symm p.1, p.2)).symm⟩
  exact fun x hx z hz => h x (sub hx) z (sub hz)

theorem rangeInProof_48 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {z} (hZImpl : R.LocMeasureCondition_2 Z z) (hZ' : R.LocMeasureCondition_2 Z' z)
    (h : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z))) : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.fderivIdentity hZImpl.1 hZ'.1 (hZImpl.monoValueNonneg hZ')
  exact W.rangeInProof_61 hWeightedHomogeneousComponent (hg (fun α _ v => v α) fun α => ⟨_, hZImpl.addGtLog α⟩) h

theorem famInProof_22 {Z : Fin 2 → submoduleProjectiveVarieties} {z} (hZImpl : R.LocMeasureCondition_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : FamImpl R ![Z 0 + Z 1, Z 0] := by
  have size : R.MeasureUniformOnCondition (Z 0 + (1 : uniformOnInProof) • Z 1) (z 0) := hZImpl.monoOfForall zero_ne_one (by simpa using hz)
  have mvPolynomialDvdAeval := (FamImpl.famInProof_2 hZImpl).mvPolynomialDvdAeval (α := 1) (γ := 0) one_ne_zero (β := 1) (χ := 1) (UltrafilterFilterAtTopUniformOnData.cGt 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by rwa [add_comm, one_smul _ (Z 0)]⟩
  convert mvPolynomialDvdAeval.comp (Equiv.swap 0 1).toEmbedding using 1
  funext α
  fin_cases α <;> simp [add_comm]

theorem rangeInProof_46 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {Z Z' : Fin 2 → submoduleProjectiveVarieties} {z} (hZImpl : R.LocMeasureCondition_2 Z z) (hZ' : R.LocMeasureCondition_2 Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.fderivIdentity hZImpl.1 hZ'.1 (hZImpl.monoValueNonneg hZ')
  have form : ∀ Y : Fin 2 → submoduleProjectiveVarieties, (fun γ i ω => ![fun _ v => v 0 + v 1, fun _ (v : Fin 2 → ℤ) => v 0] γ i
      fun α => Y α i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext γ
    fin_cases γ <;> rfl
  have move := hg ![fun _ v => v 0 + v 1, fun _ v => v 0] (by
    simpa only [fun γ => congrFun (form Z) γ] using (famInProof_22 hZImpl hz).1)
  rw [form, form] at move
  exact W.rangeInProof_61 hWeightedHomogeneousComponent move h

section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : uniformOnInProof}

def UpdateCondition_3 (𝔭 : valuationSubringInProof) (u : uniformOnInProof) (Z : σ → submoduleProjectiveVarieties) (α γ : σ) : Prop :=
  ∀ a, SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)

theorem FamImpl.famUpdate (hZImpl : FamImpl R Z) (hNeInProof : α ≠ γ) (hs : ∃ y, R.MeasureUniformOnCondition (Z α + u • Z γ) y) :
    FamImpl R (Function.update Z α (Z α + u • Z γ)) := by
  simpa only [one_smul] using hZImpl.mvPolynomialDvdAeval hNeInProof (β := 1) (χ := u) (UltrafilterFilterAtTopUniformOnData.cGt 1) (.of_forall fun _ => one_ne_zero)
    (by simpa only [one_smul] using hs)

omit [DecidableEq σ] in
theorem sqEqSqDistNonnegEq (hZImpl : FamImpl R Z) (hZ' : FamImpl R Z') (a) : idealEqLog (W.K Z' a) = idealEqLog (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.powEqFinrank, W.matrixEqMin hZImpl, W.matrixEqMin hZ']

theorem updateCondition_3 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hZImpl : FamImpl R Z) (hNeInProof : α ≠ γ) (hs : ∃ y, R.MeasureUniformOnCondition (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | SubMembershipCondition (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.UpdateCondition_3 𝔭 u Z α γ := fun _ ha => by
  have ν : Continuous (W.ν 𝔭) := (LipschitzWith.mk_one fun x y => W.hDistBound 𝔭 x y hWeightedHomogeneousComponent).continuous
  have closed : IsClosed {a : σ × Fin R.n → ℝ≥0 |
      W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)} :=
    isClosed_eq (ν.comp (W.continuousInProof_12 (hZImpl.famUpdate hNeInProof hs)))
      (ν.comp (W.continuousInProof_12 hZImpl))
  exact closure_minimal (s := T) (fun a ha => h a ha) closed (hT ha)

theorem updateCondition (hZImpl : FamImpl R Z) (e : τ ≃ σ) {α γ : τ} (hNeInProof : α ≠ γ)
    (hs : ∃ y, R.MeasureUniformOnCondition (Z (e α) + u • Z (e γ)) y) (h : W.UpdateCondition_3 𝔭 u Z (e α) (e γ)) :
    W.UpdateCondition_3 𝔭 u (Z ∘ e) α γ := fun a ha => by
  have step := h (fun p => a (e.symm p.1, p.2)) (by simpa using ha)
  rw [← W.toEmbeddingAbsurdGt hZImpl e, ← W.toEmbeddingAbsurdGt (hZImpl.famUpdate (e.injective.ne hNeInProof) hs) e,
    Function.update_comp_eq_of_injective _ e.injective] at step
  simpa using step

theorem updateCondition_2 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {z} (hZImpl : R.LocMeasureCondition_2 Z z) (hZ' : R.LocMeasureCondition_2 Z' z) (hNeInProof : α ≠ γ)
    (hs : ∃ y, R.MeasureUniformOnCondition (Z α + u • Z γ) y) (h : W.UpdateCondition_3 𝔭 u Z α γ) : W.UpdateCondition_3 𝔭 u Z' α γ := fun a ha => by
  obtain ⟨g, hg⟩ := W.fderivIdentity hZImpl.1 hZ'.1 (hZImpl.monoValueNonneg hZ')
  have form : ∀ Y : σ → submoduleProjectiveVarieties, (fun δ i ω => (fun δ i (v : σ → ℤ) => if δ = α then v α + u i * v γ else v δ) δ i
      fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) := fun Y => by
    funext δ i ω
    by_cases hδ : δ = α <;> simp [hδ]
  have move := hg (fun δ i v => if δ = α then v α + u i * v γ else v δ) (by
    simpa only [← form Z] using ((FamImpl.famInProof_2 hZImpl).famUpdate hNeInProof hs).1) a
  have statement_eq_proof_type : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨_, hZImpl.addGtLog δ⟩) a
  rw [form, form] at move
  rw [← move, ← statement_eq_proof_type, W.subgroupEquiv_5 _ _ _ hWeightedHomogeneousComponent, W.subgroupEquiv_5 _ _ _ hWeightedHomogeneousComponent, h a ha]
end Step

theorem powBoundInProof_276 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {z₀ logDetEqMax x₀ xs c : W.X} {e : ℝ} (hn : idealEqLog logDetEqMax = idealEqLog z₀) (hx : idealEqLog x₀ ≤ idealEqLog z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs logDetEqMax ≤ e) (hc : dist z₀ c ≤ e) (hcnImpl : idealEqLog c ≤ idealEqLog z₀)
    (h : idealEqLog x₀ ^ 2 - dist c x₀ * idealEqLog x₀ ≤ W.limUnderAtTop 𝔭 xs (W.ν 𝔭 c)) :
    idealEqLog z₀ ^ 2 - 6 * e * idealEqLog z₀ ≤ W.limUnderAtTop 𝔭 logDetEqMax (W.ν 𝔭 z₀) := by
  have he : 0 ≤ e := dist_nonneg.trans hc
  have hz : 0 ≤ idealEqLog z₀ := dist_nonneg
  have low : idealEqLog z₀ - e ≤ idealEqLog x₀ := by
    linarith [dist_triangle_left z₀ 0 x₀]
  have isOpenMemTarget : dist c x₀ * idealEqLog x₀ ≤ 2 * e * idealEqLog z₀ :=
    mul_le_mul (by linarith [dist_triangle_left c x₀ z₀, dist_comm x₀ z₀]) hx dist_nonneg (by positivity)
  have hHZ_2 := W.subLeDist_12 hWeightedHomogeneousComponent xs logDetEqMax (W.ν 𝔭 c)
  have point := W.lamLeDist hWeightedHomogeneousComponent logDetEqMax (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  rw [W.hDistIdentity_3 _ _ hWeightedHomogeneousComponent] at hHZ_2
  rw [hn] at point
  have e₁ : dist xs logDetEqMax * idealEqLog c ≤ e * idealEqLog z₀ := mul_le_mul hs hcnImpl dist_nonneg he
  have e₂ : idealEqLog z₀ * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ idealEqLog z₀ * e :=
    mul_le_mul_of_nonneg_left ((W.hDistBound 𝔭 c z₀ hWeightedHomogeneousComponent).trans ((dist_comm c z₀).trans_le hc)) hz
  nlinarith [sq_nonneg (idealEqLog x₀ - idealEqLog z₀), mul_le_mul_of_nonneg_left low hz]

end ConeActMulActionDepthData
end ArithmeticProofFramework.Ultralimits
