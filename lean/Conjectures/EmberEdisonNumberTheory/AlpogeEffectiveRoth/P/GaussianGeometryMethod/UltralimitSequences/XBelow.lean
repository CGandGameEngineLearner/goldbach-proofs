module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.DistLeMul
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.AdjoinRootMaximalIdeal

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.ProbabilityTheoryMeasurableIdTheory
open UltrafilterFilterAtTopUniformOnData ConeActMulActionDepthData

variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R) {σ : Type} [Fintype σ]

def only [DecidableEq σ] (n : ℕ) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 := if p.1 = α then top n t p.2 else 0

theorem topEq [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} (h : FamImpl R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (only R.n t α) = W.ζ t (Z α) := W.iteEqRightIteEqLeftGt h α (top R.n t)

theorem rangeMembership_6 {Z : σ → submoduleProjectiveVarieties} (h : FamImpl R Z) (t : ℝ≥0) (α : σ) : W.ζ t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, topEq W h t α⟩

theorem matrixEqZero_50 {Z : σ → submoduleProjectiveVarieties} (h : FamImpl R Z) {α γ : σ} (hNeInProof : α ≠ γ) (s t : ℝ≥0) :
    matrixInProof (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0 := by
  classical
  rw [← topEq W h, ← topEq W h, W.matrixEqMin h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [only, hδ, hNeInProof]
  · simp [only, hδ]

theorem topIdentity_23 {X Y : submoduleProjectiveVarieties} (h : FamImpl R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => top R.n t p.2) = W.ζ t X ⊞ W.ζ t Y := W.finCasesConvLhsGt h _

theorem updateEqAdd (X V : submoduleProjectiveVarieties) (β : uniformOnInProof) :
    Function.update ![X, V] 0 (β • ![X, V] 0 + (1 : uniformOnInProof) • ![X, V] 1) = ![V + β • X, V] := by
  funext a
  fin_cases a
  · simp [add_comm]
  · simp

theorem famInProof_17 {X V : submoduleProjectiveVarieties} (h : FamImpl R ![X, V]) {β : uniformOnInProof} (hβ : R.FilterExpCondition_2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.MeasureUniformOnCondition (V + β • X) z) : FamImpl R ![V + β • X, V] := by
  rw [← updateEqAdd]
  exact h.mvPolynomialDvdAeval zero_ne_one hβ h0 ⟨z, by simpa [add_comm] using hs⟩

theorem addIdentity_574 {X V : submoduleProjectiveVarieties} (h : FamImpl R ![X, V]) {β : uniformOnInProof} (hβ : R.FilterExpCondition_2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.MeasureUniformOnCondition (V + β • X) z) (t : ℝ≥0) :
    (W.ζ t (V + β • X) ⊞ W.ζ t V : W.X) = W.ζ t X ⊞ W.ζ t V := by
  rw [← topIdentity_23 W h, ← topIdentity_23 W (famInProof_17 h hβ h0 hs), ← updateEqAdd]
  exact W.updateIdentity_2 _ 0 1 β 1 _ zero_ne_one h.1 h.2 hβ (cGt 1) h0 ⟨z, by simpa [add_comm] using hs⟩
    fun _ => le_rfl

theorem mulIdentity_847 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (t : ℝ≥0) (z x : W.X) : W.contDiffAtEqFderiv 𝔭 (t • z) x = t * W.contDiffAtEqFderiv 𝔭 z x := by
  rw [contDiffAtEqFderiv, contDiffAtEqFderiv, W.natAbsEqMul _ _ _ _ hWeightedHomogeneousComponent, MetricSpaceZeroMulActionCombClass.matrixIdentity_90, mul_sub]

theorem distLePow_3 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {x' x'' ω : W.X} (h : matrixInProof x' ω ≤ matrixInProof x'' ω) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ≤ δ) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * δ * idealEqLog ω + 4 * δ ^ 2 + 8 * W.contDiffAtEqFderiv 𝔭 ω x' := by
  refine (W.distBound_112 hWeightedHomogeneousComponent x' x'' ω h).trans ?_
  gcongr

structure ValuationSubringLocLocXData (R : UltrafilterFilterAtTopUniformOnData) (𝔭 : valuationSubringInProof) (r : ℕ) (z : ℕ → ℕ → ℝ) (X L Y : submoduleProjectiveVarieties) (realInProof_2 lowOnePoint : ℕ → ℝ) (β : uniformOnInProof) : Prop where
  realInProof_15 : R.MeasureUniformOnCondition X realInProof_2
  xInProof_7 : R.MeasureUniformOnCondition L lowOnePoint
  locInProof_4 : ∀ i, Loc (Y i)
  exp : R.FilterExpCondition_2 β
  ne : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0
  form : R.RealCondition_2 L (β • X + (𝔭.finInf ^ r) • Y)
  below : R.BelowInProof Y fun i => Real.exp (z r i) / R.J i
  factorialBound : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (realInProof_2 i) ≤ Real.exp (z 0 i)

variable {𝔭 : valuationSubringInProof} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : submoduleProjectiveVarieties} {realInProof_2 lowOnePoint : ℕ → ℝ} {β : uniformOnInProof}

theorem ValuationSubringLocLocXData.detLog (d : ValuationSubringLocLocXData R 𝔭 r z X L Y realInProof_2 lowOnePoint β) (α i) : Loc (![X, L, Y] α i) := by
  fin_cases α
  exacts [d.realInProof_15.1 () i, d.xInProof_7.1 () i, d.locInProof_4 i]

theorem ValuationSubringLocLocXData.detLogBelow (d : ValuationSubringLocLocXData R 𝔭 r z X L Y realInProof_2 lowOnePoint β) (hV : R.MeasureUniformOnCondition V (z 0))
    (hi : R.ProdRealCondition V ![X, L, Y]) : R.MeasureUniformOnCondition (V + β • X) (z 0) ∧ R.ProdRealCondition (V + β • X) ![X, L, Y] := by
  refine addGtOneMul hV d.detLog hi β 0 (belowInProof_2 d.realInProof_15.finitePlaceEqFinrank ?_)
  filter_upwards [d.factorialBound, IndexOfDiscreteTheory.valuePos_18] with i hi hJImpl
  rw [le_div_iff₀ hJImpl]
  push_cast at hi
  linarith

theorem ValuationSubringLocLocXData.realConditionFinInf (d : ValuationSubringLocLocXData R 𝔭 r z X L Y realInProof_2 lowOnePoint β) (V : submoduleProjectiveVarieties) :
    R.RealCondition_2 (V + L) (V + β • X + (𝔭.finInf ^ r) • Y) := by
  rw [add_assoc]
  exact realCondition_2 V d.form

theorem ValuationSubringLocLocXData.sizeBound_5 (d : ValuationSubringLocLocXData R 𝔭 r z X L Y realInProof_2 lowOnePoint β) (hl : W.DepLamCondition 𝔭 𝔖 r z) (hV : R.MeasureUniformOnCondition V (z 0))
    (hi : R.ProdRealCondition V ![X, L, Y]) : R.MeasureUniformOnCondition (V + β • X + (𝔭.finInf ^ r) • Y) (z 0) := by
  obtain ⟨hW, hi'⟩ := d.detLogBelow hV hi
  refine (addGtOneMul hW d.detLog hi' _ 2 (belowInProof_2 d.below ?_)).1
  filter_upwards [finInfLeExp (finInfNonneg 𝔭) fun α hα => (hl.2 α hα).2, IndexOfDiscreteTheory.valuePos_18] with i hi hJImpl
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi hJImpl.le

theorem ValuationSubringLocLocXData.polynomialIdentity_2 (d : ValuationSubringLocLocXData R 𝔭 r z X L Y realInProof_2 lowOnePoint β) (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hc : W.RangeValuationSubringCondition 𝔭 𝔖)
    (hl : W.DepLamCondition 𝔭 𝔖 r z) (hV : R.MeasureUniformOnCondition V (z 0)) (hi : R.ProdRealCondition V ![X, L, Y]) :
    dist (W.ν 𝔭 (W.ζ r X ⊞ W.ζ r V)) (W.ν 𝔭 (W.ζ r L ⊞ W.ζ r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.z2Impl + 8 * r * W.contDiffAtEqFderiv 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  obtain ⟨hW, hi'⟩ := d.detLogBelow hV hi
  have hsum := d.sizeBound_5 W hl hV hi
  have hLocEqAdd : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).evalEqZero (d.xInProof_7.1 () i)).comp fun c => c.1 + c.2
  have hVMemL : R.MeasureUniformOnCondition (V + (1 : uniformOnInProof) • L) (z 0) := by
    rw [one_smul]
    exact measureRealNonneg_2 hsum hLocEqAdd (d.realConditionFinInf V).symm
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : uniformOnInProof) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  have xMembership_2 : FamImpl R ![X, V] := .famInProof_2 (finCasesInProof (measureRealNonneg hV d.detLog hi 0 d.realInProof_15))
  have fL : FamImpl R ![L, V] := .famInProof_2 (finCasesInProof (measureRealNonneg hV d.detLog hi 1 d.xInProof_7))
  have h5 := W.distLeMul_29 hWeightedHomogeneousComponent hc hl hW d.locInProof_4 (expGt_4 (hW.1 ()) d.detLog hi' 2) d.below
  have e : W.ζ r (V + β • X + (𝔭.finInf ^ r) • Y) = W.ζ r (V + (1 : uniformOnInProof) • L) := by
    rw [one_smul]
    exact W.impLocEq _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => hLocEqAdd) fun _ => (d.realConditionFinInf V).symm
  rw [e] at h5
  have p₁ : matrixInProof (W.ζ r (V + β • X)) (W.ζ r V) = 0 := matrixEqZero_50 W (famInProof_17 xMembership_2 d.exp d.ne hW) zero_ne_one r r
  have p₂ : matrixInProof (W.ζ r (V + (1 : uniformOnInProof) • L)) (W.ζ r V) = 0 :=
    matrixEqZero_50 W (famInProof_17 fL (cGt 1) h1 hVMemL) zero_ne_one r r
  have h4 := distLePow_3 W hWeightedHomogeneousComponent (p₁.trans p₂.symm).le h5
  rw [addIdentity_574 W xMembership_2 d.exp d.ne hW, addIdentity_574 W fL (β := 1) (cGt 1) h1 hVMemL, W.mulIdentity_122 hV] at h4
  refine h4.trans_eq ?_
  have hz : √W.z2Impl ^ 2 = W.z2Impl := Real.sq_sqrt (mul_nonneg R.n.cast_nonneg W.hValuePos_7.le)
  rw [W.famFamEq hV r, mulIdentity_847 W hWeightedHomogeneousComponent, NNReal.coe_natCast]
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz

theorem addIdentity_218 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {V' : submoduleProjectiveVarieties} {v} (h : R.LocMeasureCondition_2 ![V, X] ![v, realInProof_2]) (h' : R.LocMeasureCondition_2 ![V', X] ![v, realInProof_2])
    (hs : R.MeasureUniformOnCondition (V + β • X) v) (t : ℝ≥0) :
    W.contDiffAtEqFderiv 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.contDiffAtEqFderiv 𝔭 (W.ζ 1 V) (W.ζ t (V + β • X)) := by
  obtain ⟨g, hg⟩ := W.fderivIdentity h.1 h'.1 (h.monoValueNonneg h')
  have e₁ : g • W.ζ 1 V = W.ζ 1 V' := hg (fun (_ : Unit) _ x => x 0) (fun _ => ⟨v, h.addGtLog 0⟩) _
  have e₂ : g • W.ζ t (V + β • X) = W.ζ t (V' + β • X) :=
    hg (fun (_ : Unit) i x => x 0 + β i * x 1) (fun _ => ⟨v, hs⟩) _
  rw [← e₁, ← e₂, W.subgroupEquivMatrixIdentityEq hWeightedHomogeneousComponent]

theorem distLeE_5 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hc : W.RangeValuationSubringCondition 𝔭 𝔖) (hX : R.MeasureUniformOnCondition X realInProof_2) (hL : R.MeasureUniformOnCondition L lowOnePoint)
    (hX' : realInProof_2 ∈ 𝔖) (hL' : lowOnePoint ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (hvImpl : R.FilterLogCondition v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.MeasureUniformOnCondition V v → R.ProdRealCondition V ![X, L, Y] →
      dist (W.ν 𝔭 (W.ζ t X ⊞ W.ζ t V)) (W.ν 𝔭 (W.ζ t L ⊞ W.ζ t V)) ≤ e) :
    dist (W.ν 𝔭 (W.ζ t X)) (W.ν 𝔭 (W.ζ t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.distLeE_2 hWeightedHomogeneousComponent _ _ e (t * √W.z2Impl) fun m => ?_
  obtain ⟨V, hV, hi, elimInProof_171⟩ := elimGt_3 l (w := fun _ : Fin m => v) fun _ => hvImpl
  have mvPolynomialBound_4 : R.LocMeasureCondition_2 (Sum.elim (fun _ : Unit => X) V) _ := elimInProof_171 (fun _ _ x => x 0) _ hX
  have algebraMapInProof : R.LocMeasureCondition_2 (Sum.elim (fun _ : Unit => L) V) _ := elimInProof_171 (fun _ _ x => x 1) _ hL
  have xMembership_2 := FamImpl.famInProof_2 mvPolynomialBound_4
  have fL := FamImpl.famInProof_2 algebraMapInProof
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, only R.n t (.inl ()), only R.n t (.inl ()),
    fun l => only R.n t (.inr l), fun l => only R.n t (.inr l), xMembership_2, fL,
    hc _ _ mvPolynomialBound_4 (by rintro (_ | _) <;> assumption), hc _ _ algebraMapInProof (by rintro (_ | _) <;> assumption),
    topEq W xMembership_2 t _, topEq W fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [topEq W xMembership_2, topEq W fL]
    rfl
  · rw [topEq W xMembership_2]
    exact (W.mulIdentity_122 (hV.addGtLog k) t).le
  · simp only [topEq W xMembership_2]
    exact matrixEqZero_50 W xMembership_2 (Sum.inr_injective.ne hk) t t
  · rw [W.addIdentity_24 xMembership_2, W.addIdentity_24 fL, topEq W xMembership_2, topEq W xMembership_2, topEq W fL, topEq W fL]
    exact h (V k) (hV.addGtLog k) (zeroGtCongr (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

end ArithmeticProofFramework.Ultralimits.ProbabilityTheoryMeasurableIdTheory
