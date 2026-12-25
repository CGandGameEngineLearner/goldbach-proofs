module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.ZeroSmulLast
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.DistBound2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.DifferentiableOnIccCondition

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

namespace ConeActMulActionDepthData
open UltrafilterFilterAtTopUniformOnData MeasureRealNonnegMeasureRealMonoTheory L2
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R)

private theorem exists_etaleChart {σ : Type} [Fintype σ] {Z : σ → submoduleProjectiveVarieties} (h : FamImpl R Z) {m : ℕ} (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : CombAddIdentityMatrixCombData W.X _ Γ), Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.combIdentity_2 Z h.1 h.2
  obtain ⟨c', h₁, h₂⟩ := c.combIdentity fun o : Option (Fin m) => o.elim a b
  rw [← hc]
  exact ⟨_, c', Set.range_subset_iff.2 fun t => ⟨_, (h₁ t).symm⟩, h₂ none, fun l => h₂ (some l)⟩

theorem distLeE_2 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → submoduleProjectiveVarieties) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), FamImpl R Z ∧ FamImpl R Z' ∧ W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z)) ∧
      W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧ (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, idealEqLog (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => matrixInProof (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.distLeE_3 hWeightedHomogeneousComponent x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', hZImpl, hZ', hc, hc', rfl, rfl, hb, hN, ho, he⟩ := h m
  obtain ⟨Γ, c, s, ha, hy⟩ := W.exists_etaleChart hZImpl a b
  obtain ⟨Γ', c', s', ha', hy'⟩ := W.exists_etaleChart hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho,
    ⟨Γ, Γ', c, c', s, s', ha, ha', fun l => ⟨hy l, (hy' l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  have := he l
  rwa [W.addIdentity_24 hZImpl, W.addIdentity_24 hZ', ← hb] at this

private def ofDiscreteInProof (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2

private theorem distLeMul_34 {X Y : submoduleProjectiveVarieties} {x y} (h : R.LocMeasureCondition_2 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (ofDiscreteInProof R.n r)) (W.ζ r X) ≤ R.n * √W.z2Impl := by
  have hF := FamImpl.famInProof_2 h
  have hζ : W.ζ r X = W.K ![X, Y] fun p => top R.n (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.iteEqRightIteEqLeftGt hF 0 (top R.n r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [top]
  have hκ := W.hValuePos_7.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.distEqMin hF, mul_pow, Real.sq_sqrt (by unfold z2Impl; positivity)]
  simp only [ofDiscreteInProof, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => topLePow_2 R.n _) hκ).trans ?_
  have : 0 ≤ (R.n : ℝ) ^ 3 * W.κ := by positivity
  rw [Fin.sum_univ_two, z2Impl]
  linarith

private def zModGtSub {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def elimInProof_66 (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0

private def elimInProof_56 (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => ofDiscreteInProof n r (α, p.2)) 0

private def sqrtBound (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem sqrtBoundMembership {𝔭 : valuationSubringInProof} {𝔖 r z} (hl : W.DepLamCondition 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, sqrtBound z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem sqrtBoundElim {𝔭 : valuationSubringInProof} {𝔖 r z} (hr : 0 < r) (hl : W.DepLamCondition 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    DifferentiableOnIccCondition W 𝔭 (sqrtBound z r m) (elimInProof_56 R.n r m + elimInProof_66 R.n r l) (.inl 0) (.inl 1) (𝔭.finInf ^ r) := by
  have h := finInf_2 (a := elimInProof_56 R.n r m + elimInProof_66 R.n r l) hl (W.sqrtBoundMembership hl m) (zModGtSub r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [zModGtSub, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold zModGtSub
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold zModGtSub
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold zModGtSub
    split_ifs with h₀ h₁
    · simp [elimInProof_56, elimInProof_66, ofDiscreteInProof, h₀]
    · simp [elimInProof_56, elimInProof_66]
    · simp [elimInProof_56, elimInProof_66, ofDiscreteInProof, show k = r by omega]

private theorem elimEqMin_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → submoduleProjectiveVarieties} (h : FamImpl R Z) (l l' : Fin m) :
    matrixInProof (W.K Z (elimInProof_66 R.n r l)) (W.K Z (elimInProof_66 R.n r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.matrixEqMin h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ hNeInProof => by simp [elimInProof_66, hNeInProof]) (by simp)]
  split_ifs with hl <;> simp [elimInProof_66, hl]

private theorem elimEqInl_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → submoduleProjectiveVarieties} (h : FamImpl R Z) :
    W.K Z (elimInProof_56 R.n r m) = W.K (Z ∘ .inl) (ofDiscreteInProof R.n r) :=
  W.locLamGt Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [elimInProof_56])

private theorem finInfIdentity {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {𝔖} (hc : W.RangeValuationSubringCondition 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.DepLamCondition 𝔭 𝔖 r z) {Z Y : submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 ![Z, Y] ![z 0, z r]) :
    R.LocMeasureCondition_2 ![Z + (𝔭.finInf ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteInProof R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.finInf ^ r) • Y, Y] (ofDiscreteInProof R.n r)) := by
  have existsMatrixDiagonal : ∀ m : ℕ, ∃ V : Fin m × Fin r → submoduleProjectiveVarieties, R.LocMeasureCondition_2 (Sum.elim ![Z, Y] V) (sqrtBound z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := elimGt_3 h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have dualNumber_2 : ∀ {m : ℕ} (V : Fin m × Fin r → submoduleProjectiveVarieties),
      mvPolynomialDvdAeval (.inl 0) (.inl 1) (𝔭.finInf ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.finInf ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := existsMatrixDiagonal 1
    exact dualNumber_2 V ▸ (W.sqrtBoundElim hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.distLeE_2 hWeightedHomogeneousComponent _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := existsMatrixDiagonal (m + 1)
  have hV' := (W.sqrtBoundElim hr hl 0 _ hV).1
  have hF := FamImpl.famInProof_2 hV
  have hF' := FamImpl.famInProof_2 hV'
  refine ⟨_, inferInstance, _, _, elimInProof_56 R.n r (m + 1), elimInProof_56 R.n r (m + 1), fun l => elimInProof_66 R.n r l.succ,
    fun l => elimInProof_66 R.n r l.succ, hF, hF', hc _ _ hV (W.sqrtBoundMembership hl _), hc _ _ hV' (W.sqrtBoundMembership hl _),
    W.elimEqInl_2 hF, by rw [W.elimEqInl_2 hF', dualNumber_2], fun l => W.embeddingSubtypeEq hF hF' _ ?_, fun l => ?_, fun l l' hNeInProof => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [mvPolynomialDvdAeval]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [MetricSpaceZeroMulActionCombClass.powEqFinrank, W.elimEqMin_2 hF, ite_eq_left rfl]
  · exact (W.elimEqMin_2 hF _ _).trans (ite_eq_right fun e => hNeInProof (Fin.succ_injective _ e))
  · rw [(W.sqrtBoundElim hr hl l.succ _ hV).2, dist_self]

theorem distLeMul_54 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {𝔖} (hc : W.RangeValuationSubringCondition 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.DepLamCondition 𝔭 𝔖 r z)
    {Z Y : submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y))) ≤ 2 * R.n * √W.z2Impl := by
  obtain ⟨h', e⟩ := W.finInfIdentity hWeightedHomogeneousComponent hc hr hl h
  have d := (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (W.distLeMul_34 h r)
  have d' := (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (W.distLeMul_34 h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteInProof R.n r)))]

private theorem yGt {Z Y : submoduleProjectiveVarieties} (hZImpl : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i)))) :
    R.ProdRealCondition Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => valueNonneg_27 _ _) fun i => ?_
  have := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((measurableInProof (hZImpl i)).prodMk (measurableInProof (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurableInProof (hY i))] at this

private theorem optionFinCases {X Y : submoduleProjectiveVarieties} {x y} (hX : R.MeasureUniformOnCondition X x) (hY : R.MeasureUniformOnCondition Y y)
    (h : R.ProdRealCondition Y fun _ : Unit => X) : R.LocMeasureCondition_2 ![X, Y] ![x, y] := by
  have := (LocMeasureCondition_2.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem distLeMul_29 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {𝔖} (hc : W.RangeValuationSubringCondition 𝔭 𝔖) {r z} (hl : W.DepLamCondition 𝔭 𝔖 r z) {Z Y : submoduleProjectiveVarieties}
    (hZImpl : R.MeasureUniformOnCondition Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i))))
    (hb : R.BelowInProof Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y))) ≤ 4 * R.n * √W.z2Impl := by
  have small : R.BelowInProof ((𝔭.finInf ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine belowInProof_2 hb _ ?_
    filter_upwards [finInfLeExp hl r le_rfl, IndexOfDiscreteTheory.valuePos_18] with i h hJImpl
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (finInfNonneg 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) hJImpl.le
  have hZ' : R.MeasureUniformOnCondition (Z + (𝔭.finInf ^ r) • Y) (z 0) :=
    (addGt_9 hZImpl (fun _ => hY) (yGt (hZImpl.1 ()) hY hi) (fun i y => (𝔭.finInf ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [W.famFamEq hZImpl, W.famFamEq hZ', Nat.cast_zero, MetricSpaceZeroMulActionCombClass.zero_smul', MetricSpaceZeroMulActionCombClass.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [hZImpl.1 (), hY]
  obtain ⟨T, hT, hind⟩ := indepFunGt l (hl.1 r le_rfl).2
  have hTi := zeroGtCongr (R := R) (hT.1 ()) l hind
  obtain ⟨hT', ncardInProof_7⟩ := addGt_9 hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.LocMeasureCondition_2 ![Z, T + Y] ![z 0, z r] :=
    optionFinCases hZImpl hT' (ncardInProof_7.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.LocMeasureCondition_2 ![Z + (𝔭.finInf ^ r) • Y, T] ![z 0, z r] :=
    optionFinCases hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.finInf ^ r) i * x 1)
  have d₁ := W.distLeMul_54 hWeightedHomogeneousComponent hc hr hl c₁
  have d₂ := W.distLeMul_54 hWeightedHomogeneousComponent hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y)))
    (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y + (𝔭.finInf ^ r) • T)))]
end ConeActMulActionDepthData

end ArithmeticProofFramework.Ultralimits
