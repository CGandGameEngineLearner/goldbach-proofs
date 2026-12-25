module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.DistLeMul
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.DifferentiableOnIccCondition

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.OptionMapProdMapTheory
open UltrafilterFilterAtTopUniformOnData ConeActMulActionDepthData MeasureRealNonnegMeasureRealMonoTheory L2

variable {R : UltrafilterFilterAtTopUniformOnData} {W : ConeActMulActionDepthData R} {w : ℕ → Fin R.n → ℝ≥0}

theorem finInf_2 (hw : ∀ i, SubMembershipCondition (w (i + 1)) (w i)) {σ : Type} [Fintype σ] [DecidableEq σ] {𝔭 : valuationSubringInProof}
    {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z} (hl : W.DepLamCondition 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    DifferentiableOnIccCondition W 𝔭 s a (e 0) (e (k + 1)) (𝔭.finInf ^ (k + 1)) ∧ DifferentiableOnIccCondition W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.finInf ^ (k + 1)) := by
  have step : ∀ k < r, DifferentiableOnIccCondition W 𝔭 s a (e k) (e (k + 1)) 𝔭.finInf ∧ DifferentiableOnIccCondition W 𝔭 s a (e k) (e (k + 1)) (-𝔭.finInf) := by
    intro k hk
    refine finInf_3 hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact hw _
  induction k with
  | zero => simpa only [zero_add, pow_one] using step 0 hk
  | succ k ih =>
    obtain ⟨p, p'⟩ := ih (by omega)
    obtain ⟨q, q'⟩ := step (k + 1) hk
    have h₁ := he 0 (k + 1) (by omega) (by omega)
    have h₂ := he (k + 1) (k + 1 + 1) (by omega) (by omega)
    have h₃ := he 0 (k + 1 + 1) (by omega) (by omega)
    rw [pow_succ _ (k + 1), ← neg_mul]
    exact ⟨p.dualInProof_20 h₁ h₂ h₃ p' q q', p'.dualInProof_20 h₁ h₂ h₃ (by rwa [neg_neg]) q q'⟩

def ofDiscreteInProof {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := w (![r, 0] p.1) p.2

private def zModGtSub {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def elimInProof_66 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def elimInProof_56 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => ofDiscreteInProof w r (α, p.2)) 0

private def sqrtBound (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem sqrtBoundMembership {𝔭 : valuationSubringInProof} {𝔖 r z} (hl : W.DepLamCondition 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, sqrtBound z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem sqrtBoundElim (hw : ∀ i, SubMembershipCondition (w (i + 1)) (w i)) {𝔭 : valuationSubringInProof} {𝔖 r z} (hr : 0 < r)
    (hl : W.DepLamCondition 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    DifferentiableOnIccCondition W 𝔭 (sqrtBound z r m) (elimInProof_56 w r m + elimInProof_66 w r l) (.inl 0) (.inl 1) (𝔭.finInf ^ r) := by
  have h := finInf_2 hw (a := elimInProof_56 w r m + elimInProof_66 w r l) hl (sqrtBoundMembership hl m) (zModGtSub r l) ?_ ?_ ?_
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
    matrixInProof (W.K Z (elimInProof_66 w r l)) (W.K Z (elimInProof_66 w r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.matrixEqMin h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ hNeInProof => by simp [elimInProof_66, hNeInProof]) (by simp)]
  split_ifs with hl <;> simp [elimInProof_66, hl]

private theorem elimEqInl_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → submoduleProjectiveVarieties} (h : FamImpl R Z) :
    W.K Z (elimInProof_56 w r m) = W.K (Z ∘ .inl) (ofDiscreteInProof w r) :=
  W.locLamGt Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [elimInProof_56])

theorem finInfIdentity (hw : ∀ i, SubMembershipCondition (w (i + 1)) (w i)) {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {𝔖} (hc : W.RangeValuationSubringCondition 𝔭 𝔖) {r z}
    (hr : 0 < r) (hl : W.DepLamCondition 𝔭 𝔖 r z) {Z Y : submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 ![Z, Y] ![z 0, z r]) :
    R.LocMeasureCondition_2 ![Z + (𝔭.finInf ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteInProof w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.finInf ^ r) • Y, Y] (ofDiscreteInProof w r)) := by
  have existsMatrixDiagonal : ∀ m : ℕ, ∃ V : Fin m × Fin r → submoduleProjectiveVarieties, R.LocMeasureCondition_2 (Sum.elim ![Z, Y] V) (sqrtBound z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := elimGt_3 h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have dualNumber_2 : ∀ {m : ℕ} (V : Fin m × Fin r → submoduleProjectiveVarieties),
      mvPolynomialDvdAeval (.inl 0) (.inl 1) (𝔭.finInf ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.finInf ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := existsMatrixDiagonal 1
    exact dualNumber_2 V ▸ (sqrtBoundElim hw hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.distLeE_2 hWeightedHomogeneousComponent _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := existsMatrixDiagonal (m + 1)
  have hV' := (sqrtBoundElim hw hr hl 0 _ hV).1
  have hF := FamImpl.famInProof_2 hV
  have hF' := FamImpl.famInProof_2 hV'
  refine ⟨_, inferInstance, _, _, elimInProof_56 w r (m + 1), elimInProof_56 w r (m + 1), fun l => elimInProof_66 w r l.succ,
    fun l => elimInProof_66 w r l.succ, hF, hF', hc _ _ hV (sqrtBoundMembership hl _), hc _ _ hV' (sqrtBoundMembership hl _),
    elimEqInl_2 hF, by rw [elimEqInl_2 hF', dualNumber_2], fun l => W.embeddingSubtypeEq hF hF' _ ?_, fun l => ?_, fun l l' hNeInProof => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [mvPolynomialDvdAeval]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [MetricSpaceZeroMulActionCombClass.powEqFinrank, elimEqMin_2 hF, ite_eq_left rfl]
  · exact (elimEqMin_2 hF _ _).trans (ite_eq_right fun e => hNeInProof (Fin.succ_injective _ e))
  · rw [(sqrtBoundElim hw hr hl l.succ _ hV).2, dist_self]

theorem yGt {Z Y : submoduleProjectiveVarieties} (hZImpl : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i)))) :
    R.ProdRealCondition Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => valueNonneg_27 _ _) fun i => ?_
  have := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((measurableInProof (hZImpl i)).prodMk (measurableInProof (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurableInProof (hY i))] at this

theorem optionFinCases {X Y : submoduleProjectiveVarieties} {x y} (hX : R.MeasureUniformOnCondition X x) (hY : R.MeasureUniformOnCondition Y y)
    (h : R.ProdRealCondition Y fun _ : Unit => X) : R.LocMeasureCondition_2 ![X, Y] ![x, y] := by
  have := (LocMeasureCondition_2.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

end ArithmeticProofFramework.Ultralimits.OptionMapProdMapTheory
