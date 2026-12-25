module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.LinearIndependentIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.OfDiscreteFiniteIcoTheory
open UltrafilterFilterAtTopUniformOnData IndexOfDiscreteTheory

variable {R : UltrafilterFilterAtTopUniformOnData} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]

theorem tendstoGtLog_8 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter

theorem oneLeLog_13 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) :=
  (Real.tendsto_log_atTop.comp tendstoFilter).eventually_ge_atTop 1

theorem expBound_138 {z : ℕ → ℝ} (hz : R.FilterLogCondition z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, oneLeLog_13, valuePos_18] with i h₁ h₂ hJImpl
  rw [← Real.log_le_iff_le_exp hJImpl]
  rw [logInProof_17] at h₁
  nlinarith

theorem expGt_4 {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.FilterLogCondition x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.FilterRealCondition fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine FilterRealCondition.add (FilterRealCondition.add ?_ (expGt_6 (h.mono fun _ h => h.2.1))) (expGt_6 ?_)
  · refine fIdentity_5 (mulOneDivIsBigOReflGt 4) (fun i => by positivity) ?_
    filter_upwards [h, expBound_138 hx, valuePos_18] with i h hx hJImpl
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    have h₁ : R.J i * (a i * Real.exp (y i) / c i) ≤ Real.exp (x i) := by
      rw [← mul_div_assoc, div_le_iff₀' hc]
      exact h.2.2
    rw [div_le_div_iff₀ (Real.exp_pos _) hJImpl]
    linarith
  · filter_upwards [h, expBound_138 hx] with i h hx
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    rw [Real.exp_add, Real.exp_log hc]
    gcongr

theorem measureEqProd_2 (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (hNeInProof : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hNeInProof
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable).1 h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]

theorem addGtLog_4 {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ} (h : R.LocMeasureCondition_2 Z z) {α γ : σ} (hNeInProof : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.FilterLogCondition fun i => z α i + Real.log (c i)) :
    R.MeasureUniformOnCondition (coeffEqSupport c • Z α + coeffEqSupport a • Z γ) fun i => z α i + Real.log (c i) := by
  refine monoValueNonneg_4 (fun i => ((h.1 α i).evalEqZero (h.1 γ i)).comp fun v => c i * v.1 + a i * v.2) hs ?_
  refine ((h.measureGt_2 fun i v => (c i : ℤ) * v α + a i * v γ).add (expGt_4 (h.2.1 α) hc)).mono'
    (Eventually.of_forall fun _ => valueNonneg_27 _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  refine (addBound_17 _ _ _).trans (add_le_add le_rfl ?_)
  have := measureLeExp_7 (z α i) (z γ i) hc.1 hac
  rwa [← measureEqProd_2 (fun α => measureInProof_4 (z α i)) hNeInProof, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    at this

theorem measureGt_3 {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.FilterExpCondition_2 (coeffEqSupport Q)) (hQ : Q = 1 ∨ R.logHeightLeFinrank_2 (fun i => Real.log (Q i)) < t) :
    R.FilterRealCondition fun i => fderivEqAdd ((measureInProof_4 (z i)).map fun x => x % (Q i : ℤ)) (measureInProof_6 (Q i)) := by
  rcases hQ with hQ | hQ
  · simp only [hQ, Pi.one_apply, Nat.cast_one, measureIdentity_14, valueEqZero_39]
    exact zeroGt
  refine (expGt_6 ?_).mono (fun _ => valueNonneg_27 _ _) fun i => measureLeExp _ (h1 i)
  have h₁ := tendstoGtLog_8.add hE.filterGtLog.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz hQ, valuePos_18] with i hi hJImpl
  have hAevalGtElim : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right hJImpl, ← Real.log_mul hJImpl.ne' hAevalGtElim.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos hJImpl hAevalGtElim)).1 hi).le

theorem subfieldGtElim_2 {X Y : κ → submoduleProjectiveVarieties} {W : τ → submoduleProjectiveVarieties} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.LocMeasureCondition_2 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.subfieldInProof_2 (Sum.elim (fun k => coeffEqSupport u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.logHeightLeFinrank_2 (w β))) := by
  intro Q h1 hE hQ
  have h1Impl : ∀ s i, (1 : ℤ) ≤ Q s i := fun s i => by exact_mod_cast h1 s i
  let φ : ℕ → κ → ℤ × ℤ → ℤ × ℤ := fun i k v => ((u i * v.1 + v.2) % Q (.inl k) i, v.1 % Q (.inr (.inl k)) i)
  let ψ : ℕ → τ → ℤ → ℤ := fun i β v => v % Q (.inr (.inr β)) i
  have pairInProof_27 : ∀ k, R.FilterRealCondition fun i => fderivEqAdd (((measureInProof_4 (x i)).prod (measureInProof_4 (y i))).map (φ i k))
      ((measureInProof_6 (Q (.inl k) i)).prod (measureInProof_6 (Q (.inr (.inl k)) i))) := fun k => by
    have hx : R.FilterLogCondition x := h.2.1 (.inl k)
    refine ((expGt_4 (a := fun _ => 1) hx hu).add ((measureGt_3 ht (h1 (.inl k)) (hE _) (hQ _)).add
      (measureGt_3 ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))).mono' (Eventually.of_forall fun _ => valueNonneg_27 _ _) ?_
    filter_upwards [hu] with i hu using measureLeExp_5 _ _ hu.1 (h1Impl _ _) (h1Impl _ _)
  have hW : ∀ β, R.FilterRealCondition fun i => fderivEqAdd ((measureInProof_4 (w β i)).map (ψ i β)) (measureInProof_6 (Q (.inr (.inr β)) i)) := fun β =>
    have hw : R.FilterLogCondition (w β) := h.2.1 (.inr (.inr β))
    measureGt_3 hw.tendstoGtAtTop_5 (h1 _) (hE _) (hQ (.inr (.inr β)))
  have hmapImpl := h.measureGt_2 fun i v =>
    linearIndependentIdentity (fun k => φ i k (v (.inl k), v (.inr (.inl k))), fun β => ψ i β (v (.inr (.inr β))))
  refine (hmapImpl.add ((FilterRealCondition.mprInProof pairInProof_27).add (FilterRealCondition.mprInProof hW))).mono (fun _ => valueNonneg_27 _ _) fun i => ?_
  have := fun s => isProbabilityMeasureMeasure (h1Impl s i)
  have hglue := measureLeInl (fun s => measureInProof_4 (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) s i))
    (fun s => measureInProof_6 (Q s i)) (φ i) (ψ i)
  simp only [Sum.elim_inl, Sum.elim_inr] at hglue
  refine (addBound_17 _ _ _).trans (add_le_add (le_of_eq ?_) hglue)
  refine congrArg (fun F => fderivEqAdd (productUniformMeasure.map F) _) (funext fun ω => funext fun s => ?_)
  rcases s with k | k | β <;> rfl

end ArithmeticProofFramework.Ultralimits.OfDiscreteFiniteIcoTheory
