module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.ZeroSmulLast

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.MeasureRealNonnegMeasureRealMonoTheory
open UltrafilterFilterAtTopUniformOnData Function

variable {R : UltrafilterFilterAtTopUniformOnData} {σ : Type}

theorem finInfNonneg (𝔭 : valuationSubringInProof) (i : ℕ) : 0 ≤ 𝔭.finInf i := by
  cases 𝔭 <;> simp [valuationSubringInProof.finInf]

theorem belowInProof_2 {Y : submoduleProjectiveVarieties} {N N' : ℕ → ℝ} (h : R.BelowInProof Y N) (u : uniformOnInProof)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.BelowInProof (u • Y) N' := by
  refine FilterRealCondition.mono' h (Eventually.of_forall fun _ => measureReal_nonneg)
    (hu.mono fun i hi => measureReal_mono fun ω hω => ?_)
  rw [Set.mem_ofPred_eq, mulIdentity_127, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)

def mvPolynomialDvdAeval [DecidableEq σ] (α γ : σ) (u : uniformOnInProof) (Z : σ → submoduleProjectiveVarieties) : σ → submoduleProjectiveVarieties := update Z α (Z α + u • Z γ)

section ValuationFilterCondition
variable [DecidableEq σ] {α β γ : σ}

theorem zIdentity_43 (hNeInProof : α ≠ γ) (u : uniformOnInProof) (Z : σ → submoduleProjectiveVarieties) : mvPolynomialDvdAeval α γ u (mvPolynomialDvdAeval α γ (-u) Z) = Z := by
  simp [mvPolynomialDvdAeval, hNeInProof.symm]

theorem mulIdentity_710 (hαβ : α ≠ β) (hNeInProof_8 : β ≠ γ) (hαγ : α ≠ γ) (u v : uniformOnInProof) (Z : σ → submoduleProjectiveVarieties) :
    mvPolynomialDvdAeval α β (-u) (mvPolynomialDvdAeval β γ (-v) (mvPolynomialDvdAeval α β u (mvPolynomialDvdAeval β γ v Z))) = mvPolynomialDvdAeval α γ (u * v) Z := by
  funext δ
  by_cases hα : δ = α
  · simp only [hα, mvPolynomialDvdAeval, update_self, update_of_ne hαβ, update_of_ne hαβ.symm, update_of_ne hNeInProof_8.symm,
      update_of_ne hαγ.symm]
    module
  · by_cases hβ : δ = β
    · simp only [hβ, mvPolynomialDvdAeval, update_self, update_of_ne hαβ.symm, update_of_ne hNeInProof_8.symm, update_of_ne hαγ.symm]
      module
    · simp only [mvPolynomialDvdAeval, update_of_ne hα, update_of_ne hβ]

variable [Fintype σ]

theorem updateInProof {Z : σ → submoduleProjectiveVarieties} {s} (h : R.LocMeasureCondition_2 Z s) (hNeInProof : α ≠ γ) {u : uniformOnInProof}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.LocMeasureCondition_2 (mvPolynomialDvdAeval α γ u Z) s := by
  refine (updateGt_3 h α (fun i x => u i * x γ) (fun i x y hxy => congrArg (u i * ·) (hxy γ hNeInProof.symm)) ⟨1, ?_⟩).1
  refine belowInProof_2 (h.addGtLog γ).finitePlaceEqFinrank u ?_
  filter_upwards [hu, IndexOfDiscreteTheory.valuePos_18] with i hi hJImpl
  rw [le_div_iff₀ hJImpl]
  linarith

variable (W : ConeActMulActionDepthData R) (𝔭 : valuationSubringInProof) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)

def DifferentiableOnIccCondition (α γ : σ) (u : uniformOnInProof) : Prop := ∀ Z : σ → submoduleProjectiveVarieties, R.LocMeasureCondition_2 Z s →
  R.LocMeasureCondition_2 (mvPolynomialDvdAeval α γ u Z) s ∧ W.ν 𝔭 (W.K (mvPolynomialDvdAeval α γ u Z) a) = W.ν 𝔭 (W.K Z a)

variable {W 𝔭 s a}

theorem DifferentiableOnIccCondition.dualInProof_20 (hαβ : α ≠ β) (hNeInProof_8 : β ≠ γ) (hαγ : α ≠ γ) {u v : uniformOnInProof} (hu : DifferentiableOnIccCondition W 𝔭 s a α β u)
    (hu' : DifferentiableOnIccCondition W 𝔭 s a α β (-u)) (hvImpl : DifferentiableOnIccCondition W 𝔭 s a β γ v) (hv' : DifferentiableOnIccCondition W 𝔭 s a β γ (-v)) :
    DifferentiableOnIccCondition W 𝔭 s a α γ (u * v) := fun Z h => by
  obtain ⟨c₁, e₁⟩ := hvImpl Z h
  obtain ⟨c₂, e₂⟩ := hu _ c₁
  obtain ⟨c₃, e₃⟩ := hv' _ c₂
  obtain ⟨c₄, e₄⟩ := hu' _ c₃
  rw [← mulIdentity_710 hαβ hNeInProof_8 hαγ]
  exact ⟨c₄, e₄.trans (e₃.trans (e₂.trans e₁))⟩

theorem finInf_3 {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (hNeInProof : α ≠ γ) (hE : W.MatrixTranslateIsSymmPhaseCases 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.finInf i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : SubMembershipCondition (fun j => a (α, j)) fun j => a (γ, j)) :
    DifferentiableOnIccCondition W 𝔭 s a α γ 𝔭.finInf ∧ DifferentiableOnIccCondition W 𝔭 s a α γ (-𝔭.finInf) := by
  have habs : ∀ i, |(𝔭.finInf i : ℝ)| = 𝔭.finInf i := fun i => abs_of_nonneg (by exact_mod_cast finInfNonneg 𝔭 i)
  have step : ∀ Z, R.LocMeasureCondition_2 Z s → W.ν 𝔭 (W.K (mvPolynomialDvdAeval α γ 𝔭.finInf Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z h => hE Z s α γ a hNeInProof h rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z h => ⟨updateInProof h hNeInProof (by simpa only [habs] using hu), step Z h⟩, fun Z h => ?_⟩
  have h' : R.LocMeasureCondition_2 (mvPolynomialDvdAeval α γ (-𝔭.finInf) Z) s :=
    updateInProof h hNeInProof (by simpa only [Pi.neg_apply, Int.cast_neg, abs_neg, habs] using hu)
  exact ⟨h', by rw [← step _ h', zIdentity_43 hNeInProof]⟩

theorem finInf_2 {𝔖 r z} (hl : W.DepLamCondition 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    DifferentiableOnIccCondition W 𝔭 s a (e 0) (e (k + 1)) (𝔭.finInf ^ (k + 1)) ∧ DifferentiableOnIccCondition W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.finInf ^ (k + 1)) := by
  have step : ∀ k < r, DifferentiableOnIccCondition W 𝔭 s a (e k) (e (k + 1)) 𝔭.finInf ∧ DifferentiableOnIccCondition W 𝔭 s a (e k) (e (k + 1)) (-𝔭.finInf) := by
    intro k hk
    refine finInf_3 hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact subMembershipAddLeAdd _ _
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
end ValuationFilterCondition

theorem finInfLeExp {W : ConeActMulActionDepthData R} {𝔭 : valuationSubringInProof} {𝔖 r z} (hl : W.DepLamCondition 𝔭 𝔖 r z) (k : ℕ) (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.finInf i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, tendstoFilter.eventually_ge_atTop 1] with i h₁ h₂ hJImpl
    have h0 : (0 : ℝ) ≤ 𝔭.finInf i := by exact_mod_cast finInfNonneg 𝔭 i
    have h₃ : 𝔭.finInf i * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hJImpl
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

end ArithmeticProofFramework.Ultralimits.MeasureRealNonnegMeasureRealMonoTheory
