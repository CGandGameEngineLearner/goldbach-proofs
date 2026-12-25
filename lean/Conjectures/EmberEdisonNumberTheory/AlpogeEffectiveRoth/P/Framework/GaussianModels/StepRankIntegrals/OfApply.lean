module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

theorem PrimesPminLogPminData.lowInt {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (h : ∀ a, |φ a| ≤ C) : PrimesPminLogPminData φ :=
  ⟨mono, C, fun a => (h a).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h a)) (by simp))⟩

theorem mulGt_53 (t : ℝ≥0) : PrimesPminLogPminData fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by simp) t.2⟩

theorem addIdentity_144 (x V : L2Filtration L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  have e : ((fun a => (t : ℝ) * a) + fun a => (s : ℝ) * a) = fun a => ((s + t : ℝ≥0) : ℝ) * a := by
    funext a; simp only [Pi.add_apply, NNReal.coe_add]; ring
  rw [boxMidIdentityEq, boxMidIdentityEq x, boxMidIdentityEq x, maxMinEq t (mulGt_53 t), maxMinEq s (mulGt_53 s),
    addIdentity_235 _ _ _ _ (e ▸ mulGt_53 (s + t)), maxMinEq (s + t) (mulGt_53 _)]
  simp only [e]

theorem distBound_249 {φ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a) (V x y : L2Filtration L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  have hρ : PrimesPminLogPminData fun a => K * a - φ a := by
    obtain ⟨C, hC⟩ := hφ.rankLePow
    obtain ⟨C', hC'⟩ := (mulGt_53 K).rankLePow
    exact ⟨h, C' + C, fun a => (abs_sub _ _).trans (by linarith [hC a, hC' a])⟩
  have e : (fun a => K * a - φ a) + φ = fun a => (K : ℝ) * a := by funext a; simp
  have split : ∀ z : L2Filtration L, z ⊞₂ K • V = comp _ hρ V ⊞₂ (z ⊞₂ comp φ hφ V) := fun z => by
    rw [boxMidIdentityEq z (comp φ hφ V), addIdentity_235 _ _ _ _ (e ▸ mulGt_53 K), boxMidIdentityEq z,
      maxMinEq K (mulGt_53 K)]
    simp only [e]
  rw [split x, split y]
  simpa only [dist_self, zero_add] using distBound (comp _ hρ V) _ (comp _ hρ V) _

def of_applyInProof (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def maxMin_6 (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ := ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

theorem monotoneOfApply : Monotone (of_applyInProof s ρ) := fun a b h => Finset.sum_le_sum fun g _ => by
  split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₁.trans h) h₂ | exact ρ.2

theorem ofApplyLeCard (a : ℝ) : |of_applyInProof s ρ a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  split_ifs <;> simp

theorem ofApply_4 : PrimesPminLogPminData (of_applyInProof s ρ) := .lowInt (monotoneOfApply s ρ) (ofApplyLeCard s ρ)

theorem ofApplyBound {g a : ℝ} (hg : g ∈ s) (h : a < g) : of_applyInProof s ρ a + ρ ≤ of_applyInProof s ρ g := by
  classical
  rw [of_applyInProof, of_applyInProof, ← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg, ite_eq_right h.not_ge,
    ite_eq_left le_rfl]
  have := monotoneOfApply (s.erase g) ρ h.le
  simp only [of_applyInProof] at this
  linarith

theorem maxMinLeCard (n : ℕ) (a : ℝ) : |maxMin_6 s ρ n a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right ρ.2 (max_le zero_le_one (min_le_left _ _))

theorem maxMin_15 (n : ℕ) : PrimesPminLogPminData (maxMin_6 s ρ n) :=
  .lowInt (fun a b h => Finset.sum_le_sum fun g _ => by gcongr) (maxMinLeCard s ρ n)

theorem monotoneGtCard (n : ℕ) : Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - maxMin_6 s ρ n a := by
  intro a b h
  have projIccZeroLeOne : ∀ u v : ℝ, u ≤ v → max 0 (min 1 v) - max 0 (min 1 u) ≤ v - u := fun u v huv => by
    simp only [max_def, min_def]; split_ifs <;> linarith
  have : maxMin_6 s ρ n b - maxMin_6 s ρ n a ≤ ∑ _g ∈ s, (ρ : ℝ) * (n * (b - a)) := by
    rw [maxMin_6, maxMin_6, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((projIccZeroLeOne _ _ (by gcongr)).trans_eq (by ring)) ρ.2
  simp only [Finset.sum_const, nsmul_eq_mul] at this
  push_cast
  linarith

theorem tendstoGtMaxMin (a : ℝ) : Tendsto (fun n => maxMin_6 s ρ n a) atTop (𝓝 (of_applyInProof s ρ a)) := by
  refine tendsto_finsetSum s fun g _ => tendsto_const_nhds.congr' ?_
  split_ifs with h
  · refine .of_forall fun n => ?_
    have : (0 : ℝ) ≤ n * (a - g) := by have := sub_nonneg.2 h; positivity
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  · have neg : a - g < 0 := by linarith
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg neg).eventually_le_atBot (-1)] with n hn
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]

theorem tendstoGtMaxMin_2 (V : L2Filtration L) :
    Tendsto (fun n => comp _ (maxMin_15 s ρ n) V) atTop (𝓝 (comp _ (ofApply_4 s ρ) V)) := by
  have lim : Tendsto (fun n => ∫ a, (maxMin_6 s ρ n a - of_applyInProof s ρ a) ^ 2 ∂V.rankMeasure) atTop (𝓝 (∫ _, (0 : ℝ) ∂V.rankMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2) (fun n => ?_)
      (integrable_const _) (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · exact (((maxMin_15 s ρ n).mono.measurable.sub (monotoneOfApply s ρ).measurable).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [maxMinLeCard s ρ n a, ofApplyLeCard s ρ a])) 2
    · simpa using ((tendstoGtMaxMin s ρ a).sub_const (of_applyInProof s ρ a)).pow 2
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  simp only [← distEqIntegral _ _ (maxMin_15 s ρ _) (ofApply_4 s ρ), integral_zero] at lim
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using lim.sqrt

private theorem _root_.Filter.Tendsto.tendstoGtAtTop_90 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {W : ℕ → X}
    {W₀ : X} (h : Tendsto W atTop (𝓝 W₀)) (z : X) : Tendsto (fun n => z ⊞₂ W n) atTop (𝓝 (z ⊞₂ W₀)) :=
  ((continuousGt.comp (Continuous.prodMk_right z)).tendsto W₀).comp h

theorem distGe_2 (V x y : L2Filtration L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (ofApply_4 s ρ) V) (y ⊞₂ comp _ (ofApply_4 s ρ) V) := by
  refine ge_of_tendsto' (((tendstoGtMaxMin_2 s ρ V).tendstoGtAtTop_90 x).dist ((tendstoGtMaxMin_2 s ρ V).tendstoGtAtTop_90 y))
    fun n => ?_
  exact ciInf_le_of_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _
    (distBound_249 _ (monotoneGtCard s ρ n) V x y)

theorem stepBoundInProof_58 {φ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (V : L2Filtration L) (g : ℝ) : V.step g ≤ (comp φ hφ V).step (φ g) :=
  le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g (le_refl (φ g)) le_rfl

theorem stepBoundInProof_44 {φ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (V : L2Filtration L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g :=
  iSup₂_le fun b hb => V.anti (not_lt.1 fun l => (h b l).not_ge hb)

theorem stepBoundInProof_33 {φ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (V : L2Filtration L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g :=
  (le_or_gt a (φ g)).imp (fun h => (stepBoundInProof_58 hφ V g).trans ((comp φ hφ V).anti h))
    fun h => stepBoundInProof_44 hφ V fun _ hb => (hφ.mono hb.le).trans_lt h

theorem cLeStep {x Z : L2Filtration L} {A α β : ℝ} (hx : LowStepFtopData x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (completionIdentity : α + 2 * A ≤ β) (t : ℝ) : c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  refine (le_or_gt t (-A + β)).imp (fun h => ?_) fun h => ?_
  · refine le_trans ?_ ((stepBoundInProof_3 x Z (-A) β).trans ((x ⊞₂ Z).anti h))
    rwa [hx.low _ le_rfl, top_inf_eq]
  · obtain ⟨t', h₁, h₂⟩ := exists_between h
    rw [stepEqIcc]
    refine iInf₂_le_of_le t' h₂ (iSup_le fun a => ?_)
    rcases le_or_gt a A with ha | ha
    · exact inf_le_right.trans (hα _ (by linarith))
    · rw [hx.high a ha, bot_inf_eq]; exact bot_le

theorem stepLeOfApply {x : L2Filtration L} {A : ℝ≥0} (hx : LowStepFtopData x A) (V : L2Filtration L) {g : ℝ} (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (ofApply_4 s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (ofApply_4 s (2 * A)) V).step t ≤ V.step g := by
  refine cLeStep hx (α := of_applyInProof s (2 * A) g - 2 * A) (stepBoundInProof_58 _ V g)
    (fun a ha => stepBoundInProof_44 _ V fun b hb => ?_) (by simp) t
  have := ofApplyBound s (2 * A) hg hb
  push_cast at this
  linarith
end L2Filtration

end ArithmeticProofFramework
