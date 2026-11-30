import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Averaging a constant term along a real translation

A period integral over a lattice fundamental domain can be averaged over
any continuous path of translations. The absolute integral of each
translated function is the same by invariance of the fundamental domain
integral. This gives Fubini even for unbounded fundamental domains.
-/

open MeasureTheory
open scoped Pointwise

namespace ERH.DKRibet

/-- A zero line average through every point annihilates the integral over
any fundamental domain of the group of periods. -/
theorem setIntegral_eq_zero_of_translation_average
    {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    {μ : Measure A} [μ.IsAddLeftInvariant] [SigmaFinite μ]
    {Γ : AddSubgroup A} [Countable Γ] {S : Set A} (hS : IsAddFundamentalDomain Γ S μ)
    {f : A → ℂ} (hf : Continuous f) (hinv : ∀ (g : Γ) u, f (g.val + u) = f u)
    {v : ℝ → A} (hv : Continuous v)
    (hzero : ∀ u, (∫ t in (0 : ℝ)..1, f (v t + u)) = 0) :
    ∫ u in S, f u ∂μ = 0 := by
  by_cases hi : IntegrableOn f S μ
  · let ν := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have hone : ν.real Set.univ = 1 := by simp [ν, measureReal_def, Real.volume_Ioc]
    have translate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (b : A → E) (hb : ∀ (g : Γ) u, b (g.val + u) = b u) (z : A) :
        ∫ u in S, b (z + u) ∂μ = ∫ u in S, b u ∂μ := by
      have hp := (measurePreserving_add_left μ z).setIntegral_image_emb
        (measurableEmbedding_addLeft z) b S
      exact hp.symm.trans ((hS.vadd_of_comm z).setIntegral_eq hS hb)
    have hi' (t : ℝ) : IntegrableOn (fun u ↦ f (v t + u)) S μ :=
      ((measurePreserving_add_left μ (v t)).integrableOn_image (measurableEmbedding_addLeft _)).mp
        (((hS.vadd_of_comm (v t)).integrableOn_iff hS hinv).mpr hi)
    let H (t : ℝ) (u : A) := f (v t + u)
    have hcont : Continuous (Function.uncurry H) :=
      hf.comp ((hv.comp continuous_fst).add continuous_snd)
    have hprod : Integrable (Function.uncurry H) (ν.prod (μ.restrict S)) := by
      refine (integrable_prod_iff hcont.aestronglyMeasurable).mpr ⟨ae_of_all _ hi', ?_⟩
      have he (t : ℝ) : ∫ u in S, ‖H t u‖ ∂μ = ∫ u in S, ‖f u‖ ∂μ :=
        translate (fun u ↦ ‖f u‖) (fun g u ↦ congrArg norm (hinv g u)) (v t)
      simp_rw [Function.uncurry_apply_pair, he]
      exact integrable_const _
    have ht (t : ℝ) : ∫ u in S, H t u ∂μ = ∫ u in S, f u ∂μ := translate f hinv (v t)
    have hu (u : A) : ∫ t, H t u ∂ν = 0 := by
      simpa only [intervalIntegral.integral_of_le zero_le_one] using hzero u
    have he := integral_integral_swap hprod
    simpa only [ht, hu, integral_const, hone, one_smul, smul_zero] using he
  · exact integral_undef hi

end ERH.DKRibet
