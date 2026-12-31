import Mathlib

open MeasureTheory
open scoped ENNReal

theorem Conjectures.LanglandsBridges.BridgeV1WeylCellQuotientTransport : (by
  classical
  exact
    ∀ (G H Y B M : Type) [Group G] [Group H] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
      [MeasurableSpace H] [MeasurableSpace Y] [MeasurableSpace B] [MeasurableSpace M]
      (ν : MeasureTheory.Measure H) (ξ : MeasureTheory.Measure Y)
      (μ : MeasureTheory.Measure B) [MeasureTheory.SigmaFinite ν]
      [MeasureTheory.SigmaFinite ξ] [MeasureTheory.IsProbabilityMeasure μ]
      (A : Set H) (α : H → H) (β : Y → Y) (k : Y → H)
      (d e : ℝ) (j : B × Y → M) (l : M → B × Y)
      (r : M → G) (Q : Subgroup G) (ι : H →* G) (s : Y → G) (w z : G),
      let m := MeasureTheory.Measure.map j (μ.prod ξ)
      let T := fun p : H × Y => (α p.1 * k p.2, β p.2)
      let θ := fun t => j ((l t).1, β (l t).2)
      let a := w*z*w⁻¹
      MeasurableSet A → ν A ≠ 0 → ν A ≠ ⊤ →
      Measurable α → Measurable β → Measurable T → Measurable j → Measurable l →
      (∀ᵐ p ∂(μ.prod ξ), l (j p) = p) →
      0 < d → 0 < e →
      (∀ h, MeasureTheory.MeasurePreserving (fun x => x*h) ν ν) →
      MeasureTheory.Measure.map α ν = ENNReal.ofReal e • ν →
      MeasureTheory.Measure.map T (ν.prod ξ) = ENNReal.ofReal d • (ν.prod ξ) →
      Measurable r → MeasurableSet {x | ∃ q ∈ Q, ∃ q' ∈ Q, x = q * a * q'} →
      (∀ h, w * ι h * w⁻¹ ∈ Q) →
      (∀ y, s y * z = z * ι (k y) * s (β y)) →
      (∀ᵐ p ∂(μ.prod ξ), ∃ q ∈ Q, r (j p) = q * w * s p.2) →
      MeasureTheory.Measure.map β ξ = ENNReal.ofReal (d/e) • ξ ∧
      Measurable θ ∧ MeasureTheory.Measure.map θ m = ENNReal.ofReal (d/e) • m ∧
      ∀ᵐ t ∂m, ∃ q ∈ Q, ∃ q' ∈ Q, r t * z = q * a * q' * r (θ t)) := by
  classical
  intro G H Y B M _ _ _ _ _ _ _ _ _ ν ξ μ _ _ _ A α β k d e j l r Q ι s w z
  intro m T θ a hA h0 ht hα hβ hT hj hl hlj hd he hright ha htot hr hcell hw hs hrep
  have hb : ξ.map β = ENNReal.ofReal (d/e) • ξ := by
    ext S hS
    have hrect := hA.prod hS
    have htst : (Measure.map T (ν.prod ξ)) (A ×ˢ S) =
        (ENNReal.ofReal d • (ν.prod ξ)) (A ×ˢ S) := by rw [htot]
    rw [Measure.map_apply hT hrect, smul_apply, smul_eq_mul,
      Measure.prod_prod, Measure.prod_apply_symm (hT hrect)] at htst
    have hsec : (fun y => ν ((fun x => (x,y)) ⁻¹' (T ⁻¹' (A ×ˢ S)))) =
        (β ⁻¹' S).indicator (fun _ => ENNReal.ofReal e * ν A) := by
      funext y
      by_cases hy : β y ∈ S
      · rw [Set.indicator_of_mem (show y ∈ β ⁻¹' S from hy)]
        have heq : (fun x => (x,y)) ⁻¹' (T ⁻¹' (A ×ˢ S)) =
            α ⁻¹' ((fun x => x * k y) ⁻¹' A) := by
          ext x
          simp [T, hy]
        rw [heq, ← Measure.map_apply hα ((hright (k y)).measurable hA), ha,
          smul_apply, smul_eq_mul, ← Measure.map_apply (hright (k y)).measurable hA,
          (hright (k y)).map_eq]
      · have hempty : (fun x => (x,y)) ⁻¹' (T ⁻¹' (A ×ˢ S)) = ∅ := by
          ext x
          simp [T, hy]
        rw [hempty, measure_empty, Set.indicator_of_notMem (show y ∉ β ⁻¹' S from hy)]
    rw [hsec, lintegral_indicator (hβ hS), setLIntegral_const] at htst
    rw [Measure.map_apply hβ hS, smul_apply, smul_eq_mul]
    apply (ENNReal.mul_right_inj (mul_ne_zero (ENNReal.ofReal_pos.mpr he).ne' h0)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht)).mp
    rw [htst]
    have hde : ENNReal.ofReal e * ENNReal.ofReal (d/e) = ENNReal.ofReal d := by
      rw [← ENNReal.ofReal_mul he.le, mul_div_cancel₀ _ he.ne']
    conv_lhs => rw [← hde]
    ac_rfl
  let F : B × Y → B × Y := fun p => (p.1, β p.2)
  have hF : Measurable F := measurable_fst.prodMk (hβ.comp measurable_snd)
  have hpush : (μ.prod ξ).map F = ENNReal.ofReal (d/e) • μ.prod ξ := by
    ext S hS
    rw [Measure.map_apply hF hS, smul_apply, smul_eq_mul,
      Measure.prod_apply (hF hS), Measure.prod_apply hS,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro b
    change ξ (β ⁻¹' ((fun y => (b,y)) ⁻¹' S)) = _
    have hslice : Measurable (fun y : Y => (b,y)) := measurable_const.prodMk measurable_id
    rw [← Measure.map_apply hβ (hslice hS), hb,
      smul_apply, smul_eq_mul]
  have hθ : Measurable θ := hj.comp (hF.comp hl)
  have hcomm : θ ∘ j =ᵐ[μ.prod ξ] j ∘ F := by
    filter_upwards [hlj] with p hp
    exact congrArg (j ∘ F) hp
  refine ⟨hb, hθ, ?_, ?_⟩
  · unfold m
    rw [Measure.map_map hθ hj, Measure.map_congr hcomm, ← Measure.map_map hj hF,
      hpush]
    ext U hU
    rw [Measure.map_apply hj hU, smul_apply, smul_apply, Measure.map_apply hj hU]
  · let C := {x | ∃ q ∈ Q, ∃ q' ∈ Q, x = q * a * q'}
    let D := fun t => r t * z * (r (θ t))⁻¹
    have hD : Measurable D := (hr.mul measurable_const).mul (hr.comp hθ).inv
    have hrepF : ∀ᵐ p ∂(μ.prod ξ), ∃ q ∈ Q, r (j (F p)) = q * w * s (F p).2 := by
      have haux : ∀ᵐ p ∂((μ.prod ξ).map F), ∃ q ∈ Q, r (j p) = q * w * s p.2 := by
        rw [hpush]
        exact Measure.ae_smul_measure hrep _
      exact ae_of_ae_map hF.aemeasurable haux
    have hall : ∀ᵐ t ∂m, D t ∈ C := by
      apply (ae_map_iff hj.aemeasurable (hD hcell)).2
      filter_upwards [hrep, hrepF, hcomm] with p hp hp' hc
      obtain ⟨q,hq,hqeq⟩ := hp
      obtain ⟨u,hu,hueq⟩ := hp'
      refine ⟨q,hq,w * ι (k p.2) * w⁻¹ * u⁻¹, Q.mul_mem (hw _) (Q.inv_mem hu), ?_⟩
      change θ (j p) = j (F p) at hc
      unfold D
      rw [hc, hqeq, hueq, mul_assoc (q * w), hs]
      change _ * (z * ι (k p.2) * s (β p.2)) * (u * w * s (β p.2))⁻¹ =
        q * (w*z*w⁻¹) * (w * ι (k p.2) * w⁻¹ * u⁻¹)
      group
    filter_upwards [hall] with t ht'
    obtain ⟨q,hq,u,hu,heq⟩ := ht'
    exact ⟨q,hq,u,hu, mul_inv_eq_iff_eq_mul.mp heq⟩
