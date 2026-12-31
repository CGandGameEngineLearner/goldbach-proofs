import Mathlib

theorem pp_unit (c α β : ℂ) (hc : ‖c‖ = 1) : star (c * α) * (c * β) = star α * β := by
  have h1 : star c * c = 1 := by
    have h2 : star c * c = ((Complex.normSq c : ℝ) : ℂ) := Complex.normSq_eq_conj_mul_self.symm
    rw [h2, Complex.normSq_eq_norm_sq, hc]
    norm_num
  rw [star_mul']
  linear_combination (star α * β) * h1

theorem pp_scale (B α β c : ℂ) (hB : B ≠ 0) (hc : c ≠ 0) :
    star (α / c) * (β / c) = ((‖B‖ ^ 2 : ℝ) : ℂ) * (star (α / (c * B)) * (β / (c * B))) := by
  have h2 : star B * B = ((‖B‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.normSq_eq_conj_mul_self.symm
  have e : ∀ z : ℂ, z / c = B * (z / (c * B)) := fun z => by field_simp
  rw [e α, e β, star_mul', ← h2]
  ring

theorem Conjectures.LanglandsBridges.BridgeV2CentralPeterssonPairing : (by
  classical
  exact
    ∀ (G Y : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
      (Δ : Subgroup G) (p : G → Y) (μ : MeasureTheory.Measure Y)
      [MeasureTheory.IsFiniteMeasureOnCompacts μ] [MeasureTheory.Measure.IsOpenPosMeasure μ]
      (R : G → Y → Y) (b : G →* ℂˣ) (χ : Δ →* ℂˣ)
      (V : Submodule ℂ (G → ℂ)),
    Topology.IsQuotientMap p →
    (∀ x y, p x = p y ↔ x*y⁻¹ ∈ Δ) →
    (∀ g, MeasureTheory.MeasurePreserving (R g) μ μ) →
    (∀ g x, R g (p x) = p (x*g)) →
    Continuous b →
    (∀ t : Δ, ‖(χ t : ℂ)‖ = ‖(b t.val : ℂ)‖) →
    (∀ f ∈ V, Continuous f ∧ (∀ t : Δ, ∀ x, f (t.val*x) = (χ t : ℂ) * f x) ∧
      ∃ C : Set G, IsCompact C ∧ ∀ x, f x ≠ 0 → ∃ t : Δ, ∃ y ∈ C, x = t.val*y) →
    ∃ P : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V,
      (∀ x : V, x ≠ 0 → 0 < (P x x).re) ∧
      (∀ x y, P x y = star (P y x)) ∧
      (∀ g (x y u z : V), u.val = (fun h => x.val (h*g)) →
        z.val = (fun h => y.val (h*g)) →
        P u z = ((‖(b g : ℂ)‖ ^ 2 : ℝ) : ℂ) * P x y) ∧
      ∀ x y : V, ∃ F : Y → ℂ, Continuous F ∧ HasCompactSupport F ∧
        (∀ g, F (p g) = star (x.val g / (b g : ℂ)) * (y.val g / (b g : ℂ))) ∧
        MeasureTheory.Integrable F μ ∧ P x y = ∫ t, F t ∂μ) := by
  classical
  intro G Y _ _ _ _ _ _ _ Δ p μ _ _ R b χ V hp hpΔ hR hRp hb hχ hV
  have hb0 : ∀ g, (b g : ℂ) ≠ 0 := fun g => (b g).ne_zero
  have hbc : Continuous fun g => (b g : ℂ) := Units.continuous_val.comp hb
  let sec : Y → G := fun t => (hp.surjective t).choose
  have hsec : ∀ t, p (sec t) = t := fun t => (hp.surjective t).choose_spec
  let F : (G → ℂ) → (G → ℂ) → Y → ℂ := fun x y t =>
    star (x (sec t) / (b (sec t) : ℂ)) * (y (sec t) / (b (sec t) : ℂ))
  have hF : ∀ x ∈ V, ∀ y ∈ V, ∀ g, F x y (p g) = star (x g / (b g : ℂ)) * (y g / (b g : ℂ)) := by
    intro x hx y hy g
    have h1 := (hpΔ _ _).1 (hsec (p g))
    have h2 : sec (p g) = (sec (p g) * g⁻¹) * g := by group
    have h3 : ∀ z ∈ V, z (sec (p g)) / (b (sec (p g)) : ℂ) =
        ((χ ⟨_, h1⟩ : ℂ) / (b (sec (p g) * g⁻¹) : ℂ)) * (z g / (b g : ℂ)) := by
      intro z hz
      have h4 := (hV z hz).2.1 ⟨_, h1⟩ g
      rw [← h2] at h4
      have h5 : (b (sec (p g)) : ℂ) = (b (sec (p g) * g⁻¹) : ℂ) * (b g : ℂ) := by
        rw [← Units.val_mul, ← map_mul, ← h2]
      rw [h4, h5]
      exact mul_div_mul_comm _ _ _ _
    show star (x (sec (p g)) / _) * (y (sec (p g)) / _) = _
    rw [h3 x hx, h3 y hy]
    refine pp_unit _ _ _ ?_
    rw [norm_div, hχ ⟨_, h1⟩]
    exact div_self (norm_ne_zero_iff.2 (hb0 _))
  have hFc : ∀ x ∈ V, ∀ y ∈ V, Continuous (F x y) := by
    intro x hx y hy
    rw [hp.continuous_iff]
    have : F x y ∘ p = fun g => star (x g / (b g : ℂ)) * (y g / (b g : ℂ)) :=
      funext (hF x hx y hy)
    rw [this]
    exact (((hV x hx).1.div hbc hb0).star).mul ((hV y hy).1.div hbc hb0)
  have hFs : ∀ x ∈ V, ∀ y ∈ V, HasCompactSupport (F x y) := by
    intro x hx y hy
    obtain ⟨C, hC, hC1⟩ := (hV y hy).2.2
    refine HasCompactSupport.intro (hC.image hp.continuous) fun t ht => ?_
    obtain ⟨g, rfl⟩ := hp.surjective t
    rw [hF x hx y hy]
    by_cases h : y g = 0
    · rw [h, zero_div, mul_zero]
    · obtain ⟨d, c, hc, rfl⟩ := hC1 g h
      refine absurd ⟨c, hc, ?_⟩ ht
      rw [hpΔ]
      have h6 : c * (d.val * c)⁻¹ = d.val⁻¹ := by group
      rw [h6]
      exact Δ.inv_mem d.2
  have hFi : ∀ x ∈ V, ∀ y ∈ V, MeasureTheory.Integrable (F x y) μ := fun x hx y hy =>
    (hFc x hx y hy).integrable_of_hasCompactSupport (hFs x hx y hy)
  let P : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V :=
    { toFun := fun x =>
        { toFun := fun y => ∫ t, F x.val y.val t ∂μ
          map_add' := fun y z => by
            rw [← MeasureTheory.integral_add (hFi _ x.2 _ y.2) (hFi _ x.2 _ z.2)]
            congr 1
            funext t
            show star _ * ((y.val _ + z.val _) / _) = star _ * _ + star _ * _
            rw [add_div, mul_add]
          map_smul' := fun c y => by
            show _ = c • ∫ t, F x.val y.val t ∂μ
            rw [← MeasureTheory.integral_smul]
            congr 1
            funext t
            show star _ * ((c * y.val _) / _) = c * (star _ * _)
            rw [mul_div_assoc, mul_left_comm] }
      map_add' := fun x z => by
        ext y
        show ∫ t, F (x+z).val y.val t ∂μ = ∫ t, F x.val y.val t ∂μ + ∫ t, F z.val y.val t ∂μ
        rw [← MeasureTheory.integral_add (hFi _ x.2 _ y.2) (hFi _ z.2 _ y.2)]
        congr 1
        funext t
        show star ((x.val _ + z.val _) / _) * _ = star _ * _ + star _ * _
        rw [add_div, star_add, add_mul]
      map_smul' := fun c x => by
        ext y
        show ∫ t, F (c • x).val y.val t ∂μ = (star c) • ∫ t, F x.val y.val t ∂μ
        rw [← MeasureTheory.integral_smul]
        congr 1
        funext t
        show star ((c * x.val _) / _) * _ = star c * (star _ * _)
        rw [mul_div_assoc, star_mul', mul_assoc] }
  have hP : ∀ x y : V, P x y = ∫ t, F x.val y.val t ∂μ := fun x y => rfl
  refine ⟨P, ?_, ?_, ?_, fun x y => ⟨F x.val y.val, hFc _ x.2 _ y.2, hFs _ x.2 _ y.2,
    hF _ x.2 _ y.2, hFi _ x.2 _ y.2, rfl⟩⟩
  · intro x hx
    have h1 : ∃ g, x.val g ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (Subtype.ext (funext h))
    obtain ⟨g, hg⟩ := h1
    have h2 : (P x x).re = ∫ t, (F x.val x.val t).re ∂μ :=
      (Complex.reCLM.integral_comp_comm (hFi _ x.2 _ x.2)).symm
    have h3 : ∀ t, (F x.val x.val t).re = Complex.normSq (x.val (sec t) / (b (sec t) : ℂ)) := by
      intro t
      show (star _ * _ : ℂ).re = _
      have := Complex.normSq_eq_conj_mul_self (z := x.val (sec t) / (b (sec t) : ℂ))
      exact (congrArg Complex.re this).symm
    rw [h2]
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p g)
      (Complex.continuous_re.comp (hFc _ x.2 _ x.2))
      ((hFs _ x.2 _ x.2).comp_left Complex.zero_re) (fun t => ?_) ?_
    · show 0 ≤ (F x.val x.val t).re
      rw [h3]
      exact Complex.normSq_nonneg _
    · have h4 := hF _ x.2 _ x.2 g
      have h5 := Complex.normSq_eq_conj_mul_self (z := x.val g / (b g : ℂ))
      have h6 : (F x.val x.val (p g)).re = Complex.normSq (x.val g / (b g : ℂ)) := by
        rw [h4]
        exact (congrArg Complex.re h5).symm
      rw [h6]
      exact fun h => div_ne_zero hg (hb0 g) (Complex.normSq_eq_zero.1 h)
  · intro x y
    rw [hP, hP]
    refine Eq.trans ?_ (integral_conj (f := F y.val x.val) (μ := μ))
    congr 1
    funext t
    show star _ * _ = star (star _ * _)
    rw [star_mul', star_star, mul_comm]
  · intro g x y u z hu hz
    rw [hP, hP, ← MeasureTheory.integral_const_mul]
    have h1 : ∀ t, F u.val z.val t =
        ((‖(b g : ℂ)‖ ^ 2 : ℝ) : ℂ) * F x.val y.val (R g t) := by
      intro t
      obtain ⟨h, rfl⟩ := hp.surjective t
      rw [hRp, hF _ u.2 _ z.2, hF _ x.2 _ y.2, hu, hz, map_mul, Units.val_mul]
      exact pp_scale _ _ _ _ (hb0 g) (hb0 h)
    simp only [h1]
    have h2 : Continuous fun t => ((‖(b g : ℂ)‖ ^ 2 : ℝ) : ℂ) * F x.val y.val t :=
      continuous_const.mul (hFc _ x.2 _ y.2)
    have h3 := MeasureTheory.integral_map (μ := μ) (hR g).measurable.aemeasurable
      (f := fun t => ((‖(b g : ℂ)‖ ^ 2 : ℝ) : ℂ) * F x.val y.val t) h2.aestronglyMeasurable
    rw [(hR g).map_eq] at h3
    exact h3.symm
