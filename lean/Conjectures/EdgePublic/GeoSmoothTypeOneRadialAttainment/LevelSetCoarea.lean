import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.LevelSetCurves

/-!
  Tonelli coarea formula on regular values (`coarea_levelSet`) using a countable cover of
  `ball2 R ∩ g ⁻¹' Ureg` by flow-box charts from `LevelSetCurves.lean` and a disjoint Borel
  partition `E_n = V_n \ ⋃_{i < n} V_i`.
-/

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical ENNReal

private lemma coarea_det_tri (a b : ℝ) :
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)).det = b := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)).toLinearMap
  change L.det = b
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).symm
  have hconj : L.det = (e.conj L).det := (LinearMap.det_conj L e).symm
  rw [hconj, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
  simp [e, L, LinearEquiv.conj_apply]

private lemma ennreal_mul_div_cancel_mid {a b c : ℝ≥0∞} (hb0 : b ≠ 0) (hbt : b ≠ ⊤) :
    (b / c) * (a / b) = a / c := by
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  calc (c⁻¹ * b) * (b⁻¹ * a) = c⁻¹ * ((b * b⁻¹) * a) := by ac_rfl
    _ = c⁻¹ * (1 * a) := by rw [ENNReal.mul_inv_cancel hb0 hbt]
    _ = c⁻¹ * a := by rw [one_mul]

/-- Single `y`-graph chart lemma for the Tonelli coarea formula. -/
private lemma coarea_chart_y {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R : ℝ}
    {Ureg E : Set ℝ} (hUreg_open : IsOpen Ureg) (hE_meas : MeasurableSet E) (_hE_sub : E ⊆ Ureg)
    (m : ℝ → ℕ) (L : ∀ c, Fin (m c) → ℝ) (γ : ∀ c, Fin (m c) → ℝ → ℝ × ℝ)
    (hγ_mem : ∀ c ∈ Ureg, ∀ k s, γ c k s ∈ levelSet2 g R c)
    (hγ_per : ∀ c ∈ Ureg, ∀ k s, γ c k (s + L c k) = γ c k s)
    (hγ_der : ∀ c ∈ Ureg, ∀ k s, HasDerivAt (γ c k) (tangG g (γ c k s)) s)
    (hγ_inj : ∀ c ∈ Ureg, ∀ k s₁ s₂, s₁ ∈ Ico 0 (L c k) → s₂ ∈ Ico 0 (L c k) → γ c k s₁ = γ c k s₂ → s₁ = s₂)
    (hγ_disj : ∀ c ∈ Ureg, ∀ k₁ k₂ s₁ s₂, γ c k₁ s₁ = γ c k₂ s₂ → k₁ = k₂)
    (hγ_cov : ∀ c ∈ Ureg, (⋃ k : Fin (m c), γ c k '' Ico 0 (L c k)) = levelSet2 g R c)
    {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ ball2 R ∩ g ⁻¹' Ureg) (hgy : gradGy g q₀ ≠ 0) :
    ∃ (V : Set (ℝ × ℝ)), IsOpen V ∧ q₀ ∈ V ∧ V ⊆ ball2 R ∩ g ⁻¹' Ureg ∧
      ∀ (Q : Set (ℝ × ℝ)), MeasurableSet Q → Q ⊆ V →
        ∃ (fQ : ℝ → ℝ≥0∞), Measurable fQ ∧
          ∫⁻ q in Q ∩ g ⁻¹' E, H q = ∫⁻ c in E, fQ c ∧
          ∀ c ∈ Ureg, fQ c = ∑ k : Fin (m c), ∫⁻ s in Ico (0 : ℝ) (L c k) ∩ (γ c k) ⁻¹' Q,
            H (γ c k s) / ENNReal.ofReal (normGradG g (γ c k s)) := by
  obtain ⟨x₁, x₂, y₁, y₂, c₁, c₂, h2, hx1, hx2, hy1, hy2, hc1, hc2, hprop, huniq⟩ := local_chart_y hg hgy
  let φ : ℝ × ℝ → ℝ × ℝ := fun r => (r.1, h2 r.1 r.2)
  let W0 : Set (ℝ × ℝ) := (Ioo x₁ x₂ ×ˢ (Ioo c₁ c₂ ∩ Ureg)) ∩ φ ⁻¹' ball2 R
  have hφ_cont : ContinuousOn φ (Ioo x₁ x₂ ×ˢ Ioo c₁ c₂) := fun r hr => by
    have hr' : r.1 ∈ Ioo x₁ x₂ ∧ r.2 ∈ Ioo c₁ c₂ := hr
    have hcd : ContDiffAt ℝ 2 (Function.uncurry h2) (r.1, r.2) := (hprop r.1 hr'.1 r.2 hr'.2).2.2.2.2.1
    exact (continuousAt_fst.prodMk hcd.continuousAt).continuousWithinAt
  have hW0_open : IsOpen W0 :=
    (hφ_cont.mono fun r (hr : r ∈ Ioo x₁ x₂ ×ˢ (Ioo c₁ c₂ ∩ Ureg)) => ⟨hr.1, hr.2.1⟩).isOpen_inter_preimage
      (isOpen_Ioo.prod (isOpen_Ioo.inter hUreg_open)) (isOpen_ball2 R)
  have hq₀_eq : φ (q₀.1, g q₀) = q₀ := Prod.ext rfl (huniq q₀ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ ⟨hc1, hc2⟩).symm
  have hW0_mem : (q₀.1, g q₀) ∈ W0 :=
    ⟨⟨⟨hx1, hx2⟩, ⟨⟨hc1, hc2⟩, hq₀.2⟩⟩, by rw [Set.mem_preimage, hq₀_eq]; exact hq₀.1⟩
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hW0_open (q₀.1, g q₀) hW0_mem
  let A : Set ℝ := Ioo (q₀.1 - δ / 2) (q₀.1 + δ / 2)
  let C : Set ℝ := Ioo (g q₀ - δ / 2) (g q₀ + δ / 2)
  have hAC_sub : A ×ˢ C ⊆ W0 := fun r hr => hδ_sub (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩,
           by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hr.2.1], by linarith [hr.2.2]⟩⟩)
  let V : Set (ℝ × ℝ) := φ '' (A ×ˢ C)
  have hV_eq : V = (A ×ˢ Ioo y₁ y₂) ∩ g ⁻¹' C := by
    ext q; constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have hm := hAC_sub ⟨hx, ht⟩
      have hp := hprop x hm.1.1 t hm.1.2.1
      exact ⟨⟨hx, hp.1⟩, by rw [Set.mem_preimage, hp.2.1]; exact ht⟩
    · rintro ⟨⟨hqx, hqy⟩, hqg⟩
      change g q ∈ C at hqg
      have hq_in : q.1 ∈ Ioo x₁ x₂ := (hAC_sub (show (q.1, g q) ∈ A ×ˢ C from ⟨hqx, hqg⟩)).1.1
      have hqg_in : g q ∈ Ioo c₁ c₂ := (hAC_sub (show (q.1, g q) ∈ A ×ˢ C from ⟨hqx, hqg⟩)).1.2.1
      exact ⟨(q.1, g q), ⟨hqx, hqg⟩, Prod.ext rfl (huniq q ⟨hq_in, hqy⟩ hqg_in).symm⟩
  have hV_open : IsOpen V := by
    rw [hV_eq]; exact (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_Ioo.preimage hg.continuous)
  -- Globally measurable extension of `φ` from open `A ×ˢ C`!
  let φe : ℝ × ℝ → ℝ × ℝ := fun r => if r ∈ A ×ˢ C then φ r else (0, 0)
  have hφe_meas : Measurable φe := by
    have hAC_open : IsOpen (A ×ˢ C) := isOpen_Ioo.prod isOpen_Ioo
    have hAC_meas : MeasurableSet (A ×ˢ C) := hAC_open.measurableSet
    refine measurable_of_isOpen fun U hU => ?_
    have hpre : φe ⁻¹' U = ((A ×ˢ C) ∩ φ ⁻¹' U) ∪ ((A ×ˢ C)ᶜ ∩ (fun _ => ((0 : ℝ), (0 : ℝ))) ⁻¹' U) := by
      ext r; by_cases hr : r ∈ A ×ˢ C
      · change φe r ∈ U ↔ (r ∈ A ×ˢ C ∧ φ r ∈ U) ∨ (r ∉ A ×ˢ C ∧ ((0 : ℝ), (0 : ℝ)) ∈ U)
        dsimp only [φe]; rw [ite_eq_left hr]
        exact ⟨fun h => Or.inl ⟨hr, h⟩, fun h => h.elim And.right fun hc => (hc.1 hr).elim⟩
      · change φe r ∈ U ↔ (r ∈ A ×ˢ C ∧ φ r ∈ U) ∨ (r ∉ A ×ˢ C ∧ ((0 : ℝ), (0 : ℝ)) ∈ U)
        dsimp only [φe]; rw [ite_eq_right hr]
        exact ⟨fun h => Or.inr ⟨hr, h⟩, fun h => h.elim (fun hc => (hr hc.1).elim) And.right⟩
    rw [hpre]
    have h1 : IsOpen ((A ×ˢ C) ∩ φ ⁻¹' U) :=
      (hφ_cont.mono fun r hr => ⟨(hAC_sub hr).1.1, (hAC_sub hr).1.2.1⟩).isOpen_inter_preimage hAC_open hU
    exact h1.measurableSet.union (hAC_meas.compl.inter (measurable_const hU.measurableSet))
  refine ⟨V, hV_open, ⟨(q₀.1, g q₀), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hq₀_eq⟩, ?_, ?_⟩
  · rintro q ⟨⟨x, t⟩, hxt, rfl⟩
    have hm := hAC_sub hxt
    exact ⟨hm.2, by rw [Set.mem_preimage, (hprop x hm.1.1 t hm.1.2.1).2.1]; exact hm.1.2.2⟩
  · intro Q hQ_meas hQ_sub
    let kern : ℝ × ℝ → ℝ≥0∞ := fun r =>
      (A ×ˢ C).indicator (fun s => Q.indicator H (φe s) / ENNReal.ofReal |gradGy g (φe s)|) r
    have hkern_meas : Measurable kern := by
      have h1 : Measurable (fun s => Q.indicator H (φe s)) := (hH.indicator hQ_meas).comp hφe_meas
      have h2 : Measurable (fun s => ENNReal.ofReal |gradGy g (φe s)|) :=
        ENNReal.measurable_ofReal.comp ((contDiff_gradGy hg).continuous.abs.measurable.comp hφe_meas)
      exact (h1.div h2).indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    let fQ : ℝ → ℝ≥0∞ := fun c => ∫⁻ x, kern (x, c)
    have hfQ_meas : Measurable fQ := hkern_meas.lintegral_prod_left'
    refine ⟨fQ, hfQ_meas, ?_, ?_⟩
    · -- 2D Jacobian + Tonelli
      let S_Q : Set (ℝ × ℝ) := (A ×ˢ C) ∩ φe ⁻¹' (Q ∩ g ⁻¹' E)
      have hSQ_meas : MeasurableSet S_Q :=
        (isOpen_Ioo.prod isOpen_Ioo).measurableSet.inter
          (hφe_meas (hQ_meas.inter (hg.continuous.measurable hE_meas)))
      have himg : φ '' S_Q = Q ∩ g ⁻¹' E := by
        ext q; constructor
        · rintro ⟨r, ⟨hr, hq⟩, rfl⟩; simp only [Set.mem_preimage, φe, ite_eq_left hr] at hq; exact hq
        · intro hq; obtain ⟨r, hr, rfl⟩ := hQ_sub hq.1
          refine ⟨r, ⟨hr, ?_⟩, rfl⟩
          change φe r ∈ Q ∩ g ⁻¹' E; dsimp only [φe]; rw [ite_eq_left hr]; exact hq
      have hdet : ∀ r ∈ S_Q, HasFDerivWithinAt φ
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((-gradGx g (φ r) / gradGy g (φ r)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (1 / gradGy g (φ r)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) S_Q r := by
        intro r hr
        have hm := hAC_sub hr.1
        have hp := hprop r.1 hm.1.1 r.2 hm.1.2.1
        have hd2 : HasFDerivAt (fun s : ℝ × ℝ => h2 s.1 s.2)
            ((-gradGx g (φ r) / gradGy g (φ r)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (1 / gradGy g (φ r)) • ContinuousLinearMap.snd ℝ ℝ ℝ) r := by
          have hfd : HasFDerivAt (Function.uncurry h2) (fderiv ℝ (Function.uncurry h2) r) r :=
            (hp.2.2.2.2.1.differentiableAt (by norm_num)).hasFDerivAt
          refine hfd.congr_fderiv ?_; apply ContinuousLinearMap.ext; intro v
          have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          conv_lhs => rw [hv]
          simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
          have h1d : HasDerivAt (fun u : ℝ => Function.uncurry h2 (u, r.2))
              (fderiv ℝ (Function.uncurry h2) r (1, 0)) r.1 :=
            (hfd.comp_hasDerivAt r.1
              ((hasDerivAt_id r.1).prodMk (hasDerivAt_const r.1 r.2))).congr_of_eventuallyEq
              (Eventually.of_forall fun _ => rfl)
          have h2d : HasDerivAt (fun v : ℝ => Function.uncurry h2 (r.1, v))
              (fderiv ℝ (Function.uncurry h2) r (0, 1)) r.2 :=
            (hfd.comp_hasDerivAt r.2
              ((hasDerivAt_const r.2 r.1).prodMk (hasDerivAt_id r.2))).congr_of_eventuallyEq
              (Eventually.of_forall fun _ => rfl)
          have h1 : fderiv ℝ (Function.uncurry h2) r (1, 0) = -gradGx g (φ r) / gradGy g (φ r) :=
            h1d.unique hp.2.2.2.2.2.1
          have h2' : fderiv ℝ (Function.uncurry h2) r (0, 1) = 1 / gradGy g (φ r) :=
            h2d.unique hp.2.2.2.2.2.2
          rw [h1, h2']; dsimp only [φ]; ring
        exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hd2).hasFDerivWithinAt
      have hinj : Set.InjOn φ S_Q := by
        intro r₁ hr₁ r₂ hr₂ heq
        dsimp only [φ] at heq
        have h1 : r₁.1 = r₂.1 := (Prod.mk.inj heq).1
        have h2' : r₁.2 = r₂.2 := by
          have := congr_arg g heq
          rw [(hprop r₁.1 (hAC_sub hr₁.1).1.1 r₁.2 (hAC_sub hr₁.1).1.2.1).2.1,
              (hprop r₂.1 (hAC_sub hr₂.1).1.1 r₂.2 (hAC_sub hr₂.1).1.2.1).2.1] at this
          exact this
        exact Prod.ext h1 h2'
      rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSQ_meas hdet hinj,
        ← lintegral_indicator hSQ_meas, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        lintegral_prod_symm _ (by
          have h1 : Measurable (fun r : ℝ × ℝ =>
              ENNReal.ofReal |(1 / gradGy g (φe r))| * H (φe r)) := by
            simp_rw [one_div]
            exact (ENNReal.measurable_ofReal.comp
              (((contDiff_gradGy hg).continuous.measurable.comp hφe_meas).inv.abs)).mul
              (hH.comp hφe_meas)
          refine (h1.indicator hSQ_meas).aemeasurable.congr ?_
          filter_upwards with r
          by_cases hr : r ∈ S_Q
          · have hφr : φe r = φ r := by dsimp only [φe]; exact ite_eq_left hr.1
            simp only [Set.indicator_of_mem hr, coarea_det_tri, hφr]
          · simp only [Set.indicator_of_notMem hr])]
      rw [← lintegral_indicator hE_meas]
      refine lintegral_congr fun c => ?_
      by_cases hcE : c ∈ E
      · rw [Set.indicator_of_mem hcE]; dsimp [fQ]
        refine lintegral_congr fun x => ?_
        simp only [kern]
        by_cases hAC : (x, c) ∈ A ×ˢ C
        · rw [Set.indicator_of_mem hAC]
          have hφxc : φe (x, c) = φ (x, c) := by dsimp only [φe]; exact ite_eq_left hAC
          rw [hφxc]
          by_cases hQ : φ (x, c) ∈ Q
          · have hSQ : (x, c) ∈ S_Q := ⟨hAC, by
              change φe (x, c) ∈ Q ∩ g ⁻¹' E; rw [hφxc]
              exact ⟨hQ, by rw [Set.mem_preimage, (hprop x (hAC_sub hAC).1.1 c (hAC_sub hAC).1.2.1).2.1]; exact hcE⟩⟩
            rw [Set.indicator_of_mem hSQ, Set.indicator_of_mem hQ]
            simp only [coarea_det_tri, abs_inv, one_div, ENNReal.div_eq_inv_mul]
            rw [ENNReal.ofReal_inv_of_pos (abs_pos.mpr (hprop x (hAC_sub hAC).1.1 c (hAC_sub hAC).1.2.1).2.2.1)]
          · have hnotS : (x, c) ∉ S_Q := fun hs => by
              have hq' : φe (x, c) ∈ Q := hs.2.1; rw [hφxc] at hq'; exact hQ hq'
            rw [Set.indicator_of_notMem hnotS, Set.indicator_of_notMem hQ, ENNReal.zero_div]
        · rw [Set.indicator_of_notMem (fun (hs : (x, c) ∈ S_Q) => hAC hs.1), Set.indicator_of_notMem hAC]
      · rw [Set.indicator_of_notMem hcE]
        have h0 : ∀ x : ℝ, (S_Q.indicator (fun r => ENNReal.ofReal |((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((-gradGx g (φ r) / gradGy g (φ r)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (1 / gradGy g (φ r)) • ContinuousLinearMap.snd ℝ ℝ ℝ)).det| * H (φ r))) (x, c) = 0 := fun x => by
          refine Set.indicator_of_notMem (fun (hs : (x, c) ∈ S_Q) => hcE ?_) _
          have hgE : g (φe (x, c)) ∈ E := hs.2.2
          have hφxc : φe (x, c) = φ (x, c) := by dsimp only [φe]; exact ite_eq_left hs.1
          rw [hφxc] at hgE
          rwa [(hprop x (hAC_sub hs.1).1.1 c (hAC_sub hs.1).1.2.1).2.1] at hgE
        rw [lintegral_congr h0, lintegral_zero]
    · -- 1D change of variables for fixed `c ∈ Ureg`
      intro c hc
      by_cases hcC : c ∈ C
      · let Ek : Fin (m c) → Set ℝ := fun k => Ico 0 (L c k) ∩ (γ c k) ⁻¹' Q
        let φk : Fin (m c) → ℝ → ℝ := fun k s => (γ c k s).1
        let g_x : ℝ → ℝ≥0∞ := fun x => Q.indicator H (φ (x, c)) / ENNReal.ofReal |gradGy g (φ (x, c))|
        have hpiece : ∀ k : Fin (m c),
            ∫⁻ s in Ek k, H (γ c k s) / ENNReal.ofReal (normGradG g (γ c k s)) =
            ∫⁻ x in φk k '' Ek k, g_x x := by
          intro k
          have hEk_m : MeasurableSet (Ek k) :=
            measurableSet_Ico.inter ((continuous_iff_continuousAt.mpr fun s => (hγ_der c hc k s).continuousAt).measurable hQ_meas)
          have hinj : Set.InjOn (φk k) (Ek k) := by
            intro s₁ hs₁ s₂ hs₂ heq
            obtain ⟨⟨x₁', t₁'⟩, hxt₁, h1e⟩ := hQ_sub hs₁.2
            obtain ⟨⟨x₂', t₂'⟩, hxt₂, h2e⟩ := hQ_sub hs₂.2
            have ht1' : t₁' = c := by
              have := (hprop x₁' (hAC_sub hxt₁).1.1 t₁' (hAC_sub hxt₁).1.2.1).2.1
              have h1' : (x₁', h2 x₁' t₁') = γ c k s₁ := h1e
              rw [h1', (hγ_mem c hc k s₁).2] at this; exact this.symm
            have ht2' : t₂' = c := by
              have := (hprop x₂' (hAC_sub hxt₂).1.1 t₂' (hAC_sub hxt₂).1.2.1).2.1
              have h2' : (x₂', h2 x₂' t₂') = γ c k s₂ := h2e
              rw [h2', (hγ_mem c hc k s₂).2] at this; exact this.symm
            dsimp only [φk] at heq
            have hp_eq : γ c k s₁ = γ c k s₂ := by
              rw [← h1e, ← h2e, show x₁' = (γ c k s₁).1 from congr_arg Prod.fst h1e,
                  show x₂' = (γ c k s₂).1 from congr_arg Prod.fst h2e, ht1', ht2', heq]
            exact hγ_inj c hc k s₁ s₂ hs₁.1 hs₂.1 hp_eq
          have hder_k : ∀ s ∈ Ek k, HasDerivWithinAt (φk k) (tangG g (γ c k s)).1 (Ek k) s := fun s _ =>
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ_der c hc k s)).hasDerivWithinAt
          rw [lintegral_image_eq_lintegral_abs_deriv_mul hEk_m hder_k hinj]
          refine setLIntegral_congr_fun hEk_m fun s hs => ?_
          obtain ⟨⟨x', t'⟩, hxt, he⟩ := hQ_sub hs.2
          have hx' : x' = (γ c k s).1 := congr_arg Prod.fst he
          have ht' : t' = c := by
            have hge := (hprop x' (hAC_sub hxt).1.1 t' (hAC_sub hxt).1.2.1).2.1
            have h' : (x', h2 x' t') = γ c k s := he
            rw [h', (hγ_mem c hc k s).2] at hge; exact hge.symm
          have hφ_eq : φ ((γ c k s).1, c) = γ c k s := by
            rw [show ((γ c k s).1, c) = (x', t') from Prod.ext hx'.symm ht'.symm]; exact he
          have hgy_ne : gradGy g (γ c k s) ≠ 0 := by rw [← he]; exact (hprop x' (hAC_sub hxt).1.1 t' (hAC_sub hxt).1.2.1).2.2.1
          have hng_pos : 0 < normGradG g (γ c k s) := by
            unfold normGradG; exact Real.sqrt_pos.mpr (by nlinarith only [sq_pos_of_ne_zero hgy_ne, sq_nonneg (gradGx g (γ c k s))])
          have hder_abs : |(tangG g (γ c k s)).1| = |gradGy g (γ c k s)| / normGradG g (γ c k s) := by
            unfold tangG; rw [abs_div, abs_neg, abs_of_pos hng_pos]
          dsimp [g_x, φk]
          rw [hφ_eq, Set.indicator_of_mem (s := Q) hs.2, hder_abs, ENNReal.ofReal_div_of_pos hng_pos]
          exact (ennreal_mul_div_cancel_mid
            (ENNReal.ofReal_pos.mpr (abs_pos.mpr hgy_ne)).ne' ENNReal.ofReal_ne_top).symm
        have hdisj : Pairwise fun k₁ k₂ : Fin (m c) => Disjoint (φk k₁ '' Ek k₁) (φk k₂ '' Ek k₂) := by
          intro k₁ k₂ hne; refine Set.disjoint_left.mpr ?_
          rintro x ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
          obtain ⟨⟨x₁', t₁'⟩, hxt₁, h1e⟩ := hQ_sub hs₁.2
          obtain ⟨⟨x₂', t₂'⟩, hxt₂, h2e⟩ := hQ_sub hs₂.2
          have ht1' : t₁' = c := by
            have := (hprop x₁' (hAC_sub hxt₁).1.1 t₁' (hAC_sub hxt₁).1.2.1).2.1
            have h1' : (x₁', h2 x₁' t₁') = γ c k₁ s₁ := h1e
            rw [h1', (hγ_mem c hc k₁ s₁).2] at this; exact this.symm
          have ht2' : t₂' = c := by
            have := (hprop x₂' (hAC_sub hxt₂).1.1 t₂' (hAC_sub hxt₂).1.2.1).2.1
            have h2' : (x₂', h2 x₂' t₂') = γ c k₂ s₂ := h2e
            rw [h2', (hγ_mem c hc k₂ s₂).2] at this; exact this.symm
          dsimp only [φk] at heq
          have hp_eq : γ c k₁ s₁ = γ c k₂ s₂ := by
            rw [← h1e, ← h2e, show x₁' = (γ c k₁ s₁).1 from congr_arg Prod.fst h1e,
                show x₂' = (γ c k₂ s₂).1 from congr_arg Prod.fst h2e, ht1', ht2', heq]
          exact hne (hγ_disj c hc k₁ k₂ s₁ s₂ hp_eq)
        have hmeas_k : ∀ k : Fin (m c), MeasurableSet (φk k '' Ek k) := fun k => by
          have hγk_cont : Continuous (γ c k) := continuous_iff_continuousAt.mpr fun s => (hγ_der c hc k s).continuousAt
          have hcomp_m : MeasurableSet (γ c k '' Ico 0 (L c k)) := by
            by_cases hLp : 0 < L c k
            · have heq : γ c k '' Ico 0 (L c k) = γ c k '' Icc 0 (L c k) := by
                ext p; constructor
                · rintro ⟨s, hs, rfl⟩; exact ⟨s, Ico_subset_Icc_self hs, rfl⟩
                · rintro ⟨s, hs, rfl⟩
                  rcases eq_or_lt_of_le hs.2 with rfl | hlt
                  · exact ⟨0, ⟨le_rfl, hLp⟩, by simpa using (hγ_per c hc k 0).symm⟩
                  · exact ⟨s, ⟨hs.1, hlt⟩, rfl⟩
              rw [heq]; exact (isCompact_Icc.image hγk_cont).isClosed.measurableSet
            · have hem : Ico (0 : ℝ) (L c k) = ∅ := Ico_eq_empty_of_le (not_lt.mp hLp)
              rw [hem]; simp
          have hEq : φk k '' Ek k = A ∩ (fun x => φe (x, c)) ⁻¹' (Q ∩ γ c k '' Ico 0 (L c k)) := by
            ext x; constructor
            · rintro ⟨s, ⟨hsI, hsQ⟩, rfl⟩
              obtain ⟨⟨x', t'⟩, hxt, he⟩ := hQ_sub hsQ
              have hx' : x' = (γ c k s).1 := congr_arg Prod.fst he
              have ht' : t' = c := by
                have hge := (hprop x' (hAC_sub hxt).1.1 t' (hAC_sub hxt).1.2.1).2.1
                have h' : (x', h2 x' t') = γ c k s := he
                rw [h', (hγ_mem c hc k s).2] at hge; exact hge.symm
              have hxA : φk k s ∈ A := by rw [show φk k s = x' from hx'.symm]; exact hxt.1
              have hφxc : φe (φk k s, c) = γ c k s := by
                dsimp only [φe]; rw [ite_eq_left (show (φk k s, c) ∈ A ×ˢ C from ⟨hxA, hcC⟩),
                  show (φk k s, c) = (x', t') from Prod.ext hx'.symm ht'.symm, he]
              exact ⟨hxA, by rw [Set.mem_preimage, hφxc]; exact ⟨hsQ, s, hsI, rfl⟩⟩
            · rintro ⟨hxA, hpre⟩
              have hφxc : φe (x, c) = φ (x, c) := by
                dsimp only [φe]; exact ite_eq_left (show (x, c) ∈ A ×ˢ C from ⟨hxA, hcC⟩)
              rw [Set.mem_preimage, hφxc] at hpre
              obtain ⟨hQ, s, hsI, hse⟩ := hpre
              exact ⟨s, ⟨hsI, by rw [Set.mem_preimage, hse]; exact hQ⟩, congr_arg Prod.fst hse⟩
          rw [hEq]
          exact isOpen_Ioo.measurableSet.inter
            ((hφe_meas.comp (measurable_id.prodMk measurable_const)) (hQ_meas.inter hcomp_m))
        have hunion : (⋃ k : Fin (m c), φk k '' Ek k) = {x ∈ A | φ (x, c) ∈ Q} := by
          ext x; constructor
          · rintro hx; obtain ⟨k, s, hs, rfl⟩ := Set.mem_iUnion.mp hx
            obtain ⟨⟨x', t'⟩, hxt, he⟩ := hQ_sub hs.2
            have ht' : t' = c := by
              have := (hprop x' (hAC_sub hxt).1.1 t' (hAC_sub hxt).1.2.1).2.1
              have h' : (x', h2 x' t') = γ c k s := he
              rw [h', (hγ_mem c hc k s).2] at this; exact this.symm
            have hx' : x' = (γ c k s).1 := congr_arg Prod.fst he
            refine ⟨by rw [show φk k s = x' from hx'.symm]; exact hxt.1, ?_⟩
            rw [show (φk k s, c) = (x', t') from Prod.ext hx'.symm ht'.symm, he]; exact hs.2
          · rintro ⟨hxA, hφQ⟩
            have hm := hAC_sub (show (x, c) ∈ A ×ˢ C from ⟨hxA, hcC⟩)
            have hmem_L : φ (x, c) ∈ levelSet2 g R c := ⟨hm.2, (hprop x hm.1.1 c hm.1.2.1).2.1⟩
            rw [← hγ_cov c hc] at hmem_L
            obtain ⟨k, s, hs, hse⟩ := Set.mem_iUnion.mp hmem_L
            exact Set.mem_iUnion.mpr ⟨k, s, ⟨hs, by rw [Set.mem_preimage, hse]; exact hφQ⟩, congr_arg Prod.fst hse⟩
        have hsum_union : ∀ s : Finset (Fin (m c)),
            ∫⁻ x in (⋃ k ∈ s, φk k '' Ek k), g_x x = ∑ k ∈ s, ∫⁻ x in φk k '' Ek k, g_x x := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a t ha ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih]
            exact lintegral_union (MeasurableSet.biUnion t.countable_toSet fun k _ => hmeas_k k)
              (Set.disjoint_iUnion₂_right.mpr fun k hk => hdisj (ne_of_mem_of_not_mem hk ha).symm)
        rw [show ∑ k : Fin (m c), ∫⁻ s in Ek k, H (γ c k s) / ENNReal.ofReal (normGradG g (γ c k s)) =
            ∑ k : Fin (m c), ∫⁻ x in φk k '' Ek k, g_x x from Finset.sum_congr rfl fun k _ => hpiece k,
          ← hsum_union Finset.univ, show (⋃ k ∈ (Finset.univ : Finset (Fin (m c))), φk k '' Ek k) = ⋃ k : Fin (m c), φk k '' Ek k by simp,
          hunion]
        dsimp [fQ]
        have hset_m : MeasurableSet {x ∈ A | φ (x, c) ∈ Q} := by
          have : {x ∈ A | φ (x, c) ∈ Q} = A ∩ (fun x => φe (x, c)) ⁻¹' Q := by
            ext x; constructor
            · rintro ⟨hx, hq⟩; exact ⟨hx, by change φe (x, c) ∈ Q; dsimp only [φe]; rwa [ite_eq_left (show (x, c) ∈ A ×ˢ C from ⟨hx, hcC⟩)]⟩
            · rintro ⟨hx, hq⟩; exact ⟨hx, by change φe (x, c) ∈ Q at hq; dsimp only [φe] at hq; rwa [ite_eq_left (show (x, c) ∈ A ×ˢ C from ⟨hx, hcC⟩)] at hq⟩
          rw [this]; exact isOpen_Ioo.measurableSet.inter ((hφe_meas.comp (measurable_id.prodMk measurable_const)) hQ_meas)
        rw [← lintegral_indicator hset_m]
        refine lintegral_congr fun x => ?_
        simp only [kern]
        by_cases hxA : x ∈ A
        · rw [Set.indicator_of_mem (show (x, c) ∈ A ×ˢ C from ⟨hxA, hcC⟩)]
          by_cases hq : φ (x, c) ∈ Q
          · rw [Set.indicator_of_mem (s := {x ∈ A | φ (x, c) ∈ Q}) ⟨hxA, hq⟩]
            simp [g_x, φe, hxA, hcC, hq]
          · rw [Set.indicator_of_notMem (s := {x ∈ A | φ (x, c) ∈ Q}) (fun (hc : x ∈ A ∧ φ (x, c) ∈ Q) => hq hc.2)]
            simp [φe, hxA, hcC, hq]
        · rw [Set.indicator_of_notMem (s := A ×ˢ C) (fun (hc : (x, c) ∈ A ×ˢ C) => hxA hc.1),
              Set.indicator_of_notMem (s := {x ∈ A | φ (x, c) ∈ Q}) (fun (hc : x ∈ A ∧ φ (x, c) ∈ Q) => hxA hc.1)]
      · dsimp [fQ]
        have hL0 : ∀ x : ℝ, kern (x, c) = 0 := fun x => Set.indicator_of_notMem (fun (hm : (x, c) ∈ A ×ˢ C) => hcC hm.2) _
        have hR0 : ∀ k : Fin (m c), Ico (0 : ℝ) (L c k) ∩ (γ c k) ⁻¹' Q = ∅ := fun k => by
          ext s; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
          intro _ hsQ; obtain ⟨⟨x', t'⟩, hxt, he⟩ := hQ_sub hsQ
          have : t' = c := by
            have := (hprop x' (hAC_sub hxt).1.1 t' (hAC_sub hxt).1.2.1).2.1
            have h' : (x', h2 x' t') = γ c k s := he
            rw [h', (hγ_mem c hc k s).2] at this; exact this.symm
          exact hcC (this ▸ hxt.2)
        simp [hL0, hR0]

/-- Tonelli coarea formula on regular values `E ⊆ Ureg`, also certifying measurability on `Ureg`. -/
theorem coarea_levelSet_fn {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R : ℝ}
    {Ureg : Set ℝ} (hUreg_open : IsOpen Ureg)
    (hreg : ∀ c ∈ Ureg, ∀ p ∈ levelSet2 g R c, fderiv ℝ g p ≠ 0)
    (m : ℝ → ℕ) (L : ∀ c, Fin (m c) → ℝ) (γ : ∀ c, Fin (m c) → ℝ → ℝ × ℝ)
    (hγ_mem : ∀ c ∈ Ureg, ∀ k s, γ c k s ∈ levelSet2 g R c)
    (hγ_per : ∀ c ∈ Ureg, ∀ k s, γ c k (s + L c k) = γ c k s)
    (hγ_der : ∀ c ∈ Ureg, ∀ k s, HasDerivAt (γ c k) (tangG g (γ c k s)) s)
    (hγ_inj : ∀ c ∈ Ureg, ∀ k s₁ s₂, s₁ ∈ Ico 0 (L c k) → s₂ ∈ Ico 0 (L c k) → γ c k s₁ = γ c k s₂ → s₁ = s₂)
    (hγ_disj : ∀ c ∈ Ureg, ∀ k₁ k₂ s₁ s₂, γ c k₁ s₁ = γ c k₂ s₂ → k₁ = k₂)
    (hγ_cov : ∀ c ∈ Ureg, (⋃ k : Fin (m c), γ c k '' Ico 0 (L c k)) = levelSet2 g R c)
    {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Ureg)
    {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∃ F : ℝ → ℝ≥0∞, Measurable F ∧
      (∀ c ∈ Ureg, F c = ∑ k : Fin (m c), ∫⁻ s in Ico (0 : ℝ) (L c k),
        H (γ c k s) / ENNReal.ofReal (normGradG g (γ c k s))) ∧
      ∫⁻ p in ball2 R ∩ g ⁻¹' E, H p = ∫⁻ c in E, F c := by
  let O : Set (ℝ × ℝ) := ball2 R ∩ g ⁻¹' Ureg
  have hO_open : IsOpen O := (isOpen_ball2 R).inter (hUreg_open.preimage hg.continuous)
  by_cases hOne : O.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hOne
    have hE_empty : ball2 R ∩ g ⁻¹' E = ∅ := Set.eq_empty_of_subset_empty (by
      rw [← hOne]; exact inter_subset_inter_right _ (preimage_mono hE_sub))
    refine ⟨fun _ => 0, measurable_const, fun c hc => ?_, by rw [hE_empty, setLIntegral_empty, lintegral_zero]⟩
    symm; refine Finset.sum_eq_zero fun k _ => ?_
    have hL0 : Ico (0 : ℝ) (L c k) = ∅ := by
      ext s; simp only [mem_empty_iff_false, iff_false]
      intro _; have := hγ_mem c hc k s
      have hm : γ c k s ∈ O := ⟨this.1, by rw [Set.mem_preimage, this.2]; exact hc⟩
      rw [hOne] at hm; exact hm
    simp [hL0]
  have hchart_all : ∀ p ∈ O, ∃ (V : Set (ℝ × ℝ)), IsOpen V ∧ p ∈ V ∧ V ⊆ O ∧
      ∀ (Q : Set (ℝ × ℝ)), MeasurableSet Q → Q ⊆ V →
        ∃ (fQ : ℝ → ℝ≥0∞), Measurable fQ ∧
          ∫⁻ q in Q ∩ g ⁻¹' E, H q = ∫⁻ c in E, fQ c ∧
          ∀ c ∈ Ureg, fQ c = ∑ k : Fin (m c), ∫⁻ s in Ico (0 : ℝ) (L c k) ∩ (γ c k) ⁻¹' Q,
            H (γ c k s) / ENNReal.ofReal (normGradG g (γ c k s)) := by
    intro p₀ hp₀
    have hfd_ne : fderiv ℝ g p₀ ≠ 0 := hreg (g p₀) hp₀.2 p₀ ⟨hp₀.1, rfl⟩
    by_cases hgy : gradGy g p₀ ≠ 0
    · exact coarea_chart_y hg hUreg_open hE_meas hE_sub m L γ hγ_mem hγ_per hγ_der hγ_inj hγ_disj hγ_cov hH hp₀ hgy
    · push Not at hgy
      have hgx : gradGx g p₀ ≠ 0 := by intro h0; apply hfd_ne; apply ContinuousLinearMap.ext; intro v; simp [fderiv_apply_eq_gradG, h0, hgy]
      -- Swap coordinates and apply `coarea_chart_y`!
      let gs : ℝ × ℝ → ℝ := fun q => g q.swap
      have hgs : ContDiff ℝ 2 gs := hg.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
      have hgx_eq : ∀ q : ℝ × ℝ, gradGy gs q = gradGx g q.swap := fun q => by
        unfold gradGy gradGx
        have hfd := (((hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp q
          (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt)
        change (fderiv ℝ (g ∘ ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) q) (0, 1) = _
        rw [hfd.fderiv]; rfl
      have hgy_eq : ∀ q : ℝ × ℝ, gradGx gs q = gradGy g q.swap := fun q => by
        unfold gradGy gradGx
        have hfd := (((hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp q
          (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt)
        change (fderiv ℝ (g ∘ ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) q) (1, 0) = _
        rw [hfd.fderiv]; rfl
      have hng_eq : ∀ q : ℝ × ℝ, normGradG gs q = normGradG g q.swap := fun q => by
        unfold normGradG; rw [hgx_eq, hgy_eq]; congr 1; ring
      have htang_eq : ∀ q : ℝ × ℝ, tangG gs q = -((tangG g q.swap).swap) := fun q => by
        unfold tangG; rw [hng_eq, hgx_eq, hgy_eq]; ext <;> simp <;> ring
      let γs : ∀ c, Fin (m c) → ℝ → ℝ × ℝ := fun c k s => (γ c k (L c k - s)).swap
      let Hs : ℝ × ℝ → ℝ≥0∞ := fun q => H q.swap
      have hHs : Measurable Hs := hH.comp measurable_swap
      have hγs_mem : ∀ c ∈ Ureg, ∀ k s, γs c k s ∈ levelSet2 gs R c := fun c hc k s =>
        ⟨by
          have hm : (γ c k (L c k - s)).1 ^ 2 + (γ c k (L c k - s)).2 ^ 2 < R ^ 2 := (hγ_mem c hc k (L c k - s)).1
          show (γ c k (L c k - s)).2 ^ 2 + (γ c k (L c k - s)).1 ^ 2 < R ^ 2; linarith only [hm],
         (hγ_mem c hc k (L c k - s)).2⟩
      have hγs_der : ∀ c ∈ Ureg, ∀ k s, HasDerivAt (γs c k) (tangG gs (γs c k s)) s := fun c hc k s => by
        have hd1 : HasDerivAt (fun t : ℝ => γ c k (L c k - t)) (-(tangG g (γ c k (L c k - s)))) s :=
          ((hγ_der c hc k (L c k - s)).scomp s ((hasDerivAt_id s).const_sub (L c k))).congr_deriv (neg_one_smul _ _)
        have hd := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd1
        exact hd.congr_deriv (by rw [htang_eq]; simp [γs])
      have hγs_inj : ∀ c ∈ Ureg, ∀ k s₁ s₂, s₁ ∈ Ico 0 (L c k) → s₂ ∈ Ico 0 (L c k) → γs c k s₁ = γs c k s₂ → s₁ = s₂ := by
        intro c hc k s₁ s₂ hs₁ hs₂ heq
        have hsw : γ c k (L c k - s₁) = γ c k (L c k - s₂) := congr_arg Prod.swap heq
        have hval : ∀ s, γ c k (L c k - s) = γ c k (if s = 0 then 0 else L c k - s) := fun s => by
          split_ifs with hz; · subst hz; simpa using hγ_per c hc k 0
          · rfl
        have hI : ∀ s ∈ Ico 0 (L c k), (if s = 0 then 0 else L c k - s) ∈ Ico 0 (L c k) := fun s hs => by
          split_ifs with hz; exact ⟨le_rfl, lt_of_le_of_lt hs.1 hs.2⟩
          exact ⟨by linarith [hs.2], by linarith [lt_of_le_of_ne hs.1 (Ne.symm hz)]⟩
        rw [hval s₁, hval s₂] at hsw
        have := hγ_inj c hc k _ _ (hI s₁ hs₁) (hI s₂ hs₂) hsw
        split_ifs at this <;> linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
      have hγs_disj : ∀ c ∈ Ureg, ∀ k₁ k₂ s₁ s₂, γs c k₁ s₁ = γs c k₂ s₂ → k₁ = k₂ :=
        fun c hc k₁ k₂ s₁ s₂ heq => hγ_disj c hc k₁ k₂ _ _ (congr_arg Prod.swap heq)
      have hγs_cov : ∀ c ∈ Ureg, (⋃ k : Fin (m c), γs c k '' Ico 0 (L c k)) = levelSet2 gs R c := fun c hc => by
        ext q; constructor
        · rintro hq; obtain ⟨k, s, _, rfl⟩ := Set.mem_iUnion.mp hq; exact hγs_mem c hc k s
        · intro hq
          have hq' : q.swap ∈ levelSet2 g R c :=
            ⟨show q.2 ^ 2 + q.1 ^ 2 < R ^ 2 by have hm : q.1 ^ 2 + q.2 ^ 2 < R ^ 2 := hq.1; linarith only [hm], hq.2⟩
          rw [← hγ_cov c hc] at hq'
          obtain ⟨k, s, hs, hse⟩ := Set.mem_iUnion.mp hq'
          by_cases hz : s = 0
          · subst hz; refine Set.mem_iUnion.mpr ⟨k, 0, ⟨le_rfl, lt_of_le_of_lt hs.1 hs.2⟩, ?_⟩
            dsimp [γs]; rw [sub_zero, show γ c k (L c k) = γ c k 0 by simpa using hγ_per c hc k 0, hse]; simp
          · refine Set.mem_iUnion.mpr ⟨k, L c k - s, ⟨by linarith [hs.2], by linarith [lt_of_le_of_ne hs.1 (Ne.symm hz)]⟩, ?_⟩
            dsimp [γs]; rw [sub_sub_cancel, hse]; simp
      have hγs_per : ∀ c ∈ Ureg, ∀ k s, γs c k (s + L c k) = γs c k s := fun c hc k s => by
        dsimp only [γs]
        have := hγ_per c hc k (L c k - (s + L c k))
        have he : L c k - (s + L c k) + L c k = L c k - s := by ring
        rw [he] at this; rw [this]
      obtain ⟨Vs, hVso, hVsm, hVssub, hVsprop⟩ := coarea_chart_y hgs hUreg_open hE_meas hE_sub m L γs
        hγs_mem hγs_per hγs_der hγs_inj hγs_disj hγs_cov hHs
        (q₀ := p₀.swap) ⟨show p₀.2 ^ 2 + p₀.1 ^ 2 < R ^ 2 by have hm : p₀.1 ^ 2 + p₀.2 ^ 2 < R ^ 2 := hp₀.1; linarith only [hm], hp₀.2⟩
        (by rw [hgx_eq]; simpa using hgx)
      refine ⟨Prod.swap ⁻¹' Vs, hVso.preimage continuous_swap, hVsm,
        fun q hq => ⟨show q.1 ^ 2 + q.2 ^ 2 < R ^ 2 by have hm : q.2 ^ 2 + q.1 ^ 2 < R ^ 2 := (hVssub hq).1; linarith only [hm], (hVssub hq).2⟩, ?_⟩
      intro Q hQ_meas hQ_sub
      obtain ⟨fQ, hfQ_meas, hfQ_int, hfQ_val⟩ := hVsprop (Prod.swap ⁻¹' Q) (measurable_swap hQ_meas) (fun q hq => hQ_sub hq)
      refine ⟨fQ, hfQ_meas, ?_, ?_⟩
      · have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume := Measure.measurePreserving_swap
        have h := hmp.setLIntegral_comp_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding H (Q ∩ g ⁻¹' E)
        have hpre : Prod.swap ⁻¹' (Q ∩ g ⁻¹' E) = Prod.swap ⁻¹' Q ∩ gs ⁻¹' E := rfl
        rw [hpre] at h
        exact h.symm.trans hfQ_int
      · intro c hc; rw [hfQ_val c hc]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hmp_s : MeasurePreserving (fun s : ℝ => L c k - s) volume volume :=
          Measure.measurePreserving_sub_left volume (L c k)
        have hswap_eq : ∫⁻ s in Ico (0 : ℝ) (L c k) ∩ (γs c k) ⁻¹' (Prod.swap ⁻¹' Q),
            Hs (γs c k s) / ENNReal.ofReal (normGradG gs (γs c k s)) =
            ∫⁻ s in Ioc (0 : ℝ) (L c k) ∩ (γ c k) ⁻¹' Q,
            H (γ c k s) / ENNReal.ofReal (normGradG g (γ c k s)) := by
          have h := hmp_s.setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft (L c k)).measurableEmbedding
            (fun u => H (γ c k u) / ENNReal.ofReal (normGradG g (γ c k u)))
            (Ioc (0 : ℝ) (L c k) ∩ (γ c k) ⁻¹' Q)
          have hpre : (fun s : ℝ => L c k - s) ⁻¹' (Ioc (0 : ℝ) (L c k) ∩ (γ c k) ⁻¹' Q) =
              Ico (0 : ℝ) (L c k) ∩ (γs c k) ⁻¹' (Prod.swap ⁻¹' Q) := by
            ext s; simp only [mem_inter_iff, mem_preimage, γs, Prod.swap_swap, mem_Ico, mem_Ioc]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by linarith only [h2], by linarith only [h1]⟩, h3⟩,
                   fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by linarith only [h2], by linarith only [h1]⟩, h3⟩⟩
          rw [hpre] at h
          have hγk_c : Continuous (γ c k) := continuous_iff_continuousAt.mpr fun s => (hγ_der c hc k s).continuousAt
          have hsm : MeasurableSet (Ico (0 : ℝ) (L c k) ∩ (γs c k) ⁻¹' (Prod.swap ⁻¹' Q)) := by
            refine measurableSet_Ico.inter ?_
            have hγsk_c : Continuous (γs c k) := continuous_swap.comp (hγk_c.comp (continuous_const.sub continuous_id))
            exact hγsk_c.measurable (measurable_swap hQ_meas)
          refine (setLIntegral_congr_fun hsm fun s _ => by rw [hng_eq]; simp [Hs, γs]).trans h
        rw [hswap_eq]
        refine setLIntegral_congr ?_
        have hae_eq : (Ioc (0 : ℝ) (L c k) : Set ℝ) =ᵐ[volume] Ico (0 : ℝ) (L c k) := Ico_ae_eq_Ioc.symm
        filter_upwards [hae_eq] with s hs; simp [hs]
  -- Countable subcover of `O` via `isOpen_iUnion_countable`
  choose V hVo hVm hVsub hVprop using fun p : O => hchart_all p.1 p.2
  obtain ⟨T, hT_cnt, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hT_ne : T.Nonempty := by
    obtain ⟨p, hp⟩ := hOne
    have hm : p ∈ ⋃ q ∈ T, V q := by rw [hT_eq]; exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hVm ⟨p, hp⟩⟩
    obtain ⟨q, hqT, _⟩ := Set.mem_iUnion₂.mp hm; exact ⟨q, hqT⟩
  obtain ⟨seq, hseq⟩ := hT_cnt.exists_eq_range hT_ne
  let Q : ℕ → Set (ℝ × ℝ) := fun n => V (seq n) \ ⋃ i < n, V (seq i)
  have hQ_meas : ∀ n, MeasurableSet (Q n) := fun n =>
    (hVo (seq n)).measurableSet.diff (MeasurableSet.biUnion (to_countable _) fun i _ => (hVo (seq i)).measurableSet)
  have hQ_disj : Pairwise (fun i j => Disjoint (Q i) (Q j)) := by
    have hlt_d : ∀ {a b : ℕ}, a < b → Disjoint (Q a) (Q b) := fun hlt =>
      Set.disjoint_left.mpr fun p hpa hpb => hpb.2 (Set.mem_iUnion₂.mpr ⟨_, hlt, hpa.1⟩)
    intro i j hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_d hlt
    · exact (hlt_d hgt).symm
  have hQ_union : (⋃ n : ℕ, Q n) = O := by
    ext p; constructor
    · rintro hp; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp; exact hVsub (seq n) hn.1
    · intro hp
      have hm : p ∈ ⋃ q ∈ T, V q := by rw [hT_eq]; exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hVm ⟨p, hp⟩⟩
      obtain ⟨q, hqT, hpq⟩ := Set.mem_iUnion₂.mp hm
      rw [hseq] at hqT; obtain ⟨n, rfl⟩ := hqT
      have hex : ∃ k : ℕ, p ∈ V (seq k) := ⟨n, hpq⟩
      let k₀ := Nat.find hex
      exact Set.mem_iUnion.mpr ⟨k₀, Nat.find_spec hex, fun h => by
        obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.mp h; exact Nat.find_min hex hi hpi⟩
  choose fQ hfQ_meas hfQ_int hfQ_val using fun n : ℕ => hVprop (seq n) (Q n) (hQ_meas n) sdiff_subset
  have hLHS_eq : ball2 R ∩ g ⁻¹' E = ⋃ n : ℕ, (Q n ∩ g ⁻¹' E) := by
    rw [← Set.iUnion_inter, hQ_union]
    ext p; constructor
    · rintro ⟨hpB, hpE⟩; exact ⟨⟨hpB, hE_sub hpE⟩, hpE⟩
    · rintro ⟨⟨hpB, _⟩, hpE⟩; exact ⟨hpB, hpE⟩
  have hF_val : ∀ c ∈ Ureg, (∑' n : ℕ, fQ n c) = ∑ k : Fin (m c), ∫⁻ s in Ico (0 : ℝ) (L c k),
      H (γ c k s) / ENNReal.ofReal (normGradG g (γ c k s)) := fun c hcU => by
    simp_rw [fun n => hfQ_val n c hcU]
    have hts_sum : ∀ (s : Finset (Fin (m c))) (F : ℕ → Fin (m c) → ℝ≥0∞),
        (∑' n : ℕ, ∑ k ∈ s, F n k) = ∑ k ∈ s, ∑' n : ℕ, F n k := fun s F => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih => simp_rw [Finset.sum_insert ha]; rw [tsum_add, ih]
    rw [hts_sum Finset.univ]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpart : Ico (0 : ℝ) (L c k) = ⋃ n : ℕ, (Ico 0 (L c k) ∩ (γ c k) ⁻¹' Q n) := by
      rw [← Set.inter_iUnion, ← Set.preimage_iUnion, hQ_union]
      ext s; simp only [mem_inter_iff, mem_preimage]
      exact ⟨fun hs => ⟨hs, (hγ_mem c hcU k s).1, show g (γ c k s) ∈ Ureg from (hγ_mem c hcU k s).2.symm ▸ hcU⟩, And.left⟩
    conv_rhs => rw [hpart]
    rw [lintegral_iUnion
      (fun n => measurableSet_Ico.inter ((continuous_iff_continuousAt.mpr fun s => (hγ_der c hcU k s).continuousAt).measurable (hQ_meas n)))
      (fun i j hne => Set.disjoint_left.mpr fun s hsi hsj => Set.disjoint_left.mp (hQ_disj hne) hsi.2 hsj.2)]
  have hF_meas : Measurable (fun c => ∑' n : ℕ, fQ n c) := by
    have heq : (fun c => ∑' n : ℕ, fQ n c) = fun c => ⨆ s : Finset ℕ, ∑ n ∈ s, fQ n c :=
      funext fun c => tsum_eq_iSup_sum
    rw [heq]; exact Measurable.iSup fun s => Finset.measurable_sum s fun n _ => hfQ_meas n
  refine ⟨fun c => ∑' n : ℕ, fQ n c, hF_meas, hF_val, ?_⟩
  rw [hLHS_eq, lintegral_iUnion (fun n => (hQ_meas n).inter (hg.continuous.measurable hE_meas))
    (fun i j hne => (hQ_disj hne).mono inter_subset_left inter_subset_left)]
  simp_rw [hfQ_int]
  rw [← lintegral_tsum fun n => (hfQ_meas n).aemeasurable]

theorem coarea_levelSet {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R : ℝ}
    {Ureg : Set ℝ} (hUreg_open : IsOpen Ureg)
    (hreg : ∀ c ∈ Ureg, ∀ p ∈ levelSet2 g R c, fderiv ℝ g p ≠ 0)
    (m : ℝ → ℕ) (L : ∀ c, Fin (m c) → ℝ) (γ : ∀ c, Fin (m c) → ℝ → ℝ × ℝ)
    (hγ_mem : ∀ c ∈ Ureg, ∀ k s, γ c k s ∈ levelSet2 g R c)
    (hγ_per : ∀ c ∈ Ureg, ∀ k s, γ c k (s + L c k) = γ c k s)
    (hγ_der : ∀ c ∈ Ureg, ∀ k s, HasDerivAt (γ c k) (tangG g (γ c k s)) s)
    (hγ_inj : ∀ c ∈ Ureg, ∀ k s₁ s₂, s₁ ∈ Ico 0 (L c k) → s₂ ∈ Ico 0 (L c k) → γ c k s₁ = γ c k s₂ → s₁ = s₂)
    (hγ_disj : ∀ c ∈ Ureg, ∀ k₁ k₂ s₁ s₂, γ c k₁ s₁ = γ c k₂ s₂ → k₁ = k₂)
    (hγ_cov : ∀ c ∈ Ureg, (⋃ k : Fin (m c), γ c k '' Ico 0 (L c k)) = levelSet2 g R c)
    {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Ureg)
    {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p in ball2 R ∩ g ⁻¹' E, H p =
    ∫⁻ c in E, (∑ k : Fin (m c), ∫⁻ s in Ico (0 : ℝ) (L c k),
      H (γ c k s) / ENNReal.ofReal (normGradG g (γ c k s))) := by
  obtain ⟨F, _, hF_val, hF_int⟩ := coarea_levelSet_fn hg hUreg_open hreg m L γ
    hγ_mem hγ_per hγ_der hγ_inj hγ_disj hγ_cov hE_meas hE_sub hH
  rw [hF_int]; exact setLIntegral_congr_fun hE_meas fun c hc => hF_val c (hE_sub hc)

end GeoSmoothTypeOne
