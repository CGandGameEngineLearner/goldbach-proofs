import New.Colmez.PlaneChange

/-!
# Gauss integrals of a binary diagonal form over general sets of the plane

For a finite place `w` of a number field `K`, units `s₁, s₂` of `K_w` and the binary form
`q(x, z) = s₁ x² + s₂ z²`:

* `integral_box_binForm`: over a box `c O_w × c O_w` the Gauss integral of `ψ_w ∘ q` is the product
  of the two one-variable Gauss integrals;
* `integral_binForm_of_stable`: **stabilisation over general sets.** If `c O_w` is large for `s₁`
  and `s₂`, and `S` is a measurable set of finite measure that contains the box of `c` and is stable
  under translation by the dual lattice `(d / (2 s₁ c)) O_w × (d / (2 s₂ c)) O_w` of that box, then
  `∫_S ψ_w(q) = weilGauss d s₁ · weilGauss d s₂`.

The second statement is what allows a linear change of variables in a stable Gauss integral: the
image of a box under a linear map is not a box, but it is stable under translation by small
lattices. Consumer: `New/Colmez/NormCovariance.lean` (the Weil index and the Hilbert symbol;
Yuan–Zhang §6.1, the Weil representation at a finite place).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K)

/-- The binary diagonal form `s₁ x² + s₂ z²` on the plane `K_w × K_w`. -/
def binForm (s₁ s₂ : (LocField w)ˣ) (v : LocField w × LocField w) : LocField w :=
  (s₁ : LocField w) * v.1 * v.1 + (s₂ : LocField w) * v.2 * v.2

lemma continuous_binForm (s₁ s₂ : (LocField w)ˣ) : Continuous (binForm K w s₁ s₂) := by
  unfold binForm
  fun_prop

lemma binForm_add (s₁ s₂ : (LocField w)ˣ) (v u : LocField w × LocField w) :
    binForm K w s₁ s₂ (v + u) = binForm K w s₁ s₂ v +
      (((twoUnit K w : (LocField w)ˣ) : LocField w) * s₁ * v.1 * u.1 +
        ((twoUnit K w : (LocField w)ˣ) : LocField w) * s₂ * v.2 * u.2) +
      ((s₁ : LocField w) * u.1 * u.1 + (s₂ : LocField w) * u.2 * u.2) := by
  simp only [binForm, Prod.fst_add, Prod.snd_add, coe_twoUnit]
  ring

lemma neg_mem_lattice {c : (LocField w)ˣ} {x : LocField w} (hx : x ∈ lattice K w c) :
    -x ∈ lattice K w c := by
  rw [mem_lattice] at hx ⊢
  rw [mul_neg]
  exact neg_mem hx

/-- Translation invariance of the integral over the plane. -/
lemma integral_plane_add_right (f : LocField w × LocField w → ℂ) (u : LocField w × LocField w) :
    ∫ v, f (v + u) = ∫ v, f v := by
  rw [Measure.volume_eq_prod]
  exact integral_add_right_eq_self f u

/-- Over a box the Gauss integral of a binary diagonal form is a product. -/
lemma integral_box_binForm (s₁ s₂ c : (LocField w)ˣ) :
    ∫ v in lattice K w c ×ˢ lattice K w c, localAddCharC K w (binForm K w s₁ s₂ v) =
      gaussInt K w s₁ c * gaussInt K w s₂ c := by
  have h := setIntegral_prod_mul (μ := (volume : Measure (LocField w)))
    (ν := (volume : Measure (LocField w)))
    (fun x : LocField w ↦ localAddCharC K w ((s₁ : LocField w) * x * x))
    (fun z : LocField w ↦ localAddCharC K w ((s₂ : LocField w) * z * z))
    (lattice K w c) (lattice K w c)
  rw [gaussInt, gaussInt, ← h, Measure.volume_eq_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  change localAddCharC K w (binForm K w s₁ s₂ v) = _
  rw [binForm, AddChar.map_add_eq_mul]

variable {K w} in
/-- For `x` outside `c O_w`, the character `z ↦ ψ_w(2 s x z)` is non-trivial on the dual lattice
`(d / (2 s c)) O_w`, so its integral over that lattice vanishes. -/
lemma integral_dual_lattice_eq_zero {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    (s c : (LocField w)ˣ) {x : LocField w} (hx : x ∉ lattice K w c) :
    ∫ z in lattice K w ((twoUnit K w * s * c)⁻¹ * d),
      localAddCharC K w (((twoUnit K w : (LocField w)ˣ) : LocField w) * s * x * z) = 0 := by
  classical
  rw [integral_lattice_localAddCharC K w _ ((twoUnit K w * s * c)⁻¹ * d)]
  have hnot : ¬ ∀ y ∈ LocInt w, localAddChar K w
      (((twoUnit K w : (LocField w)ˣ) : LocField w) * s * x *
        (((twoUnit K w * s * c)⁻¹ * d : (LocField w)ˣ) : LocField w) * y) = 1 := by
    intro hall
    have h4 := (hd _).1 hall
    apply hx
    rw [mem_lattice]
    have hd0 : (d : LocField w) ≠ 0 := d.ne_zero
    have hs0 : (s : LocField w) ≠ 0 := s.ne_zero
    have hc0 : (c : LocField w) ≠ 0 := c.ne_zero
    have ht0 : ((twoUnit K w : (LocField w)ˣ) : LocField w) ≠ 0 := (twoUnit K w).ne_zero
    have h5 : ((d⁻¹ : (LocField w)ˣ) : LocField w) *
        (((twoUnit K w : (LocField w)ˣ) : LocField w) * s * x *
          (((twoUnit K w * s * c)⁻¹ * d : (LocField w)ˣ) : LocField w)) =
        ((c⁻¹ : (LocField w)ˣ) : LocField w) * x := by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
    rwa [h5] at h4
  rw [ite_eq_right hnot, mul_zero]

variable {K w} in
/-- **Gauss integrals of a binary form stabilise over general sets.** -/
theorem integral_binForm_of_stable {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    {s₁ s₂ c : (LocField w)ˣ} (h₁ : IsGaussLarge K w d s₁ c) (h₂ : IsGaussLarge K w d s₂ c)
    {S : Set (LocField w × LocField w)} (hS : MeasurableSet S) (hfin : volume S ≠ ⊤)
    (hbox : lattice K w c ×ˢ lattice K w c ⊆ S)
    (hstab : ∀ v ∈ S, ∀ u ∈ lattice K w ((twoUnit K w * s₁ * c)⁻¹ * d) ×ˢ
      lattice K w ((twoUnit K w * s₂ * c)⁻¹ * d), v + u ∈ S) :
    ∫ v in S, localAddCharC K w (binForm K w s₁ s₂ v) =
      weilGauss K w d s₁ * weilGauss K w d s₂ := by
  classical
  set m₁ : (LocField w)ˣ := (twoUnit K w * s₁ * c)⁻¹ * d with hm₁
  set m₂ : (LocField w)ˣ := (twoUnit K w * s₂ * c)⁻¹ * d with hm₂
  have hmL : MeasurableSet (lattice K w c) := measurableSet_latticeCoset K w 0 c
  have hmM₁ : MeasurableSet (lattice K w m₁) := measurableSet_latticeCoset K w 0 _
  have hmM₂ : MeasurableSet (lattice K w m₂) := measurableSet_latticeCoset K w 0 _
  have hmB : MeasurableSet (lattice K w c ×ˢ lattice K w c) := hmL.prod hmL
  have hmM : MeasurableSet (lattice K w m₁ ×ˢ lattice K w m₂) := hmM₁.prod hmM₂
  have hmT : MeasurableSet (S \ lattice K w c ×ˢ lattice K w c) := hS.diff hmB
  let E : LocField w × LocField w → ℂ := fun v ↦ localAddCharC K w (binForm K w s₁ s₂ v)
  have hEc : Continuous E := (continuous_localAddCharC K w).comp (continuous_binForm K w s₁ s₂)
  have hintS : IntegrableOn E S :=
    Measure.integrableOn_of_bounded (M := 1) hfin hEc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simp only [E, norm_localAddCharC, le_refl])
  have hsplit : ∫ v in S, E v = (∫ v in lattice K w c ×ˢ lattice K w c, E v) +
      ∫ v in S \ lattice K w c ×ˢ lattice K w c, E v := by
    have hU : S = lattice K w c ×ˢ lattice K w c ∪ (S \ lattice K w c ×ˢ lattice K w c) :=
      (Set.union_sdiff_cancel hbox).symm
    have h1 := setIntegral_union (μ := volume) (f := E) Set.disjoint_sdiff_right hmT
      (hintS.mono_set hbox) (hintS.mono_set Set.sdiff_subset)
    rw [← hU] at h1
    exact h1
  suffices hI : ∫ v in S \ lattice K w c ×ˢ lattice K w c, E v = 0 by
    change ∫ v in S, E v = _
    rw [hsplit, hI, add_zero]
    change ∫ v in lattice K w c ×ˢ lattice K w c, localAddCharC K w (binForm K w s₁ s₂ v) = _
    rw [integral_box_binForm, gaussInt_eq_weilGauss hd h₁, gaussInt_eq_weilGauss hd h₂]
  -- the dual lattice lies in the box, and the complement of the box in `S` is stable under it
  have hMB {u : LocField w × LocField w} (hu : u ∈ lattice K w m₁ ×ˢ lattice K w m₂) :
      u.1 ∈ lattice K w c ∧ u.2 ∈ lattice K w c :=
    ⟨mem_lattice_of_mem_dual (coe_twoUnit K w) h₁ hu.1,
      mem_lattice_of_mem_dual (coe_twoUnit K w) h₂ hu.2⟩
  have hneg {u : LocField w × LocField w} (hu : u ∈ lattice K w m₁ ×ˢ lattice K w m₂) :
      -u ∈ lattice K w m₁ ×ˢ lattice K w m₂ :=
    ⟨neg_mem_lattice K w hu.1, neg_mem_lattice K w hu.2⟩
  have hT_iff {u : LocField w × LocField w} (hu : u ∈ lattice K w m₁ ×ˢ lattice K w m₂)
      (v : LocField w × LocField w) :
      v + u ∈ S \ lattice K w c ×ˢ lattice K w c ↔ v ∈ S \ lattice K w c ×ˢ lattice K w c := by
    have hB : v + u ∈ lattice K w c ×ˢ lattice K w c ↔ v ∈ lattice K w c ×ˢ lattice K w c := by
      simp only [Set.mem_prod, Prod.fst_add, Prod.snd_add]
      rw [add_mem_lattice_iff (hMB hu).1, add_mem_lattice_iff (hMB hu).2]
    have hSS : v + u ∈ S ↔ v ∈ S := by
      refine ⟨fun h ↦ ?_, fun h ↦ hstab v h u hu⟩
      have := hstab (v + u) h (-u) (hneg hu)
      rwa [add_neg_cancel_right] at this
    simp only [Set.mem_sdiff, hB, hSS]
  let G : (LocField w × LocField w) × (LocField w × LocField w) → ℂ := fun p ↦
    E p.2 * (localAddCharC K w
        (((twoUnit K w : (LocField w)ˣ) : LocField w) * s₁ * p.2.1 * p.1.1) *
      localAddCharC K w (((twoUnit K w : (LocField w)ˣ) : LocField w) * s₂ * p.2.2 * p.1.2))
  let H : LocField w × LocField w → LocField w × LocField w → ℂ := fun u v ↦
    ((lattice K w m₁ ×ˢ lattice K w m₂) ×ˢ
      (S \ lattice K w c ×ˢ lattice K w c)).indicator G (u, v)
  have hH_mem {u v : LocField w × LocField w} (hu : u ∈ lattice K w m₁ ×ˢ lattice K w m₂)
      (hv : v ∈ S \ lattice K w c ×ˢ lattice K w c) :
      H u v = E v * (localAddCharC K w
          (((twoUnit K w : (LocField w)ˣ) : LocField w) * s₁ * v.1 * u.1) *
        localAddCharC K w (((twoUnit K w : (LocField w)ˣ) : LocField w) * s₂ * v.2 * u.2)) :=
    Set.indicator_of_mem (Set.mk_mem_prod hu hv) G
  have hH_not {u v : LocField w × LocField w} (h : ¬ (u ∈ lattice K w m₁ ×ˢ lattice K w m₂ ∧
      v ∈ S \ lattice K w c ×ˢ lattice K w c)) : H u v = 0 :=
    Set.indicator_of_notMem (fun hc ↦ h (Set.mem_prod.1 hc)) G
  -- (a) translation by a vector of the dual lattice
  have ha (u : LocField w × LocField w) (hu : u ∈ lattice K w m₁ ×ˢ lattice K w m₂) :
      ∫ v, H u v = ∫ v in S \ lattice K w c ×ˢ lattice K w c, E v := by
    rw [← integral_indicator hmT,
      ← integral_plane_add_right K w ((S \ lattice K w c ×ˢ lattice K w c).indicator E) u]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ S \ lattice K w c ×ˢ lattice K w c
    · have hv' : v + u ∈ S \ lattice K w c ×ˢ lattice K w c := (hT_iff hu v).2 hv
      change H u v = (S \ lattice K w c ×ˢ lattice K w c).indicator E (v + u)
      rw [hH_mem hu hv, Set.indicator_of_mem hv']
      have hE1 := localAddCharC_sq_eq_one_of_mem_dual hd h₁ hu.1
      have hE2 := localAddCharC_sq_eq_one_of_mem_dual hd h₂ hu.2
      simp only [E]
      rw [binForm_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
        AddChar.map_add_eq_mul (localAddCharC K w) ((s₁ : LocField w) * u.1 * u.1), hE1, hE2,
        mul_one, mul_one]
    · have hv' : v + u ∉ S \ lattice K w c ×ˢ lattice K w c := fun h ↦ hv ((hT_iff hu v).1 h)
      change H u v = (S \ lattice K w c ×ˢ lattice K w c).indicator E (v + u)
      rw [hH_not (fun hc ↦ hv hc.2), Set.indicator_of_notMem hv']
  -- the volume of the dual lattice
  have hvolM : ∫ _u in lattice K w m₁ ×ˢ lattice K w m₂, (1 : ℂ) =
      (haarMod K w m₁ : ℝ) * (haarMod K w m₂ : ℝ) := by
    have h := setIntegral_prod_mul (μ := (volume : Measure (LocField w)))
      (ν := (volume : Measure (LocField w))) (fun _ : LocField w ↦ (1 : ℂ))
      (fun _ : LocField w ↦ (1 : ℂ)) (lattice K w m₁) (lattice K w m₂)
    rw [integral_lattice_one, integral_lattice_one] at h
    rw [← h, Measure.volume_eq_prod]
    simp only [mul_one]
  -- (b) the double integral, integrating first over the complement
  have hb : ∫ u, ∫ v, H u v = (∫ v in S \ lattice K w c ×ˢ lattice K w c, E v) *
      ((haarMod K w m₁ : ℝ) * (haarMod K w m₂ : ℝ)) := by
    have h1 : ∀ u, ∫ v, H u v = (∫ v in S \ lattice K w c ×ˢ lattice K w c, E v) *
        (lattice K w m₁ ×ˢ lattice K w m₂).indicator (fun _ ↦ (1 : ℂ)) u := fun u ↦ by
      by_cases hu : u ∈ lattice K w m₁ ×ˢ lattice K w m₂
      · rw [Set.indicator_of_mem hu, ha u hu, mul_one]
      · have h0 : ∀ v, H u v = 0 := fun v ↦ hH_not (fun hc ↦ hu hc.1)
        simp only [h0, integral_zero, Set.indicator_of_notMem hu, mul_zero]
    simp_rw [h1]
    rw [integral_const_mul, integral_indicator hmM, hvolM]
  -- (c) Fubini: integrating first over the dual lattice gives zero
  have hG : Continuous G := by
    have h1 : Continuous fun p : (LocField w × LocField w) × (LocField w × LocField w) ↦
        ((twoUnit K w : (LocField w)ˣ) : LocField w) * s₁ * p.2.1 * p.1.1 := by fun_prop
    have h2' : Continuous fun p : (LocField w × LocField w) × (LocField w × LocField w) ↦
        ((twoUnit K w : (LocField w)ˣ) : LocField w) * s₂ * p.2.2 * p.1.2 := by fun_prop
    exact (hEc.comp continuous_snd).mul
      (((continuous_localAddCharC K w).comp h1).mul ((continuous_localAddCharC K w).comp h2'))
  have hint : Integrable (Function.uncurry H) (volume.prod volume) := by
    have h1 : Function.uncurry H = ((lattice K w m₁ ×ˢ lattice K w m₂) ×ˢ
        (S \ lattice K w c ×ˢ lattice K w c)).indicator G := funext fun p ↦ rfl
    rw [h1, integrable_indicator_iff (hmM.prod hmT)]
    refine Measure.integrableOn_of_bounded (M := 1) ?_ hG.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    · rw [Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top (volume_latticeCoset_lt_top K w 0 _)
        (volume_latticeCoset_lt_top K w 0 _))
        ((measure_mono Set.sdiff_subset).trans_lt (lt_top_iff_ne_top.2 hfin))).ne
    · simp only [G, E, norm_mul, norm_localAddCharC, mul_one, le_refl]
  have hc (v : LocField w × LocField w) : ∫ u, H u v = 0 := by
    by_cases hv : v ∈ S \ lattice K w c ×ˢ lattice K w c
    · have h3 : (fun u ↦ H u v) = fun u ↦ E v * (lattice K w m₁ ×ˢ lattice K w m₂).indicator
          (fun u ↦ localAddCharC K w
              (((twoUnit K w : (LocField w)ˣ) : LocField w) * s₁ * v.1 * u.1) *
            localAddCharC K w (((twoUnit K w : (LocField w)ˣ) : LocField w) * s₂ * v.2 * u.2))
          u := by
        funext u
        by_cases hu : u ∈ lattice K w m₁ ×ˢ lattice K w m₂
        · rw [Set.indicator_of_mem hu, hH_mem hu hv]
        · rw [Set.indicator_of_notMem hu, hH_not (fun hc ↦ hu hc.1), mul_zero]
      have h4 := setIntegral_prod_mul (μ := (volume : Measure (LocField w)))
        (ν := (volume : Measure (LocField w)))
        (fun y : LocField w ↦ localAddCharC K w
          (((twoUnit K w : (LocField w)ˣ) : LocField w) * s₁ * v.1 * y))
        (fun y : LocField w ↦ localAddCharC K w
          (((twoUnit K w : (LocField w)ˣ) : LocField w) * s₂ * v.2 * y))
        (lattice K w m₁) (lattice K w m₂)
      rw [h3, integral_const_mul, integral_indicator hmM, Measure.volume_eq_prod, h4]
      have hv2 : v.1 ∉ lattice K w c ∨ v.2 ∉ lattice K w c :=
        not_and_or.1 fun hcon ↦ hv.2 (Set.mk_mem_prod hcon.1 hcon.2)
      rcases hv2 with hv2 | hv2
      · rw [integral_dual_lattice_eq_zero hd s₁ c hv2, zero_mul, mul_zero]
      · rw [integral_dual_lattice_eq_zero hd s₂ c hv2, mul_zero, mul_zero]
    · have h0 : ∀ u, H u v = 0 := fun u ↦ hH_not (fun hc ↦ hv hc.2)
      simp only [h0, integral_zero]
  have hzero : ∫ u, ∫ v, H u v = 0 := by
    rw [integral_integral_swap hint]
    simp only [hc, integral_zero]
  rw [hb] at hzero
  have hpos : ((haarMod K w m₁ : ℝ) : ℂ) * ((haarMod K w m₂ : ℝ) : ℂ) ≠ 0 := by
    have := mul_pos (haarMod_pos K w m₁) (haarMod_pos K w m₂)
    exact_mod_cast this.ne'
  exact (mul_eq_zero.1 hzero).resolve_right hpos

end ERH.Colmez
