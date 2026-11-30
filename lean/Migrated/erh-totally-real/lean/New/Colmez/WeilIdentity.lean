import New.Colmez.WeilIndex

/-!
# Weil's identity for the Fourier transform of a character of second degree

For a number field `K`, a finite place `w`, the local additive character `ψ_w`, a generator `d`
of the dual lattice of `O_w` and a diagonal quadratic form `∑ s i * x i ^ 2` on `K_w^n`:

* `integral_box_quad_add`: over a box `(c₀ O_w)^n` that is large for every `s i` and contains
  every `y i / (2 s i)`,
  `∫ ψ_w(∑ (s i x i² + x i y i)) dx = ∏ ψ_w(-y i² / (4 s i)) · weilGauss d (s i)`;
* `integrable_mul_of_mem`: a Schwartz–Bruhat function times a bounded continuous function is
  integrable;
* `weil_identity_cosetFn`, `weil_identity`: **Weil's identity** — for `φ` in the Schwartz–Bruhat
  space of `K_w^n`,
  `∫ φ̂(x) ψ_w(∑ s i x i²) dx = (∏ weilGauss d (s i)) · ∫ φ(y) ψ_w(-∑ y i² / (4 s i)) dy`,
  i.e. the Fourier transform of the character of second degree `ψ_w(∑ s i x i²)` is
  `(∏ weilGauss d (s i))` times the character `ψ_w(-∑ y i² / (4 s i))`, as functionals on the
  Schwartz–Bruhat space (Weil, *Sur certains groupes d'opérateurs unitaires*, n° 14, Théorème 2).

This is the identity behind the relation between the Weyl element and the unipotent elements in
the Weil representation (Yuan–Zhang–Zhang §2.1.3), for a quadratic form in diagonal form.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K) {n : Type*} [Fintype n]

/-- The box `(c₀ O_w)^n`. -/
abbrev box (n : Type*) (c₀ : (LocField w)ˣ) : Set (n → LocField w) :=
  Set.univ.pi fun _ : n ↦ lattice K w c₀

lemma measurableSet_box (c₀ : (LocField w)ˣ) : MeasurableSet (box K w n c₀) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_latticeCoset K w 0 c₀

lemma volume_box_lt_top (c₀ : (LocField w)ˣ) : volume (box K w n c₀) < ⊤ := by
  rw [box, volume_pi, Measure.pi_pi]
  exact ENNReal.prod_lt_top fun i _ ↦ volume_latticeCoset_lt_top K w 0 c₀

variable {K w} in
/-- **Completing the square on a box.** -/
theorem integral_box_quad_add {d : (LocField w)ˣ} (hd : IsDualGen K w d) (s : n → (LocField w)ˣ)
    {c₀ : (LocField w)ˣ} (hlarge : ∀ i, IsGaussLarge K w d (s i) c₀) (y : n → LocField w)
    (hy : ∀ i, (((twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w) * y i ∈ lattice K w c₀) :
    ∫ x in box K w n c₀,
        localAddCharC K w (∑ i, ((s i : LocField w) * x i * x i + x i * y i)) =
      ∏ i, (localAddCharC K w (-(y i * y i) *
        (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w)) *
          weilGauss K w d (s i)) := by
  have hmL : MeasurableSet (lattice K w c₀) := measurableSet_latticeCoset K w 0 c₀
  rw [← integral_indicator (measurableSet_box K w c₀)]
  have h_prod (x : n → LocField w) : (box K w n c₀).indicator
      (fun x ↦ localAddCharC K w (∑ i, ((s i : LocField w) * x i * x i + x i * y i))) x =
      ∏ i, (lattice K w c₀).indicator
        (fun t ↦ localAddCharC K w ((s i : LocField w) * t * t + t * y i)) (x i) := by
    by_cases hx : x ∈ box K w n c₀
    · have hx' (i : n) : x i ∈ lattice K w c₀ := hx i (Set.mem_univ i)
      rw [Set.indicator_of_mem hx]
      simp only [Set.indicator_of_mem (hx' _)]
      exact addChar_sum_eq_prod _ _ _
    · obtain ⟨i, hi⟩ : ∃ i, x i ∉ lattice K w c₀ := by
        simpa [Set.mem_pi] using hx
      rw [Set.indicator_of_notMem hx]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [h_prod]
  rw [integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_indicator hmL]
  exact integral_lattice_sq_add_mul hd (hlarge i) (y i) (hy i)

/-- A Schwartz–Bruhat function is integrable. -/
lemma integrable_of_mem_schwartzSpace {φ : (n → LocField w) → ℂ}
    (hφ : φ ∈ schwartzSpace K w n) : Integrable φ := by
  have h := integrable_mul_localAddChar_of_mem K w hφ 0
  have h1 : (fun y ↦ φ y * ((localAddChar K w (∑ i, (0 : n → LocField w) i * y i) : Circle) : ℂ))
      = φ := by
    funext y
    simp
  rwa [h1] at h

/-- A Schwartz–Bruhat function times a bounded continuous function is integrable. -/
lemma integrable_mul_of_mem {φ : (n → LocField w) → ℂ} (hφ : φ ∈ schwartzSpace K w n)
    {g : (n → LocField w) → ℂ} (hg : Continuous g) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    Integrable fun y ↦ φ y * g y :=
  (integrable_of_mem_schwartzSpace K w hφ).mul_bdd hg.aestronglyMeasurable
    (Filter.Eventually.of_forall hg1)

lemma cosetFn_apply_of_mem {b b' : n → LocField w} {c : (LocField w)ˣ} {y : n → LocField w}
    (hy : y ∈ piCoset K w b c) :
    cosetFn K w b b' c y = localAddCharC K w (∑ i, b' i * y i) := by
  classical
  rw [cosetFn, ite_eq_left hy]
  rfl

lemma cosetFn_apply_of_notMem {b b' : n → LocField w} {c : (LocField w)ˣ} {y : n → LocField w}
    (hy : y ∉ piCoset K w b c) : cosetFn K w b b' c y = 0 := by
  classical
  rw [cosetFn, ite_eq_right hy]

variable {K w} in
/-- **Weil's identity on a twisted coset function.** -/
theorem weil_identity_cosetFn {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    (s : n → (LocField w)ˣ) (b b' : n → LocField w) (c : (LocField w)ˣ) :
    ∫ x, fourierPi K w (cosetFn K w b b' c) x *
        localAddCharC K w (∑ i, (s i : LocField w) * x i * x i) =
      (∏ i, weilGauss K w d (s i)) * ∫ y, cosetFn K w b b' c y *
        localAddCharC K w (-∑ i, y i * y i *
          (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w)) := by
  classical
  -- a box containing everything in sight
  obtain ⟨c₀, hc₀, hT⟩ := exists_unit_forall_mul_mem K w
    (Finset.univ.image b' ∪ {((c⁻¹ * d : (LocField w)ˣ) : LocField w)} ∪
      Finset.univ.image (fun i ↦ (((twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w) * b i) ∪
      Finset.univ.image (fun i ↦ (((twoUnit K w * s i)⁻¹ * c : (LocField w)ˣ) : LocField w)) ∪
      Finset.univ.image
        (fun i ↦ ((d * (twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w)))
  have h1 (i : n) : ((c₀⁻¹ : (LocField w)ˣ) : LocField w) * b' i ∈ LocInt w :=
    hT _ (by simp)
  have h2 : ((c₀⁻¹ : (LocField w)ˣ) : LocField w) *
      ((c⁻¹ * d : (LocField w)ˣ) : LocField w) ∈ LocInt w := hT _ (by simp)
  have h3 (i : n) : ((c₀⁻¹ : (LocField w)ˣ) : LocField w) *
      ((((twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w) * b i) ∈ LocInt w :=
    hT _ (by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have h4 (i : n) : ((c₀⁻¹ : (LocField w)ˣ) : LocField w) *
      (((twoUnit K w * s i)⁻¹ * c : (LocField w)ˣ) : LocField w) ∈ LocInt w :=
    hT _ (by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨i, rfl⟩))
  have h5 (i : n) : ((c₀⁻¹ : (LocField w)ˣ) : LocField w) *
      ((d * (twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w) ∈ LocInt w :=
    hT _ (by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨i, rfl⟩)
  have hlarge (i : n) : IsGaussLarge K w d (s i) c₀ := isGaussLarge_of_mem hc₀ (h5 i)
  -- supports
  have hS1 {x : n → LocField w} (hx : x ∈ piCoset K w (-b') (c⁻¹ * d)) : x ∈ box K w n c₀ := by
    intro i _
    have hxi := (mem_piCoset K w).1 hx i
    rw [mem_latticeCoset] at hxi
    rw [mem_lattice]
    have h6 : ((c₀⁻¹ : (LocField w)ˣ) : LocField w) * x i =
        ((c₀⁻¹ : (LocField w)ˣ) : LocField w) * ((c⁻¹ * d : (LocField w)ˣ) : LocField w) *
          ((((c⁻¹ * d)⁻¹ : (LocField w)ˣ) : LocField w) * (x i - (-b') i)) -
        ((c₀⁻¹ : (LocField w)ˣ) : LocField w) * b' i := by
      rw [mul_assoc, ← mul_assoc ((c⁻¹ * d : (LocField w)ˣ) : LocField w), Units.mul_inv, one_mul,
        Pi.neg_apply]
      ring
    rw [h6]
    exact sub_mem (mul_mem h2 hxi) (h1 i)
  have hS2 {y : n → LocField w} (hy : y ∈ piCoset K w b c) (i : n) :
      (((twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w) * y i ∈ lattice K w c₀ := by
    have hyi := (mem_piCoset K w).1 hy i
    rw [mem_latticeCoset] at hyi
    rw [mem_lattice]
    have h6 : ((c₀⁻¹ : (LocField w)ˣ) : LocField w) *
        ((((twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w) * y i) =
        ((c₀⁻¹ : (LocField w)ˣ) : LocField w) *
          ((((twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w) * b i) +
        ((c₀⁻¹ : (LocField w)ˣ) : LocField w) *
          (((twoUnit K w * s i)⁻¹ * c : (LocField w)ˣ) : LocField w) *
          (((c⁻¹ : (LocField w)ˣ) : LocField w) * (y i - b i)) := by
      rw [Units.val_mul, mul_assoc (((c₀⁻¹ : (LocField w)ˣ) : LocField w)) (_ * (c : LocField w)),
        mul_assoc _ (c : LocField w), ← mul_assoc (c : LocField w), Units.mul_inv, one_mul]
      ring
    rw [h6]
    exact add_mem (h3 i) (mul_mem (h4 i) hyi)
  have hmB : MeasurableSet (box K w n c₀) := measurableSet_box K w c₀
  have hmP : MeasurableSet (piCoset K w b c) := measurableSet_piCoset K w b c
  -- the transform is supported in the box
  have hsupp {x : n → LocField w} (hx : x ∉ box K w n c₀) :
      fourierPi K w (cosetFn K w b b' c) x = 0 := by
    rw [fourierPi_cosetFn hd, cosetFn_apply_of_notMem K w (fun hc ↦ hx (hS1 hc)), mul_zero]
  let G : (n → LocField w) × (n → LocField w) → ℂ := fun p ↦
    localAddCharC K w (∑ i, b' i * p.2 i) * localAddCharC K w (∑ i, p.1 i * p.2 i) *
      localAddCharC K w (∑ i, (s i : LocField w) * p.1 i * p.1 i)
  let H : (n → LocField w) → (n → LocField w) → ℂ := fun x y ↦
    (box K w n c₀ ×ˢ piCoset K w b c).indicator G (x, y)
  have hH_mem {x y : n → LocField w} (hx : x ∈ box K w n c₀) (hy : y ∈ piCoset K w b c) :
      H x y = localAddCharC K w (∑ i, b' i * y i) * localAddCharC K w (∑ i, x i * y i) *
        localAddCharC K w (∑ i, (s i : LocField w) * x i * x i) :=
    Set.indicator_of_mem (Set.mk_mem_prod hx hy) G
  have hH_not {x y : n → LocField w} (h : ¬ (x ∈ box K w n c₀ ∧ y ∈ piCoset K w b c)) :
      H x y = 0 := Set.indicator_of_notMem (fun hc ↦ h (Set.mem_prod.1 hc)) G
  -- Step A
  have hA : ∫ x, fourierPi K w (cosetFn K w b b' c) x *
      localAddCharC K w (∑ i, (s i : LocField w) * x i * x i) = ∫ x, ∫ y, H x y := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ box K w n c₀
    · change fourierPi K w (cosetFn K w b b' c) x *
        localAddCharC K w (∑ i, (s i : LocField w) * x i * x i) = ∫ y, H x y
      rw [fourierPi, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ piCoset K w b c
      · change cosetFn K w b b' c y * ((localAddChar K w (∑ i, x i * y i) : Circle) : ℂ) *
          localAddCharC K w (∑ i, (s i : LocField w) * x i * x i) = H x y
        rw [hH_mem hx hy, cosetFn_apply_of_mem K w hy]
        rfl
      · change cosetFn K w b b' c y * ((localAddChar K w (∑ i, x i * y i) : Circle) : ℂ) *
          localAddCharC K w (∑ i, (s i : LocField w) * x i * x i) = H x y
        rw [hH_not (fun hc ↦ hy hc.2), cosetFn_apply_of_notMem K w hy, zero_mul, zero_mul]
    · change fourierPi K w (cosetFn K w b b' c) x *
        localAddCharC K w (∑ i, (s i : LocField w) * x i * x i) = ∫ y, H x y
      have h0 : ∀ y, H x y = 0 := fun y ↦ hH_not (fun hc ↦ hx hc.1)
      simp only [h0, integral_zero, hsupp hx, zero_mul]
  -- Step B: Fubini
  have hG : Continuous G := by
    have c1 : Continuous fun p : (n → LocField w) × (n → LocField w) ↦ ∑ i, b' i * p.2 i := by
      fun_prop
    have c2 : Continuous fun p : (n → LocField w) × (n → LocField w) ↦ ∑ i, p.1 i * p.2 i := by
      fun_prop
    have c3 : Continuous fun p : (n → LocField w) × (n → LocField w) ↦
        ∑ i, (s i : LocField w) * p.1 i * p.1 i := by fun_prop
    exact (((continuous_localAddCharC K w).comp c1).mul
      ((continuous_localAddCharC K w).comp c2)).mul ((continuous_localAddCharC K w).comp c3)
  have hint : Integrable (Function.uncurry H) (volume.prod volume) := by
    have h6 : Function.uncurry H = (box K w n c₀ ×ˢ piCoset K w b c).indicator G :=
      funext fun p ↦ rfl
    rw [h6, integrable_indicator_iff (hmB.prod hmP)]
    refine Measure.integrableOn_of_bounded (M := 1) ?_ hG.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    · rw [Measure.prod_prod]
      exact (ENNReal.mul_lt_top (volume_box_lt_top K w c₀) (volume_piCoset_lt_top K w b c)).ne
    · simp only [G, norm_mul, norm_localAddCharC, mul_one, le_refl]
  -- Step C: the inner integral over the box
  have hC (y : n → LocField w) : ∫ x, H x y = cosetFn K w b b' c y *
      ∏ i, (localAddCharC K w (-(y i * y i) *
        (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w)) *
          weilGauss K w d (s i)) := by
    by_cases hy : y ∈ piCoset K w b c
    · have h6 : (fun x ↦ H x y) = fun x ↦ localAddCharC K w (∑ i, b' i * y i) *
          (box K w n c₀).indicator (fun x ↦
            localAddCharC K w (∑ i, ((s i : LocField w) * x i * x i + x i * y i))) x := by
        funext x
        by_cases hx : x ∈ box K w n c₀
        · rw [Set.indicator_of_mem hx, hH_mem hx hy, mul_assoc, ← AddChar.map_add_eq_mul,
            ← Finset.sum_add_distrib]
          congr 2
          exact Finset.sum_congr rfl fun i _ ↦ add_comm _ _
        · rw [Set.indicator_of_notMem hx, hH_not (fun hc ↦ hx hc.1), mul_zero]
      rw [h6, integral_const_mul, integral_indicator hmB,
        integral_box_quad_add hd s hlarge y (hS2 hy), cosetFn_apply_of_mem K w hy]
    · have h0 : ∀ x, H x y = 0 := fun x ↦ hH_not (fun hc ↦ hy hc.2)
      simp only [h0, integral_zero, cosetFn_apply_of_notMem K w hy, zero_mul]
  -- conclusion
  rw [hA, integral_integral_swap hint, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change ∫ x, H x y = (∏ i, weilGauss K w d (s i)) * (cosetFn K w b b' c y *
    localAddCharC K w (-∑ i, y i * y i *
      (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w)))
  rw [hC y, Finset.prod_mul_distrib, ← addChar_sum_eq_prod]
  have h7 : ∑ i, -(y i * y i) *
      (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w) =
      -∑ i, y i * y i *
        (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ neg_mul _ _
  rw [h7]
  ring

variable {K w} in
/-- **Weil's identity on the Schwartz–Bruhat space of `K_w^n`**: for a diagonal quadratic form
`∑ s i * x i ^ 2`, the Fourier transform of the character of second degree `ψ_w(∑ s i x i²)` is
`∏ weilGauss d (s i)` times the character `ψ_w(-∑ y i² / (4 s i))`, as functionals on the
Schwartz–Bruhat space. -/
theorem weil_identity {d : (LocField w)ˣ} (hd : IsDualGen K w d) (s : n → (LocField w)ˣ)
    {φ : (n → LocField w) → ℂ} (hφ : φ ∈ schwartzSpace K w n) :
    ∫ x, fourierPi K w φ x * localAddCharC K w (∑ i, (s i : LocField w) * x i * x i) =
      (∏ i, weilGauss K w d (s i)) * ∫ y, φ y * localAddCharC K w (-∑ i, y i * y i *
        (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w)) := by
  have he : Continuous fun x : n → LocField w ↦
      localAddCharC K w (∑ i, (s i : LocField w) * x i * x i) :=
    (continuous_localAddCharC K w).comp (by fun_prop)
  have he' : Continuous fun y : n → LocField w ↦ localAddCharC K w (-∑ i, y i * y i *
      (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w)) :=
    (continuous_localAddCharC K w).comp (by fun_prop)
  have hb : ∀ x : n → LocField w,
      ‖localAddCharC K w (∑ i, (s i : LocField w) * x i * x i)‖ ≤ 1 := fun x ↦
    (norm_localAddCharC K w _).le
  have hb' : ∀ y : n → LocField w, ‖localAddCharC K w (-∑ i, y i * y i *
      (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w))‖ ≤ 1 := fun y ↦
    (norm_localAddCharC K w _).le
  -- the functions satisfying the identity form a submodule of the Schwartz–Bruhat space
  let W : Submodule ℂ ((n → LocField w) → ℂ) :=
    { carrier := {φ | φ ∈ schwartzSpace K w n ∧
        ∫ x, fourierPi K w φ x * localAddCharC K w (∑ i, (s i : LocField w) * x i * x i) =
          (∏ i, weilGauss K w d (s i)) * ∫ y, φ y * localAddCharC K w (-∑ i, y i * y i *
            (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w))}
      add_mem' := fun {φ₁ φ₂} h1 h2 ↦ by
        refine ⟨add_mem h1.1 h2.1, ?_⟩
        rw [fourierPi_add h1.1 h2.1]
        have e1 : (fun x ↦ (fourierPi K w φ₁ + fourierPi K w φ₂) x *
            localAddCharC K w (∑ i, (s i : LocField w) * x i * x i)) =
            (fun x ↦ fourierPi K w φ₁ x *
              localAddCharC K w (∑ i, (s i : LocField w) * x i * x i)) +
            fun x ↦ fourierPi K w φ₂ x *
              localAddCharC K w (∑ i, (s i : LocField w) * x i * x i) :=
          funext fun x ↦ add_mul _ _ _
        have e2 : (fun y ↦ (φ₁ + φ₂) y * localAddCharC K w (-∑ i, y i * y i *
            (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w))) =
            (fun y ↦ φ₁ y * localAddCharC K w (-∑ i, y i * y i *
              (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w))) +
            fun y ↦ φ₂ y * localAddCharC K w (-∑ i, y i * y i *
              (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w)) :=
          funext fun y ↦ add_mul _ _ _
        rw [e1, e2,
          integral_add' (integrable_mul_of_mem K w (fourierPi_mem_schwartzSpace hd h1.1) he hb)
            (integrable_mul_of_mem K w (fourierPi_mem_schwartzSpace hd h2.1) he hb),
          integral_add' (integrable_mul_of_mem K w h1.1 he' hb')
            (integrable_mul_of_mem K w h2.1 he' hb'), h1.2, h2.2, mul_add]
      zero_mem' := by
        refine ⟨zero_mem _, ?_⟩
        have h0 : fourierPi K w (0 : (n → LocField w) → ℂ) = 0 := by
          funext x
          simp [fourierPi]
        simp [h0]
      smul_mem' := fun a φ₁ h1 ↦ by
        refine ⟨Submodule.smul_mem _ a h1.1, ?_⟩
        rw [fourierPi_smul]
        have e1 : (fun x ↦ (a • fourierPi K w φ₁) x *
            localAddCharC K w (∑ i, (s i : LocField w) * x i * x i)) =
            fun x ↦ a * (fourierPi K w φ₁ x *
              localAddCharC K w (∑ i, (s i : LocField w) * x i * x i)) :=
          funext fun x ↦ mul_assoc _ _ _
        have e2 : (fun y ↦ (a • φ₁) y * localAddCharC K w (-∑ i, y i * y i *
            (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w))) =
            fun y ↦ a * (φ₁ y * localAddCharC K w (-∑ i, y i * y i *
              (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w))) :=
          funext fun y ↦ mul_assoc _ _ _
        rw [e1, e2, integral_const_mul, integral_const_mul, h1.2]
        ring }
  have hle : schwartzSpace K w n ≤ W := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨b, b', c⟩, rfl⟩
    exact ⟨cosetFn_mem_schwartzSpace K w b b' c, weil_identity_cosetFn hd s b b' c⟩
  exact (hle hφ).2

end ERH.Colmez
