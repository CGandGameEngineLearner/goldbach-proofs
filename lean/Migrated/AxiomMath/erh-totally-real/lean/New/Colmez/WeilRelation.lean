import New.Colmez.WeilIdentity

/-!
# The relation between the Fourier transform and characters of second degree

For a number field `K`, a finite place `w`, a generator `d` of the dual lattice of `O_w` and a
diagonal quadratic form `∑ s i * x i ^ 2` on `K_w^n`, write `ℱ` for the Fourier transform
(`fourierPi`), `e(x) = ψ_w(∑ s i x i²)` and `e'(x) = ψ_w(-∑ x i² / (4 s i))`.

* `translate_mem_schwartzSpace`: the Schwartz–Bruhat space is stable under translations;
* `fourierPi_translate`: `ℱ(φ(· - x))(y) = ψ_w(x ⬝ᵥ y) ℱφ(y)`;
* `fourierPi_quad_mul_fourierPi`: **for `φ` in the Schwartz–Bruhat space,**
  `ℱ(e · ℱφ)(x) = (∏ weilGauss d (s i)) · e'(x) · ℱ(e' · φ)(-x / (2 s))`.

In the Weil representation (Yuan–Zhang–Zhang §2.1.3: `r(n(b))` multiplies by a character of
second degree, `r(w)` is a multiple of the Fourier transform) this is the operator form of the
relation `w n(t) w = m(-t⁻¹) n(-t) w n(-t⁻¹)` of `SL₂`, with its scalar `∏ weilGauss d (s i)`;
it is proved from Weil's identity (`weil_identity`) applied to the translates of `φ`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K) {n : Type*} [Fintype n]

/-- Translation of a twisted coset function. -/
lemma cosetFn_sub (b b' : n → LocField w) (c : (LocField w)ˣ) (x z : n → LocField w) :
    cosetFn K w b b' c (z - x) =
      localAddCharC K w (-∑ i, b' i * x i) * cosetFn K w (b + x) b' c z := by
  have h1 : z - x ∈ piCoset K w b c ↔ z ∈ piCoset K w (b + x) c := by
    rw [mem_piCoset, mem_piCoset]
    refine forall_congr' fun i ↦ ?_
    rw [mem_latticeCoset, mem_latticeCoset]
    have h2 : (z - x) i - b i = z i - (b + x) i := by
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    rw [h2]
  by_cases hz : z ∈ piCoset K w (b + x) c
  · rw [cosetFn_apply_of_mem K w (h1.2 hz), cosetFn_apply_of_mem K w hz,
      ← AddChar.map_add_eq_mul]
    congr 1
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply]
    ring
  · rw [cosetFn_apply_of_notMem K w (fun hc ↦ hz (h1.1 hc)), cosetFn_apply_of_notMem K w hz,
      mul_zero]

/-- **The Schwartz–Bruhat space is stable under translations.** -/
theorem translate_mem_schwartzSpace {φ : (n → LocField w) → ℂ} (hφ : φ ∈ schwartzSpace K w n)
    (x : n → LocField w) : (fun z ↦ φ (z - x)) ∈ schwartzSpace K w n := by
  have hle : schwartzSpace K w n ≤ (schwartzSpace K w n).comap
      (LinearMap.funLeft ℂ ℂ fun z : n → LocField w ↦ z - x) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨b, b', c⟩, rfl⟩
    change (fun z ↦ cosetFn K w b b' c (z - x)) ∈ schwartzSpace K w n
    have h1 : (fun z ↦ cosetFn K w b b' c (z - x)) =
        localAddCharC K w (-∑ i, b' i * x i) • cosetFn K w (b + x) b' c :=
      funext fun z ↦ cosetFn_sub K w b b' c x z
    rw [h1]
    exact Submodule.smul_mem _ _ (cosetFn_mem_schwartzSpace K w _ _ _)
  exact hle hφ

/-- The Fourier transform of a translate. -/
lemma fourierPi_translate (φ : (n → LocField w) → ℂ) (x y : n → LocField w) :
    fourierPi K w (fun z ↦ φ (z - x)) y =
      localAddCharC K w (∑ i, x i * y i) * fourierPi K w φ y := by
  simp only [fourierPi]
  rw [← integral_const_mul, ← integral_add_right_eq_self _ x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  change φ (z + x - x) * ((localAddChar K w (∑ i, y i * (z + x) i) : Circle) : ℂ) =
    localAddCharC K w (∑ i, x i * y i) *
      (φ z * ((localAddChar K w (∑ i, y i * z i) : Circle) : ℂ))
  rw [add_sub_cancel_right, ← localAddCharC_apply, ← localAddCharC_apply, mul_left_comm,
    ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- The Fourier transform, written with the complex-valued character. -/
lemma fourierPi_eq (φ : (n → LocField w) → ℂ) (v : n → LocField w) :
    fourierPi K w φ v = ∫ u, φ u * localAddCharC K w (∑ i, v i * u i) := rfl

/-- The Fourier transform of `e · ℱφ` at `x` is the pairing of `e` with the transform of the
translate of `φ` by `x`. -/
lemma fourierPi_mul_fourierPi_eq (φ : (n → LocField w) → ℂ) (e : (n → LocField w) → ℂ)
    (x : n → LocField w) :
    fourierPi K w (fun y ↦ fourierPi K w φ y * e y) x =
      ∫ y, fourierPi K w (fun z ↦ φ (z - x)) y * e y := by
  rw [fourierPi_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  beta_reduce
  rw [fourierPi_translate]
  ring

/-- Translating the variable in the pairing with a function. -/
lemma integral_translate_mul (φ g : (n → LocField w) → ℂ) (x : n → LocField w) :
    ∫ z, φ (z - x) * g z = ∫ u, φ u * g (u + x) := by
  have h := integral_add_right_eq_self (μ := (volume : Measure (n → LocField w)))
    (fun z : n → LocField w ↦ φ (z - x) * g z) x
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  beta_reduce
  rw [add_sub_cancel_right]

/-- The character `ψ_w(-∑ y i² / (4 s i))` at a sum. -/
lemma dualQuadChar_add (s : n → (LocField w)ˣ) (u x : n → LocField w) :
    localAddCharC K w (-∑ i, (u + x) i * (u + x) i * (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w)) =
      localAddCharC K w (-∑ i, x i * x i * (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w)) *
      (localAddCharC K w (-∑ i, u i * u i * (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w)) *
      localAddCharC K w (∑ i, -(x i * (((twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w)) * u i)) := by
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs0 : (s i : LocField w) ≠ 0 := (s i).ne_zero
  have h20 : (2 : LocField w) ≠ 0 := (twoUnit K w).ne_zero
  simp only [Pi.add_apply, Units.val_mul, Units.val_inv_eq_inv_val, coe_twoUnit]
  field_simp
  ring

variable {K w} in
/-- **The Fourier transform of a character of second degree times a Fourier transform.** For
`φ` in the Schwartz–Bruhat space of `K_w^n`:
`ℱ(e · ℱφ)(x) = (∏ weilGauss d (s i)) · e'(x) · ℱ(e' · φ)(-x / (2 s))`, where
`e(x) = ψ_w(∑ s i x i²)` and `e'(x) = ψ_w(-∑ x i² / (4 s i))`. -/
theorem fourierPi_quad_mul_fourierPi {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    (s : n → (LocField w)ˣ) {φ : (n → LocField w) → ℂ} (hφ : φ ∈ schwartzSpace K w n)
    (x : n → LocField w) :
    fourierPi K w (fun y ↦ fourierPi K w φ y *
        localAddCharC K w (∑ i, (s i : LocField w) * y i * y i)) x =
      (∏ i, weilGauss K w d (s i)) *
        localAddCharC K w (-∑ i, x i * x i * (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w)) *
        fourierPi K w (fun u ↦ φ u * localAddCharC K w (-∑ i, u i * u i * (((twoUnit K w * twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w)))
          (fun i ↦ -(x i * (((twoUnit K w * s i)⁻¹ : (LocField w)ˣ) : LocField w))) := by
  have hW := weil_identity hd s (translate_mem_schwartzSpace K w hφ x)
  beta_reduce at hW
  rw [fourierPi_mul_fourierPi_eq, hW, integral_translate_mul, fourierPi_eq, mul_assoc]
  refine congrArg (HMul.hMul (∏ i, weilGauss K w d (s i))) ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  beta_reduce
  rw [dualQuadChar_add]
  ring

end ERH.Colmez
