import New.Colmez.LocalSchwartz
import Lib.Adelic.Adeles.StrongApproximation

/-!
# The Schwartz–Bruhat space of `K_w^n` and the Fourier transform on it

For a number field `K` and a finite place `w`:

* `continuous_localAddChar`: the local additive character `ψ_w` is continuous;
* `schwartzSpace K w n`: the linear span of the twisted coset functions `cosetFn b b' c`
  (characteristic functions of cosets `b + c O_w^n` times characters `ψ_w(b' ⬝ᵥ x)`);
* `fourierIntegrable K w n`: the submodule of functions `φ` for which every
  `y ↦ φ(y) ψ_w(x ⬝ᵥ y)` is integrable; it contains the Schwartz–Bruhat space
  (`integrable_mul_localAddChar_of_mem`);
* `fourierPi_mem_schwartzSpace`: the Fourier transform maps the space into itself;
* `fourierPi_fourierPi_of_mem`: **Fourier inversion** on the space:
  `ℱ(ℱ φ)(x) = (haarMod d)^n · φ(-x)`, `d` a generator of the dual lattice of `O_w`.

Source: the Fourier analysis on `V(F_v)` used by the Weil representation (Yuan–Zhang–Zhang
§2.1.3); the space is the space `S(V(F_v))` of Yuan–Zhang §6.1 at a finite place (every locally
constant function of compact support is such a combination; that equality is not proved here and
is not used).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K) {n : Type*} [Fintype n]

/-- The local additive character is continuous. -/
@[fun_prop]
lemma continuous_localAddChar : Continuous (localAddChar K w) := by
  have h : Continuous fun x : LocField w ↦ ψf K (singleAdele w x) :=
    continuous_ψf.comp (continuous_singleAdele w)
  have h' : (fun x : LocField w ↦ ψf K (singleAdele w x)) = localAddChar K w :=
    funext fun x ↦ (localAddChar_apply K w x).symm
  rw [← h']
  exact h

/-- The character `x ↦ ψ_w(∑ a i * x i)` of `K_w^n` is continuous. -/
lemma continuous_localAddChar_sum (a : n → LocField w) :
    Continuous fun x : n → LocField w ↦ ((localAddChar K w (∑ i, a i * x i) : Circle) : ℂ) := by
  have h1 : Continuous fun x : n → LocField w ↦ ∑ i, a i * x i :=
    by fun_prop
  have h2 : Continuous fun x : n → LocField w ↦ localAddChar K w (∑ i, a i * x i) :=
    (continuous_localAddChar K w).comp h1
  exact continuous_subtype_val.comp h2

/-- A coset `b + c O_w` has finite measure. -/
lemma volume_latticeCoset_lt_top (b : LocField w) (c : (LocField w)ˣ) :
    volume (latticeCoset K w b c) < ⊤ := by
  have h1 : latticeCoset K w b c =
      (fun y : LocField w ↦ (c : LocField w) * y + b) '' (LocInt w : Set (LocField w)) := by
    ext y
    constructor
    · intro hy
      refine ⟨((c⁻¹ : (LocField w)ˣ) : LocField w) * (y - b), hy, ?_⟩
      change (c : LocField w) * (((c⁻¹ : (LocField w)ˣ) : LocField w) * (y - b)) + b = y
      rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
    · rintro ⟨z, hz, rfl⟩
      change ((c⁻¹ : (LocField w)ˣ) : LocField w) * ((c : LocField w) * z + b - b) ∈ LocInt w
      rw [add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
      exact hz
  rw [h1]
  exact ((isCompact_LocInt w).image
    ((continuous_const.mul continuous_id).add continuous_const)).measure_lt_top

/-- A coset `b + c O_w^n` has finite measure. -/
lemma volume_piCoset_lt_top (b : n → LocField w) (c : (LocField w)ˣ) :
    volume (piCoset K w b c) < ⊤ := by
  rw [piCoset, volume_pi, Measure.pi_pi]
  exact ENNReal.prod_lt_top fun i _ ↦ volume_latticeCoset_lt_top K w (b i) c

lemma measurableSet_piCoset (b : n → LocField w) (c : (LocField w)ˣ) :
    MeasurableSet (piCoset K w b c) :=
  MeasurableSet.univ_pi fun i ↦ measurableSet_latticeCoset K w (b i) c

/-- A twisted coset function times a character is integrable. -/
lemma integrable_cosetFn_mul (b b' : n → LocField w) (c : (LocField w)ˣ) (x : n → LocField w) :
    Integrable fun y ↦ cosetFn K w b b' c y *
      ((localAddChar K w (∑ i, x i * y i) : Circle) : ℂ) := by
  classical
  have h1 : (fun y ↦ cosetFn K w b b' c y * ((localAddChar K w (∑ i, x i * y i) : Circle) : ℂ)) =
      (piCoset K w b c).indicator fun y ↦
        ((localAddChar K w (∑ i, b' i * y i) : Circle) : ℂ) *
          ((localAddChar K w (∑ i, x i * y i) : Circle) : ℂ) := by
    funext y
    by_cases hy : y ∈ piCoset K w b c
    · rw [Set.indicator_of_mem hy, cosetFn, ite_eq_left hy]
    · rw [Set.indicator_of_notMem hy, cosetFn, ite_eq_right hy, zero_mul]
  rw [h1, integrable_indicator_iff (measurableSet_piCoset K w b c)]
  have hcont : Continuous fun y : n → LocField w ↦
      ((localAddChar K w (∑ i, b' i * y i) : Circle) : ℂ) *
        ((localAddChar K w (∑ i, x i * y i) : Circle) : ℂ) :=
    (continuous_localAddChar_sum K w b').mul (continuous_localAddChar_sum K w x)
  refine Measure.integrableOn_of_bounded (M := 1) (volume_piCoset_lt_top K w b c).ne
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one]

/-- The Schwartz–Bruhat space of `K_w^n`: the span of the twisted coset functions. -/
def schwartzSpace (n : Type*) [Fintype n] : Submodule ℂ ((n → LocField w) → ℂ) :=
  Submodule.span ℂ (Set.range fun p : (n → LocField w) × (n → LocField w) × (LocField w)ˣ ↦
    cosetFn K w p.1 p.2.1 p.2.2)

lemma cosetFn_mem_schwartzSpace (b b' : n → LocField w) (c : (LocField w)ˣ) :
    cosetFn K w b b' c ∈ schwartzSpace K w n :=
  Submodule.subset_span ⟨(b, b', c), rfl⟩

/-- The functions `φ` on `K_w^n` for which every `y ↦ φ(y) ψ_w(x ⬝ᵥ y)` is integrable. -/
def fourierIntegrable (n : Type*) [Fintype n] : Submodule ℂ ((n → LocField w) → ℂ) where
  carrier := {φ | ∀ x : n → LocField w,
    Integrable fun y ↦ φ y * ((localAddChar K w (∑ i, x i * y i) : Circle) : ℂ)}
  add_mem' := fun {φ₁ φ₂} h1 h2 x ↦ by
    have h3 : (fun y ↦ (φ₁ + φ₂) y * ((localAddChar K w (∑ i, x i * y i) : Circle) : ℂ)) =
        (fun y ↦ φ₁ y * ((localAddChar K w (∑ i, x i * y i) : Circle) : ℂ)) +
          fun y ↦ φ₂ y * ((localAddChar K w (∑ i, x i * y i) : Circle) : ℂ) :=
      funext fun y ↦ add_mul _ _ _
    rw [h3]
    exact (h1 x).add (h2 x)
  zero_mem' := fun x ↦ by
    have h0 : (fun y : n → LocField w ↦ (0 : (n → LocField w) → ℂ) y *
        ((localAddChar K w (∑ i, x i * y i) : Circle) : ℂ)) = fun _ ↦ 0 :=
      funext fun y ↦ zero_mul _
    rw [h0]
    exact integrable_zero _ _ _
  smul_mem' := fun a φ h x ↦ by
    have h3 : (fun y ↦ (a • φ) y * ((localAddChar K w (∑ i, x i * y i) : Circle) : ℂ)) =
        fun y ↦ a * (φ y * ((localAddChar K w (∑ i, x i * y i) : Circle) : ℂ)) :=
      funext fun y ↦ mul_assoc _ _ _
    rw [h3]
    exact (h x).const_mul a

/-- **Integrability on the Schwartz–Bruhat space.** -/
theorem integrable_mul_localAddChar_of_mem {φ : (n → LocField w) → ℂ}
    (hφ : φ ∈ schwartzSpace K w n) (x : n → LocField w) :
    Integrable fun y ↦ φ y * ((localAddChar K w (∑ i, x i * y i) : Circle) : ℂ) := by
  have hle : schwartzSpace K w n ≤ fourierIntegrable K w n := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨b, b', c⟩, rfl⟩ x
    exact integrable_cosetFn_mul K w b b' c x
  exact hle hφ x

variable {K w} in
/-- The Fourier transform is additive on the Schwartz–Bruhat space. -/
lemma fourierPi_add {φ₁ φ₂ : (n → LocField w) → ℂ} (h1 : φ₁ ∈ schwartzSpace K w n)
    (h2 : φ₂ ∈ schwartzSpace K w n) :
    fourierPi K w (φ₁ + φ₂) = fourierPi K w φ₁ + fourierPi K w φ₂ := by
  funext x
  simp only [fourierPi, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_localAddChar_of_mem K w h1 x)
    (integrable_mul_localAddChar_of_mem K w h2 x)

lemma fourierPi_smul (a : ℂ) (φ : (n → LocField w) → ℂ) :
    fourierPi K w (a • φ) = a • fourierPi K w φ :=
  funext fun x ↦ fourierPi_const_mul K w a φ x

variable {K w} in
/-- **The Fourier transform maps the Schwartz–Bruhat space into itself.** -/
theorem fourierPi_mem_schwartzSpace {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    {φ : (n → LocField w) → ℂ} (hφ : φ ∈ schwartzSpace K w n) :
    fourierPi K w φ ∈ schwartzSpace K w n := by
  refine Submodule.span_induction (p := fun φ _ ↦ fourierPi K w φ ∈ schwartzSpace K w n)
    ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨⟨b, b', c⟩, rfl⟩
    have h1 : fourierPi K w (cosetFn K w b b' c) =
        (((localAddChar K w (∑ i, b i * b' i) : Circle) : ℂ) *
          (haarMod K w c : ℝ) ^ Fintype.card n) • cosetFn K w (-b') b (c⁻¹ * d) :=
      funext fun y ↦ fourierPi_cosetFn hd b b' c y
    rw [h1]
    exact Submodule.smul_mem _ _ (cosetFn_mem_schwartzSpace K w _ _ _)
  · have h0 : fourierPi K w (0 : (n → LocField w) → ℂ) = 0 := by
      funext x
      simp [fourierPi]
    rw [h0]
    exact zero_mem _
  · intro φ₁ φ₂ h1 h2 h1' h2'
    rw [fourierPi_add h1 h2]
    exact add_mem h1' h2'
  · intro a φ₁ _ h1
    rw [fourierPi_smul]
    exact Submodule.smul_mem _ _ h1

variable {K w} in
/-- **Fourier inversion on the Schwartz–Bruhat space of `K_w^n`.** -/
theorem fourierPi_fourierPi_of_mem {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    {φ : (n → LocField w) → ℂ} (hφ : φ ∈ schwartzSpace K w n) (x : n → LocField w) :
    fourierPi K w (fourierPi K w φ) x = (haarMod K w d : ℝ) ^ Fintype.card n * φ (-x) := by
  refine Submodule.span_induction (p := fun φ _ ↦ fourierPi K w (fourierPi K w φ) x =
    (haarMod K w d : ℝ) ^ Fintype.card n * φ (-x)) ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨⟨b, b', c⟩, rfl⟩
    exact fourierPi_fourierPi_cosetFn hd b b' c x
  · simp [fourierPi]
  · intro φ₁ φ₂ h1 h2 h1' h2'
    rw [fourierPi_add h1 h2, fourierPi_add (fourierPi_mem_schwartzSpace hd h1)
      (fourierPi_mem_schwartzSpace hd h2), Pi.add_apply, h1', h2', Pi.add_apply, mul_add]
  · intro a φ₁ _ h1
    rw [fourierPi_smul, fourierPi_smul, Pi.smul_apply, h1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

end ERH.Colmez
