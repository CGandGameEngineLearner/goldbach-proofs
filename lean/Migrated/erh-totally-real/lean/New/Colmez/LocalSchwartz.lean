import New.Colmez.LocalHaar

/-!
# The Fourier transform on `K_w^n`: cosets of lattices twisted by characters, and inversion

For a number field `K`, a finite place `w`, the local additive character `ψ_w` and the Haar
measure of `K_w` with `vol(O_w) = 1`, on `V = K_w^n` with the pairing `x ⬝ᵥ y`:

* `cosetFn K w b b' c`: the function `x ↦ 1_{b + c O_w^n}(x) · ψ_w(b' ⬝ᵥ x)`; finite combinations
  of these are the Schwartz–Bruhat functions on `V`;
* `fourierPi K w φ`: the Fourier transform `x ↦ ∫ φ(y) ψ_w(x ⬝ᵥ y) dy`;
* `IsDualGen K w d`: `d` generates the dual lattice of `O_w` for `ψ_w` (`ψ_w` is trivial on
  `t O_w` iff `t ∈ d O_w`); `isDualGen_one` : `d = 1` at a place not dividing the different;
* `fourierPi_cosetFn`: the transform of `cosetFn b b' c` is
  `ψ_w(b ⬝ᵥ b') · (haarMod c)^n · cosetFn (-b') b (c⁻¹ d)`;
* `fourierPi_fourierPi_cosetFn`: **Fourier inversion** on these functions:
  `ℱ(ℱ φ)(x) = (haarMod d)^n · φ(-x)`.

Source: this is the Fourier analysis on `V(F_v)` behind the Weil representation of Yuan–Zhang–Zhang
§2.1.3 (`r(w) φ = γ · φ̂`), used in Yuan–Zhang §6–§8.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory
open scoped Pointwise NNReal

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K) {n : Type*} [Fintype n]

/-- The coercion `Circle → ℂ` of a finite product. -/
lemma circle_coe_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) :=
  map_prod Circle.coeHom f s

/-- The coset `b + c O_w^n` of `K_w^n`. -/
def piCoset (b : n → LocField w) (c : (LocField w)ˣ) : Set (n → LocField w) :=
  Set.univ.pi fun i ↦ latticeCoset K w (b i) c

omit [Fintype n] in
lemma mem_piCoset {b : n → LocField w} {c : (LocField w)ˣ} {x : n → LocField w} :
    x ∈ piCoset K w b c ↔ ∀ i, x i ∈ latticeCoset K w (b i) c := by
  simp [piCoset, Set.mem_pi]

open Classical in
/-- The characteristic function of the coset `b + c O_w^n` times the character `ψ_w(b' ⬝ᵥ x)`. -/
def cosetFn (b b' : n → LocField w) (c : (LocField w)ˣ) (x : n → LocField w) : ℂ :=
  if x ∈ piCoset K w b c then ((localAddChar K w (∑ i, b' i * x i) : Circle) : ℂ) else 0

/-- The Fourier transform on `K_w^n` for the pairing `∑ x i * y i`. -/
def fourierPi (φ : (n → LocField w) → ℂ) (x : n → LocField w) : ℂ :=
  ∫ y, φ y * ((localAddChar K w (∑ i, x i * y i) : Circle) : ℂ)

/-- `d` generates the dual lattice of `O_w` for `ψ_w`. -/
def IsDualGen (d : (LocField w)ˣ) : Prop :=
  ∀ t : LocField w, (∀ y ∈ LocInt w, localAddChar K w (t * y) = 1) ↔
    ((d⁻¹ : (LocField w)ˣ) : LocField w) * t ∈ LocInt w

/-- At a place not dividing the different, `O_w` is its own dual. -/
lemma isDualGen_one (hw : ¬ differentIdeal ℤ (𝓞 K) ≤ w.asIdeal) : IsDualGen K w 1 := fun t ↦ by
  rw [localAddChar_mul_eq_one_iff_mem K w hw]
  simp

variable {K w} in
/-- **The Fourier transform of a twisted coset function.** -/
theorem fourierPi_cosetFn {d : (LocField w)ˣ} (hd : IsDualGen K w d) (b b' : n → LocField w)
    (c : (LocField w)ˣ) (x : n → LocField w) :
    fourierPi K w (cosetFn K w b b' c) x =
      ((localAddChar K w (∑ i, b i * b' i) : Circle) : ℂ) * (haarMod K w c : ℝ) ^ Fintype.card n *
        cosetFn K w (-b') b (c⁻¹ * d) x := by
  classical
  -- the integrand is a product over the coordinates
  have h_prod (y : n → LocField w) :
      cosetFn K w b b' c y * ((localAddChar K w (∑ i, x i * y i) : Circle) : ℂ) =
      ∏ i, (latticeCoset K w (b i) c).indicator
        (fun t ↦ ((localAddChar K w ((x i + b' i) * t) : Circle) : ℂ)) (y i) := by
    by_cases hy : y ∈ piCoset K w b c
    · have hy' (i : n) : y i ∈ latticeCoset K w (b i) c := (mem_piCoset K w).1 hy i
      simp only [cosetFn, ite_eq_left hy, Set.indicator_of_mem (hy' _)]
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib,
        addChar_sum_eq_prod]
      rw [circle_coe_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [add_mul, add_comm]
    · obtain ⟨i, hi⟩ : ∃ i, y i ∉ latticeCoset K w (b i) c := by
        simpa [mem_piCoset] using hy
      simp only [cosetFn, ite_eq_right hy, zero_mul]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp only [fourierPi, h_prod]
  rw [integral_fintype_prod_volume_eq_prod]
  simp_rw [integral_indicator (measurableSet_latticeCoset K w _ c),
    integral_latticeCoset_localAddChar K w _ _ c]
  -- the product of the one-variable transforms
  have h_dual (i : n) : (∀ y ∈ LocInt w,
      localAddChar K w ((x i + b' i) * (c : LocField w) * y) = 1) ↔
      x i ∈ latticeCoset K w ((-b') i) (c⁻¹ * d) := by
    rw [hd, mem_latticeCoset]
    have h1 : ((d⁻¹ : (LocField w)ˣ) : LocField w) * ((x i + b' i) * (c : LocField w)) =
        (((c⁻¹ * d)⁻¹ : (LocField w)ˣ) : LocField w) * (x i - (-b') i) := by
      rw [mul_inv_rev, inv_inv, Units.val_mul, Pi.neg_apply, sub_neg_eq_add]
      ring
    rw [h1]
  by_cases hx : x ∈ piCoset K w (-b') (c⁻¹ * d)
  · have hx' (i : n) := (h_dual i).2 ((mem_piCoset K w).1 hx i)
    simp only [cosetFn, ite_eq_left hx, ite_eq_left (hx' _), mul_one]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [← circle_coe_prod, ← addChar_sum_eq_prod]
    rw [mul_right_comm, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
    congr 3
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · obtain ⟨i, hi⟩ : ∃ i, x i ∉ latticeCoset K w ((-b') i) (c⁻¹ * d) := by
      simpa [mem_piCoset] using hx
    simp only [cosetFn, ite_eq_right hx, mul_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [ite_eq_right (fun hc ↦ hi ((h_dual i).1 hc)), mul_zero]

/-- The Fourier transform commutes with multiplication by a constant. -/
lemma fourierPi_const_mul (C : ℂ) (φ : (n → LocField w) → ℂ) (x : n → LocField w) :
    fourierPi K w (fun y ↦ C * φ y) x = C * fourierPi K w φ x := by
  simp only [fourierPi, mul_assoc]
  exact integral_const_mul _ _

/-- Reflection of a twisted coset function. -/
lemma cosetFn_neg (b b' : n → LocField w) (c : (LocField w)ˣ) (x : n → LocField w) :
    cosetFn K w (-b) (-b') c x = cosetFn K w b b' c (-x) := by
  classical
  have h1 : x ∈ piCoset K w (-b) c ↔ -x ∈ piCoset K w b c := by
    rw [mem_piCoset, mem_piCoset]
    refine forall_congr' fun i ↦ ?_
    rw [mem_latticeCoset, mem_latticeCoset]
    have h2 : ((c⁻¹ : (LocField w)ˣ) : LocField w) * ((-x) i - b i) =
        -(((c⁻¹ : (LocField w)ˣ) : LocField w) * (x i - (-b) i)) := by
      simp only [Pi.neg_apply]
      ring
    rw [h2]
    exact (neg_mem_iff (H := (LocInt w).toSubring)).symm
  have h3 : ∑ i, (-b') i * x i = ∑ i, b' i * (-x) i :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  simp only [cosetFn, h1, h3]

variable {K w} in
/-- **Fourier inversion on twisted coset functions**: `ℱ(ℱ φ)(x) = (haarMod d)^n · φ(-x)`. -/
theorem fourierPi_fourierPi_cosetFn {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    (b b' : n → LocField w) (c : (LocField w)ˣ) (x : n → LocField w) :
    fourierPi K w (fourierPi K w (cosetFn K w b b' c)) x =
      (haarMod K w d : ℝ) ^ Fintype.card n * cosetFn K w b b' c (-x) := by
  have h1 : fourierPi K w (cosetFn K w b b' c) = fun y ↦
      (((localAddChar K w (∑ i, b i * b' i) : Circle) : ℂ) *
        (haarMod K w c : ℝ) ^ Fintype.card n) * cosetFn K w (-b') b (c⁻¹ * d) y :=
    funext fun y ↦ fourierPi_cosetFn hd b b' c y
  rw [h1, fourierPi_const_mul, fourierPi_cosetFn hd, ← cosetFn_neg]
  have h2 : (c⁻¹ * d)⁻¹ * d = c := by
    rw [mul_inv_rev, inv_inv, mul_comm d⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have h3 : ((localAddChar K w (∑ i, b i * b' i) : Circle) : ℂ) *
      ((localAddChar K w (∑ i, (-b') i * b i) : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
    have h4 : ∑ i, (b i * b' i + (-b') i * b i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        simp only [Pi.neg_apply]
        ring
    rw [h4, AddChar.map_zero_eq_one]
    rfl
  have h5 : (haarMod K w c : ℝ) ^ Fintype.card n * (haarMod K w (c⁻¹ * d) : ℝ) ^ Fintype.card n =
      (haarMod K w d : ℝ) ^ Fintype.card n := by
    rw [← mul_pow, ← haarMod_mul, mul_inv_cancel_left]
  rw [h2]
  have h6 : ((haarMod K w c : ℝ) : ℂ) ^ Fintype.card n *
      ((haarMod K w (c⁻¹ * d) : ℝ) : ℂ) ^ Fintype.card n =
      ((haarMod K w d : ℝ) : ℂ) ^ Fintype.card n := by exact_mod_cast h5
  linear_combination (((haarMod K w d : ℝ) : ℂ) ^ Fintype.card n *
      cosetFn K w (-b) (-b') c x) * h3 +
    (((localAddChar K w (∑ i, b i * b' i) : Circle) : ℂ) *
      ((localAddChar K w (∑ i, (-b') i * b i) : Circle) : ℂ) * cosetFn K w (-b) (-b') c x) * h6

end ERH.Colmez
