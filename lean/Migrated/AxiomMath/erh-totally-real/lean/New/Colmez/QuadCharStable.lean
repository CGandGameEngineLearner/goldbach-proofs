import New.Colmez.CosetRefinement
import New.Colmez.WeilRelation
import New.Colmez.DualGenerator

/-!
# The Schwartz–Bruhat space is stable under multiplication by characters of second degree

For a number field `K`, a finite place `w` and `t : n → K_w`, multiplication by the character of
second degree `x ↦ ψ_w(∑ t i * x i ^ 2)` maps the Schwartz–Bruhat space of `K_w^n` into itself
(`quad_mul_mem_schwartzSpace`). These are the operators `r(n(b))` of the Weil representation
(Yuan–Zhang–Zhang §2.1.3) for a diagonal quadratic form.

Proof: on a coset `a + c₁ O_w` of a lattice small enough for `t` (`d⁻¹ t c₁² ∈ O_w`),
`ψ_w(t x²) = ψ_w(-t a²) ψ_w(2 t a x)` (`localAddCharC_sq_of_mem_latticeCoset`); a coset of
`c O_w` is a finite union of such cosets (`exists_finset_lattice_eq_sum`); and a twisted coset
function of `K_w^n` is a product over the coordinates (`cosetFn_eq_prod`).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K) {n : Type*} [Fintype n]

/-- A twisted coset function of `K_w^n` is a product over the coordinates. -/
lemma cosetFn_eq_prod (b b' : n → LocField w) (c : (LocField w)ˣ) (x : n → LocField w) :
    cosetFn K w b b' c x = ∏ i, (latticeCoset K w (b i) c).indicator
      (fun y ↦ localAddCharC K w (b' i * y)) (x i) := by
  by_cases hx : x ∈ piCoset K w b c
  · have hx' (i : n) : x i ∈ latticeCoset K w (b i) c := (mem_piCoset K w).1 hx i
    rw [cosetFn_apply_of_mem K w hx]
    simp only [Set.indicator_of_mem (hx' _)]
    exact addChar_sum_eq_prod _ _ _
  · obtain ⟨i, hi⟩ : ∃ i, x i ∉ latticeCoset K w (b i) c := by
      simpa [mem_piCoset] using hx
    rw [cosetFn_apply_of_notMem K w hx]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

variable {K w} in
/-- On a coset `a + c₁ O_w` of a lattice small for `t`, the character of second degree
`ψ_w(t x²)` is a constant times a character. -/
lemma localAddCharC_sq_of_mem_latticeCoset {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    {t a x : LocField w} {c₁ : (LocField w)ˣ}
    (hsmall : ((d⁻¹ : (LocField w)ˣ) : LocField w) * t * c₁ * c₁ ∈ LocInt w)
    (hx : x ∈ latticeCoset K w a c₁) :
    localAddCharC K w (t * x * x) =
      localAddCharC K w (-(t * a * a)) * localAddCharC K w (2 * t * a * x) := by
  rw [mem_latticeCoset] at hx
  have hd0 : (d : LocField w) ≠ 0 := d.ne_zero
  have hc0 : (c₁ : LocField w) ≠ 0 := c₁.ne_zero
  have h1 : t * x * x = -(t * a * a) + 2 * t * a * x + (d : LocField w) *
      (((d⁻¹ : (LocField w)ˣ) : LocField w) * t * c₁ * c₁ *
        (((c₁⁻¹ : (LocField w)ˣ) : LocField w) * (x - a)) *
        (((c₁⁻¹ : (LocField w)ˣ) : LocField w) * (x - a))) := by
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [h1, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
    localAddCharC_dualGen_mul hd (mul_mem (mul_mem hsmall hx) hx), mul_one]

variable {K w} in
/-- **One variable.** The characteristic function of a coset `b + c O_w` times a character and
a character of second degree is a finite combination of twisted characteristic functions of
cosets of a lattice `c₁ O_w ⊆ c O_w` that is small for `t`. -/
lemma exists_finset_coset_quad {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    (b b' t : LocField w) (c c₁ : (LocField w)ˣ)
    (hsub : ((c⁻¹ * c₁ : (LocField w)ˣ) : LocField w) ∈ LocInt w)
    (hsmall : ((d⁻¹ : (LocField w)ˣ) : LocField w) * t * c₁ * c₁ ∈ LocInt w) :
    ∃ R : Finset (LocField w), ∀ x : LocField w,
      localAddCharC K w (t * x * x) * (latticeCoset K w b c).indicator
          (fun y ↦ localAddCharC K w (b' * y)) x =
        ∑ v ∈ R, localAddCharC K w (-(t * (b + v) * (b + v))) *
          (latticeCoset K w (b + v) c₁).indicator
            (fun y ↦ localAddCharC K w ((b' + 2 * t * (b + v)) * y)) x := by
  classical
  obtain ⟨R, -, hR⟩ := exists_finset_lattice_eq_sum K w c c₁ hsub
  refine ⟨R, fun x ↦ ?_⟩
  -- membership in a translated coset
  have hmem (v : LocField w) (e : (LocField w)ˣ) :
      x ∈ latticeCoset K w (b + v) e ↔ x - b ∈ latticeCoset K w v e := by
    rw [mem_latticeCoset, mem_latticeCoset, sub_sub]
  have hmem0 : x ∈ latticeCoset K w b c ↔ x - b ∈ lattice K w c := by
    rw [mem_latticeCoset, mem_lattice]
  -- the left side as a sum over the refinement
  have h1 : (latticeCoset K w b c).indicator (fun y ↦ localAddCharC K w (b' * y)) x =
      ∑ v ∈ R, (latticeCoset K w (b + v) c₁).indicator
        (fun y ↦ localAddCharC K w (b' * y)) x := by
    have h2 : (latticeCoset K w b c).indicator (fun y ↦ localAddCharC K w (b' * y)) x =
        localAddCharC K w (b' * x) * (lattice K w c).indicator (fun _ ↦ (1 : ℂ)) (x - b) := by
      by_cases hx : x ∈ latticeCoset K w b c
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem0.1 hx), mul_one]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h ↦ hx (hmem0.2 h)),
          mul_zero]
    rw [h2, hR (x - b), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hx : x ∈ latticeCoset K w (b + v) c₁
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmem v c₁).1 hx), mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h ↦ hx ((hmem v c₁).2 h)),
        mul_zero]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hx : x ∈ latticeCoset K w (b + v) c₁
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
      localAddCharC_sq_of_mem_latticeCoset hd hsmall hx, mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, mul_zero]

variable {K w} in
/-- A character of second degree times a twisted coset function lies in the Schwartz–Bruhat
space. -/
theorem quad_mul_cosetFn_mem {d : (LocField w)ˣ} (hd : IsDualGen K w d) (t : n → LocField w)
    (b b' : n → LocField w) (c : (LocField w)ˣ) :
    (fun x ↦ localAddCharC K w (∑ i, t i * x i * x i) * cosetFn K w b b' c x) ∈
      schwartzSpace K w n := by
  classical
  -- a lattice inside `c O_w` that is small for every `t i`
  obtain ⟨c₂, hc₂, hT⟩ := exists_unit_forall_mul_mem K w
    (Finset.univ.image fun i ↦ ((d⁻¹ : (LocField w)ˣ) : LocField w) * t i * c * c)
  have hsub : ((c⁻¹ * (c₂⁻¹ * c) : (LocField w)ˣ) : LocField w) ∈ LocInt w := by
    have h1 : c⁻¹ * (c₂⁻¹ * c) = c₂⁻¹ := by
      rw [mul_comm c₂⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [h1]
    exact hc₂
  have hsmall (i : n) : ((d⁻¹ : (LocField w)ˣ) : LocField w) * t i *
      ((c₂⁻¹ * c : (LocField w)ˣ) : LocField w) * ((c₂⁻¹ * c : (LocField w)ˣ) : LocField w) ∈
      LocInt w := by
    have h1 := mul_mem (hT _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hc₂
    have h2 : ((d⁻¹ : (LocField w)ˣ) : LocField w) * t i *
        ((c₂⁻¹ * c : (LocField w)ˣ) : LocField w) * ((c₂⁻¹ * c : (LocField w)ˣ) : LocField w) =
        ((c₂⁻¹ : (LocField w)ˣ) : LocField w) *
          (((d⁻¹ : (LocField w)ˣ) : LocField w) * t i * c * c) *
          ((c₂⁻¹ : (LocField w)ˣ) : LocField w) := by
      rw [Units.val_mul]
      ring
    rw [h2]
    exact h1
  choose R hR using fun i ↦
    exists_finset_coset_quad hd (b i) (b' i) (t i) c (c₂⁻¹ * c) hsub (hsmall i)
  -- the function is a finite combination of twisted coset functions
  have hfun : (fun x ↦ localAddCharC K w (∑ i, t i * x i * x i) * cosetFn K w b b' c x) =
      ∑ p ∈ Fintype.piFinset R,
        (∏ i, localAddCharC K w (-(t i * (b i + p i) * (b i + p i)))) •
          cosetFn K w (fun i ↦ b i + p i) (fun i ↦ b' i + 2 * t i * (b i + p i)) (c₂⁻¹ * c) := by
    funext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [addChar_sum_eq_prod, cosetFn_eq_prod, ← Finset.prod_mul_distrib]
    simp_rw [hR]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.prod_mul_distrib, cosetFn_eq_prod]
  rw [hfun]
  exact Submodule.sum_mem _ fun p _ ↦
    Submodule.smul_mem _ _ (cosetFn_mem_schwartzSpace K w _ _ _)

variable {K w} in
/-- **The Schwartz–Bruhat space is stable under multiplication by characters of second
degree.** -/
theorem quad_mul_mem_schwartzSpace {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    (t : n → LocField w) {φ : (n → LocField w) → ℂ} (hφ : φ ∈ schwartzSpace K w n) :
    (fun x ↦ localAddCharC K w (∑ i, t i * x i * x i) * φ x) ∈ schwartzSpace K w n := by
  have hle : schwartzSpace K w n ≤ (schwartzSpace K w n).comap
      (LinearMap.mulLeft ℂ fun x : n → LocField w ↦
        localAddCharC K w (∑ i, t i * x i * x i)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨b, b', c⟩, rfl⟩
    exact quad_mul_cosetFn_mem hd t b b' c
  exact hle hφ

/-- The same without a chosen generator of the dual lattice (one exists at every place). -/
theorem quad_mul_mem_schwartzSpace' (t : n → LocField w) {φ : (n → LocField w) → ℂ}
    (hφ : φ ∈ schwartzSpace K w n) :
    (fun x ↦ localAddCharC K w (∑ i, t i * x i * x i) * φ x) ∈ schwartzSpace K w n := by
  obtain ⟨d, hd⟩ := exists_isDualGen K w
  exact quad_mul_mem_schwartzSpace hd t hφ

end ERH.Colmez
