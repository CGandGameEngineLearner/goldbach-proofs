import New.Colmez.QuadCharStable

/-!
# The Schwartz–Bruhat space is stable under coordinatewise scalings

For a number field `K`, a finite place `w` and units `a i` of `K_w`, the scaling
`φ ↦ (x ↦ φ (fun i ↦ a i * x i))` maps the Schwartz–Bruhat space of `K_w^n` into itself
(`scale_mem_schwartzSpace`). These are, up to a scalar, the operators `r(m(a))` of the Weil
representation (Yuan–Zhang–Zhang §2.1.3) and the change of variable `x ↦ -x / (2 s)` in the
relation `ERH.Colmez.fourierPi_quad_mul_fourierPi`, for a diagonal quadratic form.

Proof: the scaled twisted coset function is a product over the coordinates of twisted
characteristic functions of cosets of the lattices `(a i)⁻¹ c O_w`; each is a finite sum over
cosets of one common smaller lattice (`exists_finset_coset_quad` with `t = 0`).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K) {n : Type*} [Fintype n]

/-- Scaling the variable of a twisted characteristic function of a coset. -/
lemma indicator_latticeCoset_mul (b b' : LocField w) (c a : (LocField w)ˣ) (y : LocField w) :
    (latticeCoset K w b c).indicator (fun z ↦ localAddCharC K w (b' * z)) ((a : LocField w) * y) =
      (latticeCoset K w (((a⁻¹ : (LocField w)ˣ) : LocField w) * b) (a⁻¹ * c)).indicator
        (fun z ↦ localAddCharC K w (b' * (a : LocField w) * z)) y := by
  have h1 : (a : LocField w) * y ∈ latticeCoset K w b c ↔
      y ∈ latticeCoset K w (((a⁻¹ : (LocField w)ˣ) : LocField w) * b) (a⁻¹ * c) := by
    rw [mem_latticeCoset, mem_latticeCoset]
    have ha0 : (a : LocField w) ≠ 0 := a.ne_zero
    have hc0 : (c : LocField w) ≠ 0 := c.ne_zero
    have h2 : (((a⁻¹ * c)⁻¹ : (LocField w)ˣ) : LocField w) *
        (y - ((a⁻¹ : (LocField w)ˣ) : LocField w) * b) =
        ((c⁻¹ : (LocField w)ˣ) : LocField w) * ((a : LocField w) * y - b) := by
      simp only [mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
    rw [h2]
  by_cases hy : y ∈ latticeCoset K w (((a⁻¹ : (LocField w)ˣ) : LocField w) * b) (a⁻¹ * c)
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (h1.2 hy), mul_assoc]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h ↦ hy (h1.1 h))]

variable {K w} in
/-- A scaled twisted coset function lies in the Schwartz–Bruhat space. -/
theorem scale_cosetFn_mem (a : n → (LocField w)ˣ) (b b' : n → LocField w) (c : (LocField w)ˣ) :
    (fun x : n → LocField w ↦ cosetFn K w b b' c fun i ↦ (a i : LocField w) * x i) ∈
      schwartzSpace K w n := by
  classical
  obtain ⟨d, hd⟩ := exists_isDualGen K w
  -- a lattice inside every `(a i)⁻¹ c O_w`
  obtain ⟨c₂, hc₂, hT⟩ := exists_unit_forall_mul_mem K w
    (Finset.univ.image fun i ↦ (a i : LocField w))
  have hsub (i : n) : ((((a i)⁻¹ * c)⁻¹ * (c₂⁻¹ * c) : (LocField w)ˣ) : LocField w) ∈
      LocInt w := by
    have h1 : ((a i)⁻¹ * c)⁻¹ * (c₂⁻¹ * c) = c₂⁻¹ * a i := by
      rw [mul_inv_rev, inv_inv, mul_comm c₂⁻¹ c, ← mul_assoc, mul_assoc c⁻¹, mul_comm (a i),
        ← mul_assoc, inv_mul_cancel, one_mul, mul_comm]
    rw [h1, Units.val_mul]
    exact hT _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hsmall (i : n) : ((d⁻¹ : (LocField w)ˣ) : LocField w) * 0 *
      ((c₂⁻¹ * c : (LocField w)ˣ) : LocField w) * ((c₂⁻¹ * c : (LocField w)ˣ) : LocField w) ∈
      LocInt w := by
    rw [mul_zero, zero_mul, zero_mul]
    exact zero_mem _
  choose R hR using fun i ↦ exists_finset_coset_quad hd
    ((((a i)⁻¹ : (LocField w)ˣ) : LocField w) * b i) (b' i * (a i : LocField w)) 0
    ((a i)⁻¹ * c) (c₂⁻¹ * c) (hsub i) (hsmall i)
  have hfun : (fun x : n → LocField w ↦ cosetFn K w b b' c fun i ↦ (a i : LocField w) * x i) =
      ∑ p ∈ Fintype.piFinset R,
        cosetFn K w (fun i ↦ (((a i)⁻¹ : (LocField w)ˣ) : LocField w) * b i + p i)
          (fun i ↦ b' i * (a i : LocField w)) (c₂⁻¹ * c) := by
    funext x
    rw [Finset.sum_apply, cosetFn_eq_prod]
    simp_rw [indicator_latticeCoset_mul]
    have hR' (i : n) (y : LocField w) :
        (latticeCoset K w ((((a i)⁻¹ : (LocField w)ˣ) : LocField w) * b i) ((a i)⁻¹ * c)).indicator
          (fun z ↦ localAddCharC K w (b' i * (a i : LocField w) * z)) y =
        ∑ v ∈ R i, (latticeCoset K w
          ((((a i)⁻¹ : (LocField w)ˣ) : LocField w) * b i + v) (c₂⁻¹ * c)).indicator
          (fun z ↦ localAddCharC K w (b' i * (a i : LocField w) * z)) y := by
      have h := hR i y
      simp only [zero_mul, mul_zero, neg_zero, add_zero, AddChar.map_zero_eq_one, one_mul] at h
      exact h
    simp_rw [hR']
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [cosetFn_eq_prod]
  rw [hfun]
  exact Submodule.sum_mem _ fun p _ ↦ cosetFn_mem_schwartzSpace K w _ _ _

/-- **The Schwartz–Bruhat space is stable under coordinatewise scalings.** -/
theorem scale_mem_schwartzSpace (a : n → (LocField w)ˣ) {φ : (n → LocField w) → ℂ}
    (hφ : φ ∈ schwartzSpace K w n) :
    (fun x : n → LocField w ↦ φ fun i ↦ (a i : LocField w) * x i) ∈ schwartzSpace K w n := by
  have hle : schwartzSpace K w n ≤ (schwartzSpace K w n).comap
      (LinearMap.funLeft ℂ ℂ fun x : n → LocField w ↦ fun i ↦ (a i : LocField w) * x i) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨b, b', c⟩, rfl⟩
    exact scale_cosetFn_mem a b b' c
  exact hle hφ

end ERH.Colmez
