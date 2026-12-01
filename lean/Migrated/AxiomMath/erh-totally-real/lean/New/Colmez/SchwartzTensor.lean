import New.Colmez.ScaleStable
import New.Colmez.WeilRelation

/-!
# Tensor products of Schwartz–Bruhat functions on `K_w^n` and `K_w^{n'}`

For a finite place `w` of a number field `K`:

* `tensorFn φ φ'` is the function `x ↦ φ(x restricted to n) · φ'(x restricted to n')` on
  `K_w^{n ⊕ n'}`;
* `tensorFn_mem`: it is a Schwartz–Bruhat function when `φ` and `φ'` are;
* `fourierPi_tensorFn`: its Fourier transform is the tensor product of the Fourier transforms.

Consumer: the Weil representation of an orthogonal sum `V = V₁ ⊕ V₂` on `φ₁ ⊗ φ₂`
(`New/Colmez/LocalWeilTensor.lean`), which gives the comparison of `r_V` and `r_{V₁}` on standard
functions used in Lemma 6.1 of Yuan–Zhang (identity (6.2.1)).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K) {n n' : Type*} [Fintype n]
  [Fintype n']

/-- The tensor product of a function on `K_w^n` and a function on `K_w^{n'}`. -/
def tensorFn (φ : (n → LocField w) → ℂ) (φ' : (n' → LocField w) → ℂ) :
    (n ⊕ n' → LocField w) → ℂ :=
  fun x ↦ φ (fun i ↦ x (Sum.inl i)) * φ' (fun j ↦ x (Sum.inr j))

omit [Fintype n] [Fintype n'] in
lemma tensorFn_add_left (φ₁ φ₂ : (n → LocField w) → ℂ) (φ' : (n' → LocField w) → ℂ) :
    tensorFn K w (φ₁ + φ₂) φ' = tensorFn K w φ₁ φ' + tensorFn K w φ₂ φ' := by
  funext x
  simp only [tensorFn, Pi.add_apply, add_mul]

omit [Fintype n] [Fintype n'] in
lemma tensorFn_smul_left (c : ℂ) (φ : (n → LocField w) → ℂ) (φ' : (n' → LocField w) → ℂ) :
    tensorFn K w (c • φ) φ' = c • tensorFn K w φ φ' := by
  funext x
  simp only [tensorFn, Pi.smul_apply, smul_eq_mul, mul_assoc]

omit [Fintype n] [Fintype n'] in
lemma tensorFn_add_right (φ : (n → LocField w) → ℂ) (φ₁ φ₂ : (n' → LocField w) → ℂ) :
    tensorFn K w φ (φ₁ + φ₂) = tensorFn K w φ φ₁ + tensorFn K w φ φ₂ := by
  funext x
  simp only [tensorFn, Pi.add_apply, mul_add]

omit [Fintype n] [Fintype n'] in
lemma tensorFn_smul_right (c : ℂ) (φ : (n → LocField w) → ℂ) (φ' : (n' → LocField w) → ℂ) :
    tensorFn K w φ (c • φ') = c • tensorFn K w φ φ' := by
  funext x
  simp only [tensorFn, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype n] [Fintype n'] in
lemma tensorFn_zero_left (φ' : (n' → LocField w) → ℂ) :
    tensorFn K w (0 : (n → LocField w) → ℂ) φ' = 0 := by
  funext x
  simp [tensorFn]

omit [Fintype n] [Fintype n'] in
lemma tensorFn_zero_right (φ : (n → LocField w) → ℂ) :
    tensorFn K w φ (0 : (n' → LocField w) → ℂ) = 0 := by
  funext x
  simp [tensorFn]

/-- The tensor product of two twisted coset functions is a coordinatewise scaling of one twisted
coset function of the lattice `O_w^{n ⊕ n'}`. -/
lemma tensorFn_cosetFn (b₁ b₁' : n → LocField w) (c₁ : (LocField w)ˣ) (b₂ b₂' : n' → LocField w)
    (c₂ : (LocField w)ˣ) :
    tensorFn K w (cosetFn K w b₁ b₁' c₁) (cosetFn K w b₂ b₂' c₂) = fun x ↦
      cosetFn K w
        (Sum.elim (fun i ↦ ((c₁⁻¹ : (LocField w)ˣ) : LocField w) * b₁ i)
          (fun j ↦ ((c₂⁻¹ : (LocField w)ˣ) : LocField w) * b₂ j))
        (Sum.elim (fun i ↦ b₁' i * (c₁ : LocField w)) (fun j ↦ b₂' j * (c₂ : LocField w))) 1
        (fun k ↦ ((Sum.elim (fun _ : n ↦ c₁⁻¹) (fun _ : n' ↦ c₂⁻¹) k : (LocField w)ˣ) :
          LocField w) * x k) := by
  funext x
  rw [tensorFn, cosetFn_eq_prod, cosetFn_eq_prod, cosetFn_eq_prod, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [indicator_latticeCoset_mul]
    simp only [inv_inv, mul_one, Units.mul_inv_cancel_left, Units.mul_inv_cancel_right]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [indicator_latticeCoset_mul]
    simp only [inv_inv, mul_one, Units.mul_inv_cancel_left, Units.mul_inv_cancel_right]

variable {K w} in
/-- **The tensor product of Schwartz–Bruhat functions is Schwartz–Bruhat.** -/
theorem tensorFn_mem {φ : (n → LocField w) → ℂ} {φ' : (n' → LocField w) → ℂ}
    (hφ : φ ∈ schwartzSpace K w n) (hφ' : φ' ∈ schwartzSpace K w n') :
    tensorFn K w φ φ' ∈ schwartzSpace K w (n ⊕ n') := by
  -- first for a generator on the right
  have h1 : ∀ (b₂ b₂' : n' → LocField w) (c₂ : (LocField w)ˣ),
      tensorFn K w φ (cosetFn K w b₂ b₂' c₂) ∈ schwartzSpace K w (n ⊕ n') := by
    intro b₂ b₂' c₂
    refine Submodule.span_induction
      (p := fun φ _ ↦ tensorFn K w φ (cosetFn K w b₂ b₂' c₂) ∈ schwartzSpace K w (n ⊕ n'))
      ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨⟨b₁, b₁', c₁⟩, rfl⟩
      rw [tensorFn_cosetFn]
      exact scale_mem_schwartzSpace K w _ (cosetFn_mem_schwartzSpace K w _ _ 1)
    · rw [tensorFn_zero_left]
      exact zero_mem _
    · intro φ₁ φ₂ _ _ e1 e2
      rw [tensorFn_add_left]
      exact add_mem e1 e2
    · intro c φ₁ _ e1
      rw [tensorFn_smul_left]
      exact Submodule.smul_mem _ c e1
  refine Submodule.span_induction
    (p := fun φ' _ ↦ tensorFn K w φ φ' ∈ schwartzSpace K w (n ⊕ n')) ?_ ?_ ?_ ?_ hφ'
  · rintro _ ⟨⟨b₂, b₂', c₂⟩, rfl⟩
    exact h1 b₂ b₂' c₂
  · rw [tensorFn_zero_right]
    exact zero_mem _
  · intro φ₁ φ₂ _ _ e1 e2
    rw [tensorFn_add_right]
    exact add_mem e1 e2
  · intro c φ₁ _ e1
    rw [tensorFn_smul_right]
    exact Submodule.smul_mem _ c e1

/-- **The Fourier transform of a tensor product.** -/
theorem fourierPi_tensorFn (φ : (n → LocField w) → ℂ) (φ' : (n' → LocField w) → ℂ)
    (x : n ⊕ n' → LocField w) :
    fourierPi K w (tensorFn K w φ φ') x =
      fourierPi K w φ (fun i ↦ x (Sum.inl i)) * fourierPi K w φ' (fun j ↦ x (Sum.inr j)) := by
  have mp := volume_measurePreserving_sumPiEquivProdPi (fun _ : n ⊕ n' ↦ LocField w)
  rw [fourierPi_eq, fourierPi_eq, fourierPi_eq,
    ← integral_prod_mul (μ := (volume : Measure (n → LocField w)))
      (ν := (volume : Measure (n' → LocField w)))
      (fun u : n → LocField w ↦ φ u * localAddCharC K w (∑ i, x (Sum.inl i) * u i))
      (fun u : n' → LocField w ↦ φ' u * localAddCharC K w (∑ j, x (Sum.inr j) * u j)),
    ← Measure.volume_eq_prod,
    ← mp.integral_comp' (fun p : (n → LocField w) × (n' → LocField w) ↦
      φ p.1 * localAddCharC K w (∑ i, x (Sum.inl i) * p.1 i) *
        (φ' p.2 * localAddCharC K w (∑ j, x (Sum.inr j) * p.2 j)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change tensorFn K w φ φ' y * localAddCharC K w (∑ k, x k * y k) =
    φ (fun i ↦ y (Sum.inl i)) * localAddCharC K w (∑ i, x (Sum.inl i) * y (Sum.inl i)) *
      (φ' (fun j ↦ y (Sum.inr j)) * localAddCharC K w (∑ j, x (Sum.inr j) * y (Sum.inr j)))
  rw [Fintype.sum_sum_type, AddChar.map_add_eq_mul, tensorFn]
  ring

end ERH.Colmez
