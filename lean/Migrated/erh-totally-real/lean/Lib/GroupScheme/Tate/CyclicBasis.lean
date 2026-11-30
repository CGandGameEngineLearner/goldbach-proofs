import Lib.GroupScheme.Raynaud.CyclicCotangent
import Lib.GroupScheme.Tate.IdempotentFactor
import Lib.GroupScheme.Tate.LeadingCoefficient
import Mathlib

/-!
# The cyclic cotangent basis in matrix form (node H1.LA2)

Source: the audit of the proof of the H.1 estimates, §3, the paragraph "Raynaud's cotangent
presentation gives … Consequently `ω_s = R[T]/m_s(T)`".

`K` is a field with an ultrametric norm; "integral" means "of norm `≤ 1`". Row vectors are
multiplied by matrices on the right. The data are two commuting integral square matrices `Aε` and
`Aπ` with `Aε ^ q = Aε`, a root of unity `ζ` with `ζ ^ (q - 1) = 1`, and exponents `ex s`,
`s < h`.

## Main definitions and results

* `proj`: the Fourier projector
  `(q - 1)⁻¹ • ∑ k < q - 1, ζ⁻¹ ^ (j * (k + 1)) • Aε ^ (k + 1)` of `Aε` for the exponent `j`.
* Part 1: `proj_mul_Aε`, `Aε_mul_proj`, `norm_proj_apply_le`, `proj_mul_proj_self`,
  `proj_mul_proj_of_ne`, `commute_proj`, `proj_mul_pow_pred`: the projectors are integral
  orthogonal idempotents, eigen-projectors of `Aε`, they commute with everything that commutes
  with `Aε`, and `Aε ^ (q - 1)` acts on them as the identity.
* `blockRows`, `cyclicRows`: the matrices with rows `ξ ᵥ* Aπ ^ i`.
* Part 2: `exists_dual_cyclic_basis`: if the class of `ξ s` generates the `s`-part modulo `Aπ`,
  the `s`-part has rank `d s`, and `Aπ ^ ram` is `p` times an integral matrix on the image of
  `Aε ^ (q - 1)`, then the matrix `Uw` with rows `ξ s ᵥ* Aπ ^ i`, `i < d s`, has an integral
  right inverse `Vw` with `Vw * Uw = Aε ^ (q - 1)`.
* Part 3: `norm_last_row`: if `∏ k, (Aπ - θ k)` kills the `s`-part, where the `θ k`, `k < d s`,
  all have norm `r`, then the last row of the `s`-block of `Uw * Aπ * Vw` has entries of norm
  `≤ r ^ (d s - i)` in the column `(s, i)`, with equality for `i = 0`.
-/

open Matrix Polynomial Tate.NormedLogarithm Tate.IdempotentFactor Tate.LeadingCoefficient

namespace Tate.CyclicBasis

/-! ### Integral matrices -/

section Integral

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- The row `x` of a product of matrices `A * B` is the row `x` of `A` multiplied by `B`. -/
theorem mul_row {K l m n : Type*} [Field K] [Fintype m] (A : Matrix l m K) (B : Matrix m n K)
    (x : l) : (A * B) x = A x ᵥ* B :=
  rfl

/-- A row vector with entries of norm `≤ 1` multiplied by a matrix with entries of norm `≤ 1` has
entries of norm `≤ 1`. -/
theorem norm_vecMul_le_one {m n : Type*} [Fintype m] (v : m → K) (B : Matrix m n K)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) (j : n) : ‖(v ᵥ* B) j‖ ≤ 1 := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ ?_
  rw [norm_mul]
  exact (mul_le_mul (hv i) (hB i j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The product of two matrices with entries of norm `≤ 1` has entries of norm `≤ 1`. -/
theorem norm_mul_apply_le_one {l m n : Type*} [Fintype m] (A : Matrix l m K) (B : Matrix m n K)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) (i : l) (j : n) :
    ‖(A * B) i j‖ ≤ 1 :=
  norm_vecMul_le_one (A i) B (hA i) hB j

/-- The powers of a square matrix with entries of norm `≤ 1` have entries of norm `≤ 1`. -/
theorem norm_pow_apply_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (k : ℕ) (i j : ι) : ‖(A ^ k) i j‖ ≤ 1 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · rw [norm_one]
    · rw [norm_zero]
      exact zero_le_one
  | succ k ih =>
    rw [pow_succ]
    exact norm_mul_apply_le_one _ _ ih hA i j

end Integral

/-! ### Part 1: the Fourier projectors -/

section Projectors

variable {K : Type*} [NormedField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Fourier projector of the matrix `Aε` (with `Aε ^ q = Aε`) for the exponent `j`:
`(q - 1)⁻¹ • ∑ k < q - 1, ζ⁻¹ ^ (j * (k + 1)) • Aε ^ (k + 1)`, where `ζ ^ (q - 1) = 1`. It
projects onto the part on which `Aε` acts as `ζ ^ j`. -/
noncomputable def proj (Aε : Matrix ι ι K) (ζ : K) (q j : ℕ) : Matrix ι ι K :=
  (((q - 1 : ℕ) : K))⁻¹ • ∑ k ∈ Finset.range (q - 1), (ζ⁻¹ ^ (j * (k + 1))) • Aε ^ (k + 1)

/-- A matrix which commutes with `Aε` commutes with the Fourier projectors of `Aε`. -/
theorem commute_proj (Aε : Matrix ι ι K) (ζ : K) (q j : ℕ) (B : Matrix ι ι K)
    (hB : Commute B Aε) : Commute B (proj Aε ζ q j) := by
  unfold proj
  exact (Commute.sum_right _ _ _ fun k _ ↦ (hB.pow_right _).smul_right _).smul_right _

/-- A root of unity is not zero. -/
theorem ne_zero_of_pow_pred_eq_one {ζ : K} {q : ℕ} (hq : 2 ≤ q) (hζ : ζ ^ (q - 1) = 1) :
    ζ ≠ 0 := by
  intro h
  rw [h, zero_pow (by omega)] at hζ
  exact zero_ne_one hζ

/-- The Fourier projector for the exponent `j` is an eigen-projector of `Aε`, on the right:
`proj j * Aε = ζ ^ j • proj j`. -/
theorem proj_mul_Aε (Aε : Matrix ι ι K) (ζ : K) (q : ℕ) (hq : 2 ≤ q) (hAε : Aε ^ q = Aε)
    (hζ : ζ ^ (q - 1) = 1) (j : ℕ) : proj Aε ζ q j * Aε = ζ ^ j • proj Aε ζ q j := by
  have hζ0 : ζ ≠ 0 := ne_zero_of_pow_pred_eq_one hq hζ
  obtain ⟨N, rfl⟩ : ∃ N, q = N + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hζ
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Matrix ι ι K, ∀ k, f k = ζ⁻¹ ^ (j * k) • Aε ^ (k + 1) :=
    ⟨_, fun _ ↦ rfl⟩
  have h1 : ∀ k, (ζ⁻¹ ^ (j * (k + 1)) • Aε ^ (k + 1)) * Aε = f (k + 1) := fun k ↦ by
    rw [hf, Matrix.smul_mul, ← pow_succ]
  have h2 : ∀ k, ζ ^ j • ζ⁻¹ ^ (j * (k + 1)) • Aε ^ (k + 1) = f k := fun k ↦ by
    rw [hf, smul_smul, show j * (k + 1) = j * k + j by ring, pow_add, mul_left_comm, ← mul_pow,
      mul_inv_cancel₀ hζ0, one_pow, mul_one]
  have key : (∑ k ∈ Finset.range N, ζ⁻¹ ^ (j * (k + 1)) • Aε ^ (k + 1)) * Aε =
      ζ ^ j • ∑ k ∈ Finset.range N, ζ⁻¹ ^ (j * (k + 1)) • Aε ^ (k + 1) := by
    rw [Finset.sum_mul, Finset.smul_sum, Finset.sum_congr rfl fun k _ ↦ h1 k,
      Finset.sum_congr rfl fun k _ ↦ h2 k]
    have h3 := Finset.sum_range_succ f N
    have h4 := Finset.sum_range_succ' f N
    have hN : f N = f 0 := by
      rw [hf, hf, mul_comm, pow_mul, inv_pow, hζ, inv_one, one_pow, one_smul, hAε, mul_zero,
        pow_zero, one_smul, zero_add, pow_one]
    rw [h3, hN] at h4
    exact (add_right_cancel h4).symm
  unfold proj
  rw [Nat.add_sub_cancel, Matrix.smul_mul, key, smul_comm]

/-- The Fourier projector for the exponent `j` is an eigen-projector of `Aε`, on the left:
`Aε * proj j = ζ ^ j • proj j`. -/
theorem Aε_mul_proj (Aε : Matrix ι ι K) (ζ : K) (q : ℕ) (hq : 2 ≤ q) (hAε : Aε ^ q = Aε)
    (hζ : ζ ^ (q - 1) = 1) (j : ℕ) : Aε * proj Aε ζ q j = ζ ^ j • proj Aε ζ q j :=
  (commute_proj Aε ζ q j Aε (Commute.refl Aε)).eq.trans (proj_mul_Aε Aε ζ q hq hAε hζ j)

/-- The power `Aε ^ k` acts on the Fourier projector for the exponent `j` as `(ζ ^ j) ^ k`. -/
theorem proj_mul_pow (Aε : Matrix ι ι K) (ζ : K) (q : ℕ) (hq : 2 ≤ q) (hAε : Aε ^ q = Aε)
    (hζ : ζ ^ (q - 1) = 1) (j k : ℕ) :
    proj Aε ζ q j * Aε ^ k = (ζ ^ j) ^ k • proj Aε ζ q j := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, one_smul]
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, proj_mul_Aε Aε ζ q hq hAε hζ,
      smul_smul, pow_succ]

/-- The power `Aε ^ (q - 1)` acts on the Fourier projectors as the identity. -/
theorem proj_mul_pow_pred (Aε : Matrix ι ι K) (ζ : K) (q : ℕ) (hq : 2 ≤ q) (hAε : Aε ^ q = Aε)
    (hζ : ζ ^ (q - 1) = 1) (j : ℕ) : proj Aε ζ q j * Aε ^ (q - 1) = proj Aε ζ q j := by
  rw [proj_mul_pow Aε ζ q hq hAε hζ, ← pow_mul, mul_comm, pow_mul, hζ, one_pow, one_smul]

/-- The product of two Fourier projectors is a multiple of the first one. -/
theorem proj_mul_proj (Aε : Matrix ι ι K) (ζ : K) (q : ℕ) (hq : 2 ≤ q) (hAε : Aε ^ q = Aε)
    (hζ : ζ ^ (q - 1) = 1) (j j' : ℕ) :
    proj Aε ζ q j * proj Aε ζ q j' =
      ((((q - 1 : ℕ) : K))⁻¹ *
        ∑ k ∈ Finset.range (q - 1), ζ⁻¹ ^ (j' * (k + 1)) * (ζ ^ j) ^ (k + 1)) •
        proj Aε ζ q j := by
  have h : proj Aε ζ q j' = (((q - 1 : ℕ) : K))⁻¹ •
      ∑ k ∈ Finset.range (q - 1), (ζ⁻¹ ^ (j' * (k + 1))) • Aε ^ (k + 1) := rfl
  rw [h, Matrix.mul_smul, Finset.mul_sum, mul_smul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, proj_mul_pow Aε ζ q hq hAε hζ, smul_smul]

/-- The Fourier projectors are idempotent. -/
theorem proj_mul_proj_self (Aε : Matrix ι ι K) (ζ : K) (q : ℕ) (hq : 2 ≤ q) (hAε : Aε ^ q = Aε)
    (hζ : ζ ^ (q - 1) = 1) (hq1 : ((q - 1 : ℕ) : K) ≠ 0) (j : ℕ) :
    proj Aε ζ q j * proj Aε ζ q j = proj Aε ζ q j := by
  have hζ0 : ζ ≠ 0 := ne_zero_of_pow_pred_eq_one hq hζ
  have hterm : ∀ k ∈ Finset.range (q - 1), ζ⁻¹ ^ (j * (k + 1)) * (ζ ^ j) ^ (k + 1) = 1 := by
    intro k _
    rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hζ0, one_pow]
  rw [proj_mul_proj Aε ζ q hq hAε hζ, Finset.sum_congr rfl hterm, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hq1, one_smul]

/-- The Fourier projectors for exponents `j`, `j'` with `ζ ^ j ≠ ζ ^ j'` are orthogonal. -/
theorem proj_mul_proj_of_ne (Aε : Matrix ι ι K) (ζ : K) (q : ℕ) (hq : 2 ≤ q) (hAε : Aε ^ q = Aε)
    (hζ : ζ ^ (q - 1) = 1) (j j' : ℕ) (hne : ζ ^ j ≠ ζ ^ j') :
    proj Aε ζ q j * proj Aε ζ q j' = 0 := by
  have h1 : ζ ^ j • (proj Aε ζ q j * proj Aε ζ q j') =
      ζ ^ j' • (proj Aε ζ q j * proj Aε ζ q j') := by
    rw [← Matrix.smul_mul, ← proj_mul_Aε Aε ζ q hq hAε hζ j, Matrix.mul_assoc,
      Aε_mul_proj Aε ζ q hq hAε hζ j', Matrix.mul_smul]
  have h2 : (ζ ^ j - ζ ^ j') • (proj Aε ζ q j * proj Aε ζ q j') = 0 := by
    rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)

/-- The Fourier projectors of a matrix with entries of norm `≤ 1` have entries of norm `≤ 1`,
when `q - 1` has norm `1`. -/
theorem norm_proj_apply_le [IsUltrametricDist K] (Aε : Matrix ι ι K)
    (hint : ∀ i j, ‖Aε i j‖ ≤ 1) (ζ : K) (q : ℕ) (hq : 2 ≤ q) (hζ : ζ ^ (q - 1) = 1)
    (hq1 : ‖((q - 1 : ℕ) : K)‖ = 1) (j : ℕ) (i i' : ι) : ‖proj Aε ζ q j i i'‖ ≤ 1 := by
  have hnorm : ‖ζ‖ = 1 := by
    have h : ‖ζ‖ ^ (q - 1) = 1 := by rw [← norm_pow, hζ, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by omega)).mp h
  simp only [proj, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [norm_mul, norm_inv, hq1, inv_one, one_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ ↦ ?_
  rw [norm_mul, norm_pow, norm_inv, hnorm, inv_one, one_pow, one_mul]
  exact norm_pow_apply_le_one Aε hint _ i i'

end Projectors

/-! ### The cyclic module over the unit ball, in norm form -/

/-- In the setting of `Raynaud.CyclicCotangent` (a finite free module `ω` of rank `n` over a
local ring, an endomorphism `T` with `T ^ e ω ⊆ p ω`, an element `ξ` whose class generates
`ω / T ω`), every element of `ω` is a combination of `ξ, Tξ, …, T ^ (n - 1) ξ`. -/
theorem exists_sum_pow_eq {R ω : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup ω]
    [Module R ω] [Module.Finite R ω] [Module.Free R ω] (T : ω →ₗ[R] ω) (p e : ℕ)
    (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (hTe : ∀ y : ω, ∃ z : ω, (T ^ e) y = (p : R) • z) (ξ : ω)
    (hξ : ∀ y : ω, ∃ c : R, y - c • ξ ∈ LinearMap.range T) (n : ℕ)
    (hn : Module.finrank R ω = n) (y : ω) :
    ∃ c : Fin n → R, ∑ i, c i • (T ^ (i : ℕ)) ξ = y := by
  subst hn
  refine (Submodule.mem_span_range_iff_exists_fun R).mp ?_
  rw [Raynaud.CyclicCotangent.span_range_fin_pow_eq_top T p e hp hTe ξ hξ]
  exact Submodule.mem_top

section Cyclic

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- The cyclic basis, in norm form. Let `M` be a square matrix of size `n` with entries of norm
`≤ 1` such that `M ^ e` is `p` times a matrix with entries of norm `≤ 1`, where `‖p‖ < 1`, and
let `a` be a row vector with entries of norm `≤ 1` such that every row vector `y` with entries of
norm `≤ 1` is `c • a + w ᵥ* M` with `c` and `w` of norm `≤ 1`. Then every row vector with entries
of norm `≤ 1` is a combination, with coefficients of norm `≤ 1`, of the rows `a ᵥ* M ^ i`,
`i < n`. -/
theorem exists_integral_coeff {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) (a : Fin n → K) (ha : ∀ j, ‖a j‖ ≤ 1) (p : ℕ)
    (hp : ‖(p : K)‖ < 1) (e : ℕ)
    (hMe : ∃ B : Matrix (Fin n) (Fin n) K, (∀ i j, ‖B i j‖ ≤ 1) ∧ M ^ e = (p : K) • B)
    (hgen : ∀ y : Fin n → K, (∀ j, ‖y j‖ ≤ 1) → ∃ c : K, ‖c‖ ≤ 1 ∧
      ∃ w : Fin n → K, (∀ j, ‖w j‖ ≤ 1) ∧ y = c • a + w ᵥ* M)
    (y : Fin n → K) (hy : ∀ j, ‖y j‖ ≤ 1) :
    ∃ c : Fin n → K, (∀ i, ‖c i‖ ≤ 1) ∧ ∑ i, c i • (a ᵥ* M ^ (i : ℕ)) = y := by
  have : IsLocalRing (unitBall K) := isLocalRing_unitBall K
  obtain ⟨T, hTdef⟩ : ∃ T : (Fin n → unitBall K) →ₗ[unitBall K] (Fin n → unitBall K),
      ∀ v, T v = v ᵥ* liftMatrix M :=
    ⟨{ toFun := fun v ↦ v ᵥ* liftMatrix M
       map_add' := fun x y ↦ Matrix.add_vecMul _ x y
       map_smul' := fun c x ↦ Matrix.smul_vecMul c x _ }, fun _ ↦ rfl⟩
  have hT : ∀ v : Fin n → unitBall K,
      (unitBall K).subtype ∘ T v = ((unitBall K).subtype ∘ v) ᵥ* M := by
    intro v
    funext j
    have h := RingHom.map_vecMul (unitBall K).subtype (liftMatrix M) v j
    rw [map_liftMatrix hM] at h
    rw [hTdef]
    exact h
  have hTpow : ∀ (k : ℕ) (v : Fin n → unitBall K),
      (unitBall K).subtype ∘ (T ^ k) v = ((unitBall K).subtype ∘ v) ᵥ* M ^ k := by
    intro k
    induction k with
    | zero =>
      intro v
      rw [pow_zero, pow_zero, Matrix.vecMul_one]
      rfl
    | succ k ih =>
      intro v
      rw [pow_succ M, ← Matrix.vecMul_vecMul, ← ih, ← hT, pow_succ']
      rfl
  have hinj : ∀ u v : Fin n → unitBall K,
      (unitBall K).subtype ∘ u = (unitBall K).subtype ∘ v → u = v :=
    fun u v h ↦ funext fun j ↦ Subtype.ext (congrFun h j)
  have hp' : (p : unitBall K) ∈ IsLocalRing.maximalIdeal (unitBall K) := by
    have h := mem_jacobson_of_norm_lt_one (x := (p : unitBall K)) (by simpa using hp)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h
  have hTe : ∀ v : Fin n → unitBall K, ∃ z : Fin n → unitBall K,
      (T ^ e) v = (p : unitBall K) • z := by
    obtain ⟨B, hB, hMB⟩ := hMe
    intro v
    refine ⟨fun j ↦ ⟨(((unitBall K).subtype ∘ v) ᵥ* B) j,
      norm_vecMul_le_one _ _ (fun j ↦ (v j).2) hB j⟩, hinj _ _ ?_⟩
    rw [hTpow, hMB, Matrix.vecMul_smul]
    funext j
    simp
  have hξ : ∀ v : Fin n → unitBall K, ∃ c : unitBall K,
      v - c • (fun j ↦ (⟨a j, ha j⟩ : unitBall K)) ∈ LinearMap.range T := by
    intro v
    obtain ⟨c, hc, w, hw, hvw⟩ := hgen ((unitBall K).subtype ∘ v) (fun j ↦ (v j).2)
    refine ⟨⟨c, hc⟩, ⟨fun j ↦ ⟨w j, hw j⟩, hinj _ _ ?_⟩⟩
    rw [hT]
    have h2 : (unitBall K).subtype ∘ (v - (⟨c, hc⟩ : unitBall K) •
        (fun j ↦ (⟨a j, ha j⟩ : unitBall K))) = (unitBall K).subtype ∘ v - c • a := by
      funext j
      rfl
    rw [h2, hvw, add_sub_cancel_left]
    rfl
  obtain ⟨c, hc⟩ := exists_sum_pow_eq T p e hp' hTe _ hξ n (Module.finrank_fin_fun _)
    (fun j ↦ (⟨y j, hy j⟩ : unitBall K))
  refine ⟨fun i ↦ (c i : K), fun i ↦ (c i).2, ?_⟩
  funext j
  have hj := congrArg (fun v : Fin n → unitBall K ↦ (unitBall K).subtype (v j)) hc
  have h3 : ∀ i : Fin n, (unitBall K).subtype
      ((T ^ (i : ℕ)) (fun j ↦ (⟨a j, ha j⟩ : unitBall K)) j) = (a ᵥ* M ^ (i : ℕ)) j :=
    fun i ↦ congrFun (hTpow i _) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, h3] at hj
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact hj

end Cyclic

/-! ### Part 2: the dual cyclic basis -/

section Dual

variable {K : Type*} [NormedField K] {ι : Type*} [Fintype ι]

/-- The matrix with the `n` rows `ξ ᵥ* Aπ ^ i`, `i < n`. -/
def blockRows [DecidableEq ι] (Aπ : Matrix ι ι K) (ξ : ι → K) (n : ℕ) : Matrix (Fin n) ι K :=
  Matrix.of fun i ↦ ξ ᵥ* Aπ ^ (i : ℕ)

/-- The matrix `Uw` with the rows `ξ s ᵥ* Aπ ^ i`, `s < h`, `i < d s`: the cyclic cotangent
basis of audit §3, the paragraph "Raynaud's cotangent presentation gives". -/
def cyclicRows [DecidableEq ι] (Aπ : Matrix ι ι K) (h : ℕ) (d : ℕ → ℕ) (ξ : Fin h → ι → K) :
    Matrix (Coord h d) ι K :=
  Matrix.of fun x ↦ ξ x.1 ᵥ* Aπ ^ (x.2 : ℕ)

variable [IsUltrametricDist K] [DecidableEq ι]

/-- One block of the dual cyclic basis. Let `F` be an integral idempotent matrix of trace `n`
which commutes with the integral matrix `Aπ`, such that `Aπ ^ ram * F` is `p` times an integral
matrix, where `‖p‖ < 1`. Let `ξ` be an integral row vector in the image of `F` whose class
generates the integral row vectors in the image of `F` modulo `Aπ`. Then the matrix with rows
`ξ ᵥ* Aπ ^ i`, `i < n`, has an integral right inverse `W`, and `W` times this matrix is `F`. -/
theorem exists_block_inverse [CharZero K] (F Aπ : Matrix ι ι K) (hF : ∀ i j, ‖F i j‖ ≤ 1)
    (hAπ : ∀ i j, ‖Aπ i j‖ ≤ 1) (hFF : F * F = F) (hcomm : Aπ * F = F * Aπ) (n : ℕ)
    (htr : Matrix.trace F = (n : K)) (p : ℕ) (hp : ‖(p : K)‖ < 1) (ram : ℕ)
    (hnil : ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧ Aπ ^ ram * F = (p : K) • B)
    (ξ : ι → K) (hξ : ∀ z, ‖ξ z‖ ≤ 1) (hξF : ξ ᵥ* F = ξ)
    (hgen : ∀ ℓ : ι → K, (∀ z, ‖ℓ z‖ ≤ 1) → ℓ ᵥ* F = ℓ → ∃ c : K, ‖c‖ ≤ 1 ∧
      ∃ ℓ' : ι → K, (∀ z, ‖ℓ' z‖ ≤ 1) ∧ ℓ' ᵥ* F = ℓ' ∧ ℓ = c • ξ + ℓ' ᵥ* Aπ) :
    ∃ W : Matrix ι (Fin n) K, (∀ i j, ‖W i j‖ ≤ 1) ∧ blockRows Aπ ξ n * W = 1 ∧
      W * blockRows Aπ ξ n = F := by
  obtain ⟨r, U, V, hU, hV, hUV, hVU⟩ := exists_integral_factor F hF hFF
  obtain rfl : n = r := by
    have h : (n : K) = (r : K) := by
      rw [← htr, ← hVU, Matrix.trace_mul_comm, hUV, Matrix.trace_one, Fintype.card_fin]
    exact_mod_cast h
  have hUF : U * F = U := by rw [← hVU, ← Matrix.mul_assoc, hUV, Matrix.one_mul]
  have hFV : F * V = V := by rw [← hVU, Matrix.mul_assoc, hUV, Matrix.mul_one]
  have hcommk : ∀ k : ℕ, Aπ ^ k * F = F * Aπ ^ k := fun k ↦
    (Commute.pow_left (show Commute Aπ F from hcomm) k).eq
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (Fin n) (Fin n) K, M = U * Aπ * V := ⟨_, rfl⟩
  have hMpow : ∀ k : ℕ, M ^ k = U * Aπ ^ k * V := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hUV]
    | succ k ih =>
      calc M ^ (k + 1) = M ^ k * M := pow_succ M k
        _ = U * Aπ ^ k * V * (U * Aπ * V) := by rw [ih, hMdef]
        _ = U * (Aπ ^ k * (V * U)) * Aπ * V := by simp only [Matrix.mul_assoc]
        _ = U * (F * Aπ ^ k) * Aπ * V := by rw [hVU, hcommk]
        _ = U * F * Aπ ^ k * Aπ * V := by simp only [Matrix.mul_assoc]
        _ = U * Aπ ^ (k + 1) * V := by
          rw [hUF, pow_succ]
          simp only [Matrix.mul_assoc]
  have hMint : ∀ i j, ‖M i j‖ ≤ 1 := by
    rw [hMdef]
    exact norm_mul_apply_le_one _ _ (norm_mul_apply_le_one _ _ hU hAπ) hV
  have ha : ∀ j, ‖(ξ ᵥ* V) j‖ ≤ 1 := norm_vecMul_le_one ξ V hξ hV
  have hMe : ∃ B : Matrix (Fin n) (Fin n) K, (∀ i j, ‖B i j‖ ≤ 1) ∧ M ^ ram = (p : K) • B := by
    obtain ⟨B, hB, hBeq⟩ := hnil
    refine ⟨U * B * V, norm_mul_apply_le_one _ _ (norm_mul_apply_le_one _ _ hU hB) hV, ?_⟩
    calc M ^ ram = U * Aπ ^ ram * V := hMpow ram
      _ = U * (Aπ ^ ram * F) * V := by simp only [Matrix.mul_assoc, hFV]
      _ = (p : K) • (U * B * V) := by rw [hBeq, Matrix.mul_smul, Matrix.smul_mul]
  have hgen' : ∀ y : Fin n → K, (∀ j, ‖y j‖ ≤ 1) → ∃ c : K, ‖c‖ ≤ 1 ∧
      ∃ w : Fin n → K, (∀ j, ‖w j‖ ≤ 1) ∧ y = c • (ξ ᵥ* V) + w ᵥ* M := by
    intro y hy
    have hℓ : (y ᵥ* U) ᵥ* F = y ᵥ* U := by rw [Matrix.vecMul_vecMul, hUF]
    obtain ⟨c, hc, ℓ', hℓ', hℓ'F, heq⟩ := hgen (y ᵥ* U) (norm_vecMul_le_one y U hy hU) hℓ
    refine ⟨c, hc, ℓ' ᵥ* V, norm_vecMul_le_one ℓ' V hℓ' hV, ?_⟩
    calc y = (y ᵥ* U) ᵥ* V := by rw [Matrix.vecMul_vecMul, hUV, Matrix.vecMul_one]
      _ = (c • ξ + ℓ' ᵥ* Aπ) ᵥ* V := by rw [heq]
      _ = c • (ξ ᵥ* V) + (ℓ' ᵥ* F) ᵥ* (Aπ * V) := by
        rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.vecMul_vecMul, hℓ'F]
      _ = c • (ξ ᵥ* V) + (ℓ' ᵥ* V) ᵥ* M := by
        rw [hMdef, ← hVU]
        simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc]
  have hcoef : ∀ j : Fin n, ∃ c : Fin n → K, (∀ i, ‖c i‖ ≤ 1) ∧
      ∑ i, c i • ((ξ ᵥ* V) ᵥ* M ^ (i : ℕ)) = Pi.single j 1 := by
    intro j
    refine exists_integral_coeff M hMint _ ha p hp ram hMe hgen' _ fun k ↦ ?_
    rw [Pi.single_apply]
    split_ifs
    · rw [norm_one]
    · rw [norm_zero]
      exact zero_le_one
  choose D hD hDeq using hcoef
  obtain ⟨C, hCdef⟩ : ∃ C : Matrix (Fin n) (Fin n) K,
      ∀ i, C i = (ξ ᵥ* V) ᵥ* M ^ (i : ℕ) := ⟨fun i ↦ (ξ ᵥ* V) ᵥ* M ^ (i : ℕ), fun _ ↦ rfl⟩
  have hDC : (Matrix.of D : Matrix (Fin n) (Fin n) K) * C = 1 := by
    ext j k
    have h := congrFun (hDeq j) k
    simp only [← hCdef] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  have hCD : C * (Matrix.of D : Matrix (Fin n) (Fin n) K) = 1 := mul_eq_one_comm.mp hDC
  have hrow : ∀ i : Fin n, ξ ᵥ* Aπ ^ (i : ℕ) = C i ᵥ* U := by
    intro i
    have h : V * (U * Aπ ^ (i : ℕ) * V * U) = F * Aπ ^ (i : ℕ) := by
      calc V * (U * Aπ ^ (i : ℕ) * V * U) = V * U * Aπ ^ (i : ℕ) * (V * U) := by
            simp only [Matrix.mul_assoc]
        _ = F * (Aπ ^ (i : ℕ) * F) := by rw [hVU, Matrix.mul_assoc]
        _ = F * Aπ ^ (i : ℕ) := by rw [hcommk, ← Matrix.mul_assoc, hFF]
    rw [hCdef, hMpow, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, h, ← Matrix.vecMul_vecMul,
      hξF]
  have hrows : blockRows Aπ ξ n = C * U := by
    ext i z
    exact congrFun (hrow i) z
  refine ⟨V * Matrix.of D, norm_mul_apply_le_one _ _ hV fun i j ↦ hD i j, ?_, ?_⟩
  · rw [hrows, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUV, Matrix.one_mul, hCD]
  · rw [hrows, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of D), hDC, Matrix.one_mul, hVU]

/-- The dual cyclic basis (node H1.LA2; audit §3, the paragraph "Raynaud's cotangent presentation
gives … Consequently `ω_s = R[T]/m_s(T)`"). Let `Aε`, `Aπ` be commuting integral matrices with
`Aε ^ q = Aε`, let `F s` be the Fourier projectors of `Aε` for exponents `ex s` with distinct
`ζ ^ ex s`, with sum `Aε ^ (q - 1)` and traces `d s`, and let `ξ s = grad s ᵥ* F s`. If the class
of `ξ s` generates the integral row vectors of the `s`-part modulo `Aπ`, and `Aπ ^ ram` is `p`
times an integral matrix on the image of `Aε ^ (q - 1)`, where `‖p‖ < 1`, then the matrix `Uw`
with rows `ξ s ᵥ* Aπ ^ i`, `i < d s`, has an integral right inverse `Vw`, and
`Vw * Uw = Aε ^ (q - 1)`. -/
theorem exists_dual_cyclic_basis [CharZero K] (Aε Aπ : Matrix ι ι K)
    (hAε : ∀ i j, ‖Aε i j‖ ≤ 1) (hAπ : ∀ i j, ‖Aπ i j‖ ≤ 1) (hcomm : Aε * Aπ = Aπ * Aε)
    (q : ℕ) (hq : 2 ≤ q) (hAεq : Aε ^ q = Aε) (ζ : K) (hζ : ζ ^ (q - 1) = 1)
    (hq1 : ‖((q - 1 : ℕ) : K)‖ = 1) (h : ℕ) (ex : Fin h → ℕ)
    (hdist : ∀ s s', s ≠ s' → ζ ^ ex s ≠ ζ ^ ex s') (p : ℕ) (hp : ‖(p : K)‖ < 1) (ram : ℕ)
    (d : ℕ → ℕ) (grad : Fin h → ι → K) (hgrad : ∀ s z, ‖grad s z‖ ≤ 1)
    (hsum : ∑ s, proj Aε ζ q (ex s) = Aε ^ (q - 1))
    (htr : ∀ s, Matrix.trace (proj Aε ζ q (ex s)) = (d s : K))
    (hgen : ∀ (s : Fin h) (ℓ : ι → K), (∀ z, ‖ℓ z‖ ≤ 1) → ℓ ᵥ* proj Aε ζ q (ex s) = ℓ →
      ∃ c : K, ‖c‖ ≤ 1 ∧ ∃ ℓ' : ι → K, (∀ z, ‖ℓ' z‖ ≤ 1) ∧ ℓ' ᵥ* proj Aε ζ q (ex s) = ℓ' ∧
        ℓ = c • (grad s ᵥ* proj Aε ζ q (ex s)) + ℓ' ᵥ* Aπ)
    (hnil : ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧
      Aπ ^ ram * Aε ^ (q - 1) = (p : K) • B) :
    ∃ Vw : Matrix ι (Coord h d) K, (∀ i j, ‖Vw i j‖ ≤ 1) ∧
      cyclicRows Aπ h d (fun s ↦ grad s ᵥ* proj Aε ζ q (ex s)) * Vw = 1 ∧
      Vw * cyclicRows Aπ h d (fun s ↦ grad s ᵥ* proj Aε ζ q (ex s)) = Aε ^ (q - 1) := by
  have hq1' : ((q - 1 : ℕ) : K) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hq1
    exact zero_ne_one hq1
  have hFint : ∀ (s : Fin h) (i j : ι), ‖proj Aε ζ q (ex s) i j‖ ≤ 1 := fun s ↦
    norm_proj_apply_le Aε hAε ζ q hq hζ hq1 (ex s)
  have hFF : ∀ s : Fin h, proj Aε ζ q (ex s) * proj Aε ζ q (ex s) = proj Aε ζ q (ex s) :=
    fun s ↦ proj_mul_proj_self Aε ζ q hq hAεq hζ hq1' (ex s)
  have hFcomm : ∀ s : Fin h, Aπ * proj Aε ζ q (ex s) = proj Aε ζ q (ex s) * Aπ := fun s ↦
    (commute_proj Aε ζ q (ex s) Aπ (show Commute Aπ Aε from hcomm.symm)).eq
  have hpowF : ∀ s : Fin h, Aε ^ (q - 1) * proj Aε ζ q (ex s) = proj Aε ζ q (ex s) := fun s ↦
    (commute_proj Aε ζ q (ex s) (Aε ^ (q - 1)) (Commute.pow_left (Commute.refl Aε) _)).eq.trans
      (proj_mul_pow_pred Aε ζ q hq hAεq hζ (ex s))
  have hblock : ∀ s : Fin h, ∃ W : Matrix ι (Fin (d s)) K, (∀ i j, ‖W i j‖ ≤ 1) ∧
      blockRows Aπ (grad s ᵥ* proj Aε ζ q (ex s)) (d s) * W = 1 ∧
      W * blockRows Aπ (grad s ᵥ* proj Aε ζ q (ex s)) (d s) = proj Aε ζ q (ex s) := by
    intro s
    refine exists_block_inverse (proj Aε ζ q (ex s)) Aπ (hFint s) hAπ (hFF s) (hFcomm s) (d s)
      (htr s) p hp ram ?_ (grad s ᵥ* proj Aε ζ q (ex s))
      (norm_vecMul_le_one _ _ (hgrad s) (hFint s)) ?_ (hgen s)
    · obtain ⟨B, hB, hBeq⟩ := hnil
      refine ⟨B * proj Aε ζ q (ex s), norm_mul_apply_le_one _ _ hB (hFint s), ?_⟩
      rw [← Matrix.smul_mul, ← hBeq, Matrix.mul_assoc, hpowF s]
    · rw [Matrix.vecMul_vecMul, hFF s]
  choose W hWint hUW hWU using hblock
  have hcross : ∀ s s' : Fin h, s ≠ s' →
      blockRows Aπ (grad s ᵥ* proj Aε ζ q (ex s)) (d s) * W s' = 0 := by
    intro s s' hs
    obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin (d s)) ι K,
        A = blockRows Aπ (grad s ᵥ* proj Aε ζ q (ex s)) (d s) := ⟨_, rfl⟩
    obtain ⟨A', hA'⟩ : ∃ A' : Matrix (Fin (d s')) ι K,
        A' = blockRows Aπ (grad s' ᵥ* proj Aε ζ q (ex s')) (d s') := ⟨_, rfl⟩
    have h1 : A * W s = 1 := by rw [hA, hUW s]
    have h2 : A' * W s' = 1 := by rw [hA', hUW s']
    have h3 : W s * A = proj Aε ζ q (ex s) := by rw [hA, hWU s]
    have h4 : W s' * A' = proj Aε ζ q (ex s') := by rw [hA', hWU s']
    rw [← hA]
    calc A * W s' = A * W s * A * (W s' * (A' * W s')) := by
          rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
      _ = A * (W s * A * (W s' * A')) * W s' := by simp only [Matrix.mul_assoc]
      _ = 0 := by
        rw [h3, h4, proj_mul_proj_of_ne Aε ζ q hq hAεq hζ _ _ (hdist s s' hs), Matrix.mul_zero,
          Matrix.zero_mul]
  refine ⟨Matrix.of fun z (x : Coord h d) ↦ W x.1 z x.2, fun z x ↦ hWint x.1 z x.2, ?_, ?_⟩
  · ext ⟨s, i⟩ ⟨s', j⟩
    have hentry : (cyclicRows Aπ h d (fun s ↦ grad s ᵥ* proj Aε ζ q (ex s)) *
        (Matrix.of fun z (x : Coord h d) ↦ W x.1 z x.2)) ⟨s, i⟩ ⟨s', j⟩ =
        (blockRows Aπ (grad s ᵥ* proj Aε ζ q (ex s)) (d s) * W s') i j := rfl
    rw [hentry]
    by_cases hs : s = s'
    · subst hs
      rw [hUW s]
      simp [Matrix.one_apply]
    · rw [hcross s s' hs]
      simp [hs]
  · ext z z'
    rw [Matrix.mul_apply, Fintype.sum_sigma, ← hsum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs := congrFun (congrFun (hWU s) z) z'
    rw [← hs, Matrix.mul_apply]
    rfl

end Dual

/-! ### Part 3: the last rows -/

section LastRow

variable {K : Type*} [NormedField K]

/-- The coefficient of `X ^ j` in a product of `n` factors `X - θ k` with `‖θ k‖ = r` has norm
`≤ r ^ (n - j)`. -/
theorem norm_coeff_prod_X_sub_C_le [IsUltrametricDist K] {α : Type*} (θ : α → K) (r : ℝ)
    (hθ : ∀ k, ‖θ k‖ = r) (S : Finset α) (j : ℕ) :
    ‖(∏ k ∈ S, (X - C (θ k))).coeff j‖ ≤ r ^ (S.card - j) := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, Nat.zero_sub, pow_zero, coeff_one]
    split_ifs
    · rw [norm_one]
    · rw [norm_zero]
      exact zero_le_one
  | insert a S ha ih =>
    have hr : 0 ≤ r := by
      rw [← hθ a]
      exact norm_nonneg _
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    obtain ⟨P, hP⟩ : ∃ P : K[X], P = ∏ k ∈ S, (X - C (θ k)) := ⟨_, rfl⟩
    have hdeg : ∀ m, S.card < m → P.coeff m = 0 := by
      intro m hm
      refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hm)
      rw [hP]
      exact (natDegree_prod_le S _).trans (by simp)
    rw [← hP] at ih ⊢
    cases j with
    | zero =>
      have h0 := ih 0
      rw [Nat.sub_zero] at h0
      rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg,
        hθ, Nat.sub_zero, pow_succ']
      exact mul_le_mul_of_nonneg_left h0 hr
    | succ j =>
      rw [coeff_X_sub_C_mul, Nat.add_sub_add_right]
      have hadd : ‖P.coeff j - θ a * P.coeff (j + 1)‖ ≤
          max ‖P.coeff j‖ ‖θ a * P.coeff (j + 1)‖ := by
        have h := IsUltrametricDist.norm_add_le_max (P.coeff j) (-(θ a * P.coeff (j + 1)))
        rwa [← sub_eq_add_neg, norm_neg] at h
      refine hadd.trans (max_le (ih j) ?_)
      rw [norm_mul, hθ]
      rcases Nat.lt_or_ge j S.card with hj | hj
      · have hsub : S.card - j = S.card - (j + 1) + 1 := by omega
        rw [hsub, pow_succ']
        exact mul_le_mul_of_nonneg_left (ih (j + 1)) hr
      · rw [hdeg (j + 1) (by omega), norm_zero, mul_zero]
        exact pow_nonneg hr _

/-- The constant coefficient of a product of `n` factors `X - θ k` with `‖θ k‖ = r` has norm
`r ^ n`. -/
theorem norm_coeff_zero_prod_X_sub_C {α : Type*} (θ : α → K) (r : ℝ) (hθ : ∀ k, ‖θ k‖ = r)
    (S : Finset α) : ‖(∏ k ∈ S, (X - C (θ k))).coeff 0‖ = r ^ S.card := by
  rw [coeff_zero_eq_eval_zero, eval_prod, norm_prod]
  simp [hθ]

variable [IsUltrametricDist K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The last rows (node H1.LA2; audit §3). Let `Vw` be a right inverse of the matrix `Uw` with
rows `ξ s ᵥ* Aπ ^ i`, `i < d s`, where `ξ s = grad s ᵥ* F s` and `F s` is the Fourier projector
of `Aε` for the exponent `ex s`, and `Aπ` commutes with `Aε`. Suppose that
`∏ k, (X - θ k)`, evaluated at `Aπ`, kills `F s`, where the `θ k`, `k < d s`, all have norm `r`.
Then the entry of `Uw * Aπ * Vw` in the last row `(s, d s - 1)` of the block `s` and the column
`(s, i)` has norm `≤ r ^ (d s - i)`, with equality for `i = 0`. -/
theorem norm_last_row (Aε Aπ : Matrix ι ι K) (hcomm : Aε * Aπ = Aπ * Aε) (ζ : K) (q h : ℕ)
    (ex : Fin h → ℕ) (d : ℕ → ℕ) (grad : Fin h → ι → K) (Vw : Matrix ι (Coord h d) K)
    (hVw : cyclicRows Aπ h d (fun s ↦ grad s ᵥ* proj Aε ζ q (ex s)) * Vw = 1) (s : Fin h)
    (r : ℝ)
    (hann : ∃ θ : Fin (d s) → K, (∀ k, ‖θ k‖ = r) ∧
      aeval Aπ (∏ k, (X - C (θ k))) * proj Aε ζ q (ex s) = 0)
    (x y : Coord h d) (hx : (x.1 : ℕ) = s) (hx2 : (x.2 : ℕ) + 1 = d s) (hy : (y.1 : ℕ) = s) :
    ‖(cyclicRows Aπ h d (fun s ↦ grad s ᵥ* proj Aε ζ q (ex s)) * Aπ * Vw) x y‖ ≤
        r ^ (d s - (y.2 : ℕ)) ∧
      ((y.2 : ℕ) = 0 →
        ‖(cyclicRows Aπ h d (fun s ↦ grad s ᵥ* proj Aε ζ q (ex s)) * Aπ * Vw) x y‖ =
          r ^ d s) := by
  obtain ⟨θ, hθ, hzero⟩ := hann
  obtain ⟨s1, i⟩ := x
  obtain ⟨s2, j⟩ := y
  obtain rfl : s = s1 := (Fin.ext hx).symm
  obtain rfl : s = s2 := (Fin.ext hy).symm
  have hi : (i : ℕ) + 1 = d s := hx2
  obtain ⟨m, hm⟩ : ∃ m : K[X], m = ∏ k, (X - C (θ k)) := ⟨_, rfl⟩
  rw [← hm] at hzero
  have hmon : m.Monic := by
    rw [hm]
    exact monic_prod_X_sub_C _ _
  have hdeg : m.natDegree = d s := by
    rw [hm, natDegree_prod_of_monic (h := fun k _ ↦ monic_X_sub_C (θ k))]
    simp
  have hcoefd : m.coeff (d s) = 1 := by
    rw [← hdeg]
    exact hmon.coeff_natDegree
  have hsumm : aeval Aπ m = ∑ k ∈ Finset.range (d s + 1), m.coeff k • Aπ ^ k :=
    aeval_eq_sum_range' (by omega) Aπ
  have hcF : Commute Aπ (proj Aε ζ q (ex s)) :=
    commute_proj Aε ζ q (ex s) Aπ (show Commute Aπ Aε from hcomm.symm)
  have hcm : Commute (aeval Aπ m) (proj Aε ζ q (ex s)) := by
    rw [hsumm]
    exact Commute.sum_left _ _ _ fun k _ ↦ (hcF.pow_left k).smul_left _
  have hξ0 : (grad s ᵥ* proj Aε ζ q (ex s)) ᵥ* aeval Aπ m = 0 := by
    rw [Matrix.vecMul_vecMul, ← hcm.eq, hzero, Matrix.vecMul_zero]
  have hlast : (grad s ᵥ* proj Aε ζ q (ex s)) ᵥ* Aπ ^ ((i : ℕ) + 1) =
      -∑ k : Fin (d s), m.coeff k • ((grad s ᵥ* proj Aε ζ q (ex s)) ᵥ* Aπ ^ (k : ℕ)) := by
    rw [hsumm, Finset.sum_range_succ, hcoefd, one_smul, Matrix.vecMul_add,
      Matrix.vecMul_sum] at hξ0
    simp only [Matrix.vecMul_smul] at hξ0
    rw [hi, ← Finset.sum_range
      fun k ↦ m.coeff k • ((grad s ᵥ* proj Aε ζ q (ex s)) ᵥ* Aπ ^ k)]
    exact eq_neg_of_add_eq_zero_right hξ0
  have hrowU : (cyclicRows Aπ h d (fun s ↦ grad s ᵥ* proj Aε ζ q (ex s)) * Aπ) ⟨s, i⟩ =
      (grad s ᵥ* proj Aε ζ q (ex s)) ᵥ* Aπ ^ ((i : ℕ) + 1) := by
    rw [mul_row, pow_succ, ← Matrix.vecMul_vecMul]
    rfl
  have hrow : (cyclicRows Aπ h d (fun s ↦ grad s ᵥ* proj Aε ζ q (ex s)) * Aπ * Vw) ⟨s, i⟩ =
      -∑ k : Fin (d s), m.coeff k • (1 : Matrix (Coord h d) (Coord h d) K) ⟨s, k⟩ := by
    rw [mul_row, hrowU, hlast, Matrix.neg_vecMul, Matrix.sum_vecMul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_vecMul, ← hVw]
    rfl
  have hentry : (cyclicRows Aπ h d (fun s ↦ grad s ᵥ* proj Aε ζ q (ex s)) * Aπ * Vw)
      ⟨s, i⟩ ⟨s, j⟩ = -m.coeff j := by
    rw [hrow]
    simp [Matrix.one_apply]
  constructor
  · rw [hentry, norm_neg, hm]
    simpa using norm_coeff_prod_X_sub_C_le θ r hθ Finset.univ (j : ℕ)
  · intro hj
    have hj' : (j : ℕ) = 0 := hj
    rw [hentry, norm_neg, hm, hj']
    simpa using norm_coeff_zero_prod_X_sub_C θ r hθ Finset.univ

end LastRow

end Tate.CyclicBasis
