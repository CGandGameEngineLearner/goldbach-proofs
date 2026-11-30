import Lib.GroupScheme.Tate.CharacterValuationMain
import Lib.GroupScheme.Tate.ResidueArtinSchreier
import Mathlib

/-!
# The integral cyclic basis from a residue test (node H1.LA5)

`K` is a field with an ultrametric norm; "integral" means "of norm `≤ 1`", and "small" means
"of norm `< 1`" (in the maximal ideal of the unit ball).

The file `Lib.GroupScheme.Tate.CyclicBasis` constructs the integral dual of the cyclic rows
`ξ s ᵥ* Aπ ^ i` from two hypotheses: (C1) the class of `ξ s` generates the `s`-part of the
cotangent lattice modulo `Aπ`, and (C2) a power of `Aπ` is `p` times an integral matrix. This
file constructs the same dual from a single residue test instead: an integral tangent vector of
the `s`-part whose pairings with the `d s` cyclic rows are all small is small.

## Main results

* `norm_det_eq_one_of_residue_injective`: an integral square matrix which is injective modulo
  the maximal ideal has a determinant of norm `1` and an integral inverse.
* `exists_block_inverse_of_residue`: one block. For an integral idempotent `F` of trace `n` and
  an integral matrix `R` with `n` rows and `R * F = R` which detects the image of `F` modulo the
  maximal ideal, there is an integral `W` with `R * W = 1` and `W * R = F`.
* `exists_dual_cyclic_basis_of_residue`: the dual cyclic basis, as in
  `CyclicBasis.exists_dual_cyclic_basis`, from the residue test.
* `norm_dlog_character_eigenvector_of_residue`: equation (5), as in
  `CharacterValuationMain.norm_dlog_character_eigenvector`, with the generation hypothesis (C1)
  replaced by the residue test on the differentials of the marked parameters.
-/

open MvPowerSeries Matrix

open Tate.NormedLogarithm Tate.IdempotentFactor Tate.ResidueArtinSchreier Tate.CyclicBasis

open Tate.FormalInverse Tate.MarkedParameters Tate.Evaluation Tate.LeadingCoefficient
  Tate.CarryWeightMinimum Tate.MarkedCharacterValuation Tate.ParamsJacobian

open Tate.LimitEndomorphism (iter constantCoeff_iter norm_coeff_iter_le)

namespace Tate.ResidueCyclicBasis

/-! ### Part 1: a matrix which is injective modulo the maximal ideal -/

section Residue

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- A matrix with entries of norm `≤ 1` applied to a column vector with entries of norm `≤ 1`
has entries of norm `≤ 1`. -/
theorem norm_mulVec_le_one {m n : Type*} [Fintype n] (A : Matrix m n K) (v : n → K)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) (i : m) : ‖(A *ᵥ v) i‖ ≤ 1 := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_
  rw [norm_mul]
  exact (mul_le_mul (hA i j) (hv j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- A matrix with entries of norm `≤ 1` applied to a column vector with entries of norm `< 1`
has entries of norm `< 1`. -/
theorem norm_mulVec_lt_one {m n : Type*} [Fintype n] (A : Matrix m n K) (v : n → K)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hv : ∀ j, ‖v j‖ < 1) (i : m) : ‖(A *ᵥ v) i‖ < 1 := by
  classical
  have hterm : ∀ j, ‖A i j * v j‖ < 1 := fun j ↦ by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hA i j)).trans_lt (hv j)
  have hsum : ∀ s : Finset n, ‖∑ j ∈ s, A i j * v j‖ < 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, norm_zero]
      exact zero_lt_one
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hterm a) ih)
  exact hsum Finset.univ

/-- Let `M` be a square matrix with entries of norm `≤ 1` which is injective modulo the maximal
ideal: a column vector `b` with entries of norm `≤ 1` such that `M *ᵥ b` has entries of norm
`< 1` has entries of norm `< 1`. Then the determinant of `M` has norm `1`, and `M` has an
inverse with entries of norm `≤ 1`. -/
theorem norm_det_eq_one_of_residue_injective {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (hinj : ∀ b : Fin n → K, (∀ j, ‖b j‖ ≤ 1) → (∀ i, ‖(M *ᵥ b) i‖ < 1) → ∀ j, ‖b j‖ < 1) :
    ‖M.det‖ = 1 ∧ ∃ M' : Matrix (Fin n) (Fin n) K, (∀ i j, ‖M' i j‖ ≤ 1) ∧ M * M' = 1 ∧
      M' * M = 1 := by
  have hMO : (liftMatrix M).map (unitBall K).subtype = M := map_liftMatrix hM
  have hdetO : (unitBall K).subtype (liftMatrix M).det = M.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hMO]
  have hres : residue K (liftMatrix M).det ≠ 0 := by
    rw [RingHom.map_det]
    intro h0
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsurj : ∀ j, ∃ w : unitBall K, residue K w = v j := fun j ↦
      Ideal.Quotient.mk_surjective (v j)
    choose w hw using hsurj
    have hwv : (residue K) ∘ w = v := funext hw
    have hsmall : ∀ j, ‖(unitBall K).subtype (w j)‖ < 1 := by
      refine hinj (fun j ↦ (unitBall K).subtype (w j)) (fun j ↦ mem_unitBall.mp (w j).2)
        fun i ↦ ?_
      have h1 : M *ᵥ (fun j ↦ (unitBall K).subtype (w j)) =
          fun i ↦ (unitBall K).subtype ((liftMatrix M *ᵥ w) i) := by
        funext i
        have h := RingHom.map_mulVec (unitBall K).subtype (liftMatrix M) w i
        rw [hMO] at h
        exact h.symm
      rw [h1]
      refine residue_eq_zero_iff.mp ?_
      rw [RingHom.map_mulVec, hwv]
      exact congrFun hMv i
    apply hv
    funext j
    rw [← hw j]
    exact residue_eq_zero_iff.mpr (hsmall j)
  have hdet1 : ‖M.det‖ = 1 := by
    rw [← hdetO]
    exact le_antisymm (mem_unitBall.mp (liftMatrix M).det.2)
      (not_lt.mp fun hlt ↦ hres (residue_eq_zero_iff.mpr hlt))
  have hdet0 : M.det ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hdet1
    exact zero_ne_one hdet1
  have hadj : ∀ i j, ‖M.adjugate i j‖ ≤ 1 := by
    intro i j
    have h := RingHom.map_adjugate (unitBall K).subtype (liftMatrix M)
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hMO] at h
    rw [← h]
    exact mem_unitBall.mp ((liftMatrix M).adjugate i j).2
  refine ⟨hdet1, M.det⁻¹ • M.adjugate, fun i j ↦ ?_, ?_, ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hdet1, inv_one, one_mul]
    exact hadj i j
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet0, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet0, one_smul]

end Residue

/-! ### Parts 2 and 3: the dual cyclic basis from the residue test -/

section Dual

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- One block of the dual cyclic basis, from a residue test. Let `F` be an integral idempotent
matrix of trace `n`, and `R` an integral matrix with `n` rows and `R * F = R`, such that an
integral column vector `v` in the image of `F` for which `R *ᵥ v` has entries of norm `< 1` has
entries of norm `< 1`. Then `R` has an integral right inverse `W`, and `W * R = F`. -/
theorem exists_block_inverse_of_residue [CharZero K] {n : ℕ} (F : Matrix ι ι K)
    (hF : ∀ i j, ‖F i j‖ ≤ 1) (hFF : F * F = F) (htr : Matrix.trace F = (n : K))
    (R : Matrix (Fin n) ι K) (hR : ∀ i j, ‖R i j‖ ≤ 1) (hRF : R * F = R)
    (hres : ∀ v : ι → K, (∀ z, ‖v z‖ ≤ 1) → F *ᵥ v = v → (∀ i, ‖(R *ᵥ v) i‖ < 1) →
      ∀ z, ‖v z‖ < 1) :
    ∃ W : Matrix ι (Fin n) K, (∀ i j, ‖W i j‖ ≤ 1) ∧ R * W = 1 ∧ W * R = F := by
  obtain ⟨r, U, V, hU, hV, hUV, hVU⟩ := exists_integral_factor F hF hFF
  obtain rfl : n = r := by
    have h : (n : K) = (r : K) := by
      rw [← htr, ← hVU, Matrix.trace_mul_comm, hUV, Matrix.trace_one, Fintype.card_fin]
    exact_mod_cast h
  have hFV : F * V = V := by rw [← hVU, Matrix.mul_assoc, hUV, Matrix.mul_one]
  have hMinj : ∀ b : Fin n → K, (∀ j, ‖b j‖ ≤ 1) → (∀ i, ‖((R * V) *ᵥ b) i‖ < 1) →
      ∀ j, ‖b j‖ < 1 := by
    intro b hb hsmall
    have hv := hres (V *ᵥ b) (norm_mulVec_le_one V b hV hb)
      (by rw [Matrix.mulVec_mulVec, hFV])
      (fun i ↦ by
        rw [Matrix.mulVec_mulVec]
        exact hsmall i)
    have hb' : b = U *ᵥ (V *ᵥ b) := by rw [Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec]
    intro j
    rw [hb']
    exact norm_mulVec_lt_one U _ hU hv j
  obtain ⟨M', hM', hMM', hM'M⟩ := (norm_det_eq_one_of_residue_injective (R * V)
    (norm_mul_apply_le_one _ _ hR hV) hMinj).2
  refine ⟨V * M', norm_mul_apply_le_one _ _ hV hM', ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hMM']
  · calc V * M' * R = V * M' * (R * (V * U)) := by rw [hVU, hRF]
      _ = V * (M' * (R * V)) * U := by simp only [Matrix.mul_assoc]
      _ = F := by rw [hM'M, Matrix.mul_one, hVU]

/-- The dual cyclic basis from the residue test (node H1.LA5). Let `Aε`, `Aπ` be commuting
integral matrices with `Aε ^ q = Aε`, let `F s` be the Fourier projectors of `Aε` for exponents
`ex s` with distinct `ζ ^ ex s`, with sum `Aε ^ (q - 1)` and traces `d s`, and let
`ξ s = grad s ᵥ* F s`. Suppose that the pairings with the cyclic rows `ξ s ᵥ* Aπ ^ i`,
`i < d s`, detect the integral tangent vectors of the `s`-part modulo the maximal ideal: an
integral column vector `v` with `F s *ᵥ v = v` whose pairings with these rows all have norm
`< 1` has entries of norm `< 1`. Then the matrix `Uw` with rows `ξ s ᵥ* Aπ ^ i`, `i < d s`, has
an integral right inverse `Vw`, and `Vw * Uw = Aε ^ (q - 1)`. -/
theorem exists_dual_cyclic_basis_of_residue [CharZero K] (Aε Aπ : Matrix ι ι K)
    (hAε : ∀ i j, ‖Aε i j‖ ≤ 1) (hAπ : ∀ i j, ‖Aπ i j‖ ≤ 1) (hcomm : Aε * Aπ = Aπ * Aε)
    (q : ℕ) (hq : 2 ≤ q) (hAεq : Aε ^ q = Aε) (ζ : K) (hζ : ζ ^ (q - 1) = 1)
    (hq1 : ‖((q - 1 : ℕ) : K)‖ = 1) (h : ℕ) (ex : Fin h → ℕ)
    (hdist : ∀ s s', s ≠ s' → ζ ^ ex s ≠ ζ ^ ex s')
    (d : ℕ → ℕ) (grad : Fin h → ι → K) (hgrad : ∀ s z, ‖grad s z‖ ≤ 1)
    (hsum : ∑ s, proj Aε ζ q (ex s) = Aε ^ (q - 1))
    (htr : ∀ s, Matrix.trace (proj Aε ζ q (ex s)) = (d s : K))
    (hres : ∀ (s : Fin h) (v : ι → K), (∀ z, ‖v z‖ ≤ 1) → proj Aε ζ q (ex s) *ᵥ v = v →
      (∀ i : Fin (d s), ‖((grad s ᵥ* proj Aε ζ q (ex s)) ᵥ* Aπ ^ (i : ℕ)) ⬝ᵥ v‖ < 1) →
      ∀ z, ‖v z‖ < 1) :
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
  have hFcomm : ∀ (s : Fin h) (k : ℕ),
      Aπ ^ k * proj Aε ζ q (ex s) = proj Aε ζ q (ex s) * Aπ ^ k := fun s k ↦
    (Commute.pow_left
      (commute_proj Aε ζ q (ex s) Aπ (show Commute Aπ Aε from hcomm.symm)) k).eq
  have hblock : ∀ s : Fin h, ∃ W : Matrix ι (Fin (d s)) K, (∀ i j, ‖W i j‖ ≤ 1) ∧
      blockRows Aπ (grad s ᵥ* proj Aε ζ q (ex s)) (d s) * W = 1 ∧
      W * blockRows Aπ (grad s ᵥ* proj Aε ζ q (ex s)) (d s) = proj Aε ζ q (ex s) := by
    intro s
    have hξ : ∀ z, ‖(grad s ᵥ* proj Aε ζ q (ex s)) z‖ ≤ 1 :=
      norm_vecMul_le_one _ _ (hgrad s) (hFint s)
    refine exists_block_inverse_of_residue (proj Aε ζ q (ex s)) (hFint s) (hFF s) (htr s)
      (blockRows Aπ (grad s ᵥ* proj Aε ζ q (ex s)) (d s))
      (fun i ↦ norm_vecMul_le_one _ _ hξ (norm_pow_apply_le_one Aπ hAπ _ ))
      ?_ (fun v hv hFv hsmall ↦ hres s v hv hFv fun i ↦ hsmall i)
    ext i z
    have hrow : (grad s ᵥ* proj Aε ζ q (ex s)) ᵥ* Aπ ^ (i : ℕ) ᵥ* proj Aε ζ q (ex s) =
        (grad s ᵥ* proj Aε ζ q (ex s)) ᵥ* Aπ ^ (i : ℕ) := by
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hFcomm s,
        ← Matrix.mul_assoc, hFF s]
    exact congrFun hrow z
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

/-! ### Part 4: the main theorem from the residue test -/

section Main

variable {K : Type*} [NormedField K] {ι : Type*} {h : ℕ} {d : ℕ → ℕ} {p ram : ℕ}
  [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [hp : Fact p.Prime]

/-- **Equation (5) of `h1-full-proof-audit.md` §3 from the residue test.** The statement of
`CharacterValuationMain.norm_dlog_character_eigenvector` with the generation hypothesis (C1)
replaced by a residue test. Let `Sε`, `Sπ`, `Sp` be commuting integral families without constant
terms on a chart with the coordinates `ι` (`Sε^{∘ p^h} = Sε`, the linear part of `Sp` is `p`),
`ζ` a primitive root of unity of order `p ^ h - 1`, and `hgen s` integral series without
constant terms. Let `F s` be the Fourier projector of the Jacobian of `Sε` for the exponent
`p ^ s`, and suppose: (C4) the sum of the `F s` is `(jac Sε) ^ (p ^ h - 1)`; (C3) the trace of
`F s` is `d s`; (residue test) an integral tangent vector `v` with `F s *ᵥ v = v` whose pairings
with the differentials of the marked parameters `fourier(hgen s) ∘ Sπ^{∘i}`, `i < d s`, all have
norm `< 1` has entries of norm `< 1`; (C5) a product of `d s` factors `jac Sπ - θ k` with
`‖θ k‖ = ‖π0‖` kills `F s`. Let `ξ` be a point killed by `Sπ` and fixed by `Sε^{∘(p^h-1)}`, at
which the eigen-series of the generators have the values `ζ ^ (p ^ s k) · xs s` with
`‖xs s‖ = p ^ (-ρ s)`, and let `χ` be an integral series with constant term `1`,
`χ ∘ Sp = χ ^ p`, whose value at `ξ` is a non-trivial `p`-th root of unity. Let `s` be an
occupied row and `v` a tangent vector which is an eigenvector of the Jacobian of `Sπ` for an
eigenvalue `θ` with `‖θ‖ = ‖π0‖` and of the Jacobian of `Sε` for the eigenvalue `ζ ^ p ^ s`.
Then the pairing of the linear coefficients of `χ` with `v` has the norm of the pairing of the
linear coefficients of `hgen s` with `v`, times `p ^ (-(1 / (p - 1) - ρ s))`. -/
theorem norm_dlog_character_eigenvector_of_residue (hh : 0 < h) (hram : 0 < ram)
    (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K))
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    [Fintype ι] [DecidableEq ι]
    -- (a) the three endomorphisms
    {Sε Sπ Sp : ι → MvPowerSeries ι K}
    (hSε : ∀ i a, ‖coeff a (Sε i)‖ ≤ 1) (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ : ∀ i a, ‖coeff a (Sπ i)‖ ≤ 1) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0)
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hεq : iter Sε (p ^ h) = Sε)
    (hπε : ∀ i, (Sπ i).subst Sε = (Sε i).subst Sπ)
    (hpε : ∀ i, (Sp i).subst Sε = (Sε i).subst Sp)
    (hpπ : ∀ i, (Sp i).subst Sπ = (Sπ i).subst Sp)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0)
    -- (b) the root of unity
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    -- (c) the generators
    {hgen : Fin h → MvPowerSeries ι K} (hgen1 : ∀ s a, ‖coeff a (hgen s)‖ ≤ 1)
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    -- (C4) the eigenvalues of the limit endomorphism on the cotangent space
    (hsum : ∑ s : Fin h, CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) =
      jac Sε ^ (p ^ h - 1))
    -- (C3) the ranks of the parts
    (htr : ∀ s : Fin h,
      Matrix.trace (CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ))) = (d s : K))
    -- the residue test: the differentials of the marked parameters detect the tangent vectors
    -- of the parts modulo the maximal ideal
    (hresF : ∀ (s : Fin h) (v : ι → K), (∀ z, ‖v z‖ ≤ 1) →
      CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) *ᵥ v = v →
      (∀ i : Fin (d s), ‖∑ z, coeff (Finsupp.single z 1)
        ((MarkedParameters.fourier Sε ζ (p ^ h) (p ^ (s : ℕ)) (hgen s)).subst
          (iter Sπ (i : ℕ))) * v z‖ < 1) →
      ∀ z, ‖v z‖ < 1)
    -- (C5) the eigenvalues of the uniformiser on the parts
    (hann : ∀ s : Fin h, ∃ θ : Fin (d s) → K, (∀ k, ‖θ k‖ = ‖π0‖) ∧
      Polynomial.aeval (jac Sπ) (∏ k, (Polynomial.X - Polynomial.C (θ k))) *
        CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) = 0)
    -- (f) the character
    {χ : MvPowerSeries ι K} (hχ1 : ∀ a, ‖coeff a χ‖ ≤ 1) (hχ0 : constantCoeff χ = 1)
    (hχp : χ.subst Sp = χ ^ p)
    -- (g) the point
    {ξ : ι → K} (hξ : ∀ z, ‖ξ z‖ < 1) (hξπ : ∀ i, eval ξ (Sπ i) = 0)
    (hξε : ∀ i, eval ξ (iter Sε (p ^ h - 1) i) = ξ i)
    {xs : Fin h → K}
    (hxs : ∀ s : Fin h, 0 < d s → ‖xs s‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ)))
    (hgenξ : ∀ s : Fin h, 0 < d s → ∀ k,
      eval ξ ((hgen s).subst (iter Sε k)) = ζ ^ (p ^ (s : ℕ) * k) * xs s)
    {ζp : K} (hζp1 : ζp ≠ 1) (hζpp : ζp ^ p = 1) (hχξ : eval ξ χ = ζp)
    -- (h) the tangent eigenvector
    (s : Fin h) (hd : 0 < d s) (v : ι → K) (θ : K) (hπv : jac Sπ *ᵥ v = θ • v)
    (hθ : ‖θ‖ = ‖π0‖) (hεv : jac Sε *ᵥ v = (ζ ^ p ^ (s : ℕ)) • v) :
    ‖∑ z, coeff (Finsupp.single z 1) χ * v z‖ =
      ‖∑ z, coeff (Finsupp.single z 1) (hgen s) * v z‖ *
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          ((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ))) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpK1 : ‖(p : K)‖ < 1 := by
    rw [hpK]
    exact inv_lt_one_of_one_lt₀ hp1
  have hq2 : 2 ≤ p ^ h := hp2.trans (Nat.le_self_pow hh.ne' p)
  have hpos : 1 ≤ p ^ h := by omega
  have hqK : ‖((p ^ h - 1 : ℕ) : K)‖ = 1 := norm_natCast_pow_sub_one (by omega) hh hpK1
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  -- the Jacobians
  have hAε : ∀ i j, ‖jac Sε i j‖ ≤ 1 := fun i j ↦ hSε i _
  have hAπ : ∀ i j, ‖jac Sπ i j‖ ≤ 1 := fun i j ↦ hSπ i _
  have hAεq : jac Sε ^ (p ^ h) = jac Sε := by rw [← jac_iter hSε0, hεq]
  have hcomm : jac Sε * jac Sπ = jac Sπ * jac Sε := by
    rw [← jac_subst hSε0 hSπ0, ← jac_subst hSπ0 hSε0]
    exact congrArg jac (funext fun i ↦ (hπε i).symm)
  have hdist : ∀ s s' : Fin h, s ≠ s' → ζ ^ p ^ (s : ℕ) ≠ ζ ^ p ^ (s' : ℕ) := by
    intro s s' hne h1
    have hdvd := dvd_of_pow_eq hζ hζ0 h1
    push_cast [Nat.cast_sub hpos] at hdvd
    exact hne (Fin.ext (eq_of_dvd_pow_sub_pow hp2 s'.2 s.2 hdvd)).symm
  -- the differentials of the marked parameters are the cyclic rows
  have hrows := CharacterValuationMain.cyclicRows_eq (d := d) hSε0 hSπ0 ζ p hgen0
  have hpair : ∀ (s : Fin h) (i : Fin (d s)) (v : ι → K),
      ((grad (hgen s) ᵥ* CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ))) ᵥ*
        jac Sπ ^ (i : ℕ)) ⬝ᵥ v =
      ∑ z, coeff (Finsupp.single z 1)
        ((MarkedParameters.fourier Sε ζ (p ^ h) (p ^ (s : ℕ)) (hgen s)).subst
          (iter Sπ (i : ℕ))) * v z := by
    intro s i v
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    exact (congrArg (fun c ↦ c * v z) (congrFun (congrFun hrows ⟨s, i⟩) z)).symm
  -- the cyclic basis
  obtain ⟨Vw, hVw, hUV, hVU⟩ := exists_dual_cyclic_basis_of_residue (jac Sε) (jac Sπ) hAε hAπ
    hcomm (p ^ h) hq2 hAεq ζ hζ.pow_eq_one hqK h (fun s ↦ p ^ (s : ℕ)) hdist d
    (fun s ↦ grad (hgen s)) (fun s z ↦ hgen1 s _) hsum htr
    (fun s v hv hFv hsmall ↦ hresF s v hv hFv fun i ↦ by
      rw [← hpair s i v]
      exact hsmall i)
  have hlast := fun (x y : Coord h d) (hx : (x.2 : ℕ) + 1 = d x.1) (hy : (y.1 : ℕ) = x.1) ↦
    CyclicBasis.norm_last_row (jac Sε) (jac Sπ) hcomm ζ (p ^ h) h (fun s ↦ p ^ (s : ℕ)) d
      (fun s ↦ grad (hgen s)) Vw hUV x.1 ‖π0‖ (hann x.1) x y rfl hx hy
  refine CharacterEigenvector.norm_jac_character_eigenvector hh hram hpK hϖ hπ hSε hSε0 hSπ hSπ0
    hSp hSp0 hεq hπε hpε hpπ hSplin hζ hgen1 hgen0 (Vw := Vw) hVw ?_ ?_ ?_ ?_ hχ1 hχ0 hχp hξ hξπ
    hξε hxs hgenξ hζp1 hζpp hχξ s hd v θ hπv hθ hεv
  · rw [hrows]
    exact hUV
  · rw [hrows]
    exact hVU
  · intro x y hx hy
    rw [hrows]
    exact (hlast x y hx hy).1
  · intro x y hx hy hy0
    rw [hrows, hy0, Nat.sub_zero]
    exact (hlast x y hx hy).2 hy0

end Main

end Tate.ResidueCyclicBasis
