import Lib.GroupScheme.Tate.CharacterValuationOfEigenbasis
import Lib.GroupScheme.Tate.CharacterValuationMain
import Lib.GroupScheme.Tate.CharacterEigenvector
import Lib.GroupScheme.Tate.MarkedCharacterValuation
import Lib.GroupScheme.Tate.MarkedParameters
import Lib.GroupScheme.Tate.CyclicBasis
import Lib.GroupScheme.Tate.EigenbasisFacts
import Lib.GroupScheme.Tate.CotangentGeneration
import Lib.GroupScheme.Tate.ParamsJacobian
import Lib.GroupScheme.Tate.DiagonalCommutant
import Lib.GroupScheme.Tate.Evaluation
import Lib.GroupScheme.Tate.FormalInverse
import Lib.GroupScheme.Tate.LimitEndomorphism
import Lib.GroupScheme.Tate.LeadingCoefficient
import Lib.GroupScheme.Tate.CarryWeightMinimum
import Mathlib

/-!
# Diagonalising coordinates exist on a chart with an eigenbasis

Diagonalising coordinates exist on a chart with an eigenbasis: the coordinates that the proof
of equation (5) of `h1-full-proof-audit.md` §3 constructs, exported as an existence statement,
to be used for the conjugate prime in `Tate.MarkedDefectChart` / `Tate.UnitCouplingOfPoincare`.

The proof of equation (5) is the chain
`CharacterValuationOfEigenbasis.norm_dlog_character_of_eigenbasis` →
`CharacterValuationMain.norm_dlog_character_eigenvector` →
`CharacterEigenvector.norm_jac_character_eigenvector` →
`MarkedCharacterValuation.norm_jac_character_mul_dual` →
`MarkedCharacterValuation.norm_jac_character_mul_dual_of_chart`. Each step but the last one
constructs data and verifies the hypotheses of the next step; the character enters only at the
last step. This file runs the constructions of the chain without the character and stops where
the chart and point hypotheses of `norm_jac_character_mul_dual_of_chart` are established.

## Main results

* `exists_diagonalising_chart_of_eigenbasis`: on a chart with an eigenbasis of the tangent
  space and a cotangent presentation of the kernel there are a number `r` of complement
  coordinates, integral coordinates `Φ` and an integral inverse `Ψ` of `Φ` which satisfy all the
  chart hypotheses and all the point hypotheses of
  `MarkedCharacterValuation.norm_jac_character_mul_dual_of_chart`.
-/

open MvPowerSeries Matrix

open Tate.FormalInverse Tate.MarkedParameters Tate.DiagonalCommutant Tate.Evaluation
  Tate.LeadingCoefficient Tate.CarryWeightMinimum Tate.MarkedCharacterValuation
  Tate.ParamsJacobian

open Tate.LimitEndomorphism (iter iter_zero iter_succ constantCoeff_iter norm_coeff_iter_le
  norm_coeff_X_le)

namespace Tate.DiagonalisingChart

variable {K : Type*} [NormedField K] {ι : Type*} {h : ℕ} {d : ℕ → ℕ} {p ram : ℕ}
  [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [hp : Fact p.Prime]

/-- **Diagonalising coordinates exist on a chart with an eigenbasis.** Let `Sε`, `Sπ` be
commuting integral families without constant terms on a chart with the coordinates `ι`
(`Sε^{∘ p^h} = Sε`), `ζ` a primitive root of unity of order `p ^ h - 1`, and `hgen s` integral
series without constant terms with `hgen s ∘ Sε = ζ ^ p ^ s · hgen s`. Let `F s` be the Fourier
projector of the Jacobian of `Sε` for the exponent `p ^ s`. Suppose that the columns of a matrix
`V` with the two-sided inverse `W` are eigenvectors of the Jacobian of `Sπ`, for the eigenvalues
`θ k`, and of the Jacobian of `Sε`, for the eigenvalue `ζ ^ p ^ s` on the columns with the label
`some s` and `0` on the columns with the label `none`; that `d s` columns have the label
`some s`; and that `‖θ k‖ = ‖π0‖` on the columns with a label `some _`. Suppose that `𝒩` is a
set of matrices such that (K1) every integral row vector is an integral combination of the
gradients of the `hgen s` plus a sum of integral row vectors times matrices of `𝒩`, and (K2)
for every `n` in `𝒩` and every `s`, `n * F s = C * F s * jac Sπ` with `C` integral. Let `ξ` be a
point killed by `Sπ` and fixed by `Sε^{∘(p^h-1)}`, at which `hgen s` has a value of norm
`p ^ (-ρ s)` in the occupied rows.

Then there are a number `r` of complement coordinates, integral coordinates `Φ` without constant
terms and an integral inverse `Ψ` of `Φ` without constant terms such that: the Jacobians of `Φ`
and `Ψ` are inverse; in the coordinates `Φ` the family `Sε` is diagonal with the scalars
`ζ ^ p ^ s` on the coordinates `(s, i)` and `0` on the complement; `Sπ` maps the coordinate
`(s, i)` to `(s, i + 1)`; the last rows of the matrix of `Sπ` on the new basis have the norms of
an Eisenstein matrix; the complement coordinates vanish at `ξ`, the coordinates `(s, 0)` of `ξ`
have norm `p ^ (-ρ s)` and the coordinates `(s, i)`, `i > 0`, of `ξ` vanish. These are the chart
hypotheses and the point hypotheses of
`MarkedCharacterValuation.norm_jac_character_mul_dual_of_chart`. -/
theorem exists_diagonalising_chart_of_eigenbasis (hh : 0 < h) (hram : 0 < ram)
    (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    [Fintype ι] [DecidableEq ι]
    -- (I) the two endomorphisms
    {Sε Sπ : ι → MvPowerSeries ι K}
    (hSε : ∀ i a, ‖coeff a (Sε i)‖ ≤ 1) (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ : ∀ i a, ‖coeff a (Sπ i)‖ ≤ 1) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0)
    (hεq : iter Sε (p ^ h) = Sε)
    (hπε : ∀ i, (Sπ i).subst Sε = (Sε i).subst Sπ)
    -- (I) the root of unity
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    -- (I) the generators, homogeneous for the limit endomorphism
    {hgen : Fin h → MvPowerSeries ι K} (hgen1 : ∀ s a, ‖coeff a (hgen s)‖ ≤ 1)
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    (hhom : ∀ s : Fin h, (hgen s).subst Sε = C (ζ ^ p ^ (s : ℕ)) * hgen s)
    -- (II-a) the eigenbasis of the tangent space
    {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix ι κ K} {W : Matrix κ ι K}
    (hVW : V * W = 1) (hWV : W * V = 1) {lab : κ → Option (Fin h)} {θ : κ → K}
    (hεV : jac Sε * V =
      V * Matrix.diagonal (EigenbasisFacts.eig ζ (fun s : Fin h ↦ p ^ (s : ℕ)) lab))
    (hπV : jac Sπ * V = V * Matrix.diagonal θ)
    (hcard : ∀ s : Fin h, (Finset.univ.filter fun k ↦ lab k = some s).card = d s)
    (hθ : ∀ k, lab k ≠ none → ‖θ k‖ = ‖π0‖)
    -- (II-b) the cotangent presentation of the kernel
    {𝒩 : Set (Matrix ι ι K)}
    (hK1 : ∀ ℓ : ι → K, (∀ z, ‖ℓ z‖ ≤ 1) → ∃ c : Fin h → K, (∀ s, ‖c s‖ ≤ 1) ∧
      ∃ (m : ℕ) (n : Fin m → Matrix ι ι K) (ℓs : Fin m → ι → K), (∀ j, n j ∈ 𝒩) ∧
        (∀ j z, ‖ℓs j z‖ ≤ 1) ∧ ℓ = ∑ s, c s • grad (hgen s) + ∑ j, ℓs j ᵥ* n j)
    (hK2 : ∀ n ∈ 𝒩, ∀ s : Fin h, ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧
      n * CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) =
        B * CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) * jac Sπ)
    -- (III) the point
    {ξ : ι → K} (hξ : ∀ z, ‖ξ z‖ < 1) (hξπ : ∀ i, eval ξ (Sπ i) = 0)
    (hξε : ∀ i, eval ξ (iter Sε (p ^ h - 1) i) = ξ i)
    (hxs : ∀ s : Fin h, 0 < d s → ‖eval ξ (hgen s)‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ))) :
    ∃ (r : ℕ) (Φ : Coord h d ⊕ Fin r → MvPowerSeries ι K)
      (Ψ : ι → MvPowerSeries (Coord h d ⊕ Fin r) K),
      -- the coordinates
      (∀ z a, ‖coeff a (Φ z)‖ ≤ 1) ∧ (∀ z, constantCoeff (Φ z) = 0) ∧
      (∀ j a, ‖coeff a (Ψ j)‖ ≤ 1) ∧ (∀ j, constantCoeff (Ψ j) = 0) ∧
      (∀ z, (Φ z).subst Ψ = X z) ∧ (∀ j, (Ψ j).subst Φ = X j) ∧
      jac Φ * jac Ψ = 1 ∧
      conj Φ Ψ Sε = diag (Sum.elim (fun x : Coord h d ↦ ζ ^ p ^ (x.1 : ℕ)) fun _ ↦ 0) ∧
      (∀ x y : Coord h d, (y.1 : ℕ) = x.1 → (y.2 : ℕ) = (x.2 : ℕ) + 1 →
        conj Φ Ψ Sπ (Sum.inl x) = X (Sum.inl y)) ∧
      (∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
        ‖(jac Φ * jac Sπ * jac Ψ) (Sum.inl x) (Sum.inl y)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ))) ∧
      (∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
        ‖(jac Φ * jac Sπ * jac Ψ) (Sum.inl x) (Sum.inl y)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ))) ∧
      -- the point
      (∀ y, eval ξ (Φ (Sum.inr y)) = 0) ∧
      (∀ x : Coord h d, (x.2 : ℕ) = 0 → ‖eval ξ (Φ (Sum.inl x))‖ =
        (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) : ℚ) : ℝ))) ∧
      ∀ x : Coord h d, (x.2 : ℕ) ≠ 0 → eval ξ (Φ (Sum.inl x)) = 0 := by
  -- the scalars
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hpK1 : ‖(p : K)‖ < 1 := by
    rw [hpK]
    exact inv_lt_one_of_one_lt₀ hp1
  have hq2 : 2 ≤ p ^ h := hp2.trans (Nat.le_self_pow hh.ne' p)
  have hpos : 1 ≤ p ^ h := by omega
  have hqK : ‖((p ^ h - 1 : ℕ) : K)‖ = 1 := norm_natCast_pow_sub_one (by omega) hh hpK1
  have hqK0 : ((p ^ h - 1 : ℕ) : K) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hqK
    exact zero_ne_one hqK
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hζ1 : ζ ^ (p ^ h - 1) = 1 := hζ.pow_eq_one
  have hdist : ∀ s s' : Fin h, s ≠ s' → ζ ^ p ^ (s : ℕ) ≠ ζ ^ p ^ (s' : ℕ) := by
    intro s s' hne h1
    have hdvd := dvd_of_pow_eq hζ hζ0 h1
    push_cast [Nat.cast_sub hpos] at hdvd
    exact hne (Fin.ext (eq_of_dvd_pow_sub_pow hp2 s'.2 s.2 hdvd)).symm
  -- the Jacobians and the Fourier projectors
  have hAε : ∀ i j, ‖jac Sε i j‖ ≤ 1 := fun i j ↦ hSε i _
  have hAπ : ∀ i j, ‖jac Sπ i j‖ ≤ 1 := fun i j ↦ hSπ i _
  have hAεq : jac Sε ^ (p ^ h) = jac Sε := by rw [← jac_iter hSε0, hεq]
  have hcomm : jac Sε * jac Sπ = jac Sπ * jac Sε := by
    rw [← jac_subst hSε0 hSπ0, ← jac_subst hSπ0 hSε0]
    exact congrArg jac (funext fun i ↦ (hπε i).symm)
  have hcomm' : Commute (jac Sπ) (jac Sε) := hcomm.symm
  have hF : ∀ (s : Fin h) (i j : ι),
      ‖CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) i j‖ ≤ 1 := fun s ↦
    CyclicBasis.norm_proj_apply_le (jac Sε) hAε ζ (p ^ h) hq2 hζ1 hqK _
  have hF2 : ∀ s : Fin h, CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) *
      CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) =
        CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) := fun s ↦
    CyclicBasis.proj_mul_proj_self (jac Sε) ζ (p ^ h) hq2 hAεq hζ1 hqK0 _
  -- (K3)
  have hK3 : ∀ s s' : Fin h, s' ≠ s →
      grad (hgen s') ᵥ* CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) = 0 := fun s s' hne ↦
    CharacterValuationOfEigenbasis.vecMul_proj_eq_zero (jac Sε) ζ (p ^ h) hq2 hAεq hζ1 _
      (CharacterValuationOfEigenbasis.grad_vecMul_jac hSε0 (hgen0 s') (hhom s')) (hdist s' s hne)
  -- (C4), (C3), (C5) from the eigenbasis
  have hsum : ∑ s : Fin h, CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) =
      jac Sε ^ (p ^ h - 1) :=
    EigenbasisFacts.sum_proj_eq hq2 hζ1 hqK0 (ex := fun s : Fin h ↦ p ^ (s : ℕ)) hdist hVW hεV
  have htr : ∀ s : Fin h,
      Matrix.trace (CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ))) = (d s : K) :=
    EigenbasisFacts.trace_proj_eq_of_card hq2 hζ1 hqK0 (ex := fun s : Fin h ↦ p ^ (s : ℕ)) hdist
      hVW hWV hεV (d := fun s : Fin h ↦ d s) hcard
  have hann : ∀ s : Fin h, ∃ θ' : Fin (d s) → K, (∀ j, ‖θ' j‖ = ‖π0‖) ∧
      Polynomial.aeval (jac Sπ) (∏ j, (Polynomial.X - Polynomial.C (θ' j))) *
        CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) = 0 :=
    EigenbasisFacts.exists_theta hq2 hζ1 hqK0 (ex := fun s : Fin h ↦ p ^ (s : ℕ)) hdist hVW hεV
      hπV (d := fun s : Fin h ↦ d s) hcard hθ
  -- (C1) from the cotangent presentation
  have hgenF : ∀ (s : Fin h) (ℓ : ι → K), (∀ z, ‖ℓ z‖ ≤ 1) →
      ℓ ᵥ* CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) = ℓ →
      ∃ c : K, ‖c‖ ≤ 1 ∧ ∃ ℓ' : ι → K, (∀ z, ‖ℓ' z‖ ≤ 1) ∧
        ℓ' ᵥ* CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) = ℓ' ∧
        ℓ = c • (grad (hgen s) ᵥ* CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ))) +
          ℓ' ᵥ* jac Sπ := fun s ℓ hℓ hfix ↦
    CotangentGeneration.exists_generation
      (F := fun s : Fin h ↦ CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)))
      (g := fun s : Fin h ↦ grad (hgen s)) hF hF2 hK1 hK2 hK3 s hℓ hfix
  -- the uniformiser
  have hπ00 : π0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hπ
    exact (Real.rpow_pos_of_pos hp0 _).ne hπ
  have hram0 : (ram : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hram.ne'
  have hcp : ‖π0‖ ^ ram = ‖(p : K)‖ := by
    rw [hπ, hpK, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, neg_mul, one_div,
      inv_mul_cancel₀ hram0, Real.rpow_neg_one]
  -- (C2)
  have hnil : ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧
      jac Sπ ^ (ram * ∑ s : Fin h, d s) * jac Sε ^ (p ^ h - 1) = (p : K) • B := by
    rw [← hsum]
    exact CharacterValuationMain.exists_pow_mul_sum_eq (jac Sπ) hAπ
      (fun s : Fin h ↦ CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ))) hF
      (fun s ↦ CyclicBasis.commute_proj (jac Sε) ζ (p ^ h) _ (jac Sπ) hcomm') hF2
      d π0 hπ00 p ram hram hcp hpK1 hann
  -- the cyclic basis
  obtain ⟨Vw, hVw, hUV, hVU⟩ := CyclicBasis.exists_dual_cyclic_basis (jac Sε) (jac Sπ) hAε hAπ
    hcomm (p ^ h) hq2 hAεq ζ hζ1 hqK h (fun s ↦ p ^ (s : ℕ)) hdist p hpK1
    (ram * ∑ s : Fin h, d s) d (fun s ↦ grad (hgen s)) (fun s z ↦ hgen1 s _) hsum htr hgenF hnil
  have hrows := CharacterValuationMain.cyclicRows_eq (d := d) hSε0 hSπ0 ζ p hgen0
  have hlast := fun (x y : Coord h d) (hx : (x.2 : ℕ) + 1 = d x.1) (hy : (y.1 : ℕ) = x.1) ↦
    CyclicBasis.norm_last_row (jac Sε) (jac Sπ) hcomm ζ (p ^ h) h (fun s ↦ p ^ (s : ℕ)) d
      (fun s ↦ grad (hgen s)) Vw hUV x.1 ‖π0‖ (hann x.1) x y rfl hx hy
  rw [← hrows] at hUV hVU hlast
  -- the complement and the inverse of the Jacobian of the marked parameters
  obtain ⟨r, U', J', hU', hJ', hJ1, hJ2, -, hblock⟩ :=
    CharacterEigenvector.exists_complement hSε hSε0 hSπ hSπ0 hq2 hζ1 hqK hgen1 hVw hUV hVU
  -- the marked parameters and their inverse
  have hΦ := norm_coeff_params_le (h := h) (d := d) (ex := fun s : Fin h ↦ p ^ (s : ℕ)) hSε hSε0
    hSπ hSπ0 hq2 hζ1 hqK hgen1 hU'
  have hΦ0 := constantCoeff_params (h := h) (d := d) (ζ := ζ) (q := p ^ h)
    (ex := fun s : Fin h ↦ p ^ (s : ℕ)) (U' := U') hSε0 hSπ0 hgen0
  obtain ⟨Ψ, hΨ, hΨ0, rfl, hΦΨ, hΨΦ⟩ := exists_inverse_params hSε hSε0 hSπ hSπ0 hq2 hζ1 hqK
    hgen1 hgen0 hU' hJ' hJ1 hJ2
  have hE := conj_params_eps (d := d) (ex := fun s : Fin h ↦ p ^ (s : ℕ)) (U' := U') hSε0 hSπ0
    hq2 hεq hζ1 hπε hgen0 hΨ0 hΦΨ hΨΦ
  refine ⟨r, params (d := d) Sε Sπ ζ (p ^ h) (fun s : Fin h ↦ p ^ (s : ℕ)) hgen U', Ψ, hΦ, hΦ0,
    hΨ, hΨ0, hΦΨ, hΨΦ, hJ1, hE, conj_params_shift hSε0 hSπ0 hgen0 hΨ0 hΦΨ hΨΦ, ?_, ?_, ?_, ?_,
    ?_⟩
  · -- the last rows
    intro x y hx hy
    rw [hblock x y]
    exact (hlast x y hx hy).1
  · intro x y hx hy hy0
    rw [hblock x y, hy0, Nat.sub_zero]
    exact (hlast x y hx hy).2 hy0
  · -- the complement coordinates vanish at the point
    exact fun y ↦ eval_killed hSε hSε0 (norm_coeff_sum_le _ fun z _ ↦
      norm_coeff_C_mul_le (hU' y z) (norm_coeff_X_le z)) hξ hξε
  · -- the coordinates `(s, 0)` of the point
    intro x hx
    have hd : 0 < d x.1 := x.2.pos
    have hΦx : params (d := d) Sε Sπ ζ (p ^ h) (fun s : Fin h ↦ p ^ (s : ℕ)) hgen U'
        (Sum.inl x) = MarkedParameters.fourier Sε ζ (p ^ h) (p ^ (x.1 : ℕ)) (hgen x.1) := by
      show (MarkedParameters.fourier Sε ζ (p ^ h) (p ^ (x.1 : ℕ)) (hgen x.1)).subst
        (iter Sπ (x.2 : ℕ)) = _
      rw [hx, iter_zero, subst_self]
      rfl
    rw [hΦx, eval_fourier hSε hSε0 hq2 hζ1 hqK0 _ (hgen1 x.1) hξ
      (fun k ↦ CharacterValuationOfEigenbasis.eval_subst_iter_eq hSε0 (hhom x.1) ξ k)]
    exact hxs x.1 hd
  · -- the coordinates `(s, i)`, `i > 0`, of the point
    intro x hx
    obtain ⟨i, hi⟩ : ∃ i, (x.2 : ℕ) = i + 1 := ⟨(x.2 : ℕ) - 1, by omega⟩
    have hI : ∀ j, eval ξ (iter Sπ (i + 1) j) = 0 := fun j ↦ by
      rw [iter_succ, eval_subst_eq_constantCoeff hSπ hSπ0 (norm_coeff_iter_le hSπ hSπ0 i j) hξ
        hξπ, constantCoeff_iter hSπ0]
    show eval ξ ((MarkedParameters.fourier Sε ζ (p ^ h) (p ^ (x.1 : ℕ)) (hgen x.1)).subst
      (iter Sπ (x.2 : ℕ))) = 0
    rw [hi, eval_subst_eq_constantCoeff (norm_coeff_iter_le hSπ hSπ0 (i + 1))
      (constantCoeff_iter hSπ0 (i + 1))
      (norm_coeff_fourier_le hSε hSε0 hq2 hζ1 hqK _ (hgen1 x.1)) hξ hI,
      constantCoeff_fourier hSε0 ζ _ _ (hgen0 x.1)]

end Tate.DiagonalisingChart
