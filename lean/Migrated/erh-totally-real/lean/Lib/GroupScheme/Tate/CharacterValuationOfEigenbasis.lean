import Lib.GroupScheme.Tate.CharacterValuationMain
import Lib.GroupScheme.Tate.EigenbasisFacts
import Lib.GroupScheme.Tate.CotangentGeneration
import Lib.GroupScheme.Tate.CyclicBasis
import Lib.GroupScheme.Tate.ParamsJacobian
import Lib.GroupScheme.Tate.MarkedCharacterValuation
import Lib.GroupScheme.Tate.Evaluation
import Lib.GroupScheme.Tate.LimitEndomorphism
import Lib.GroupScheme.Tate.MarkedParameters
import Lib.GroupScheme.Tate.LeadingCoefficient
import Mathlib

/-!
# The logarithmic differential of the character on an eigenbasis of the tangent space

This file proves equation (5) of `h1-full-proof-audit.md` §3 in the form in which a chart
supplies its inputs: the theorem `norm_dlog_character_of_eigenbasis`. For an integral character
`χ` and a column `v` of a simultaneous eigenbasis of the tangent space with the label `some s`,
`‖⟨dχ, v⟩‖ = ‖⟨d h_s, v⟩‖ · p ^ (-(1 / (p - 1) - ρ_s))`.

`K` is a complete field of characteristic zero with an ultrametric norm; "integral" means "of
norm `≤ 1`". Write `Aε = jac Sε`, `Aπ = jac Sπ` for the Jacobians, `q = p ^ h`, and `F s` for the
Fourier projector `CyclicBasis.proj Aε ζ q (p ^ s)` of `Aε` for the eigenvalue `ζ ^ p ^ s`.

## What the theorem consumes

(I) Series identities on the chart (coordinates `ι`):
* `‖p‖ = p⁻¹`, `ϖ ^ (p - 1) = -p`, `‖π0‖ = p ^ (-1 / ram)`, `0 < h`, `0 < ram`;
* three integral families `Sε`, `Sπ`, `Sp` with zero constant terms, which commute pairwise,
  with `Sε^{∘ p^h} = Sε` and the linear part of `Sp` equal to `p`;
* a primitive root of unity `ζ` of order `p ^ h - 1`;
* integral series `hgen s`, `s < h`, with zero constant terms (the generators), which are
  homogeneous for `Sε`: `hgen s ∘ Sε = ζ ^ p ^ s · hgen s`;
* an integral series `χ` with constant term `1` and `χ ∘ Sp = χ ^ p` (the character).

(II) The eigenbasis of the tangent space and the cotangent presentation of the kernel:
* (II-a) a basis of the tangent space, the columns of a matrix `V` with the two-sided inverse
  `W`, every column `k` of which is an eigenvector of `Aπ`, for the eigenvalue `θ k`, and of
  `Aε`, for the eigenvalue `ζ ^ p ^ s` if the label of `k` is `some s` and for the eigenvalue
  `0` if the label is `none`; exactly `d s` columns have the label `some s`, and `‖θ k‖ = ‖π0‖`
  for the columns `k` with a label `some _`;
* (II-b) a set `𝒩` of matrices with (K1) every integral row vector is an integral combination
  of the gradients `grad (hgen s)` plus a sum of integral row vectors times matrices of `𝒩`,
  and (K2) for every `n` in `𝒩` and every `s`, `n * F s = C * F s * Aπ` with `C` integral.

(III) The evaluations at the torsion point `ξ`:
* `‖ξ z‖ < 1`, `Sπ` vanishes at `ξ`, `Sε^{∘(q-1)}` fixes `ξ`;
* the value of `hgen s` at `ξ` has the norm `p ^ (-ρ_s)`, in the occupied rows;
* the value of `χ` at `ξ` is a non-trivial `p`-th root of unity.

## Main results

* `subst_iter_eq`, `eval_subst_iter_eq`: a series homogeneous for `Sε` is homogeneous for the
  iterates of `Sε`, and the values of its composites with the iterates at a point.
* `grad_vecMul_jac`, `vecMul_proj_eq_zero`: the gradient of a homogeneous series is a row
  eigenvector of the Jacobian of `Sε`, and it is killed by the other Fourier projectors (K3).
* `mulVec_column_eq`: the columns of an eigenbasis in diagonal form are eigenvectors.
* `norm_dlog_character_of_eigenbasis`: equation (5).
-/

open MvPowerSeries Matrix

open Tate.FormalInverse Tate.MarkedParameters Tate.Evaluation Tate.LeadingCoefficient
  Tate.CarryWeightMinimum Tate.MarkedCharacterValuation Tate.ParamsJacobian

open Tate.LimitEndomorphism (iter constantCoeff_iter)

namespace Tate.CharacterValuationOfEigenbasis

/-! ### Homogeneous series -/

section Homogeneous

variable {K : Type*} [NormedField K] {ι : Type*}

/-- A series `g` with `g ∘ Sε = c · g` satisfies `g ∘ Sε^{∘k} = c ^ k · g` for every `k`. -/
theorem subst_iter_eq [Finite ι] {Sε : ι → MvPowerSeries ι K}
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) {g : MvPowerSeries ι K} {c : K}
    (hhom : g.subst Sε = C c * g) (k : ℕ) : g.subst (iter Sε k) = C (c ^ k) * g := by
  have hS := hasSubst_of_constantCoeff_zero hSε0
  induction k with
  | zero =>
    rw [Tate.LimitEndomorphism.iter_zero, subst_self, id_eq, pow_zero, map_one, one_mul]
  | succ k ih =>
    have h1 : (g.subst (iter Sε k)).subst Sε = g.subst (iter Sε (k + 1)) :=
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_iter hSε0 k)) hS g
    rw [← h1, ih, subst_C_mul hS, hhom, ← mul_assoc, ← map_mul, pow_succ]

/-- The values at a point `ξ` of the composites with the iterates of `Sε` of a series `g` with
`g ∘ Sε = ζ ^ j · g`: the value of `g ∘ Sε^{∘k}` is `ζ ^ (j k)` times the value of `g`. -/
theorem eval_subst_iter_eq [Finite ι] {Sε : ι → MvPowerSeries ι K}
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) {g : MvPowerSeries ι K} {ζ : K} {j : ℕ}
    (hhom : g.subst Sε = C (ζ ^ j) * g) (ξ : ι → K) (k : ℕ) :
    eval ξ (g.subst (iter Sε k)) = ζ ^ (j * k) * eval ξ g := by
  rw [subst_iter_eq hSε0 hhom k, eval_C_mul, pow_mul]

/-- The gradient of a series `g` without constant term with `g ∘ Sε = c · g` is a row
eigenvector of the Jacobian of `Sε` for the eigenvalue `c`. -/
theorem grad_vecMul_jac [Fintype ι] {Sε : ι → MvPowerSeries ι K}
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) {g : MvPowerSeries ι K}
    (hg0 : constantCoeff g = 0) {c : K} (hhom : g.subst Sε = C c * g) :
    grad g ᵥ* jac Sε = c • grad g := by
  funext z
  refine (congrFun (grad_subst hg0 hSε0) z).symm.trans ?_
  rw [hhom, grad_apply, coeff_C_mul, Pi.smul_apply, smul_eq_mul, grad_apply]

end Homogeneous

/-! ### Row and column eigenvectors -/

section Eigenvectors

variable {K : Type*} [NormedField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- (K3) A row eigenvector of `Aε` for an eigenvalue `a ≠ ζ ^ j` is killed by the Fourier
projector of `Aε` for the exponent `j`. -/
theorem vecMul_proj_eq_zero (Aε : Matrix ι ι K) (ζ : K) (q : ℕ) (hq : 2 ≤ q)
    (hAε : Aε ^ q = Aε) (hζ : ζ ^ (q - 1) = 1) (j : ℕ) {u : ι → K} {a : K}
    (hu : u ᵥ* Aε = a • u) (hne : a ≠ ζ ^ j) : u ᵥ* CyclicBasis.proj Aε ζ q j = 0 := by
  have h1 : a • (u ᵥ* CyclicBasis.proj Aε ζ q j) = ζ ^ j • (u ᵥ* CyclicBasis.proj Aε ζ q j) := by
    rw [← Matrix.smul_vecMul, ← hu, Matrix.vecMul_vecMul,
      CyclicBasis.Aε_mul_proj Aε ζ q hq hAε hζ j, Matrix.vecMul_smul]
  have h2 : (a - ζ ^ j) • (u ᵥ* CyclicBasis.proj Aε ζ q j) = 0 := by
    rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)

omit [DecidableEq ι] in
/-- If `A * V = V * diagonal θ`, the column `k` of `V` is an eigenvector of `A` for the
eigenvalue `θ k`. -/
theorem mulVec_column_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix ι ι K}
    {V : Matrix ι κ K} {θ : κ → K} (hA : A * V = V * Matrix.diagonal θ) (k : κ) :
    (A *ᵥ fun z ↦ V z k) = θ k • fun z ↦ V z k := by
  funext z
  have h1 := congrFun (congrFun hA z) k
  rw [Matrix.mul_diagonal, mul_comm] at h1
  exact h1

end Eigenvectors

/-! ### The main theorem -/

section Main

variable {K : Type*} [NormedField K] {ι : Type*} {h : ℕ} {d : ℕ → ℕ} {p ram : ℕ}
  [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [hp : Fact p.Prime]

/-- **Equation (5) of `h1-full-proof-audit.md` §3, in the form in which a chart supplies its
inputs.** Let `Sε`, `Sπ`, `Sp` be commuting integral families without constant terms on a chart
with the coordinates `ι` (`Sε^{∘ p^h} = Sε`, the linear part of `Sp` is `p`), `ζ` a primitive
root of unity of order `p ^ h - 1`, and `hgen s` integral series without constant terms with
`hgen s ∘ Sε = ζ ^ p ^ s · hgen s`. Let `F s` be the Fourier projector of the Jacobian of `Sε`
for the exponent `p ^ s`. Suppose that the columns of a matrix `V` with the two-sided inverse
`W` are eigenvectors of the Jacobian of `Sπ`, for the eigenvalues `θ k`, and of the Jacobian of
`Sε`, for the eigenvalue `ζ ^ p ^ s` on the columns with the label `some s` and `0` on the
columns with the label `none`; that `d s` columns have the label `some s`; and that
`‖θ k‖ = ‖π0‖` on the columns with a label `some _`. Suppose that `𝒩` is a set of matrices such
that (K1) every integral row vector is an integral combination of the gradients of the `hgen s`
plus a sum of integral row vectors times matrices of `𝒩`, and (K2) for every `n` in `𝒩` and
every `s`, `n * F s = C * F s * jac Sπ` with `C` integral. Let `ξ` be a point killed by `Sπ`
and fixed by `Sε^{∘(p^h-1)}`, at which `hgen s` has a value of norm `p ^ (-ρ s)` in the
occupied rows, and let `χ` be an integral series with constant term `1`, `χ ∘ Sp = χ ^ p`,
whose value at `ξ` is a non-trivial `p`-th root of unity. Then, for every column `k` of `V`
with the label `some s`, the pairing of the linear coefficients of `χ` with the column has the
norm of the pairing of the linear coefficients of `hgen s` with the column, times
`p ^ (-(1 / (p - 1) - ρ s))`. -/
theorem norm_dlog_character_of_eigenbasis (hh : 0 < h) (hram : 0 < ram)
    (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K))
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    [Fintype ι] [DecidableEq ι]
    -- (I) the three endomorphisms
    {Sε Sπ Sp : ι → MvPowerSeries ι K}
    (hSε : ∀ i a, ‖coeff a (Sε i)‖ ≤ 1) (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ : ∀ i a, ‖coeff a (Sπ i)‖ ≤ 1) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0)
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hεq : iter Sε (p ^ h) = Sε)
    (hπε : ∀ i, (Sπ i).subst Sε = (Sε i).subst Sπ)
    (hpε : ∀ i, (Sp i).subst Sε = (Sε i).subst Sp)
    (hpπ : ∀ i, (Sp i).subst Sπ = (Sπ i).subst Sp)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0)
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
    -- (I) the character
    {χ : MvPowerSeries ι K} (hχ1 : ∀ a, ‖coeff a χ‖ ≤ 1) (hχ0 : constantCoeff χ = 1)
    (hχp : χ.subst Sp = χ ^ p)
    -- (III) the point
    {ξ : ι → K} (hξ : ∀ z, ‖ξ z‖ < 1) (hξπ : ∀ i, eval ξ (Sπ i) = 0)
    (hξε : ∀ i, eval ξ (iter Sε (p ^ h - 1) i) = ξ i)
    (hxs : ∀ s : Fin h, 0 < d s → ‖eval ξ (hgen s)‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ)))
    {ζp : K} (hζp1 : ζp ≠ 1) (hζpp : ζp ^ p = 1) (hχξ : eval ξ χ = ζp)
    -- the column of the eigenbasis
    (k : κ) (s : Fin h) (hk : lab k = some s) :
    ‖∑ z, coeff (Finsupp.single z 1) χ * V z k‖ =
      ‖∑ z, coeff (Finsupp.single z 1) (hgen s) * V z k‖ *
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          ((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ))) := by
  -- the scalars
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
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
  have hAεq : jac Sε ^ (p ^ h) = jac Sε := by rw [← jac_iter hSε0, hεq]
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
    vecMul_proj_eq_zero (jac Sε) ζ (p ^ h) hq2 hAεq hζ1 _
      (grad_vecMul_jac hSε0 (hgen0 s') (hhom s')) (hdist s' s hne)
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
  -- the row is occupied
  have hd : 0 < d s := by
    rw [← hcard s]
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  -- the column is an eigenvector
  have hεv : (jac Sε *ᵥ fun z ↦ V z k) = (ζ ^ p ^ (s : ℕ)) • fun z ↦ V z k := by
    rw [mulVec_column_eq hεV k, EigenbasisFacts.eig_some ζ _ hk]
  exact CharacterValuationMain.norm_dlog_character_eigenvector hh hram hpK hϖ hπ hSε hSε0 hSπ
    hSπ0 hSp hSp0 hεq hπε hpε hpπ hSplin hζ hgen1 hgen0 hsum htr hgenF hann hχ1 hχ0 hχp hξ hξπ
    hξε (xs := fun s ↦ eval ξ (hgen s)) hxs
    (fun s _ k ↦ eval_subst_iter_eq hSε0 (hhom s) ξ k) hζp1 hζpp hχξ s hd (fun z ↦ V z k) (θ k)
    (mulVec_column_eq hπV k) (hθ k (by rw [hk]; exact Option.some_ne_none s)) hεv

end Main

end Tate.CharacterValuationOfEigenbasis
