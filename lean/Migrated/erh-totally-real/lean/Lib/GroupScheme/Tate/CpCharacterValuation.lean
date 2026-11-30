import Lib.GroupScheme.Tate.ResidueCyclicBasis
import Lib.GroupScheme.Tate.CharacterValuationOfEigenbasis
import Lib.General.Algebra.AdicCompletion
import Mathlib

/-!
# Equation (5) over `ℂ_[p]` for series with integral coefficients (node H1.Cp)

This file is the concrete instance of equation (5) over `ℂ_[p]` for series with coefficients in
`New.valRingCp p`, the ring of integers of `ℂ_[p]`: what a chart of an abelian scheme over the
integers of `ℂ_p` supplies. It specialises
`Tate.ResidueCyclicBasis.norm_dlog_character_eigenvector_of_residue` to the field `ℂ_[p]`, so
that the caller supplies no auxiliary scalar, no integrality hypothesis and no hypothesis on the
norm of `p`.

## Main definitions and results

* `norm_p`, `exists_varpi`, `exists_pi0`: the scalars. The norm of `p` in `ℂ_[p]` is `p⁻¹`; there
  is a `(p - 1)`-th root of `-p`; there is an element of norm `p ^ (-(1 / ram))`.
* `iterR`: the iterates of a family of power series under substitution, over any commutative
  ring; `map_iterR`: a ring homomorphism into a normed field carries them to the iterates of
  `Tate.LimitEndomorphism.iter`.
* `mapFam`: a family of power series over `New.valRingCp p`, read over `ℂ_[p]`;
  `norm_coeff_map_le_one`, `map_subst_mapFam`, `iter_mapFam`: its coefficients have norm `≤ 1`,
  and reading over `ℂ_[p]` commutes with substitution and with the iterates.
* `norm_dlog_character_eigenvector_Cp`: equation (5) over `ℂ_[p]`, with the residue test.
* `norm_dlog_character_of_eigenbasis_Cp`: equation (5) over `ℂ_[p]` on the columns of a
  simultaneous eigenbasis of the tangent space, with the cotangent presentation of the kernel.
-/

open MvPowerSeries Matrix Padic

open Tate.FormalInverse Tate.MarkedParameters Tate.Evaluation Tate.LeadingCoefficient
  Tate.CarryWeightMinimum Tate.MarkedCharacterValuation Tate.ParamsJacobian

open Tate.LimitEndomorphism (iter)

namespace Tate.CpCharacterValuation

/-! ### Part 1: the scalars -/

section Scalars

variable (p : ℕ) [Fact p.Prime]

/-- The norm of `p` in `ℂ_[p]` is `p⁻¹`. -/
theorem norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ :=
  New.norm_p_eq_inv

/-- The field `ℂ_[p]` contains a `(p - 1)`-th root of `-p`. -/
theorem exists_varpi : ∃ ϖ : ℂ_[p], ϖ ^ (p - 1) = -(p : ℂ_[p]) :=
  IsAlgClosed.exists_pow_nat_eq _ (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)

/-- For `0 < ram`, the field `ℂ_[p]` contains an element of norm `p ^ (-(1 / ram))`: a `ram`-th
root of `p`. -/
theorem exists_pi0 {ram : ℕ} (hram : 0 < ram) :
    ∃ π0 : ℂ_[p], ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))) := by
  obtain ⟨π0, h0⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hram
  refine ⟨π0, ?_⟩
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h1 : ‖π0‖ ^ ram = (p : ℝ)⁻¹ := by rw [← norm_pow, h0, norm_p]
  have h2 : ((p : ℝ) ^ (-(1 / (ram : ℝ)))) ^ ram = (p : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, neg_mul, one_div,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hram.ne'), Real.rpow_neg_one]
  exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hp0 _) hram.ne').mp (h1.trans h2.symm)

end Scalars

/-! ### Part 2: iterates over a commutative ring and change of coefficients -/

/-- The `k`-fold iterate of a family under substitution, over any commutative ring. -/
noncomputable def iterR {R ι : Type*} [CommRing R] (F : ι → MvPowerSeries ι R) :
    ℕ → ι → MvPowerSeries ι R
  | 0 => MvPowerSeries.X
  | k + 1 => fun i ↦ (iterR F k i).subst F

section IterR

variable {R ι : Type*} [CommRing R]

/-- The iterate of order zero is the family of the variables. -/
theorem iterR_zero (F : ι → MvPowerSeries ι R) : iterR F 0 = X :=
  rfl

/-- The iterate of order `k + 1` is the iterate of order `k` with `F` substituted. -/
theorem iterR_succ (F : ι → MvPowerSeries ι R) (k : ℕ) (i : ι) :
    iterR F (k + 1) i = (iterR F k i).subst F :=
  rfl

/-- The iterates of a family with constant terms zero have constant terms zero. -/
theorem constantCoeff_iterR [Finite ι] {F : ι → MvPowerSeries ι R}
    (hF0 : ∀ i, constantCoeff (F i) = 0) (k : ℕ) (i : ι) :
    constantCoeff (iterR F k i) = 0 := by
  induction k generalizing i with
  | zero => exact constantCoeff_X i
  | succ k ih =>
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hF0) hF0 (ih i)

/-- A ring homomorphism `φ` into a normed field carries the iterates of a family with constant
terms zero to the iterates of the family with `φ` applied to the coefficients. -/
theorem map_iterR [Finite ι] {K : Type*} [NormedField K] (φ : R →+* K)
    {F : ι → MvPowerSeries ι R} (hF0 : ∀ i, constantCoeff (F i) = 0) (k : ℕ) :
    (fun i ↦ MvPowerSeries.map φ (iterR F k i)) =
      iter (fun i ↦ MvPowerSeries.map φ (F i)) k := by
  induction k with
  | zero => exact funext fun i ↦ MvPowerSeries.map_X φ i
  | succ k ih =>
    funext i
    exact (map_subst (hasSubst_of_constantCoeff_zero hF0) (iterR F k i)).trans
      (congrArg (fun g ↦ g.subst fun i ↦ MvPowerSeries.map φ (F i)) (congrFun ih i))

end IterR

section Integers

variable {p : ℕ} [Fact p.Prime] {ι κ : Type*}

/-- A family of power series with coefficients in the integers of `ℂ_[p]`, read as a family of
power series with coefficients in `ℂ_[p]`. -/
noncomputable def mapFam (F : κ → MvPowerSeries ι (New.valRingCp p)) :
    κ → MvPowerSeries ι ℂ_[p] :=
  fun i ↦ MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) (F i)

/-- The members of `mapFam F` are the members of `F` with the inclusion of the integers of
`ℂ_[p]` applied to the coefficients. -/
theorem mapFam_apply (F : κ → MvPowerSeries ι (New.valRingCp p)) (i : κ) :
    mapFam F i = MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) (F i) :=
  rfl

/-- The coefficients of a power series over the integers of `ℂ_[p]` have norm `≤ 1`. -/
theorem norm_coeff_map_le_one (f : MvPowerSeries ι (New.valRingCp p)) (a : ι →₀ ℕ) :
    ‖coeff a (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) f)‖ ≤ 1 := by
  rw [coeff_map, New.valRingCp.algebraMap_apply]
  exact New.mem_valRingCp.mp (coeff a f).2

/-- The constant term of a power series over the integers of `ℂ_[p]` with constant term zero is
zero over `ℂ_[p]`. -/
theorem constantCoeff_map_eq_zero {f : MvPowerSeries ι (New.valRingCp p)}
    (hf : constantCoeff f = 0) :
    constantCoeff (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) f) = 0 := by
  rw [constantCoeff_map, hf, map_zero]

/-- The constant term of a power series over the integers of `ℂ_[p]` with constant term one is
one over `ℂ_[p]`. -/
theorem constantCoeff_map_eq_one {f : MvPowerSeries ι (New.valRingCp p)}
    (hf : constantCoeff f = 1) :
    constantCoeff (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) f) = 1 := by
  rw [constantCoeff_map, hf, map_one]

/-- Reading over `ℂ_[p]` commutes with the substitution of a family with constant terms zero. -/
theorem map_subst_mapFam [Finite κ] {F : κ → MvPowerSeries ι (New.valRingCp p)}
    (hF0 : ∀ i, constantCoeff (F i) = 0) (f : MvPowerSeries κ (New.valRingCp p)) :
    MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) (f.subst F) =
      (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) f).subst (mapFam F) :=
  map_subst (hasSubst_of_constantCoeff_zero hF0) f

/-- A commutation relation between two families over the integers of `ℂ_[p]` with constant terms
zero holds over `ℂ_[p]`. -/
theorem subst_mapFam_comm [Finite ι] {F G : ι → MvPowerSeries ι (New.valRingCp p)}
    (hF0 : ∀ i, constantCoeff (F i) = 0) (hG0 : ∀ i, constantCoeff (G i) = 0)
    (h : ∀ i, (G i).subst F = (F i).subst G) (i : ι) :
    (mapFam G i).subst (mapFam F) = (mapFam F i).subst (mapFam G) :=
  (map_subst_mapFam hF0 (G i)).symm.trans
    ((congrArg (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p])) (h i)).trans
      (map_subst_mapFam hG0 (F i)))

/-- Reading over `ℂ_[p]` carries the iterates of a family with constant terms zero to the
iterates of the family read over `ℂ_[p]`. -/
theorem iter_mapFam [Finite ι] {F : ι → MvPowerSeries ι (New.valRingCp p)}
    (hF0 : ∀ i, constantCoeff (F i) = 0) (k : ℕ) :
    mapFam (iterR F k) = iter (mapFam F) k :=
  map_iterR (algebraMap (New.valRingCp p) ℂ_[p]) hF0 k

end Integers

/-! ### Part 3: equation (5) over `ℂ_[p]` -/

section Main

variable {p h ram : ℕ} [Fact p.Prime] {d : ℕ → ℕ} {ι : Type*}

/-- **Equation (5) of `h1-full-proof-audit.md` §3 over `ℂ_[p]`, for series with coefficients in
the integers of `ℂ_[p]`.** Let `Sε`, `Sπ`, `Sp` be commuting families of power series without
constant terms, with coefficients in the integers of `ℂ_[p]`, on a chart with the coordinates
`ι` (`Sε^{∘ p^h} = Sε`, the linear part of `Sp` is `p`), `ζ` a primitive root of unity of order
`p ^ h - 1` in `ℂ_[p]`, and `hgen s` series without constant terms with coefficients in the
integers of `ℂ_[p]`. Read all series over `ℂ_[p]`. Let `F s` be the Fourier projector of the
Jacobian of `Sε` for the exponent `p ^ s`, and suppose: the sum of the `F s` is
`(jac Sε) ^ (p ^ h - 1)`; the trace of `F s` is `d s`; (residue test) an integral tangent vector
`v` with `F s *ᵥ v = v` whose pairings with the differentials of the marked parameters
`fourier(hgen s) ∘ Sπ^{∘i}`, `i < d s`, all have norm `< 1` has entries of norm `< 1`; a product
of `d s` factors `jac Sπ - θ k` with `‖θ k‖ = p ^ (-(1 / ram))` kills `F s`. Let `ξ` be a point
of the open unit ball killed by `Sπ` and fixed by `Sε^{∘(p^h-1)}`, at which the eigen-series of
the generators have the values `ζ ^ (p ^ s k) · xs s` with `‖xs s‖ = p ^ (-ρ s)`, and let `χ` be
a series with coefficients in the integers of `ℂ_[p]`, with constant term `1` and
`χ ∘ Sp = χ ^ p`, whose value at `ξ` is a non-trivial `p`-th root of unity. Let `s` be an
occupied row and `v` a tangent vector which is an eigenvector of the Jacobian of `Sπ` for an
eigenvalue `θ` with `‖θ‖ = p ^ (-(1 / ram))` and of the Jacobian of `Sε` for the eigenvalue
`ζ ^ p ^ s`. Then the pairing of the linear coefficients of `χ` with `v` has the norm of the
pairing of the linear coefficients of `hgen s` with `v`, times `p ^ (-(1 / (p - 1) - ρ s))`. -/
theorem norm_dlog_character_eigenvector_Cp (hh : 0 < h) (hram : 0 < ram)
    [Fintype ι] [DecidableEq ι]
    -- (a) the three endomorphisms, over the integers of `ℂ_[p]`
    {Sε Sπ Sp : ι → MvPowerSeries ι (New.valRingCp p)}
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0)
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hεq : iterR Sε (p ^ h) = Sε)
    (hπε : ∀ i, (Sπ i).subst Sε = (Sε i).subst Sπ)
    (hpε : ∀ i, (Sp i).subst Sε = (Sε i).subst Sp)
    (hpπ : ∀ i, (Sp i).subst Sπ = (Sπ i).subst Sp)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) =
      if j = i then (p : New.valRingCp p) else 0)
    -- (b) the root of unity
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    -- (c) the generators, over the integers of `ℂ_[p]`
    {hgen : Fin h → MvPowerSeries ι (New.valRingCp p)}
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    -- (C4) the eigenvalues of the limit endomorphism on the cotangent space
    (hsum : ∑ s : Fin h, CyclicBasis.proj (jac (mapFam Sε)) ζ (p ^ h) (p ^ (s : ℕ)) =
      jac (mapFam Sε) ^ (p ^ h - 1))
    -- (C3) the ranks of the parts
    (htr : ∀ s : Fin h,
      Matrix.trace (CyclicBasis.proj (jac (mapFam Sε)) ζ (p ^ h) (p ^ (s : ℕ))) =
        (d s : ℂ_[p]))
    -- the residue test: the differentials of the marked parameters detect the tangent vectors
    -- of the parts modulo the maximal ideal
    (hresF : ∀ (s : Fin h) (v : ι → ℂ_[p]), (∀ z, ‖v z‖ ≤ 1) →
      CyclicBasis.proj (jac (mapFam Sε)) ζ (p ^ h) (p ^ (s : ℕ)) *ᵥ v = v →
      (∀ i : Fin (d s), ‖∑ z, coeff (Finsupp.single z 1)
        ((MarkedParameters.fourier (mapFam Sε) ζ (p ^ h) (p ^ (s : ℕ)) (mapFam hgen s)).subst
          (iter (mapFam Sπ) (i : ℕ))) * v z‖ < 1) →
      ∀ z, ‖v z‖ < 1)
    -- (C5) the eigenvalues of the uniformiser on the parts
    (hann : ∀ s : Fin h, ∃ θ : Fin (d s) → ℂ_[p],
      (∀ k, ‖θ k‖ = (p : ℝ) ^ (-(1 / (ram : ℝ)))) ∧
      Polynomial.aeval (jac (mapFam Sπ)) (∏ k, (Polynomial.X - Polynomial.C (θ k))) *
        CyclicBasis.proj (jac (mapFam Sε)) ζ (p ^ h) (p ^ (s : ℕ)) = 0)
    -- (f) the character, over the integers of `ℂ_[p]`
    {χ : MvPowerSeries ι (New.valRingCp p)} (hχ0 : constantCoeff χ = 1)
    (hχp : χ.subst Sp = χ ^ p)
    -- (g) the point
    {ξ : ι → ℂ_[p]} (hξ : ∀ z, ‖ξ z‖ < 1) (hξπ : ∀ i, eval ξ (mapFam Sπ i) = 0)
    (hξε : ∀ i, eval ξ (iter (mapFam Sε) (p ^ h - 1) i) = ξ i)
    {xs : Fin h → ℂ_[p]}
    (hxs : ∀ s : Fin h, 0 < d s → ‖xs s‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ)))
    (hgenξ : ∀ s : Fin h, 0 < d s → ∀ k,
      eval ξ ((mapFam hgen s).subst (iter (mapFam Sε) k)) = ζ ^ (p ^ (s : ℕ) * k) * xs s)
    {ζp : ℂ_[p]} (hζp1 : ζp ≠ 1) (hζpp : ζp ^ p = 1)
    (hχξ : eval ξ (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) χ) = ζp)
    -- (h) the tangent eigenvector
    (s : Fin h) (hd : 0 < d s) (v : ι → ℂ_[p]) (θ : ℂ_[p])
    (hπv : jac (mapFam Sπ) *ᵥ v = θ • v) (hθ : ‖θ‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (hεv : jac (mapFam Sε) *ᵥ v = (ζ ^ p ^ (s : ℕ)) • v) :
    ‖∑ z, coeff (Finsupp.single z 1)
        (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) χ) * v z‖ =
      ‖∑ z, coeff (Finsupp.single z 1) (mapFam hgen s) * v z‖ *
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          ((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ))) := by
  obtain ⟨ϖ, hϖ⟩ := exists_varpi p
  obtain ⟨π0, hπ⟩ := exists_pi0 p hram
  have hεq' : iter (mapFam Sε) (p ^ h) = mapFam Sε := by
    rw [← iter_mapFam hSε0, hεq]
  have hSplin' : ∀ i j, coeff (Finsupp.single j 1) (mapFam Sp i) =
      if j = i then (p : ℂ_[p]) else 0 := by
    intro i j
    rw [mapFam_apply, coeff_map, hSplin i j]
    split_ifs
    · exact map_natCast _ p
    · exact map_zero _
  have hχp' : (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) χ).subst (mapFam Sp) =
      MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) χ ^ p := by
    rw [← map_subst_mapFam hSp0, hχp, map_pow]
  have hann' : ∀ s : Fin h, ∃ θ : Fin (d s) → ℂ_[p], (∀ k, ‖θ k‖ = ‖π0‖) ∧
      Polynomial.aeval (jac (mapFam Sπ)) (∏ k, (Polynomial.X - Polynomial.C (θ k))) *
        CyclicBasis.proj (jac (mapFam Sε)) ζ (p ^ h) (p ^ (s : ℕ)) = 0 := by
    rw [hπ]
    exact hann
  exact ResidueCyclicBasis.norm_dlog_character_eigenvector_of_residue hh hram (norm_p p) hϖ hπ
    (fun i ↦ norm_coeff_map_le_one (Sε i)) (fun i ↦ constantCoeff_map_eq_zero (hSε0 i))
    (fun i ↦ norm_coeff_map_le_one (Sπ i)) (fun i ↦ constantCoeff_map_eq_zero (hSπ0 i))
    (fun i ↦ norm_coeff_map_le_one (Sp i)) (fun i ↦ constantCoeff_map_eq_zero (hSp0 i))
    hεq' (subst_mapFam_comm hSε0 hSπ0 hπε) (subst_mapFam_comm hSε0 hSp0 hpε)
    (subst_mapFam_comm hSπ0 hSp0 hpπ) hSplin' hζ
    (fun s ↦ norm_coeff_map_le_one (hgen s)) (fun s ↦ constantCoeff_map_eq_zero (hgen0 s))
    hsum htr hresF hann' (norm_coeff_map_le_one χ) (constantCoeff_map_eq_one hχ0) hχp' hξ hξπ
    hξε hxs hgenξ hζp1 hζpp hχξ s hd v θ hπv (hθ.trans hπ.symm) hεv

/-- **Equation (5) of `h1-full-proof-audit.md` §3 over `ℂ_[p]`, on an eigenbasis of the tangent
space, for series with coefficients in the integers of `ℂ_[p]`.** Let `Sε`, `Sπ`, `Sp` be
commuting families of power series without constant terms, with coefficients in the integers of
`ℂ_[p]`, on a chart with the coordinates `ι` (`Sε^{∘ p^h} = Sε`, the linear part of `Sp` is
`p`), `ζ` a primitive root of unity of order `p ^ h - 1` in `ℂ_[p]`, and `hgen s` series without
constant terms with coefficients in the integers of `ℂ_[p]`. Read all series over `ℂ_[p]`, and
suppose that `hgen s ∘ Sε = ζ ^ p ^ s · hgen s`. Let `F s` be the Fourier projector of the
Jacobian of `Sε` for the exponent `p ^ s`. Suppose that the columns of a matrix `V` with the
two-sided inverse `W` are eigenvectors of the Jacobian of `Sπ`, for the eigenvalues `θ k`, and
of the Jacobian of `Sε`, for the eigenvalue `ζ ^ p ^ s` on the columns with the label `some s`
and `0` on the columns with the label `none`; that `d s` columns have the label `some s`; and
that `‖θ k‖ = p ^ (-(1 / ram))` on the columns with a label `some _`. Suppose that `𝒩` is a set
of matrices such that (K1) every integral row vector is an integral combination of the gradients
of the `hgen s` plus a sum of integral row vectors times matrices of `𝒩`, and (K2) for every `n`
in `𝒩` and every `s`, `n * F s = B * F s * jac Sπ` with `B` integral. Let `ξ` be a point of the
open unit ball killed by `Sπ` and fixed by `Sε^{∘(p^h-1)}`, at which `hgen s` has a value of
norm `p ^ (-ρ s)` in the occupied rows, and let `χ` be a series with coefficients in the
integers of `ℂ_[p]`, with constant term `1` and `χ ∘ Sp = χ ^ p`, whose value at `ξ` is a
non-trivial `p`-th root of unity. Then, for every column `k` of `V` with the label `some s`, the
pairing of the linear coefficients of `χ` with the column has the norm of the pairing of the
linear coefficients of `hgen s` with the column, times `p ^ (-(1 / (p - 1) - ρ s))`. -/
theorem norm_dlog_character_of_eigenbasis_Cp (hh : 0 < h) (hram : 0 < ram)
    [Fintype ι] [DecidableEq ι]
    -- (I) the three endomorphisms, over the integers of `ℂ_[p]`
    {Sε Sπ Sp : ι → MvPowerSeries ι (New.valRingCp p)}
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0)
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hεq : iterR Sε (p ^ h) = Sε)
    (hπε : ∀ i, (Sπ i).subst Sε = (Sε i).subst Sπ)
    (hpε : ∀ i, (Sp i).subst Sε = (Sε i).subst Sp)
    (hpπ : ∀ i, (Sp i).subst Sπ = (Sπ i).subst Sp)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) =
      if j = i then (p : New.valRingCp p) else 0)
    -- (I) the root of unity
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    -- (I) the generators, over the integers of `ℂ_[p]`, homogeneous for the limit endomorphism
    {hgen : Fin h → MvPowerSeries ι (New.valRingCp p)}
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    (hhom : ∀ s : Fin h,
      (mapFam hgen s).subst (mapFam Sε) = C (ζ ^ p ^ (s : ℕ)) * mapFam hgen s)
    -- (II-a) the eigenbasis of the tangent space
    {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix ι κ ℂ_[p]} {W : Matrix κ ι ℂ_[p]}
    (hVW : V * W = 1) (hWV : W * V = 1) {lab : κ → Option (Fin h)} {θ : κ → ℂ_[p]}
    (hεV : jac (mapFam Sε) * V =
      V * Matrix.diagonal (EigenbasisFacts.eig ζ (fun s : Fin h ↦ p ^ (s : ℕ)) lab))
    (hπV : jac (mapFam Sπ) * V = V * Matrix.diagonal θ)
    (hcard : ∀ s : Fin h, (Finset.univ.filter fun k ↦ lab k = some s).card = d s)
    (hθ : ∀ k, lab k ≠ none → ‖θ k‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    -- (II-b) the cotangent presentation of the kernel
    {𝒩 : Set (Matrix ι ι ℂ_[p])}
    (hK1 : ∀ ℓ : ι → ℂ_[p], (∀ z, ‖ℓ z‖ ≤ 1) → ∃ c : Fin h → ℂ_[p], (∀ s, ‖c s‖ ≤ 1) ∧
      ∃ (m : ℕ) (n : Fin m → Matrix ι ι ℂ_[p]) (ℓs : Fin m → ι → ℂ_[p]), (∀ j, n j ∈ 𝒩) ∧
        (∀ j z, ‖ℓs j z‖ ≤ 1) ∧
        ℓ = ∑ s, c s • grad (mapFam hgen s) + ∑ j, ℓs j ᵥ* n j)
    (hK2 : ∀ n ∈ 𝒩, ∀ s : Fin h, ∃ B : Matrix ι ι ℂ_[p], (∀ i j, ‖B i j‖ ≤ 1) ∧
      n * CyclicBasis.proj (jac (mapFam Sε)) ζ (p ^ h) (p ^ (s : ℕ)) =
        B * CyclicBasis.proj (jac (mapFam Sε)) ζ (p ^ h) (p ^ (s : ℕ)) * jac (mapFam Sπ))
    -- (I) the character, over the integers of `ℂ_[p]`
    {χ : MvPowerSeries ι (New.valRingCp p)} (hχ0 : constantCoeff χ = 1)
    (hχp : χ.subst Sp = χ ^ p)
    -- (III) the point
    {ξ : ι → ℂ_[p]} (hξ : ∀ z, ‖ξ z‖ < 1) (hξπ : ∀ i, eval ξ (mapFam Sπ i) = 0)
    (hξε : ∀ i, eval ξ (iter (mapFam Sε) (p ^ h - 1) i) = ξ i)
    (hxs : ∀ s : Fin h, 0 < d s → ‖eval ξ (mapFam hgen s)‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ)))
    {ζp : ℂ_[p]} (hζp1 : ζp ≠ 1) (hζpp : ζp ^ p = 1)
    (hχξ : eval ξ (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) χ) = ζp)
    -- the column of the eigenbasis
    (k : κ) (s : Fin h) (hk : lab k = some s) :
    ‖∑ z, coeff (Finsupp.single z 1)
        (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) χ) * V z k‖ =
      ‖∑ z, coeff (Finsupp.single z 1) (mapFam hgen s) * V z k‖ *
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          ((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ))) := by
  obtain ⟨ϖ, hϖ⟩ := exists_varpi p
  obtain ⟨π0, hπ⟩ := exists_pi0 p hram
  have hεq' : iter (mapFam Sε) (p ^ h) = mapFam Sε := by
    rw [← iter_mapFam hSε0, hεq]
  have hSplin' : ∀ i j, coeff (Finsupp.single j 1) (mapFam Sp i) =
      if j = i then (p : ℂ_[p]) else 0 := by
    intro i j
    rw [mapFam_apply, coeff_map, hSplin i j]
    split_ifs
    · exact map_natCast _ p
    · exact map_zero _
  have hχp' : (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) χ).subst (mapFam Sp) =
      MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) χ ^ p := by
    rw [← map_subst_mapFam hSp0, hχp, map_pow]
  exact CharacterValuationOfEigenbasis.norm_dlog_character_of_eigenbasis hh hram (norm_p p) hϖ hπ
    (fun i ↦ norm_coeff_map_le_one (Sε i)) (fun i ↦ constantCoeff_map_eq_zero (hSε0 i))
    (fun i ↦ norm_coeff_map_le_one (Sπ i)) (fun i ↦ constantCoeff_map_eq_zero (hSπ0 i))
    (fun i ↦ norm_coeff_map_le_one (Sp i)) (fun i ↦ constantCoeff_map_eq_zero (hSp0 i))
    hεq' (subst_mapFam_comm hSε0 hSπ0 hπε) (subst_mapFam_comm hSε0 hSp0 hpε)
    (subst_mapFam_comm hSπ0 hSp0 hpπ) hSplin' hζ
    (fun s ↦ norm_coeff_map_le_one (hgen s)) (fun s ↦ constantCoeff_map_eq_zero (hgen0 s))
    hhom hVW hWV hεV hπV hcard (fun k hk' ↦ (hθ k hk').trans hπ.symm) hK1 hK2
    (norm_coeff_map_le_one χ) (constantCoeff_map_eq_one hχ0) hχp' hξ hξπ hξε hxs hζp1 hζpp hχξ
    k s hk

end Main

end Tate.CpCharacterValuation
