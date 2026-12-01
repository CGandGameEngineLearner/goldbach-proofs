import Lib.GroupScheme.Tate.CharacterValuationOfEigenbasis
import Lib.GroupScheme.Tate.TowerCharacter
import Lib.GroupScheme.Tate.CharacterValuation
import Lib.GroupScheme.Tate.CarryWeightMinimum
import Lib.GroupScheme.Tate.Evaluation
import Mathlib

/-!
# The valuation of the defect at a kernel point (node H1.G4, step B)

This file deduces, from equation (5) of `h1-full-proof-audit.md` §3
(`Tate.CharacterValuationOfEigenbasis.norm_dlog_character_of_eigenbasis`) and the character of a
tower (`Tate.TowerCharacter.exists_tower_character`), the valuation of the pairing of the linear
coefficients of the first cube unit of a tower with a column of an eigenbasis of the tangent
space.

## Dictionary

* `Vt m` is the cube unit `V(x; y_m) = P(x, [p] y_m) / P(x, y_m) ^ p` at the `m`-th point of a
  tower `[p] y_(m+1) = y_m` above a kernel point `y_1` of the conjugate prime, and
  `Tt m = V(y_m; x)`; both are series in `x` alone.
* The hypothesis `hN` (`eval ξ (Vt 1) ≠ eval ξ (Tt 1)`) says that the commutator (Weil) pairing
  of the two kernel points is not `1`.
* The conclusion is the valuation of the defect
  `D_j(y_1) = -∑ z, coeff (single z 1) (Vt 1) * v z`, the unit of the kernel congruence (8) of
  `h1-full-proof-audit.md` §5. It is obtained here from equation (5), instead of from the
  extension by the additive group.

## Main results

* `norm_eq_of_norm_sub_lt`: in an ultrametric normed field, an element whose difference from `a`
  has norm `< ‖a‖` has the norm of `a`.
* `norm_dlog_of_congruent_character`: if the linear coefficients of a series `ψ` are congruent
  modulo `p` to those of the character `χ` of equation (5), and the column `k` with the label
  `some s` is integral with `⟨d h_s, v⟩` a unit, then `‖⟨dψ, v⟩‖ = p ^ (-(1 / (p - 1) - ρ_s))`.
* `norm_dlog_tower`: the same conclusion for `ψ = Vt 1`, the first cube unit of a tower, the
  character being the one constructed from the tower.
-/

open MvPowerSeries Matrix

open Tate.FormalInverse Tate.MarkedParameters Tate.Evaluation Tate.LeadingCoefficient
  Tate.CarryWeightMinimum Tate.MarkedCharacterValuation Tate.ParamsJacobian

open Tate.LimitEndomorphism (iter constantCoeff_iter)

namespace Tate.TowerUnit

/-- The ultrametric "isosceles" principle: an element `x` whose difference from `a` has norm
`< ‖a‖` has the norm of `a`. -/
theorem norm_eq_of_norm_sub_lt {K : Type*} [NormedField K] [IsUltrametricDist K] {x a : K}
    (hxa : ‖x - a‖ < ‖a‖) : ‖x‖ = ‖a‖ := by
  refine le_antisymm ?_ ?_
  · have h := IsUltrametricDist.norm_add_le_max (x - a) a
    rw [sub_add_cancel] at h
    exact h.trans (max_le hxa.le le_rfl)
  · by_contra hlt
    have h := IsUltrametricDist.norm_add_le_max (a - x) x
    rw [sub_add_cancel, norm_sub_rev] at h
    exact absurd (h.trans_lt (max_lt hxa (not_le.mp hlt))) (lt_irrefl _)

section Main

variable {K : Type*} [NormedField K] {ι : Type*} {h : ℕ} {d : ℕ → ℕ} {p ram : ℕ}
  [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [hp : Fact p.Prime]

/-- **The valuation of the pairing for a series congruent to the character.** In the situation
of equation (5) (`Tate.CharacterValuationOfEigenbasis.norm_dlog_character_of_eigenbasis`, all of
whose hypotheses are assumed), let `ψ` be a series whose linear coefficients are congruent to
those of the character `χ` modulo `p`, and let `k` be a column of the eigenbasis `V` with the
label `some s` which is integral and on which the differential of the generator `hgen s` is a
unit. Then the pairing of the linear coefficients of `ψ` with the column has the norm
`p ^ (-(1 / (p - 1) - ρ s))`. -/
theorem norm_dlog_of_congruent_character (hh : 0 < h) (hram : 0 < ram)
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
    (k : κ) (s : Fin h) (hk : lab k = some s)
    -- the series congruent to the character
    {ψ : MvPowerSeries ι K}
    (hψ : ∀ z, ‖coeff (Finsupp.single z 1) χ - coeff (Finsupp.single z 1) ψ‖ ≤ ‖(p : K)‖)
    -- the column is integral and the differential of the generator is a unit on it
    (hVk : ∀ z, ‖V z k‖ ≤ 1)
    (hgk : ‖∑ z, coeff (Finsupp.single z 1) (hgen s) * V z k‖ = 1) :
    ‖∑ z, coeff (Finsupp.single z 1) ψ * V z k‖ =
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
        ((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ))) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hp2' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  -- equation (5)
  have h5 := CharacterValuationOfEigenbasis.norm_dlog_character_of_eigenbasis hh hram hpK hϖ hπ
    hSε hSε0 hSπ hSπ0 hSp hSp0 hεq hπε hpε hpπ hSplin hζ hgen1 hgen0 hhom hVW hWV hεV hπV hcard
    hθ hK1 hK2 hχ1 hχ0 hχp hξ hξπ hξε hxs hζp1 hζpp hχξ k s hk
  rw [hgk, one_mul] at h5
  -- the row is occupied, so its radius is positive
  have hd : 0 < d s := by
    rw [← hcard s]
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  have hρ : (0 : ℝ) < ((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ) :=
    Rat.cast_pos.mpr (CharacterValuation.radius_pos hp2 _ (rowCost_nonneg d ram) s.isLt
      ((rowCost_pos_iff d hram _).mp hd))
  have hle : 1 / ((p : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  -- the norm of `p` is smaller than the value of equation (5)
  have hlt : ‖(p : K)‖ < (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
      ((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ))) := by
    rw [hpK, ← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
  -- the difference of the two pairings is divisible by `p`
  have hdiff : ‖∑ z, coeff (Finsupp.single z 1) ψ * V z k -
      ∑ z, coeff (Finsupp.single z 1) χ * V z k‖ ≤ ‖(p : K)‖ := by
    rw [← Finset.sum_sub_distrib]
    refine LimitEndomorphism.norm_sum_le_of_le (norm_nonneg _) _ fun z _ ↦ ?_
    rw [← sub_mul, norm_mul, norm_sub_rev]
    exact (mul_le_mul (hψ z) (hVk z) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  rw [← h5]
  exact norm_eq_of_norm_sub_lt (hdiff.trans_lt (hlt.trans_eq h5.symm))

/-- **The valuation of the defect at a kernel point.** In the situation of equation (5), without
the character, let `Vt`, `Tt` be two sequences of integral series with constant term `1` such
that `Tt 0 = 1` and `(Vt (m + 1)).subst Sp * Tt (m + 1) ^ p = Vt (m + 1) ^ p * Tt m` for all `m`
(the cube units of a tower of torsion points). Suppose that the family `Sp` vanishes at the
point `ξ` (the point is in the kernel of `[p]`), and that the values of `Vt 1` and `Tt 1` at `ξ`
are different (the pairing of the two kernel points is not `1`). Let `k` be a column of the
eigenbasis `V` with the label `some s` which is integral and on which the differential of the
generator `hgen s` is a unit. Then the pairing of the linear coefficients of `Vt 1` with the
column has the norm `p ^ (-(1 / (p - 1) - ρ s))`. -/
theorem norm_dlog_tower (hh : 0 < h) (hram : 0 < ram)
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
    -- the tower
    {Vt Tt : ℕ → MvPowerSeries ι K}
    (hVt : ∀ m a, ‖coeff a (Vt m)‖ ≤ 1) (hVt0 : ∀ m, constantCoeff (Vt m) = 1)
    (hTt : ∀ m a, ‖coeff a (Tt m)‖ ≤ 1) (hTt0 : ∀ m, constantCoeff (Tt m) = 1)
    (hTtz : Tt 0 = 1)
    (hrel : ∀ m, (Vt (m + 1)).subst Sp * Tt (m + 1) ^ p = Vt (m + 1) ^ p * Tt m)
    -- (III) the point
    {ξ : ι → K} (hξ : ∀ z, ‖ξ z‖ < 1) (hξπ : ∀ i, eval ξ (Sπ i) = 0)
    (hξε : ∀ i, eval ξ (iter Sε (p ^ h - 1) i) = ξ i)
    (hxs : ∀ s : Fin h, 0 < d s → ‖eval ξ (hgen s)‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ)))
    -- the point is in the kernel of `[p]`, and the pairing is not trivial
    (hξp : ∀ i, eval ξ (Sp i) = 0) (hN : eval ξ (Vt 1) ≠ eval ξ (Tt 1))
    -- the column of the eigenbasis
    (k : κ) (s : Fin h) (hk : lab k = some s)
    -- the column is integral and the differential of the generator is a unit on it
    (hVk : ∀ z, ‖V z k‖ ≤ 1)
    (hgk : ‖∑ z, coeff (Finsupp.single z 1) (hgen s) * V z k‖ = 1) :
    ‖∑ z, coeff (Finsupp.single z 1) (Vt 1) * V z k‖ =
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
        ((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ))) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hpK1 : ‖(p : K)‖ < 1 := by
    rw [hpK]
    exact inv_lt_one_of_one_lt₀ hp1
  obtain ⟨χ, hχ1, hχ0, hχp, hχV, hχξ⟩ :=
    TowerCharacter.exists_tower_character p hpK1 hSp hSp0 hVt hVt0 hTt hTt0 hTtz hrel
  obtain ⟨hmul, hpow⟩ := hχξ ξ hξ hξp
  have hne : eval ξ χ ≠ 1 := fun h1 ↦ by
    rw [h1, one_mul] at hmul
    exact hN hmul.symm
  exact norm_dlog_of_congruent_character hh hram hpK hϖ hπ hSε hSε0 hSπ hSπ0 hSp hSp0 hεq hπε
    hpε hpπ hSplin hζ hgen1 hgen0 hhom hVW hWV hεV hπV hcard hθ hK1 hK2 hχ1 hχ0 hχp hξ hξπ hξε
    hxs hne hpow rfl k s hk hχV hVk hgk

end Main

end Tate.TowerUnit
