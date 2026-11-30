import Lib.GroupScheme.Tate.ScaledMulPi
import Lib.GroupScheme.Tate.ScaledEndomorphisms
import Lib.GroupScheme.Tate.LeadingCoefficient
import Lib.GroupScheme.Tate.CharacterCongruence
import Lib.GroupScheme.Tate.ResidueArtinSchreier
import Lib.GroupScheme.Tate.OccupiedRows
import Lib.GroupScheme.Tate.RescaleSubst
import Lib.GroupScheme.Tate.CarryWeightMinimum
import Lib.GroupScheme.Tate.Evaluation
import Mathlib

/-!
# The valuations of the linear coefficients of an integral multiplicative series (node H1.R)

Source: `h1-full-proof-audit.md`, §3, equation (5) before the pairing with the eigenvector, by the
route without logarithm.

Setting: `p` a prime number, `h ≥ 1` rows of lengths `d s`, ramification index `ram ≥ 1`, radii
`ρ = radius p h (d / ram)`, an ultrametric normed field `K` with `‖p‖ = p⁻¹`, an element `ϖ` with
`ϖ ^ (p - 1) = -p`, and `π0` of norm `p ^ (-1 / ram)`. The families `P` and `G` are the coordinate
series of the endomorphisms `[π]` and `[p]` in the marked parameters `X_(s,i)`, and `χ` is an
integral series with constant term one and `χ ∘ [p] = χ ^ p`. The point `ξ` is a `π`-torsion
point with coordinates `ξ_(s,0)` of norm `p ^ (-ρ s)` and `ξ_(s,i) = 0` for `i > 0`, at which `χ`
takes the value `ζ`, a `p`-th root of unity other than one.

* `norm_linear_coeff_character` (the main theorem): the coefficient of `X_(s,0)` in `χ` has norm
  `p ^ (-(1 / (p - 1) - ρ s))`, and the coefficient of `X_(s,i)`, `i > 0`, has norm below
  `p ^ (-(1 / (p - 1) - ρ s - i / ram))`.

The proof assembles the files of this directory:

* `norm_coeff_lead` (step 2): the leading non-linear coefficient of `[π]` at the last coordinate
  of an occupied row is a unit (`Tate.LeadingCoefficient`).
* `W_shape` (step 3): modulo the maximal ideal, the scaled `[p] = p · W` has, beyond its linear
  part, only the monomials `Y_(prev s,0) ^ (p ^ g)` at the coordinates `(s, 0)`
  (`Tate.ScaledEndomorphisms`).
* `one_add_pow_eq` (step 4): the functional equation of the scaled character.
* `norm_linear_coeff_of_scaled` (steps 5–9): the congruence (4) of `Tate.CharacterCongruence`,
  the Artin–Schreier step of `Tate.ResidueArtinSchreier`, and the exclusion of the case in
  which `ψ` vanishes modulo the maximal ideal, by the value `ζ` at the torsion point.
* `radius_pos`, `norm_lam_lt_one`, `norm_lt_of_hasSum`, `norm_p_le_norm_sub_one_pow`,
  `norm_varpi`: auxiliary statements.
-/

open Finset MvPowerSeries

open Tate.CarryWeightMinimum Tate.LeadingCoefficient Tate.ScaledMulPi Tate.ScaledEndomorphisms
  Tate.RescaleSubst Tate.OccupiedRows Tate.CharacterCongruence

namespace Tate.CharacterValuation

/-! ### Auxiliary statements -/

/-- The radius of an index `i < h` with positive marking is positive, when the marking is
non-negative: the term `a = h - 1` of the defining sum is `b i`. -/
theorem radius_pos {p h : ℕ} (hp : 2 ≤ p) (b : ℕ → ℚ) (hb : ∀ k, 0 ≤ b k) {i : ℕ} (hi : i < h)
    (hbi : 0 < b i) : 0 < New.CarryWeight.radius p h b i := by
  have hh : 0 < h := by omega
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hp0 : (0 : ℚ) ≤ (p : ℚ) := by linarith
  unfold New.CarryWeight.radius
  refine div_pos ?_ (sub_pos.mpr (one_lt_pow₀ hp1 hh.ne'))
  have hterm : (p : ℚ) ^ (h - 1 - (h - 1)) * b ((i + (h - 1) + 1) % h) = b i := by
    have h1 : i + (h - 1) + 1 = i + h := by omega
    rw [Nat.sub_self, pow_zero, one_mul, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hle := Finset.single_le_sum (f := fun a ↦ (p : ℚ) ^ (h - 1 - a) * b ((i + a + 1) % h))
    (fun a _ ↦ mul_nonneg (pow_nonneg hp0 _) (hb _))
    (Finset.mem_range.mpr (by omega : h - 1 < h))
  exact lt_of_lt_of_le hbi (le_of_eq_of_le hterm.symm hle)

/-- The scaling factor of a coordinate has norm below one. -/
theorem norm_lam_lt_one {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K] (hp : 2 ≤ p)
    (hram : 0 < ram) {t : ℕ → K} {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (x : Coord h d) : ‖lam t π0 x‖ < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  rw [norm_lam hp hπ ht]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr (Rat.cast_pos.mpr
    (add_pos_of_pos_of_nonneg (radius_pos hp _ (rowCost_nonneg d ram) x.1.isLt
      ((rowCost_pos_iff d hram _).mp (Fin.pos x.2)))
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg zero_le_one (Nat.cast_nonneg _))))))

/-- In an ultrametric normed field, a non-zero sum of a family whose terms have norm below `ρ`
has norm below `ρ`. -/
theorem norm_lt_of_hasSum {K : Type*} [NormedField K] [IsUltrametricDist K] {ι : Type*}
    {u : ι → K} {L : K} (hL : L ≠ 0) (hsum : HasSum u L) {ρ : ℝ} (hρ : 0 < ρ)
    (hlt : ∀ a, ‖u a‖ < ρ) : ‖L‖ < ρ := by
  classical
  obtain ⟨s₀, hs₀⟩ := (Metric.tendsto_atTop.mp hsum) ‖L‖ (norm_pos_iff.mpr hL)
  have h1 := hs₀ s₀ le_rfl
  rw [dist_eq_norm, norm_sub_rev] at h1
  have h2 := norm_sum_lt s₀ u hρ fun a _ ↦ hlt a
  have h3 := IsUltrametricDist.norm_add_le_max (L - ∑ b ∈ s₀, u b) (∑ b ∈ s₀, u b)
  rw [sub_add_cancel] at h3
  rcases le_max_iff.mp h3 with h4 | h4
  · exact absurd h1 (not_lt.mpr h4)
  · exact h4.trans_lt h2

/-- For a `p`-th root of unity `ζ ≠ 1`, `p` prime, in an ultrametric normed field:
`‖p‖ ≤ ‖ζ - 1‖ ^ (p - 1)`, since `p = ∏ k, (1 - ζ ^ k)` over `1 ≤ k < p` and `1 - ζ` divides
`1 - ζ ^ k` with a quotient of norm at most one. -/
theorem norm_p_le_norm_sub_one_pow {K : Type*} [NormedField K] [IsUltrametricDist K] {p : ℕ}
    (hp : p.Prime) {ζ : K} (hζ1 : ζ ≠ 1) (hζp : ζ ^ p = 1) :
    ‖(p : K)‖ ≤ ‖ζ - 1‖ ^ (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hprim : IsPrimitiveRoot ζ p := IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hζp hζ1)
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have hprod := hprim.prod_one_sub_pow_eq_order
  have hζn : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ (n + 1) = 1 := by rw [← norm_pow, hζp, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero n)).mp h1
  have hk : ∀ k : ℕ, ‖1 - ζ ^ k‖ ≤ ‖ζ - 1‖ := by
    intro k
    have h1 : 1 - ζ ^ k = -((∑ i ∈ range k, ζ ^ i) * (ζ - 1)) := by
      rw [geom_sum_mul]
      ring
    have h2 : ‖∑ i ∈ range k, ζ ^ i‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ by
        rw [norm_pow, hζn, one_pow]
    rw [h1, norm_neg, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h2
  have hcast : ((n + 1 : ℕ) : K) = ∏ k ∈ range n, (1 - ζ ^ (k + 1)) := by
    rw [hprod]
    push_cast
    rfl
  rw [hcast, norm_prod, Nat.add_sub_cancel]
  calc ∏ k ∈ range n, ‖1 - ζ ^ (k + 1)‖ ≤ ∏ _k ∈ range n, ‖ζ - 1‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hk (k + 1)
    _ = ‖ζ - 1‖ ^ n := by rw [Finset.prod_const, Finset.card_range]

/-- If `‖p‖ = p⁻¹` and `ϖ ^ (p - 1) = -p`, then `‖ϖ‖ = p ^ (-(1 / (p - 1)))`. -/
theorem norm_varpi {K : Type*} [NormedField K] {p : ℕ} (hp : 2 ≤ p)
    (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K)) :
    ‖ϖ‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hne : p - 1 ≠ 0 := by omega
  rw [← Real.pow_rpow_inv_natCast (norm_nonneg ϖ) hne, norm_pow_eq hϖ, hpK, ← Real.rpow_neg_one,
    ← Real.rpow_mul hp0.le]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ p)]
  push_cast
  ring

/-! ### Step 2: the leading coefficients of `[π]` -/

/-- **The leading coefficients are units.** Let `x` be the last coordinate of the occupied row
`s`. The coefficient of `X_(prev s,0) ^ (p ^ gap s)` in the coordinate series `P x` of `[π]` has
norm one, because `P x` vanishes at the torsion point `ξ`. -/
theorem norm_coeff_lead {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K]
    [IsUltrametricDist K] (hp : 2 ≤ p) (hh : 0 < h) (hram : 0 < ram)
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {P : Coord h d → MvPowerSeries (Coord h d) K}
    (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1) (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (ξ : Coord h d → K)
    (hξ : ∀ x : Coord h d, (x.2 : ℕ) = 0 → ‖ξ x‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) : ℚ) : ℝ)))
    (hξ0 : ∀ x : Coord h d, (x.2 : ℕ) ≠ 0 → ξ x = 0)
    (hPξ : ∀ x : Coord h d, (x.2 : ℕ) + 1 = d x.1 →
      HasSum (fun a : Coord h d →₀ ℕ ↦ coeff a (P x) * a.prod fun y n ↦ ξ y ^ n) 0)
    (s : Occ h d) (x : Coord h d) (hxj : (x.1 : ℕ) = s.1) (hx2 : (x.2 : ℕ) + 1 = d s.1) :
    ‖coeff (Finsupp.single (top (prevPerm s)) (p ^ gap s)) (P x)‖ = 1 := by
  obtain ⟨hg1, hgh, hd0, hun⟩ := gap_spec s
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨ξ', hξ'⟩ : ∃ ξ' : ℕ → ℕ → K, ∀ r i, ξ' r i =
      if hr : r < h then if hi : i < d r then ξ ⟨⟨r, hr⟩, ⟨i, hi⟩⟩ else 0 else 0 :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hξy : ∀ y : Coord h d, ξ' (y.1 : ℕ) (y.2 : ℕ) = ξ y := by
    intro y
    rw [hξ', dite_eq_left y.1.isLt, dite_eq_left y.2.isLt]
  have hx2' : (x.2 : ℕ) + 1 = d x.1 := hx2.trans (congrArg d hxj).symm
  have hlin : ‖coeff (Finsupp.single (coord d s.1.isLt s.2) 1) (P x)‖ =
      (p : ℝ) ^ (-(rowCost d ram (s.1 : ℕ) : ℝ)) := by
    have h1 : ‖coeff (Finsupp.single (coord d s.1.isLt s.2) 1) (P x)‖ = ‖π0‖ ^ (d x.1 - 0) :=
      hlast0 x (coord d s.1.isLt s.2) hx2' hxj.symm rfl
    rw [h1, Nat.sub_zero, hxj, hπ, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    congr 1
    unfold rowCost
    push_cast
    ring
  exact norm_coef_pow_prev_eq_one hp hh hram s.1.isLt s.2 hg1 hgh hd0 hun ξ'
    (fun r hr hd ↦ by
      rw [hξ', dite_eq_left hr, dite_eq_left hd]
      exact hξ _ rfl)
    (fun r i hi ↦ by
      rw [hξ']
      split_ifs with h1 h2
      · exact hξ0 _ (Nat.pos_iff_ne_zero.mp hi)
      · rfl
      · rfl)
    (fun a ↦ coeff a (P x)) (hPint x)
    (fun a ha ↦ by
      have h1 := hPchar x a ha
      rwa [hxj] at h1)
    ((coeff_zero_eq_constantCoeff_apply _).trans (hPconst x)) hlin
    (by simpa only [hξy] using hPξ x hx2')

/-! ### Step 3: the shape of the scaled `[p]` modulo the maximal ideal -/

/-- **The shape of `W`.** Write the scaled `[p]` as `c · W`. A coefficient of degree at least two
of `W x` has norm below one, unless `x = (s, 0)` for an occupied row `s` and the monomial is
`Y_(prev s,0) ^ (p ^ gap s)`; and that coefficient has norm one, when the leading coefficients of
`[π]` are units. -/
theorem W_shape {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]
    (hp : 2 ≤ p) (hh : 0 < h) (hram : 0 < ram) {t : ℕ → K} {π0 c : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : c ≠ 0) (hc : ‖c‖ ≤ ‖π0‖)
    {P G : Coord h d → MvPowerSeries (Coord h d) K} (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1)
    (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then c else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G)
    (hlead : ∀ (s : Occ h d) (x : Coord h d), (x.1 : ℕ) = s.1 → (x.2 : ℕ) + 1 = d s.1 →
      ‖coeff (Finsupp.single (top (prevPerm s)) (p ^ gap s)) (P x)‖ = 1) :
    (∀ (x : Coord h d) (a : Coord h d →₀ ℕ), 2 ≤ a.degree →
      (∀ s : Occ h d, ¬ (x = top s ∧ a = Finsupp.single (top (prevPerm s)) (p ^ gap s))) →
        ‖coeff a (W t π0 c G x)‖ < 1) ∧
      ∀ s : Occ h d,
        ‖coeff (Finsupp.single (top (prevPerm s)) (p ^ gap s)) (W t π0 c G (top s))‖ = 1 := by
  refine ⟨fun x a ha hne ↦ ?_, fun s ↦ ?_⟩
  · by_cases hx : (x.2 : ℕ) = 0
    · obtain ⟨s, rfl⟩ := (mem_range_top_iff x).mpr hx
      obtain ⟨hg1, hgh, hd0, hun⟩ := gap_spec s
      exact norm_coeff_W_lt_one_of_ne hp hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
        hlast0 hGint hGconst hGchar hGlin hcomm s.2 hg1 hgh hd0 hun (top s) rfl rfl a ha
        fun heq ↦ hne s ⟨rfl, heq⟩
    · exact norm_coeff_W_lt_one_of_ne_zero hp hh hram hπ ht hc0 hc hPint hPconst hPchar hshift
        hlast hlast0 hGint hGconst hGchar hGlin hcomm x a ha hx
  · obtain ⟨hg1, hgh, hd0, hun⟩ := gap_spec s
    have hds := s.2
    have hlt : d s.1 - 1 < d (top s).1 := by
      change d s.1 - 1 < d s.1
      omega
    have hx1 : ((inRow (top s) (d s.1 - 1)).1 : ℕ) = s.1 := inRow_fst _ _
    have hx2 : ((inRow (top s) (d s.1 - 1)).2 : ℕ) + 1 = d s.1 := by
      rw [inRow_snd _ hlt]
      omega
    exact norm_coeff_W_pow_prev hp hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
      hlast0 hGint hGconst hGchar hGlin hcomm hg1 hgh hd0 hun (top s) rfl rfl
      (inRow (top s) (d s.1 - 1)) hx1 hx2 (hlead s _ hx1 hx2)

/-! ### Step 4: the functional equation of the scaled character -/

/-- **The functional equation in the scaled variables.** If `χ ∘ G = χ ^ p` and the scaled family
of `G` is `c · W`, then `f = rescale lam χ - 1` satisfies `(1 + f) ^ p = 1 + f ∘ (c · W)`. -/
theorem one_add_pow_eq {σ : Type*} [Finite σ] {K : Type*} [Field K] {p : ℕ} {lam : σ → K}
    (hlam : ∀ x, lam x ≠ 0) {G W : σ → MvPowerSeries σ K}
    (hG : ∀ x, constantCoeff (G x) = 0) (hW0 : ∀ x, constantCoeff (W x) = 0) (c : K)
    (hGW : ∀ x, scaledFam lam G x = C c * W x) {χ : MvPowerSeries σ K}
    (hχ : χ.subst G = χ ^ p) :
    (1 + (rescale lam χ - 1)) ^ p = 1 + (rescale lam χ - 1).subst fun x ↦ C c * W x := by
  have ha : HasSubst (fun x ↦ C c * W x) :=
    hasSubst_of_constantCoeff_zero fun x ↦ by rw [map_mul, hW0, mul_zero]
  have hfam : scaledFam lam G = fun x ↦ C c * W x := funext hGW
  have h1 : (1 : MvPowerSeries σ K).subst (fun x ↦ C c * W x) = 1 := by
    rw [← coe_substAlgHom ha, map_one]
  rw [subst_sub ha, h1, add_sub_cancel, add_sub_cancel, ← map_pow, ← hχ,
    rescale_subst_eq hlam hG, hfam]

/-! ### Steps 5–9: the linear coefficients in the scaled coordinates -/

/-- **The linear coefficients of a character, in abstract scaled coordinates.** Let `lam` be a
family of non-zero scalars of norm below one, `G` a family of series whose scaled family is
`p · W` with `W` integral, `W x ≡ X x` modulo degree two and, modulo the maximal ideal, only the
further monomials `X (top (prev s)) ^ (p ^ g s)` at `x = top s`, with unit coefficients, where
`prev` is a cyclic permutation. Let `χ` be an integral series with constant term one and
`χ ∘ G = χ ^ p`, which at a point `ξ` with `ξ = lam` on the range of `top` and `ξ = 0` elsewhere
takes the value `ζ ≠ 1` with `ζ ^ p = 1`. Then the coefficient of `X x` in `χ` has norm
`‖ϖ‖ / ‖lam x‖` for `x` in the range of `top`, and norm below `‖ϖ‖ / ‖lam x‖` otherwise. -/
theorem norm_linear_coeff_of_scaled {σ : Type*} [Fintype σ] [DecidableEq σ] {K : Type*}
    [NormedField K] [IsUltrametricDist K] {p : ℕ} [hp : Fact p.Prime] (hpK : ‖(p : K)‖ < 1)
    (hp0 : (p : K) ≠ 0) {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K))
    {lam : σ → K} (hlam0 : ∀ x, lam x ≠ 0) (hlam1 : ∀ x, ‖lam x‖ < 1)
    {G W : σ → MvPowerSeries σ K} (hG0 : ∀ x, constantCoeff (G x) = 0)
    (hGW : ∀ x, scaledFam lam G x = C (p : K) * W x)
    (hW : ∀ x a, ‖coeff a (W x)‖ ≤ 1) (hW0 : ∀ x, constantCoeff (W x) = 0)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0)
    {S : Type*} {top : S → σ} (htop : Function.Injective top)
    {prev : Equiv.Perm S} (hcyc : ∀ s t : S, ∃ m : ℕ, prev^[m] s = t)
    {g : S → ℕ} (hg : ∀ s, 1 ≤ g s)
    (hWlt : ∀ x a, 2 ≤ a.degree →
      (∀ s, ¬ (x = top s ∧ a = Finsupp.single (top (prev s)) (p ^ g s))) →
      ‖coeff a (W x)‖ < 1)
    (hWeq : ∀ s, ‖coeff (Finsupp.single (top (prev s)) (p ^ g s)) (W (top s))‖ = 1)
    {χ : MvPowerSeries σ K} (hχint : ∀ a, ‖coeff a χ‖ ≤ 1) (hχ0 : constantCoeff χ = 1)
    (hχ : χ.subst G = χ ^ p)
    (ξ : σ → K) (hξtop : ∀ x ∈ Set.range top, ξ x = lam x)
    (hξ0 : ∀ x, x ∉ Set.range top → ξ x = 0)
    {ζ : K} (hζ1 : ζ ≠ 1) (hζp : ζ ^ p = 1)
    (hχξ : HasSum (fun a : σ →₀ ℕ ↦ coeff a χ * a.prod fun y n ↦ ξ y ^ n) ζ) :
    (∀ x ∈ Set.range top, ‖coeff (Finsupp.single x 1) χ‖ = ‖ϖ‖ / ‖lam x‖) ∧
      ∀ x, x ∉ Set.range top → ‖coeff (Finsupp.single x 1) χ‖ < ‖ϖ‖ / ‖lam x‖ := by
  have hϖ0 : ϖ ≠ 0 := ne_zero_of_pow_eq hp.out hp0 hϖ
  have hϖ1 : ‖ϖ‖ < 1 := norm_lt_one hpK hϖ
  have hϖpos : 0 < ‖ϖ‖ := norm_pos_iff.mpr hϖ0
  -- the series `f = rescale lam χ - 1`
  have hcf : ∀ a : σ →₀ ℕ, a ≠ 0 → coeff a (rescale lam χ - 1) =
      (a.prod fun y n ↦ lam y ^ n) * coeff a χ := by
    intro a ha
    rw [map_sub, coeff_rescale, coeff_one, ite_eq_right ha, sub_zero]
  have hf0 : constantCoeff (rescale lam χ - 1) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_rescale, coeff_one, ite_eq_left rfl,
      Finsupp.prod_zero_index, one_mul, coeff_zero_eq_constantCoeff_apply, hχ0, sub_self]
  have hf : ∀ a, ‖coeff a (rescale lam χ - 1)‖ ≤ 1 := by
    intro a
    by_cases ha : a = 0
    · rw [ha, coeff_zero_eq_constantCoeff_apply, hf0, norm_zero]
      exact zero_le_one
    · rw [hcf a ha, norm_mul]
      exact (mul_le_mul ((Tate.Evaluation.norm_monomial_le (fun x ↦ (hlam1 x).le) a).trans_eq
        (one_pow _)) (hχint a) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hfe := one_add_pow_eq hlam0 hG0 hW0 (p : K) hGW hχ
  -- the series `ψ = ϖ⁻¹ · f` and the congruence (4)
  obtain ⟨hψ, h4⟩ := norm_coeff_psi_sub_pow_sub_le hp.out hp0 hϖ hf hf0 hW hW0 hW1 hfe
  have hψ0 : constantCoeff (C ϖ⁻¹ * (rescale lam χ - 1)) = 0 := by
    rw [map_mul, hf0, mul_zero]
  have hnψ : ∀ a : σ →₀ ℕ, a ≠ 0 → ‖coeff a χ * a.prod fun y n ↦ lam y ^ n‖ =
      ‖ϖ‖ * ‖coeff a (C ϖ⁻¹ * (rescale lam χ - 1))‖ := by
    intro a ha
    rw [← norm_mul, coeff_C_mul, hcf a ha, mul_inv_cancel_left₀ hϖ0, mul_comm]
  -- `ψ` has finitely many coefficients of norm one
  have hfin : {a : σ →₀ ℕ | ‖coeff a (C ϖ⁻¹ * (rescale lam χ - 1))‖ = 1}.Finite := by
    have hev : ∀ᶠ a in Filter.cofinite, ‖Tate.Evaluation.term lam χ a‖ < ‖ϖ‖ :=
      (Metric.tendsto_nhds.mp (Tate.Evaluation.tendsto_term hχint hlam1) ‖ϖ‖ hϖpos).mono
        fun a ha ↦ by rwa [dist_zero_right] at ha
    refine (Filter.eventually_cofinite.mp hev).subset fun a ha ↦ ?_
    have ha1 : ‖coeff a (C ϖ⁻¹ * (rescale lam χ - 1))‖ = 1 := ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [coeff_zero_eq_constantCoeff_apply, hψ0, norm_zero] at ha1
      exact zero_ne_one ha1
    change ¬ ‖coeff a χ * a.prod fun y n ↦ lam y ^ n‖ < ‖ϖ‖
    rw [hnψ a ha0, ha1, mul_one]
    exact lt_irrefl _
  -- the Artin–Schreier step
  obtain ⟨hi, hii⟩ := Tate.ResidueArtinSchreier.norm_linear_coeff hpK htop hcyc hg hψ hψ0 hfin
    hW hW1 hWlt hWeq fun m ↦ (h4 m).trans_lt hϖ1
  have hsingle : ∀ x, ‖coeff (Finsupp.single x 1) χ‖ =
      ‖ϖ‖ * ‖coeff (Finsupp.single x 1) (C ϖ⁻¹ * (rescale lam χ - 1))‖ / ‖lam x‖ := by
    intro x
    have h1 := hnψ (Finsupp.single x 1) (Finsupp.single_ne_zero.mpr one_ne_zero)
    rw [Finsupp.prod_single_index (h := fun (y : σ) (n : ℕ) ↦ lam y ^ n) (pow_zero _), pow_one,
      norm_mul] at h1
    rw [← h1, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (hlam0 x))]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := hx
    rcases hii with hall | hone
    · -- the case in which `ψ` vanishes modulo the maximal ideal is excluded by the value `ζ`
      exfalso
      have hu0 : coeff 0 χ * (0 : σ →₀ ℕ).prod (fun y n ↦ ξ y ^ n) = 1 := by
        rw [Finsupp.prod_zero_index, mul_one, coeff_zero_eq_constantCoeff_apply, hχ0]
      have hsum := hχξ.update 0 0
      have hL : (0 : K) - coeff 0 χ * (0 : σ →₀ ℕ).prod (fun y n ↦ ξ y ^ n) + ζ = ζ - 1 := by
        rw [hu0]
        ring
      have hterm : ∀ a : σ →₀ ℕ, ‖Function.update
          (fun a : σ →₀ ℕ ↦ coeff a χ * a.prod fun y n ↦ ξ y ^ n) 0 0 a‖ < ‖ϖ‖ := by
        intro a
        by_cases ha : a = 0
        · rw [ha, Function.update_self, norm_zero]
          exact hϖpos
        · rw [Function.update_of_ne ha]
          by_cases hsupp : ∀ x ∈ a.support, x ∈ Set.range top
          · have hprod : (a.prod fun y n ↦ ξ y ^ n) = a.prod fun y n ↦ lam y ^ n :=
              Finsupp.prod_congr fun x hx ↦ by rw [hξtop x (hsupp x hx)]
            change ‖coeff a χ * a.prod fun y n ↦ ξ y ^ n‖ < ‖ϖ‖
            rw [hprod, hnψ a ha]
            exact mul_lt_of_lt_one_right hϖpos (hall a)
          · obtain ⟨x, hx'⟩ := not_forall.mp hsupp
            obtain ⟨hx, hxr⟩ := Classical.not_imp.mp hx'
            have hprod : (a.prod fun y n ↦ ξ y ^ n) = 0 :=
              Finset.prod_eq_zero hx (by
                change ξ x ^ a x = 0
                rw [hξ0 x hxr, zero_pow (Finsupp.mem_support_iff.mp hx)])
            change ‖coeff a χ * a.prod fun y n ↦ ξ y ^ n‖ < ‖ϖ‖
            rw [hprod, mul_zero, norm_zero]
            exact hϖpos
      have hlt : ‖ζ - 1‖ < ‖ϖ‖ := by
        rw [← hL]
        exact norm_lt_of_hasSum (by rw [hL]; exact sub_ne_zero.mpr hζ1) hsum hϖpos hterm
      have h5 := norm_p_le_norm_sub_one_pow hp.out hζ1 hζp
      have h7 := pow_lt_pow_left₀ hlt (norm_nonneg _)
        (by have := hp.out.two_le; omega : p - 1 ≠ 0)
      rw [norm_pow_eq hϖ] at h7
      exact absurd h5 (not_le.mpr h7)
    · rw [hsingle, hone s, mul_one]
  · rw [hsingle]
    exact div_lt_div_of_pos_right (mul_lt_of_lt_one_right hϖpos (hi x hx))
      (norm_pos_iff.mpr (hlam0 x))

/-! ### The main theorem -/

/-- **The valuations of the linear coefficients of an integral multiplicative series, in marked
parameters** (node H1.R; audit §3, equation (5) before the pairing with the eigenvector). Let `P`
and `G` be the coordinate series of `[π]` and `[p]` in the marked parameters, `χ` an integral
series with constant term one and `χ ∘ [p] = χ ^ p`, and `ξ` a `π`-torsion point with
`‖ξ_(s,0)‖ = p ^ (-ρ s)` and `ξ_(s,i) = 0` for `i > 0`, at which `χ` takes a value `ζ ≠ 1` with
`ζ ^ p = 1`. Then the coefficient of `X_(s,0)` in `χ` has norm `p ^ (-(1 / (p - 1) - ρ s))`, and
the coefficient of `X_(s,i)`, `i > 0`, has norm below `p ^ (-(1 / (p - 1) - ρ s - i / ram))`. -/
theorem norm_linear_coeff_character {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K]
    [IsUltrametricDist K] [hp : Fact p.Prime] (hh : 0 < h) (hram : 0 < ram)
    (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K))
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {P G : Coord h d → MvPowerSeries (Coord h d) K} {χ : MvPowerSeries (Coord h d) K}
    -- the endomorphism `[π]`
    (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1) (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- the endomorphism `[p]`
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then (p : K) else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G)
    -- the character
    (hχint : ∀ a, ‖coeff a χ‖ ≤ 1) (hχ0 : constantCoeff χ = 1) (hχ : χ.subst G = χ ^ p)
    -- the torsion point
    (ξ : Coord h d → K)
    (hξ : ∀ x : Coord h d, (x.2 : ℕ) = 0 → ‖ξ x‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) : ℚ) : ℝ)))
    (hξ0 : ∀ x : Coord h d, (x.2 : ℕ) ≠ 0 → ξ x = 0)
    (hPξ : ∀ x : Coord h d, (x.2 : ℕ) + 1 = d x.1 →
      HasSum (fun a : Coord h d →₀ ℕ ↦ coeff a (P x) * a.prod fun y n ↦ ξ y ^ n) 0)
    {ζ : K} (hζ1 : ζ ≠ 1) (hζp : ζ ^ p = 1)
    (hχξ : HasSum (fun a : Coord h d →₀ ℕ ↦ coeff a χ * a.prod fun y n ↦ ξ y ^ n) ζ) :
    (∀ x : Coord h d, (x.2 : ℕ) = 0 → ‖coeff (Finsupp.single x 1) χ‖ =
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          ((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) : ℚ) : ℝ)))) ∧
      ∀ x : Coord h d, (x.2 : ℕ) ≠ 0 → ‖coeff (Finsupp.single x 1) χ‖ <
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          ((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) : ℚ) : ℝ) -
            ((x.2 : ℕ) : ℝ) / (ram : ℝ))) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  -- step 0: scalars
  have hpK1 : ‖(p : K)‖ < 1 := by
    rw [hpK]
    exact inv_lt_one_of_one_lt₀ hp1
  have hpne : (p : K) ≠ 0 := norm_ne_zero_iff.mp (by rw [hpK]; exact (inv_pos.mpr hp0).ne')
  have hc : ‖(p : K)‖ ≤ ‖π0‖ := by
    have hr : (1 : ℝ) ≤ (ram : ℝ) := by exact_mod_cast hram
    rw [hpK, hπ, ← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg ?_)
    rw [div_le_one (by linarith)]
    exact hr
  -- step 1: the scaling
  obtain ⟨t, htdef⟩ : ∃ t : ℕ → K, ∀ s, t s =
      if hs : s < h ∧ 0 < d s then ξ ⟨⟨s, hs.1⟩, ⟨0, hs.2⟩⟩ else 1 := ⟨_, fun _ ↦ rfl⟩
  have ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)) := by
    intro s hs hd
    rw [htdef, dite_eq_left ⟨hs, hd⟩]
    exact hξ _ rfl
  have hξlam : ∀ x : Coord h d, (x.2 : ℕ) = 0 → ξ x = lam t π0 x := by
    intro x hx
    unfold lam
    rw [hx, pow_zero, mul_one, htdef, dite_eq_left ⟨x.1.isLt, Fin.pos x.2⟩]
    exact congrArg ξ (coord_ext rfl hx)
  -- steps 2 and 3
  have hlead := norm_coeff_lead hp2 hh hram hπ hPint hPconst hPchar hlast0 ξ hξ hξ0 hPξ
  obtain ⟨hWlt, hWeq⟩ := W_shape hp2 hh hram hπ ht hpne hc hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm hlead
  -- steps 4 to 9
  have hcore := norm_linear_coeff_of_scaled hpK1 hpne hϖ (lam := lam t π0)
    (W := W t π0 (p : K) G) (lam_ne_zero hp2 hπ ht) (norm_lam_lt_one hp2 hram hπ ht) hGconst
    (fun x ↦ scaled_eq_C_mul_W t π0 hpne G x)
    (norm_coeff_W_le_one hp2 hh hram hπ ht hpne hc hPint hPconst hPchar hshift hlast hlast0
      hGint hGconst hGchar hGlin hcomm)
    (constantCoeff_W t π0 (p : K) hGconst) (coeff_single_W hp2 hπ ht hpne hGlin)
    top_injective prevPerm_cyclic (fun s ↦ (gap_spec s).1) hWlt hWeq hχint hχ0 hχ ξ
    (fun x hx ↦ hξlam x ((mem_range_top_iff x).mp hx))
    (fun x hx ↦ hξ0 x fun h0 ↦ hx ((mem_range_top_iff x).mpr h0)) hζ1 hζp hχξ
  have hnϖ := norm_varpi hp2 hpK hϖ
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hcore.1 x ((mem_range_top_iff x).mpr hx), hnϖ, norm_lam hp2 hπ ht, hx,
      ← Real.rpow_sub hp0]
    congr 1
    push_cast
    ring
  · have h1 := hcore.2 x fun h0 ↦ hx ((mem_range_top_iff x).mp h0)
    rw [hnϖ, norm_lam hp2 hπ ht, ← Real.rpow_sub hp0] at h1
    convert h1 using 2
    push_cast
    ring

end Tate.CharacterValuation
