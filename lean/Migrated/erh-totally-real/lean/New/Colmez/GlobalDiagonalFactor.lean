import New.Colmez.AdelicTheta
import New.Colmez.HilbertReciprocityNegative
import New.Colmez.HaarModNorm
import Lib.Adelic.Adeles.IdeleModulus
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The product formula for the scalars of the rational diagonal matrices

For `a ∈ K^×` (`K` totally real) the operator `r(m(a))` of the Weil representation multiplies by
`χ_w(a) |a|_w^m` at a finite place and by `σ_v(a)^m` at a real place.  When the local characters
are the Hilbert symbols `χ_w = (δ, ·)_w` of one `δ ∈ K^×` with `(-1)^m δ` totally positive (the
discriminant of a positive definite form of dimension `2m`), the product of these scalars over
all places is `1` (`diag_scalar_prod`):

* `finprod_haarMod_mul_abs_norm`: `∏_w |a|_w · |N_{K/ℚ} a| = 1` (Mathlib's product formula, with
  `haarMod_eq_norm`);
* `norm_eq_prod_realEmb`: `N_{K/ℚ} a = ∏_v σ_v(a)`;
* Hilbert reciprocity: `New.finprod_hilbertSymbol_eq_one` (`δ` totally positive, `m` even) and
  `New.finprod_hilbertSymbol_eq_one_iff_of_neg` (`δ` totally negative, `m` odd).

This is the invariance of the theta series of Yuan–Zhang §6.1 under the rational diagonal
matrices `m(a)`, up to the re-indexing `x ↦ a x` of the sum.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Complex Function

variable {K : Type} [Field K] [NumberField K]

/-- `∏_w |a|_w · |N_{K/ℚ} a| = 1`: the product formula, with the local moduli. -/
theorem finprod_haarMod_mul_abs_norm (a : Kˣ) :
    (∏ᶠ w : FinPlace K, haarMod K w (locUnit w a)) * |((Algebra.norm ℚ (a : K) : ℚ) : ℝ)| = 1 := by
  have h : ((∏ w : InfinitePlace K, (w (a : K) : ℝ) ^ w.mult) *
      ∏ᶠ w : FinitePlace K, (w (a : K) : ℝ) : ℝ) = 1 :=
    NumberField.prod_abs_eq_one a.ne_zero
  rw [InfinitePlace.prod_eq_abs_norm, ← finprod_norm_algebraMap_apply (a : K)] at h
  have hfin : ∏ᶠ w : FinPlace K, haarMod K w (locUnit w a) =
      ∏ᶠ w : FinPlace K, ‖algebraMap K (𝔸f K) (a : K) w‖ :=
    finprod_congr fun w ↦ by
      rw [haarMod_eq_norm]
      rfl
  rw [hfin, mul_comm]
  exact_mod_cast h

/-- The component at `w` of the principal idele of `a` is `a`. -/
lemma ideleAt_principalIdele (w : FinPlace K) (a : Kˣ) :
    ideleAt w (principalIdele a) = locUnit w a :=
  Units.ext rfl

variable [NumberField.IsTotallyReal K]

/-- The norm of a totally real field is the product of the real embeddings. -/
theorem norm_eq_prod_realEmb (x : K) :
    ((Algebra.norm ℚ x : ℚ) : ℝ) = ∏ v : InfinitePlace K, realEmb K v x := by
  let embEquiv : InfinitePlace K ≃ (K →+* ℂ) :=
    { toFun := InfinitePlace.embedding
      invFun := InfinitePlace.mk
      left_inv := fun σ ↦ InfinitePlace.mk_embedding σ
      right_inv := fun φ ↦ InfinitePlace.embedding_mk_eq_of_isReal
        (NumberField.IsTotallyReal.complexEmbedding_isReal φ) }
  have h_prod : ((Algebra.norm ℚ x : ℚ) : ℂ) = ∏ φ : K →+* ℂ, φ x :=
    (Algebra.norm_eq_prod_embeddings ℚ ℂ x).trans
      ((RingHom.equivRatAlgHom K ℂ).prod_comp fun σ ↦ σ x).symm
  have h_prod' : ((Algebra.norm ℚ x : ℚ) : ℂ) = ∏ σ : InfinitePlace K, σ.embedding x :=
    h_prod.trans (embEquiv.prod_comp fun φ ↦ φ x).symm
  have h3 : (((Algebra.norm ℚ x : ℚ) : ℝ) : ℂ) =
      ((∏ v : InfinitePlace K, realEmb K v x : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp_rw [realEmb_coe]
    rw [← h_prod']
    norm_cast
  exact_mod_cast h3

variable [Algebra K Ω]

/-- **The scalars of `r(m(a))` multiply to `1`**: for `δ ∈ K^×` with `(-1)^m δ` totally positive,
`a ∈ K^×`, and a finite set `F` of finite places outside of which `(δ, a)_w = 1` and
`|a|_w = 1`,
`∏_{w ∈ F} (δ, a)_w |a|_w^m · ∏_{v ∣ ∞} σ_v(a)^m = 1`. -/
theorem diag_scalar_prod (m : ℕ) (δ a : Kˣ) (hδ : IsTotallyPositive ((-1) ^ m * δ.val))
    (F : Finset (FinPlace K))
    (hF : ∀ w, w ∉ F → hilbertSymbol w δ (locUnit w a) = 1 ∧ haarMod K w (locUnit w a) = 1) :
    (∏ w ∈ F, ((((hilbertSymbol w δ (locUnit w a) : ℤˣ) : ℤ) : ℂ) *
        ((haarMod K w (locUnit w a) : ℝ) : ℂ) ^ m)) *
      ∏ v : InfinitePlace K, ((realEmb K v (a : K) : ℝ) : ℂ) ^ m = 1 := by
  classical
  set N : ℝ := ((Algebra.norm ℚ (a : K) : ℚ) : ℝ) with hN
  have hN0 : N ≠ 0 := by
    rw [hN]
    exact_mod_cast (Algebra.norm_ne_zero_iff.2 a.ne_zero)
  set P : ℝ := ∏ w ∈ F, haarMod K w (locUnit w a) with hP
  set ε : ℤˣ := ∏ w ∈ F, hilbertSymbol w δ (locUnit w a) with hε
  have hPfin : ∏ᶠ w : FinPlace K, haarMod K w (locUnit w a) = P :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦ by
      by_contra hwF
      exact hw (hF w hwF).2
  have hεfin : ∏ᶠ w : FinPlace K, hilbertSymbol w δ (ideleAt w (principalIdele a)) = ε := by
    simp_rw [ideleAt_principalIdele]
    exact finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦ by
      by_contra hwF
      exact hw (hF w hwF).1
  have hPN : P * |N| = 1 := by
    rw [← hPfin]
    exact finprod_haarMod_mul_abs_norm a
  have hεN : (((ε : ℤˣ) : ℤ) : ℝ) * N ^ m = |N| ^ m := by
    rcases Nat.even_or_odd m with hm | hm
    · have hpos : IsTotallyPositive δ.val := by
        rwa [hm.neg_one_pow, one_mul] at hδ
      have h1 : ε = 1 := by
        rw [← hεfin]
        exact finprod_hilbertSymbol_eq_one hpos a
      rw [h1, hm.pow_abs]
      norm_num
    · have hneg : IsTotallyPositive (-δ.val) := by
        rwa [hm.neg_one_pow, neg_one_mul] at hδ
      have hiff := finprod_hilbertSymbol_eq_one_iff_of_neg hneg a
      rw [hεfin] at hiff
      rcases lt_or_gt_of_ne hN0 with hlt | hgt
      · have h1 : ε = -1 := by
          rcases Int.units_eq_one_or ε with h | h
          · have hpos : (0 : ℝ) < N := by
              rw [hN]
              exact Rat.cast_pos.2 (hiff.1 h)
            exact absurd hpos (not_lt.2 hlt.le)
          · exact h
        rw [h1, abs_of_neg hlt, hm.neg_pow]
        push_cast
        ring
      · have h1 : ε = 1 := hiff.2 (Rat.cast_pos.1 (by
          rw [hN] at hgt
          exact hgt))
        rw [h1, abs_of_pos hgt]
        norm_num
  have hreal : (((ε : ℤˣ) : ℤ) : ℝ) * P ^ m * N ^ m = 1 := by
    calc (((ε : ℤˣ) : ℤ) : ℝ) * P ^ m * N ^ m = P ^ m * ((((ε : ℤˣ) : ℤ) : ℝ) * N ^ m) := by ring
      _ = (P * |N|) ^ m := by rw [hεN, mul_pow]
      _ = 1 := by rw [hPN, one_pow]
  have hcast : (∏ w ∈ F, ((((hilbertSymbol w δ (locUnit w a) : ℤˣ) : ℤ) : ℂ) *
        ((haarMod K w (locUnit w a) : ℝ) : ℂ) ^ m)) *
      ∏ v : InfinitePlace K, ((realEmb K v (a : K) : ℝ) : ℂ) ^ m =
      (((((ε : ℤˣ) : ℤ) : ℝ) * P ^ m * N ^ m : ℝ) : ℂ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow, hN, norm_eq_prod_realEmb,
      hε, hP]
    push_cast
    ring
  rw [hcast, hreal, Complex.ofReal_one]

end ERH.Colmez
