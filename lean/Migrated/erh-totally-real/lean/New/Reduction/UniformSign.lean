import Lib.ClassField.Global.ExistenceTheorem
import Lib.ClassField.Global.QuadraticHeckeFamily
import New.Reduction.Zeros.PrimeError

/-!
# Scope reduction to uniform-sign Hecke characters (`ERH.uniformSign`)

This file formalises the Artin–Hecke scope reduction (`scope-reduction.md`, `#1340`) directly on
`DedekindZetaZeroFree.RayClassCharacter` and `New.entireRayHeckeL` with zero `Lib.Tate`
dependencies:

* `ERH.chiFour`: the primitive quadratic Dirichlet character modulo `4` (`χ₄(1) = 1`, `χ₄(3) = -1`).
* `ERH.IsEvenRayChar`, `ERH.IsOddRayChar`, `ERH.IsUniformSign`: a narrow ray-class character
  `χ : DedekindZetaZeroFree.RayClassCharacter k m` has uniform sign at all real places if it is
  either totally even (`χ (span {α}) = 1` for `α ≡ 1 mod m`) or totally odd
  (`χ (span {α}) = sign (Nm_{k/ℚ} α)` for `α ≡ 1 mod m`).
* `New.qzChar_apply_isComplexConj_eq_zero_of_forall_principalIdele`: any Galois character
  `ψ : QZChar Gal(Ω/K)` whose Artin pullback kills all of `Kˣ` kills every complex conjugation
  (proved via `QuadraticHeckeFamily` Hilbert reciprocity and the Steinberg relations
  `(a, -a)_v = 1` and `(-a, 1 + a y²)_v = 1`).
* `ERH.uniformSign_of_field`: for a single uniform-sign ray-class character `χ` over a totally real
  field `k`, constructs a single finite cyclic **totally real** extension `F / k` such that
  nonvanishing of `ζ_F` (if `χ` is even) or `L_F(·, χ₄ ∘ N_{F/ℚ})` (if `χ` is odd) on `Re ρ > 1 / 2`
  implies `New.entireRayHeckeL k χ ρ ≠ 0`.
* `ERH.uniformSign`: assuming for every totally real field `F` that `ζ_F` and `L_F(·, χ₄ ∘ N_{F/ℚ})`
  do not vanish in `Re ρ > 1 / 2`, proves `New.entireRayHeckeL k χ ρ ≠ 0` for every totally real `k`,
  every nonzero ideal `m`, every uniform-sign `χ : DedekindZetaZeroFree.RayClassCharacter k m`, and
  every `ρ` with `1 / 2 < ρ.re`.
* `ERH.uniformSign_of_targets`: composes `ERH.uniformSign` with `ERH.main` on the remaining
  open inputs (`HasStandardDataDivisibility`, `HasIntegralVacuum`, `ERH.HasConjugateDatum`,
  `Target2_oddClasses`, `LowerWitness`; Target 1 is discharged unconditionally).
-/

noncomputable section

open Complex NumberField Finset Filter Topology
open scoped Classical

namespace ERH

/-- The primitive quadratic Dirichlet character modulo `4` (`χ₄(1) = 1`, `χ₄(3) = -1`,
`χ₄(0) = χ₄(2) = 0`). -/
def chiFour : DirichletCharacter ℂ 4 :=
  MulChar.ofUnitHom
    { toFun u := if (u : ZMod 4) = 1 then 1 else -1
      map_one' := by simp
      map_mul' a b := by
        have hu (u : (ZMod 4)ˣ) : (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3 := by
          have hval : (u : ZMod 4).val < 4 := ZMod.val_lt _
          have hne0 : (u : ZMod 4).val ≠ 0 := fun h0 ↦ by
            have hu0 : (u : ZMod 4) = 0 := by
              rw [← ZMod.natCast_zmod_val (u : ZMod 4), h0]; rfl
            have h10 : (1 : ZMod 4) = 0 := by
              calc (1 : ZMod 4) = (u : ZMod 4) * (u⁻¹ : (ZMod 4)ˣ) := by simp
                _ = 0 := by rw [hu0, zero_mul]
            exact absurd h10 (by decide)
          have hne2 : (u : ZMod 4).val ≠ 2 := fun h2 ↦ by
            have hu2 : (u : ZMod 4) = 2 := by
              rw [← ZMod.natCast_zmod_val (u : ZMod 4), h2]; rfl
            have h0 : (2 : ZMod 4) * (u : ZMod 4) = 0 := by rw [hu2]; decide
            have h2_0 : (2 : ZMod 4) = 0 := by
              calc (2 : ZMod 4) = (2 : ZMod 4) * (u : ZMod 4) * (u⁻¹ : (ZMod 4)ˣ) := by
                    rw [mul_assoc, Units.mul_inv, mul_one]
                _ = 0 := by rw [h0, zero_mul]
            exact absurd h2_0 (by decide)
          rcases (show (u : ZMod 4).val = 1 ∨ (u : ZMod 4).val = 3 by omega) with h1 | h3
          · left; simpa [h1] using (ZMod.natCast_zmod_val (u : ZMod 4)).symm
          · right; simpa [h3] using (ZMod.natCast_zmod_val (u : ZMod 4)).symm
        rcases hu a with ha | ha <;> rcases hu b with hb | hb <;>
          simp [ha, hb, show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) * 3 = 1 by decide] }

/-- A narrow ray-class character `χ` of modulus `m` is **totally even** (wide) if
`χ (Ideal.span {α}) = 1` for every nonzero `α : 𝓞 k` with `α - 1 ∈ m`, regardless of the signs of
`α` at the real places. -/
def IsEvenRayChar {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) : Prop :=
  ∀ α : 𝓞 k, α ≠ 0 → α - 1 ∈ m → χ (Ideal.span {α}) = 1

/-- A narrow ray-class character `χ` of modulus `m` is **totally odd** if
`χ (Ideal.span {α}) = sign (Nm_{k/ℚ} α)` for every nonzero `α : 𝓞 k` with `α - 1 ∈ m`. -/
def IsOddRayChar {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) : Prop :=
  ∀ α : 𝓞 k, α ≠ 0 → α - 1 ∈ m → χ (Ideal.span {α}) = if 0 < Algebra.norm ℤ α then 1 else -1

/-- A narrow ray-class character `χ` over a totally real field `k` has **uniform sign** at all real
places if it is either totally even (`ERH.IsEvenRayChar χ`) or totally odd (`ERH.IsOddRayChar χ`). -/
def IsUniformSign {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) : Prop :=
  IsEvenRayChar χ ∨ IsOddRayChar χ

end ERH

namespace New.UniformSign

open New ERH QZ QZChar Cohomology Subgroup WithZero

/-! ## Section 1: Wide characters kill complex conjugations (via Hilbert reciprocity) -/

/-- Local Steinberg identity `(-a, 1 + a y²)_v = 1` whenever `c = 1 + a y² ∈ Kˣ`. -/
private lemma hilbertSymbol_neg_one_add_mul_sq {K : Type} [Field K] [NumberField K] [Algebra K Ω]
    (v : FinPlace K) (a : Kˣ) {y : K} {c : Kˣ} (hc : c.val = 1 + a.val * y ^ 2) :
    hilbertSymbol v (-a) (ideleAt v (principalIdele c)) = 1 := by
  rw [hilbertSymbol_eq_one_iff_exists_sq_sub_mul_sq]
  refine ⟨1, algebraMap K (LocField v) y, ?_⟩
  have hval : (ideleAt v (principalIdele c)).val = algebraMap K (LocField v) c.val := rfl
  rw [hval, hc, map_add, map_one, map_mul, map_pow, Units.val_neg, map_neg]
  ring

/-- Real-place weak approximation: any target function `f : (K →+* ℝ) → ℝ` is approximated
simultaneously within `ε > 0` by some element `y : K`. -/
private lemma exists_approx_real {K : Type} [Field K] [NumberField K]
    (f : (K →+* ℝ) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : K, ∀ σ : K →+* ℝ, |σ y - f σ| < ε := by
  by_cases hne : IsEmpty (K →+* ℝ)
  · exact ⟨0, fun σ ↦ (hne.false σ).elim⟩
  rw [not_isEmpty_iff] at hne
  have : Nonempty (K →+* ℝ) := hne
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have hfin_emb : Finite (K →+* ℝ) := by
    have hinj : Function.Injective (fun σ : K →+* ℝ ↦ Complex.ofRealHom.comp σ) := fun σ₁ σ₂ h ↦ by
      ext x
      exact Complex.ofReal_injective (RingHom.congr_fun h x)
    exact Finite.of_injective _ hinj
  let _ : Fintype (K →+* ℝ) := Fintype.ofFinite (K →+* ℝ)
  have h_inj_α : Set.InjOn (fun σ : K →+* ℝ ↦ σ α) (Finset.univ : Finset (K →+* ℝ)) := by
    intro σ₁ _ σ₂ _ heq
    let E : IntermediateField ℚ K :=
      { (RingHom.eqLocus σ₁ σ₂) with
        inv_mem' := fun x hx ↦ by
          change σ₁ x⁻¹ = σ₂ x⁻¹
          rw [map_inv₀, map_inv₀]
          exact congrArg Inv.inv hx
        algebraMap_mem' := fun r ↦ by
          change σ₁ (algebraMap ℚ K r) = σ₂ (algebraMap ℚ K r)
          simp }
    have hE_top : E = ⊤ := eq_top_iff.2 (hα ▸ IntermediateField.adjoin_simple_le_iff.2 heq)
    ext x
    have hx : x ∈ E := by rw [hE_top]; trivial
    exact hx
  let P : Polynomial ℝ := Lagrange.interpolate Finset.univ (fun σ : K →+* ℝ ↦ σ α) f
  have hP_eval (σ : K →+* ℝ) : P.eval (σ α) = f σ :=
    Lagrange.eval_interpolate_at_node f h_inj_α (Finset.mem_univ σ)
  let d : ℕ := P.natDegree + 1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.succ_pos _)
  let M : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun σ : K →+* ℝ ↦
      max (1 : ℝ) |σ α|) ^ d
  have hM_pos : 0 < M := by
    dsimp only [M]
    obtain ⟨σ₀⟩ := hne
    have h1 : (1 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty fun σ : K →+* ℝ ↦ max (1 : ℝ) |σ α| :=
      (le_max_left 1 |σ₀ α|).trans
        (Finset.le_sup' (fun σ : K →+* ℝ ↦ max (1 : ℝ) |σ α|) (Finset.mem_univ σ₀))
    positivity
  have h_pow_le (σ : K →+* ℝ) (i : ℕ) (hi : i < d) : |σ α| ^ i ≤ M := by
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun τ : K →+* ℝ ↦ max (1 : ℝ) |τ α|
    have h1B : 1 ≤ B :=
      (le_max_left 1 |σ α|).trans
        (Finset.le_sup' (fun τ : K →+* ℝ ↦ max (1 : ℝ) |τ α|) (Finset.mem_univ σ))
    have hσB : |σ α| ≤ B :=
      (le_max_right 1 |σ α|).trans
        (Finset.le_sup' (fun τ : K →+* ℝ ↦ max (1 : ℝ) |τ α|) (Finset.mem_univ σ))
    calc |σ α| ^ i ≤ B ^ i := pow_le_pow_left₀ (abs_nonneg _) hσB i
      _ ≤ B ^ d := pow_le_pow_right₀ h1B hi.le
  have h_rat (i : ℕ) : ∃ q : ℚ, |(q : ℝ) - P.coeff i| < ε / ((d : ℝ) * M) := by
    have hδ : (0 : ℝ) < ε / ((d : ℝ) * M) := by positivity
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.1 Rat.denseRange_cast (P.coeff i) _ hδ
    rw [Real.dist_eq, abs_sub_comm] at hq
    exact ⟨q, hq⟩
  choose q hq using h_rat
  let Q : Polynomial ℚ := ∑ i ∈ Finset.range d, Polynomial.C (q i) * Polynomial.X ^ i
  let y : K := Polynomial.aeval α Q
  have hy_eval (σ : K →+* ℝ) : σ y = ∑ i ∈ Finset.range d, (q i : ℝ) * (σ α) ^ i := by
    dsimp only [y, Q]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Polynomial.aeval_C, map_mul, map_pow, map_ratCast]
  have hP_sum (σ : K →+* ℝ) : f σ = ∑ i ∈ Finset.range d, P.coeff i * (σ α) ^ i := by
    rw [← hP_eval σ, Polynomial.eval_eq_sum_range]
  refine ⟨y, fun σ ↦ ?_⟩
  rw [hy_eval σ, hP_sum σ, ← Finset.sum_sub_distrib]
  have h_term (i : ℕ) (hi : i ∈ Finset.range d) :
      |(q i : ℝ) * (σ α) ^ i - P.coeff i * (σ α) ^ i| < ε / (d : ℝ) := by
    rw [← sub_mul, abs_mul, abs_pow]
    have h1 : |(q i : ℝ) - P.coeff i| * |σ α| ^ i ≤ |(q i : ℝ) - P.coeff i| * M :=
      mul_le_mul_of_nonneg_left (h_pow_le σ i (Finset.mem_range.1 hi)) (abs_nonneg _)
    have h2 : |(q i : ℝ) - P.coeff i| * M < (ε / ((d : ℝ) * M)) * M :=
      mul_lt_mul_of_pos_right (hq i) hM_pos
    have h3 : (ε / ((d : ℝ) * M)) * M = ε / (d : ℝ) := by field_simp [hM_pos.ne']
    linarith
  calc |∑ i ∈ Finset.range d, ((q i : ℝ) * (σ α) ^ i - P.coeff i * (σ α) ^ i)|
      ≤ ∑ i ∈ Finset.range d, |(q i : ℝ) * (σ α) ^ i - P.coeff i * (σ α) ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _i ∈ Finset.range d, ε / (d : ℝ) :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero _)) h_term
    _ = ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hd_pos.ne']

/-- Sign of `Algebra.norm ℚ x` equals the product of signs of real embeddings of `x : Kˣ`. -/
private lemma norm_rat_lt_zero_iff_odd_card_neg {K : Type} [Field K] [NumberField K]
    [Fintype (K →+* ℝ)] (x : Kˣ) :
    Algebra.norm ℚ x.val < 0 ↔ Odd #{σ : K →+* ℝ | σ x.val < 0} := by
  have h_prod : ((Algebra.norm ℚ x.val : ℝ) : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ x.val := by
    simpa [Complex.ofReal_ratCast] using Algebra.norm_eq_prod_embeddings ℚ ℂ x.val
  let c : (K →ₐ[ℚ] ℂ) → (K →ₐ[ℚ] ℂ) := fun σ ↦
    { toRingHom := (starRingEnd ℂ).comp σ.toRingHom
      commutes' := fun r ↦ by simp }
  have hc_inv : ∀ σ, c (c σ) = σ := fun σ ↦ by ext t; simp [c]
  have hx_ne : x.val ≠ 0 := x.ne_zero
  -- Split `K →ₐ[ℚ] ℂ` into real embeddings (`c σ = σ`) and non-real conjugate pairs (`c σ ≠ σ`).
  let R : Finset (K →ₐ[ℚ] ℂ) := Finset.univ.filter fun σ ↦ c σ = σ
  let C : Finset (K →ₐ[ℚ] ℂ) := Finset.univ.filter fun σ ↦ c σ ≠ σ
  have h_disj : Disjoint R C := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1
  have h_union : R ∪ C = Finset.univ := by
    ext σ; simp [R, C, em]
  have hC_pos : ∃ r : ℝ, 0 < r ∧ ∏ σ ∈ C, σ x.val = (r : ℂ) := by
    have h_ind : ∀ T : Finset (K →ₐ[ℚ] ℂ), (∀ σ ∈ T, c σ ≠ σ ∧ c σ ∈ T) →
        ∃ r : ℝ, 0 < r ∧ ∏ σ ∈ T, σ x.val = (r : ℂ) := by
      intro T
      induction T using Finset.strongInduction with
      | H T ih =>
        intro hT
        by_cases hE : T = ∅
        · subst hE; exact ⟨1, one_pos, by simp⟩
        · obtain ⟨σ, hσ⟩ := Finset.nonempty_iff_ne_empty.2 hE
          have hfix : c σ ≠ σ := (hT σ hσ).1
          have hcσ : c σ ∈ T.erase σ := Finset.mem_erase.2 ⟨hfix, (hT σ hσ).2⟩
          let T' := (T.erase σ).erase (c σ)
          have hsub : T' ⊂ T := (Finset.erase_ssubset hcσ).trans (Finset.erase_ssubset hσ)
          have hT' : ∀ τ ∈ T', c τ ≠ τ ∧ c τ ∈ T' := by
            intro τ hτ
            simp only [T', Finset.mem_erase] at hτ ⊢
            refine ⟨(hT τ hτ.2.2).1, ?_, ?_, (hT τ hτ.2.2).2⟩
            · intro h1; exact hτ.2.1 (by have := congrArg c h1; rwa [hc_inv, hc_inv] at this)
            · intro h2; exact hτ.1 (by have := congrArg c h2; rwa [hc_inv] at this)
          obtain ⟨r₁, hr₁, hp₁⟩ := ih T' hsub hT'
          have hr₂ : 0 < Complex.normSq (σ x.val) :=
            Complex.normSq_pos.2 ((map_ne_zero_iff _ σ.injective).2 hx_ne)
          refine ⟨Complex.normSq (σ x.val) * r₁, mul_pos hr₂ hr₁, ?_⟩
          rw [← Finset.mul_prod_erase T _ hσ, ← Finset.mul_prod_erase (T.erase σ) _ hcσ,
            ← mul_assoc, hp₁, Complex.ofReal_mul]
          congr 1
          simp [c, Complex.mul_conj]
    exact h_ind C fun σ hσ ↦ by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact ⟨hσ, fun h1 ↦ hσ (by rw [hc_inv] at h1; exact h1.symm)⟩
  -- Identify `R` with `K →+* ℝ`.
  let toR : (K →+* ℝ) → (K →ₐ[ℚ] ℂ) := fun φ ↦
    { toRingHom := Complex.ofRealHom.comp φ
      commutes' := fun q ↦ by simp }
  have hR_bij : (Finset.univ.image toR) = R := by
    ext σ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, R, Finset.mem_filter]
    constructor
    · rintro ⟨φ, rfl⟩
      ext t; simp [c, toR]
    · intro hfix
      have him : ∀ t : K, (σ t).im = 0 := fun t ↦
        Complex.conj_eq_iff_im.1 (AlgHom.congr_fun hfix t)
      refine ⟨{ toFun := fun t ↦ (σ t).re
                map_one' := by simp
                map_mul' := fun a b ↦ by simp [him a, him b]
                map_zero' := by simp
                map_add' := fun a b ↦ by simp }, ?_⟩
      ext t
      exact Complex.ext rfl (by simp [toR, him])
  have htoR_inj : Function.Injective toR := fun φ₁ φ₂ h ↦ by
    ext t
    exact Complex.ofReal_injective (AlgHom.congr_fun h t)
  obtain ⟨rC, hrC_pos, hrC_eq⟩ := hC_pos
  have hR_prod : ∏ σ ∈ R, σ x.val = ((∏ φ : K →+* ℝ, φ x.val : ℝ) : ℂ) := by
    rw [← hR_bij, Finset.prod_image (fun _ _ _ _ h ↦ htoR_inj h), Complex.ofReal_prod]
    rfl
  have hnorm_eq : (Algebra.norm ℚ x.val : ℝ) = (∏ φ : K →+* ℝ, φ x.val) * rC := by
    apply Complex.ofReal_injective
    rw [h_prod, ← h_union, Finset.prod_union h_disj, hR_prod, hrC_eq, Complex.ofReal_mul]
  have hnorm_lt : Algebra.norm ℚ x.val < 0 ↔ (∏ φ : K →+* ℝ, φ x.val) < 0 := by
    have h1 : (Algebra.norm ℚ x.val : ℝ) < 0 ↔ (∏ φ : K →+* ℝ, φ x.val) * rC < 0 := by
      rw [hnorm_eq]
    exact (show Algebra.norm ℚ x.val < 0 ↔ (Algebra.norm ℚ x.val : ℝ) < 0 by exact_mod_cast Iff.rfl).trans
      (h1.trans (mul_neg_iff.trans (by simp [hrC_pos, hrC_pos.not_gt])))
  rw [hnorm_lt]
  -- Write `∏ φ, φ x = (-1)^(#neg) * ∏ φ, |φ x|`.
  have habs_pos : 0 < ∏ φ : K →+* ℝ, |φ x.val| :=
    Finset.prod_pos fun φ _ ↦ abs_pos.2 ((map_ne_zero_iff _ φ.injective).2 hx_ne)
  have h_sign_prod : ∏ φ : K →+* ℝ, φ x.val =
      (-1 : ℝ) ^ #{φ : K →+* ℝ | φ x.val < 0} * ∏ φ : K →+* ℝ, |φ x.val| := by
    have h_each (φ : K →+* ℝ) : φ x.val = (if φ x.val < 0 then (-1 : ℝ) else 1) * |φ x.val| := by
      by_cases hneg : φ x.val < 0
      · rw [ite_eq_left hneg, abs_of_neg hneg]; ring
      · rw [ite_eq_right hneg, abs_of_nonneg (not_lt.1 hneg), one_mul]
    conv_lhs => arg 2; ext φ; rw [h_each φ]
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [h_sign_prod, mul_neg_iff]
  simp only [habs_pos, habs_pos.not_gt, and_true, and_false]
  rcases Nat.even_or_odd #{φ : K →+* ℝ | φ x.val < 0} with hev | hodd
  · simp [hev.neg_one_pow, Nat.not_odd_iff_even.2 hev]
  · simp [hodd.neg_one_pow, hodd]

private lemma ofZMod_two_one_ne_zero : (ofZMod 2 1 : QZ) ≠ 0 := fun h0 ↦
  one_ne_zero (ofZMod_injective (n := 2) (h0.trans (map_zero _).symm))

/-- For every `b : Kˣ`, `abelianLift (quadQZChar (-1)) (artinMap Gal(Ω/K) (principalIdele b)) = 1`
if and only if `0 < Algebra.norm ℚ b.val`. -/
private lemma abelianLift_quadQZChar_neg_one_iff {K : Type} [Field K] [NumberField K] [Algebra K Ω]
    (b : Kˣ) :
    abelianLift (quadQZChar (-1 : Kˣ)) (artinMap Gal(Ω/K) (principalIdele b)) = 1 ↔
      0 < Algebra.norm ℚ b.val := by
  refine abelianLift_artinMap_principalIdele_eq_one_iff (fun c hc ↦ ?_) b
  -- `quadQZChar (-1)` is nonzero on every complex conjugation `c` since `c` negates `√(-1)`.
  obtain ⟨j, hj⟩ := hc
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω ((-1 : Kˣ) : K)) (by norm_num : 0 < 2)
  have hα_sq : α ^ 2 = -1 := by simpa using hα
  have h_qa := quadQZChar_apply_of_sq_eq (a := (-1 : Kˣ)) (α := α) hα c
  have hne_fix : c • α ≠ α := fun hfix ↦ by
    have hj_sq : (j α) ^ 2 = -1 := by rw [← map_pow, hα_sq]; simp
    have hj_real : star (j α) = j α := by rw [← hj, hfix]
    have him : (j α).im = 0 := Complex.conj_eq_iff_im.1 hj_real
    have hre_sq : (j α).re ^ 2 = -1 := by
      have h1 := congrArg Complex.re hj_sq
      simp [sq, Complex.mul_re, him] at h1
      linarith
    nlinarith [sq_nonneg (j α).re]
  rw [h_qa, ite_eq_right hne_fix]
  exact ofZMod_two_one_ne_zero

private lemma mul_qz_eq_one_or_half_local {y : Multiplicative QZ} (hy : y ^ 2 = 1) :
    y = 1 ∨ y = Multiplicative.ofAdd (ofZMod 2 1) := by
  have h2 : (2 : ℕ) • y.toAdd = 0 := by
    rw [two_nsmul]
    simpa [sq] using congrArg Multiplicative.toAdd hy
  obtain ⟨x, hx⟩ := exists_ofZMod h2
  fin_cases x
  · left
    apply Multiplicative.toAdd.injective
    exact hx.symm.trans (map_zero _)
  · right
    apply Multiplicative.toAdd.injective
    exact hx.symm

/-- **Product-formula witness for non-totally-positive `a : Kˣ`:** if `a` is negative at some real
embedding of `K`, then there exists `c : Kˣ` such that
`abelianLift (quadQZChar a) (artinMap Gal(Ω/K) (principalIdele c)) ≠ 1`. -/
private lemma exists_abelianLift_quadQZChar_ne_one_of_not_isTotallyPositive
    {K : Type} [Field K] [NumberField K] [Algebra K Ω] {a : Kˣ} (ha : ¬IsTotallyPositive a.val) :
    ∃ c : Kˣ, abelianLift (quadQZChar a) (artinMap Gal(Ω/K) (principalIdele c)) ≠ 1 := by
  have hfin_emb : Finite (K →+* ℝ) := by
    have hinj : Function.Injective (fun σ : K →+* ℝ ↦ Complex.ofRealHom.comp σ) := fun σ₁ σ₂ h ↦ by
      ext x; exact Complex.ofReal_injective (RingHom.congr_fun h x)
    exact Finite.of_injective _ hinj
  let _ : Fintype (K →+* ℝ) := Fintype.ofFinite (K →+* ℝ)
  have h_not_pos : ¬∀ σ : K →+* ℝ, 0 < σ a.val := ha
  push Not at h_not_pos
  obtain ⟨φ, hφ_le⟩ := h_not_pos
  have hφ_ne : φ a.val ≠ 0 := (map_ne_zero_iff _ φ.injective).2 a.ne_zero
  have hφ_lt : φ a.val < 0 := lt_of_le_of_ne hφ_le hφ_ne
  -- Helper: comparing `abelianLift (quadQZChar a) (artinMap (principalIdele c))` with `-1` via
  -- `hilbertSymbol v (-a) c = 1` for all `v`.
  have h_of_neg_sym {c : Kˣ}
      (h_triv : ∀ v : FinPlace K, hilbertSymbol v (-a) (ideleAt v (principalIdele c)) = 1)
      (h_norm_neg : Algebra.norm ℚ c.val < 0) :
      abelianLift (quadQZChar a) (artinMap Gal(Ω/K) (principalIdele c)) ≠ 1 := by
    have h_eq_loc (v : FinPlace K) :
        abelianLift (quadQZChar a) (artinAt Gal(Ω/K) v (ideleAt v (principalIdele c))) =
          abelianLift (quadQZChar (-1 : Kˣ)) (artinAt Gal(Ω/K) v (ideleAt v (principalIdele c))) := by
      have h1 : hilbertSymbol v a (ideleAt v (principalIdele c)) =
          hilbertSymbol v (-1 : Kˣ) (ideleAt v (principalIdele c)) := by
        have ha_eq : a = (-1 : Kˣ) * (-a) := by simp
        conv_lhs => rw [ha_eq]
        rw [hilbertSymbol_mul_left, h_triv v, mul_one]
      have hiff : abelianLift (quadQZChar a) (artinAt Gal(Ω/K) v (ideleAt v (principalIdele c))) = 1 ↔
          abelianLift (quadQZChar (-1 : Kˣ)) (artinAt Gal(Ω/K) v (ideleAt v (principalIdele c))) = 1 := by
        rw [← hilbertSymbol_eq_one_iff, ← hilbertSymbol_eq_one_iff, h1]
      have hne_half : Multiplicative.ofAdd (ofZMod 2 1) ≠ (1 : Multiplicative QZ) := fun h ↦
        ofZMod_two_one_ne_zero (congrArg Multiplicative.toAdd h)
      rcases mul_qz_eq_one_or_half_local (abelianLift_quadQZChar_sq a (artinAt Gal(Ω/K) v (ideleAt v (principalIdele c)))) with hL | hL <;>
      rcases mul_qz_eq_one_or_half_local (abelianLift_quadQZChar_sq (-1 : Kˣ) (artinAt Gal(Ω/K) v (ideleAt v (principalIdele c)))) with hR | hR
      · rw [hL, hR]
      · exact absurd (hiff.1 hL) (by rw [hR]; exact hne_half)
      · exact absurd (hiff.2 hR) (by rw [hL]; exact hne_half)
      · rw [hL, hR]
    have h_eq_glob :
        abelianLift (quadQZChar a) (artinMap Gal(Ω/K) (principalIdele c)) =
          abelianLift (quadQZChar (-1 : Kˣ)) (artinMap Gal(Ω/K) (principalIdele c)) := by
      rw [abelianLift_artinMap_eq_finprod, abelianLift_artinMap_eq_finprod]
      exact finprod_congr h_eq_loc
    rw [h_eq_glob]
    intro h1
    have hpos := (abelianLift_quadQZChar_neg_one_iff c).1 h1
    linarith
  rcases Nat.even_or_odd #{σ : K →+* ℝ | σ a.val < 0} with h_even | h_odd
  · -- Case 2: `#S_a` is even (and `≥ 2`, since `φ ∈ S_a`). Choose `y : K` small at `φ` and large
    -- at every other `σ ∈ S_a \ {φ}`, so `c = 1 + a * y^2` is negative on `S_a \ {φ}` (odd size!).
    let f : (K →+* ℝ) → ℝ := fun σ ↦
      if σ = φ then 0 else if σ a.val < 0 then Real.sqrt (2 / |σ a.val|) + 2 else 0
    have hδ_pos : 0 < min (1 : ℝ) (Real.sqrt (1 / (2 * |φ a.val|))) := by
      have h1 : 0 < |φ a.val| := abs_pos.2 hφ_ne
      exact lt_min one_pos (Real.sqrt_pos.2 (by positivity))
    obtain ⟨y, hy⟩ := exists_approx_real f hδ_pos
    have hφ_c_pos : 0 < 1 + φ a.val * (φ y) ^ 2 := by
      have h1 : |φ y| < Real.sqrt (1 / (2 * |φ a.val|)) := by
        have h := (hy φ).trans_le (min_le_right _ _)
        simpa [f] using h
      have hsq : (φ y) ^ 2 < 1 / (2 * |φ a.val|) := by
        have h2 : |φ y| ^ 2 < (Real.sqrt (1 / (2 * |φ a.val|))) ^ 2 :=
          pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
        have h3 : (0 : ℝ) ≤ 1 / (2 * |φ a.val|) := by positivity
        rwa [sq_abs, Real.sq_sqrt h3] at h2
      have habs : |φ a.val| = -φ a.val := abs_of_neg hφ_lt
      have hmul : (-φ a.val) * (φ y) ^ 2 < 1 / 2 := by
        have h3 : (-φ a.val) * (φ y) ^ 2 < (-φ a.val) * (1 / (2 * |φ a.val|)) :=
          mul_lt_mul_of_pos_left hsq (by linarith)
        have h4 : (-φ a.val) * (1 / (2 * |φ a.val|)) = 1 / 2 := by
          rw [habs]; field_simp [hφ_ne]
        linarith
      linarith
    have hc_ne : (1 : K) + a.val * y ^ 2 ≠ 0 := fun h0 ↦ by
      have h1 : φ ((1 : K) + a.val * y ^ 2) = 0 := by rw [h0, map_zero]
      rw [map_add, map_one, map_mul, map_pow] at h1
      linarith
    let c : Kˣ := Units.mk0 (1 + a.val * y ^ 2) hc_ne
    have hc_neg_iff (σ : K →+* ℝ) : σ c.val < 0 ↔ σ ≠ φ ∧ σ a.val < 0 := by
      have hσ_val : σ c.val = 1 + σ a.val * (σ y) ^ 2 := by
        simp [c, map_add, map_one, map_mul, map_pow]
      rw [hσ_val]
      constructor
      · intro hlt
        refine ⟨fun hEq ↦ by subst hEq; linarith, ?_⟩
        by_contra hge
        push Not at hge
        nlinarith [sq_nonneg (σ y)]
      · rintro ⟨hneq, hlt⟩
        have hσ_ne : σ a.val ≠ 0 := hlt.ne
        have h1 : |σ y - (Real.sqrt (2 / |σ a.val|) + 2)| < 1 := by
          have h := (hy σ).trans_le (min_le_left _ _)
          simpa [f, hneq, hlt] using h
        have h2 : Real.sqrt (2 / |σ a.val|) + 1 < σ y := by linarith [(abs_lt.1 h1).1]
        have h3 : Real.sqrt (2 / |σ a.val|) < σ y := by linarith
        have hsq : 2 / |σ a.val| < (σ y) ^ 2 := by
          have h4 : (Real.sqrt (2 / |σ a.val|)) ^ 2 < (σ y) ^ 2 :=
            pow_lt_pow_left₀ h3 (Real.sqrt_nonneg _) two_ne_zero
          rwa [Real.sq_sqrt (by positivity)] at h4
        have habs : |σ a.val| = -σ a.val := abs_of_neg hlt
        have hmul : 2 < (-σ a.val) * (σ y) ^ 2 := by
          have h4 := mul_lt_mul_of_pos_left hsq (show 0 < -σ a.val by linarith)
          have h5 : (-σ a.val) * (2 / |σ a.val|) = 2 := by
            rw [habs]; field_simp [hσ_ne]
          linarith
        linarith
    have hcard_c : #{σ : K →+* ℝ | σ c.val < 0} = #{σ : K →+* ℝ | σ a.val < 0} - 1 := by
      have h_eq : Finset.univ.filter (fun σ : K →+* ℝ ↦ σ c.val < 0) =
          (Finset.univ.filter (fun σ : K →+* ℝ ↦ σ a.val < 0)).erase φ := by
        ext σ; simp [hc_neg_iff]
      rw [h_eq, Finset.card_erase_of_mem
        (s := Finset.univ.filter fun σ : K →+* ℝ ↦ σ a.val < 0)
        (Finset.mem_filter.2 ⟨Finset.mem_univ φ, hφ_lt⟩)]
    have hcard_pos : 0 < #{σ : K →+* ℝ | σ a.val < 0} :=
      Finset.card_pos.2 ⟨φ, Finset.mem_filter.2 ⟨Finset.mem_univ φ, hφ_lt⟩⟩
    have h_odd_c : Odd #{σ : K →+* ℝ | σ c.val < 0} := by
      rw [hcard_c]
      obtain ⟨m, hm⟩ := h_even
      have hm_pos : 0 < m := by omega
      exact ⟨m - 1, by omega⟩
    exact ⟨c, h_of_neg_sym (fun v ↦ hilbertSymbol_neg_one_add_mul_sq v a (y := y) (c := c) rfl)
      ((norm_rat_lt_zero_iff_odd_card_neg c).2 h_odd_c)⟩
  · -- Case 1: `#S_a` is odd. Take `c = a` directly using `(-a, a)_v = 1`.
    refine ⟨a, ?_⟩
    have h_triv (v : FinPlace K) :
        hilbertSymbol v (-a) (ideleAt v (principalIdele a)) = 1 := by
      rw [hilbertSymbol_eq_one_iff_exists_sq_sub_mul_sq]
      refine ⟨0, 1, ?_⟩
      have hval : (ideleAt v (principalIdele a)).val = algebraMap K (LocField v) a.val := rfl
      rw [hval, Units.val_neg, map_neg]
      ring
    exact h_of_neg_sym h_triv ((norm_rat_lt_zero_iff_odd_card_neg a).2 h_odd)

/-- Any quadratic Galois character `ξ : QZChar Gal(Ω/K)` (`2 • ξ = 0`, `ξ ≠ 0`) equals
`quadQZChar a` for some `a : Kˣ`. -/
private lemma exists_quadQZChar_eq_of_two_nsmul_eq_zero {K : Type} [Field K] [NumberField K]
    [Algebra K Ω] (ξ : QZChar Gal(Ω/K)) (h2 : 2 • ξ = 0) (hξ : ξ ≠ 0) :
    ∃ a : Kˣ, ξ = quadQZChar a := by
  have hξ_ne : ∃ τ : Gal(Ω/K), ξ.val τ ≠ 0 := by
    by_contra h
    push Not at h
    exact hξ (Subtype.ext (funext h))
  obtain ⟨τ, hτ⟩ := hξ_ne
  let U : Subgroup Gal(Ω/K) := ker ξ
  have hU_open : U.IsOpen := isOpen_ker ξ
  have hU_fin : Finite (Gal(Ω/K) ⧸ U) := U.quotient_finite_of_isOpen hU_open
  let M : IntermediateField K Ω := fixedFieldOf U
  have hU_ne_top : U ≠ ⊤ := fun htop ↦ hτ ((QZChar.mem_ker_iff ξ).1 (htop.ge (Subgroup.mem_top τ)))
  have hM_ne_bot : M ≠ ⊥ := fun hbot ↦ hU_ne_top <| by
    rw [← fixingSubgroup_fixedFieldOf U]
    change fixingSubgroup Gal(Ω/K) (M : Set Ω) = ⊤
    rw [hbot]
    ext g
    simp only [Subgroup.mem_top, iff_true]
    intro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact g.commutes r
  have h_exists_x : ∃ x : Ω, x ∈ M ∧ x ∉ (⊥ : IntermediateField K Ω) := by
    by_contra h
    push Not at h
    exact hM_ne_bot (le_antisymm (fun x hx ↦ h x hx) bot_le)
  obtain ⟨α, hαM, hα_notK⟩ := h_exists_x
  have h_val_half (g : Gal(Ω/K)) : ξ.val g = 0 ∨ ξ.val g = ofZMod 2 1 := by
    have hg2 : (2 : ℕ) • ξ.val g = 0 := congrFun (congrArg Subtype.val h2) g
    rcases Fin.exists_fin_two.1 (exists_ofZMod hg2) with h0 | h1
    · left; exact h0.symm.trans (map_zero _)
    · right; exact h1.symm
  have h_val_τ : ξ.val τ = ofZMod 2 1 := (h_val_half τ).resolve_left hτ
  have h_mul (g₁ g₂ : Gal(Ω/K)) : ξ.val (g₁ * g₂) = ξ.val g₁ + ξ.val g₂ := ξ.property.2 g₁ g₂
  have h_inv (g : Gal(Ω/K)) : ξ.val g⁻¹ = -ξ.val g := by
    have h1 : ξ.val (g⁻¹ * g) = ξ.val g⁻¹ + ξ.val g := h_mul g⁻¹ g
    have h0 : ξ.val 1 = 0 := by
      have := h_mul 1 1
      simpa using this.symm
    rw [inv_mul_cancel, h0] at h1
    exact eq_neg_of_add_eq_zero_left h1.symm
  have h_mem_or (g : Gal(Ω/K)) : g ∈ U ∨ τ⁻¹ * g ∈ U := by
    rcases h_val_half g with h0 | h1
    · exact Or.inl ((QZChar.mem_ker_iff ξ).2 h0)
    · right
      rw [QZChar.mem_ker_iff, h_mul, h_inv, h_val_τ, h1, neg_add_cancel]
  have h_tau_sq : τ * τ ∈ U := by
    rw [QZChar.mem_ker_iff, h_mul, ← two_nsmul]
    exact congrFun (congrArg Subtype.val h2) τ
  let β : Ω := α - τ • α
  have hβ_ne : β ≠ 0 := by
    intro h0
    have hfix_τ : τ • α = α := (sub_eq_zero.1 h0).symm
    have hfix_all (g : Gal(Ω/K)) : g • α = α := by
      rcases h_mem_or g with hg | hτg
      · exact hαM ⟨g, hg⟩
      · have h1 : (τ⁻¹ * g) • α = α := hαM ⟨τ⁻¹ * g, hτg⟩
        calc g • α = τ • ((τ⁻¹ * g) • α) := by rw [← mul_smul, mul_inv_cancel_left]
          _ = τ • α := by rw [h1]
          _ = α := hfix_τ
    have hα_bot : α ∈ (⊥ : IntermediateField K Ω) := by
      rw [← fixedFieldOf_fixingSubgroup (Γ := Gal(Ω/K)) (⊥ : IntermediateField K Ω)]
      exact fun ⟨g, _⟩ ↦ hfix_all g
    exact hα_notK hα_bot
  have hτ_β : τ • β = -β := by
    have h1 : τ • (τ • α) = α := by
      rw [← mul_smul]
      exact hαM ⟨τ * τ, h_tau_sq⟩
    simp only [β, smul_sub, h1, neg_sub]
  have hU_β (g : Gal(Ω/K)) (hg : g ∈ U) : g • β = β := by
    have hg_α : g • α = α := hαM ⟨g, hg⟩
    have hτg_U : τ⁻¹ * g * τ ∈ U := by
      rw [QZChar.mem_ker_iff, h_mul, h_mul, h_inv, (QZChar.mem_ker_iff ξ).1 hg,
        add_zero, neg_add_cancel]
    have h1 : g • (τ • α) = τ • α := by
      have h2 : (τ⁻¹ * g * τ) • α = α := hαM ⟨τ⁻¹ * g * τ, hτg_U⟩
      calc g • (τ • α) = τ • ((τ⁻¹ * g * τ) • α) := by
            rw [← mul_smul, ← mul_smul, mul_assoc, ← mul_assoc τ, mul_inv_cancel, one_mul, mul_smul]
        _ = τ • α := by rw [h2]
    simp only [β, smul_sub, hg_α, h1]
  have hβ_sq_fix (g : Gal(Ω/K)) : g • (β ^ 2) = β ^ 2 := by
    rcases h_mem_or g with hg | hτg
    · rw [smul_pow', hU_β g hg]
    · have h1 : g • β = -β := by
        calc g • β = τ • ((τ⁻¹ * g) • β) := by rw [← mul_smul, mul_inv_cancel_left]
          _ = τ • β := by rw [hU_β _ hτg]
          _ = -β := hτ_β
      rw [smul_pow', h1, neg_sq]
  have hβ_sq_mem : β ^ 2 ∈ (⊥ : IntermediateField K Ω) := by
    rw [← fixedFieldOf_fixingSubgroup (Γ := Gal(Ω/K)) (⊥ : IntermediateField K Ω)]
    exact fun ⟨g, _⟩ ↦ hβ_sq_fix g
  obtain ⟨a₀, ha₀⟩ := IntermediateField.mem_bot.1 hβ_sq_mem
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ hβ_ne (by
    have hsq0 : β ^ 2 = 0 := by rw [← ha₀, h0, map_zero]
    exact eq_zero_of_pow_eq_zero hsq0)
  let a : Kˣ := Units.mk0 a₀ ha₀_ne
  refine ⟨a, Subtype.ext (funext fun g ↦ ?_)⟩
  have h_qa := quadQZChar_apply_of_sq_eq (a := a) (α := β) ha₀.symm g
  rcases h_mem_or g with hg | hτg
  · rw [(QZChar.mem_ker_iff ξ).1 hg, h_qa, ite_eq_left (hU_β g hg)]
  · have hg_val : ξ.val g = ofZMod 2 1 := by
      have h1 := (QZChar.mem_ker_iff ξ).1 hτg
      rw [h_mul, h_inv, h_val_τ] at h1
      have h2 := congrArg (ofZMod 2 1 + ·) h1
      simpa using h2
    have hg_neg : g • β = -β := by
      calc g • β = τ • ((τ⁻¹ * g) • β) := by rw [← mul_smul, mul_inv_cancel_left]
        _ = τ • β := by rw [hU_β _ hτg]
        _ = -β := hτ_β
    have hg_ne : g • β ≠ β := fun hEq ↦ hβ_ne <| by
      have h2 : (2 : Ω) * β = 0 := by linear_combination hEq.symm.trans hg_neg
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    rw [hg_val, h_qa, ite_eq_right hg_ne]

/-- **Wide characters kill all complex conjugations:** if `ψ : QZChar Gal(Ω/K)` satisfies
`abelianLift ψ (artinMap Gal(Ω/K) (principalIdele x)) = 1` for every `x : Kˣ`, then
`ψ.val c = 0` for every complex conjugation `c : Gal(Ω/K)`. -/
theorem qzChar_apply_isComplexConj_eq_zero_of_forall_principalIdele
    {K : Type} [Field K] [NumberField K] [Algebra K Ω] (ψ : QZChar Gal(Ω/K))
    (hψ : ∀ x : Kˣ, abelianLift ψ (artinMap Gal(Ω/K) (principalIdele x)) = 1)
    {c : Gal(Ω/K)} (hc : IsComplexConj c) : ψ.val c = 0 := by
  by_contra hψc
  have hψ_mul (g₁ g₂ : Gal(Ω/K)) : ψ.val (g₁ * g₂) = ψ.val g₁ + ψ.val g₂ := by
    simpa using ψ.property.2 g₁ g₂
  -- Restrict `ψ` to `U := ker (2 • ψ)` and its fixed field `L := fixedFieldOf U`.
  let U : Subgroup Gal(Ω/K) := ker (2 • ψ)
  have hU_open : U.IsOpen := isOpen_ker (2 • ψ)
  have hU_fin : Finite (Gal(Ω/K) ⧸ U) := U.quotient_finite_of_isOpen hU_open
  let L : IntermediateField K Ω := fixedFieldOf U
  have hcU : c ∈ U := by
    rw [QZChar.mem_ker_iff]
    change 2 • ψ.val c = 0
    have h0 : ψ.val 1 = 0 := by
      have := hψ_mul 1 1
      simpa using this.symm
    rw [two_nsmul, ← hψ_mul c c, hc.mul_self, h0]
  -- Restriction homomorphism `r : Gal(Ω/L) →* Gal(Ω/K)` landing in `U`.
  let r : Gal(Ω/L) →* Gal(Ω/K) :=
    { toFun := fun g ↦ g.restrictScalars K
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hr_mem_U (g : Gal(Ω/L)) : r g ∈ U := by
    rw [← fixingSubgroup_fixedFieldOf U]
    intro ⟨x, hx⟩
    exact g.commutes ⟨x, hx⟩
  -- `ker (ψ ∘ r)` is open in `Gal(Ω/L)`, so `ψ ∘ r` is continuous into discrete `QZ`.
  have h_ker_open : ((ker ψ).comap r).IsOpen := by
    have hV_fin : Finite (Gal(Ω/K) ⧸ ker ψ) := (ker ψ).quotient_finite_of_isOpen (isOpen_ker ψ)
    obtain ⟨α, hα⟩ := Field.exists_primitive_element K (fixedFieldOf (ker ψ))
    have hsub_le : MulAction.stabilizer Gal(Ω/L) (α : Ω) ≤ (ker ψ).comap r := by
      intro g hg
      change g.restrictScalars K ∈ ker ψ
      rw [← fixingSubgroup_fixedFieldOf (ker ψ)]
      intro ⟨x, hx⟩
      let E : IntermediateField K (fixedFieldOf (ker ψ)) :=
        { (RingHom.eqLocus ((g.restrictScalars K).toRingHom.comp (fixedFieldOf (ker ψ)).val.toRingHom)
            (fixedFieldOf (ker ψ)).val.toRingHom) with
          inv_mem' := fun t ht ↦ by
            change (g.restrictScalars K) (t⁻¹ : Ω) = (t⁻¹ : Ω)
            rw [map_inv₀]; exact congrArg Inv.inv ht
          algebraMap_mem' := fun t ↦ by
            change (g.restrictScalars K) (algebraMap K Ω t) = algebraMap K Ω t
            exact (g.restrictScalars K).commutes t }
      have hE_top : E = ⊤ := eq_top_iff.2 (hα ▸ IntermediateField.adjoin_simple_le_iff.2 hg)
      have hxE : (⟨x, hx⟩ : fixedFieldOf (ker ψ)) ∈ E := by rw [hE_top]; trivial
      exact hxE
    exact Subgroup.isOpen_mono hsub_le (IsProGalois.isOpen_stabilizer (α : Ω))
  let ξ : QZChar Gal(Ω/L) :=
    ⟨fun g ↦ ψ.val (r g), by
      refine ⟨?_, fun g₁ g₂ ↦ by simpa using hψ_mul (r g₁) (r g₂)⟩
      rw [continuous_discrete_rng]
      intro y
      rw [isOpen_iff_mem_nhds]
      intro g hg
      have h_coset_open : IsOpen ((fun h : Gal(Ω/L) ↦ g * h) '' ((ker ψ).comap r : Set Gal(Ω/L))) :=
        (Homeomorph.mulLeft g).isOpenMap _ h_ker_open
      refine Filter.mem_of_superset (h_coset_open.mem_nhds ⟨1, one_mem _, mul_one g⟩) ?_
      rintro _ ⟨h, hh, rfl⟩
      change ψ.val (r (g * h)) = y
      rw [map_mul, hψ_mul, (QZChar.mem_ker_iff ψ).1 hh, add_zero]
      exact hg⟩
  have hξ2 : 2 • ξ = 0 := by
    ext g
    have hgU : r g ∈ U := hr_mem_U g
    exact (QZChar.mem_ker_iff (2 • ψ)).1 hgU
  -- Lift `c ∈ U` to `cL : Gal(Ω/L)`.
  let cL : Gal(Ω/L) := AlgEquiv.ofRingEquiv (f := c.toRingEquiv) fun x ↦ by
    have hfix := (fixingSubgroup_fixedFieldOf U).ge hcU
    exact hfix ⟨x.1, x.2⟩
  have hξ_cL : ξ.val cL ≠ 0 := hψc
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ hξ_cL (congrFun (congrArg Subtype.val h0) cL)
  have hcL_conj : IsComplexConj cL := by
    obtain ⟨j, hj⟩ := hc
    exact ⟨j, hj⟩
  -- Pullback of `ξ ∘ artinMap` to `principalIdele b` vanishes for every `b : Lˣ`.
  have hξ_rat (b : Lˣ) : abelianLift ξ (artinMap Gal(Ω/L) (principalIdele b)) = 1 := by
    obtain ⟨u, hu⟩ : ∃ u : Gal(Ω/L), (u : TopologicalAbelianization Gal(Ω/L)) =
        artinMap Gal(Ω/L) (principalIdele b) := QuotientGroup.mk_surjective _
    have h_norm : artinMap Gal(Ω/K) ((principalIdele b).map (adeleNorm K L)) = (r u : Gal(Ω/K)) :=
      artinMap_map_adeleNorm hu.symm 1 (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [map_adeleNorm_principalIdele] at h_norm
    have h1 : abelianLift ξ (artinMap Gal(Ω/L) (principalIdele b)) =
        Multiplicative.ofAdd (ξ.val u) := by
      rw [← hu]; rfl
    have h2 : abelianLift ψ (artinMap Gal(Ω/K) (principalIdele (b.map (Algebra.norm K)))) =
        Multiplicative.ofAdd (ψ.val (r u)) := by
      rw [h_norm]; rfl
    rw [h1]
    exact h2.symm.trans (hψ (b.map (Algebra.norm K)))
  -- By Kummer theory `ξ = quadQZChar a` for some `a : Lˣ`.
  obtain ⟨a, ha_eq⟩ := exists_quadQZChar_eq_of_two_nsmul_eq_zero ξ hξ2 hξ_ne
  have ha_not_pos : ¬IsTotallyPositive a.val := fun ha_pos ↦
    hξ_cL (by rw [ha_eq]; exact quadQZChar_eq_zero_of_isComplexConj ha_pos hcL_conj)
  obtain ⟨b, hb⟩ := exists_abelianLift_quadQZChar_ne_one_of_not_isTotallyPositive ha_not_pos
  exact hb (ha_eq ▸ hξ_rat b)

/-! ## Section 2: Wide ray-class character → cyclic totally real extension `F / k` -/

/-- If `I ⊔ m = ⊤` in a commutative ring, then `I ^ n ⊔ m = ⊤` for all `n : ℕ`. -/
private lemma sup_pow_left_eq_top_of_sup_eq_top {R : Type*} [CommRing R] {I m : Ideal R}
    (hcop : I ⊔ m = ⊤) (n : ℕ) : I ^ n ⊔ m = ⊤ := by
  by_contra h
  obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal _ h
  exact hP_max.ne_top (top_unique (hcop ▸ sup_le
    (hP_max.isPrime.le_of_pow_le (le_sup_left.trans hle)) (le_sup_right.trans hle)))

/-- Every wide ray-class character `θ : RayClassCharacter k m` (`m ≠ ⊥`) has finite order on ideals
coprime to `m`: there exists `N > 0` such that `(θ I) ^ N = 1` for every `I ≠ ⊥` with `I ⊔ m = ⊤`. -/
private lemma exists_pow_eq_one_of_isEvenRayChar {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) {θ : DedekindZetaZeroFree.RayClassCharacter k m}
    (hθ : IsEvenRayChar θ) :
    ∃ N : ℕ, 0 < N ∧ ∀ I : Ideal (𝓞 k), I ≠ ⊥ → I ⊔ m = ⊤ → θ I ^ N = 1 := by
  have : Finite (𝓞 k ⧸ m) := Ideal.finiteQuotientOfFreeOfNeBot m hm
  let : Fintype (𝓞 k ⧸ m)ˣ := Fintype.ofFinite _
  let h_cl : ℕ := classNumber k
  let M : ℕ := Fintype.card (𝓞 k ⧸ m)ˣ
  have h_cl_pos : 0 < h_cl := Fintype.card_pos
  have hM_pos : 0 < M := Fintype.card_pos
  refine ⟨h_cl * M, Nat.mul_pos h_cl_pos hM_pos, fun I hI hcop ↦ ?_⟩
  -- `I ^ h_cl` is principal, say `Ideal.span {α}`.
  have h_mk_pow : (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩) ^ h_cl = 1 :=
    pow_card_eq_one
  have h_eq1 : ClassGroup.mk0 ⟨I ^ h_cl, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero h_cl hI)⟩ = 1 := by
    have hpow : (⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ : nonZeroDivisors (Ideal (𝓞 k))) ^ h_cl =
        ⟨I ^ h_cl, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero h_cl hI)⟩ := by
      ext; simp
    rw [← hpow, map_pow]
    exact h_mk_pow
  obtain ⟨α, hα_ne, hα_span⟩ : ∃ α : 𝓞 k, α ≠ 0 ∧ I ^ h_cl = Ideal.span {α} := by
    obtain ⟨α, hα⟩ := ((ClassGroup.mk0_eq_one_iff _).1 h_eq1).principal
    have hα_ne : α ≠ 0 := fun h0 ↦ pow_ne_zero h_cl hI (by
      rw [hα, h0]; simp)
    exact ⟨α, hα_ne, hα⟩
  -- Since `I ⊔ m = ⊤`, `α` is a unit modulo `m`, so `α ^ M - 1 ∈ m`.
  have hα_cop : Ideal.span {α} ⊔ m = ⊤ := by
    rw [← hα_span]
    exact sup_pow_left_eq_top_of_sup_eq_top hcop h_cl
  have hα_unit : IsUnit (Ideal.Quotient.mk m α) := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hα_cop
    obtain ⟨u, hu, v, hv, huv⟩ := hα_cop
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hu
    exact IsUnit.of_mul_eq_one (Ideal.Quotient.mk m r) (by
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk m), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      have h_eq : α * r - 1 = -v := by linear_combination huv
      rw [h_eq]
      exact m.neg_mem hv)
  obtain ⟨u, hu⟩ := hα_unit
  have hu_pow : u ^ M = 1 := pow_card_eq_one
  have hα_pow_sub : α ^ M - 1 ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, ← hu,
      ← Units.val_pow_eq_pow_val, hu_pow, Units.val_one, sub_self]
  have h_pow_span : I ^ (h_cl * M) = Ideal.span {α ^ M} := by
    rw [pow_mul, hα_span, Ideal.span_singleton_pow]
  have h_map_pow : ∀ n : ℕ, θ (I ^ n) = θ I ^ n := by
    intro n
    induction n with
    | zero => simp [θ.map_top']
    | succ n ih => rw [pow_succ, pow_succ, θ.map_mul', ih]
  rw [← h_map_pow, h_pow_span]
  exact hθ (α ^ M) (pow_ne_zero M hα_ne) hα_pow_sub

/-- At any finite place `v : FinPlace k`, `m ≤ v.asIdeal` iff `v` appears in the finite set
`modPrimes m` of primes dividing `m`. -/
private def modPrimes {k : Type} [Field k] [NumberField k] (m : Ideal (𝓞 k)) :
    Finset (FinPlace k) :=
  (m.absNorm.primeFactors.biUnion fun p ↦ finPlacesAbove k p).filter fun v ↦ m ≤ v.asIdeal

private lemma mem_modPrimes_iff {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (v : FinPlace k) :
    v ∈ modPrimes m ↔ m ≤ v.asIdeal := by
  simp only [modPrimes, Finset.mem_filter, Finset.mem_biUnion, Nat.mem_primeFactors,
    and_iff_right_iff_imp]
  intro hle
  have : v.asIdeal.IsPrime := v.isPrime
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  have hmem_N : (m.absNorm : 𝓞 k) ∈ v.asIdeal := hle (Ideal.absNorm_mem m)
  have hN_ne : m.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 hm
  have hp_prime : (v.asIdeal.under ℤ).absNorm.Prime := Nat.absNorm_under_prime v.asIdeal
  set p : ℕ := (v.asIdeal.under ℤ).absNorm
  have hp_mem : (p : 𝓞 k) ∈ v.asIdeal := by
    obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (v.asIdeal.under ℤ)
    have ha_abs : a.natAbs = p := by
      have h := congrArg Ideal.absNorm ha
      rw [Ideal.absNorm_span_singleton, Algebra.norm_self] at h
      simpa [p] using h.symm
    have hp_under : (p : ℤ) ∈ v.asIdeal.under ℤ := by
      rw [ha, Ideal.mem_span_singleton, ← Int.natAbs_dvd_natAbs, ha_abs, Int.natAbs_natCast]
    simpa [Ideal.mem_under] using hp_under
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_dvd : p ∣ m.absNorm := (v.natCast_mem_iff_dvd hp_mem).1 hmem_N
  exact ⟨p, ⟨hp_prime, hp_dvd, hN_ne⟩, (mem_finPlacesAbove_iff hp_prime).2 hp_mem⟩

/-- The `v`-adic exponent `e_v` of a nonzero ideal `m` at `v : FinPlace k`. -/
private def modExp {k : Type} [Field k] [NumberField k] (m : Ideal (𝓞 k))
    (v : FinPlace k) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors m).count v.asIdeal

private lemma modExp_pos_of_mem {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) {v : FinPlace k} (hv : v ∈ modPrimes m) :
    0 < modExp m v := by
  have hle : m ≤ v.asIdeal := (mem_modPrimes_iff hm v).1 hv
  have h_mem : v.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors m :=
    (Ideal.mem_normalizedFactors_iff hm).2 ⟨v.isPrime, hle⟩
  exact Multiset.count_pos.2 h_mem

private lemma prod_modPrimes_pow_modExp {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) :
    ∏ v ∈ modPrimes m, v.asIdeal ^ modExp m v = m := by
  have h_prod : (UniqueFactorizationMonoid.normalizedFactors m).prod = m :=
    associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hm)
  have h_count (s : Multiset (Ideal (𝓞 k))) :
      s.prod = ∏ P ∈ s.toFinset, P ^ s.count P := by
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      by_cases ha : a ∈ s
      · have hto : (a ::ₘ s).toFinset = s.toFinset := by
          ext x; simp [ha]
        rw [Multiset.prod_cons, ih, hto, ← Finset.mul_prod_erase s.toFinset _ (Multiset.mem_toFinset.2 ha),
          ← Finset.mul_prod_erase s.toFinset _ (Multiset.mem_toFinset.2 ha), ← mul_assoc]
        congr 1
        · rw [Multiset.count_cons_self, pow_succ']
        · refine Finset.prod_congr rfl fun P hP ↦ ?_
          rw [Multiset.count_cons_of_ne (Finset.mem_erase.1 hP).1]
      · have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by
          ext x; simp
        rw [Multiset.prod_cons, ih, hto, Finset.prod_insert (by simpa using ha),
          Multiset.count_cons_self, Multiset.count_eq_zero.2 ha, pow_one]
        congr 1
        refine Finset.prod_congr rfl fun P hP ↦ ?_
        have hne : P ≠ a := fun h ↦ ha (h ▸ Multiset.mem_toFinset.1 hP)
        rw [Multiset.count_cons_of_ne hne]
  conv_rhs => rw [← h_prod, h_count]
  refine Finset.prod_bij (fun v _ ↦ v.asIdeal) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Multiset.mem_toFinset]
    exact (Ideal.mem_normalizedFactors_iff hm).2 ⟨v.isPrime, (mem_modPrimes_iff hm v).1 hv⟩
  · intro v₁ _ v₂ _ h
    exact IsDedekindDomain.HeightOneSpectrum.ext h
  · intro P hP
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hm] at hP
    have hP_ne : P ≠ ⊥ := fun h0 ↦ hm (le_bot_iff.1 (h0 ▸ hP.2))
    let v : FinPlace k := ⟨P, hP.1, hP_ne⟩
    exact ⟨v, (mem_modPrimes_iff hm v).2 hP.2, rfl⟩
  · intro v _
    rfl

private lemma sup_pow_eq_top_of_ne {k : Type} [Field k] [NumberField k]
    {v₁ v₂ : FinPlace k} (hne : v₁ ≠ v₂) (n₁ n₂ : ℕ) :
    v₁.asIdeal ^ n₁ ⊔ v₂.asIdeal ^ n₂ = ⊤ := by
  by_contra h
  obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal _ h
  have h1 : v₁.asIdeal = P := v₁.isMaximal.eq_of_le hP_max.ne_top
    (hP_max.isPrime.le_of_pow_le (le_sup_left.trans hle))
  have h2 : v₂.asIdeal = P := v₂.isMaximal.eq_of_le hP_max.ne_top
    (hP_max.isPrime.le_of_pow_le (le_sup_right.trans hle))
  exact hne (IsDedekindDomain.HeightOneSpectrum.ext (h1.trans h2.symm))

private lemma mem_ideal_iff_forall_modExp {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (x : 𝓞 k) :
    x ∈ m ↔ ∀ v ∈ modPrimes m,
      Valued.v (algebraMap (𝓞 k) (LocField v) x) ≤ WithZero.exp (-(modExp m v : ℤ)) := by
  have h_le_iff (v : FinPlace k) :
      Valued.v (algebraMap (𝓞 k) (LocField v) x) ≤ WithZero.exp (-(modExp m v : ℤ)) ↔
        x ∈ v.asIdeal ^ modExp m v := by
    rw [IsScalarTower.algebraMap_apply (𝓞 k) k (LocField v), v_algebraMap_eq_valuation,
      v.valuation_of_algebraMap, v.intValuation_le_pow_iff_dvd, Ideal.dvd_span_singleton]
  simp_rw [h_le_iff]
  have hprod := prod_modPrimes_pow_modExp hm
  constructor
  · intro hx v hv
    have h1 : v.asIdeal ^ modExp m v ∣ ∏ w ∈ modPrimes m, w.asIdeal ^ modExp m w :=
      Finset.dvd_prod_of_mem (fun w : FinPlace k ↦ w.asIdeal ^ modExp m w) hv
    rw [hprod] at h1
    exact Ideal.dvd_iff_le.1 h1 hx
  · intro h
    suffices h_gen : ∀ s : Finset (FinPlace k),
        (∀ v ∈ s, x ∈ v.asIdeal ^ modExp m v) → x ∈ ∏ v ∈ s, v.asIdeal ^ modExp m v by
      rw [← hprod]; exact h_gen (modPrimes m) h
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      have h1 : x ∈ a.asIdeal ^ modExp m a := hs a (Finset.mem_insert_self a s)
      have h2 : x ∈ ∏ v ∈ s, v.asIdeal ^ modExp m v :=
        ih fun v hv ↦ hs v (Finset.mem_insert_of_mem hv)
      have hsup : a.asIdeal ^ modExp m a ⊔ ∏ v ∈ s, v.asIdeal ^ modExp m v = ⊤ := by
        by_contra hne_top
        obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal _ hne_top
        have haP : a.asIdeal = P := a.isMaximal.eq_of_le hP_max.ne_top
          (hP_max.isPrime.le_of_pow_le (le_sup_left.trans hle))
        obtain ⟨v, hvs, hv_le⟩ := (hP_max.isPrime.prod_le).1 (le_sup_right.trans hle)
        have hvP : v.asIdeal = P := v.isMaximal.eq_of_le hP_max.ne_top
          (hP_max.isPrime.le_of_pow_le hv_le)
        exact ha (IsDedekindDomain.HeightOneSpectrum.ext (haP.trans hvP.symm) ▸ hvs)
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hsup
      obtain ⟨u, hu, w, hw, huw⟩ := hsup
      have hx_eq : x = u * x + x * w := by linear_combination -x * huw
      rw [hx_eq]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul hu h2) (Ideal.mul_mem_mul h1 hw)

/-- The subgroup `H_m ≤ (𝔸f k)ˣ` of finite ideles `y` satisfying `y_v ≡ 1 mod m_v` at every
prime `v ∣ m`. -/
private def congIdeleSubgroup {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) : Subgroup (𝔸f k)ˣ where
  carrier := {y : (𝔸f k)ˣ | ∀ v ∈ modPrimes m,
    Valued.v (y.val v - 1) ≤ WithZero.exp (-(modExp m v : ℤ))}
  one_mem' v _ := by simp
  mul_mem' {a b} ha hb v hv := by
    have h_lt : WithZero.exp (-(modExp m v : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
      have hpos := modExp_pos_of_mem hm hv
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have ha_unit : Valued.v (a.val v) = 1 := by
      have h1 : a.val v = 1 + (a.val v - 1) := by ring
      rw [h1, Valuation.map_add_of_distinct_val _ (by
        rw [map_one]; exact ((ha v hv).trans_lt h_lt).ne'), map_one,
        max_eq_left ((ha v hv).trans_lt h_lt).le]
    have hmul : (a * b).val v - 1 = a.val v * (b.val v - 1) + (a.val v - 1) := by
      change a.val v * b.val v - 1 = _; ring
    rw [hmul]
    exact (Valuation.map_add _ _ _).trans (max_le
      (by rw [map_mul, ha_unit, one_mul]; exact hb v hv) (ha v hv))
  inv_mem' {a} ha v hv := by
    have h_lt : WithZero.exp (-(modExp m v : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
      have hpos := modExp_pos_of_mem hm hv
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have ha_unit : Valued.v (a.val v) = 1 := by
      have h1 : a.val v = 1 + (a.val v - 1) := by ring
      rw [h1, Valuation.map_add_of_distinct_val _ (by
        rw [map_one]; exact ((ha v hv).trans_lt h_lt).ne'), map_one,
        max_eq_left ((ha v hv).trans_lt h_lt).le]
    have ha_inv_unit : Valued.v (a⁻¹.val v) = 1 := by
      have h1 : Valued.v (a⁻¹.val v) * Valued.v (a.val v) = 1 := by
        rw [← map_mul]; change Valued.v ((a⁻¹ * a).val v) = 1; simp
      rwa [ha_unit, mul_one] at h1
    have hinv : a⁻¹.val v - 1 = -(a⁻¹.val v * (a.val v - 1)) := by
      have h1 : a⁻¹.val v * a.val v = 1 := by
        change (a⁻¹ * a).val v = 1; simp
      linear_combination h1
    rw [hinv, Valuation.map_neg, map_mul, ha_inv_unit, one_mul]
    exact ha v hv

/-- Weak approximation at the finite set `modPrimes m`: every finite idele `x` can be shifted by a
principal idele into `congIdeleSubgroup hm`. -/
private lemma sup_congIdeleSubgroup_eq_top {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) :
    principalIdele.range ⊔ congIdeleSubgroup hm = ⊤ := by
  rw [eq_top_iff]
  intro x _
  by_cases hS : (modPrimes m).Nonempty
  · -- Approximate `x.val v` by `q_v ∈ k` at each `v ∈ modPrimes m`.
    have h_approx (v : FinPlace k) (hv : v ∈ modPrimes m) :
        ∃ q : k, Valued.v (algebraMap k (LocField v) q - x.val v) ≤
          WithZero.exp (-(modExp m v : ℤ)) * Valued.v (x.val v) := by
      let r_loc : LocField v := (uniformizer v).val ^ modExp m v * x.val v
      have hr_val : Valued.v r_loc = WithZero.exp (-(modExp m v : ℤ)) * Valued.v (x.val v) := by
        dsimp only [r_loc]
        rw [map_mul, map_pow, v_uniformizer, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
      have hr_ne : Valued.v.restrict r_loc ≠ 0 := by
        have hxv_ne : Valued.v (x.val v) ≠ 0 := by
          have hx_ne : x.val v ≠ 0 := fun h0 ↦ zero_ne_one <| by
            have h1 : (x * x⁻¹).val v = 1 := by simp
            change x.val v * x⁻¹.val v = 1 at h1
            rwa [h0, zero_mul] at h1
          exact (Valuation.ne_zero_iff _).2 hx_ne
        intro h0
        have h0' : Valued.v r_loc = 0 := by
          simpa [Valued.v.restrict_eq_zero_iff] using h0
        rw [hr_val] at h0'
        exact mul_ne_zero WithZero.exp_ne_zero hxv_ne h0'
      have hopen : IsOpen {z : LocField v |
          Valued.v (z - x.val v) ≤ WithZero.exp (-(modExp m v : ℤ)) * Valued.v (x.val v)} := by
        have h_eq_pre : {z : LocField v |
            Valued.v (z - x.val v) ≤ WithZero.exp (-(modExp m v : ℤ)) * Valued.v (x.val v)} =
            (fun z : LocField v ↦ z - x.val v) ⁻¹'
              {y : LocField v | Valued.v.restrict y ≤ Valued.v.restrict r_loc} := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Valued.v.restrict_le_iff, hr_val]
        rw [h_eq_pre]
        exact (Valued.isOpen_closedBall _ hr_ne).preimage (continuous_id.sub continuous_const)
      have hmem : x.val v ∈ {z : LocField v |
          Valued.v (z - x.val v) ≤ WithZero.exp (-(modExp m v : ℤ)) * Valued.v (x.val v)} := by
        simp
      have hdense : DenseRange (algebraMap k (LocField v)) :=
        v.denseRange_algebraMap k
      obtain ⟨q, hq⟩ := hdense.exists_mem_open hopen ⟨x.val v, hmem⟩
      exact ⟨q, hq⟩
    choose q hq using h_approx
    -- Clear a common nonzero integer denominator `D : 𝓞 k` for all `q v` (`v ∈ modPrimes m`).
    have h_den (v : FinPlace k) (hv : v ∈ modPrimes m) :
        ∃ (a d : 𝓞 k), d ≠ 0 ∧ q v hv = algebraMap (𝓞 k) k a / algebraMap (𝓞 k) k d := by
      obtain ⟨a, d, hd, hEq⟩ := IsFractionRing.div_surjective (𝓞 k) (q v hv)
      exact ⟨a, d, nonZeroDivisors.ne_zero hd, hEq.symm⟩
    choose a d hd hq_eq using h_den
    let D : 𝓞 k := ∏ v ∈ (modPrimes m).attach, d v.1 v.2
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ ↦ hd v.1 v.2
    have hD_k_ne : algebraMap (𝓞 k) k D ≠ 0 := by simpa using hD_ne
    let a' (v : FinPlace k) (hv : v ∈ modPrimes m) : 𝓞 k :=
      a v hv * ∏ w ∈ ((modPrimes m).attach.erase ⟨v, hv⟩), d w.1 w.2
    have ha'_eq (v : FinPlace k) (hv : v ∈ modPrimes m) :
        algebraMap (𝓞 k) k (a' v hv) / algebraMap (𝓞 k) k D = q v hv := by
      have hD_split : D = d v hv * ∏ w ∈ ((modPrimes m).attach.erase ⟨v, hv⟩), d w.1 w.2 := by
        simpa [D] using (Finset.mul_prod_erase (modPrimes m).attach (fun w ↦ d w.1 w.2)
          (Finset.mem_attach _ ⟨v, hv⟩)).symm
      have hd_k : algebraMap (𝓞 k) k (d v hv) ≠ 0 := by simpa using hd v hv
      have hprod_k : algebraMap (𝓞 k) k (∏ w ∈ ((modPrimes m).attach.erase ⟨v, hv⟩), d w.1 w.2) ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 k) k)).2
          (Finset.prod_ne_zero_iff.2 fun w _ ↦ hd w.1 w.2)
      rw [hq_eq v hv, hD_split, show a' v hv = a v hv * _ from rfl, map_mul, map_mul]
      field_simp [hd_k, hprod_k]
    -- Choose `N : ℕ` large enough that `v^N` beats all tolerances `exp (-e_v) * v(x_v) * v(D)`.
    have h_exists_N (v : FinPlace k) (hv : v ∈ modPrimes m) :
        ∃ N : ℕ, WithZero.exp (-(N : ℤ)) ≤
          WithZero.exp (-(modExp m v : ℤ)) * Valued.v (x.val v) *
            Valued.v (algebraMap (𝓞 k) (LocField v) D) := by
      have hx_ne : Valued.v (x.val v) ≠ 0 := by
        have hne : x.val v ≠ 0 := fun h0 ↦ zero_ne_one <| by
          have h1 : (x * x⁻¹).val v = 1 := by simp
          change x.val v * x⁻¹.val v = 1 at h1; rwa [h0, zero_mul] at h1
        exact (Valuation.ne_zero_iff _).2 hne
      have hD_val_ne : Valued.v (algebraMap (𝓞 k) (LocField v) D) ≠ 0 := by
        rw [IsScalarTower.algebraMap_apply (𝓞 k) k (LocField v), v_algebraMap_eq_valuation]
        exact (Valuation.ne_zero_iff _).2 hD_k_ne
      obtain ⟨γ, hγ⟩ := WithZero.ne_zero_iff_exists.1
        (mul_ne_zero (mul_ne_zero WithZero.exp_ne_zero hx_ne) hD_val_ne)
      refine ⟨(-Multiplicative.toAdd γ).toNat, ?_⟩
      rw [← hγ]
      change WithZero.exp _ ≤ WithZero.exp (Multiplicative.toAdd γ)
      rw [WithZero.exp_le_exp]
      omega
    choose Nv hNv using h_exists_N
    let N : ℕ := ((modPrimes m).attach.sup fun v ↦ Nv v.1 v.2) + 1
    -- By CRT on `{v.asIdeal ^ N | v ∈ modPrimes m}`, find `c : 𝓞 k` matching `a' v hv mod v^N`.
    have h_cop : Pairwise fun v₁ v₂ : {v // v ∈ modPrimes m} ↦
        IsCoprime (v₁.1.asIdeal ^ N) (v₂.1.asIdeal ^ N) := fun v₁ v₂ hne ↦
      Ideal.isCoprime_iff_sup_eq.2 (sup_pow_eq_top_of_ne (fun h ↦ hne (Subtype.ext h)) N N)
    obtain ⟨c, hc_mod'⟩ := Ideal.exists_forall_sub_mem_ideal (ι := {v // v ∈ modPrimes m})
      (I := fun v ↦ v.1.asIdeal ^ N) h_cop (fun v ↦ a' v.1 v.2)
    have hc_mod (v : FinPlace k) (hv : v ∈ modPrimes m) : c - a' v hv ∈ v.asIdeal ^ N :=
      hc_mod' ⟨v, hv⟩
    let α₀ : k := algebraMap (𝓞 k) k c / algebraMap (𝓞 k) k D
    have hα_close (v : FinPlace k) (hv : v ∈ modPrimes m) :
        Valued.v (algebraMap k (LocField v) α₀ - x.val v) ≤
          WithZero.exp (-(modExp m v : ℤ)) * Valued.v (x.val v) := by
      have hdiff : algebraMap k (LocField v) α₀ - x.val v =
          (algebraMap (𝓞 k) (LocField v) (c - a' v hv) / algebraMap (𝓞 k) (LocField v) D) +
          (algebraMap k (LocField v) (q v hv) - x.val v) := by
        rw [← ha'_eq v hv]
        simp only [α₀, map_div₀, map_sub, ← IsScalarTower.algebraMap_apply (𝓞 k) k (LocField v)]
        ring
      rw [hdiff]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ (hq v hv))
      have hD_val_ne : Valued.v (algebraMap (𝓞 k) (LocField v) D) ≠ 0 := by
        rw [IsScalarTower.algebraMap_apply (𝓞 k) k (LocField v), v_algebraMap_eq_valuation]
        exact (Valuation.ne_zero_iff _).2 hD_k_ne
      have hc_val : Valued.v (algebraMap (𝓞 k) (LocField v) (c - a' v hv)) ≤
          WithZero.exp (-(N : ℤ)) := by
        rw [IsScalarTower.algebraMap_apply (𝓞 k) k (LocField v), v_algebraMap_eq_valuation,
          v.valuation_of_algebraMap]
        exact (v.intValuation_le_pow_iff_dvd (c - a' v hv) N).2 (Ideal.dvd_span_singleton.2 (hc_mod v hv))
      have hN_le : WithZero.exp (-(N : ℤ)) ≤ WithZero.exp (-(Nv v hv : ℤ)) := by
        rw [WithZero.exp_le_exp]
        have h1 : Nv v hv ≤ (modPrimes m).attach.sup fun w ↦ Nv w.1 w.2 :=
          Finset.le_sup (f := fun w : {w // w ∈ modPrimes m} ↦ Nv w.1 w.2) (Finset.mem_attach _ ⟨v, hv⟩)
        omega
      rw [map_div₀]
      exact (div_le_iff₀ (zero_lt_iff.2 hD_val_ne)).2 ((hc_val.trans hN_le).trans (hNv v hv))
    obtain ⟨v₀, hv₀⟩ := hS
    have hα_ne : α₀ ≠ 0 := fun h0 ↦ by
      have h1 := hα_close v₀ hv₀
      rw [h0, map_zero, zero_sub, Valuation.map_neg] at h1
      have hx_pos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (x.val v₀) := by
        rw [zero_lt_iff]
        have hne : x.val v₀ ≠ 0 := fun hz ↦ zero_ne_one <| by
          have h := congrArg (fun u : (𝔸f k)ˣ ↦ u.val v₀) (mul_inv_cancel x)
          change x.val v₀ * x⁻¹.val v₀ = 1 at h; rwa [hz, zero_mul] at h
        exact (Valuation.ne_zero_iff _).2 hne
      have h_lt : WithZero.exp (-(modExp m v₀ : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
        have hpos := modExp_pos_of_mem hm hv₀
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      have h_strict : WithZero.exp (-(modExp m v₀ : ℤ)) * Valued.v (x.val v₀) < Valued.v (x.val v₀) := by
        simpa using mul_lt_mul_of_pos_right h_lt hx_pos
      exact not_lt_of_ge h1 h_strict
    let α : kˣ := Units.mk0 α₀ hα_ne
    have hmem : principalIdele α⁻¹ * x ∈ congIdeleSubgroup hm := by
      intro v hv
      have h_lt : WithZero.exp (-(modExp m v : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
        have hpos := modExp_pos_of_mem hm hv
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      have hxv_pos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (x.val v) := by
        rw [zero_lt_iff]
        have hne : x.val v ≠ 0 := fun hz ↦ zero_ne_one <| by
          have h := congrArg (fun u : (𝔸f k)ˣ ↦ u.val v) (mul_inv_cancel x)
          change x.val v * x⁻¹.val v = 1 at h; rwa [hz, zero_mul] at h
        exact (Valuation.ne_zero_iff _).2 hne
      have hα_val : Valued.v (algebraMap k (LocField v) α₀) = Valued.v (x.val v) := by
        have h1 : algebraMap k (LocField v) α₀ = x.val v + (algebraMap k (LocField v) α₀ - x.val v) := by ring
        have hlt := (hα_close v hv).trans_lt (by simpa using mul_lt_mul_of_pos_right h_lt hxv_pos)
        rw [h1, Valuation.map_add_of_distinct_val _ hlt.ne', max_eq_left hlt.le]
      have h_eq : (principalIdele α⁻¹ * x).val v - 1 =
          (algebraMap k (LocField v) α₀)⁻¹ * (x.val v - algebraMap k (LocField v) α₀) := by
        have h_pi : (principalIdele α⁻¹).val v = (algebraMap k (LocField v) α₀)⁻¹ := by
          change algebraMap k (LocField v) α₀⁻¹ = _; exact map_inv₀ _ _
        have hαv_ne : algebraMap k (LocField v) α₀ ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap k (LocField v)).injective).2 hα_ne
        change (principalIdele α⁻¹).val v * x.val v - 1 = _
        rw [h_pi]
        field_simp [hαv_ne]
      rw [h_eq, map_mul, map_inv₀, hα_val, ← neg_sub, Valuation.map_neg]
      have h1 := hα_close v hv
      calc (Valued.v (x.val v))⁻¹ * Valued.v (algebraMap k (LocField v) α₀ - x.val v)
          ≤ (Valued.v (x.val v))⁻¹ * (WithZero.exp (-(modExp m v : ℤ)) * Valued.v (x.val v)) :=
            mul_le_mul_of_nonneg_left h1 zero_le
        _ = WithZero.exp (-(modExp m v : ℤ)) := by
            rw [← mul_assoc, mul_comm _ (WithZero.exp _), mul_assoc, inv_mul_cancel₀ hxv_pos.ne', mul_one]
    have hx_eq : x = principalIdele α * (principalIdele α⁻¹ * x) := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rw [hx_eq]
    exact Subgroup.mul_mem_sup ⟨α, rfl⟩ hmem
  · -- `modPrimes m = ∅`: `congIdeleSubgroup hm = ⊤`.
    have hmem : x ∈ congIdeleSubgroup hm := fun v hv ↦ (hS ⟨v, hv⟩).elim
    exact Subgroup.mem_sup_right hmem

/-- `congIdeleSubgroup hm ⊓ idelesUnitOff ∅` is open in `(𝔸f k)ˣ`. -/
private lemma isOpen_congIdeleSubgroup_inf_unitOff {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) :
    (congIdeleSubgroup hm ⊓ idelesUnitOff (K := k) ∅).IsOpen := by
  have h_eq : ((congIdeleSubgroup hm ⊓ idelesUnitOff (K := k) ∅ : Subgroup (𝔸f k)ˣ) : Set (𝔸f k)ˣ) =
      (idelesUnitOff (K := k) ∅ : Set (𝔸f k)ˣ) ∩
        ⋂ v ∈ modPrimes m, {y : (𝔸f k)ˣ | Valued.v (y.val v - 1) ≤ WithZero.exp (-(modExp m v : ℤ))} := by
    ext y
    simp only [SetLike.mem_coe, Subgroup.mem_inf, congIdeleSubgroup, Subgroup.mem_mk,
      Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact and_comm
  change IsOpen ((congIdeleSubgroup hm ⊓ idelesUnitOff (K := k) ∅ : Subgroup (𝔸f k)ˣ) : Set (𝔸f k)ˣ)
  rw [h_eq]
  refine (isOpen_idelesUnitOff (K := k) (S := ∅)).inter (isOpen_biInter_finset fun v _ ↦ ?_)
  let r_loc : LocField v := (uniformizer v).val ^ modExp m v
  have hr_val : Valued.v r_loc = WithZero.exp (-(modExp m v : ℤ)) := by
    dsimp only [r_loc]
    rw [map_pow, v_uniformizer, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
  have hr_ne : Valued.v.restrict r_loc ≠ 0 := by
    intro h0
    have h0' : Valued.v r_loc = 0 := by simpa [Valued.v.restrict_eq_zero_iff] using h0
    rw [hr_val] at h0'
    exact WithZero.exp_ne_zero h0'
  have h_ball : IsOpen {z : LocField v | Valued.v (z - 1) ≤ WithZero.exp (-(modExp m v : ℤ))} := by
    have h_pre : {z : LocField v | Valued.v (z - 1) ≤ WithZero.exp (-(modExp m v : ℤ))} =
        (fun z : LocField v ↦ z - 1) ⁻¹' {w : LocField v | Valued.v.restrict w ≤ Valued.v.restrict r_loc} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Valued.v.restrict_le_iff, hr_val]
    rw [h_pre]
    exact (Valued.isOpen_closedBall _ hr_ne).preimage (continuous_id.sub continuous_const)
  have h_cont : Continuous (fun y : (𝔸f k)ˣ ↦ (ideleAt v y).val) :=
    Units.continuous_val.comp (continuous_ideleAt v)
  exact h_ball.preimage h_cont

/-- Lift a wide ray-class character `θ : RayClassCharacter k m` (`m ≠ ⊥`) to a continuous
finite-idele character `θ_id : (𝔸f k)ˣ →* ℂˣ` of finite order `N > 0`, trivial on `kˣ` and on
local units outside `modPrimes m`, sending `locIdele v (uniformizer v) ↦ (θ v.asIdeal)⁻¹` at
every `v ∉ modPrimes m`. -/
private lemma exists_idele_char_of_isEvenRayChar {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) {θ : DedekindZetaZeroFree.RayClassCharacter k m}
    (hθ : IsEvenRayChar θ) :
    ∃ (θ_id : (𝔸f k)ˣ →* ℂˣ) (N : ℕ), 0 < N ∧ Continuous θ_id ∧
      (∀ x : kˣ, θ_id (principalIdele x) = 1) ∧
      (∀ x : (𝔸f k)ˣ, θ_id x ^ N = 1) ∧
      (∀ v : FinPlace k, v ∉ modPrimes m →
        ∀ u : (LocField v)ˣ, Valued.v u.val = 1 → θ_id (locIdele v u) = 1) ∧
      (∀ v : FinPlace k, v ∉ modPrimes m →
        (θ_id (locIdele v (uniformizer v)) : ℂ) = (θ v.asIdeal)⁻¹) ∧
      (∀ j : ℕ, (∀ v : FinPlace k, v ∉ modPrimes m → θ v.asIdeal ^ j = 1) →
        ∀ x : (𝔸f k)ˣ, θ_id x ^ j = 1) := by
  obtain ⟨N, hN_pos, hN_pow⟩ := exists_pow_eq_one_of_isEvenRayChar hm hθ
  -- Nonzero unit value `θu v : ℂˣ` at each finite place `v` (`θ v.asIdeal` off `modPrimes m`, `1` on it).
  have hθ_ne (v : FinPlace k) (hv : v ∉ modPrimes m) : θ v.asIdeal ≠ 0 := by
    intro h0
    rcases (θ.eq_zero_iff' v.asIdeal).1 h0 with hbot | hncop
    · exact v.ne_bot hbot
    · have hnotle : ¬m ≤ v.asIdeal := mt (mem_modPrimes_iff hm v).2 hv
      have hle := v.isMaximal.eq_of_le hncop le_sup_left
      exact hnotle (le_sup_right.trans hle.symm.le)
  let θu (v : FinPlace k) : ℂˣ :=
    if hv : v ∉ modPrimes m then Units.mk0 (θ v.asIdeal) (hθ_ne v hv) else 1
  have hθu_pow (v : FinPlace k) : θu v ^ N = 1 := by
    by_cases hv : v ∈ modPrimes m
    · simp [θu, hv]
    · simp only [θu, hv, not_false_eq_true, ↓reduceDIte]
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      have hcop : v.asIdeal ⊔ m = ⊤ := by
        by_contra hncop
        have hle := v.isMaximal.eq_of_le hncop le_sup_left
        exact hv ((mem_modPrimes_iff hm v).2 (le_sup_right.trans hle.symm.le))
      exact hN_pow v.asIdeal v.ne_bot hcop
  have hv_ne_zero (a : (𝔸f k)ˣ) (v : FinPlace k) : Valued.v (a.val v) ≠ 0 := by
    have hne : a.val v ≠ 0 := fun h0 ↦ zero_ne_one <| by
      have h1 : (a * a⁻¹).val v = 1 := by simp
      change a.val v * a⁻¹.val v = 1 at h1
      rwa [h0, zero_mul] at h1
    exact (Valuation.ne_zero_iff _).2 hne
  -- Direct idele-valuation homomorphism `θ_H_fun a = ∏ᶠ v, (θu v) ^ log(v(a_v))`.
  let θ_H_fun (a : (𝔸f k)ˣ) : ℂˣ :=
    ∏ᶠ v : FinPlace k, (θu v) ^ WithZero.log (Valued.v (a.val v))
  have hfin_supp (a : (𝔸f k)ˣ) :
      (Function.mulSupport fun v : FinPlace k ↦
        (θu v) ^ WithZero.log (Valued.v (a.val v))).Finite :=
    (finite_setOf_valued_val_ne_one a).subset fun v hv ↦ by
      simp only [Function.mem_mulSupport, ne_eq] at hv
      intro h1; exact hv (by simp [h1])
  have hθ_H_mul (a b : (𝔸f k)ˣ) : θ_H_fun (a * b) = θ_H_fun a * θ_H_fun b := by
    dsimp only [θ_H_fun]
    rw [← finprod_mul_distrib (hfin_supp a) (hfin_supp b)]
    refine finprod_congr fun v ↦ ?_
    change (θu v) ^ WithZero.log (Valued.v (a.val v * b.val v)) = _
    rw [map_mul, WithZero.log_mul (hv_ne_zero a v) (hv_ne_zero b v), zpow_add]
  have hθ_H_one : θ_H_fun 1 = 1 := by simp [θ_H_fun]
  have hθ_H_pow (a : (𝔸f k)ˣ) : θ_H_fun a ^ N = 1 := by
    dsimp only [θ_H_fun]
    rw [finprod_eq_prod _ (hfin_supp a), ← Finset.prod_pow]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hθu_pow v, one_zpow]
  -- Helper: for any nonzero `x : 𝓞 k` with `Ideal.span {x} ⊔ m = ⊤`,
  -- `θ_H_fun (principalIdele x) = (θ (Ideal.span {x}))⁻¹`.
  have h_log_int (x : 𝓞 k) (hx : x ≠ 0) (v : FinPlace k) :
      WithZero.log (Valued.v (algebraMap (𝓞 k) (LocField v) x)) = -(modExp (Ideal.span {x}) v : ℤ) := by
    have hx_span_ne : Ideal.span {x} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hx
    have hle : Valued.v (algebraMap (𝓞 k) (LocField v) x) ≤
        WithZero.exp (-(modExp (Ideal.span {x}) v : ℤ)) := by
      by_cases hv : v ∈ modPrimes (Ideal.span {x})
      · exact (mem_ideal_iff_forall_modExp hx_span_ne x).1 (Ideal.subset_span rfl) v hv
      · have h0 : modExp (Ideal.span {x}) v = 0 := by
          dsimp only [modExp]
          rw [Multiset.count_eq_zero]
          intro hmem
          exact hv ((mem_modPrimes_iff hx_span_ne v).2 ((Ideal.mem_normalizedFactors_iff hx_span_ne).1 hmem).2)
        rw [h0, Nat.cast_zero, neg_zero, WithZero.exp_zero,
          IsScalarTower.algebraMap_apply (𝓞 k) k (LocField v), v_algebraMap_eq_valuation,
          v.valuation_of_algebraMap]
        exact v.intValuation_le_one x
    have hnot_lt : ¬Valued.v (algebraMap (𝓞 k) (LocField v) x) ≤
        WithZero.exp (-((modExp (Ideal.span {x}) v + 1 : ℕ) : ℤ)) := by
      rw [IsScalarTower.algebraMap_apply (𝓞 k) k (LocField v), v_algebraMap_eq_valuation,
        v.valuation_of_algebraMap, v.intValuation_le_pow_iff_dvd]
      intro hdvd
      have hcnt : modExp (Ideal.span {x}) v + 1 ≤ modExp (Ideal.span {x}) v := by
        obtain ⟨J, hJ⟩ := hdvd
        have hJ_ne : J ≠ ⊥ := fun h0 ↦ hx_span_ne (by rw [hJ, h0]; simp)
        dsimp only [modExp]
        have h_nf := UniqueFactorizationMonoid.normalizedFactors_mul
          (pow_ne_zero (modExp (Ideal.span {x}) v + 1) v.ne_bot) hJ_ne
        have hv_irr : Irreducible v.asIdeal := (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
        have h_nf_v : UniqueFactorizationMonoid.normalizedFactors v.asIdeal = {v.asIdeal} := by
          simpa using UniqueFactorizationMonoid.normalizedFactors_irreducible hv_irr
        have h_eq_nf : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x}) =
            (modExp (Ideal.span {x}) v + 1) • ({v.asIdeal} : Multiset (Ideal (𝓞 k))) +
            UniqueFactorizationMonoid.normalizedFactors J := by
          conv_lhs => rw [hJ]
          rw [h_nf, UniqueFactorizationMonoid.normalizedFactors_pow, h_nf_v]
        have h_cnt_eq : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})).count v.asIdeal =
            (modExp (Ideal.span {x}) v + 1) +
            (UniqueFactorizationMonoid.normalizedFactors J).count v.asIdeal := by
          rw [h_eq_nf, Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton_self, mul_one]
        change (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})).count v.asIdeal + 1 ≤
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})).count v.asIdeal
        dsimp only [modExp] at h_cnt_eq
        omega
      omega
    have hv_ne : Valued.v (algebraMap (𝓞 k) (LocField v) x) ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply (𝓞 k) k (LocField v), v_algebraMap_eq_valuation]
      exact (Valuation.ne_zero_iff _).2 (by simpa using hx)
    rw [← WithZero.exp_log hv_ne, WithZero.exp_le_exp] at hle hnot_lt
    omega
  have h_prod_span (x : 𝓞 k) (hx : x ≠ 0) (hcop : Ideal.span {x} ⊔ m = ⊤) :
      ((θ_H_fun (principalIdele (Units.mk0 (algebraMap (𝓞 k) k x) (by simpa using hx))) : ℂˣ) : ℂ) =
        (θ (Ideal.span {x}))⁻¹ := by
    have hx_span_ne : Ideal.span {x} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hx
    have h_not_mem (v : FinPlace k) (hv : v ∈ modPrimes (Ideal.span {x})) : v ∉ modPrimes m := by
      intro hvm
      have h1 : Ideal.span {x} ≤ v.asIdeal := (mem_modPrimes_iff hx_span_ne v).1 hv
      have h2 : m ≤ v.asIdeal := (mem_modPrimes_iff hm v).1 hvm
      exact v.isPrime.ne_top (top_unique (hcop ▸ sup_le h1 h2))
    let ux : kˣ := Units.mk0 (algebraMap (𝓞 k) k x) (by simpa using hx)
    have h_supp : (Function.mulSupport fun v : FinPlace k ↦
        (θu v) ^ WithZero.log (Valued.v ((principalIdele ux).val v))) ⊆
        (modPrimes (Ideal.span {x}) : Set (FinPlace k)) := by
      intro v hv
      simp only [Function.mem_mulSupport, ne_eq, Finset.mem_coe] at hv ⊢
      by_contra hnot
      have h0 : modExp (Ideal.span {x}) v = 0 := by
        dsimp only [modExp]
        rw [Multiset.count_eq_zero]
        intro hmem
        exact hnot ((mem_modPrimes_iff hx_span_ne v).2 ((Ideal.mem_normalizedFactors_iff hx_span_ne).1 hmem).2)
      have hlog : WithZero.log (Valued.v ((principalIdele ux).val v)) = 0 := by
        change WithZero.log (Valued.v (algebraMap k (LocField v) (algebraMap (𝓞 k) k x))) = 0
        rw [← IsScalarTower.algebraMap_apply (𝓞 k) k (LocField v), h_log_int x hx v, h0]; simp
      exact hv (by rw [hlog, zpow_zero])
    have h_map_prod : ∀ (s : Finset (FinPlace k)),
        θ (∏ v ∈ s, v.asIdeal ^ modExp (Ideal.span {x}) v) =
          ∏ v ∈ s, θ v.asIdeal ^ modExp (Ideal.span {x}) v := by
      intro s
      induction s using Finset.induction with
      | empty => simp [θ.map_top']
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, θ.map_mul', ih]
        congr 1
        have hpow : ∀ n : ℕ, θ (a.asIdeal ^ n) = θ a.asIdeal ^ n := by
          intro n; induction n with
          | zero => simp [θ.map_top']
          | succ n ihn => rw [pow_succ, pow_succ, θ.map_mul', ihn]
        exact hpow _
    dsimp only [θ_H_fun]
    rw [finprod_eq_prod_of_mulSupport_subset _ h_supp]
    conv_rhs => rw [← prod_modPrimes_pow_modExp hx_span_ne, h_map_prod, ← Finset.prod_inv_distrib]
    change (Units.coeHom ℂ) (∏ v ∈ modPrimes (Ideal.span {x}),
        (θu v) ^ WithZero.log (Valued.v ((principalIdele ux).val v))) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hlog : WithZero.log (Valued.v ((principalIdele ux).val v)) = -(modExp (Ideal.span {x}) v : ℤ) := by
      change WithZero.log (Valued.v (algebraMap k (LocField v) (algebraMap (𝓞 k) k x))) = _
      rw [← IsScalarTower.algebraMap_apply (𝓞 k) k (LocField v), h_log_int x hx v]
    rw [hlog, zpow_neg, zpow_natCast, Units.coeHom_apply, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val]
    simp [θu, h_not_mem v hv]
  -- Key vanishing: `θ_H_fun (principalIdele γ) = 1` whenever `principalIdele γ ∈ congIdeleSubgroup hm`.
  have hθ_H_princ (γ : kˣ) (hγ : principalIdele γ ∈ congIdeleSubgroup hm) :
      θ_H_fun (principalIdele γ) = 1 := by
    have h_ab : ∃ a b : 𝓞 k, a ≠ 0 ∧ b ≠ 0 ∧ a - 1 ∈ m ∧ b - 1 ∈ m ∧
        algebraMap (𝓞 k) k a = algebraMap (𝓞 k) k b * γ.val := by
      by_cases hm_top : m = ⊤
      · subst hm_top
        obtain ⟨a, b, hb, hEq⟩ := IsFractionRing.div_surjective (𝓞 k) γ.val
        have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
        have hb_k : algebraMap (𝓞 k) k b ≠ 0 := by simpa using hb_ne
        have ha_eq : algebraMap (𝓞 k) k a = algebraMap (𝓞 k) k b * γ.val := by
          have := congrArg (algebraMap (𝓞 k) k b * ·) hEq
          simpa [mul_div_cancel₀ _ hb_k] using this
        have ha_ne : a ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero] at ha_eq
          exact mul_ne_zero hb_k γ.ne_zero ha_eq.symm
        exact ⟨a, b, ha_ne, hb_ne, Submodule.mem_top, Submodule.mem_top, ha_eq⟩
      · -- Collect the finite set `T` of poles of `γ` (`Valued.v (γ_w) > 1`, disjoint from `modPrimes m`).
        let T : Finset (FinPlace k) :=
          (finite_setOf_valued_val_ne_one (principalIdele γ)).toFinset.filter fun w ↦
            1 < Valued.v ((principalIdele γ).val w)
        have h_unit_on_S (v : FinPlace k) (hv : v ∈ modPrimes m) : Valued.v ((principalIdele γ).val v) = 1 := by
          have h_lt : WithZero.exp (-(modExp m v : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
            have hpos := modExp_pos_of_mem hm hv
            rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
          have h1 : (principalIdele γ).val v = 1 + ((principalIdele γ).val v - 1) := by ring
          rw [h1, Valuation.map_add_of_distinct_val _ (by
            rw [map_one]; exact ((hγ v hv).trans_lt h_lt).ne'), map_one,
            max_eq_left ((hγ v hv).trans_lt h_lt).le]
        have h_disj : Disjoint (modPrimes m) T := by
          rw [Finset.disjoint_left]
          intro v hvS hvT
          have hlt : 1 < Valued.v ((principalIdele γ).val v) := (Finset.mem_filter.1 hvT).2
          rw [h_unit_on_S v hvS] at hlt
          exact lt_irrefl 1 hlt
        let U : Finset (FinPlace k) := modPrimes m ∪ T
        let expU (v : FinPlace k) : ℕ :=
          if v ∈ modPrimes m then modExp m v
          else (WithZero.log (Valued.v ((principalIdele γ).val v))).toNat
        let tgtU (v : FinPlace k) : 𝓞 k := if v ∈ modPrimes m then 1 else 0
        have h_copU : Pairwise fun v₁ v₂ : {v // v ∈ U} ↦
            IsCoprime (v₁.1.asIdeal ^ expU v₁.1) (v₂.1.asIdeal ^ expU v₂.1) := fun v₁ v₂ hne ↦
          Ideal.isCoprime_iff_sup_eq.2 (sup_pow_eq_top_of_ne (fun h ↦ hne (Subtype.ext h)) _ _)
        obtain ⟨b, hb_mod⟩ := Ideal.exists_forall_sub_mem_ideal (ι := {v // v ∈ U})
          (I := fun v ↦ v.1.asIdeal ^ expU v.1) h_copU (fun v ↦ tgtU v.1)
        have hb_sub : b - 1 ∈ m := by
          rw [mem_ideal_iff_forall_modExp hm]
          intro v hv
          have hvU : v ∈ U := Finset.mem_union_left T hv
          have hmem : b - 1 ∈ v.asIdeal ^ modExp m v := by
            simpa [expU, tgtU, hv] using hb_mod ⟨v, hvU⟩
          rw [IsScalarTower.algebraMap_apply (𝓞 k) k (LocField v), v_algebraMap_eq_valuation,
            v.valuation_of_algebraMap, v.intValuation_le_pow_iff_dvd, Ideal.dvd_span_singleton]
          exact hmem
        have hb_ne : b ≠ 0 := fun h0 ↦ hm_top <| by
          rw [h0, zero_sub] at hb_sub
          exact Ideal.eq_top_of_isUnit_mem m hb_sub isUnit_one.neg
        have ha_int : ∀ w : FinPlace k, w.valuation k (algebraMap (𝓞 k) k b * γ.val) ≤ 1 := by
          intro w
          rw [map_mul]
          by_cases hw : w ∈ T
          · have hw_not_S : w ∉ modPrimes m := Finset.disjoint_right.1 h_disj hw
            have hwU : w ∈ U := Finset.mem_union_right _ hw
            have hb_mem : b ∈ w.asIdeal ^ (WithZero.log (Valued.v ((principalIdele γ).val w))).toNat := by
              simpa [expU, tgtU, hw_not_S] using hb_mod ⟨w, hwU⟩
            have hb_val : w.valuation k (algebraMap (𝓞 k) k b) ≤
                WithZero.exp (-((WithZero.log (Valued.v ((principalIdele γ).val w))).toNat : ℤ)) := by
              rw [w.valuation_of_algebraMap, w.intValuation_le_pow_iff_dvd, Ideal.dvd_span_singleton]
              exact hb_mem
            have hγ_val_eq : w.valuation k γ.val =
                WithZero.exp (WithZero.log (Valued.v ((principalIdele γ).val w))) := by
              have h1 : Valued.v ((principalIdele γ).val w) = w.valuation k γ.val := by
                change Valued.v (algebraMap k (LocField w) γ.val) = _; exact v_algebraMap_eq_valuation _
              rw [← h1, WithZero.exp_log (hv_ne_zero (principalIdele γ) w)]
            have hlog_pos : 0 < WithZero.log (Valued.v ((principalIdele γ).val w)) := by
              have hlt : (1 : WithZero (Multiplicative ℤ)) < Valued.v ((principalIdele γ).val w) :=
                (Finset.mem_filter.1 hw).2
              rw [← WithZero.exp_log (hv_ne_zero (principalIdele γ) w), ← WithZero.exp_zero,
                WithZero.exp_lt_exp] at hlt
              exact hlt
            rw [hγ_val_eq]
            calc w.valuation k (algebraMap (𝓞 k) k b) *
                    WithZero.exp (WithZero.log (Valued.v ((principalIdele γ).val w)))
                ≤ WithZero.exp (-((WithZero.log (Valued.v ((principalIdele γ).val w))).toNat : ℤ)) *
                    WithZero.exp (WithZero.log (Valued.v ((principalIdele γ).val w))) :=
                  mul_le_mul_of_nonneg_right hb_val zero_le
              _ = WithZero.exp (0 : ℤ) := by
                  rw [← WithZero.exp_add]; congr 1; omega
              _ = 1 := WithZero.exp_zero
          · have hγ_le : w.valuation k γ.val ≤ 1 := by
              by_contra hgt
              push Not at hgt
              have hgt' : 1 < Valued.v ((principalIdele γ).val w) := by
                change 1 < Valued.v (algebraMap k (LocField w) γ.val)
                rwa [v_algebraMap_eq_valuation]
              exact hw (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hgt'.ne', hgt'⟩)
            exact mul_le_one' (by rw [w.valuation_of_algebraMap]; exact w.intValuation_le_one b) hγ_le
        obtain ⟨a, ha_eq⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
          k (algebraMap (𝓞 k) k b * γ.val) ha_int
        have ha_ne : a ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero] at ha_eq
          exact mul_ne_zero (by simpa using hb_ne) γ.ne_zero ha_eq.symm
        have ha_sub : a - 1 ∈ m := by
          rw [mem_ideal_iff_forall_modExp hm]
          intro v hv
          have h1 : algebraMap (𝓞 k) (LocField v) (a - 1) =
              algebraMap (𝓞 k) (LocField v) b * ((principalIdele γ).val v - 1) +
                algebraMap (𝓞 k) (LocField v) (b - 1) := by
            rw [map_sub, map_one, IsScalarTower.algebraMap_apply (𝓞 k) k (LocField v), ha_eq,
              map_mul, ← IsScalarTower.algebraMap_apply (𝓞 k) k (LocField v)]
            change algebraMap (𝓞 k) (LocField v) b * (principalIdele γ).val v - 1 = _
            rw [map_sub, map_one]; ring
          rw [h1]
          have hb_le1 : Valued.v (algebraMap (𝓞 k) (LocField v) b) ≤ 1 := by
            rw [IsScalarTower.algebraMap_apply (𝓞 k) k (LocField v), v_algebraMap_eq_valuation,
              v.valuation_of_algebraMap]
            exact v.intValuation_le_one b
          have hb1_le : Valued.v (algebraMap (𝓞 k) (LocField v) (b - 1)) ≤
              WithZero.exp (-(modExp m v : ℤ)) :=
            (mem_ideal_iff_forall_modExp hm (b - 1)).1 hb_sub v hv
          refine (Valuation.map_add _ _ _).trans (max_le ?_ hb1_le)
          rw [map_mul]
          exact (mul_le_mul_of_nonneg_right hb_le1 zero_le).trans
            (by rw [one_mul]; exact hγ v hv)
        exact ⟨a, b, ha_ne, hb_ne, ha_sub, hb_sub, ha_eq⟩
    obtain ⟨a, b, ha_ne, hb_ne, ha_sub, hb_sub, hab_eq⟩ := h_ab
    have ha_cop : Ideal.span {a} ⊔ m = ⊤ := by
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
      exact ⟨a, Ideal.subset_span rfl, -(a - 1), m.neg_mem ha_sub, by ring⟩
    have hb_cop : Ideal.span {b} ⊔ m = ⊤ := by
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
      exact ⟨b, Ideal.subset_span rfl, -(b - 1), m.neg_mem hb_sub, by ring⟩
    let ua : kˣ := Units.mk0 (algebraMap (𝓞 k) k a) (by simpa using ha_ne)
    let ub : kˣ := Units.mk0 (algebraMap (𝓞 k) k b) (by simpa using hb_ne)
    have hmul_u : ub * γ = ua := Units.ext hab_eq.symm
    have h_eq_prod : θ_H_fun (principalIdele ub) * θ_H_fun (principalIdele γ) =
        θ_H_fun (principalIdele ua) := by
      rw [← hθ_H_mul, ← map_mul, hmul_u]
    have h_ua_one : θ_H_fun (principalIdele ua) = 1 := Units.ext <| by
      rw [h_prod_span a ha_ne ha_cop, hθ a ha_ne ha_sub]; simp
    have h_ub_one : θ_H_fun (principalIdele ub) = 1 := Units.ext <| by
      rw [h_prod_span b hb_ne hb_cop, hθ b hb_ne hb_sub]; simp
    rw [h_ub_one, one_mul, h_ua_one] at h_eq_prod
    exact h_eq_prod
  -- Extend `θ_H_fun` from `congIdeleSubgroup hm` to all of `(𝔸f k)ˣ`.
  have h_decomp (x : (𝔸f k)ˣ) : ∃ α : kˣ, ∃ y ∈ congIdeleSubgroup hm, x = principalIdele α * y := by
    have hx_mem : x ∈ principalIdele.range ⊔ congIdeleSubgroup hm := by
      rw [sup_congIdeleSubgroup_eq_top hm]; trivial
    obtain ⟨p, hp, y, hy, hxy⟩ := Subgroup.mem_sup.1 hx_mem
    obtain ⟨α, rfl⟩ := hp
    exact ⟨α, y, hy, hxy.symm⟩
  choose α_of y_of hy_of hxy_of using h_decomp
  have h_well_def (x : (𝔸f k)ˣ) (α : kˣ) {y : (𝔸f k)ˣ} (hy : y ∈ congIdeleSubgroup hm)
      (hxy : x = principalIdele α * y) : θ_H_fun (y_of x) = θ_H_fun y := by
    have hrel : principalIdele (α⁻¹ * α_of x) = y * (y_of x)⁻¹ := by
      have h1 : principalIdele α * y = principalIdele (α_of x) * y_of x := hxy.symm.trans (hxy_of x)
      rw [map_mul, map_inv]
      calc (principalIdele α)⁻¹ * principalIdele (α_of x)
          = (principalIdele α)⁻¹ * (principalIdele (α_of x) * y_of x) * (y_of x)⁻¹ := by
              rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
        _ = (principalIdele α)⁻¹ * (principalIdele α * y) * (y_of x)⁻¹ := by rw [← h1]
        _ = y * (y_of x)⁻¹ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    have hmem_H : principalIdele (α⁻¹ * α_of x) ∈ congIdeleSubgroup hm := by
      rw [hrel]; exact (congIdeleSubgroup hm).mul_mem hy ((congIdeleSubgroup hm).inv_mem (hy_of x))
    have h1 := hθ_H_princ (α⁻¹ * α_of x) hmem_H
    rw [hrel, hθ_H_mul] at h1
    have hinv : θ_H_fun (y_of x)⁻¹ = (θ_H_fun (y_of x))⁻¹ := by
      have hm1 : θ_H_fun (y_of x) * θ_H_fun (y_of x)⁻¹ = 1 := by
        rw [← hθ_H_mul, mul_inv_cancel, hθ_H_one]
      exact eq_inv_of_mul_eq_one_right hm1
    rw [hinv] at h1
    exact (eq_of_mul_inv_eq_one h1).symm
  let θ_id : (𝔸f k)ˣ →* ℂˣ :=
    { toFun := fun x ↦ θ_H_fun (y_of x)
      map_one' := by
        rw [h_well_def 1 1 (one_mem _) (by simp), hθ_H_one]
      map_mul' := fun x₁ x₂ ↦ by
        have hmul : x₁ * x₂ = principalIdele (α_of x₁ * α_of x₂) * (y_of x₁ * y_of x₂) := by
          rw [map_mul]
          conv_lhs => rw [hxy_of x₁, hxy_of x₂]
          rw [mul_mul_mul_comm]
        rw [h_well_def (x₁ * x₂) (α_of x₁ * α_of x₂)
          ((congIdeleSubgroup hm).mul_mem (hy_of x₁) (hy_of x₂)) hmul, hθ_H_mul] }
  have hθ_id_on_H {y : (𝔸f k)ˣ} (hy : y ∈ congIdeleSubgroup hm) : θ_id y = θ_H_fun y :=
    h_well_def y 1 hy (by simp)
  have hθ_id_ker_open : θ_id.ker.IsOpen := by
    refine Subgroup.isOpen_mono ?_ (isOpen_congIdeleSubgroup_inf_unitOff hm)
    intro y ⟨hyH, hyU⟩
    rw [MonoidHom.mem_ker, hθ_id_on_H hyH]
    dsimp only [θ_H_fun]
    exact finprod_eq_one_of_forall_eq_one fun v ↦ by
      rw [mem_idelesUnitOff.1 hyU v (Set.notMem_empty v)]; simp
  have hθ_id_cont : Continuous θ_id := by
    rw [continuous_iff_continuousAt]
    intro x
    have h_coset : IsOpen ((fun h : (𝔸f k)ˣ ↦ x * h) '' (θ_id.ker : Set (𝔸f k)ˣ)) :=
      (Homeomorph.mulLeft x).isOpenMap _ hθ_id_ker_open
    have h_nhds : (fun h : (𝔸f k)ˣ ↦ x * h) '' (θ_id.ker : Set (𝔸f k)ˣ) ∈ 𝓝 x :=
      h_coset.mem_nhds ⟨1, one_mem _, mul_one x⟩
    refine ContinuousAt.congr (f := fun _ ↦ θ_id x) continuousAt_const ?_
    filter_upwards [h_nhds] with z hz
    obtain ⟨h, hh, rfl⟩ := hz
    rw [map_mul, MonoidHom.mem_ker.1 hh, mul_one]
  refine ⟨θ_id, N, hN_pos, hθ_id_cont, ?_, fun x ↦ hθ_H_pow (y_of x), ?_, ?_, ?_⟩
  · intro x
    change θ_H_fun (y_of (principalIdele x)) = 1
    rw [h_well_def (principalIdele x) x (one_mem _) (by simp), hθ_H_one]
  · intro v hv u hu
    have hmem_H : locIdele v u ∈ congIdeleSubgroup hm := by
      intro w hw
      have hne : w ≠ v := fun heq ↦ hv (heq ▸ hw)
      simp [hne]
    rw [hθ_id_on_H hmem_H]
    dsimp only [θ_H_fun]
    exact finprod_eq_one_of_forall_eq_one fun w ↦ by
      by_cases hw : w = v
      · subst hw; simp [hu]
      · simp [hw]
  · intro v hv
    have hmem_H : locIdele v (uniformizer v) ∈ congIdeleSubgroup hm := by
      intro w hw
      have hne : w ≠ v := fun heq ↦ hv (heq ▸ hw)
      simp [hne]
    rw [hθ_id_on_H hmem_H]
    dsimp only [θ_H_fun]
    have h_eq_single : ∀ w : FinPlace k,
        (θu w) ^ WithZero.log (Valued.v ((locIdele v (uniformizer v)).val w)) =
          if w = v then (θu v)⁻¹ else 1 := by
      intro w
      by_cases hw : w = v
      · subst hw; simp [v_uniformizer]
      · simp [hw]
    simp_rw [h_eq_single]
    rw [finprod_eq_single _ v (fun w hw ↦ ite_eq_right hw), ite_eq_left rfl]
    simp [θu, hv]
  · intro j hj x
    change θ_H_fun (y_of x) ^ j = 1
    dsimp only [θ_H_fun]
    rw [finprod_eq_prod _ (hfin_supp (y_of x)), ← Finset.prod_pow]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    have hvj : θu v ^ j = 1 := by
      by_cases hv : v ∈ modPrimes m
      · simp [θu, hv]
      · simp only [θu, hv, not_false_eq_true, ↓reduceDIte]
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        exact hj v hv
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hvj, one_zpow]

/-- **Class-field construction for a wide ray-class character (`scope-reduction.md`):**
for any totally real number field `k` embedded in `Ω`, any nonzero ideal `m : Ideal (𝓞 k)`, and
any wide ray-class character `θ : RayClassCharacter k m` (`IsEvenRayChar θ`), there exist a
finite cyclic **totally real** Galois extension `F / k` (`IntermediateField k Ω`) and `n = [F : k] ≥ 1`
such that:
1. Every prime `v ∉ modPrimes m` of `k` is unramified in `F / k`, with `(θ v.asIdeal) ^ n = 1`;
2. Every prime `w : FinPlace F` above `v ∉ modPrimes m` satisfies `w.q = v.q ^ orderOf (θ v.asIdeal)`;
3. The number of primes `w : FinPlace F` above `v ∉ modPrimes m` satisfies
   `{w : FinPlace F | w.below k = v}.ncard * orderOf (θ v.asIdeal) = n`;
4. For every `0 < j < n`, there exists `v ∉ modPrimes m` with `θ v.asIdeal ^ j ≠ 1`. -/
private lemma exists_totallyReal_cyclic_of_isEvenRayChar
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] [Algebra k Ω]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) {θ : DedekindZetaZeroFree.RayClassCharacter k m}
    (hθ : IsEvenRayChar θ) :
    ∃ (F : IntermediateField k Ω) (_ : NumberField F) (_ : NumberField.IsTotallyReal F)
      (_ : IsGalois k F) (_ : IsMulCommutative (F ≃ₐ[k] F)) (n : ℕ),
      0 < n ∧ Module.finrank k F = n ∧
      (∀ v : FinPlace k, v ∉ modPrimes m → θ v.asIdeal ^ n = 1) ∧
      (∀ v : FinPlace k, v ∉ modPrimes m → ∀ w : FinPlace F, w.below k = v →
        w.q = v.q ^ orderOf (θ v.asIdeal)) ∧
      (∀ v : FinPlace k, v ∉ modPrimes m →
        {w : FinPlace F | w.below k = v}.ncard * orderOf (θ v.asIdeal) = n) ∧
      (∀ j : ℕ, 0 < j → j < n → ∃ v : FinPlace k, v ∉ modPrimes m ∧ θ v.asIdeal ^ j ≠ 1) := by
  obtain ⟨θ_id, N, hN_pos, hθ_cont, hθ_rat, hθ_powN, hθ_unit, hθ_unif, hθ_pow_triv⟩ :=
    exists_idele_char_of_isEvenRayChar hm hθ
  -- Apply the generalized Global CFT Existence Theorem (no `[IsTotallyComplex k]` needed!).
  obtain ⟨μ, hμ_cont, hμ_art⟩ :=
    exists_comp_artinMap Gal(Ω/k) θ_id hθ_cont (fun x _ ↦ hθ_rat x)
  have hμ_powN (g : Gal(Ω/k)) : μ g ^ N = 1 := by
    obtain ⟨x, hx⟩ := artinMap_surjective Gal(Ω/k) (g : TopologicalAbelianization Gal(Ω/k))
    rw [hμ_art x g hx, hθ_powN x]
  -- Embed `μ.range` into `rootsOfUnity N ℂ`, which is finite and cyclic.
  have : NeZero N := ⟨hN_pos.ne'⟩
  let toRoots : μ.range →* rootsOfUnity N ℂ :=
    { toFun := fun z ↦ ⟨z.1, by
        change z.1 ^ N = 1
        obtain ⟨g, hg⟩ := z.2
        rw [← hg]; exact hμ_powN g⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have htoRoots_inj : Function.Injective toRoots := fun a b hab ↦
    Subtype.ext (congrArg (fun u : rootsOfUnity N ℂ ↦ u.1) hab)
  have h_fin_range : Finite μ.range := Finite.of_injective toRoots htoRoots_inj
  have : Fintype μ.range := Fintype.ofFinite μ.range
  have : IsCyclic μ.range := isCyclic_of_injective toRoots htoRoots_inj
  let n : ℕ := Fintype.card μ.range
  have hn_pos : 0 < n := Fintype.card_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  -- `μ.ker` is open (since `μ.range` is finite in Hausdorff `ℂˣ`) and normal.
  have h_ker_open : μ.ker.IsOpen := by
    have h_range_fin : (μ.range : Set ℂˣ).Finite := Set.toFinite _
    have h_other_closed : IsClosed ((μ.range : Set ℂˣ) \ {1}) :=
      (h_range_fin.sdiff).isClosed
    have h_pre : (μ.ker : Set Gal(Ω/k)) = (μ ⁻¹' ((μ.range : Set ℂˣ) \ {1}))ᶜ := by
      ext g
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_compl_iff, Set.mem_preimage,
        Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not]
      exact ⟨fun h _ ↦ h, fun h ↦ h ⟨g, rfl⟩⟩
    change IsOpen (μ.ker : Set Gal(Ω/k))
    rw [h_pre]
    exact (h_other_closed.preimage hμ_cont).isOpen_compl
  have : Fact μ.ker.IsOpen := ⟨h_ker_open⟩
  have h_ker_fin : Finite (Gal(Ω/k) ⧸ μ.ker) := μ.ker.quotient_finite_of_isOpen h_ker_open
  -- Build a `QZChar` `ψ` with `ker ψ = μ.ker` from a cyclic isomorphism `μ.range ≃* Multiplicative (ZMod n)`.
  obtain ⟨ζ, hζ_gen⟩ := IsCyclic.exists_generator (α := μ.range)
  have hζ_ord : orderOf ζ = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ_gen]; exact Nat.card_eq_fintype_card
  let zmodHom : Multiplicative (ZMod n) →* μ.range :=
    { toFun := fun a ↦ ζ ^ a.toAdd.val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        change ζ ^ (a.toAdd + b.toAdd).val = ζ ^ a.toAdd.val * ζ ^ b.toAdd.val
        rw [← pow_add, ZMod.val_add]
        have h := pow_mod_orderOf ζ (a.toAdd.val + b.toAdd.val)
        rwa [hζ_ord] at h }
  let zmodEquiv : Multiplicative (ZMod n) ≃* μ.range :=
    MulEquiv.ofBijective zmodHom <|
      (Fintype.bijective_iff_injective_and_card zmodHom).2 ⟨fun a b hab ↦ by
        have h1 := pow_inj_mod.1 hab
        rw [hζ_ord, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at h1
        exact Multiplicative.toAdd.injective (ZMod.val_injective n h1), by
        simp [n]⟩
  let ψ_fun (g : Gal(Ω/k)) : QZ := ofZMod n (zmodEquiv.symm ⟨μ g, g, rfl⟩).toAdd
  have hψ_mul (g₁ g₂ : Gal(Ω/k)) : ψ_fun (g₁ * g₂) = ψ_fun g₁ + ψ_fun g₂ := by
    dsimp only [ψ_fun]
    rw [← map_add]
    congr 1
    have h1 : (⟨μ (g₁ * g₂), g₁ * g₂, rfl⟩ : μ.range) = ⟨μ g₁, g₁, rfl⟩ * ⟨μ g₂, g₂, rfl⟩ :=
      Subtype.ext (map_mul μ g₁ g₂)
    rw [h1, map_mul]
    rfl
  have hψ_ker_iff (g : Gal(Ω/k)) : ψ_fun g = 0 ↔ g ∈ μ.ker := by
    dsimp only [ψ_fun]
    rw [← map_zero (ofZMod n), ofZMod_injective.eq_iff, MonoidHom.mem_ker]
    constructor
    · intro h0
      have h1 : zmodEquiv.symm ⟨μ g, g, rfl⟩ = 1 := Multiplicative.toAdd.injective h0
      have h2 := congrArg zmodEquiv h1
      rw [MulEquiv.apply_symm_apply, map_one] at h2
      exact congrArg Subtype.val h2
    · intro h1
      have h2 : (⟨μ g, g, rfl⟩ : μ.range) = 1 := Subtype.ext h1
      rw [h2, map_one]; rfl
  let ψ : QZChar Gal(Ω/k) :=
    ⟨ψ_fun, by
      refine ⟨?_, fun g₁ g₂ ↦ by simpa using hψ_mul g₁ g₂⟩
      rw [continuous_discrete_rng]
      intro y
      rw [isOpen_iff_mem_nhds]
      intro g hg
      have h_coset : IsOpen ((fun h : Gal(Ω/k) ↦ g * h) '' (μ.ker : Set Gal(Ω/k))) :=
        (Homeomorph.mulLeft g).isOpenMap _ h_ker_open
      refine Filter.mem_of_superset (h_coset.mem_nhds ⟨1, one_mem _, mul_one g⟩) ?_
      rintro _ ⟨h, hh, rfl⟩
      change ψ_fun (g * h) = y
      rw [hψ_mul, (hψ_ker_iff h).2 hh, add_zero]
      exact hg⟩
  have hψ_ker_eq : ker ψ = μ.ker := by
    ext g; exact (QZChar.mem_ker_iff ψ).trans (hψ_ker_iff g)
  -- `ψ ∘ artinMap` kills all `principalIdele x`, so by Section 1 `ψ` kills every complex conjugation!
  have hψ_rat (x : kˣ) : abelianLift ψ (artinMap Gal(Ω/k) (principalIdele x)) = 1 := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (artinMap Gal(Ω/k) (principalIdele x))
    have hμg : μ g = 1 := (hμ_art (principalIdele x) g hg.symm).trans (hθ_rat x)
    have hψg : ψ.val g = 0 := (hψ_ker_iff g).2 hμg
    change abelianLift ψ (artinMap Gal(Ω/k) (principalIdele x)) = 1
    rw [← hg]
    exact congrArg Multiplicative.ofAdd hψg
  have h_conj_ker (c : Gal(Ω/k)) (hc : IsComplexConj c) : c ∈ μ.ker :=
    (hψ_ker_iff c).1 (qzChar_apply_isComplexConj_eq_zero_of_forall_principalIdele ψ hψ_rat hc)
  -- Define `F := fixedFieldOf μ.ker`.
  let F : IntermediateField k Ω := fixedFieldOf μ.ker
  have hF_deg : Module.finrank k F = n := by
    rw [finrank_fixedFieldOf μ.ker]
    have h_idx : μ.ker.index = Nat.card μ.range := Subgroup.index_ker μ
    rw [h_idx, Nat.card_eq_fintype_card]
  have hF_normal : Normal k F := by
    have : Algebra.IsAlgebraic k F := Algebra.IsAlgebraic.of_finite k F
    refine ⟨fun x ↦ ?_⟩
    have h_inv (g : Gal(Ω/k)) (y : F) : g • (y : Ω) ∈ F := fun ⟨u, hu⟩ ↦ by
      have hconj : g⁻¹ * u * g ∈ μ.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.1 hu, mul_one,
          inv_mul_cancel]
      have hfix : (g⁻¹ * u * g) • (y : Ω) = (y : Ω) := y.2 ⟨g⁻¹ * u * g, hconj⟩
      calc u • (g • (y : Ω)) = g • ((g⁻¹ * u * g) • (y : Ω)) := by
            rw [← mul_smul, ← mul_smul, mul_assoc, ← mul_assoc g, mul_inv_cancel, one_mul, mul_smul]
        _ = g • (y : Ω) := by rw [hfix]
    have h_roots_sub : ∀ r ∈ (Polynomial.map (algebraMap k Ω) (minpoly k x)).roots, r ∈ F := by
      intro r hr
      have h_isroot : Polynomial.IsRoot (Polynomial.map (algebraMap k Ω) (minpoly k x)) r :=
        (Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)))).1 hr
      have h_min_eq : minpoly k (x : Ω) = minpoly k x := minpoly.algHom_eq F.val F.val.injective x
      have h_aeval : Polynomial.aeval r (minpoly k (x : Ω)) = 0 := by
        rw [h_min_eq, Polynomial.aeval_def, ← Polynomial.eval_map]; exact h_isroot
      let pb := IntermediateField.adjoin.powerBasis (K := k) (Algebra.IsIntegral.isIntegral (x : Ω))
      have hpb_min : minpoly k pb.gen = minpoly k (x : Ω) := by
        have h1 : (IntermediateField.adjoin k {(x : Ω)}).val pb.gen = (x : Ω) := by
          simp [pb]
        have h2 := minpoly.algHom_eq (IntermediateField.adjoin k {(x : Ω)}).val
          (IntermediateField.adjoin k {(x : Ω)}).val.injective pb.gen
        rw [h1] at h2
        exact h2.symm
      let e : IntermediateField.adjoin k {(x : Ω)} →ₐ[k] Ω :=
        pb.lift r (by rw [hpb_min]; exact h_aeval)
      have he_gen : e pb.gen = r := pb.lift_gen r _
      let j : Ω →ₐ[k] Ω := e.liftNormal Ω
      have hj_agree : (RingHom.id Ω).comp (algebraMap k Ω) = j.toRingHom.comp (algebraMap k Ω) := by
        ext c; exact (j.commutes c).symm
      obtain ⟨g, hg⟩ := exists_apply_smul_eq_of_comp_algebraMap_eq Gal(Ω/k) (K := k)
        (RingHom.id Ω) j.toRingHom hj_agree
      have hgx : g • (x : Ω) = r := by
        have h1 : g • (x : Ω) = j (x : Ω) := hg (x : Ω)
        have h2 : j (pb.gen : Ω) = e pb.gen := e.liftNormal_commutes Ω pb.gen
        have h3 : (pb.gen : Ω) = (x : Ω) := by simp [pb]
        rw [h1, ← h3, h2, he_gen]
      rw [← hgx]
      exact h_inv g x
    have h_in_F : ∀ s : Multiset Ω, (∀ r ∈ s, r ∈ F) →
        ∃ t : Multiset F, t.map Subtype.val = s := by
      intro s
      induction s using Multiset.induction with
      | empty => intro _; exact ⟨0, rfl⟩
      | cons a s ih =>
        intro hs
        obtain ⟨t, ht⟩ := ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
        exact ⟨⟨a, hs a (Multiset.mem_cons_self a s)⟩ ::ₘ t, by simp [ht]⟩
    obtain ⟨t, ht⟩ := h_in_F _ h_roots_sub
    have h_map_eq : Polynomial.map (algebraMap k Ω) (minpoly k x) =
        Polynomial.map F.val.toRingHom (Polynomial.map (algebraMap k F) (minpoly k x)) := by
      rw [Polynomial.map_map]; rfl
    have h_prod : Polynomial.map (algebraMap k Ω) (minpoly k x) =
        ((Polynomial.map (algebraMap k Ω) (minpoly k x)).roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
      have hmon : (Polynomial.map (algebraMap k Ω) (minpoly k x)).Monic :=
        (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
      simpa [hmon.leadingCoeff] using (IsAlgClosed.splits (Polynomial.map (algebraMap k Ω) (minpoly k x))).eq_prod_roots
    have h_poly_F : Polynomial.map (algebraMap k F) (minpoly k x) =
        (t.map fun r : F ↦ Polynomial.X - Polynomial.C r).prod := by
      apply Polynomial.map_injective F.val.toRingHom F.val.injective
      rw [← h_map_eq, h_prod, Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      rw [← ht, Multiset.map_map]
      refine Multiset.map_congr rfl fun r _ ↦ ?_
      simp
    have hmonF : (Polynomial.map (algebraMap k F) (minpoly k x)).Monic :=
      (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
    rw [Polynomial.splits_iff_exists_multiset]
    exact ⟨t, by simpa [hmonF.leadingCoeff] using h_poly_F⟩
  have : IsGalois k F := IsGalois.mk
  -- `Gal(F/k)` is commutative because `Gal(Ω/k) / μ.ker ≃* μ.range ≤ ℂˣ` is commutative.
  have : IsMulCommutative (F ≃ₐ[k] F) := by
    refine ⟨⟨fun σ₁ σ₂ ↦ ?_⟩⟩
    obtain ⟨g₁, hg₁⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := F) (E := Ω) σ₁
    obtain ⟨g₂, hg₂⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := F) (E := Ω) σ₂
    rw [← hg₁, ← hg₂, ← map_mul, ← map_mul]
    ext y
    simp only [AlgEquiv.restrictNormalHom_apply]
    have hcomm : g₁⁻¹ * g₂⁻¹ * g₁ * g₂ ∈ μ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (μ g₁)⁻¹,
        ← mul_inv_rev, mul_assoc, inv_mul_cancel]
    have hfix : (g₁⁻¹ * g₂⁻¹ * g₁ * g₂) • y.1 = y.1 := y.2 ⟨_, hcomm⟩
    calc (g₁ * g₂) y.1 = (g₁ * g₂) • y.1 := rfl
      _ = (g₂ * g₁) • ((g₁⁻¹ * g₂⁻¹ * g₁ * g₂) • y.1) := by
            rw [← mul_smul]
            congr 1
            simp [mul_assoc]
      _ = (g₂ * g₁) • y.1 := by rw [hfix]
      _ = (g₂ * g₁) y.1 := rfl
  -- `F` is totally real because every complex conjugation of `Ω / k` lies in `μ.ker`.
  have : NumberField.IsTotallyReal F := ⟨fun w ↦ by
    rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
    let : Algebra F ℂ := w.embedding.toAlgebra
    let j_alg : Ω →ₐ[F] ℂ := IsAlgClosed.lift
    let j : Ω →+* ℂ := j_alg.toRingHom
    have hj_F (z : F) : j z.1 = w.embedding z := j_alg.commutes z
    have h_k_real : NumberField.ComplexEmbedding.IsReal (w.embedding.comp (algebraMap k F)) := by
      have hw_k : (NumberField.InfinitePlace.mk (w.embedding.comp (algebraMap k F))).IsReal :=
        NumberField.IsTotallyReal.isReal _
      exact (NumberField.InfinitePlace.isReal_mk_iff).1 hw_k
    have h_agree : j.comp (algebraMap k Ω) = (star j).comp (algebraMap k Ω) := by
      ext x
      have h1 : j (algebraMap k Ω x) = w.embedding (algebraMap k F x) := by
        rw [IsScalarTower.algebraMap_apply k F Ω]
        exact hj_F (algebraMap k F x)
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.star_apply, h1]
      exact (RingHom.congr_fun h_k_real x).symm
    obtain ⟨c, hc⟩ := exists_apply_smul_eq_of_comp_algebraMap_eq Gal(Ω/k) (K := k) j (star j) h_agree
    have hc_ker : c ∈ μ.ker := h_conj_ker c ⟨j, hc⟩
    ext y
    change star (w.embedding y) = w.embedding y
    have hcy : c • y.1 = y.1 := y.2 ⟨c, hc_ker⟩
    rw [← hj_F y, show star (j y.1) = (star j) y.1 from rfl, ← hc y.1, hcy]⟩
  -- Helper: `θ v.asIdeal ^ n = 1` for every `v ∉ modPrimes m`.
  have h_pow_n (v : FinPlace k) (hv : v ∉ modPrimes m) : θ v.asIdeal ^ n = 1 := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
      (artinMap Gal(Ω/k) (locIdele v (uniformizer v)))
    have hμg : (μ g : ℂ) = (θ v.asIdeal)⁻¹ := by
      have h1 := congrArg Units.val (hμ_art (locIdele v (uniformizer v)) g hg.symm)
      exact h1.trans (hθ_unif v hv)
    have h_pow1 : (⟨μ g, g, rfl⟩ : μ.range) ^ n = 1 := pow_card_eq_one
    have h_pow1' : (μ g : ℂ) ^ n = 1 := by
      have := congrArg (fun u : μ.range ↦ (u.1 : ℂ)) h_pow1
      simpa using this
    rw [hμg, inv_pow, inv_eq_one] at h_pow1'
    exact h_pow1'
  -- Helper: at `v ∉ modPrimes m`, every `w : FinPlace F` over `v` is unramified with inertia degree `orderOf (θ v.asIdeal)`.
  have h_ef (v : FinPlace k) (hv : v ∉ modPrimes m) (w : FinPlace F) (hw : w.below k = v) :
      w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 k) = orderOf (θ v.asIdeal) := by
    let A : ClosurePlace := placeOver w
    have hAw : IsPlaceOver A w := w.isPlaceOver_placeOver
    have hAv : IsPlaceOver A v := fun x ↦ by
      rw [← hw]
      have h1 := hAw (algebraMap (𝓞 k) (𝓞 F) x)
      have h2 : algebraMap F Ω ((algebraMap (𝓞 k) (𝓞 F) x : 𝓞 F) : F) =
          algebraMap k Ω (x : k) := rfl
      rw [h2] at h1
      exact h1
    -- `inertiaGroup Gal(Ω/k) A ≤ μ.ker` via `artinAt_units_trivial_iff_inertiaGroup_le`.
    have h_unr : inertiaGroup Gal(Ω/k) A ≤ μ.ker := by
      rw [← hψ_ker_eq, ← hAv.artinAt_units_trivial_iff_inertiaGroup_le ψ]
      intro u hu
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (artinAt Gal(Ω/k) v u)
      have h_art_eq : artinMap Gal(Ω/k) (locIdele v u) = (g : TopologicalAbelianization Gal(Ω/k)) := by
        rw [artinMap_locIdele, hg]
      have hμg : μ g = 1 := (hμ_art (locIdele v u) g h_art_eq).trans (hθ_unit v hv u hu)
      rw [← hg]
      exact congrArg Multiplicative.ofAdd ((hψ_ker_iff g).2 hμg)
    have he1 : w.asIdeal.ramificationIdx (𝓞 k) = 1 :=
      hAv.ramificationIdx_eq_one_of_inertiaGroup_le μ.ker hAw h_unr
    -- Compute `inertiaDeg = μ.ker.relIndex (decompGroup Gal(Ω/k) A) = orderOf (θ v.asIdeal)`.
    obtain ⟨φ, hφ_frob⟩ := hAv.exists_isFrob Gal(Ω/k)
    obtain ⟨π, hπ_val, hπ_art⟩ := hAv.exists_localArtin_eq_of_isFrob (by rwa [inv_inv] :
      IsFrob A v.q φ⁻¹⁻¹)
    have h_art_π : artinMap Gal(Ω/k) (locIdele v π) =
        ((φ⁻¹ : Gal(Ω/k)) : TopologicalAbelianization Gal(Ω/k)) := by
      rw [artinMap_locIdele, hAv.artinAt_eq_of_localArtin_eq hπ_art]
    have hμ_φ : (μ φ : ℂ) = θ v.asIdeal := by
      let u_diff : (LocField v)ˣ := π * (uniformizer v)⁻¹
      have hu_val : Valued.v u_diff.val = 1 := by
        change Valued.v (π.val * (uniformizer v)⁻¹.val) = 1
        rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, hπ_val, v_uniformizer,
          WithZero.exp_neg, inv_inv, inv_mul_cancel₀ WithZero.exp_ne_zero]
      have h_id_eq : θ_id (locIdele v π) = θ_id (locIdele v (uniformizer v)) := by
        have hmul : locIdele v π = locIdele v u_diff * locIdele v (uniformizer v) := by
          rw [← map_mul]; congr 1; simp [u_diff]
        rw [hmul, map_mul, hθ_unit v hv u_diff hu_val, one_mul]
      have h_inv_eq : (μ φ⁻¹ : ℂ) = (θ v.asIdeal)⁻¹ := by
        have h1 := congrArg Units.val ((hμ_art (locIdele v π) φ⁻¹ h_art_π).trans h_id_eq)
        exact h1.trans (hθ_unif v hv)
      rw [map_inv, Units.val_inv_eq_inv_val] at h_inv_eq
      exact inv_injective h_inv_eq
    let μ_dec : decompGroup Gal(Ω/k) A →* ℂˣ := μ.comp (decompGroup Gal(Ω/k) A).subtype
    have h_rel_eq : μ.ker.relIndex (decompGroup Gal(Ω/k) A) = Nat.card μ_dec.range := by
      rw [← Subgroup.index_ker μ_dec]
      rfl
    have h_range_eq : μ_dec.range = Subgroup.zpowers (μ φ) := by
      apply le_antisymm
      · -- Dense subgroup `⟨φ⟩ · inertia` maps into the finite (hence closed) subgroup `zpowers (μ φ)`.
        let φ' : decompGroup Gal(Ω/k) A := ⟨φ, hφ_frob.left⟩
        have hφ' : IsFrob A (residueCard (fixedFieldOf (decompGroup Gal(Ω/k) A)) A) φ' := by
          rwa [hAv.residueCard_fixedFieldOf_decompGroup Gal(Ω/k)]
        obtain ⟨-, h_gen, -⟩ := (hAv.isLocalGalois_decompGroup Gal(Ω/k)).frobenius_spec
        have h_dense : DenseRange fun p : ℕ × inertiaGroup (decompGroup Gal(Ω/k) A) A ↦
            φ' ^ p.fst * (p.snd : decompGroup Gal(Ω/k) A) := h_gen hφ'
        have h_zpow_fin : (Subgroup.zpowers (μ φ) : Set ℂˣ).Finite :=
          (Set.toFinite (μ.range : Set ℂˣ)).subset fun z hz ↦ by
            obtain ⟨r, rfl⟩ := hz; exact ⟨φ ^ r, map_zpow μ φ r⟩
        have h_closed : IsClosed {g : decompGroup Gal(Ω/k) A | μ g.1 ∈ Subgroup.zpowers (μ φ)} :=
          h_zpow_fin.isClosed.preimage (hμ_cont.comp continuous_subtype_val)
        have h_mem (p : ℕ × inertiaGroup (decompGroup Gal(Ω/k) A) A) :
            μ ((φ' ^ p.fst * (p.snd : decompGroup Gal(Ω/k) A) : decompGroup Gal(Ω/k) A) : Gal(Ω/k)) ∈
              Subgroup.zpowers (μ φ) := by
          have hi_ker : ((p.snd : decompGroup Gal(Ω/k) A) : Gal(Ω/k)) ∈ μ.ker :=
            h_unr p.snd.property
          have hmul : ((φ' ^ p.fst * (p.snd : decompGroup Gal(Ω/k) A) : decompGroup Gal(Ω/k) A) : Gal(Ω/k)) =
              φ ^ p.fst * ((p.snd : decompGroup Gal(Ω/k) A) : Gal(Ω/k)) := by simp [φ']
          rw [hmul, map_mul, map_pow, MonoidHom.mem_ker.1 hi_ker, mul_one]
          exact ⟨(p.fst : ℤ), by simp⟩
        rintro _ ⟨g, rfl⟩
        exact isClosed_property h_dense h_closed h_mem g
      · rw [Subgroup.zpowers_le]
        exact ⟨⟨φ, hφ_frob.left⟩, rfl⟩
    have h_f_eq : w.asIdeal.inertiaDeg (𝓞 k) = orderOf (θ v.asIdeal) := by
      have hidx := hAv.relIndex_decompGroup_eq μ.ker hAw
      rw [he1, one_mul] at hidx
      rw [← hidx, h_rel_eq, h_range_eq, Nat.card_zpowers]
      have h_ord_eq : orderOf (μ φ) = orderOf (μ φ : ℂ) :=
        (orderOf_injective (Units.coeHom ℂ) Units.val_injective (μ φ)).symm
      rw [h_ord_eq, hμ_φ]
    exact ⟨he1, h_f_eq⟩
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, n, hn_pos, hF_deg, h_pow_n, ?_, ?_, ?_⟩
  · intro v hv w hw
    have hf := (h_ef v hv w hw).2
    have h_q : w.q = (w.below k).q ^ w.asIdeal.inertiaDeg (𝓞 k) := by
      have h1 : (w.below k).asIdeal.absNorm ^ w.asIdeal.inertiaDeg (𝓞 k) = w.asIdeal.absNorm := by
        have : w.asIdeal.LiesOver (w.below k).asIdeal := by
          constructor; rfl
        have : w.asIdeal.IsPrime := w.isPrime
        have : (w.below k).asIdeal.IsPrime := (w.below k).isPrime
        have : NeZero w.asIdeal := ⟨w.ne_bot⟩
        have : NeZero (w.below k).asIdeal := ⟨(w.below k).ne_bot⟩
        exact (w.below k).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
      simpa [FinPlace.q] using h1.symm
    rw [h_q, hw, hf]
  · intro v hv
    obtain ⟨w, hw⟩ : ∃ w : FinPlace F, w.below k = v := FinPlace.comap_surjective (algebraMap k F) v
    obtain ⟨he1, hf⟩ := h_ef v hv w hw
    have h_efg := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := k) (L := F) (w := w)
    rw [hw, he1, one_mul, hf, hF_deg] at h_efg
    exact h_efg
  · intro j hj_pos hj_lt
    by_contra h_all
    push Not at h_all
    have hμ_j (g : Gal(Ω/k)) : μ g ^ j = 1 := by
      obtain ⟨x, hx⟩ := artinMap_surjective Gal(Ω/k) (g : TopologicalAbelianization Gal(Ω/k))
      rw [hμ_art x g hx]
      exact hθ_pow_triv j h_all x
    obtain ⟨g₀, hg₀⟩ := ζ.2
    have hζ_j : ζ ^ j = 1 := Subtype.ext (by
      change (ζ.1 ^ j : ℂˣ) = 1
      rw [← hg₀]
      exact hμ_j g₀)
    have hdvd : n ∣ j := hζ_ord ▸ orderOf_dvd_iff_pow_eq_one.2 hζ_j
    have hle : n ≤ j := Nat.le_of_dvd hj_pos hdvd
    omega

/-! ## Section 3: Cyclic Artin–Hecke factorization and `ERH.uniformSign` -/

/-- Exact logarithm identity for cyclic roots of unity: if `ζ ^ n = 1` (`n > 0`), `f = orderOf ζ`,
and `‖z‖ < 1`, then `∑ j : Fin n, log (1 - ζ^j z) = (n / f) * log (1 - z^f)`. -/
private lemma sum_log_one_sub_root_mul {n : ℕ} (hn : 0 < n) {ζ z : ℂ} (hζ : ζ ^ n = 1)
    (hz : ‖z‖ < 1) :
    ∑ j : Fin n, Complex.log (1 + -(ζ ^ j.val * z)) =
      ((n / orderOf ζ : ℕ) : ℂ) * Complex.log (1 + -(z ^ orderOf ζ)) := by
  set f : ℕ := orderOf ζ
  have hf_dvd : f ∣ n := orderOf_dvd_iff_pow_eq_one.2 hζ
  have hf_pos : 0 < f := Nat.pos_of_dvd_of_pos hf_dvd hn
  have hζ_norm : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hζ, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h1
  have h_sum_j (j : Fin n) :
      HasSum (fun r : ℕ ↦ (ζ ^ j.val * z) ^ (r + 1) / ((r + 1 : ℕ) : ℂ))
        (-Complex.log (1 - ζ ^ j.val * z)) := by
    have hnorm : ‖ζ ^ j.val * z‖ < 1 := by
      rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact hz
    simpa [Nat.cast_add, Nat.cast_one] using Complex.hasSum_taylorSeries_neg_log' hnorm
  have h_sum_all := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦ h_sum_j j
  have h_geom (r : ℕ) : ∑ j : Fin n, (ζ ^ r) ^ j.val = if f ∣ r then (n : ℂ) else 0 := by
    split_ifs with hfr
    · have h1 : ζ ^ r = 1 := orderOf_dvd_iff_pow_eq_one.1 hfr
      simp [h1]
    · have hne : ζ ^ r ≠ 1 := fun h1 ↦ hfr (orderOf_dvd_iff_pow_eq_one.2 h1)
      have hw_pow : (ζ ^ r) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
      have h_mul : (ζ ^ r - 1) * ∑ j : Fin n, (ζ ^ r) ^ j.val = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ (ζ ^ r) ^ i), mul_comm, geom_sum_mul, hw_pow, sub_self]
      exact (mul_eq_zero.1 h_mul).resolve_left (sub_ne_zero.2 hne)
  have h_sum_all' :
      HasSum (fun r : ℕ ↦ (if f ∣ r + 1 then (n : ℂ) else 0) * (z ^ (r + 1) / ((r + 1 : ℕ) : ℂ)))
        (-∑ j : Fin n, Complex.log (1 + -(ζ ^ j.val * z))) := by
    have h1 : HasSum (fun r : ℕ ↦ (if f ∣ r + 1 then (n : ℂ) else 0) *
        (z ^ (r + 1) / ((r + 1 : ℕ) : ℂ))) (∑ i : Fin n, -Complex.log (1 - ζ ^ i.val * z)) :=
      h_sum_all.congr_fun fun r ↦ by
        simp_rw [mul_pow, ← pow_mul, mul_comm _ (r + 1), pow_mul, mul_div_assoc, ← Finset.sum_mul,
          h_geom (r + 1)]
    simpa [Finset.sum_neg_distrib, sub_eq_add_neg] using h1
  -- Compare with the series for `(n / f) * (-log (1 - z^f))`.
  have hzf_norm : ‖z ^ f‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz hf_pos.ne'
  have h_rhs :
      HasSum (fun s : ℕ ↦ ((n / f : ℕ) : ℂ) * ((z ^ f) ^ (s + 1) / ((s + 1 : ℕ) : ℂ)))
        (((n / f : ℕ) : ℂ) * (-Complex.log (1 + -(z ^ f)))) := by
    simpa [Nat.cast_add, Nat.cast_one, sub_eq_add_neg] using
      (Complex.hasSum_taylorSeries_neg_log' hzf_norm).mul_left ((n / f : ℕ) : ℂ)
  -- Reindex `s ↦ (s + 1) * f - 1`.
  have h_tsum_eq :
      (∑' r : ℕ, (if f ∣ r + 1 then (n : ℂ) else 0) * (z ^ (r + 1) / ((r + 1 : ℕ) : ℂ))) =
        ∑' s : ℕ, ((n / f : ℕ) : ℂ) * ((z ^ f) ^ (s + 1) / ((s + 1 : ℕ) : ℂ)) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun s ↦ (s.1 + 1) * f - 1) ?_ ?_ ?_
    · intro s₁ s₂ hEq
      apply Subtype.ext
      have hp1 : 1 ≤ (s₁.1 + 1) * f := Nat.mul_pos (Nat.succ_pos _) hf_pos
      have hp2 : 1 ≤ (s₂.1 + 1) * f := Nat.mul_pos (Nat.succ_pos _) hf_pos
      have hEq' : (s₁.1 + 1) * f - 1 = (s₂.1 + 1) * f - 1 := hEq
      have h1 : (s₁.1 + 1) * f = (s₂.1 + 1) * f := by omega
      exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_right hf_pos h1)
    · intro r hr
      simp only [Function.mem_support, ne_eq] at hr
      have hdiv : f ∣ r + 1 := by
        by_contra hnd; exact hr (by simp [hnd])
      obtain ⟨q, hq⟩ := hdiv
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hp
        · simp at hq
        · exact hp
      have h_mem : q - 1 ∈ Function.support
          (fun s : ℕ ↦ ((n / f : ℕ) : ℂ) * ((z ^ f) ^ (s + 1) / ((s + 1 : ℕ) : ℂ))) := by
        simp only [Function.mem_support, ne_eq]
        intro h0
        apply hr
        have hmul_eq : (q - 1 + 1) * f = r + 1 := by rw [Nat.sub_add_cancel hq_pos, mul_comm, ← hq]
        have hn_eq : (n : ℂ) = ((n / f : ℕ) : ℂ) * (f : ℂ) := by
          exact_mod_cast (Nat.div_mul_cancel hf_dvd).symm
        have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hf_pos.ne'
        have hr_eq : (if f ∣ r + 1 then (n : ℂ) else 0) * (z ^ (r + 1) / ((r + 1 : ℕ) : ℂ)) =
            ((n / f : ℕ) : ℂ) * ((z ^ f) ^ (q - 1 + 1) / ((q - 1 + 1 : ℕ) : ℂ)) := by
          rw [ite_eq_left ⟨q, hq⟩, ← hmul_eq, hn_eq, Nat.cast_mul, ← pow_mul, mul_comm f]
          field_simp [hf_ne]
        rw [hr_eq]
        exact h0
      refine ⟨⟨q - 1, h_mem⟩, ?_⟩
      change (q - 1 + 1) * f - 1 = r
      rw [Nat.sub_add_cancel hq_pos, mul_comm, ← hq, Nat.add_sub_cancel]
    · intro s
      have hp : 1 ≤ (s.1 + 1) * f := Nat.mul_pos (Nat.succ_pos _) hf_pos
      have hsucc : (s.1 + 1) * f - 1 + 1 = (s.1 + 1) * f := Nat.sub_add_cancel hp
      have hn_eq : (n : ℂ) = ((n / f : ℕ) : ℂ) * (f : ℂ) := by
        exact_mod_cast (Nat.div_mul_cancel hf_dvd).symm
      have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hf_pos.ne'
      rw [hsucc, ite_eq_left (dvd_mul_left f (s.1 + 1)), hn_eq, Nat.cast_mul, ← pow_mul, mul_comm f]
      field_simp [hf_ne]
  have h_eq : -∑ j : Fin n, Complex.log (1 + -(ζ ^ j.val * z)) =
      ((n / f : ℕ) : ℂ) * (-Complex.log (1 + -(z ^ f))) := by
    rw [← h_sum_all'.tsum_eq, ← h_rhs.tsum_eq, h_tsum_eq]
  linear_combination -h_eq

/-- The `j`-th power of a narrow ray-class character `θ : RayClassCharacter k m` (guarded at `j = 0`
so `eq_zero_iff'` holds identically). -/
private def rayCharPow {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    (θ : DedekindZetaZeroFree.RayClassCharacter k m) (j : ℕ) :
    DedekindZetaZeroFree.RayClassCharacter k m where
  toFun I := if I = ⊥ ∨ I ⊔ m ≠ ⊤ then 0 else θ I ^ j
  map_mul' I J := by
    by_cases hI : I = ⊥ ∨ I ⊔ m ≠ ⊤
    · have hIJ : I * J = ⊥ ∨ I * J ⊔ m ≠ ⊤ := by
        rcases hI with rfl | hncop
        · left; simp
        · right; intro htop
          exact hncop (top_unique (htop ▸ sup_le_sup_right Ideal.mul_le_left m))
      rw [ite_eq_left hIJ, ite_eq_left hI, zero_mul]
    · by_cases hJ : J = ⊥ ∨ J ⊔ m ≠ ⊤
      · have hIJ : I * J = ⊥ ∨ I * J ⊔ m ≠ ⊤ := by
          rcases hJ with rfl | hncop
          · left; simp
          · right; intro htop
            exact hncop (top_unique (htop ▸ sup_le_sup_right Ideal.mul_le_right m))
        rw [ite_eq_left hIJ, ite_eq_left hJ, mul_zero]
      · push Not at hI hJ
        have hIJ_ne : I * J ≠ ⊥ := mul_ne_zero hI.1 hJ.1
        have hIJ_cop : I * J ⊔ m = ⊤ := by
          by_contra h
          obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal _ h
          rcases hP_max.isPrime.mul_le.1 (le_sup_left.trans hle) with hIP | hJP
          · exact hP_max.ne_top (top_unique (hI.2 ▸ sup_le hIP (le_sup_right.trans hle)))
          · exact hP_max.ne_top (top_unique (hJ.2 ▸ sup_le hJP (le_sup_right.trans hle)))
        rw [ite_eq_right (by simp [hIJ_ne, hIJ_cop]), ite_eq_right (by simp [hI.1, hI.2]),
          ite_eq_right (by simp [hJ.1, hJ.2]), θ.map_mul', mul_pow]
  map_top' := by simp [θ.map_top']
  eq_zero_iff' I := by
    by_cases hI : I = ⊥ ∨ I ⊔ m ≠ ⊤
    · simp [hI]
    · simp only [hI, ↓reduceIte, iff_false]
      exact pow_ne_zero j (mt (θ.eq_zero_iff' I).1 hI)
  map_span' α hα hmod hpos := by
    have h_ne : Ideal.span {α} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hα
    have h_cop : Ideal.span {α} ⊔ m = ⊤ := by
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
      exact ⟨α, Ideal.subset_span rfl, -(α - 1), m.neg_mem hmod, by ring⟩
    simp [h_ne, h_cop, θ.map_span' α hα hmod hpos]

private lemma isEvenRayChar_rayCharPow {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    {θ : DedekindZetaZeroFree.RayClassCharacter k m} (hθ : IsEvenRayChar θ) (j : ℕ) :
    IsEvenRayChar (rayCharPow θ j) := by
  intro α hα hmod
  have h_ne : Ideal.span {α} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hα
  have h_cop : Ideal.span {α} ⊔ m = ⊤ := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
    exact ⟨α, Ideal.subset_span rfl, -(α - 1), m.neg_mem hmod, by ring⟩
  simp [rayCharPow, h_ne, h_cop, hθ α hα hmod]

private lemma chiFour_apply_nat_of_odd {n : ℕ} (hn : Odd n) :
    chiFour n = if n % 4 = 1 then 1 else -1 := by
  have hcop : n.Coprime 4 := by
    obtain ⟨m, rfl⟩ := hn
    rw [show 4 = 2 ^ 2 by norm_num]
    exact (Nat.coprime_two_right.2 ⟨m, rfl⟩).pow_right 2
  obtain ⟨u, hu_eq⟩ := (ZMod.isUnit_iff_coprime n 4).2 hcop
  rw [← hu_eq, chiFour]
  have h1 : (u : ZMod 4) = 1 ↔ n % 4 = 1 := by
    have hval : ((u : ZMod 4)).val = n % 4 := by
      rw [hu_eq, ZMod.val_natCast]
    constructor
    · intro h; rw [← hval, h]; rfl
    · intro h
      have h2 : ((u : ZMod 4)).val = (1 : ZMod 4).val := by rw [hval, h]; rfl
      exact ZMod.val_injective 4 h2
  have hu1 : u = 1 ↔ n % 4 = 1 := by
    rw [Units.ext_iff, Units.val_one]
    exact h1
  by_cases h4 : n % 4 = 1 <;> simp [MulChar.ofUnitHom_eq, hu1, h4]

/-- For every nonzero `α : 𝓞 k` with `α - 1 ∈ Ideal.span {(4 : 𝓞 k)}`,
`normRayClassChar k chiFour (Ideal.span {α}) = if 0 < Algebra.norm ℤ α then 1 else -1`. -/
private lemma normRayClassChar_chiFour_isOdd {k : Type} [Field k] [NumberField k] :
    IsOddRayChar (normRayClassChar k chiFour) := by
  intro α hα hmod
  have h_ne : Ideal.span {α} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hα
  rw [normRayClassChar_apply, ite_eq_right h_ne, Ideal.absNorm_span_singleton]
  have h4 : ((Algebra.norm ℤ α : ℤ) : ZMod 4) = 1 := by
    obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton.1 hmod
    have hα_eq : α = 1 + (4 : ℤ) • β := by
      rw [zsmul_eq_mul, Int.cast_ofNat]
      exact eq_add_of_sub_eq' hβ
    let b := Module.Free.chooseBasis ℤ (𝓞 k)
    let M : Matrix _ _ ℤ := LinearMap.toMatrix b b (Algebra.lmul ℤ (𝓞 k) α)
    have hdet : Algebra.norm ℤ α = M.det := by rw [Algebra.norm_apply, LinearMap.det_toMatrix b]
    rw [hdet]
    change (Int.castRingHom (ZMod 4)) M.det = 1
    rw [RingHom.map_det]
    have hM_eq : M = 1 + (4 : ℤ) • LinearMap.toMatrix b b (Algebra.lmul ℤ (𝓞 k) β) := by
      simp only [M, hα_eq, map_add, map_one, map_zsmul, LinearMap.toMatrix_one]
    suffices hM : (Int.castRingHom (ZMod 4)).mapMatrix M = 1 by rw [hM, Matrix.det_one]
    rw [hM_eq, map_add, map_one, map_zsmul]
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, zsmul_eq_mul]
    have h4z : (4 : ZMod 4) = 0 := rfl
    simp [h4z]
  have h_mod4 : Algebra.norm ℤ α % 4 = 1 := by
    have h1 : ((Algebra.norm ℤ α : ℤ) : ZMod 4).val = 1 := by rw [h4]; rfl
    have h2 : (Algebra.norm ℤ α % 4).toNat = 1 := by
      have := ZMod.val_intCast (n := 4) (Algebra.norm ℤ α)
      omega
    omega
  have h_odd : Odd (Algebra.norm ℤ α).natAbs := Nat.odd_iff.2 (by omega)
  rw [chiFour_apply_nat_of_odd h_odd]
  have h_norm_ne : Algebra.norm ℤ α ≠ 0 := by
    intro h0; rw [h0] at h_mod4; norm_num at h_mod4
  by_cases hpos : 0 < Algebra.norm ℤ α
  · have hnat : (Algebra.norm ℤ α).natAbs % 4 = 1 := by omega
    simp [hpos, hnat]
  · have hneg : Algebra.norm ℤ α < 0 := lt_of_le_of_ne (not_lt.1 hpos) h_norm_ne
    have hnat : (Algebra.norm ℤ α).natAbs % 4 = 3 := by omega
    simp [hpos, hnat]

/-- Multiplying an odd ray-class character `χ` by `normRayClassChar k chiFour` produces a wide
(totally even) ray-class character. -/
private lemma isEvenRayChar_mul_chiFour {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    {χ : DedekindZetaZeroFree.RayClassCharacter k m} (hχ : IsOddRayChar χ) :
    IsEvenRayChar (DedekindZetaZeroFree.LargeSieve.RayOperations.mul χ (normRayClassChar k chiFour)) := by
  intro α hα hmod
  rw [DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply]
  have hm1 : α - 1 ∈ m := Ideal.mul_le_left hmod
  have hm2 : α - 1 ∈ Ideal.span {(4 : 𝓞 k)} := Ideal.mul_le_right hmod
  rw [hχ α hα hm1, normRayClassChar_chiFour_isOdd α hα hm2]
  split_ifs <;> norm_num

/-- On any totally real field `k`, an odd ray-class character `χ` (with `m ≠ ⊥`) is never principal. -/
private lemma not_isPrincipal_of_isOddRayChar {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    {χ : DedekindZetaZeroFree.RayClassCharacter k m} (hχ : IsOddRayChar χ) :
    ¬χ.IsPrincipal := by
  intro hprin
  have hfin_emb : Finite (k →+* ℝ) := by
    have hinj : Function.Injective (fun σ : k →+* ℝ ↦ Complex.ofRealHom.comp σ) := fun σ₁ σ₂ h ↦ by
      ext x; exact Complex.ofReal_injective (RingHom.congr_fun h x)
    exact Finite.of_injective _ hinj
  let : Fintype (k →+* ℝ) := Fintype.ofFinite (k →+* ℝ)
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace k) := inferInstance
  have hw₀ : w₀.IsReal := NumberField.IsTotallyReal.isReal w₀
  let φ : k →+* ℝ := NumberField.ComplexEmbedding.IsReal.embedding (NumberField.InfinitePlace.isReal_iff.1 hw₀)
  obtain ⟨u, hu⟩ := exists_sign_eq_real (K := k) (fun σ ↦ if σ = φ then -1 else 1)
  obtain ⟨c₀, d₀, hd₀, hu_eq⟩ := IsFractionRing.div_surjective (𝓞 k) u.val
  let d_int : ℤ := Algebra.norm ℤ d₀
  have hd₀_ne : d₀ ≠ 0 := nonZeroDivisors.ne_zero hd₀
  -- Clear denominator by `d₀ ^ 2`? Even simpler: multiply `u` by a positive integer `D : ℕ` (`D > 0`) clearing `d₀`.
  obtain ⟨D, hD_pos, c, hc_eq⟩ : ∃ D : ℕ, 0 < D ∧ ∃ c : 𝓞 k, algebraMap (𝓞 k) k c = (D : k) * u.val := by
    -- `d₀.absNorm` is a positive integer multiple of `d₀` (`(Ideal.span {d₀}).absNorm ∈ Ideal.span {d₀}`).
    have hmem : ((Ideal.span {d₀}).absNorm : 𝓞 k) ∈ Ideal.span {d₀} := Ideal.absNorm_mem _
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 hmem
    have hD_pos : 0 < (Ideal.span {d₀}).absNorm :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (Ideal.span_singleton_eq_bot.not.2 hd₀_ne))
    refine ⟨(Ideal.span {d₀}).absNorm, hD_pos, r * c₀, ?_⟩
    have hd_k : algebraMap (𝓞 k) k d₀ ≠ 0 := by simpa using hd₀_ne
    have hr_k : ((Ideal.span {d₀}).absNorm : k) =
        algebraMap (𝓞 k) k d₀ * algebraMap (𝓞 k) k r := by
      have h1 := congrArg (algebraMap (𝓞 k) k) hr
      simpa [map_mul, map_natCast] using h1
    rw [← hu_eq, map_mul, hr_k]
    field_simp [hd_k]
  have hc_sign (σ : k →+* ℝ) : (σ = φ → σ (c : k) < 0) ∧ (σ ≠ φ → 0 < σ (c : k)) := by
    have h_eq : σ (c : k) = (D : ℝ) * σ u.val := by
      change σ (algebraMap (𝓞 k) k c) = _
      rw [hc_eq, map_mul, map_natCast]
    have hD_r : (0 : ℝ) < D := Nat.cast_pos.2 hD_pos
    constructor
    · intro hEq; subst hEq
      have h1 : φ u.val < 0 := by have := hu φ; simp at this; linarith
      rw [h_eq]; exact mul_neg_of_pos_of_neg hD_r h1
    · intro hne
      have h1 : 0 < σ u.val := by have := hu σ; simp [hne] at this; exact this
      rw [h_eq]; exact mul_pos hD_r h1
  let M : ℕ := m.absNorm
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hm)
  have hM_mem : (M : 𝓞 k) ∈ m := Ideal.absNorm_mem m
  have hφ_neg : φ (c : k) < 0 := (hc_sign φ).1 rfl
  obtain ⟨R, hR⟩ := exists_nat_gt (1 / ((M : ℝ) * (-φ (c : k))))
  let α : 𝓞 k := 1 + ((M * R : ℕ) : 𝓞 k) * c
  have hα_sub : α - 1 ∈ m := by
    have h1 : α - 1 = (M : 𝓞 k) * ((R : 𝓞 k) * c) := by
      simp only [α, Nat.cast_mul]; ring
    rw [h1]
    exact m.mul_mem_right _ hM_mem
  have hα_φ_neg : φ (α : k) < 0 := by
    have h1 : φ (α : k) = 1 + (M : ℝ) * (R : ℝ) * φ (c : k) := by
      simp only [α, RingOfIntegers.coe_eq_algebraMap, map_add, map_one, map_mul, map_natCast,
        Nat.cast_mul]
    have hpos_den : 0 < (M : ℝ) * (-φ (c : k)) := mul_pos (Nat.cast_pos.2 hM_pos) (by linarith)
    have hgt : 1 < (R : ℝ) * ((M : ℝ) * (-φ (c : k))) := (div_lt_iff₀ hpos_den).1 hR
    linarith
  have hα_other_pos (σ : k →+* ℝ) (hσ : σ ≠ φ) : 0 < σ (α : k) := by
    have h1 : σ (α : k) = 1 + (M : ℝ) * (R : ℝ) * σ (c : k) := by
      simp only [α, RingOfIntegers.coe_eq_algebraMap, map_add, map_one, map_mul, map_natCast,
        Nat.cast_mul]
    have hc_pos : 0 < σ (c : k) := (hc_sign σ).2 hσ
    have hnn : 0 ≤ (M : ℝ) * (R : ℝ) * σ (c : k) := by positivity
    linarith
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have : φ (α : k) = 0 := by rw [h0]; simp
    linarith
  have hα_k_ne : (α : k) ≠ 0 := by simpa [RingOfIntegers.coe_eq_algebraMap] using hα_ne
  let uα : kˣ := Units.mk0 (α : k) hα_k_ne
  have h_neg_set : Finset.univ.filter (fun σ : k →+* ℝ ↦ σ uα.val < 0) = {φ} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hlt
      by_contra hne
      exact not_lt.2 (hα_other_pos σ hne).le hlt
    · rintro rfl; exact hα_φ_neg
  have h_norm_neg : Algebra.norm ℤ α < 0 := by
    have hq : Algebra.norm ℚ uα.val < 0 :=
      (norm_rat_lt_zero_iff_odd_card_neg uα).2 (by rw [h_neg_set, Finset.card_singleton]; exact odd_one)
    have hcoe : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ uα.val := Algebra.coe_norm_int α
    exact_mod_cast (hcoe.symm ▸ hq : (Algebra.norm ℤ α : ℚ) < 0)
  have hα_cop : Ideal.span {α} ⊔ m = ⊤ := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
    exact ⟨α, Ideal.subset_span rfl, -(α - 1), m.neg_mem hα_sub, by ring⟩
  have h1 : χ (Ideal.span {α}) = 1 := hprin (Ideal.span {α}) (Ideal.span_singleton_eq_bot.not.2 hα_ne) hα_cop
  have h2 : χ (Ideal.span {α}) = -1 := by
    rw [hχ α hα_ne hα_sub, ite_eq_right (not_lt.2 h_norm_neg.le)]
  rw [h1] at h2
  norm_num at h2

/-- Every narrow ray-class character `χ : RayClassCharacter k m` (`m ≠ ⊥`) satisfies
`‖χ I‖ ≤ 1` for every ideal `I : Ideal (𝓞 k)`. -/
private lemma norm_rayClassChar_le_one {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (χ : DedekindZetaZeroFree.RayClassCharacter k m)
    (I : Ideal (𝓞 k)) : ‖χ I‖ ≤ 1 := by
  by_cases h0 : I = ⊥ ∨ I ⊔ m ≠ ⊤
  · rw [(χ.eq_zero_iff' I).2 h0, norm_zero]; exact zero_le_one
  · push Not at h0
    -- `I ^ (2 * classNumber k * |(𝓞 k ⧸ m)ˣ|)` is generated by `α ^ (2 * M)` where `α^M ≡ 1 mod m`,
    -- and `(α^M)^2` is totally positive and `≡ 1 mod m`, so `χ I ^ (2 * h_cl * M) = 1`!
    have : Finite (𝓞 k ⧸ m) := Ideal.finiteQuotientOfFreeOfNeBot m hm
    let : Fintype (𝓞 k ⧸ m)ˣ := Fintype.ofFinite _
    let h_cl : ℕ := classNumber k
    let M : ℕ := Fintype.card (𝓞 k ⧸ m)ˣ
    have h_pos : 0 < 2 * (h_cl * M) := Nat.mul_pos two_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
    have h_mk_pow : (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero h0.1⟩) ^ h_cl = 1 :=
      pow_card_eq_one
    have h_eq1 : ClassGroup.mk0 ⟨I ^ h_cl, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero h_cl h0.1)⟩ = 1 := by
      have hpow : (⟨I, mem_nonZeroDivisors_of_ne_zero h0.1⟩ : nonZeroDivisors (Ideal (𝓞 k))) ^ h_cl =
          ⟨I ^ h_cl, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero h_cl h0.1)⟩ := by ext; simp
      rw [← hpow, map_pow]; exact h_mk_pow
    obtain ⟨α, hα⟩ := ((ClassGroup.mk0_eq_one_iff _).1 h_eq1).principal
    have hα_ne : α ≠ 0 := fun hz ↦ pow_ne_zero h_cl h0.1 (by rw [hα, hz]; simp)
    have hα_cop : Ideal.span {α} ⊔ m = ⊤ := by
      have hα' : I ^ h_cl = Ideal.span {α} := hα
      rw [← hα']
      exact sup_pow_left_eq_top_of_sup_eq_top h0.2 h_cl
    have hα_unit : IsUnit (Ideal.Quotient.mk m α) := by
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hα_cop
      obtain ⟨u, hu, v, hv, huv⟩ := hα_cop
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hu
      exact IsUnit.of_mul_eq_one (Ideal.Quotient.mk m r) (by
        rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk m), ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem]
        have h_eq : α * r - 1 = -v := by linear_combination huv
        rw [h_eq]; exact m.neg_mem hv)
    obtain ⟨u, hu⟩ := hα_unit
    have hu_pow : u ^ M = 1 := pow_card_eq_one
    have hα_pow2_sub : (α ^ M) ^ 2 - 1 ∈ m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_pow, map_one, ← hu,
        ← Units.val_pow_eq_pow_val, hu_pow, Units.val_one, one_pow, sub_self]
    have hα_pow2_pos : ∀ φ : k →+* ℝ, 0 < φ (((α ^ M) ^ 2 : 𝓞 k) : k) := fun φ ↦ by
      have hne : φ ((α ^ M : 𝓞 k) : k) ≠ 0 :=
        (map_ne_zero_iff _ φ.injective).2 (by simpa using pow_ne_zero M hα_ne)
      have hsq : φ (((α ^ M) ^ 2 : 𝓞 k) : k) = (φ ((α ^ M : 𝓞 k) : k)) ^ 2 := by
        simp [map_pow]
      rw [hsq]
      exact sq_pos_of_ne_zero hne
    have h_map_pow : ∀ n : ℕ, χ (I ^ n) = χ I ^ n := fun n ↦ by
      induction n with
      | zero => simp [χ.map_top']
      | succ n ih => rw [pow_succ, pow_succ, χ.map_mul', ih]
    have h_one : χ I ^ (2 * (h_cl * M)) = 1 := by
      rw [← h_map_pow, mul_comm 2, pow_mul, pow_mul, hα, Ideal.span_singleton_pow,
        Ideal.span_singleton_pow]
      exact χ.map_span' ((α ^ M) ^ 2) (pow_ne_zero 2 (pow_ne_zero M hα_ne)) hα_pow2_sub hα_pow2_pos
    have h_norm_pow : ‖χ I‖ ^ (2 * (h_cl * M)) = 1 := by rw [← norm_pow, h_one, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) h_pos.ne').1 h_norm_pow).le

/-- Generic complex Euler product identity on `Re s > 1` for ANY narrow ray-class character
`χ : RayClassCharacter k m` (`m ≠ ⊥`). -/
private lemma entireRayHeckeL_eq_exp_neg_tsum_log {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (χ : DedekindZetaZeroFree.RayClassCharacter k m)
    {s : ℂ} (hs : 1 < s.re) :
    entireRayHeckeL k χ s = (if χ.IsPrincipal then s - 1 else 1) *
      Complex.exp (-∑' v : FinPlace k, Complex.log (1 + -(χ v.asIdeal * (v.q : ℂ) ^ (-s)))) := by
  obtain ⟨L, hL_ent, -⟩ := exists_entire_rayHeckeL_ne_zero_of_re_gt k hm χ
  rw [entireRayHeckeL_eq_of_isEntireRayHeckeL hL_ent]
  let χI : Ideal (𝓞 k) →* ℂ :=
    { toFun := χ
      map_one' := by rw [Ideal.one_eq_top]; exact χ.map_top'
      map_mul' := χ.map_mul' }
  have hL_dir (z : ℂ) (hz : 1 < z.re) :
      L z = (if χ.IsPrincipal then z - 1 else 1) *
        ∑' I : {I : Ideal (𝓞 k) // I ≠ ⊥}, χI I.1 * (I.1.absNorm : ℂ) ^ (-z) := by
    rw [hL_ent.2 z hz, tsum_rayClassChar_eq_tsum_ne_bot]
    rfl
  exact eq_exp_neg_tsum_log_of_mulHom (χI := χI) (norm_rayClassChar_le_one hm χ) hL_ent.1 hL_dir hs

private lemma differentiable_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun z ↦ ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun z ↦ ∏ i ∈ insert a s, f i z) = fun z ↦ f a z * ∏ i ∈ s, f i z := by
      funext z; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eq_of_differentiable_eq_on_real_gt_one {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (heq : ∀ x : ℝ, 1 < x → f (x : ℂ) = g (x : ℂ)) (s : ℂ) : f s = g s := by
  have h_freq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), f z = g z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hU
    let x : ℝ := 2 + min (1 / 2) (δ / 2)
    have hpos : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
    have hx_gt : 1 < x := by linarith
    have h_ne : (x : ℂ) ≠ 2 := by exact_mod_cast (show x ≠ 2 by linarith)
    have h_dist : dist (x : ℂ) 2 < δ := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.dist_eq, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, show x - 2 = min (1 / 2) (δ / 2) by simp [x],
        abs_of_pos hpos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    exact ⟨(x : ℂ), hδ_sub ⟨h_dist, h_ne⟩, heq x hx_gt⟩
  have h_eqOn : Set.EqOn f g Set.univ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (fun z _ ↦ hf.analyticAt z) (fun z _ ↦ hg.analyticAt z)
      isPreconnected_univ (Set.mem_univ (2 : ℂ)) h_freq
  exact h_eqOn (Set.mem_univ s)

/-- Comparing `entireRayHeckeL` of two narrow ray-class characters `χ₁` (mod `m₁`) and `χ₂` (mod `m₂`)
that agree on every prime outside a finite set `S` (with `χ₂` vanishing on `S`) and have the same
principality: `entireRayHeckeL k χ₂ s = (∏ v ∈ S, (1 - χ₁ v * v.q^{-s})) * entireRayHeckeL k χ₁ s`
for every `s : ℂ`. -/
lemma entireRayHeckeL_eq_mul_finProd_of_agree {k : Type} [Field k] [NumberField k]
    {m₁ m₂ : Ideal (𝓞 k)} (hm₁ : m₁ ≠ ⊥) (hm₂ : m₂ ≠ ⊥)
    (χ₁ : DedekindZetaZeroFree.RayClassCharacter k m₁)
    (χ₂ : DedekindZetaZeroFree.RayClassCharacter k m₂)
    (hprin : χ₁.IsPrincipal ↔ χ₂.IsPrincipal)
    (S : Finset (FinPlace k))
    (h_zero : ∀ v ∈ S, χ₂ v.asIdeal = 0)
    (h_agree : ∀ v : FinPlace k, v ∉ S → χ₂ v.asIdeal = χ₁ v.asIdeal) (s : ℂ) :
    entireRayHeckeL k χ₂ s =
      (∏ v ∈ S, (1 - χ₁ v.asIdeal * (v.q : ℂ) ^ (-s))) * entireRayHeckeL k χ₁ s := by
  let P (z : ℂ) : ℂ := ∏ v ∈ S, (1 - χ₁ v.asIdeal * (v.q : ℂ) ^ (-z))
  have hP_diff : Differentiable ℂ P := by
    refine differentiable_finset_prod S fun v _ ↦ ?_
    have hv_ne : (v.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans v.one_lt_q).ne'
    exact (differentiable_const 1).sub
      ((differentiable_const (χ₁ v.asIdeal)).mul (differentiable_neg.const_cpow (Or.inl hv_ne)))
  have h_eq_right (x : ℝ) (hx : 1 < x) :
      entireRayHeckeL k χ₂ (x : ℂ) = P (x : ℂ) * entireRayHeckeL k χ₁ (x : ℂ) := by
    have hx_re : 1 < (x : ℂ).re := by simpa using hx
    rw [entireRayHeckeL_eq_exp_neg_tsum_log hm₂ χ₂ hx_re,
      entireRayHeckeL_eq_exp_neg_tsum_log hm₁ χ₁ hx_re, hprin]
    have hsum₁ := summable_log_one_add_neg_mul_cpow_of_norm_le_one
      (fun v : FinPlace k ↦ norm_rayClassChar_le_one hm₁ χ₁ v.asIdeal) hx
    have hsum₂ := summable_log_one_add_neg_mul_cpow_of_norm_le_one
      (fun v : FinPlace k ↦ norm_rayClassChar_le_one hm₂ χ₂ v.asIdeal) hx
    have h_diff_sum :
        (∑' v : FinPlace k, Complex.log (1 + -(χ₁ v.asIdeal * (v.q : ℂ) ^ (-(x : ℂ))))) -
        (∑' v : FinPlace k, Complex.log (1 + -(χ₂ v.asIdeal * (v.q : ℂ) ^ (-(x : ℂ))))) =
        ∑ v ∈ S, Complex.log (1 + -(χ₁ v.asIdeal * (v.q : ℂ) ^ (-(x : ℂ)))) := by
      rw [← hsum₁.tsum_sub hsum₂]
      rw [tsum_eq_sum (s := S) fun v hv ↦ by rw [h_agree v hv, sub_self]]
      refine Finset.sum_congr rfl fun v hv ↦ by simp [h_zero v hv]
    have h_exp_P : Complex.exp (∑ v ∈ S, Complex.log (1 + -(χ₁ v.asIdeal * (v.q : ℂ) ^ (-(x : ℂ))))) =
        P (x : ℂ) := by
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hne : 1 + -(χ₁ v.asIdeal * (v.q : ℂ) ^ (-(x : ℂ))) ≠ 0 := by
        have hlt : ‖χ₁ v.asIdeal * (v.q : ℂ) ^ (-(x : ℂ))‖ < 1 := by
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans v.one_lt_q), neg_re,
            Complex.ofReal_re]
          have h1 : (v.q : ℝ) ^ (-x) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
            (Nat.one_lt_cast.2 v.one_lt_q) (by linarith)
          exact (mul_le_mul_of_nonneg_right (norm_rayClassChar_le_one hm₁ χ₁ v.asIdeal)
            (by positivity)).trans_lt (by rwa [one_mul])
        intro h0
        have heq : χ₁ v.asIdeal * (v.q : ℂ) ^ (-(x : ℂ)) = 1 := by linear_combination -h0
        rw [heq, norm_one] at hlt
        exact lt_irrefl 1 hlt
      rw [Complex.exp_log hne, sub_eq_add_neg]
    have h_exp_id :
        Complex.exp (-∑' v : FinPlace k, Complex.log (1 + -(χ₂ v.asIdeal * (v.q : ℂ) ^ (-(x : ℂ))))) =
          P (x : ℂ) *
            Complex.exp (-∑' v : FinPlace k, Complex.log (1 + -(χ₁ v.asIdeal * (v.q : ℂ) ^ (-(x : ℂ))))) := by
      rw [← h_exp_P, ← Complex.exp_add]
      congr 1
      linear_combination h_diff_sum
    rw [h_exp_id]; ring
  exact eq_of_differentiable_eq_on_real_gt_one
    (differentiable_entireRayHeckeL k χ₂) (hP_diff.mul (differentiable_entireRayHeckeL k χ₁))
    h_eq_right s

/-- Helper: every finite Euler factor `∏ v ∈ S, (1 - c v * v.q ^ (-ρ))` with `‖c v‖ ≤ 1` is nonzero
for `0 < ρ.re`. -/
private lemma finProd_euler_ne_zero_of_re_pos {k : Type} [Field k] [NumberField k]
    (S : Finset (FinPlace k)) {c : FinPlace k → ℂ} (hc : ∀ v ∈ S, ‖c v‖ ≤ 1)
    {ρ : ℂ} (hρ : 0 < ρ.re) :
    (∏ v ∈ S, (1 - c v * (v.q : ℂ) ^ (-ρ))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun v hv ↦ sub_ne_zero.2 fun h1 ↦ ?_
  have hlt : ‖c v * (v.q : ℂ) ^ (-ρ)‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans v.one_lt_q), neg_re]
    have hq : (v.q : ℝ) ^ (-ρ.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
      (Nat.one_lt_cast.2 v.one_lt_q) (by linarith)
    exact (mul_le_mul_of_nonneg_right (hc v hv) (by positivity)).trans_lt (by rwa [one_mul])
  rw [← h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- **Core Artin–Hecke cyclic factorization (`scope-reduction.md` eq. (1)):**
for any totally real `k`, nonzero `m : Ideal (𝓞 k)`, wide ray-class character `θ` mod `m`,
modulus `q ∈ {1, 4}` with `η : DirichletCharacter ℂ q` (either `1` mod `1`, or `ERH.chiFour` mod `4`),
there exists a finite cyclic **totally real** Galois extension `F / k` such that
`(∀ ρ, 1 / 2 < ρ.re → entireRayHeckeL F (normRayClassChar F η) ρ ≠ 0) →
  ∀ ρ, 1 / 2 < ρ.re → entireRayHeckeL k (RayOperations.mul θ (normRayClassChar k η)) ρ ≠ 0`. -/
private lemma exists_totallyReal_of_isEvenRayChar_mul_dirichlet
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (θ : DedekindZetaZeroFree.RayClassCharacter k m) (hθ : IsEvenRayChar θ)
    {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
    (h_eta_case : (q = 1 ∧ η = 1) ∨ (q = 4 ∧ ∃ h4 : q = 4, η = h4 ▸ chiFour)) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : NumberField.IsTotallyReal F)
      (_ : Algebra k F) (_ : IsGalois k F) (_ : IsMulCommutative (F ≃ₐ[k] F)),
      (∀ ρ : ℂ, 1 / 2 < ρ.re → entireRayHeckeL F (normRayClassChar F η) ρ ≠ 0) →
      ∀ ρ : ℂ, 1 / 2 < ρ.re →
        entireRayHeckeL k (DedekindZetaZeroFree.LargeSieve.RayOperations.mul θ (normRayClassChar k η)) ρ ≠ 0 := by
  let jΩ : k →ₐ[ℚ] Ω := IsAlgClosed.lift
  let : Algebra k Ω := jΩ.toRingHom.toAlgebra
  obtain ⟨F, hF_nf, hF_tr, hF_gal, hF_ab, n, hn_pos, hF_deg, h_pow_n, h_wq, h_efg, h_min_ord⟩ :=
    exists_totallyReal_cyclic_of_isEvenRayChar hm hθ
  refine ⟨F, inferInstance, hF_nf, hF_tr, inferInstance, hF_gal, hF_ab, fun hF_nz ρ hρ ↦ ?_⟩
  let m₀ : Ideal (𝓞 k) := m * Ideal.span {(q : 𝓞 k)}
  have hm₀ : m₀ ≠ ⊥ := mul_ne_zero hm (Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 (NeZero.ne q)))
  let ξ (j : Fin n) : DedekindZetaZeroFree.RayClassCharacter k m₀ :=
    DedekindZetaZeroFree.LargeSieve.RayOperations.mul (rayCharPow θ j.val) (normRayClassChar k η)
  -- Finite bad sets `S₀` in `k` and `Q₀` in `F`.
  let S₀ : Finset (FinPlace k) := modPrimes m₀
  let Q₀ : Finset (FinPlace F) :=
    (m₀.absNorm.primeFactors.biUnion fun p ↦ finPlacesAbove F p).filter fun w ↦ w.below k ∈ S₀
  have hQ₀_mem (w : FinPlace F) : w ∈ Q₀ ↔ w.below k ∈ S₀ := by
    simp only [Q₀, Finset.mem_filter, Finset.mem_biUnion, Nat.mem_primeFactors,
      and_iff_right_iff_imp]
    intro hw
    have hle : m₀ ≤ (w.below k).asIdeal := (mem_modPrimes_iff hm₀ _).1 hw
    have hmem_k : (m₀.absNorm : 𝓞 k) ∈ (w.below k).asIdeal := hle (Ideal.absNorm_mem m₀)
    have hmem_F : (m₀.absNorm : 𝓞 F) ∈ w.asIdeal := by
      have h1 : algebraMap (𝓞 k) (𝓞 F) (m₀.absNorm : 𝓞 k) ∈ w.asIdeal := hmem_k
      simpa using h1
    have hN_ne : m₀.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 hm₀
    have : w.asIdeal.IsPrime := w.isPrime
    have : NeZero w.asIdeal := ⟨w.ne_bot⟩
    have hp_prime : (w.asIdeal.under ℤ).absNorm.Prime := Nat.absNorm_under_prime w.asIdeal
    set p : ℕ := (w.asIdeal.under ℤ).absNorm
    have hp_mem : (p : 𝓞 F) ∈ w.asIdeal := by
      obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (w.asIdeal.under ℤ)
      have ha_abs : a.natAbs = p := by
        have h := congrArg Ideal.absNorm ha
        rw [Ideal.absNorm_span_singleton, Algebra.norm_self] at h
        simpa [p] using h.symm
      have hp_under : (p : ℤ) ∈ w.asIdeal.under ℤ := by
        rw [ha, Ideal.mem_span_singleton, ← Int.natAbs_dvd_natAbs, ha_abs, Int.natAbs_natCast]
      simpa [Ideal.mem_under] using hp_under
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_dvd : p ∣ m₀.absNorm := (w.natCast_mem_iff_dvd hp_mem).1 hmem_F
    exact ⟨p, ⟨hp_prime, hp_dvd, hN_ne⟩, (mem_finPlacesAbove_iff hp_prime).2 hp_mem⟩
  -- Compare principality: in case `q = 1`, `F` has `IsPrincipal = True` and ONLY `j = 0` is principal;
  -- in case `q = 4`, `F` has `IsPrincipal = False` and NO `j` is principal.
  have h_pref_eq (z : ℂ) :
      (if (normRayClassChar F η).IsPrincipal then z - 1 else 1) =
        ∏ j : Fin n, (if (ξ j).IsPrincipal then z - 1 else 1) := by
    rcases h_eta_case with ⟨rfl, rfl⟩ | ⟨rfl, h4, rfl⟩
    · -- Case `q = 1, η = 1`: `normRayClassChar F 1` is principal, and `(ξ j).IsPrincipal ↔ j.val = 0`.
      have hF_prin : (normRayClassChar F (1 : DirichletCharacter ℂ 1)).IsPrincipal := by
        rw [normRayClassChar_isPrincipal_iff]
        intro I _ _; simp
      have hξ_prin (j : Fin n) : (ξ j).IsPrincipal ↔ j.val = 0 := by
        constructor
        · intro hprin
          by_contra hne0
          have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hne0
          obtain ⟨v, hv_not, hv_ne⟩ := h_min_ord j.val hj_pos j.2
          have hv_cop_m : v.asIdeal ⊔ m = ⊤ := by
            by_contra hncop
            have hle := v.isMaximal.eq_of_le hncop le_sup_left
            exact hv_not ((mem_modPrimes_iff hm v).2 (le_sup_right.trans hle.symm.le))
          have hv_cop_m₀ : v.asIdeal ⊔ m₀ = ⊤ := by
            simpa [m₀] using hv_cop_m
          have h1 := hprin v.asIdeal v.ne_bot hv_cop_m₀
          simp only [ξ, DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply, rayCharPow,
            normRayClassChar_apply, v.ne_bot, hv_cop_m, ne_eq, not_true_eq_false, or_self,
            ↓reduceIte, MulChar.one_apply (isUnit_of_subsingleton _), mul_one] at h1
          exact hv_ne h1
        · intro hj0 I hI hcop
          have hcop_m : I ⊔ m = ⊤ := by simpa [m₀] using hcop
          simp [ξ, DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply, rayCharPow,
            normRayClassChar_apply, hI, hcop_m, hj0, MulChar.one_apply (isUnit_of_subsingleton _)]
      rw [ite_eq_left hF_prin]
      let j₀ : Fin n := ⟨0, hn_pos⟩
      rw [Finset.prod_eq_single j₀]
      · simp [hξ_prin j₀, j₀]
      · intro j _ hjne
        have : j.val ≠ 0 := fun h0 ↦ hjne (Fin.ext h0)
        simp [hξ_prin j, this]
      · intro h; exact (h (Finset.mem_univ j₀)).elim
    · -- Case `q = 4, η = chiFour`: neither `normRayClassChar F chiFour` nor any `ξ j` is principal!
      have h4_ne : (Ideal.span {(4 : 𝓞 F)}) ≠ ⊥ :=
        Ideal.span_singleton_eq_bot.not.2 (by norm_num)
      have hF_not : ¬(normRayClassChar F chiFour).IsPrincipal :=
        not_isPrincipal_of_isOddRayChar h4_ne normRayClassChar_chiFour_isOdd
      have hξ_not (j : Fin n) : ¬(ξ j).IsPrincipal := by
        refine not_isPrincipal_of_isOddRayChar hm₀ fun α hα hmod ↦ ?_
        rw [DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply]
        have hm1 : α - 1 ∈ m := Ideal.mul_le_left hmod
        have hm2 : α - 1 ∈ Ideal.span {(4 : 𝓞 k)} := Ideal.mul_le_right hmod
        rw [isEvenRayChar_rayCharPow hθ j.val α hα hm1, one_mul,
          normRayClassChar_chiFour_isOdd α hα hm2]
      simp [hF_not, hξ_not]
  -- Entire factorization on `ℂ`:
  -- `(∏ w ∈ Q₀, (1 - η w.q * w.q^{-s})) * entireRayHeckeL F (normRayClassChar F η) s = ∏ j, entireRayHeckeL k (ξ j) s`.
  let PF (z : ℂ) : ℂ := ∏ w ∈ Q₀, (1 - η w.q * (w.q : ℂ) ^ (-z))
  have hPF_diff : Differentiable ℂ PF := by
    refine differentiable_finset_prod Q₀ fun w _ ↦ ?_
    have hw_ne : (w.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans w.one_lt_q).ne'
    exact (differentiable_const 1).sub
      ((differentiable_const (η w.q)).mul (differentiable_neg.const_cpow (Or.inl hw_ne)))
  have h_prod_diff : Differentiable ℂ (fun z : ℂ ↦ ∏ j : Fin n, entireRayHeckeL k (ξ j) z) :=
    differentiable_finset_prod Finset.univ fun j _ ↦ differentiable_entireRayHeckeL k (ξ j)
  have h_eq_real (x : ℝ) (hx : 1 < x) :
      PF (x : ℂ) * entireRayHeckeL F (normRayClassChar F η) (x : ℂ) =
        ∏ j : Fin n, entireRayHeckeL k (ξ j) (x : ℂ) := by
    have hx_re : 1 < (x : ℂ).re := by simpa using hx
    have hqF_ne : Ideal.span {(q : 𝓞 F)} ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 (NeZero.ne q))
    rw [entireRayHeckeL_eq_exp_neg_tsum_log hqF_ne (normRayClassChar F η) hx_re]
    have h_rhs_each (j : Fin n) :
        entireRayHeckeL k (ξ j) (x : ℂ) = (if (ξ j).IsPrincipal then (x : ℂ) - 1 else 1) *
          Complex.exp (-∑' v : FinPlace k, Complex.log (1 + -(ξ j v.asIdeal * (v.q : ℂ) ^ (-(x : ℂ))))) :=
      entireRayHeckeL_eq_exp_neg_tsum_log hm₀ (ξ j) hx_re
    simp_rw [h_rhs_each]
    rw [Finset.prod_mul_distrib, ← h_pref_eq (x : ℂ), ← Complex.exp_sum]
    have h_sum_j (j : Fin n) : Summable fun v : FinPlace k ↦
        Complex.log (1 + -(ξ j v.asIdeal * (v.q : ℂ) ^ (-(x : ℂ)))) :=
      summable_log_one_add_neg_mul_cpow_of_norm_le_one
        (fun v ↦ norm_rayClassChar_le_one hm₀ (ξ j) v.asIdeal) hx
    have h_sum_F : Summable fun w : FinPlace F ↦
        Complex.log (1 + -((normRayClassChar F η) w.asIdeal * (w.q : ℂ) ^ (-(x : ℂ)))) :=
      summable_log_one_add_neg_mul_cpow_of_norm_le_one
        (fun w ↦ norm_rayClassChar_le_one hqF_ne (normRayClassChar F η) w.asIdeal) hx
    -- Fiberwise equality of log sums over `v : FinPlace k`.
    have h_fiber :
        (∑' w : FinPlace F, Complex.log (1 + -((normRayClassChar F η) w.asIdeal * (w.q : ℂ) ^ (-(x : ℂ))))) -
        (∑ w ∈ Q₀, Complex.log (1 + -(η w.q * (w.q : ℂ) ^ (-(x : ℂ))))) =
        ∑ j : Fin n, ∑' v : FinPlace k,
          Complex.log (1 + -(ξ j v.asIdeal * (v.q : ℂ) ^ (-(x : ℂ)))) := by
      have h_ind_le : ∀ w : FinPlace F, ‖Set.indicator (Q₀ : Set (FinPlace F))ᶜ (fun w : FinPlace F ↦ η w.q) w‖ ≤ 1 := by
        intro w
        by_cases hw : w ∈ Q₀
        · simp [hw]
        · simp [hw, η.norm_le_one]
      have h_F_ind :
          (∑' w : FinPlace F, Complex.log (1 + -((normRayClassChar F η) w.asIdeal * (w.q : ℂ) ^ (-(x : ℂ))))) -
          (∑ w ∈ Q₀, Complex.log (1 + -(η w.q * (w.q : ℂ) ^ (-(x : ℂ))))) =
          ∑' w : FinPlace F, Complex.log (1 + -(Set.indicator (Q₀ : Set (FinPlace F))ᶜ
            (fun w : FinPlace F ↦ η w.q) w * (w.q : ℂ) ^ (-(x : ℂ)))) := by
        have h_sum_ind := summable_log_one_add_neg_mul_cpow_of_norm_le_one h_ind_le hx
        have h_sub :
            (∑' w : FinPlace F, Complex.log (1 + -((normRayClassChar F η) w.asIdeal * (w.q : ℂ) ^ (-(x : ℂ))))) -
            (∑' w : FinPlace F, Complex.log (1 + -(Set.indicator (Q₀ : Set (FinPlace F))ᶜ
              (fun w : FinPlace F ↦ η w.q) w * (w.q : ℂ) ^ (-(x : ℂ))))) =
            ∑ w ∈ Q₀, Complex.log (1 + -(η w.q * (w.q : ℂ) ^ (-(x : ℂ)))) := by
          rw [← h_sum_F.tsum_sub h_sum_ind, tsum_eq_sum (s := Q₀)]
          · refine Finset.sum_congr rfl fun w hw ↦ by
              simp [hw, normRayClassChar_apply, w.ne_bot, FinPlace.q]
          · intro w hw
            simp [hw, normRayClassChar_apply, w.ne_bot, FinPlace.q]
        linear_combination h_sub
      rw [h_F_ind]
      have h_fib_F := ((summable_log_one_add_neg_mul_cpow_of_norm_le_one h_ind_le hx).hasSum.tsum_fiberwise
        (FinPlace.below k)).tsum_eq
      rw [← h_fib_F, ← Summable.tsum_finsetSum (fun j _ ↦ h_sum_j j)]
      refine tsum_congr fun v ↦ ?_
      by_cases hv : v ∈ S₀
      · -- Both sides are `0` for `v ∈ S₀`.
        have h_lhs : ∑' w : ↑(FinPlace.below k ⁻¹' {v}),
            Complex.log (1 + -(Set.indicator (Q₀ : Set (FinPlace F))ᶜ
              (fun w : FinPlace F ↦ η w.q) w.1 * (w.1.q : ℂ) ^ (-(x : ℂ)))) = 0 := by
          refine (tsum_congr fun w ↦ ?_).trans tsum_zero
          have hwv : w.1.below k = v := w.2
          have hwQ : w.1 ∈ Q₀ := (hQ₀_mem w.1).2 (hwv.symm ▸ hv)
          simp [hwQ]
        have h_rhs : ∑ j : Fin n, Complex.log (1 + -(ξ j v.asIdeal * (v.q : ℂ) ^ (-(x : ℂ)))) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have h0 : ξ j v.asIdeal = 0 := (ξ j |>.eq_zero_iff' v.asIdeal).2 (Or.inr fun htop ↦
            v.isPrime.ne_top (top_unique (htop ▸ sup_le le_rfl ((mem_modPrimes_iff hm₀ v).1 hv))))
          simp [h0]
        rw [h_lhs, h_rhs]
      · -- Unramified prime `v ∉ S₀`: apply `sum_log_one_sub_root_mul`!
        have hv_not_m : v ∉ modPrimes m := fun hvm ↦ hv ((mem_modPrimes_iff hm₀ v).2
          (Ideal.mul_le_left.trans ((mem_modPrimes_iff hm v).1 hvm)))
        have hv_cop_m : v.asIdeal ⊔ m = ⊤ := by
          by_contra hncop
          have hle := v.isMaximal.eq_of_le hncop le_sup_left
          exact hv_not_m ((mem_modPrimes_iff hm v).2 (le_sup_right.trans hle.symm.le))
        have hz_lt : ‖η v.q * (v.q : ℂ) ^ (-(x : ℂ))‖ < 1 := by
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans v.one_lt_q), neg_re,
            Complex.ofReal_re]
          have hq : (v.q : ℝ) ^ (-x) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
            (Nat.one_lt_cast.2 v.one_lt_q) (by linarith)
          exact (mul_le_mul_of_nonneg_right (η.norm_le_one _) (by positivity)).trans_lt (by rwa [one_mul])
        have h_rhs_eq :
            ∑ j : Fin n, Complex.log (1 + -(ξ j v.asIdeal * (v.q : ℂ) ^ (-(x : ℂ)))) =
              ((n / orderOf (θ v.asIdeal) : ℕ) : ℂ) *
                Complex.log (1 + -((η v.q * (v.q : ℂ) ^ (-(x : ℂ))) ^ orderOf (θ v.asIdeal))) := by
          rw [← sum_log_one_sub_root_mul hn_pos (h_pow_n v hv_not_m) hz_lt]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hξ_val : ξ j v.asIdeal = θ v.asIdeal ^ j.val * η v.q := by
            simp [ξ, DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply, rayCharPow,
              normRayClassChar_apply, v.ne_bot, hv_cop_m, FinPlace.q]
          rw [hξ_val, mul_assoc]
        have h_card_fib : {w : FinPlace F | w.below k = v}.ncard = n / orderOf (θ v.asIdeal) := by
          have hf_pos : 0 < orderOf (θ v.asIdeal) :=
            Nat.pos_of_dvd_of_pos (orderOf_dvd_iff_pow_eq_one.2 (h_pow_n v hv_not_m)) hn_pos
          exact Nat.eq_div_of_mul_eq_left hf_pos.ne' (h_efg v hv_not_m)
        have h_fin_fib : (FinPlace.below k ⁻¹' {v} : Set (FinPlace F)).Finite := by
          have h_sub : (FinPlace.below k ⁻¹' {v} : Set (FinPlace F)) ⊆
              (v.q.primeFactors.biUnion fun p ↦ finPlacesAbove F p : Set (FinPlace F)) := by
            intro w hw
            have hw' : w.below k = v := hw
            have : w.asIdeal.IsPrime := w.isPrime
            have : NeZero w.asIdeal := ⟨w.ne_bot⟩
            have hp_prime : (w.asIdeal.under ℤ).absNorm.Prime := Nat.absNorm_under_prime w.asIdeal
            set p : ℕ := (w.asIdeal.under ℤ).absNorm
            have hp_mem : (p : 𝓞 F) ∈ w.asIdeal := by
              obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (w.asIdeal.under ℤ)
              have ha_abs : a.natAbs = p := by
                have h := congrArg Ideal.absNorm ha
                rw [Ideal.absNorm_span_singleton, Algebra.norm_self] at h
                simpa [p] using h.symm
              have hp_under : (p : ℤ) ∈ w.asIdeal.under ℤ := by
                rw [ha, Ideal.mem_span_singleton, ← Int.natAbs_dvd_natAbs, ha_abs, Int.natAbs_natCast]
              simpa [Ideal.mem_under] using hp_under
            have hp_mem_v : (p : 𝓞 k) ∈ v.asIdeal := by
              rw [← hw']
              change algebraMap (𝓞 k) (𝓞 F) (p : 𝓞 k) ∈ w.asIdeal
              simpa using hp_mem
            have : Fact p.Prime := ⟨hp_prime⟩
            have hp_dvd : p ∣ v.q := by
              have h1 := (v.natCast_mem_iff_dvd hp_mem_v).1 (Ideal.absNorm_mem v.asIdeal)
              exact h1
            simp only [Finset.mem_coe, Finset.mem_biUnion, Nat.mem_primeFactors]
            exact ⟨p, ⟨hp_prime, hp_dvd, (zero_lt_one.trans v.one_lt_q).ne'⟩,
              (mem_finPlacesAbove_iff hp_prime).2 hp_mem⟩
          exact (Finset.finite_toSet _).subset h_sub
        let : Fintype ↑(FinPlace.below k ⁻¹' {v}) := h_fin_fib.fintype
        rw [h_rhs_eq, tsum_fintype]
        have h_each (w : ↑(FinPlace.below k ⁻¹' {v})) :
            Complex.log (1 + -(Set.indicator (Q₀ : Set (FinPlace F))ᶜ
              (fun w : FinPlace F ↦ η w.q) w.1 * (w.1.q : ℂ) ^ (-(x : ℂ)))) =
            Complex.log (1 + -((η v.q * (v.q : ℂ) ^ (-(x : ℂ))) ^ orderOf (θ v.asIdeal))) := by
          have hwv : w.1.below k = v := w.2
          have hw_notQ : w.1 ∉ Q₀ := fun hmem ↦ hv (hwv ▸ (hQ₀_mem w.1).1 hmem)
          rw [Set.indicator_of_mem (by simpa using hw_notQ), h_wq v hv_not_m w.1 hwv,
            Nat.cast_pow, map_pow, mul_pow]
          congr 4
          rw [Nat.cast_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
            ← Complex.ofReal_cpow (pow_nonneg (Nat.cast_nonneg _) _),
            ← Complex.ofReal_cpow (Nat.cast_nonneg _), ← Complex.ofReal_pow]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
        simp_rw [h_each]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1
        have hcard : Fintype.card ↑((FinPlace.below k : FinPlace F → FinPlace k) ⁻¹' {v}) =
            {w : FinPlace F | w.below k = v}.ncard := by
          have hset : ((FinPlace.below k : FinPlace F → FinPlace k) ⁻¹' {v}) =
              {w : FinPlace F | w.below k = v} := rfl
          rw [← hset, Set.ncard_eq_toFinset_card _ h_fin_fib]
          exact Fintype.card_of_subtype h_fin_fib.toFinset (fun _ ↦ Set.Finite.mem_toFinset _)
        rw [hcard, h_card_fib]
    have h_exp_PF : Complex.exp (∑ w ∈ Q₀, Complex.log (1 + -(η w.q * (w.q : ℂ) ^ (-(x : ℂ))))) =
        PF (x : ℂ) := by
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      have hne : 1 + -(η w.q * (w.q : ℂ) ^ (-(x : ℂ))) ≠ 0 := by
        have hlt : ‖η w.q * (w.q : ℂ) ^ (-(x : ℂ))‖ < 1 := by
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans w.one_lt_q), neg_re,
            Complex.ofReal_re]
          have hq : (w.q : ℝ) ^ (-x) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
            (Nat.one_lt_cast.2 w.one_lt_q) (by linarith)
          exact (mul_le_mul_of_nonneg_right (η.norm_le_one _) (by positivity)).trans_lt (by rwa [one_mul])
        intro h0
        have heq : η w.q * (w.q : ℂ) ^ (-(x : ℂ)) = 1 := by linear_combination -h0
        rw [heq, norm_one] at hlt
        exact lt_irrefl 1 hlt
      rw [Complex.exp_log hne, sub_eq_add_neg]
    have h_exp_all :
        PF (x : ℂ) * Complex.exp (-∑' w : FinPlace F,
          Complex.log (1 + -((normRayClassChar F η) w.asIdeal * (w.q : ℂ) ^ (-(x : ℂ))))) =
        Complex.exp (∑ j : Fin n, -∑' v : FinPlace k,
          Complex.log (1 + -(ξ j v.asIdeal * (v.q : ℂ) ^ (-(x : ℂ))))) := by
      rw [← h_exp_PF, ← Complex.exp_add, Finset.sum_neg_distrib]
      congr 1
      linear_combination -h_fiber
    rw [mul_left_comm, h_exp_all]
  -- Extend from `{x : ℝ | 1 < x}` to all of `ℂ` by analytic continuation.
  have h_eq_all : PF ρ * entireRayHeckeL F (normRayClassChar F η) ρ =
      ∏ j : Fin n, entireRayHeckeL k (ξ j) ρ :=
    eq_of_differentiable_eq_on_real_gt_one
      (hPF_diff.mul (differentiable_entireRayHeckeL F (normRayClassChar F η)))
      h_prod_diff h_eq_real ρ
  -- The LHS is nonzero at `ρ` (since `PF ρ ≠ 0` and `entireRayHeckeL F ... ρ ≠ 0`).
  have hPF_ne : PF ρ ≠ 0 :=
    finProd_euler_ne_zero_of_re_pos Q₀ (fun w _ ↦ η.norm_le_one _) (by linarith)
  have h_prod_ne : (∏ j : Fin n, entireRayHeckeL k (ξ j) ρ) ≠ 0 := by
    rw [← h_eq_all]
    exact mul_ne_zero hPF_ne (hF_nz ρ hρ)
  -- Extract the factor `j₁ := ⟨1 % n, Nat.mod_lt 1 hn_pos⟩`, where `ξ j₁` agrees with
  -- `RayOperations.mul θ (normRayClassChar k η)` on all ideals!
  let j₁ : Fin n := ⟨1 % n, Nat.mod_lt 1 hn_pos⟩
  have h_ξ1_ne : entireRayHeckeL k (ξ j₁) ρ ≠ 0 :=
    Finset.prod_ne_zero_iff.1 h_prod_ne j₁ (Finset.mem_univ j₁)
  have h_ξ1_val (I : Ideal (𝓞 k)) :
      ξ j₁ I = (DedekindZetaZeroFree.LargeSieve.RayOperations.mul θ (normRayClassChar k η)) I := by
    simp only [ξ, DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply, rayCharPow]
    by_cases hI : I = ⊥ ∨ I ⊔ m ≠ ⊤
    · have h0 : θ I = 0 := (θ.eq_zero_iff' I).2 hI
      simp [hI, h0]
    · push Not at hI
      rw [ite_eq_right (by simp [hI.1, hI.2])]
      have h_powI : θ I ^ n = 1 := by
        have h_map_prod : ∀ s : Finset (FinPlace k),
            θ (∏ v ∈ s, v.asIdeal ^ modExp I v) = ∏ v ∈ s, θ v.asIdeal ^ modExp I v := fun s ↦ by
          induction s using Finset.induction with
          | empty => simp [θ.map_top']
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, θ.map_mul', ih]
            congr 1
            have hp : ∀ r : ℕ, θ (a.asIdeal ^ r) = θ a.asIdeal ^ r := fun r ↦ by
              induction r with
              | zero => simp [θ.map_top']
              | succ r ihr => rw [pow_succ, pow_succ, θ.map_mul', ihr]
            exact hp _
        rw [← prod_modPrimes_pow_modExp hI.1, h_map_prod, ← Finset.prod_pow]
        refine Finset.prod_eq_one fun v hv ↦ ?_
        have hv_not_m : v ∉ modPrimes m := fun hvm ↦
          v.isPrime.ne_top (top_unique (hI.2 ▸ sup_le ((mem_modPrimes_iff hI.1 v).1 hv)
            ((mem_modPrimes_iff hm v).1 hvm)))
        rw [← pow_mul, mul_comm, pow_mul, h_pow_n v hv_not_m, one_pow]
      have h_mod1 : θ I ^ (1 % n) = θ I := by
        by_cases hn1 : n = 1
        · subst hn1; simpa using h_powI.symm
        · rw [Nat.mod_eq_of_lt (by omega : 1 < n), pow_one]
      rw [h_mod1]
  have h_ξ1_prin : (DedekindZetaZeroFree.LargeSieve.RayOperations.mul θ (normRayClassChar k η)).IsPrincipal ↔
      (ξ j₁).IsPrincipal := by
    constructor <;> intro hp I hI hcop
    · rw [h_ξ1_val]; exact hp I hI hcop
    · rw [← h_ξ1_val]; exact hp I hI hcop
  have h_L := entireRayHeckeL_eq_mul_finProd_of_agree hm₀ hm₀
    (DedekindZetaZeroFree.LargeSieve.RayOperations.mul θ (normRayClassChar k η)) (ξ j₁)
    h_ξ1_prin ∅ (by simp) (fun v _ ↦ h_ξ1_val v.asIdeal) ρ
  simpa [h_L] using h_ξ1_ne

end New.UniformSign

namespace ERH

open New New.UniformSign

/-- **Single-field uniform-sign scope reduction (`scope-reduction.md`, `#1340`):**
for any totally real number field `k`, any nonzero ideal `m : Ideal (𝓞 k)`, and any narrow
ray-class character `χ : DedekindZetaZeroFree.RayClassCharacter k m` of uniform sign at all real
places (`ERH.IsUniformSign χ`), there exists a single finite abelian **totally real** Galois
extension `F / k` such that:
* if `χ` is totally even (`ERH.IsEvenRayChar χ`), non-vanishing of `ζ_F` on `Re ρ > 1 / 2` implies
  `New.entireRayHeckeL k χ ρ ≠ 0` on `Re ρ > 1 / 2`;
* if `χ` is totally odd (`ERH.IsOddRayChar χ`), non-vanishing of `L_F(·, χ₄ ∘ N_{F/ℚ})` on
  `Re ρ > 1 / 2` implies `New.entireRayHeckeL k χ ρ ≠ 0` on `Re ρ > 1 / 2`. -/
theorem uniformSign_of_field
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) (hχ : ERH.IsUniformSign χ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : NumberField.IsTotallyReal F)
      (_ : Algebra k F) (_ : IsGalois k F) (_ : IsMulCommutative (F ≃ₐ[k] F)),
      (ERH.IsEvenRayChar χ →
        (∀ ρ : ℂ, 1 / 2 < ρ.re →
          New.entireRayHeckeL F (New.normRayClassChar F (1 : DirichletCharacter ℂ 1)) ρ ≠ 0) →
        ∀ ρ : ℂ, 1 / 2 < ρ.re → New.entireRayHeckeL k χ ρ ≠ 0) ∧
      (ERH.IsOddRayChar χ →
        (∀ ρ : ℂ, 1 / 2 < ρ.re →
          New.entireRayHeckeL F (New.normRayClassChar F ERH.chiFour) ρ ≠ 0) →
        ∀ ρ : ℂ, 1 / 2 < ρ.re → New.entireRayHeckeL k χ ρ ≠ 0) := by
  rcases hχ with h_even | h_odd
  · obtain ⟨F, hF1, hF2, hF3, hF4, hF5, hF6, hF_imp⟩ :=
      exists_totallyReal_of_isEvenRayChar_mul_dirichlet k hm χ h_even
        (1 : DirichletCharacter ℂ 1) (Or.inl ⟨rfl, rfl⟩)
    refine ⟨F, hF1, hF2, hF3, hF4, hF5, hF6, fun _ hF_nz ρ hρ ↦ ?_, fun h_odd' ↦ ?_⟩
    · have hmul_ne := hF_imp hF_nz ρ hρ
      have hm1 : m * Ideal.span {((1 : ℕ) : 𝓞 k)} ≠ ⊥ := by simpa using hm
      have h_prin : χ.IsPrincipal ↔
          (DedekindZetaZeroFree.LargeSieve.RayOperations.mul χ
            (New.normRayClassChar k (1 : DirichletCharacter ℂ 1))).IsPrincipal := by
        constructor <;> intro hp I hI hcop
        · have hcop' : I ⊔ m = ⊤ := by simpa using hcop
          simpa [DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply,
            New.normRayClassChar_apply, hI, MulChar.one_apply (isUnit_of_subsingleton _)] using
            hp I hI hcop'
        · have hcop' : I ⊔ (m * Ideal.span {((1 : ℕ) : 𝓞 k)}) = ⊤ := by simpa using hcop
          simpa [DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply,
            New.normRayClassChar_apply, hI, MulChar.one_apply (isUnit_of_subsingleton _)] using
            hp I hI hcop'
      have h_L := entireRayHeckeL_eq_mul_finProd_of_agree hm hm1 χ
        (DedekindZetaZeroFree.LargeSieve.RayOperations.mul χ
          (New.normRayClassChar k (1 : DirichletCharacter ℂ 1)))
        h_prin ∅ (by simp) (fun v _ ↦ by
          simp [DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply,
            New.normRayClassChar_apply, v.ne_bot, MulChar.one_apply (isUnit_of_subsingleton _)]) ρ
      simpa [h_L] using hmul_ne
    · -- A character cannot be both even and odd on a totally real field!
      exfalso
      have h_mul_odd : IsOddRayChar (DedekindZetaZeroFree.LargeSieve.RayOperations.mul χ
          (New.normRayClassChar k (1 : DirichletCharacter ℂ 1))) := fun α hα hmod ↦ by
        have hm1 : α - 1 ∈ m := by simpa using hmod
        simpa [DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply,
          New.normRayClassChar_apply, Ideal.span_singleton_eq_bot.not.2 hα,
          MulChar.one_apply (isUnit_of_subsingleton _)] using h_odd' α hα hm1
      have h_even_not_odd : ¬IsOddRayChar χ := fun ho ↦ by
        -- Evaluate `h_even` and `ho` at `α` with `α - 1 ∈ m` and `Algebra.norm ℤ α < 0`.
        have h_not_prin := not_isPrincipal_of_isOddRayChar hm ho
        -- Actually use a direct sign witness: pick `α` from `not_isPrincipal_of_isOddRayChar`?
        -- Simpler: multiply `χ` by `1`? Even simpler: `ho` and `h_even` directly contradict `not_isPrincipal_of_isOddRayChar` on the trivial character!
        let χ_triv : DedekindZetaZeroFree.RayClassCharacter k m := rayCharPow χ 0
        have h_triv_prin : χ_triv.IsPrincipal := fun I hI hcop ↦ by
          simp [χ_triv, rayCharPow, hI, hcop]
        have h_triv_odd : IsOddRayChar χ_triv := fun α hα hmod ↦ by
          have h1 := h_even α hα hmod
          have h2 := ho α hα hmod
          have h_ne : Ideal.span {α} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hα
          have h_cop : Ideal.span {α} ⊔ m = ⊤ := by
            rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
            exact ⟨α, Ideal.subset_span rfl, -(α - 1), m.neg_mem hmod, by ring⟩
          simp only [χ_triv, rayCharPow, h_ne, h_cop, ne_eq, not_true_eq_false, or_self, ↓reduceIte,
            pow_zero]
          exact h1.symm.trans h2
        exact not_isPrincipal_of_isOddRayChar hm h_triv_odd h_triv_prin
      exact h_even_not_odd h_odd'
  · -- Odd case: twist `θ := χ * chiFour` (totally even!), then twist back by `chiFour`.
    let m₄ : Ideal (𝓞 k) := m * Ideal.span {(4 : 𝓞 k)}
    have hm₄ : m₄ ≠ ⊥ := mul_ne_zero hm (Ideal.span_singleton_eq_bot.not.2 (by norm_num))
    let θ : DedekindZetaZeroFree.RayClassCharacter k m₄ :=
      DedekindZetaZeroFree.LargeSieve.RayOperations.mul χ (New.normRayClassChar k ERH.chiFour)
    have hθ_even : IsEvenRayChar θ := isEvenRayChar_mul_chiFour h_odd
    obtain ⟨F, hF1, hF2, hF3, hF4, hF5, hF6, hF_imp⟩ :=
      exists_totallyReal_of_isEvenRayChar_mul_dirichlet k hm₄ θ hθ_even
        ERH.chiFour (Or.inr ⟨rfl, rfl, rfl⟩)
    refine ⟨F, hF1, hF2, hF3, hF4, hF5, hF6, fun h_even' ↦ ?_, fun _ hF_nz ρ hρ ↦ ?_⟩
    · exfalso
      let χ_triv : DedekindZetaZeroFree.RayClassCharacter k m := rayCharPow χ 0
      have h_triv_prin : χ_triv.IsPrincipal := fun I hI hcop ↦ by
        simp [χ_triv, rayCharPow, hI, hcop]
      have h_triv_odd : IsOddRayChar χ_triv := fun α hα hmod ↦ by
        have h1 := h_even' α hα hmod
        have h2 := h_odd α hα hmod
        have h_ne : Ideal.span {α} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hα
        have h_cop : Ideal.span {α} ⊔ m = ⊤ := by
          rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
          exact ⟨α, Ideal.subset_span rfl, -(α - 1), m.neg_mem hmod, by ring⟩
        simp only [χ_triv, rayCharPow, h_ne, h_cop, ne_eq, not_true_eq_false, or_self, ↓reduceIte,
          pow_zero]
        exact h1.symm.trans h2
      exact not_isPrincipal_of_isOddRayChar hm h_triv_odd h_triv_prin
    · have hmul_ne := hF_imp hF_nz ρ hρ
      let χ₂ := DedekindZetaZeroFree.LargeSieve.RayOperations.mul θ (New.normRayClassChar k ERH.chiFour)
      have hm₂ : m₄ * Ideal.span {(4 : 𝓞 k)} ≠ ⊥ :=
        mul_ne_zero hm₄ (Ideal.span_singleton_eq_bot.not.2 (by norm_num))
      have hχ₂_odd : IsOddRayChar χ₂ := fun α hα hmod ↦ by
        rw [DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply]
        have hm1 : α - 1 ∈ m₄ := Ideal.mul_le_left hmod
        have hm2 : α - 1 ∈ Ideal.span {(4 : 𝓞 k)} := Ideal.mul_le_right hmod
        rw [hθ_even α hα hm1, one_mul, normRayClassChar_chiFour_isOdd α hα hm2]
      have h_prin : χ.IsPrincipal ↔ χ₂.IsPrincipal :=
        iff_of_false (not_isPrincipal_of_isOddRayChar hm h_odd)
          (not_isPrincipal_of_isOddRayChar hm₂ hχ₂_odd)
      let S₂ : Finset (FinPlace k) := modPrimes (Ideal.span {(4 : 𝓞 k)})
      have h_zero : ∀ v ∈ S₂, χ₂ v.asIdeal = 0 := fun v hv ↦ by
        have h4le : Ideal.span {(4 : 𝓞 k)} ≤ v.asIdeal :=
          (mem_modPrimes_iff (Ideal.span_singleton_eq_bot.not.2 (by norm_num)) v).1 hv
        exact (χ₂.eq_zero_iff' v.asIdeal).2 (Or.inr fun htop ↦
          v.isPrime.ne_top (top_unique (htop ▸ sup_le le_rfl (Ideal.mul_le_right.trans h4le))))
      have h_agree : ∀ v : FinPlace k, v ∉ S₂ → χ₂ v.asIdeal = χ v.asIdeal := fun v hv ↦ by
        have h4_not : ¬Ideal.span {(4 : 𝓞 k)} ≤ v.asIdeal :=
          mt (mem_modPrimes_iff (Ideal.span_singleton_eq_bot.not.2 (by norm_num)) v).2 hv
        have hcop4 : v.asIdeal ⊔ Ideal.span {(4 : 𝓞 k)} = ⊤ := by
          by_contra hncop
          have hle := v.isMaximal.eq_of_le hncop le_sup_left
          exact h4_not (le_sup_right.trans hle.symm.le)
        have hodd_q : Odd v.q := by
          have hcop : (4 : ℕ).Coprime v.q := (sup_span_natCast_eq_top_iff_coprime v.ne_bot).1 hcop4
          have h2 : ¬2 ∣ v.q :=
            (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).1 (hcop.coprime_dvd_left (by decide))
          exact Nat.odd_iff.2 (by omega)
        have hsq : ERH.chiFour v.q * ERH.chiFour v.q = 1 := by
          rw [chiFour_apply_nat_of_odd hodd_q]; split_ifs <;> norm_num
        simp only [χ₂, θ, DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply,
          New.normRayClassChar_apply, v.ne_bot, ↓reduceIte, mul_assoc, hsq, mul_one]
      have h_L := entireRayHeckeL_eq_mul_finProd_of_agree hm hm₂ χ χ₂ h_prin S₂ h_zero h_agree ρ
      rw [h_L] at hmul_ne
      exact right_ne_zero_of_mul hmul_ne

/-- **Universal uniform-sign ERH theorem (`ERH.uniformSign`, `scope-reduction.md`, `#1340`):**
if for every totally real number field `F`, both the completed Dedekind zeta function
`New.entireRayHeckeL F (New.normRayClassChar F 1)` and the norm-pullback twist
`New.entireRayHeckeL F (New.normRayClassChar F ERH.chiFour)` have no zero in `Re ρ > 1 / 2`,
then for every totally real number field `k`, every nonzero ideal `m : Ideal (𝓞 k)`, every
narrow ray-class character `χ : DedekindZetaZeroFree.RayClassCharacter k m` of uniform sign at
all real places (`ERH.IsUniformSign χ`), and every `ρ : ℂ` with `1 / 2 < ρ.re`,
`New.entireRayHeckeL k χ ρ ≠ 0`. -/
theorem uniformSign
    (h_zeta : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] {ρ : ℂ},
      1 / 2 < ρ.re →
      New.entireRayHeckeL F (New.normRayClassChar F (1 : DirichletCharacter ℂ 1)) ρ ≠ 0)
    (h_chi4 : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] {ρ : ℂ},
      1 / 2 < ρ.re →
      New.entireRayHeckeL F (New.normRayClassChar F ERH.chiFour) ρ ≠ 0)
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) (hχ : ERH.IsUniformSign χ)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k χ ρ ≠ 0 := by
  obtain ⟨F, _, _, _, _, _, _, h_even_imp, h_odd_imp⟩ := uniformSign_of_field k hm χ hχ
  rcases hχ with h_even | h_odd
  · exact h_even_imp h_even (fun z hz ↦ h_zeta F hz) ρ hρ
  · exact h_odd_imp h_odd (fun z hz ↦ h_chi4 F hz) ρ hρ

end ERH
