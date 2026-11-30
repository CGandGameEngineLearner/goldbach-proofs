import DedekindZetaZeroFree.CharacterSums.Gauss.RayClasses.NormalizedFactor
import DedekindZetaZeroFree.HarmonicAnalysis.Poisson.ShiftedParityGaussian
import DedekindZetaZeroFree.Theta.RayClasses.UnramifiedDualConjugacy
import DedekindZetaZeroFree.Theta.Unfolding.ParityThetaMellinIntegral
import New.Derivatives.Field.FrobeniusPatternAverage
import New.Reduction.Zeros.HeckeQuadraticTwist

/-!
# Hecke theta fold `(F1)` and unconditional `ERH.Target1_choice_of_d k` over every totally real field

For every totally real number field `k` (abelian or non-abelian), every nonzero ideal modulus
`m : Ideal (𝓞 k)`, and every primitive non-principal narrow ray-class character
`η : DedekindZetaZeroFree.RayClassCharacter k m`, this file proves:

1. `New.hasThetaFold_of_isPrimitive`: `New.HasThetaFold` holds for `η` with parity list
   `New.parityList k (New.realSignFinset hm η)` of length `[k : ℚ]` (equal to
   `List.replicate [k : ℚ] 0` when `η` is wide / trivial infinite type), entire `L`-function
   `New.entireRayHeckeL k η`, and conductor `D = |NumberField.discr k| * m.absNorm`, via
   real-parity weighted ideal blocks, Mellin calibration (`RayParity.integral_gδ_mellin`), Fourier
   inversion (`Integrable.fourierInv_fourier_eq`), and shifted Poisson dual conjugacy
   (`RayParity.ShiftedPoisson.poisson` + `primitiveUnitChar_fourier`).
2. `ERH.target1_choice_of_d`: **unconditional discharge of `ERH.Target1_choice_of_d k`** for every
   totally real number field `k`, wiring `New.hasThetaFold_of_isPrimitive` directly into
   `ERH.target1_choice_of_d_of_hasThetaFold`.
3. `ERH.main_of_polar_family_uncond` & `ERH.dedekindZeta_nonvanishing_of_polar_family_uncond`:
   M9 intrinsic assembly with `hTarget1 : ERH.Target1_choice_of_d k` eliminated unconditionally.
-/

noncomputable section

open Complex MeasureTheory Set Real Filter Topology NumberField Finset
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient DedekindZetaZeroFree.Hecke
open scoped Classical ComplexConjugate nonZeroDivisors

namespace New

/-! ### Section 1: Totally real places, parity lists, and `heckeGamma = κδ` -/

section ParityGamma

variable (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]

omit [NumberField k] in
private lemma isEmpty_complexPlaces_of_isTotallyReal :
    IsEmpty {w : NumberField.InfinitePlace k // NumberField.InfinitePlace.IsComplex w} :=
  ⟨fun w ↦ NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr w.2
    (NumberField.IsTotallyReal.isReal w.1)⟩

private lemma nrComplexPlaces_eq_zero_of_isTotallyReal :
    NumberField.InfinitePlace.nrComplexPlaces k = 0 := by
  have := isEmpty_complexPlaces_of_isTotallyReal k
  exact Fintype.card_eq_zero

private lemma nrRealPlaces_eq_finrank_of_isTotallyReal :
    NumberField.InfinitePlace.nrRealPlaces k = Module.finrank ℚ k := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank k
  rw [nrComplexPlaces_eq_zero_of_isTotallyReal k] at h
  omega

/-- Parity list `a : List (Fin 2)` of length `[k : ℚ]` associated to a subset
`δ : Finset (RayCoset.RealPlaces k)` of real places of a totally real field `k`.
When `δ = ∅`, this is identically `List.replicate (Module.finrank ℚ k) 0`. -/
def parityList (δ : Finset (RayCoset.RealPlaces k)) : List (Fin 2) :=
  List.replicate (Module.finrank ℚ k - δ.card) 0 ++ List.replicate δ.card 1

omit [NumberField.IsTotallyReal k] in
private lemma parityList_empty :
    parityList k ∅ = List.replicate (Module.finrank ℚ k) 0 := by
  simp [parityList]

private lemma parityList_length (δ : Finset (RayCoset.RealPlaces k)) :
    (parityList k δ).length = Module.finrank ℚ k := by
  have hle : δ.card ≤ Module.finrank ℚ k := by
    rw [← nrRealPlaces_eq_finrank_of_isTotallyReal k]
    exact Finset.card_le_univ δ
  simp only [parityList, List.length_append, List.length_replicate]
  omega

lemma parityList_ne_nil (δ : Finset (RayCoset.RealPlaces k)) :
    parityList k δ ≠ [] := by
  intro h
  have hlen := parityList_length k δ
  rw [h, List.length_nil] at hlen
  exact Module.finrank_pos.ne hlen

/-- Exact evaluation `gaussianMellin j s = 2⁻¹ * Complex.Gammaℝ (s + j)` for `0 < s.re`. -/
private lemma gaussianMellin_eq_half_Gammaℝ (j : Fin 2) {s : ℂ} (hs : 0 < s.re) :
    New.gaussianMellin j s = (2 : ℂ)⁻¹ * Complex.Gammaℝ (s + (j.val : ℂ)) := by
  rw [New.gaussianMellin_eq hs, div_eq_inv_mul]

/-- For a totally real field `k` and any parity subset `δ : Finset (RayCoset.RealPlaces k)`,
`New.heckeGamma (parityList k δ) s = RayParity.κδ k δ s` on `0 < s.re`. -/
lemma heckeGamma_parityList_eq_kappa (δ : Finset (RayCoset.RealPlaces k))
    {s : ℂ} (hs : 0 < s.re) :
    New.heckeGamma (parityList k δ) s = RayParity.κδ k δ s := by
  have hle : δ.card ≤ Module.finrank ℚ k := by
    rw [← nrRealPlaces_eq_finrank_of_isTotallyReal k]
    exact Finset.card_le_univ δ
  have h_lhs : New.heckeGamma (parityList k δ) s =
      ((2 : ℂ) ^ Module.finrank ℚ k)⁻¹ *
        Complex.Gammaℝ s ^ (Module.finrank ℚ k - δ.card) *
        Complex.Gammaℝ (s + 1) ^ δ.card := by
    unfold New.heckeGamma parityList
    rw [List.map_append, List.prod_append, List.map_replicate, List.map_replicate,
      List.prod_replicate, List.prod_replicate,
      gaussianMellin_eq_half_Gammaℝ 0 hs, gaussianMellin_eq_half_Gammaℝ 1 hs]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one, mul_pow]
    have h2 : ((2 : ℂ)⁻¹) ^ (Module.finrank ℚ k - δ.card) * ((2 : ℂ)⁻¹) ^ δ.card =
        ((2 : ℂ) ^ Module.finrank ℚ k)⁻¹ := by
      rw [← pow_add, Nat.sub_add_cancel hle, inv_pow]
    calc ((2 : ℂ)⁻¹ ^ (Module.finrank ℚ k - δ.card) * Complex.Gammaℝ s ^ (Module.finrank ℚ k - δ.card)) *
          ((2 : ℂ)⁻¹ ^ δ.card * Complex.Gammaℝ (s + 1) ^ δ.card)
      _ = (((2 : ℂ)⁻¹ ^ (Module.finrank ℚ k - δ.card) * (2 : ℂ)⁻¹ ^ δ.card) *
            Complex.Gammaℝ s ^ (Module.finrank ℚ k - δ.card)) *
            Complex.Gammaℝ (s + 1) ^ δ.card := by ring
      _ = _ := by rw [h2]
  have h_prod : (∏ v : RayCoset.RealPlaces k,
        Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0)) =
      Complex.Gammaℝ s ^ (Module.finrank ℚ k - δ.card) * Complex.Gammaℝ (s + 1) ^ δ.card := by
    have hsplit : (Finset.univ : Finset (RayCoset.RealPlaces k)) = δ ∪ (Finset.univ \ δ) := by
      ext v; simp
    have hdisj : Disjoint δ (Finset.univ \ δ) := disjoint_sdiff_self_right
    conv_lhs => rw [hsplit]
    rw [Finset.prod_union hdisj]
    have h1 : (∏ v ∈ δ, Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0)) =
        Complex.Gammaℝ (s + 1) ^ δ.card := by
      calc (∏ v ∈ δ, Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0))
        _ = ∏ _v ∈ δ, Complex.Gammaℝ (s + 1) := Finset.prod_congr rfl fun v hv ↦ by simp [hv]
        _ = Complex.Gammaℝ (s + 1) ^ δ.card := Finset.prod_const _
    have h2 : (∏ v ∈ (Finset.univ \ δ), Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0)) =
        Complex.Gammaℝ s ^ (Module.finrank ℚ k - δ.card) := by
      calc (∏ v ∈ (Finset.univ \ δ), Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0))
        _ = ∏ _v ∈ (Finset.univ \ δ), Complex.Gammaℝ s :=
              Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_sdiff.1 hv).2]
        _ = Complex.Gammaℝ s ^ (Finset.univ \ δ).card := Finset.prod_const _
        _ = Complex.Gammaℝ s ^ (Module.finrank ℚ k - δ.card) := by
              congr 1
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ δ), Finset.card_univ,
                ← nrRealPlaces_eq_finrank_of_isTotallyReal k]
    rw [h1, h2, mul_comm]
  rw [h_lhs, RayParity.κδ, nrComplexPlaces_eq_zero_of_isTotallyReal k,
    nrRealPlaces_eq_finrank_of_isTotallyReal k, h_prod]
  simp only [pow_zero, inv_one, mul_one, mul_assoc]

end ParityGamma

/-! ### Section 2: Real sign character `δ_η` and primitive finite residue character `realResidueChar` -/

section RealSignAndResidue

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Product of signs at the real places in `δ : Finset (RayCoset.RealPlaces k)`. -/
private def realSignProd (k : Type) [Field k] [NumberField k]
    (δ : Finset (RayCoset.RealPlaces k)) (x : k) : ℂ :=
  ∏ v ∈ δ, (Real.sign (RayCoset.realEmbedding k v x) : ℂ)

private lemma real_sign_mul (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.sign_of_neg hx, Real.sign_of_neg hy, Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy)]; norm_num
  · simp
  · rw [Real.sign_of_neg hx, Real.sign_of_pos hy, Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy)]; norm_num
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_neg hy, Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy)]; norm_num
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_pos hy, Real.sign_of_pos (mul_pos hx hy)]; norm_num

omit [NumberField.IsTotallyReal k] in
private lemma realSignProd_mul (δ : Finset (RayCoset.RealPlaces k)) (x y : k) :
    realSignProd k δ (x * y) = realSignProd k δ x * realSignProd k δ y := by
  unfold realSignProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [map_mul, real_sign_mul, Complex.ofReal_mul]

omit [NumberField.IsTotallyReal k] in
private lemma realSignProd_inv (δ : Finset (RayCoset.RealPlaces k)) (x : k) :
    realSignProd k δ x⁻¹ = realSignProd k δ x := by
  unfold realSignProd
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [map_inv₀, Real.sign_inv]

omit [NumberField.IsTotallyReal k] in
private lemma realSignProd_mul_self (δ : Finset (RayCoset.RealPlaces k)) {x : k} (hx : x ≠ 0) :
    realSignProd k δ x * realSignProd k δ x = 1 := by
  rw [← realSignProd_mul]
  unfold realSignProd
  refine Finset.prod_eq_one fun v _ ↦ ?_
  have hv : RayCoset.realEmbedding k v x ≠ 0 := (map_ne_zero _).2 hx
  rw [map_mul, Real.sign_of_pos (mul_self_pos.2 hv), Complex.ofReal_one]

omit [NumberField.IsTotallyReal k] in
private lemma realSignProd_conj (δ : Finset (RayCoset.RealPlaces k)) (x : k) :
    (starRingEnd ℂ) (realSignProd k δ x) = realSignProd k δ x := by
  unfold realSignProd
  rw [map_prod]
  refine Finset.prod_congr rfl fun v _ ↦ Complex.conj_ofReal _

omit [NumberField.IsTotallyReal k] in
private lemma realSignProd_eq_one_of_totPos (δ : Finset (RayCoset.RealPlaces k)) {x : k}
    (hx : ∀ φ : k →+* ℝ, 0 < φ x) :
    realSignProd k δ x = 1 := by
  unfold realSignProd
  refine Finset.prod_eq_one fun v _ ↦ ?_
  rw [Real.sign_of_pos (hx _), Complex.ofReal_one]

omit [NumberField.IsTotallyReal k] in
private lemma realSignProd_empty (x : k) : realSignProd k ∅ x = 1 := by
  simp [realSignProd]

omit [NumberField.IsTotallyReal k] in
/-- For every nonzero ideal `m : Ideal (𝓞 k)` and every `α : 𝓞 k`, there exists a totally positive
`β : 𝓞 k` congruent to `α` modulo `m`. -/
private lemma exists_totPos_congr_mod {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (α : 𝓞 k) :
    ∃ β : 𝓞 k, (∀ φ : k →+* ℝ, 0 < φ (β : k)) ∧ β - α ∈ m := by
  have hN_pos : 0 < m.absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hm)
  have hN_mem : (m.absNorm : 𝓞 k) ∈ m := Ideal.absNorm_mem m
  let embFin : Fintype (k →+* ℝ) := by
    have hinj : Function.Injective (fun φ : k →+* ℝ ↦ Complex.ofRealHom.comp φ) := fun φ₁ φ₂ h ↦ by
      ext x; exact Complex.ofReal_injective (RingHom.congr_fun h x)
    exact Fintype.ofFinite (k →+* ℝ)
  let M : ℝ := ∑ φ : k →+* ℝ, |φ (α : k)|
  obtain ⟨t, ht⟩ := exists_nat_gt M
  refine ⟨α + ((t + 1 : ℕ) : 𝓞 k) * (m.absNorm : 𝓞 k), fun φ ↦ ?_, ?_⟩
  · have h_le : |φ (α : k)| ≤ M :=
      Finset.single_le_sum (fun ψ _ ↦ abs_nonneg (ψ (α : k))) (Finset.mem_univ φ)
    have h_neg : -M ≤ φ (α : k) := neg_le_of_abs_le h_le
    have h_N : (1 : ℝ) ≤ (m.absNorm : ℝ) := by exact_mod_cast hN_pos
    have h_t : M < (t + 1 : ℝ) := by linarith
    have h_val : φ ((α + ((t + 1 : ℕ) : 𝓞 k) * (m.absNorm : 𝓞 k) : 𝓞 k) : k) =
        φ (α : k) + ((t + 1 : ℝ) * (m.absNorm : ℝ)) := by
      simp [map_add, map_mul, map_natCast]
    rw [h_val]
    have h_mul : (t + 1 : ℝ) ≤ (t + 1 : ℝ) * (m.absNorm : ℝ) :=
      le_mul_of_one_le_right (by positivity) h_N
    linarith
  · rw [add_sub_cancel_left]
    exact m.mul_mem_left _ hN_mem

/-- For any nonzero ideal `m : Ideal (𝓞 k)` and any prescribed signs `ε : RayCoset.RealPlaces k → ℤˣ`,
there exists a nonzero `α : 𝓞 k` with `α - 1 ∈ m` and `sign (v α) = ε v` for every real place `v`. -/
private lemma exists_congr_one_with_signs {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (ε : RayCoset.RealPlaces k → ℤˣ) :
    ∃ α : 𝓞 k, α ≠ 0 ∧ α - 1 ∈ m ∧
      ∀ v : RayCoset.RealPlaces k, Real.sign (RayCoset.realEmbedding k v (α : k)) = ((ε v : ℤ) : ℝ) := by
  have hN_pos : 0 < m.absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hm)
  have hN_mem : (m.absNorm : 𝓞 k) ∈ m := Ideal.absNorm_mem m
  -- Lift `ε` to `(k →+* ℝ) → ℤˣ`.
  let embToPlace (φ : k →+* ℝ) : RayCoset.RealPlaces k :=
    ⟨NumberField.InfinitePlace.mk (Complex.ofRealHom.comp φ),
      ⟨Complex.ofRealHom.comp φ, by
        ext x; simp, rfl⟩⟩
  have h_realEmb (φ : k →+* ℝ) : RayCoset.realEmbedding k (embToPlace φ) = φ := by
    ext x
    apply Complex.ofReal_injective
    change ((NumberField.InfinitePlace.embedding_of_isReal (embToPlace φ).property) x : ℂ) = _
    rw [NumberField.InfinitePlace.embedding_of_isReal_apply]
    change NumberField.InfinitePlace.embedding (NumberField.InfinitePlace.mk (Complex.ofRealHom.comp φ)) x = _
    rw [NumberField.InfinitePlace.embedding_mk_eq_of_isReal (by ext y; simp)]
    rfl
  have h_place_emb (v : RayCoset.RealPlaces k) : embToPlace (RayCoset.realEmbedding k v) = v := by
    apply Subtype.ext
    change NumberField.InfinitePlace.mk (Complex.ofRealHom.comp (NumberField.InfinitePlace.embedding_of_isReal v.2)) = v.1
    have hcomp : Complex.ofRealHom.comp (NumberField.InfinitePlace.embedding_of_isReal v.2) = v.1.embedding := by
      ext x
      exact NumberField.InfinitePlace.embedding_of_isReal_apply v.2 x
    rw [hcomp, NumberField.InfinitePlace.mk_embedding]
  obtain ⟨u, hu⟩ := New.exists_sign_eq_real (K := k) (fun φ ↦ ε (embToPlace φ))
  -- Write `u = x / d` with `x, d : 𝓞 k`, `d ≠ 0`; then `y = d * x = d^2 * u` has identical signs!
  obtain ⟨x, d, hd_ne, hxd⟩ := IsFractionRing.div_surjective (A := 𝓞 k) (u : k)
  let y : 𝓞 k := d * x
  have hd_k : ((d : 𝓞 k) : k) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 (nonZeroDivisors.ne_zero hd_ne)
  have hy_val : (y : k) = ((d : 𝓞 k) : k) * ((d : 𝓞 k) : k) * (u : k) := by
    change ((d * x : 𝓞 k) : k) = _
    rw [show ((d * x : 𝓞 k) : k) = (d : k) * (x : k) from rfl, ← hxd]
    field_simp [hd_k]
  have hy_sign (v : RayCoset.RealPlaces k) :
      0 < ((ε v : ℤ) : ℝ) * RayCoset.realEmbedding k v (y : k) := by
    rw [hy_val, map_mul, map_mul]
    have hsq : 0 < RayCoset.realEmbedding k v (d : k) * RayCoset.realEmbedding k v (d : k) :=
      mul_self_pos.2 ((map_ne_zero _).2 hd_k)
    have hu_v := hu (RayCoset.realEmbedding k v)
    rw [h_place_emb v] at hu_v
    nlinarith
  -- Now choose `t : ℕ` large so `1 + (t * m.absNorm) * y` has the same signs as `y`.
  have h_min : ∃ δ > (0 : ℝ), ∀ v : RayCoset.RealPlaces k,
      δ ≤ ((ε v : ℤ) : ℝ) * RayCoset.realEmbedding k v (y : k) := by
    by_cases hne : (Finset.univ : Finset (RayCoset.RealPlaces k)).Nonempty
    · obtain ⟨v₀, _, hv₀⟩ := Finset.exists_min_image Finset.univ
        (fun v : RayCoset.RealPlaces k ↦ ((ε v : ℤ) : ℝ) * RayCoset.realEmbedding k v (y : k)) hne
      exact ⟨_, hy_sign v₀, fun v ↦ hv₀ v (Finset.mem_univ v)⟩
    · exact ⟨1, zero_lt_one, fun v ↦ (hne ⟨v, Finset.mem_univ v⟩).elim⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := h_min
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / δ)
  let α : 𝓞 k := 1 + ((t + 1 : ℕ) : 𝓞 k) * (m.absNorm : 𝓞 k) * y
  have hα_sign (v : RayCoset.RealPlaces k) :
      0 < ((ε v : ℤ) : ℝ) * RayCoset.realEmbedding k v (α : k) := by
    have h_eval : RayCoset.realEmbedding k v (α : k) =
        1 + ((t + 1 : ℝ) * (m.absNorm : ℝ)) * RayCoset.realEmbedding k v (y : k) := by
      simp [α, map_add, map_mul, map_natCast, mul_assoc]
    rw [h_eval, mul_add, mul_one]
    have hε_ge : (-1 : ℝ) ≤ ((ε v : ℤ) : ℝ) := by
      rcases Int.units_eq_one_or (ε v) with h | h <;> simp [h]
    have hN1 : (1 : ℝ) ≤ (m.absNorm : ℝ) := by exact_mod_cast hN_pos
    have h1 : 1 < (t + 1 : ℝ) * δ := by
      have hdiv : 1 / δ < (t + 1 : ℝ) := by linarith
      exact (div_lt_iff₀ hδ_pos).1 hdiv
    have h2 : (t + 1 : ℝ) * δ ≤ ((t + 1 : ℝ) * (m.absNorm : ℝ)) *
        (((ε v : ℤ) : ℝ) * RayCoset.realEmbedding k v (y : k)) := by
      have ha : (t + 1 : ℝ) ≤ (t + 1 : ℝ) * (m.absNorm : ℝ) :=
        le_mul_of_one_le_right (by positivity) hN1
      exact mul_le_mul ha (hδ v) hδ_pos.le (by positivity)
    have h3 : ((ε v : ℤ) : ℝ) * (((t + 1 : ℝ) * (m.absNorm : ℝ)) *
        RayCoset.realEmbedding k v (y : k)) =
        ((t + 1 : ℝ) * (m.absNorm : ℝ)) * (((ε v : ℤ) : ℝ) * RayCoset.realEmbedding k v (y : k)) := by
      ring
    linarith
  have hα_ne : α ≠ 0 := by
    intro h0
    have hne : Nonempty (RayCoset.RealPlaces k) := by
      have hcard : 0 < Fintype.card (RayCoset.RealPlaces k) := by
        change 0 < NumberField.InfinitePlace.nrRealPlaces k
        rw [nrRealPlaces_eq_finrank_of_isTotallyReal k]
        exact Module.finrank_pos
      exact Fintype.card_pos_iff.1 hcard
    obtain ⟨v⟩ := hne
    have hv := hα_sign v
    simp [h0] at hv
  refine ⟨α, hα_ne, ?_, fun v ↦ ?_⟩
  · have hsub : α - 1 = (((t + 1 : ℕ) : 𝓞 k) * y) * (m.absNorm : 𝓞 k) := by
      dsimp [α]; ring
    rw [hsub]
    exact m.mul_mem_left _ hN_mem
  · have hpos := hα_sign v
    rcases Int.units_eq_one_or (ε v) with hε | hε
    · rw [hε] at hpos ⊢
      simp only [Units.val_one, Int.cast_one, one_mul] at hpos ⊢
      exact Real.sign_of_pos hpos
    · rw [hε] at hpos ⊢
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        neg_pos] at hpos ⊢
      exact Real.sign_of_neg hpos

omit [NumberField.IsTotallyReal k] in
/-- For `α, β : 𝓞 k` both congruent to `1` modulo `m` with identical signs at all real places,
`η (Ideal.span {α}) = η (Ideal.span {β})` and `η (Ideal.span {α}) ^ 2 = 1`. -/
private lemma rayChar_span_congr_one_eq_of_same_signs {m : Ideal (𝓞 k)}
    (η : RayClassCharacter k m) {α β : 𝓞 k} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hα1 : α - 1 ∈ m) (hβ1 : β - 1 ∈ m)
    (hsign : ∀ v : RayCoset.RealPlaces k,
      Real.sign (RayCoset.realEmbedding k v (α : k)) =
      Real.sign (RayCoset.realEmbedding k v (β : k))) :
    η (Ideal.span {α}) = η (Ideal.span {β}) ∧ η (Ideal.span {α}) * η (Ideal.span {β}) = 1 := by
  have hprod_pos : ∀ φ : k →+* ℝ, 0 < φ ((α * β : 𝓞 k) : k) := by
    intro φ
    let v : RayCoset.RealPlaces k :=
      ⟨NumberField.InfinitePlace.mk (Complex.ofRealHom.comp φ),
        ⟨Complex.ofRealHom.comp φ, by
          ext x; simp, rfl⟩⟩
    have hv : RayCoset.realEmbedding k v = φ := by
      ext x
      apply Complex.ofReal_injective
      change ((NumberField.InfinitePlace.embedding_of_isReal v.property) x : ℂ) = _
      rw [NumberField.InfinitePlace.embedding_of_isReal_apply]
      change NumberField.InfinitePlace.embedding (NumberField.InfinitePlace.mk (Complex.ofRealHom.comp φ)) x = _
      rw [NumberField.InfinitePlace.embedding_mk_eq_of_isReal (by ext y; simp)]
      rfl
    have hαv : φ (α : k) ≠ 0 := (map_ne_zero φ).2 (RingOfIntegers.coe_ne_zero_iff.2 hα)
    have hβv : φ (β : k) ≠ 0 := (map_ne_zero φ).2 (RingOfIntegers.coe_ne_zero_iff.2 hβ)
    have hs := hsign v
    rw [hv] at hs
    simp only [map_mul]
    rcases lt_or_gt_of_ne hαv with ha | ha
    · rw [Real.sign_of_neg ha] at hs
      have hb : φ (β : k) < 0 := by
        rcases lt_or_gt_of_ne hβv with hb | hb
        · exact hb
        · rw [Real.sign_of_pos hb] at hs; norm_num at hs
      exact mul_pos_of_neg_of_neg ha hb
    · rw [Real.sign_of_pos ha] at hs
      have hb : 0 < φ (β : k) := by
        rcases lt_or_gt_of_ne hβv with hb | hb
        · rw [Real.sign_of_neg hb] at hs; norm_num at hs
        · exact hb
      exact mul_pos ha hb
  have hprod1 : α * β - 1 ∈ m := by
    have heq : α * β - 1 = α * (β - 1) + (α - 1) := by ring
    rw [heq]
    exact m.add_mem (m.mul_mem_left α hβ1) hα1
  have hmul_one : η (Ideal.span {α}) * η (Ideal.span {β}) = 1 := by
    rw [← η.map_mul', Ideal.span_singleton_mul_span_singleton]
    exact η.map_span' (α * β) (mul_ne_zero hα hβ) hprod1 hprod_pos
  have hsq_one : η (Ideal.span {α}) * η (Ideal.span {α}) = 1 := by
    have hprod_pos' : ∀ φ : k →+* ℝ, 0 < φ ((α * α : 𝓞 k) : k) := fun φ ↦ by
      simp only [map_mul]
      exact mul_self_pos.2 ((map_ne_zero φ).2 (RingOfIntegers.coe_ne_zero_iff.2 hα))
    have hprod1' : α * α - 1 ∈ m := by
      have heq : α * α - 1 = α * (α - 1) + (α - 1) := by ring
      rw [heq]
      exact m.add_mem (m.mul_mem_left α hα1) hα1
    rw [← η.map_mul', Ideal.span_singleton_mul_span_singleton]
    exact η.map_span' (α * α) (mul_ne_zero hα hα) hprod1' hprod_pos'
  have hne : η (Ideal.span {α}) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hsq_one; exact zero_ne_one hsq_one
  exact ⟨mul_left_cancel₀ hne (hsq_one.trans hmul_one.symm), hmul_one⟩

/-- The real-place sign character subset `δ_η : Finset (RayCoset.RealPlaces k)` of a narrow
ray-class character `η : RayClassCharacter k m`: the real places `v` where flipping the sign at `v`
alone (on elements `≡ 1 mod m`) gives `-1`. -/
def realSignFinset {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (η : RayClassCharacter k m) :
    Finset (RayCoset.RealPlaces k) :=
  Finset.univ.filter fun v ↦
    η (Ideal.span {(exists_congr_one_with_signs hm (fun w ↦ if w = v then -1 else 1)).choose}) = -1

/-- On every nonzero `α : 𝓞 k` with `α - 1 ∈ m`, `η (Ideal.span {α}) = realSignProd k δ_η α`. -/
private theorem rayChar_span_congr_one_eq_realSignProd {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) {α : 𝓞 k} (hα : α ≠ 0) (hα1 : α - 1 ∈ m) :
    η (Ideal.span {α}) = realSignProd k (realSignFinset hm η) (α : k) := by
  let gen (v : RayCoset.RealPlaces k) : 𝓞 k :=
    (exists_congr_one_with_signs hm (fun w ↦ if w = v then -1 else 1)).choose
  have hgen_spec (v : RayCoset.RealPlaces k) :=
    (exists_congr_one_with_signs hm (fun w ↦ if w = v then -1 else 1)).choose_spec
  have hgen_sq (v : RayCoset.RealPlaces k) :
      η (Ideal.span {gen v}) = 1 ∨ η (Ideal.span {gen v}) = -1 := by
    have hsq := (rayChar_span_congr_one_eq_of_same_signs η (hgen_spec v).1 (hgen_spec v).1
      (hgen_spec v).2.1 (hgen_spec v).2.1 (fun _ ↦ rfl)).2
    have hfac : (η (Ideal.span {gen v}) - 1) * (η (Ideal.span {gen v}) + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.1 hfac with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  -- Let `S_neg` be the set of real places where `α` is negative.
  let S_neg : Finset (RayCoset.RealPlaces k) :=
    Finset.univ.filter fun v ↦ RayCoset.realEmbedding k v (α : k) < 0
  let β : 𝓞 k := ∏ v ∈ S_neg, gen v
  have hβ_ne : β ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ ↦ (hgen_spec v).1
  have hβ1 : β - 1 ∈ m := by
    have hmk : Ideal.Quotient.mk m β = 1 := by
      simp only [β, map_prod]
      refine Finset.prod_eq_one fun v _ ↦ (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (hgen_spec v).2.1
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).1 hmk
  have hβ_sign (w : RayCoset.RealPlaces k) :
      Real.sign (RayCoset.realEmbedding k w (α : k)) =
      Real.sign (RayCoset.realEmbedding k w (β : k)) := by
    have hβw : Real.sign (RayCoset.realEmbedding k w (β : k)) =
        ∏ v ∈ S_neg, Real.sign (RayCoset.realEmbedding k w (gen v : k)) := by
      have h_coe : ((β : 𝓞 k) : k) = ∏ v ∈ S_neg, ((gen v : 𝓞 k) : k) :=
        map_prod (algebraMap (𝓞 k) k) _ _
      rw [h_coe, map_prod]
      induction S_neg using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, real_sign_mul, ih]
    rw [hβw]
    have hterm (v : RayCoset.RealPlaces k) :
        Real.sign (RayCoset.realEmbedding k w (gen v : k)) = if w = v then -1 else 1 := by
      rw [(hgen_spec v).2.2 w]
      split_ifs <;> simp
    simp_rw [hterm]
    have hαw_ne : RayCoset.realEmbedding k w (α : k) ≠ 0 :=
      (map_ne_zero _).2 (RingOfIntegers.coe_ne_zero_iff.2 hα)
    by_cases hw : w ∈ S_neg
    · have hlt : RayCoset.realEmbedding k w (α : k) < 0 := (Finset.mem_filter.1 hw).2
      rw [Real.sign_of_neg hlt, ← Finset.mul_prod_erase _ _ hw, ite_eq_left rfl]
      have hrest : (∏ x ∈ S_neg.erase w, if w = x then (-1 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun x hx ↦ ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hx))
      rw [hrest, mul_one]
    · have hgt : 0 < RayCoset.realEmbedding k w (α : k) := by
        have hge : ¬ RayCoset.realEmbedding k w (α : k) < 0 := by
          simpa [S_neg] using hw
        exact lt_of_le_of_ne (not_lt.1 hge) hαw_ne.symm
      rw [Real.sign_of_pos hgt]
      symm
      exact Finset.prod_eq_one fun x hx ↦ ite_eq_right fun (hwx : w = x) ↦ hw (hwx ▸ hx)
  have hη_eq : η (Ideal.span {α}) = η (Ideal.span {β}) :=
    (rayChar_span_congr_one_eq_of_same_signs η hα hβ_ne hα1 hβ1 hβ_sign).1
  have hη_β : η (Ideal.span {β}) = ∏ v ∈ S_neg, η (Ideal.span {gen v}) := by
    have hspan : Ideal.span {β} = ∏ v ∈ S_neg, Ideal.span {gen v} := by
      dsimp [β]
      induction S_neg using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ← Ideal.span_singleton_mul_span_singleton, ih]
    rw [hspan]
    induction S_neg using Finset.induction_on with
    | empty => simpa using η.map_top'
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, η.map_mul', ih]
  rw [hη_eq, hη_β]
  -- Both sides equal `(-1) ^ (S_neg ∩ realSignFinset hm η).card`!
  have h_lhs : (∏ v ∈ S_neg, η (Ideal.span {gen v})) =
      ∏ v ∈ S_neg ∩ realSignFinset hm η, (-1 : ℂ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S_neg (fun v ↦ v ∈ realSignFinset hm η)]
    have h1 : (∏ v ∈ S_neg.filter (fun v ↦ v ∈ realSignFinset hm η), η (Ideal.span {gen v})) =
        ∏ v ∈ S_neg ∩ realSignFinset hm η, (-1 : ℂ) := by
      have hset : S_neg.filter (fun v ↦ v ∈ realSignFinset hm η) = S_neg ∩ realSignFinset hm η := by
        ext v; simp
      rw [hset]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      exact (Finset.mem_filter.1 (Finset.mem_inter.1 hv).2).2
    have h2 : (∏ v ∈ S_neg.filter (fun v ↦ v ∉ realSignFinset hm η), η (Ideal.span {gen v})) = 1 := by
      refine Finset.prod_eq_one fun v hv ↦ ?_
      have hnot : η (Ideal.span {gen v}) ≠ -1 := by
        have hmem := (Finset.mem_filter.1 hv).2
        simp only [realSignFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem
      exact (hgen_sq v).resolve_right hnot
    rw [h1, h2, mul_one]
  have h_rhs : realSignProd k (realSignFinset hm η) (α : k) =
      ∏ v ∈ S_neg ∩ realSignFinset hm η, (-1 : ℂ) := by
    unfold realSignProd
    rw [← Finset.prod_filter_mul_prod_filter_not (realSignFinset hm η) (fun v ↦ v ∈ S_neg)]
    have h1 : (∏ v ∈ (realSignFinset hm η).filter (fun v ↦ v ∈ S_neg),
          (Real.sign (RayCoset.realEmbedding k v (α : k)) : ℂ)) =
        ∏ v ∈ S_neg ∩ realSignFinset hm η, (-1 : ℂ) := by
      have hset : (realSignFinset hm η).filter (fun v ↦ v ∈ S_neg) = S_neg ∩ realSignFinset hm η := by
        ext v; simp [and_comm]
      rw [hset]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hlt : RayCoset.realEmbedding k v (α : k) < 0 :=
        (Finset.mem_filter.1 (Finset.mem_inter.1 hv).1).2
      rw [Real.sign_of_neg hlt]; simp
    have h2 : (∏ v ∈ (realSignFinset hm η).filter (fun v ↦ v ∉ S_neg),
          (Real.sign (RayCoset.realEmbedding k v (α : k)) : ℂ)) = 1 := by
      refine Finset.prod_eq_one fun v hv ↦ ?_
      have hαv_ne : RayCoset.realEmbedding k v (α : k) ≠ 0 :=
        (map_ne_zero _).2 (RingOfIntegers.coe_ne_zero_iff.2 hα)
      have hgt : 0 < RayCoset.realEmbedding k v (α : k) := by
        have hge : ¬ RayCoset.realEmbedding k v (α : k) < 0 := by
          simpa [S_neg] using (Finset.mem_filter.1 hv).2
        exact lt_of_le_of_ne (not_lt.1 hge) hαv_ne.symm
      rw [Real.sign_of_pos hgt]; simp
    rw [h1, h2, mul_one]
  rw [h_lhs, h_rhs]

/-- If `η` is invariant on all principal ideals `α ≡ 1 (mod m)` without sign restriction
(a wide ray-class character), then `realSignFinset hm η = ∅`. -/
private lemma realSignFinset_eq_empty_of_wide {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (η : RayClassCharacter k m)
    (hwide : ∀ α : 𝓞 k, α ≠ 0 → α - 1 ∈ m → η (Ideal.span {α}) = 1) :
    realSignFinset hm η = ∅ := by
  ext v
  simp only [realSignFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  have hspec := (exists_congr_one_with_signs hm (fun w ↦ if w = v then -1 else 1)).choose_spec
  rw [hwide _ hspec.1 hspec.2.1]
  norm_num


/-- Finite Euler deletion does not alter the real signature. The same
single-negative generator modulo the larger level tests both characters. -/
theorem realSignFinset_of_induced {m f : Ideal (𝓞 k)} (hm : m ≠ ⊥) (hf : f ≠ ⊥)
    (hd : f ∣ m) (η : RayClassCharacter k m) (η₀ : RayClassCharacter k f)
    (he : ∀ J : Ideal (𝓞 k), η J = if J = ⊥ ∨ J ⊔ m ≠ ⊤ then 0 else η₀ J) :
    realSignFinset hf η₀ = realSignFinset hm η := by
  classical
  ext v
  let σ (w : RayCoset.RealPlaces k) : ℤˣ := if w = v then -1 else 1
  let α := (exists_congr_one_with_signs hm σ).choose
  obtain ⟨hα,hmod,hs⟩ := (exists_congr_one_with_signs hm σ).choose_spec
  have hlow := rayChar_span_congr_one_eq_realSignProd hf η₀ hα ((Ideal.dvd_iff_le.mp hd) hmod)
  have heval (δ : Finset (RayCoset.RealPlaces k)) :
      realSignProd k δ (α : k) = if v ∈ δ then -1 else 1 := by
    unfold realSignProd
    have hsign (w : RayCoset.RealPlaces k) :
        (Real.sign (RayCoset.realEmbedding k w (α : k)) : ℂ) = if w = v then -1 else 1 := by
      rw [hs w]
      by_cases h : w=v <;> simp [σ,h]
    simp_rw [hsign]
    simp
  rw [heval] at hlow
  have hhigh := rayChar_span_congr_one_eq_realSignProd hm η hα hmod
  rw [heval] at hhigh
  have hz : η (Ideal.span {α}) ≠ 0 := by rw [hhigh]; split <;> norm_num
  have hind := he (Ideal.span {α})
  rw [ite_eq_right ((η.eq_zero_iff' _).not.mp hz)] at hind
  have eqsign := hhigh.symm.trans (hind.trans hlow)
  by_cases hl : v ∈ realSignFinset hf η₀ <;> by_cases hh : v ∈ realSignFinset hm η <;>
    simp [hl, hh] at eqsign ⊢ <;> norm_num at eqsign

/-- A totally odd real signature at a nonempty set of real places rules
out the principal ideal character, including at finite conductor one. -/
theorem not_isPrincipal_of_totallyOdd {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (ho : realSignFinset hm η = Finset.univ) : ¬ η.IsPrincipal := by
  intro hprincipal
  have hne : Nonempty (RayCoset.RealPlaces k) := Fintype.card_pos_iff.mp (by
    change 0 < NumberField.InfinitePlace.nrRealPlaces k
    rw [nrRealPlaces_eq_finrank_of_isTotallyReal k]
    exact Module.finrank_pos)
  let v := hne.some
  have hv : v ∈ realSignFinset hm η := ho ▸ Finset.mem_univ v
  obtain ⟨_,hneg⟩ := Finset.mem_filter.mp hv
  let J := Ideal.span {(exists_congr_one_with_signs hm (fun w ↦ if w = v then -1 else 1)).choose}
  change η J = -1 at hneg
  have hz : η J ≠ 0 := by rw [hneg]; norm_num
  obtain ⟨hJ,hcop⟩ := not_or.mp ((η.eq_zero_iff' J).not.mp hz)
  rw [hprincipal J hJ (not_ne_iff.mp hcop)] at hneg
  norm_num at hneg

/-- At unit finite level a totally odd character on an integral principal
ideal is the product of the signs of its real generators. -/
theorem span_unitLevel_of_totallyOdd (η : RayClassCharacter k 1)
    (ho : realSignFinset one_ne_zero η = Finset.univ) {a : 𝓞 k} (ha : a ≠ 0) :
    η (Ideal.span {a}) = ∏ v : RayCoset.RealPlaces k, (Real.sign (RayCoset.realEmbedding k v (a : k)) : ℂ) := by
  have h := rayChar_span_congr_one_eq_realSignProd one_ne_zero η ha (by simp [Ideal.one_eq_top])
  simpa only [ho,realSignProd] using h

omit [NumberField.IsTotallyReal k] in
/-- Every residue unit `u : (𝓞 k ⧸ m)ˣ` has a totally positive integral lift `α : 𝓞 k`. -/
private lemma exists_totPos_residueLift {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (u : (𝓞 k ⧸ m)ˣ) :
    ∃ α : 𝓞 k, α ≠ 0 ∧ (∀ φ : k →+* ℝ, 0 < φ (α : k)) ∧ Ideal.span {α} ⊔ m = ⊤ ∧
      (u : 𝓞 k ⧸ m) = Ideal.Quotient.mk m α := by
  have : Nontrivial (𝓞 k ⧸ m) := Ideal.Quotient.nontrivial_iff.2 hmt
  obtain ⟨α₀, _, _, hmk₀⟩ := residueUnit_exists_nonzero_lift hmt u
  obtain ⟨α, hα_pos, hα_sub⟩ := exists_totPos_congr_mod hm α₀
  have hmk : (u : 𝓞 k ⧸ m) = Ideal.Quotient.mk m α := by
    rw [hmk₀]
    exact (Ideal.Quotient.eq.2 (m.neg_mem hα_sub |> fun h ↦ by simpa using h))
  have hα_ne : α ≠ 0 := by
    intro h0
    have hu0 : (u : 𝓞 k ⧸ m) = 0 := by rw [hmk, h0, map_zero]
    exact u.isUnit.ne_zero hu0
  have hcop : Ideal.span {α} ⊔ m = ⊤ := by
    obtain ⟨δ, hδ⟩ := Ideal.Quotient.mk_surjective ((↑u⁻¹) : 𝓞 k ⧸ m)
    have hprod : Ideal.Quotient.mk m (α * δ) = 1 := by
      rw [map_mul, ← hmk, hδ, Units.mul_inv]
    have hmem : α * δ - 1 ∈ m := (Ideal.Quotient.mk_eq_one_iff_sub_mem _).1 hprod
    refine Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
    have h1 : α * δ ∈ Ideal.span {α} ⊔ m :=
      Ideal.mem_sup_left (Ideal.mul_mem_right δ _ (Ideal.subset_span rfl))
    have h2 : α * δ - (α * δ - 1) ∈ Ideal.span {α} ⊔ m :=
      (Ideal.span {α} ⊔ m).sub_mem h1 (Ideal.mem_sup_right hmem)
    simpa only [sub_sub_cancel] using h2
  exact ⟨α, hα_ne, hα_pos, hcop, hmk⟩

omit [NumberField.IsTotallyReal k] in
/-- Two totally positive integral lifts of the same residue class in `(𝓞 k ⧸ m)ˣ` have the same
`η`-value. -/
private lemma rayChar_span_eq_of_totPos_same_res {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : RayClassCharacter k m) {α β : 𝓞 k} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hα_pos : ∀ φ : k →+* ℝ, 0 < φ (α : k)) (hβ_pos : ∀ φ : k →+* ℝ, 0 < φ (β : k))
    (hαcop : Ideal.span {α} ⊔ m = ⊤)
    (hres : Ideal.Quotient.mk m α = Ideal.Quotient.mk m β) :
    η (Ideal.span {α}) = η (Ideal.span {β}) := by
  have hu_unit : IsUnit (Ideal.Quotient.mk m α) := by
    apply Ideal.span_singleton_eq_top.1
    have hx := congrArg (Ideal.map (Ideal.Quotient.mk m)) hαcop
    simpa only [Ideal.map_sup, Ideal.map_span, Ideal.map_quotient_self,
      Ideal.map_top, sup_bot_eq, Set.image_singleton] using hx
  obtain ⟨u, hu⟩ := hu_unit
  obtain ⟨γ, hγ_ne, hγ_pos, hγ_cop, hγ_mk⟩ := exists_totPos_residueLift hm hmt u⁻¹
  have hαγ_mk : Ideal.Quotient.mk m (α * γ) = 1 := by
    rw [map_mul, ← hu, ← hγ_mk, Units.mul_inv]
  have hβγ_mk : Ideal.Quotient.mk m (β * γ) = 1 := by
    rw [map_mul, ← hres, ← hu, ← hγ_mk, Units.mul_inv]
  have hαγ : η (Ideal.span {α * γ}) = 1 :=
    η.map_span' (α * γ) (mul_ne_zero hα hγ_ne)
      ((Ideal.Quotient.mk_eq_one_iff_sub_mem _).1 hαγ_mk)
      (fun φ ↦ by simp only [map_mul]; exact mul_pos (hα_pos φ) (hγ_pos φ))
  have hβγ : η (Ideal.span {β * γ}) = 1 :=
    η.map_span' (β * γ) (mul_ne_zero hβ hγ_ne)
      ((Ideal.Quotient.mk_eq_one_iff_sub_mem _).1 hβγ_mk)
      (fun φ ↦ by simp only [map_mul]; exact mul_pos (hβ_pos φ) (hγ_pos φ))
  rw [← Ideal.span_singleton_mul_span_singleton, η.map_mul'] at hαγ hβγ
  have hη_γ : η (Ideal.span {γ}) ≠ 0 := by
    rw [ne_eq, η.eq_zero_iff']
    simp [hγ_ne, hγ_cop]
  exact mul_right_cancel₀ hη_γ (hαγ.trans hβγ.symm)

/-- The pure finite-part residue character `χ_m : (𝓞 k ⧸ m)ˣ →* ℂˣ` of `η`, defined by evaluating
`η (Ideal.span {α})` on any totally positive lift `α` of `u`. -/
def realResidueChar {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : RayClassCharacter k m) : (𝓞 k ⧸ m)ˣ →* ℂˣ where
  toFun u := Units.mk0
    (η (Ideal.span {(exists_totPos_residueLift hm hmt u).choose})) (by
      have hspec := (exists_totPos_residueLift hm hmt u).choose_spec
      rw [ne_eq, η.eq_zero_iff']
      simp [hspec.1, hspec.2.2.1])
  map_one' := by
    apply Units.ext
    have hspec := (exists_totPos_residueLift hm hmt 1).choose_spec
    change η (Ideal.span {_}) = 1
    rw [rayChar_span_eq_of_totPos_same_res hm hmt η hspec.1 one_ne_zero hspec.2.1
      (fun φ ↦ by simp) hspec.2.2.1 (by simpa using hspec.2.2.2.symm)]
    simpa using η.map_top'
  map_mul' u v := by
    apply Units.ext
    have hu := (exists_totPos_residueLift hm hmt u).choose_spec
    have hv := (exists_totPos_residueLift hm hmt v).choose_spec
    have huv := (exists_totPos_residueLift hm hmt (u * v)).choose_spec
    set α := (exists_totPos_residueLift hm hmt u).choose
    set β := (exists_totPos_residueLift hm hmt v).choose
    set γ := (exists_totPos_residueLift hm hmt (u * v)).choose
    change η (Ideal.span {γ}) = η (Ideal.span {α}) * η (Ideal.span {β})
    rw [← η.map_mul', Ideal.span_singleton_mul_span_singleton]
    refine rayChar_span_eq_of_totPos_same_res hm hmt η huv.1 (mul_ne_zero hu.1 hv.1) huv.2.1
      (fun φ ↦ by simp only [map_mul]; exact mul_pos (hu.2.1 φ) (hv.2.1 φ))
      huv.2.2.1 ?_
    rw [map_mul, ← hu.2.2.2, ← hv.2.2.2, ← Units.val_mul, huv.2.2.2]

/-- Exact factorization `η (Ideal.span {α}) = realResidueChar hm hmt η u * realSignProd k δ_η α`
for every nonzero `α : 𝓞 k` coprime to `m` (not necessarily totally positive). -/
private theorem rayChar_span_eq_realResidueChar_mul_realSignProd {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (hmt : m ≠ ⊤) (η : RayClassCharacter k m)
    {α : 𝓞 k} (hα : α ≠ 0) (hcop : Ideal.span {α} ⊔ m = ⊤)
    (u : (𝓞 k ⧸ m)ˣ) (hu : (u : 𝓞 k ⧸ m) = Ideal.Quotient.mk m α) :
    η (Ideal.span {α}) =
      (realResidueChar hm hmt η u : ℂ) * realSignProd k (realSignFinset hm η) (α : k) := by
  -- Pick `γ ≡ 1 (mod m)` with the exact same signs as `α`.
  let ε : RayCoset.RealPlaces k → ℤˣ := fun v ↦
    if RayCoset.realEmbedding k v (α : k) < 0 then -1 else 1
  obtain ⟨γ, hγ_ne, hγ1, hγ_sign⟩ := exists_congr_one_with_signs hm ε
  have hαγ_pos : ∀ φ : k →+* ℝ, 0 < φ ((α * γ : 𝓞 k) : k) := by
    intro φ
    let v : RayCoset.RealPlaces k :=
      ⟨NumberField.InfinitePlace.mk (Complex.ofRealHom.comp φ),
        ⟨Complex.ofRealHom.comp φ, by
          ext x; simp, rfl⟩⟩
    have hv : RayCoset.realEmbedding k v = φ := by
      ext x
      apply Complex.ofReal_injective
      change ((NumberField.InfinitePlace.embedding_of_isReal v.property) x : ℂ) = _
      rw [NumberField.InfinitePlace.embedding_of_isReal_apply]
      change NumberField.InfinitePlace.embedding (NumberField.InfinitePlace.mk (Complex.ofRealHom.comp φ)) x = _
      rw [NumberField.InfinitePlace.embedding_mk_eq_of_isReal (by ext y; simp)]
      rfl
    have hαv_ne : φ (α : k) ≠ 0 := (map_ne_zero φ).2 (RingOfIntegers.coe_ne_zero_iff.2 hα)
    have hγv := hγ_sign v
    rw [hv] at hγv
    simp only [map_mul]
    rcases lt_or_gt_of_ne hαv_ne with ha | ha
    · have hεv : ε v = -1 := by simp [ε, hv, ha]
      rw [hεv] at hγv
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hγv
      have hγ_lt : φ (γ : k) < 0 := by
        by_contra hge
        have hγ_ne' : φ (γ : k) ≠ 0 := (map_ne_zero φ).2 (RingOfIntegers.coe_ne_zero_iff.2 hγ_ne)
        rw [Real.sign_of_pos (lt_of_le_of_ne (not_lt.1 hge) hγ_ne'.symm)] at hγv
        norm_num at hγv
      exact mul_pos_of_neg_of_neg ha hγ_lt
    · have hεv : ε v = 1 := by simp [ε, hv, not_lt.2 ha.le]
      rw [hεv] at hγv
      simp only [Units.val_one, Int.cast_one] at hγv
      have hγ_gt : 0 < φ (γ : k) := by
        by_contra hle
        have hγ_ne' : φ (γ : k) ≠ 0 := (map_ne_zero φ).2 (RingOfIntegers.coe_ne_zero_iff.2 hγ_ne)
        rw [Real.sign_of_neg (lt_of_le_of_ne (not_lt.1 hle) hγ_ne')] at hγv
        norm_num at hγv
      exact mul_pos ha hγ_gt
  have hαγ_mk : Ideal.Quotient.mk m (α * γ) = Ideal.Quotient.mk m α := by
    rw [map_mul, (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 hγ1, mul_one]
  have hspec := (exists_totPos_residueLift hm hmt u).choose_spec
  have hαγ_val : η (Ideal.span {α * γ}) = (realResidueChar hm hmt η u : ℂ) := by
    change η (Ideal.span {α * γ}) = η (Ideal.span {(exists_totPos_residueLift hm hmt u).choose})
    refine rayChar_span_eq_of_totPos_same_res hm hmt η (mul_ne_zero hα hγ_ne) hspec.1
      hαγ_pos hspec.2.1 ?_ (hαγ_mk.trans (hu.symm.trans hspec.2.2.2))
    rw [← Ideal.span_singleton_mul_span_singleton, Ideal.mul_sup_eq_of_coprime_left hcop]
    have hγ_mk : Ideal.Quotient.mk m γ = 1 := (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 hγ1
    refine Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
    have h1 : γ ∈ Ideal.span {γ} ⊔ m := Ideal.mem_sup_left (Ideal.subset_span (by simp))
    simpa using (Ideal.span {γ} ⊔ m).sub_mem h1 (Ideal.mem_sup_right hγ1)
  have hγ_val : η (Ideal.span {γ}) = realSignProd k (realSignFinset hm η) (α : k) := by
    rw [rayChar_span_congr_one_eq_realSignProd hm η hγ_ne hγ1]
    unfold realSignProd
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [hγ_sign v]
    have hαv_ne : RayCoset.realEmbedding k v (α : k) ≠ 0 :=
      (map_ne_zero _).2 (RingOfIntegers.coe_ne_zero_iff.2 hα)
    rcases lt_or_gt_of_ne hαv_ne with ha | ha
    · simp [ε, ha, Real.sign_of_neg ha]
    · simp [ε, not_lt.2 ha.le, Real.sign_of_pos ha]
  rw [← Ideal.span_singleton_mul_span_singleton, η.map_mul', hγ_val] at hαγ_val
  have hsq := realSignProd_mul_self (realSignFinset hm η) (RingOfIntegers.coe_ne_zero_iff.2 hα)
  calc η (Ideal.span {α})
    _ = (η (Ideal.span {α}) * realSignProd k (realSignFinset hm η) (α : k)) *
          realSignProd k (realSignFinset hm η) (α : k) := by rw [mul_assoc, hsq, mul_one]
    _ = (realResidueChar hm hmt η u : ℂ) * realSignProd k (realSignFinset hm η) (α : k) := by
          rw [hαγ_val]

/-- If `η` is primitive modulo `m ≠ ⊤`, then its pure finite-part residue character
`realResidueChar hm hmt η` is a primitive unit character of `𝓞 k ⧸ m`. -/
theorem isPrimitiveRingUnitChar_realResidueChar {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : RayClassCharacter k m) (hprim : η.IsPrimitive) :
    IsPrimitiveRingUnitChar ((Units.coeHom ℂ).comp (realResidueChar hm hmt η)) := by
  intro A hA
  let f : Ideal (𝓞 k) := Ideal.comap (Ideal.Quotient.mk m) A
  have hmf : m ≤ f := fun z hz ↦ by
    change Ideal.Quotient.mk m z ∈ A
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hz]
    exact A.zero_mem
  have hstrict : m < f := lt_of_le_of_ne hmf fun heq ↦ hA <| bot_unique fun z hz ↦ by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hw : w ∈ f := hz
    rw [← heq] at hw
    exact Ideal.Quotient.eq_zero_iff_mem.2 hw
  obtain ⟨α, hα_ne, hα_f, hα_pos, hα_cop, hη_ne⟩ := hprim f hstrict
  have hu_unit : IsUnit (Ideal.Quotient.mk m α) := by
    apply Ideal.span_singleton_eq_top.1
    have hx := congrArg (Ideal.map (Ideal.Quotient.mk m)) hα_cop
    simpa only [Ideal.map_sup, Ideal.map_span, Ideal.map_quotient_self,
      Ideal.map_top, sup_bot_eq, Set.image_singleton] using hx
  obtain ⟨u, hu⟩ := hu_unit
  refine ⟨u, ?_, ?_⟩
  · change (u : 𝓞 k ⧸ m) - 1 ∈ A
    rw [hu]
    simpa [f, map_sub, map_one] using hα_f
  · change (realResidueChar hm hmt η u : ℂ) ≠ 1
    have hfac := rayChar_span_eq_realResidueChar_mul_realSignProd hm hmt η hα_ne hα_cop u hu
    rw [realSignProd_eq_one_of_totPos _ hα_pos, mul_one] at hfac
    rwa [← hfac]

/-- On every integral representative, including nonunits, the signed
principal-ideal value is the zero extension of the finite residue character. -/
theorem signedRayValue_eq_finitePart {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : RayClassCharacter k m) (α : 𝓞 k) :
    η (Ideal.span {α}) * (∏ v ∈ realSignFinset hm η, (Real.sign (RayCoset.realEmbedding k v (α : k)) : ℂ)) =
      unitCharExtend ((Units.coeHom ℂ).comp (realResidueChar hm hmt η)) (Ideal.Quotient.mk m α) := by
  let δ := realSignFinset hm η
  let χ := (Units.coeHom ℂ).comp (realResidueChar hm hmt η)
  let _ : Nontrivial (𝓞 k ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hmt
  change η (Ideal.span {α}) * realSignProd k δ (α : k) = unitCharExtend χ (Ideal.Quotient.mk m α)
  by_cases hunit : IsUnit (Ideal.Quotient.mk m α)
  · obtain ⟨v, hv⟩ := hunit
    have hcop : Ideal.span {α} ⊔ m = ⊤ := by
      obtain ⟨δ₁, hδ₁⟩ := Ideal.Quotient.mk_surjective ((↑v⁻¹) : 𝓞 k ⧸ m)
      have hprod : Ideal.Quotient.mk m (α * δ₁) = 1 := by
        rw [map_mul, ← hv, hδ₁, Units.mul_inv]
      have hmem : α * δ₁ - 1 ∈ m := (Ideal.Quotient.mk_eq_one_iff_sub_mem _).1 hprod
      refine Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
      have h1 : α * δ₁ ∈ Ideal.span {α} ⊔ m :=
        Ideal.mem_sup_left (Ideal.mul_mem_right δ₁ _ (Ideal.subset_span rfl))
      have h2 : α * δ₁ - (α * δ₁ - 1) ∈ Ideal.span {α} ⊔ m :=
        (Ideal.span {α} ⊔ m).sub_mem h1 (Ideal.mem_sup_right hmem)
      simpa only [sub_sub_cancel] using h2
    have hα_ne : α ≠ 0 := by
      intro h0
      have : (v : 𝓞 k ⧸ m) = 0 := by rw [hv, h0, map_zero]
      exact v.isUnit.ne_zero this
    rw [← hv, unitCharExtend_coe,
      rayChar_span_eq_realResidueChar_mul_realSignProd hm hmt η hα_ne hcop v hv,
      mul_assoc, realSignProd_mul_self δ (RingOfIntegers.coe_ne_zero_iff.2 hα_ne), mul_one]
    rfl
  · rw [unitCharExtend_nonunit χ hunit]
    have hncop : Ideal.span {α} ⊔ m ≠ ⊤ := by
      intro htop
      apply hunit
      apply Ideal.span_singleton_eq_top.1
      have hx := congrArg (Ideal.map (Ideal.Quotient.mk m)) htop
      simpa only [Ideal.map_sup, Ideal.map_span, Ideal.map_quotient_self,
        Ideal.map_top, sup_bot_eq, Set.image_singleton] using hx
    rw [(η.eq_zero_iff' _).2 (Or.inr hncop), zero_mul]

end RealSignAndResidue

/-! ### Section 3: Real-parity weighted ideal blocks, class invariance, continuity, and Mellin calibration -/

section RealWeightedBlock

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- For a totally real field `k`, `gδ k δ (Q k q (c • traceEmbedding k x))` equals
`(∏ v ∈ δ, (c * q v * v x)) * mixedGaussian k x (fun v ↦ c * q v)`. -/
private lemma gδ_Q_smul_traceEmbedding (δ : Finset (RayCoset.RealPlaces k))
    (c : ℝ) (hc : c ≠ 0) (q : NumberField.InfinitePlace k → ℝ) (hq : ∀ v, q v ≠ 0) (x : k) :
    RayParity.gδ k δ (RayParity.Q k q (c • Theta.traceEmbedding k x)) =
      (∏ v ∈ δ, ((c * q v.1 * RayCoset.realEmbedding k v x : ℝ) : ℂ)) *
        Theta.mixedGaussian k x (fun v ↦ c * q v) := by
  have hQ_eq : RayParity.Q k q (c • Theta.traceEmbedding k x) =
      Theta.traceRadialScale k (fun v ↦ c * q v) (fun v ↦ mul_ne_zero hc (hq v))
        (Theta.traceEmbedding k x) := by
    rw [← RayParity.Q_eq_traceRadialScale]
    apply (Theta.traceToMixed k).injective
    simp only [RayParity.Q, ContinuousLinearEquiv.apply_symm_apply, map_smul]
    apply Prod.ext
    · funext v
      simp only [Prod.fst_mul, Prod.smul_fst, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
        NumberField.mixedEmbedding.mixedSpaceOfRealSpace, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
      ring
    · funext v
      exact (isEmpty_complexPlaces_of_isTotallyReal k).false v |>.elim
  have hlin : (∏ v ∈ δ,
        (Theta.traceRealCoordinateCLM k v (RayParity.Q k q (c • Theta.traceEmbedding k x)) : ℂ)) =
      ∏ v ∈ δ, ((c * q v.1 * RayCoset.realEmbedding k v x : ℝ) : ℂ) := by
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    congr 1
    rw [RayParity.traceRealCoordinateCLM_eq_traceToMixed, RayParity.Q,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [map_smul, Prod.fst_mul, Prod.smul_fst, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    have hv : (Theta.traceToMixed k (Theta.traceEmbedding k x)).1 v =
        RayCoset.realEmbedding k v x := by
      rw [← RayParity.traceRealCoordinateCLM_eq_traceToMixed,
        RayParity.traceRealCoordinateCLM_traceEmbedding]
    rw [hv]
    change q v.1 * (c * RayCoset.realEmbedding k v x) = c * q v.1 * RayCoset.realEmbedding k v x
    ring
  have hgau : Theta.latticeGaussian Real.pi (RayParity.Q k q (c • Theta.traceEmbedding k x)) =
      Theta.mixedGaussian k x (fun v ↦ c * q v) := by
    rw [hQ_eq, Theta.mixedGaussian_eq_latticeGaussian k x _ (fun v ↦ mul_ne_zero hc (hq v))]
  rw [RayParity.gδ, hlin, hgau]

private lemma realSignProd_mul_gδ_scale (δ : Finset (RayCoset.RealPlaces k))
    {a : kˣ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {q₁ q₂ : NumberField.InfinitePlace k → ℝ} (hq₁ : ∀ v, 0 < q₁ v) (hq₂ : ∀ v, 0 < q₂ v)
    (hmatch : ∀ v : NumberField.InfinitePlace k, c₁ * q₁ v = c₂ * q₂ v * v (a : k))
    (x : k) :
    realSignProd k δ ((a : k) * x) *
      RayParity.gδ k δ (RayParity.Q k q₂ (c₂ • Theta.traceEmbedding k ((a : k) * x))) =
    realSignProd k δ x *
      RayParity.gδ k δ (RayParity.Q k q₁ (c₁ • Theta.traceEmbedding k x)) := by
  rw [gδ_Q_smul_traceEmbedding δ c₂ hc₂.ne' q₂ (fun v ↦ (hq₂ v).ne'),
    gδ_Q_smul_traceEmbedding δ c₁ hc₁.ne' q₁ (fun v ↦ (hq₁ v).ne')]
  -- First compare the `mixedGaussian` factors.
  have hgauss : Theta.mixedGaussian k ((a : k) * x) (fun v ↦ c₂ * q₂ v) =
      Theta.mixedGaussian k x (fun v ↦ c₁ * q₁ v) := by
    unfold Theta.mixedGaussian
    congr 1
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only
    rw [map_mul]
    have hm : c₁ * q₁ v = c₂ * q₂ v * v (a : k) := hmatch v
    calc (v.mult : ℝ) * (c₂ * q₂ v) ^ 2 * (v (a : k) * v x) ^ 2
      _ = (v.mult : ℝ) * (c₂ * q₂ v * v (a : k)) ^ 2 * v x ^ 2 := by ring
      _ = (v.mult : ℝ) * (c₁ * q₁ v) ^ 2 * v x ^ 2 := by rw [← hm]
  -- Next compare the signed linear factors on `δ`.
  have hlin : realSignProd k δ ((a : k) * x) *
      (∏ v ∈ δ, ((c₂ * q₂ v.1 * RayCoset.realEmbedding k v ((a : k) * x) : ℝ) : ℂ)) =
      realSignProd k δ x *
      (∏ v ∈ δ, ((c₁ * q₁ v.1 * RayCoset.realEmbedding k v x : ℝ) : ℂ)) := by
    rw [realSignProd_mul, mul_assoc]
    have hprod : realSignProd k δ (a : k) *
        (∏ v ∈ δ, ((c₂ * q₂ v.1 * RayCoset.realEmbedding k v ((a : k) * x) : ℝ) : ℂ)) =
        ∏ v ∈ δ, ((c₁ * q₁ v.1 * RayCoset.realEmbedding k v x : ℝ) : ℂ) := by
      unfold realSignProd
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [← Complex.ofReal_mul]
      congr 1
      have hva : v.1 (a : k) = |RayCoset.realEmbedding k v (a : k)| := by
        rw [← NumberField.InfinitePlace.mk_embedding v.1, NumberField.InfinitePlace.apply,
          ← NumberField.InfinitePlace.embedding_of_isReal_apply v.2]
        exact Complex.norm_real _
      have hsign_abs : Real.sign (RayCoset.realEmbedding k v (a : k)) *
          RayCoset.realEmbedding k v (a : k) = |RayCoset.realEmbedding k v (a : k)| := by
        rcases lt_trichotomy (RayCoset.realEmbedding k v (a : k)) 0 with h | h | h
        · rw [Real.sign_of_neg h, abs_of_neg h]; ring
        · simp [h]
        · rw [Real.sign_of_pos h, abs_of_pos h]; ring
      rw [map_mul]
      calc Real.sign (RayCoset.realEmbedding k v (a : k)) *
            (c₂ * q₂ v.1 * (RayCoset.realEmbedding k v (a : k) * RayCoset.realEmbedding k v x))
        _ = (c₂ * q₂ v.1 * (Real.sign (RayCoset.realEmbedding k v (a : k)) *
              RayCoset.realEmbedding k v (a : k))) * RayCoset.realEmbedding k v x := by ring
        _ = (c₂ * q₂ v.1 * v.1 (a : k)) * RayCoset.realEmbedding k v x := by rw [hsign_abs, hva]
        _ = c₁ * q₁ v.1 * RayCoset.realEmbedding k v x := by rw [← hmatch v.1]
    calc realSignProd k δ (a : k) * (realSignProd k δ x *
          (∏ v ∈ δ, ((c₂ * q₂ v.1 * RayCoset.realEmbedding k v ((a : k) * x) : ℝ) : ℂ)))
      _ = realSignProd k δ x * (realSignProd k δ (a : k) *
          (∏ v ∈ δ, ((c₂ * q₂ v.1 * RayCoset.realEmbedding k v ((a : k) * x) : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hprod]
  rw [hgauss, ← mul_assoc, ← mul_assoc, hlin]

/-- Real-parity weighted lattice sum over a fractional ideal `I`. -/
private def realWeightedIntegrand {m : Ideal (𝓞 k)} (η : RayClassCharacter k m)
    (δ : Finset (RayCoset.RealPlaces k)) (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ)
    (u : ℝ) (h : RayCoset.logHyperplane k) : ℂ :=
  ∑' x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)},
    η (Theta.integralElementIdeal I x) * realSignProd k δ x.val *
      RayParity.gδ k δ (RayParity.Q k (RayTheta.q k u h)
        ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
          (-1 / (Module.finrank ℚ k : ℝ)) • Theta.traceEmbedding k x.val))

/-- Real-parity weighted ideal block averaged over the ray-unit fundamental domain. -/
private def realWeightedBlock {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (η : RayClassCharacter k m)
    (δ : Finset (RayCoset.RealPlaces k)) (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ) (u : ℝ) : ℂ :=
  if 0 < u then
    (((RayCoset.U k m).index * RayCoset.rayUnitTorsionCard k m : ℕ) : ℂ)⁻¹ *
      ∫ h in RayCoset.rayUnitHalfOpenDomain k m hm,
        realWeightedIntegrand η δ I u h ∂Theta.normalizedLogHaar k
  else 0

/-- Real-parity character theta sum across all ordinary ideal classes of `k`. -/
private def realThetaSum {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (η : RayClassCharacter k m)
    (δ : Finset (RayCoset.RealPlaces k)) (u : ℝ) : ℂ :=
  let _ : Fintype (ClassGroup (𝓞 k)) := Fintype.ofFinite _
  ∑ C : ClassGroup (𝓞 k),
    realWeightedBlock hm η δ
      (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k m hm C)) u

omit [NumberField.IsTotallyReal k] in
/-- `RayParity.gδ k δ` is real-valued for every totally real field `k` and every `δ`. -/
private lemma conj_gδ_of_isTotallyReal (δ : Finset (RayCoset.RealPlaces k))
    (x : NumberField.mixedEmbedding.euclidean.mixedSpace k) :
    (starRingEnd ℂ) (RayParity.gδ k δ x) = RayParity.gδ k δ x := by
  unfold RayParity.gδ Theta.latticeGaussian
  rw [map_mul, map_prod]
  have h1 : (∏ v ∈ δ, (starRingEnd ℂ) ((Theta.traceRealCoordinateCLM k v x : ℝ) : ℂ)) =
      ∏ v ∈ δ, ((Theta.traceRealCoordinateCLM k v x : ℝ) : ℂ) :=
    Finset.prod_congr rfl fun _ _ ↦ Complex.conj_ofReal _
  have h2 : (starRingEnd ℂ) (Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) =
      Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    rw [← Complex.exp_conj]
    simp [map_mul, Complex.conj_ofReal]
  rw [h1, h2]

omit [NumberField.IsTotallyReal k] in
private lemma realWeightedIntegrand_conj {m : Ideal (𝓞 k)} (η : RayClassCharacter k m)
    (δ : Finset (RayCoset.RealPlaces k)) (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ)
    (u : ℝ) (h : RayCoset.logHyperplane k) :
    (starRingEnd ℂ) (realWeightedIntegrand η δ I u h) =
      realWeightedIntegrand (conjugateRayCharacter η) δ I u h := by
  unfold realWeightedIntegrand
  rw [Complex.conj_tsum]
  refine tsum_congr fun x ↦ ?_
  rw [map_mul, map_mul, realSignProd_conj, conj_gδ_of_isTotallyReal]
  rfl

omit [NumberField.IsTotallyReal k] in
private lemma realWeightedBlock_conj {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (η : RayClassCharacter k m)
    (δ : Finset (RayCoset.RealPlaces k)) (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ) (u : ℝ) :
    (starRingEnd ℂ) (realWeightedBlock hm η δ I u) =
      realWeightedBlock hm (conjugateRayCharacter η) δ I u := by
  unfold realWeightedBlock
  split_ifs with hu
  · rw [map_mul, map_inv₀, map_natCast, ← integral_conj]
    exact congrArg (_ * ·)
      (integral_congr_ae (Filter.Eventually.of_forall fun h ↦ realWeightedIntegrand_conj η δ I u h))
  · exact map_zero _

omit [NumberField.IsTotallyReal k] in
private lemma realThetaSum_conj {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (η : RayClassCharacter k m)
    (δ : Finset (RayCoset.RealPlaces k)) (u : ℝ) :
    (starRingEnd ℂ) (realThetaSum hm η δ u) =
      realThetaSum hm (conjugateRayCharacter η) δ u := by
  unfold realThetaSum
  rw [map_sum]
  exact Finset.sum_congr rfl fun C _ ↦ realWeightedBlock_conj hm η δ _ u

omit [NumberField.IsTotallyReal k] in
private lemma fractionalIdeal_absNorm_pos (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ) :
    0 < (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) := by
  exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm fun h ↦ Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.1 h))

omit [NumberField.IsTotallyReal k] in
private lemma exists_logShift_principal (I J : (FractionalIdeal (𝓞 k)⁰ k)ˣ) (a : kˣ)
    (hJ : (J : FractionalIdeal (𝓞 k)⁰ k) =
      FractionalIdeal.spanSingleton (𝓞 k)⁰ (a : k) * (I : FractionalIdeal (𝓞 k)⁰ k)) :
    ∃ d : RayCoset.logHyperplane k, ∀ (u : ℝ) (h : RayCoset.logHyperplane k)
      (v : NumberField.InfinitePlace k),
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
          (-1 / (Module.finrank ℚ k : ℝ)) * RayTheta.q k u (h + d) v =
        (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
          (-1 / (Module.finrank ℚ k : ℝ)) * RayTheta.q k u h v * v (a : k) := by
  let N : ℝ := (|(Algebra.norm ℚ) (a : k)| : ℚ)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast abs_pos.2 (Algebra.norm_ne_zero_iff.2 (Units.ne_zero a))
  have ha : ∀ v : NumberField.InfinitePlace k, 0 < v (a : k) :=
    fun v ↦ NumberField.InfinitePlace.pos_iff.2 (Units.ne_zero a)
  have hlog : ∑ v : NumberField.InfinitePlace k, (v.mult : ℝ) * Real.log (v (a : k)) =
      Real.log N := by
    have h := congrArg Real.log (NumberField.InfinitePlace.prod_eq_abs_norm (a : k))
    simpa only [Real.log_prod (fun v _ ↦ pow_ne_zero _ (ha v).ne'), Real.log_pow, N] using h
  have hn : (Module.finrank ℚ k : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := k)).ne'
  have hmult_sum : ∑ v : NumberField.InfinitePlace k, (v.mult : ℝ) = (Module.finrank ℚ k : ℝ) := by
    exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := k)
  let d : RayCoset.logHyperplane k := ⟨fun v ↦ Real.log (v (a : k)) - Real.log N / (Module.finrank ℚ k : ℝ), by
    rw [RayCoset.logHyperplane, LinearMap.mem_ker, RayCoset.weightedLogSum]
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlog, hmult_sum]
    field_simp [hn]
    ring⟩
  have hNJ : (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 k)⁰ k) : ℝ) =
      N * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) := by
    have h1 : FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 k)⁰ k) =
        |(Algebra.norm ℚ) (a : k)| * FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) := by
      rw [hJ, map_mul, FractionalIdeal.absNorm_span_singleton]
    dsimp [N]
    rw [h1, Rat.cast_mul]
  refine ⟨d, fun u h v ↦ ?_⟩
  rw [hNJ, Real.mul_rpow hN.le (fractionalIdeal_absNorm_pos I).le]
  have hq_add : RayTheta.q k u (h + d) v =
      RayTheta.q k u h v * v (a : k) * N ^ (-1 / (Module.finrank ℚ k : ℝ)) := by
    simp only [RayTheta.q, Submodule.coe_add, Pi.add_apply, d, Real.exp_add, Real.exp_sub,
      Real.exp_log (ha v)]
    have hNpow : N ^ (-1 / (Module.finrank ℚ k : ℝ)) =
        (Real.exp (Real.log N / (Module.finrank ℚ k : ℝ)))⁻¹ := by
      rw [Real.rpow_def_of_pos hN, ← Real.exp_neg]
      congr 1; ring
    rw [hNpow, div_eq_mul_inv]
    ring
  rw [hq_add]
  ring

private lemma realWeightedIntegrand_principal_shift {m : Ideal (𝓞 k)}
    (η : RayClassCharacter k m) (δ : Finset (RayCoset.RealPlaces k))
    (I J : (FractionalIdeal (𝓞 k)⁰ k)ˣ) (a : kˣ)
    (hJ : (J : FractionalIdeal (𝓞 k)⁰ k) =
      FractionalIdeal.spanSingleton (𝓞 k)⁰ (a : k) * (I : FractionalIdeal (𝓞 k)⁰ k))
    (u : ℝ) (hu : 0 < u) :
    ∃ d : RayCoset.logHyperplane k, ∀ h : RayCoset.logHyperplane k,
      realWeightedIntegrand η δ J u h = realWeightedIntegrand η δ I u (h + d) := by
  obtain ⟨d, hd⟩ := exists_logShift_principal I J a hJ
  refine ⟨d, fun h ↦ ?_⟩
  unfold realWeightedIntegrand
  let e := Theta.idealMulEquiv I J a hJ
  rw [← e.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have hcoeff : Theta.integralElementIdeal J (e x) = Theta.integralElementIdeal I x := by
    apply FractionalIdeal.coeIdeal_injective (K := k)
    change (Theta.integralElementIdeal J (e x) : FractionalIdeal (𝓞 k)⁰ k) =
      (Theta.integralElementIdeal I x : FractionalIdeal (𝓞 k)⁰ k)
    rw [Theta.integralElementIdeal_coe, Theta.integralElementIdeal_coe]
    change FractionalIdeal.spanSingleton (𝓞 k)⁰ ((a : k) * x.val) * (J : FractionalIdeal (𝓞 k)⁰ k)⁻¹ = _
    rw [map_mul (FractionalIdeal.spanSingleton (𝓞 k)⁰), hJ, mul_inv_rev]
    have hspan_ne : FractionalIdeal.spanSingleton (𝓞 k)⁰ (a : k) ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.2 (Units.ne_zero a)
    calc FractionalIdeal.spanSingleton (𝓞 k)⁰ (a : k) * FractionalIdeal.spanSingleton (𝓞 k)⁰ x.val *
          ((I : FractionalIdeal (𝓞 k)⁰ k)⁻¹ * (FractionalIdeal.spanSingleton (𝓞 k)⁰ (a : k))⁻¹)
      _ = (FractionalIdeal.spanSingleton (𝓞 k)⁰ (a : k) *
            (FractionalIdeal.spanSingleton (𝓞 k)⁰ (a : k))⁻¹) *
            (FractionalIdeal.spanSingleton (𝓞 k)⁰ x.val * (I : FractionalIdeal (𝓞 k)⁰ k)⁻¹) := by
          ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ hspan_ne, one_mul]
  have hex : (e x).val = (a : k) * x.val := rfl
  rw [hcoeff, hex, mul_assoc, mul_assoc]
  rw [realSignProd_mul_gδ_scale δ
    (q₁ := RayTheta.q k u (h + d)) (q₂ := RayTheta.q k u h)
    (Real.rpow_pos_of_pos (fractionalIdeal_absNorm_pos I) _)
    (Real.rpow_pos_of_pos (fractionalIdeal_absNorm_pos J) _)
    (fun v ↦ mul_pos (Real.rpow_pos_of_pos hu _) (Real.exp_pos _))
    (fun v ↦ mul_pos (Real.rpow_pos_of_pos hu _) (Real.exp_pos _))
    (hd u h) x.val]

private lemma realWeightedIntegrand_periodic {m : Ideal (𝓞 k)}
    (η : RayClassCharacter k m) (δ : Finset (RayCoset.RealPlaces k))
    (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ) (u : ℝ) (hu : 0 < u)
    (γ : RayCoset.rayUnitLogLattice k m) (h : RayCoset.logHyperplane k) :
    realWeightedIntegrand η δ I u (h + (γ : RayCoset.logHyperplane k)) =
      realWeightedIntegrand η δ I u h := by
  obtain ⟨e, he⟩ := γ.property
  let ε : (𝓞 k)ˣ := e.toMul.val
  let a : kˣ := Units.map (algebraMap (𝓞 k) k) ε
  have hI : (I : FractionalIdeal (𝓞 k)⁰ k) =
      FractionalIdeal.spanSingleton (𝓞 k)⁰ (a : k) * (I : FractionalIdeal (𝓞 k)⁰ k) := by
    have h1 : FractionalIdeal.spanSingleton (𝓞 k)⁰ (a : k) = 1 := by
      rw [← map_one (FractionalIdeal.spanSingleton (𝓞 k)⁰)]
      refine FractionalIdeal.spanSingleton_eq_spanSingleton.2 ⟨ε⁻¹, ?_⟩
      change algebraMap (𝓞 k) k (↑ε⁻¹ : 𝓞 k) * algebraMap (𝓞 k) k (ε : 𝓞 k) = 1
      rw [← map_mul, Units.inv_mul, map_one]
    rw [h1, one_mul]
  have hmatch (v : NumberField.InfinitePlace k) :
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
          (-1 / (Module.finrank ℚ k : ℝ)) * RayTheta.q k u (h + (γ : RayCoset.logHyperplane k)) v =
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
          (-1 / (Module.finrank ℚ k : ℝ)) * RayTheta.q k u h v * v (a : k) := by
    have hq : RayTheta.q k u (h + (γ : RayCoset.logHyperplane k)) v =
        RayTheta.q k u h v * v (a : k) := by
      simp only [RayTheta.q, Submodule.coe_add, Pi.add_apply, ← he, Real.exp_add]
      change u ^ (Module.finrank ℚ k : ℝ)⁻¹ *
        (Real.exp (h.val v) * Real.exp (Real.log (v (algebraMap (𝓞 k) k (ε : 𝓞 k))))) = _
      rw [Real.exp_log (NumberField.Units.pos_at_place ε v)]
      change u ^ (Module.finrank ℚ k : ℝ)⁻¹ * (Real.exp (h.val v) * v (a : k)) = _
      ring
    rw [hq]; ring
  unfold realWeightedIntegrand
  let eqv := Theta.idealMulEquiv I I a hI
  symm
  rw [← eqv.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have hcoeff : Theta.integralElementIdeal I (eqv x) = Theta.integralElementIdeal I x := by
    apply FractionalIdeal.coeIdeal_injective (K := k)
    change (Theta.integralElementIdeal I (eqv x) : FractionalIdeal (𝓞 k)⁰ k) =
      (Theta.integralElementIdeal I x : FractionalIdeal (𝓞 k)⁰ k)
    rw [Theta.integralElementIdeal_coe, Theta.integralElementIdeal_coe]
    change FractionalIdeal.spanSingleton (𝓞 k)⁰ ((a : k) * x.val) * (I : FractionalIdeal (𝓞 k)⁰ k)⁻¹ = _
    have h1 : FractionalIdeal.spanSingleton (𝓞 k)⁰ (a : k) = 1 := by
      rw [← map_one (FractionalIdeal.spanSingleton (𝓞 k)⁰)]
      refine FractionalIdeal.spanSingleton_eq_spanSingleton.2 ⟨ε⁻¹, ?_⟩
      change algebraMap (𝓞 k) k (↑ε⁻¹ : 𝓞 k) * algebraMap (𝓞 k) k (ε : 𝓞 k) = 1
      rw [← map_mul, Units.inv_mul, map_one]
    rw [map_mul (FractionalIdeal.spanSingleton (𝓞 k)⁰), h1, one_mul]
  have hex : (eqv x).val = (a : k) * x.val := rfl
  rw [hcoeff, hex, mul_assoc, mul_assoc]
  rw [realSignProd_mul_gδ_scale δ
    (q₁ := RayTheta.q k u (h + (γ : RayCoset.logHyperplane k))) (q₂ := RayTheta.q k u h)
    (Real.rpow_pos_of_pos (fractionalIdeal_absNorm_pos I) _)
    (Real.rpow_pos_of_pos (fractionalIdeal_absNorm_pos I) _)
    (fun v ↦ mul_pos (Real.rpow_pos_of_pos hu _) (Real.exp_pos _))
    (fun v ↦ mul_pos (Real.rpow_pos_of_pos hu _) (Real.exp_pos _))
    hmatch x.val]

omit [NumberField.IsTotallyReal k] in
private lemma periodic_logHaar_translation {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (f : RayCoset.logHyperplane k → ℂ)
    (hperiodic : ∀ (γ : RayCoset.rayUnitLogLattice k m) (h : RayCoset.logHyperplane k),
      f (h + (γ : RayCoset.logHyperplane k)) = f h)
    (v : RayCoset.logHyperplane k) :
    (∫ h in RayCoset.rayUnitHalfOpenDomain k m hm, f (h + v) ∂Theta.normalizedLogHaar k) =
      ∫ h in RayCoset.rayUnitHalfOpenDomain k m hm, f h ∂Theta.normalizedLogHaar k := by
  have := RayCoset.isZLattice_rayUnitLogLattice k m hm
  let L := RayCoset.rayUnitLogLattice k m
  let D := RayCoset.rayUnitHalfOpenDomain k m hm
  let μ := Theta.normalizedLogHaar k
  have hD : IsAddFundamentalDomain L D μ :=
    RayCoset.isAddFundamentalDomain_rayUnitHalfOpenDomain k m hm
  have : VAddInvariantMeasure L (RayCoset.logHyperplane k) μ := ⟨fun g s hs ↦
    (measurePreserving_add_left μ (g : RayCoset.logHyperplane k)).measure_preimage
      hs.nullMeasurableSet⟩
  have hp : ∀ (g : L) h, f (g +ᵥ h) = f h := fun g h ↦ by
    change f ((g : RayCoset.logHyperplane k) + h) = f h
    rw [add_comm]
    exact hperiodic g h
  let e : RayCoset.logHyperplane k ≃ᵐ RayCoset.logHyperplane k := MeasurableEquiv.addRight v
  have he : MeasurePreserving e μ μ :=
    ⟨e.measurable, by simpa [e] using map_add_right_eq_self μ v⟩
  have hT : IsAddFundamentalDomain L (e '' D) μ :=
    hD.image_of_equiv e.toEquiv (measurePreserving_add_right μ (-v)).quasiMeasurePreserving
      (Equiv.refl L) fun g h ↦ add_assoc _ _ _
  calc (∫ h in D, f (h + v) ∂μ)
    _ = ∫ h in e '' D, f h ∂μ := (he.setIntegral_image_emb e.measurableEmbedding f D).symm
    _ = ∫ h in D, f h ∂μ := hT.setIntegral_eq hD hp

omit [NumberField.IsTotallyReal k] in
private lemma periodic_logHaar_neg {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (f : RayCoset.logHyperplane k → ℂ)
    (hperiodic : ∀ (γ : RayCoset.rayUnitLogLattice k m) (h : RayCoset.logHyperplane k),
      f (h + (γ : RayCoset.logHyperplane k)) = f h) :
    (∫ h in RayCoset.rayUnitHalfOpenDomain k m hm, f (-h) ∂Theta.normalizedLogHaar k) =
      ∫ h in RayCoset.rayUnitHalfOpenDomain k m hm, f h ∂Theta.normalizedLogHaar k := by
  have := RayCoset.isZLattice_rayUnitLogLattice k m hm
  let L := RayCoset.rayUnitLogLattice k m
  let D := RayCoset.rayUnitHalfOpenDomain k m hm
  let μ := Theta.normalizedLogHaar k
  have hD : IsAddFundamentalDomain L D μ :=
    RayCoset.isAddFundamentalDomain_rayUnitHalfOpenDomain k m hm
  have : VAddInvariantMeasure L (RayCoset.logHyperplane k) μ := ⟨fun g s hs ↦
    (measurePreserving_add_left μ (g : RayCoset.logHyperplane k)).measure_preimage
      hs.nullMeasurableSet⟩
  have hp : ∀ (g : L) h, f (g +ᵥ h) = f h := fun g h ↦ by
    change f ((g : RayCoset.logHyperplane k) + h) = f h
    rw [add_comm]
    exact hperiodic g h
  let e : RayCoset.logHyperplane k ≃ᵐ RayCoset.logHyperplane k := MeasurableEquiv.neg _
  have he : MeasurePreserving e μ μ := Measure.measurePreserving_neg μ
  have hT : IsAddFundamentalDomain L (e '' D) μ :=
    hD.image_of_equiv e.toEquiv he.quasiMeasurePreserving (Equiv.neg L) fun g h ↦ by
      show -((-(g : RayCoset.logHyperplane k)) + h) = (g : RayCoset.logHyperplane k) + (-h)
      abel
  calc (∫ h in D, f (-h) ∂μ)
    _ = ∫ h in e '' D, f h ∂μ := (he.setIntegral_image_emb e.measurableEmbedding f D).symm
    _ = ∫ h in D, f h ∂μ := hT.setIntegral_eq hD hp

/-- `realWeightedBlock` depends only on the ordinary ideal class of `I` in `ClassGroup (𝓞 k)`. -/
private theorem realWeightedBlock_class_invariant {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (δ : Finset (RayCoset.RealPlaces k))
    (I J : (FractionalIdeal (𝓞 k)⁰ k)ˣ)
    (hclass : ClassGroup.mk k I = ClassGroup.mk k J) (u : ℝ) :
    realWeightedBlock hm η δ I u = realWeightedBlock hm η δ J u := by
  unfold realWeightedBlock
  split_ifs with hu
  · have h : (ClassGroup.equiv k) (ClassGroup.mk k I) = (ClassGroup.equiv k) (ClassGroup.mk k J) :=
      congrArg (ClassGroup.equiv k) hclass
    simp only [ClassGroup.equiv_mk, QuotientGroup.mk'_eq_mk', MonoidHom.mem_range] at h
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := h
    have hJ : (J : FractionalIdeal (𝓞 k)⁰ k) =
        FractionalIdeal.spanSingleton (𝓞 k)⁰ (a : k) * (I : FractionalIdeal (𝓞 k)⁰ k) := by
      have he := congrArg (fun u : (FractionalIdeal (𝓞 k)⁰ k)ˣ ↦ (u : FractionalIdeal (𝓞 k)⁰ k)) ha
      simpa [mul_comm] using he.symm
    obtain ⟨d, hd⟩ := realWeightedIntegrand_principal_shift η δ I J a hJ u hu
    congr 1
    rw [integral_congr_ae (Filter.Eventually.of_forall hd),
      periodic_logHaar_translation hm _ (realWeightedIntegrand_periodic η δ I u hu) d]
  · rfl

/-- `realWeightedBlock` is unchanged by negating the angular variable `h ↦ -h`. -/
private lemma realWeightedBlock_eq_neg {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (δ : Finset (RayCoset.RealPlaces k))
    (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ) {u : ℝ} (hu : 0 < u) :
    realWeightedBlock hm η δ I u =
      (((RayCoset.U k m).index * RayCoset.rayUnitTorsionCard k m : ℕ) : ℂ)⁻¹ *
        ∫ h in RayCoset.rayUnitHalfOpenDomain k m hm,
          realWeightedIntegrand η δ I u (-h) ∂Theta.normalizedLogHaar k := by
  unfold realWeightedBlock
  rw [ite_eq_left hu, periodic_logHaar_neg hm _ (realWeightedIntegrand_periodic η δ I u hu)]

omit [NumberField.IsTotallyReal k] in
/-- Continuity of `realWeightedBlock hm η δ I` on `(0, ∞)`. -/
private lemma continuousOn_realWeightedBlock {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (δ : Finset (RayCoset.RealPlaces k))
    (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ) :
    ContinuousOn (realWeightedBlock hm η δ I) (Set.Ioi 0) := by
  let c : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
    (-1 / (Module.finrank ℚ k : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (fractionalIdeal_absNorm_pos I) _
  -- Reindex `{x : k // x ∈ I}` onto the Z-lattice `L = Theta.traceIdealLattice k I`.
  let L := Theta.traceIdealLattice k I
  have hmem_L (x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}) :
      Theta.traceEmbedding k x.val ∈ L :=
    (Theta.traceEmbedding_mem_traceIdealLattice k I).2 x.property
  let embEquiv : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} ≃ L :=
    Equiv.ofBijective (fun x ↦ ⟨Theta.traceEmbedding k x.val, hmem_L x⟩) ⟨by
      intro x y h
      apply Subtype.ext
      have h1 : Theta.traceEmbedding k x.val = Theta.traceEmbedding k y.val := congrArg Subtype.val h
      apply NumberField.mixedEmbedding_injective k
      simpa [Theta.traceEmbedding] using congrArg (Theta.traceToMixed k) h1,
      fun y ↦ by
        obtain ⟨x, hx, hxy⟩ := Theta.exists_traceEmbedding_eq_of_mem_traceIdealLattice k I y.property
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let coeff (ℓ : L) : ℂ :=
    η (Theta.integralElementIdeal I (embEquiv.symm ℓ)) *
      realSignProd k δ (embEquiv.symm ℓ).val
  have hcoeff_norm (ℓ : L) : ‖coeff ℓ‖ ≤ 1 := by
    rw [norm_mul]
    have h1 : ‖η (Theta.integralElementIdeal I (embEquiv.symm ℓ))‖ ≤ 1 := by
      by_cases h0 : η (Theta.integralElementIdeal I (embEquiv.symm ℓ)) = 0
      · simp [h0]
      · have hnot : ¬ (Theta.integralElementIdeal I (embEquiv.symm ℓ) = ⊥ ∨
            Theta.integralElementIdeal I (embEquiv.symm ℓ) ⊔ m ≠ ⊤) :=
          fun hbad ↦ h0 ((η.eq_zero_iff' _).2 hbad)
        push Not at hnot
        exact le_of_eq (rayClassCharacter_norm_eq_one hm η _ hnot.1 hnot.2)
    have h2 : ‖realSignProd k δ (embEquiv.symm ℓ).val‖ ≤ 1 := by
      unfold realSignProd
      rw [norm_prod]
      calc (∏ v ∈ δ, ‖(Real.sign (RayCoset.realEmbedding k v (embEquiv.symm ℓ).val) : ℂ)‖)
        _ ≤ ∏ _v ∈ δ, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ by
              rw [Complex.norm_real, Real.norm_eq_abs]
              rcases lt_trichotomy (RayCoset.realEmbedding k v (embEquiv.symm ℓ).val) 0 with h | h | h
              · simp [Real.sign_of_neg h]
              · simp [h]
              · simp [Real.sign_of_pos h]
        _ = 1 := Finset.prod_const_one
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
  let F : ℝ → RayCoset.logHyperplane k → L → ℂ := fun t h ℓ ↦
    coeff ℓ * RayParity.gδ k δ (RayParity.Q k (RayTheta.q k t h) (c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k)))
  have h_eq (t : ℝ) (h : RayCoset.logHyperplane k) :
      realWeightedIntegrand η δ I t h = ∑' ℓ : L, F t h ℓ := by
    unfold realWeightedIntegrand
    rw [← embEquiv.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    simp only [F, coeff, Equiv.symm_apply_apply]
    rfl
  have hq_eq (t : ℝ) (h : RayCoset.logHyperplane k) :
      (fun v : NumberField.InfinitePlace k ↦ t ^ (1 / (Module.finrank ℚ k : ℝ)) * Real.exp (h.val v)) =
        RayTheta.q k t h :=
    funext fun v ↦ by simp only [RayTheta.q, one_div]
  have hF_cont (ℓ : L) : ContinuousOn (fun th : ℝ × RayCoset.logHyperplane k ↦ F th.1 th.2 ℓ)
      (Set.Ioi 0 ×ˢ closure (RayCoset.rayUnitHalfOpenDomain k m hm)) := by
    refine continuousOn_const.mul ?_
    have hcomp := (continuousOn_thetaParityShape k δ).comp
      ((continuous_fst.prodMk (continuous_snd.prodMk
        (continuous_const (y := c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k))))).continuousOn
        (s := Set.Ioi (0 : ℝ) ×ˢ closure (RayCoset.rayUnitHalfOpenDomain k m hm)))
      (fun th hth ↦ hth.1)
    exact hcomp.congr fun th _ ↦ by
      change RayParity.gδ k δ (RayParity.Q k (RayTheta.q k th.1 th.2) _) =
        RayParity.gδ k δ (RayParity.Q k
          (fun v ↦ th.1 ^ (1 / (Module.finrank ℚ k : ℝ)) * Real.exp (th.2.val v)) _)
      rw [hq_eq th.1 th.2]
  obtain ⟨P, C, hP, hC, hb⟩ := thetaParityShapeBounds k δ
    (closure (RayCoset.rayUnitHalfOpenDomain k m hm))
    (RayCoset.isCompact_closure_rayUnitHalfOpenDomain k m hm)
  have h_int_cont : ContinuousOn (fun t ↦ ∫ h in RayCoset.rayUnitHalfOpenDomain k m hm,
      ∑' ℓ : L, F t h ℓ ∂Theta.normalizedLogHaar k) (Set.Ioi 0) := by
    refine (thetaDominatedAngularContinuity (Theta.normalizedLogHaar k)
      (RayCoset.rayUnitHalfOpenDomain k m hm)
      (closure (RayCoset.rayUnitHalfOpenDomain k m hm))
      (RayCoset.measurableSet_rayUnitHalfOpenDomain k m hm)
      (RayCoset.measure_rayUnitHalfOpenDomain_lt_top k m hm)
      (RayCoset.isCompact_closure_rayUnitHalfOpenDomain k m hm)
      subset_closure F hF_cont ?_).2.2.1
    intro a b ha hab
    let A : ℝ := C * a ^ (2 / (Module.finrank ℚ k : ℝ)) * c ^ 2
    have hA : 0 < A := by positivity
    refine ⟨fun ℓ : L ↦ P * Real.exp (-A * ‖(0 : NumberField.mixedEmbedding.euclidean.mixedSpace k) + (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k)‖ ^ 2),
      (summable_shiftedGaussian L 0 hA).mul_left P,
      fun _ ↦ by positivity, fun t ht h hh ℓ ↦ ?_⟩
    rw [norm_mul]
    have hgb : ‖RayParity.gδ k δ (RayParity.Q k (RayTheta.q k t h)
          (c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k)))‖ ≤
        P * Real.exp (-C * t ^ (2 / (Module.finrank ℚ k : ℝ)) *
          ‖c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k)‖ ^ 2) := by
      have h1 := (hb t (lt_of_lt_of_le ha ht.1) h hh
        (c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k))).1
      rwa [hq_eq t h] at h1
    calc ‖coeff ℓ‖ * ‖RayParity.gδ k δ (RayParity.Q k (RayTheta.q k t h) (c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k)))‖
      _ ≤ 1 * (P * Real.exp (-C * t ^ (2 / (Module.finrank ℚ k : ℝ)) *
            ‖c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k)‖ ^ 2)) :=
            mul_le_mul (hcoeff_norm ℓ) hgb (norm_nonneg _) zero_le_one
      _ ≤ P * Real.exp (-A * ‖(0 : NumberField.mixedEmbedding.euclidean.mixedSpace k) + (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k)‖ ^ 2) := by
            rw [one_mul, zero_add, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hP.le
            have hp : a ^ (2 / (Module.finrank ℚ k : ℝ)) ≤ t ^ (2 / (Module.finrank ℚ k : ℝ)) :=
              Real.rpow_le_rpow ha.le ht.1 (by positivity)
            dsimp [A]
            have h1 : C * a ^ (2 / (Module.finrank ℚ k : ℝ)) * c ^ 2 ≤
                C * t ^ (2 / (Module.finrank ℚ k : ℝ)) * c ^ 2 := by gcongr
            nlinarith [sq_nonneg ‖(ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k)‖]
  refine ((continuousOn_const (c := (((RayCoset.U k m).index * RayCoset.rayUnitTorsionCard k m : ℕ) : ℂ)⁻¹)).mul
    h_int_cont).congr fun t ht ↦ ?_
  have ht' : 0 < t := ht
  show realWeightedBlock hm η δ I t = _
  unfold realWeightedBlock
  rw [ite_eq_left ht']
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun h ↦ h_eq t h)

omit [NumberField.IsTotallyReal k] in
private lemma continuousOn_realThetaSum {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (δ : Finset (RayCoset.RealPlaces k)) :
    ContinuousOn (realThetaSum hm η δ) (Set.Ioi 0) := by
  unfold realThetaSum
  exact continuousOn_finsetSum _ fun C _ ↦ continuousOn_realWeightedBlock hm η δ _

end RealWeightedBlock

/-! ### Section 3B: Mellin calibration and Fourier inversion (`realThetaSum = idealThetaSeries`) -/

section RealThetaMellin

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Dummy `RayCoset.Data k` with modulus `m`, used solely to invoke `OrbitSlabMellin.ProductUnfolding`. -/
private def dummyRayCoset {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) : RayCoset.Data k where
  m := m
  modulus_ne_bot := hm
  a := ⊤
  ideal_ne_bot := top_ne_bot
  coprime := by simp
  b := 1
  basepoint_mem := trivial
  basepoint_congruent_one := by simp

omit [NumberField.IsTotallyReal k] in
private lemma integralElementIdeal_zero (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ) :
    Theta.integralElementIdeal I ⟨0, (I : FractionalIdeal (𝓞 k)⁰ k).zero_mem⟩ = ⊥ := by
  apply FractionalIdeal.coeIdeal_injective (K := k)
  dsimp only
  rw [Theta.integralElementIdeal_coe]
  simp

omit [NumberField.IsTotallyReal k] in
private lemma integralElementIdeal_ne_bot_of_ne_zero (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ)
    {x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}} (hx : x.val ≠ 0) :
    Theta.integralElementIdeal I x ≠ ⊥ := by
  intro hbot
  have hcoe := Theta.integralElementIdeal_coe I x
  rw [hbot, FractionalIdeal.coeIdeal_bot] at hcoe
  have h1 : FractionalIdeal.spanSingleton (𝓞 k)⁰ x.val ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.2 hx
  have h2 : (I : FractionalIdeal (𝓞 k)⁰ k)⁻¹ ≠ 0 := inv_ne_zero (Units.ne_zero I)
  exact mul_ne_zero h1 h2 hcoe.symm

private lemma NInfty_smul_traceEmbedding (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ)
    {x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}} (_hx : x.val ≠ 0) :
    RayParity.«N∞» k ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
      (-1 / (Module.finrank ℚ k : ℝ)) • Theta.traceEmbedding k x.val) =
      ((Theta.integralElementIdeal I x).absNorm : ℝ) := by
  set c : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
    (-1 / (Module.finrank ℚ k : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (fractionalIdeal_absNorm_pos I) _
  rw [RayParity.NInfty_eq_prod]
  have := isEmpty_complexPlaces_of_isTotallyReal k
  have hcx_one : (∏ v : {w : NumberField.InfinitePlace k // w.IsComplex},
      ‖(Theta.traceToMixed k (c • Theta.traceEmbedding k x.val)).2 v‖ ^ 2) = 1 :=
    Finset.prod_eq_one fun v _ ↦ (IsEmpty.false v).elim
  rw [hcx_one, mul_one]
  have hterm (v : RayCoset.RealPlaces k) :
      |(Theta.traceToMixed k (c • Theta.traceEmbedding k x.val)).1 v| =
        c * |RayCoset.realEmbedding k v x.val| := by
    rw [map_smul, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc_pos,
      ← RayParity.traceRealCoordinateCLM_eq_traceToMixed,
      RayParity.traceRealCoordinateCLM_traceEmbedding]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hcard : Fintype.card (RayCoset.RealPlaces k) = Module.finrank ℚ k :=
    nrRealPlaces_eq_finrank_of_isTotallyReal k
  rw [hcard]
  have hcn : c ^ Module.finrank ℚ k =
      ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ))⁻¹ := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (fractionalIdeal_absNorm_pos I).le]
    have hn : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    rw [show (-1 / (Module.finrank ℚ k : ℝ)) * (Module.finrank ℚ k : ℝ) = -1 by field_simp [hn],
      Real.rpow_neg_one]
  have hprod_abs : (∏ v : RayCoset.RealPlaces k, |RayCoset.realEmbedding k v x.val|) =
      (|(Algebra.norm ℚ) x.val| : ℝ) := by
    have h1 := NumberField.InfinitePlace.prod_eq_abs_norm x.val
    rw [← Fintype.prod_subtype_mul_prod_subtype (p := fun v : NumberField.InfinitePlace k ↦ v.IsReal)] at h1
    have h2 : (∏ v : {v : NumberField.InfinitePlace k // ¬v.IsReal}, v.1 x.val ^ v.1.mult) = 1 :=
      Finset.prod_eq_one fun v _ ↦ (v.2 (NumberField.IsTotallyReal.isReal v.1)).elim
    rw [h2, mul_one] at h1
    have h3 : (∏ v : RayCoset.RealPlaces k, v.1 x.val ^ v.1.mult) =
        ∏ v : RayCoset.RealPlaces k, |RayCoset.realEmbedding k v x.val| := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [NumberField.InfinitePlace.mult_isReal v, pow_one,
        ← NumberField.InfinitePlace.mk_embedding v.1, NumberField.InfinitePlace.apply,
        ← NumberField.InfinitePlace.embedding_of_isReal_apply v.2]
      exact Complex.norm_real _
    rw [← h3, h1]
    simp
  rw [hcn, hprod_abs]
  have hcoe := congrArg FractionalIdeal.absNorm (Theta.integralElementIdeal_coe I x)
  rw [FractionalIdeal.coeIdeal_absNorm, map_mul, map_inv₀, FractionalIdeal.absNorm_span_singleton] at hcoe
  have hcoeR : ((Theta.integralElementIdeal I x).absNorm : ℝ) =
      (|(Algebra.norm ℚ) x.val| : ℝ) *
        ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ))⁻¹ := by
    have := congrArg (fun r : ℚ ↦ (r : ℝ)) hcoe
    simpa [Rat.cast_mul, Rat.cast_inv, Rat.cast_abs, Rat.cast_natCast] using this
  rw [hcoeR, mul_comm]

/-- Single-element Mellin integral on `μrad × normalizedLogHaar` for a nonzero `x ∈ I`. -/
private lemma single_element_full_mellin (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ)
    (δ : Finset (RayCoset.RealPlaces k))
    {x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}} (hx : x.val ≠ 0)
    {s : ℂ} (hs : 0 < s.re) :
    let c : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
      (-1 / (Module.finrank ℚ k : ℝ))
    let f : ℝ × RayCoset.logHyperplane k → ℂ := fun th ↦
      (th.1 : ℂ) ^ s * RayParity.gδ k δ (RayParity.Q k (RayParity.OrbitSlabMellin.q th)
        (c • Theta.traceEmbedding k x.val))
    Integrable f (Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar k)) ∧
    (∫ th, f th ∂(Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar k))) =
      RayParity.κδ k δ s * realSignProd k δ x.val *
        ((Theta.integralElementIdeal I x).absNorm : ℂ) ^ (-s) ∧
    (∫ th, ‖f th‖ ∂(Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar k))) =
      ‖RayParity.κδ k δ (s.re : ℂ)‖ *
        ((Theta.integralElementIdeal I x).absNorm : ℝ) ^ (-s.re) := by
  intro c f
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (fractionalIdeal_absNorm_pos I) _
  set z : NumberField.mixedEmbedding.euclidean.mixedSpace k := c • Theta.traceEmbedding k x.val
  have hzReal : ∀ v : RayCoset.RealPlaces k, (Theta.traceToMixed k z).1 v ≠ 0 := fun v ↦ by
    rw [map_smul, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      ← RayParity.traceRealCoordinateCLM_eq_traceToMixed,
      RayParity.traceRealCoordinateCLM_traceEmbedding]
    exact mul_ne_zero hc_pos.ne' ((map_ne_zero _).2 hx)
  have hzComplex : ∀ v : {w : NumberField.InfinitePlace k // w.IsComplex},
      (Theta.traceToMixed k z).2 v ≠ 0 :=
    fun v ↦ ((isEmpty_complexPlaces_of_isTotallyReal k).false v).elim
  have hmp := RayParity.OrbitSlabMellin.measurePreserving_q (K := k)
  let g : (NumberField.InfinitePlace k → ℝ) → ℂ := fun q ↦
    RayParity.gδ k δ (RayParity.Q k q z) * (RayParity.J k q : ℂ) ^ s
  have hg_int : Integrable g (RayParity.μ k) :=
    RayParity.integrable_gδ_mellin k δ z hzReal hzComplex s hs
  have hae : f =ᵐ[Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar k)] (g ∘ RayParity.OrbitSlabMellin.q) := by
    have hpos_t : ∀ᵐ th ∂(Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar k)), 0 < th.1 :=
      Measure.quasiMeasurePreserving_fst.ae RayParity.ae_positiveHaar_pos
    filter_upwards [hpos_t] with th hth
    simp only [f, g, Function.comp_apply]
    have hJ : RayParity.J k (RayParity.OrbitSlabMellin.q th) = th.1 := by
      unfold RayParity.J RayParity.OrbitSlabMellin.q
      have hmult_sum : ∑ v : NumberField.InfinitePlace k, (v.mult : ℝ) = (Module.finrank ℚ k : ℝ) := by
        exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := k)
      have hn : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
      have hexp_sum : ∑ v : NumberField.InfinitePlace k, (v.mult : ℝ) * th.2.val v = 0 := by
        have hmem : RayCoset.weightedLogSum k th.2.val = 0 := th.2.property
        rw [RayCoset.weightedLogSum] at hmem
        simpa only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
          smul_eq_mul] using hmem
      have hterm (v : NumberField.InfinitePlace k) :
          (th.1 ^ (1 / (Module.finrank ℚ k : ℝ)) * Real.exp (th.2.val v)) ^ v.mult =
            th.1 ^ ((v.mult : ℝ) / (Module.finrank ℚ k : ℝ)) * Real.exp ((v.mult : ℝ) * th.2.val v) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hth.le, ← Real.exp_nat_mul]
        congr 2; ring
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hth, ← Real.exp_sum, ← Finset.sum_div,
        hmult_sum, div_self hn, Real.rpow_one, hexp_sum, Real.exp_zero, mul_one]
    rw [hJ, mul_comm]
  have hf_int : Integrable f (Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar k)) :=
    (hmp.integrable_comp_of_integrable hg_int).congr hae.symm
  have hsign_eq : (∏ v ∈ δ, (Real.sign ((Theta.traceToMixed k z).1 v) : ℂ)) =
      realSignProd k δ x.val := by
    unfold realSignProd
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    congr 1
    rw [map_smul, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      ← RayParity.traceRealCoordinateCLM_eq_traceToMixed,
      RayParity.traceRealCoordinateCLM_traceEmbedding, real_sign_mul, Real.sign_of_pos hc_pos, one_mul]
  have hf_val : (∫ th, f th ∂(Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar k))) =
      RayParity.κδ k δ s * realSignProd k δ x.val *
        ((Theta.integralElementIdeal I x).absNorm : ℂ) ^ (-s) := by
    have hm_g : AEStronglyMeasurable g
        (Measure.map RayParity.OrbitSlabMellin.q (Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar k))) := by
      rw [hmp.map_eq]; exact hg_int.aestronglyMeasurable
    have hmap_eq : (∫ th, (g ∘ RayParity.OrbitSlabMellin.q) th
        ∂(Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar k))) =
        ∫ q, g q ∂(RayParity.μ k) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm_g]
      rfl
    rw [integral_congr_ae hae, hmap_eq,
      RayParity.integral_gδ_mellin k δ z hzReal hzComplex s hs,
      hsign_eq, NInfty_smul_traceEmbedding I hx, Complex.ofReal_natCast]
  -- For the norm integral, `realSignProd k δ x.val * ‖g q‖ = gδ(Q q z) * (J q)^s.re`!
  have h_sign_norm : ‖realSignProd k δ x.val‖ = 1 := by
    unfold realSignProd
    rw [norm_prod]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hv_ne : RayCoset.realEmbedding k v x.val ≠ 0 := (map_ne_zero _).2 hx
    rcases lt_or_gt_of_ne hv_ne with h | h
    · simp [Real.sign_of_neg h]
    · simp [Real.sign_of_pos h]
  have h_norm_g : (fun q ↦ realSignProd k δ x.val * (‖g q‖ : ℂ)) =ᵐ[RayParity.μ k]
      fun q ↦ RayParity.gδ k δ (RayParity.Q k q z) * (RayParity.J k q : ℂ) ^ (s.re : ℂ) := by
    filter_upwards [RayParity.ae_positiveShape k] with q hq
    have hJ_pos : 0 < RayParity.J k q := Finset.prod_pos fun v _ ↦ pow_pos (hq v) _
    have hgauss : (‖Theta.latticeGaussian Real.pi (RayParity.Q k q z)‖ : ℂ) =
        Theta.latticeGaussian Real.pi (RayParity.Q k q z) := by
      have he : -(Real.pi : ℂ) * (‖RayParity.Q k q z‖ : ℂ) ^ 2 =
          ((-Real.pi * ‖RayParity.Q k q z‖ ^ 2 : ℝ) : ℂ) := by norm_cast
      rw [Theta.latticeGaussian, he, Complex.norm_exp, Complex.ofReal_re, Complex.ofReal_exp]
    have hker : realSignProd k δ x.val * (‖RayParity.gδ k δ (RayParity.Q k q z)‖ : ℂ) =
        RayParity.gδ k δ (RayParity.Q k q z) := by
      simp only [RayParity.gδ, norm_mul, Complex.ofReal_mul, hgauss]
      rw [← mul_assoc]
      congr 1
      unfold realSignProd
      rw [norm_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul]
      congr 1
      have hcoord : Theta.traceRealCoordinateCLM k v (RayParity.Q k q z) =
          (q v.1 * c) * RayCoset.realEmbedding k v x.val := by
        rw [RayParity.traceRealCoordinateCLM_eq_traceToMixed, RayParity.Q,
          ContinuousLinearEquiv.apply_symm_apply]
        change (NumberField.mixedEmbedding.mixedSpaceOfRealSpace q *
            Theta.traceToMixed k (c • Theta.traceEmbedding k x.val)).1 v = _
        rw [map_smul, Prod.fst_mul, Prod.smul_fst, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
          ← RayParity.traceRealCoordinateCLM_eq_traceToMixed,
          RayParity.traceRealCoordinateCLM_traceEmbedding]
        change q v.1 * (c * RayCoset.realEmbedding k v x.val) = _
        ring
      rw [hcoord, abs_mul, abs_of_pos (mul_pos (hq v.1) hc_pos)]
      have hr : Real.sign (RayCoset.realEmbedding k v x.val) *
          |RayCoset.realEmbedding k v x.val| = RayCoset.realEmbedding k v x.val := by
        rcases lt_trichotomy (RayCoset.realEmbedding k v x.val) 0 with h | h | h
        · rw [Real.sign_of_neg h, abs_of_neg h]; ring
        · simp [h]
        · rw [Real.sign_of_pos h, abs_of_pos h]; ring
      calc Real.sign (RayCoset.realEmbedding k v x.val) * (q v.1 * c * |RayCoset.realEmbedding k v x.val|)
        _ = q v.1 * c * (Real.sign (RayCoset.realEmbedding k v x.val) * |RayCoset.realEmbedding k v x.val|) := by ring
        _ = (q v.1 * c) * RayCoset.realEmbedding k v x.val := by rw [hr]
    simp only [g, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hJ_pos, Complex.ofReal_mul,
      Complex.ofReal_cpow hJ_pos.le, ← mul_assoc]
    rw [hker]
  have hf_norm : (∫ th, ‖f th‖ ∂(Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar k))) =
      ‖RayParity.κδ k δ (s.re : ℂ)‖ *
        ((Theta.integralElementIdeal I x).absNorm : ℝ) ^ (-s.re) := by
    have hm_gn : AEStronglyMeasurable (fun q ↦ realSignProd k δ x.val * (‖g q‖ : ℂ))
        (Measure.map RayParity.OrbitSlabMellin.q (Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar k))) := by
      rw [hmp.map_eq]
      exact (hg_int.norm.ofReal.const_mul _).aestronglyMeasurable
    have hC : realSignProd k δ x.val *
        (∫ th, (‖f th‖ : ℂ) ∂(Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar k))) =
        RayParity.κδ k δ (s.re : ℂ) * realSignProd k δ x.val *
          ((Theta.integralElementIdeal I x).absNorm : ℂ) ^ (-(s.re : ℂ)) := by
      have hmap_n : (∫ th, realSignProd k δ x.val * (‖(g ∘ RayParity.OrbitSlabMellin.q) th‖ : ℂ)
          ∂(Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar k))) =
          ∫ q, realSignProd k δ x.val * (‖g q‖ : ℂ) ∂(RayParity.μ k) := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm_gn]
        rfl
      have hae_n : (fun th ↦ realSignProd k δ x.val * (‖f th‖ : ℂ)) =ᵐ[Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar k)]
          fun th ↦ realSignProd k δ x.val * (‖(g ∘ RayParity.OrbitSlabMellin.q) th‖ : ℂ) :=
        hae.mono fun _ hth ↦ congrArg (fun w ↦ realSignProd k δ x.val * (‖w‖ : ℂ)) hth
      rw [← integral_const_mul, integral_congr_ae hae_n,
        hmap_n, integral_congr_ae h_norm_g,
        RayParity.integral_gδ_mellin k δ z hzReal hzComplex (s.re : ℂ) (by simpa using hs),
        hsign_eq, NInfty_smul_traceEmbedding I hx, Complex.ofReal_natCast]
    rw [integral_complex_ofReal] at hC
    have h_abs := congrArg norm hC
    rw [norm_mul, h_sign_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), norm_mul, norm_mul,
      h_sign_norm, mul_one] at h_abs
    have hpos_N : (0 : ℝ) < (Theta.integralElementIdeal I x).absNorm :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2
        (integralElementIdeal_ne_bot_of_ne_zero I hx)))
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos_N] at h_abs
    simpa using h_abs
  exact ⟨hf_int, hf_val, hf_norm⟩

/-- Mellin transform of `realWeightedBlock hm η δ I` on `1 < s.re`: equals `κδ k δ s` times the
partial Hecke Dirichlet series over ideals in class `(ClassGroup.mk k I)⁻¹`. -/
private lemma hasMellin_realWeightedBlock {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (δ : Finset (RayCoset.RealPlaces k))
    (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (realWeightedBlock hm η δ I) s
      (RayParity.κδ k δ s * ∑' a : Ideal (𝓞 k),
        if ha : a ≠ ⊥ then
          if ClassGroup.mk k (rayIdealFractionalIdeal k a ha) = (ClassGroup.mk k I)⁻¹ then
            η a * (a.absNorm : ℂ) ^ (-s)
          else 0
        else 0) := by
  let D := dummyRayCoset (k := k) hm
  let μB := RayParity.OrbitSlabMellin.μB D
  let μfull := Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar k)
  let c : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
    (-1 / (Module.finrank ℚ k : ℝ))
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  let term (x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)})
      (th : ℝ × RayCoset.logHyperplane k) : ℂ :=
    (th.1 : ℂ) ^ s * (η (Theta.integralElementIdeal I x) * realSignProd k δ x.val *
      RayParity.gδ k δ (RayParity.Q k (RayParity.OrbitSlabMellin.q th)
        (c • Theta.traceEmbedding k x.val)))
  let mulUnit (u : (𝓞 k)ˣ) (x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}) :
      {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} :=
    ⟨algebraMap (𝓞 k) k (u : 𝓞 k) * x.val, by
      rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ x.property⟩
  have hmul_ideal (u : (𝓞 k)ˣ) (x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}) :
      Theta.integralElementIdeal I (mulUnit u x) = Theta.integralElementIdeal I x := by
    apply FractionalIdeal.coeIdeal_injective (K := k)
    dsimp only
    rw [Theta.integralElementIdeal_coe, Theta.integralElementIdeal_coe]
    change FractionalIdeal.spanSingleton (𝓞 k)⁰ (algebraMap (𝓞 k) k (u : 𝓞 k) * x.val) * _ = _
    have h1 : FractionalIdeal.spanSingleton (𝓞 k)⁰ (algebraMap (𝓞 k) k (u : 𝓞 k)) = 1 := by
      rw [← map_one (FractionalIdeal.spanSingleton (𝓞 k)⁰)]
      refine FractionalIdeal.spanSingleton_eq_spanSingleton.2 ⟨u⁻¹, ?_⟩
      change algebraMap (𝓞 k) k (↑u⁻¹ : 𝓞 k) * algebraMap (𝓞 k) k (u : 𝓞 k) = 1
      rw [← map_mul, Units.inv_mul, map_one]
    rw [map_mul (FractionalIdeal.spanSingleton (𝓞 k)⁰), h1, one_mul]
  have hterm_unit_shift (x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}) (u : RayCoset.U k m) :
      term (mulUnit u.val x) =ᵐ[μB]
        fun th ↦ term x (th.1, th.2 + RayCoset.logAbs k (Additive.ofMul (u : (𝓞 k)ˣ))) := by
    have hpos_t : ∀ᵐ th ∂μB, 0 < th.1 :=
      Measure.quasiMeasurePreserving_fst.ae RayParity.ae_positiveHaar_pos
    filter_upwards [hpos_t] with th hth
    dsimp only [term]
    rw [hmul_ideal, mul_assoc, mul_assoc]
    have hmatch (v : NumberField.InfinitePlace k) :
        c * RayParity.OrbitSlabMellin.q (th.1, th.2 + RayCoset.logAbs k (Additive.ofMul (u : (𝓞 k)ˣ))) v =
          c * RayParity.OrbitSlabMellin.q th v * v (algebraMap (𝓞 k) k (u.val : 𝓞 k)) := by
      simp only [RayParity.OrbitSlabMellin.q, Submodule.coe_add, Pi.add_apply,
        RayCoset.logAbs_apply, Real.exp_add]
      change c * (th.1 ^ (1 / (Module.finrank ℚ k : ℝ)) *
          (Real.exp (th.2.val v) * Real.exp (Real.log (v (algebraMap (𝓞 k) k (u.val : 𝓞 k)))))) = _
      rw [Real.exp_log (NumberField.Units.pos_at_place u.val v)]
      ring
    let a : kˣ := Units.map (algebraMap (𝓞 k) k) u.val
    have hmul_val : (mulUnit u.val x).val = (a : k) * x.val := rfl
    rw [hmul_val, realSignProd_mul_gδ_scale δ (a := a)
      (q₁ := RayParity.OrbitSlabMellin.q (th.1, th.2 + RayCoset.logAbs k (Additive.ofMul (u : (𝓞 k)ˣ))))
      (q₂ := RayParity.OrbitSlabMellin.q th)
      (Real.rpow_pos_of_pos (fractionalIdeal_absNorm_pos I) _)
      (Real.rpow_pos_of_pos (fractionalIdeal_absNorm_pos I) _)
      (fun v ↦ mul_pos (Real.rpow_pos_of_pos hth _) (Real.exp_pos _))
      (fun v ↦ mul_pos (Real.rpow_pos_of_pos hth _) (Real.exp_pos _))
      hmatch x.val]
  let GoodIdeals := {a : Ideal (𝓞 k) // ∃ ha : a ≠ ⊥,
    ClassGroup.mk k (rayIdealFractionalIdeal k a ha) = (ClassGroup.mk k I)⁻¹}
  have hex_gen (a : GoodIdeals) :
      ∃ x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)},
        x.val ≠ 0 ∧ Theta.integralElementIdeal I x = a.val := by
    obtain ⟨ha, hcls⟩ := a.property
    have h1 : ClassGroup.mk k (rayIdealFractionalIdeal k a.val ha * I) = 1 := by
      rw [map_mul, hcls, inv_mul_cancel]
    have h2 : (ClassGroup.equiv k) (ClassGroup.mk k (rayIdealFractionalIdeal k a.val ha * I)) = 1 := by
      rw [h1, map_one]
    rw [ClassGroup.equiv_mk, ← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h2
    obtain ⟨x_u, hx_u⟩ := h2
    have hcoe : FractionalIdeal.spanSingleton (𝓞 k)⁰ (x_u : k) =
        (a.val : FractionalIdeal (𝓞 k)⁰ k) * (I : FractionalIdeal (𝓞 k)⁰ k) := by
      have hval := congrArg (fun u : (FractionalIdeal (𝓞 k)⁰ k)ˣ ↦ (u : FractionalIdeal (𝓞 k)⁰ k)) hx_u
      have hlhs : ((toPrincipalIdeal (𝓞 k) k x_u : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k) =
          FractionalIdeal.spanSingleton (𝓞 k)⁰ (x_u : k) := coe_toPrincipalIdeal x_u
      have hrhs : ((Units.mapEquiv (FractionalIdeal.canonicalEquiv (𝓞 k)⁰ k k).toMulEquiv
          (rayIdealFractionalIdeal k a.val ha * I) : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k) =
          (a.val : FractionalIdeal (𝓞 k)⁰ k) * (I : FractionalIdeal (𝓞 k)⁰ k) := by
        change FractionalIdeal.canonicalEquiv (𝓞 k)⁰ k k
          ((rayIdealFractionalIdeal k a.val ha * I : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k) = _
        rw [FractionalIdeal.canonicalEquiv_self, RingEquiv.refl_apply, Units.val_mul,
          rayIdealFractionalIdeal_coe]
      rw [← hlhs, ← hrhs]
      exact hval
    have hx_mem : (x_u : k) ∈ (I : FractionalIdeal (𝓞 k)⁰ k) := by
      have hle : FractionalIdeal.spanSingleton (𝓞 k)⁰ (x_u : k) ≤ (I : FractionalIdeal (𝓞 k)⁰ k) := by
        rw [hcoe]
        simpa using mul_le_mul FractionalIdeal.coeIdeal_le_one (le_refl (I : FractionalIdeal (𝓞 k)⁰ k))
      exact FractionalIdeal.spanSingleton_le_iff_mem.1 hle
    refine ⟨⟨(x_u : k), hx_mem⟩, Units.ne_zero x_u, ?_⟩
    apply FractionalIdeal.coeIdeal_injective (K := k)
    dsimp only
    rw [Theta.integralElementIdeal_coe, hcoe, mul_assoc, mul_inv_cancel₀ (Units.ne_zero I), mul_one]
  let baseGen (a : GoodIdeals) : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} :=
    (hex_gen a).choose
  have hbaseGen_ne (a : GoodIdeals) : (baseGen a).val ≠ 0 := (hex_gen a).choose_spec.1
  have hbaseGen_ideal (a : GoodIdeals) : Theta.integralElementIdeal I (baseGen a) = a.val :=
    (hex_gen a).choose_spec.2
  have : Finite ((𝓞 k)ˣ ⧸ RayCoset.U k m) := RayCoset.finite_rayUnit_quotient k m hm
  let _ : Fintype ((𝓞 k)ˣ ⧸ RayCoset.U k m) := Fintype.ofFinite _
  let rep : ((𝓞 k)ˣ ⧸ RayCoset.U k m) → (𝓞 k)ˣ := Quotient.out
  let unitSplit : ((𝓞 k)ˣ ⧸ RayCoset.U k m) × RayCoset.U k m ≃ (𝓞 k)ˣ :=
    Equiv.ofBijective (fun p ↦ rep p.1 * p.2.val) ⟨by
      rintro ⟨q₁, u₁⟩ ⟨q₂, u₂⟩ h
      have hq : q₁ = q₂ := by
        have h1 : (QuotientGroup.mk (rep q₁ * u₁.val) : (𝓞 k)ˣ ⧸ RayCoset.U k m) =
            QuotientGroup.mk (rep q₂ * u₂.val) := congrArg QuotientGroup.mk h
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul,
          (QuotientGroup.eq_one_iff _).2 u₁.property, (QuotientGroup.eq_one_iff _).2 u₂.property,
          mul_one, mul_one] at h1
        simpa [rep, Quotient.out_eq] using h1
      subst hq
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel h)),
      fun ε ↦ by
        let q : (𝓞 k)ˣ ⧸ RayCoset.U k m := QuotientGroup.mk ε
        have hmem : (rep q)⁻¹ * ε ∈ RayCoset.U k m := by
          rw [← QuotientGroup.eq]
          exact Quotient.out_eq q
        exact ⟨(q, ⟨(rep q)⁻¹ * ε, hmem⟩), mul_inv_cancel_left (rep q) ε⟩⟩
  let elemParam : GoodIdeals × ((𝓞 k)ˣ ⧸ RayCoset.U k m) × RayCoset.U k m ≃
      {x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} // x.val ≠ 0} :=
    Equiv.ofBijective (fun p ↦ ⟨mulUnit (unitSplit p.2) (baseGen p.1),
        mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.2 (Units.ne_zero _)) (hbaseGen_ne p.1)⟩) ⟨by
      rintro ⟨a₁, qu₁⟩ ⟨a₂, qu₂⟩ h
      have hval : (mulUnit (unitSplit qu₁) (baseGen a₁)).val =
          (mulUnit (unitSplit qu₂) (baseGen a₂)).val := congrArg (fun z ↦ z.1.val) h
      have hid : a₁ = a₂ := by
        apply Subtype.ext
        have h1 := congrArg (Theta.integralElementIdeal I) (Subtype.ext hval)
        rwa [hmul_ideal, hmul_ideal, hbaseGen_ideal, hbaseGen_ideal] at h1
      subst hid
      have hunit : unitSplit qu₁ = unitSplit qu₂ := by
        apply Units.ext
        apply RingOfIntegers.coe_injective
        exact mul_right_cancel₀ (hbaseGen_ne a₁) hval
      exact Prod.ext rfl (unitSplit.injective hunit),
      fun x ↦ by
        let a : Ideal (𝓞 k) := Theta.integralElementIdeal I x.1
        have ha : a ≠ ⊥ := integralElementIdeal_ne_bot_of_ne_zero I x.2
        have hcls : ClassGroup.mk k (rayIdealFractionalIdeal k a ha) = (ClassGroup.mk k I)⁻¹ := by
          have h1 : (rayIdealFractionalIdeal k a ha : FractionalIdeal (𝓞 k)⁰ k) *
              (I : FractionalIdeal (𝓞 k)⁰ k) = FractionalIdeal.spanSingleton (𝓞 k)⁰ x.1.val := by
            change (a : FractionalIdeal (𝓞 k)⁰ k) * (I : FractionalIdeal (𝓞 k)⁰ k) = _
            rw [Theta.integralElementIdeal_coe, mul_assoc, inv_mul_cancel₀ (Units.ne_zero I), mul_one]
          have h2 : ClassGroup.mk k (rayIdealFractionalIdeal k a ha * I) = 1 := by
            rw [← (ClassGroup.equiv k).injective.eq_iff, map_one, ClassGroup.equiv_mk,
              ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
            refine ⟨Units.mk0 x.1.val x.2, Units.ext ?_⟩
            simpa using h1.symm
          rw [map_mul] at h2
          exact eq_inv_of_mul_eq_one_left h2
        let ag : GoodIdeals := ⟨a, ha, hcls⟩
        have hspan : FractionalIdeal.spanSingleton (𝓞 k)⁰ (baseGen ag).val =
            FractionalIdeal.spanSingleton (𝓞 k)⁰ x.1.val := by
          have h1 := Theta.integralElementIdeal_coe I x.1
          have h2 := Theta.integralElementIdeal_coe I (baseGen ag)
          rw [hbaseGen_ideal] at h2
          have h3 : FractionalIdeal.spanSingleton (𝓞 k)⁰ (baseGen ag).val * (I : FractionalIdeal (𝓞 k)⁰ k)⁻¹ =
              FractionalIdeal.spanSingleton (𝓞 k)⁰ x.1.val * (I : FractionalIdeal (𝓞 k)⁰ k)⁻¹ :=
            h2.symm.trans h1
          exact mul_right_cancel₀ (inv_ne_zero (Units.ne_zero I)) h3
        obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.1 hspan
        refine ⟨(ag, unitSplit.symm u), Subtype.ext (Subtype.ext ?_)⟩
        change algebraMap (𝓞 k) k (unitSplit (unitSplit.symm u) : 𝓞 k) * (baseGen ag).val = x.1.val
        rw [Equiv.apply_symm_apply]
        simpa [Units.smul_def, Algebra.smul_def] using hu⟩
  have horbit (a : GoodIdeals) (q : (𝓞 k)ˣ ⧸ RayCoset.U k m) :
      HasSum (fun u : RayCoset.U k m ↦
          ∫ th, term (elemParam (a, q, u)).1 th ∂μB)
        ((RayCoset.rayUnitTorsionCard k m : ℂ) * RayParity.κδ k δ s *
          (η a.val * (a.val.absNorm : ℂ) ^ (-s))) ∧
      HasSum (fun u : RayCoset.U k m ↦
          ∫ th, ‖term (elemParam (a, q, u)).1 th‖ ∂μB)
        ((RayCoset.rayUnitTorsionCard k m : ℝ) * ‖RayParity.κδ k δ (s.re : ℂ)‖ *
          (‖η a.val‖ * (a.val.absNorm : ℝ) ^ (-s.re))) := by
    let y : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} := mulUnit (rep q) (baseGen a)
    have hy_ne : y.val ≠ 0 :=
      mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.2 (Units.ne_zero _)) (hbaseGen_ne a)
    have hy_ideal : Theta.integralElementIdeal I y = a.val := by
      rw [hmul_ideal, hbaseGen_ideal]
    obtain ⟨hf_int, hf_val, hf_norm⟩ := single_element_full_mellin I δ hy_ne hs0
    have hterm_y_eq : term y = fun th ↦ (η a.val * realSignProd k δ y.val) *
        ((th.1 : ℂ) ^ s * RayParity.gδ k δ (RayParity.Q k (RayParity.OrbitSlabMellin.q th)
          (c • Theta.traceEmbedding k y.val))) := by
      funext th; simp only [term, hy_ideal]; ring
    have hterm_int : Integrable (term y) μfull := by
      rw [hterm_y_eq]; exact hf_int.const_mul _
    have h_elem_eq (u : RayCoset.U k m) : (elemParam (a, q, u)).1 = mulUnit u.val y := by
      apply Subtype.ext
      change algebraMap (𝓞 k) k (rep q * u.val : 𝓞 k) * (baseGen a).val =
        algebraMap (𝓞 k) k (u.val : 𝓞 k) * (algebraMap (𝓞 k) k (rep q : 𝓞 k) * (baseGen a).val)
      rw [map_mul]; ring
    have h_sum1 := RayParity.OrbitSlabMellin.ProductUnfolding.hasSum_unit_slab D (term y) hterm_int
    have h_sum2 := RayParity.OrbitSlabMellin.ProductUnfolding.hasSum_unit_slab D
      (fun th ↦ ‖term y th‖) hterm_int.norm
    have h_val1 : (RayCoset.rayUnitTorsionCard k m : ℕ) • (∫ th, term y th ∂μfull) =
        (RayCoset.rayUnitTorsionCard k m : ℂ) * RayParity.κδ k δ s *
          (η a.val * (a.val.absNorm : ℂ) ^ (-s)) := by
      rw [nsmul_eq_mul, hterm_y_eq, integral_const_mul, hf_val, hy_ideal]
      have hsq := realSignProd_mul_self δ hy_ne
      calc (RayCoset.rayUnitTorsionCard k m : ℂ) * (η a.val * realSignProd k δ y.val *
            (RayParity.κδ k δ s * realSignProd k δ y.val * (a.val.absNorm : ℂ) ^ (-s)))
        _ = (RayCoset.rayUnitTorsionCard k m : ℂ) * RayParity.κδ k δ s *
              (η a.val * (a.val.absNorm : ℂ) ^ (-s)) * (realSignProd k δ y.val * realSignProd k δ y.val) := by
              ring
        _ = _ := by rw [hsq, mul_one]
    have h_sign1 : ‖realSignProd k δ y.val‖ = 1 := by
      unfold realSignProd
      rw [norm_prod]
      refine Finset.prod_eq_one fun v _ ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne ((map_ne_zero (RayCoset.realEmbedding k v)).2 hy_ne) with h | h
      · simp [Real.sign_of_neg h]
      · simp [Real.sign_of_pos h]
    have h_val2 : (RayCoset.rayUnitTorsionCard k m : ℕ) • (∫ th, ‖term y th‖ ∂μfull) =
        (RayCoset.rayUnitTorsionCard k m : ℝ) * ‖RayParity.κδ k δ (s.re : ℂ)‖ *
          (‖η a.val‖ * (a.val.absNorm : ℝ) ^ (-s.re)) := by
      have htn (th : ℝ × RayCoset.logHyperplane k) :
          ‖term y th‖ = ‖η a.val‖ * ‖(th.1 : ℂ) ^ s * RayParity.gδ k δ
            (RayParity.Q k (RayParity.OrbitSlabMellin.q th) (c • Theta.traceEmbedding k y.val))‖ := by
        rw [congrFun hterm_y_eq th, norm_mul, norm_mul, h_sign1, mul_one]
      rw [nsmul_eq_mul]
      simp_rw [htn]
      rw [integral_const_mul]
      dsimp only at hf_norm
      rw [hf_norm, hy_ideal]
      ring
    refine ⟨?_, ?_⟩
    · change HasSum _ ((RayCoset.rayUnitTorsionCard k m : ℕ) • ∫ th, term y th ∂μfull) at h_sum1
      rw [h_val1] at h_sum1
      exact h_sum1.congr_fun fun u ↦ by rw [h_elem_eq u, integral_congr_ae (hterm_unit_shift y u)]
    · change HasSum _ ((RayCoset.rayUnitTorsionCard k m : ℕ) • ∫ th, ‖term y th‖ ∂μfull) at h_sum2
      rw [h_val2] at h_sum2
      exact h_sum2.congr_fun fun u ↦ by
        rw [h_elem_eq u]
        exact integral_congr_ae ((hterm_unit_shift y u).mono fun _ h ↦ congrArg norm h)
  have h_summ_a_norm : Summable (fun a : GoodIdeals ↦
      ((RayCoset.U k m).index : ℝ) * ((RayCoset.rayUnitTorsionCard k m : ℝ) *
        ‖RayParity.κδ k δ (s.re : ℂ)‖ * (‖η a.val‖ * (a.val.absNorm : ℝ) ^ (-s.re)))) := by
    have hbase : Summable (fun a : GoodIdeals ↦ (a.val.absNorm : ℝ) ^ (-s.re)) :=
      (New.summable_absNorm_rpow (K := k) hs).comp_injective Subtype.val_injective
    refine (hbase.mul_left (((RayCoset.U k m).index : ℝ) *
      (RayCoset.rayUnitTorsionCard k m : ℝ) * ‖RayParity.κδ k δ (s.re : ℂ)‖)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun a ↦ ?_
    have hη_le : ‖η a.val‖ ≤ 1 := by
      by_cases h0 : η a.val = 0
      · simp [h0]
      · have hnot : ¬ (a.val = ⊥ ∨ a.val ⊔ m ≠ ⊤) := fun hbad ↦ h0 ((η.eq_zero_iff' _).2 hbad)
        push Not at hnot
        exact le_of_eq (rayClassCharacter_norm_eq_one hm η _ hnot.1 hnot.2)
    have h1 : ‖η a.val‖ * (a.val.absNorm : ℝ) ^ (-s.re) ≤ (a.val.absNorm : ℝ) ^ (-s.re) := by
      calc ‖η a.val‖ * (a.val.absNorm : ℝ) ^ (-s.re)
        _ ≤ 1 * (a.val.absNorm : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right hη_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = (a.val.absNorm : ℝ) ^ (-s.re) := one_mul _
    calc ((RayCoset.U k m).index : ℝ) * ((RayCoset.rayUnitTorsionCard k m : ℝ) *
          ‖RayParity.κδ k δ (s.re : ℂ)‖ * (‖η a.val‖ * (a.val.absNorm : ℝ) ^ (-s.re)))
      _ = (((RayCoset.U k m).index : ℝ) * (RayCoset.rayUnitTorsionCard k m : ℝ) *
            ‖RayParity.κδ k δ (s.re : ℂ)‖) * (‖η a.val‖ * (a.val.absNorm : ℝ) ^ (-s.re)) := by ring
      _ ≤ (((RayCoset.U k m).index : ℝ) * (RayCoset.rayUnitTorsionCard k m : ℝ) *
            ‖RayParity.κδ k δ (s.re : ℂ)‖) * (a.val.absNorm : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
  have h_summ_norm_param : Summable (fun p : GoodIdeals × ((𝓞 k)ˣ ⧸ RayCoset.U k m) × RayCoset.U k m ↦
      ∫ th, ‖term (elemParam p).1 th‖ ∂μB) := by
    rw [summable_prod_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)]
    refine ⟨fun a ↦ ?_, ?_⟩
    · rw [summable_prod_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)]
      refine ⟨fun q ↦ (horbit a q).2.summable, (hasSum_fintype _).summable⟩
    · refine h_summ_a_norm.congr fun a ↦ ?_
      have h_inner_summ : Summable (fun p : ((𝓞 k)ˣ ⧸ RayCoset.U k m) × RayCoset.U k m ↦
          ∫ th, ‖term (elemParam (a, p)).1 th‖ ∂μB) :=
        (summable_prod_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)).2
          ⟨fun q ↦ (horbit a q).2.summable, (hasSum_fintype _).summable⟩
      rw [h_inner_summ.tsum_prod' (fun q ↦ (horbit a q).2.summable), tsum_fintype]
      simp_rw [(horbit a _).2.tsum_eq]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      have hcard : (Fintype.card ((𝓞 k)ˣ ⧸ RayCoset.U k m) : ℝ) = ((RayCoset.U k m).index : ℝ) := by
        exact_mod_cast (by rw [← Nat.card_eq_fintype_card]; rfl : Fintype.card ((𝓞 k)ˣ ⧸ RayCoset.U k m) = (RayCoset.U k m).index)
      exact hcard.symm
  have h_summ_norm_all : Summable (fun x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} ↦
      ∫ th, ‖term x th‖ ∂μB) := by
    have h_nz : Summable (fun x : ({x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} | x.val ≠ 0} : Set _) ↦
        ∫ th, ‖term x.1 th‖ ∂μB) :=
      elemParam.summable_iff.1 h_summ_norm_param
    let z0 : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} := ⟨0, (I : FractionalIdeal (𝓞 k)⁰ k).zero_mem⟩
    have hz0_zero : (∫ th, ‖term z0 th‖ ∂μB) = 0 := by
      have h0 : ∀ th, term z0 th = 0 := fun th ↦ by
        simp [term, z0, integralElementIdeal_zero, (η.eq_zero_iff' ⊥).2 (Or.inl rfl)]
      simp [h0]
    exact ((summable_subtype_iff_indicator
      (f := fun x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} ↦ ∫ th, ‖term x th‖ ∂μB)
      (s := {x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} | x.val ≠ 0})).1 h_nz).congr fun x ↦ by
        by_cases hx : x.val = 0
        · have hx0 : x = z0 := Subtype.ext hx
          rw [hx0, Set.indicator_of_notMem (by simp [z0]), hz0_zero]
        · rw [Set.indicator_of_mem hx]
  have h_term_int (x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}) : Integrable (term x) μB := by
    by_cases hx : x.val = 0
    · have h0 : term x = 0 := funext fun th ↦ by
        have hx0 : x = ⟨0, (I : FractionalIdeal (𝓞 k)⁰ k).zero_mem⟩ := Subtype.ext hx
        rw [hx0]; simp [term, integralElementIdeal_zero, (η.eq_zero_iff' ⊥).2 (Or.inl rfl)]
      rw [h0]; exact integrable_zero _ _ _
    · obtain ⟨hf_int, _, _⟩ := single_element_full_mellin I δ hx hs0
      have h_eq : term x = fun th ↦ (η (Theta.integralElementIdeal I x) * realSignProd k δ x.val) *
          ((th.1 : ℂ) ^ s * RayParity.gδ k δ (RayParity.Q k (RayParity.OrbitSlabMellin.q th)
            (c • Theta.traceEmbedding k x.val))) := by
        funext th; simp only [term]; ring
      rw [h_eq]
      exact (hf_int.const_mul _).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have h_lintegral_lt_top : (∑' x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)},
      ∫⁻ th, ‖term x th‖ₑ ∂μB) < ⊤ := by
    have h_eq (x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}) :
        (∫⁻ th, ‖term x th‖ₑ ∂μB) = ENNReal.ofReal (∫ th, ‖term x th‖ ∂μB) :=
      (ofReal_integral_norm_eq_lintegral_eNorm (h_term_int x)).symm
    simp_rw [h_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) h_summ_norm_all]
    exact ENNReal.ofReal_lt_top
  have h_tsum_int : Integrable (fun th ↦ ∑' x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}, term x th) μB :=
    ⟨AEStronglyMeasurable.tsum (fun x ↦ (h_term_int x).aestronglyMeasurable),
      (lintegral_mono fun th ↦ eNorm_tsum_le_tsum_eNorm).trans_lt
        (by rw [lintegral_tsum (fun x ↦ (h_term_int x).aestronglyMeasurable.eNorm)]; exact h_lintegral_lt_top)⟩
  have h_int_tsum_val : (∫ th, (∑' x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}, term x th) ∂μB) =
      (((RayCoset.U k m).index * RayCoset.rayUnitTorsionCard k m : ℕ) : ℂ) *
        (RayParity.κδ k δ s * ∑' a : Ideal (𝓞 k),
          if ha : a ≠ ⊥ then
            if ClassGroup.mk k (rayIdealFractionalIdeal k a ha) = (ClassGroup.mk k I)⁻¹ then
              η a * (a.absNorm : ℂ) ^ (-s)
            else 0
          else 0) := by
    rw [← integral_tsum_of_summable_integral_norm h_term_int h_summ_norm_all]
    let z0 : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} := ⟨0, (I : FractionalIdeal (𝓞 k)⁰ k).zero_mem⟩
    have hz0 : (∫ th, term z0 th ∂μB) = 0 := by
      have h0 : ∀ th, term z0 th = 0 := fun th ↦ by
        simp [term, z0, integralElementIdeal_zero, (η.eq_zero_iff' ⊥).2 (Or.inl rfl)]
      simp [h0]
    have hdrop : (∑' x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}, ∫ th, term x th ∂μB) =
        ∑' x : {x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} // x.val ≠ 0},
          ∫ th, term x.1 th ∂μB := by
      symm
      exact tsum_subtype_eq_of_support_subset
        (s := {x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} | x.val ≠ 0})
        (f := fun x ↦ ∫ th, term x th ∂μB) fun x hx h0 ↦
        hx (by rw [show x = z0 from Subtype.ext h0]; exact hz0)
    rw [hdrop, ← elemParam.tsum_eq]
    have h_summ_param : Summable (fun p : GoodIdeals × ((𝓞 k)ˣ ⧸ RayCoset.U k m) × RayCoset.U k m ↦
        ∫ th, term (elemParam p).1 th ∂μB) :=
      Summable.of_norm (h_summ_norm_param.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun _ ↦ norm_integral_le_integral_norm _)
    rw [h_summ_param.tsum_prod' (fun a ↦ h_summ_param.comp_injective (Prod.mk_right_injective a))]
    have h_inner (a : GoodIdeals) :
        (∑' qu : ((𝓞 k)ˣ ⧸ RayCoset.U k m) × RayCoset.U k m, ∫ th, term (elemParam (a, qu)).1 th ∂μB) =
          (((RayCoset.U k m).index * RayCoset.rayUnitTorsionCard k m : ℕ) : ℂ) *
            RayParity.κδ k δ s * (η a.val * (a.val.absNorm : ℂ) ^ (-s)) := by
      have h_s : Summable (fun qu : ((𝓞 k)ˣ ⧸ RayCoset.U k m) × RayCoset.U k m ↦
          ∫ th, term (elemParam (a, qu)).1 th ∂μB) :=
        h_summ_param.comp_injective (Prod.mk_right_injective a)
      rw [h_s.tsum_prod' (fun q ↦ (horbit a q).1.summable), tsum_fintype]
      simp_rw [(horbit a _).1.tsum_eq]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card ((𝓞 k)ˣ ⧸ RayCoset.U k m) : ℂ) = ((RayCoset.U k m).index : ℂ) := by
        exact_mod_cast (by rw [← Nat.card_eq_fintype_card]; rfl : Fintype.card ((𝓞 k)ˣ ⧸ RayCoset.U k m) = (RayCoset.U k m).index)
      rw [hcard, Nat.cast_mul]; ring
    simp_rw [h_inner, tsum_mul_left]
    rw [mul_assoc]
    congr 2
    change (∑' a : ({a : Ideal (𝓞 k) | ∃ ha : a ≠ ⊥,
        ClassGroup.mk k (rayIdealFractionalIdeal k a ha) = (ClassGroup.mk k I)⁻¹} : Set _),
        η a.val * (a.val.absNorm : ℂ) ^ (-s)) = _
    rw [tsum_subtype (s := {a : Ideal (𝓞 k) | ∃ ha : a ≠ ⊥,
      ClassGroup.mk k (rayIdealFractionalIdeal k a ha) = (ClassGroup.mk k I)⁻¹})
      (f := fun a : Ideal (𝓞 k) ↦ η a * (a.absNorm : ℂ) ^ (-s))]
    refine tsum_congr fun a ↦ ?_
    by_cases ha : a ≠ ⊥
    · by_cases hcls : ClassGroup.mk k (rayIdealFractionalIdeal k a ha) = (ClassGroup.mk k I)⁻¹
      · simp [Set.indicator, ha, hcls]
      · simp [Set.indicator, ha, hcls]
    · simp [Set.indicator, ha]
  have h_ae_radial : (fun t : ℝ ↦ (t : ℂ) ^ s * realWeightedBlock hm η δ I t) =ᵐ[Theta.positiveRadialHaar]
      fun t : ℝ ↦ (((RayCoset.U k m).index * RayCoset.rayUnitTorsionCard k m : ℕ) : ℂ)⁻¹ *
        ∫ h in RayCoset.rayUnitHalfOpenDomain k m hm,
          (∑' x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}, term x (t, h))
          ∂Theta.normalizedLogHaar k := by
    filter_upwards [RayParity.ae_positiveHaar_pos] with t ht
    unfold realWeightedBlock realWeightedIntegrand
    rw [ite_eq_left ht, ← mul_assoc, mul_comm ((t : ℂ) ^ s), mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only
    rw [← tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    have hq : RayParity.OrbitSlabMellin.q (t, h) = RayTheta.q k t h :=
      funext fun v ↦ by simp only [RayParity.OrbitSlabMellin.q, RayTheta.q, one_div]
    dsimp only [term]
    rw [hq]
  have h_int_radial : Integrable (fun t : ℝ ↦ (t : ℂ) ^ s * realWeightedBlock hm η δ I t)
      Theta.positiveRadialHaar :=
    (h_tsum_int.integral_prod_left.const_mul _).congr h_ae_radial.symm
  have h_mconv : MellinConvergent (realWeightedBlock hm η δ I) s := by
    rw [Theta.positiveRadialHaar,
      integrable_withDensity_iff_integrable_smul' (by fun_prop)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h_int_radial
    refine h_int_radial.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht)
    rw [ENNReal.toReal_ofReal (inv_pos.2 ht).le, RCLike.real_smul_eq_coe_mul, smul_eq_mul,
      Complex.cpow_sub s 1 ht0, Complex.cpow_one, div_eq_mul_inv,
      show RCLike.ofReal t⁻¹ = (t : ℂ)⁻¹ from Complex.ofReal_inv t]
    ring
  refine ⟨h_mconv, ?_⟩
  have h_mval : mellin (realWeightedBlock hm η δ I) s =
      ∫ t : ℝ, (t : ℂ) ^ s * realWeightedBlock hm η δ I t ∂Theta.positiveRadialHaar := by
    rw [Theta.positiveRadialHaar,
      integral_withDensity_eq_integral_toReal_smul (by measurability)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    unfold mellin
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht)
    rw [ENNReal.toReal_ofReal (inv_pos.2 ht).le, RCLike.real_smul_eq_coe_mul, smul_eq_mul,
      Complex.cpow_sub s 1 ht0, Complex.cpow_one, div_eq_mul_inv,
      show RCLike.ofReal t⁻¹ = (t : ℂ)⁻¹ from Complex.ofReal_inv t]
    ring
  rw [h_mval, integral_congr_ae h_ae_radial, integral_const_mul]
  have h_fub : (∫ t : ℝ, ∫ h in RayCoset.rayUnitHalfOpenDomain k m hm,
      (∑' x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}, term x (t, h))
      ∂Theta.normalizedLogHaar k ∂Theta.positiveRadialHaar) =
      ∫ th, (∑' x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}, term x th) ∂μB :=
    (integral_prod (fun th ↦ ∑' x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}, term x th) h_tsum_int).symm
  rw [h_fub, h_int_tsum_val]
  have hC_ne : (((RayCoset.U k m).index * RayCoset.rayUnitTorsionCard k m : ℕ) : ℂ) ≠ 0 := by
    have h1 : (RayCoset.U k m).index ≠ 0 := (RayCoset.positiveRayUnits_finiteIndex k m hm).index_ne_zero
    have h2 : RayCoset.rayUnitTorsionCard k m ≠ 0 := (RayCoset.rayUnitTorsionCard_pos k m).ne'
    exact Nat.cast_ne_zero.2 (mul_ne_zero h1 h2)
  rw [inv_mul_cancel_left₀ hC_ne]

/-- Full Mellin calibration for `realThetaSum`: on `1 < s.re`,
`HasMellin (realThetaSum hm η δ) s (RayParity.κδ k δ s * ∑' a, η a * (Nm a)^(-s))`. -/
private theorem hasMellin_realThetaSum {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (δ : Finset (RayCoset.RealPlaces k))
    {s : ℂ} (hs : 1 < s.re) :
    HasMellin (realThetaSum hm η δ) s
      (RayParity.κδ k δ s * ∑' a : Ideal (𝓞 k), η a * (a.absNorm : ℂ) ^ (-s)) := by
  let _ : Fintype (ClassGroup (𝓞 k)) := Fintype.ofFinite _
  have h_each (C : ClassGroup (𝓞 k)) :
      HasMellin (realWeightedBlock hm η δ
        (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k m hm C))) s
        (RayParity.κδ k δ s * ∑' a : Ideal (𝓞 k),
          if ha : a ≠ ⊥ then
            if ClassGroup.mk k (rayIdealFractionalIdeal k a ha) = C then
              η a * (a.absNorm : ℂ) ^ (-s)
            else 0
          else 0) := by
    have h := hasMellin_realWeightedBlock hm η δ
      (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k m hm C)) hs
    rwa [Theta.mk_inverseOrdinaryClassCoprimeRepresentative, inv_inv] at h
  have h_sum_mellin : ∀ (S : Finset (ClassGroup (𝓞 k))),
      HasMellin (fun u ↦ ∑ C ∈ S, realWeightedBlock hm η δ
        (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k m hm C)) u) s
        (∑ C ∈ S, RayParity.κδ k δ s * ∑' a : Ideal (𝓞 k),
          if ha : a ≠ ⊥ then
            if ClassGroup.mk k (rayIdealFractionalIdeal k a ha) = C then
              η a * (a.absNorm : ℂ) ^ (-s)
            else 0
          else 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨?_, ?_⟩
      · change IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • (0 : ℂ)) (Set.Ioi 0) volume
        simp only [smul_zero]
        exact integrableOn_zero
      · change mellin (fun _ : ℝ ↦ (0 : ℂ)) s = 0
        unfold mellin
        simp only [smul_zero, integral_zero]
    | @insert C S hCS ih =>
      simp only [Finset.sum_insert hCS]
      have hadd := hasMellin_add (h_each C).1 ih.1
      rwa [(h_each C).2, ih.2] at hadd
  have h_all := h_sum_mellin Finset.univ
  have h_rhs : (∑ C : ClassGroup (𝓞 k), RayParity.κδ k δ s * ∑' a : Ideal (𝓞 k),
        if ha : a ≠ ⊥ then
          if ClassGroup.mk k (rayIdealFractionalIdeal k a ha) = C then
            η a * (a.absNorm : ℂ) ^ (-s)
          else 0
        else 0) =
      RayParity.κδ k δ s * ∑' a : Ideal (𝓞 k), η a * (a.absNorm : ℂ) ^ (-s) := by
    rw [← Finset.mul_sum]
    congr 1
    have h_summ_C (C : ClassGroup (𝓞 k)) : Summable (fun a : Ideal (𝓞 k) ↦
        if ha : a ≠ ⊥ then
          if ClassGroup.mk k (rayIdealFractionalIdeal k a ha) = C then
            η a * (a.absNorm : ℂ) ^ (-s)
          else 0
        else 0) := by
      refine Summable.of_norm ((New.summable_absNorm_rpow (K := k) hs).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun a ↦ ?_)
      split_ifs with ha hcls
      · rw [norm_mul]
        have hη_le : ‖η a‖ ≤ 1 := by
          by_cases h0 : η a = 0
          · simp [h0]
          · have hnot : ¬ (a = ⊥ ∨ a ⊔ m ≠ ⊤) := fun hbad ↦ h0 ((η.eq_zero_iff' _).2 hbad)
            push Not at hnot
            exact le_of_eq (rayClassCharacter_norm_eq_one hm η _ hnot.1 hnot.2)
        have ha_pos : (0 : ℝ) < a.absNorm :=
          Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 ha))
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos ha_pos, Complex.neg_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ha_pos.le _) hη_le
      · simp [Real.rpow_nonneg (Nat.cast_nonneg _)]
      · simp [Real.rpow_nonneg (Nat.cast_nonneg _)]
    rw [← Summable.tsum_finsetSum (fun C _ ↦ h_summ_C C)]
    refine tsum_congr fun a ↦ ?_
    by_cases ha : a ≠ ⊥
    · simp only [dite_eq_left ha, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · push Not at ha; subst ha; simp [(η.eq_zero_iff' ⊥).2 (Or.inl rfl)]
  rw [h_rhs] at h_all
  exact h_all

/-- Continuity of `New.heckeWeight a` on `(0, ∞)` for every nonempty parity list `a`. -/
private lemma continuousOn_heckeWeight : ∀ {a : List (Fin 2)}, a ≠ [] →
    ContinuousOn (New.heckeWeight a) (Set.Ioi 0)
  | [], h => (h rfl).elim
  | [j], _ => by
      change ContinuousOn (New.gaussianMonomial j) (Set.Ioi 0)
      exact (by unfold New.gaussianMonomial; fun_prop : Continuous (New.gaussianMonomial j)).continuousOn
  | j :: j' :: l, _ => by
      change ContinuousOn (New.multConv (New.gaussianMonomial j) (New.heckeWeight (j' :: l))) (Set.Ioi 0)
      intro y₀ hy₀
      have hy₀_pos : 0 < y₀ := hy₀
      obtain ⟨C₁, hC₁, hW₁⟩ := New.exists_heckeWeight_le_rpow (a := [j]) (List.cons_ne_nil _ _) (B := 1) one_pos
      obtain ⟨C₂, hC₂, hW₂⟩ := New.exists_heckeWeight_le_rpow (a := j' :: l) (List.cons_ne_nil _ _) (B := 2) two_pos
      obtain ⟨C₃, hC₃, hW₃⟩ := New.exists_heckeWeight_le_rpow (a := j' :: l) (List.cons_ne_nil _ _) (B := 1 / 2) (by norm_num)
      let bound' (t : ℝ) : ℝ :=
        if t ≤ 1 then (C₁ * (y₀ / 2) ^ (-1 : ℝ)) * C₃ * t ^ (-1 / 2 : ℝ)
        else (C₁ * (y₀ / 2) ^ (-1 : ℝ)) * C₂ * t ^ (-2 : ℝ)
      have hbound_int : IntegrableOn bound' (Set.Ioi 0) := by
        have hsplit : (Set.Ioi (0 : ℝ)) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
          ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
          constructor
          · intro ht; rcases le_or_gt t 1 with h | h; exact Or.inl ⟨ht, h⟩; exact Or.inr h
          · rintro (⟨ht, _⟩ | ht); exact ht; linarith
        rw [hsplit]
        refine IntegrableOn.union ?_ ?_
        · have h1 : IntegrableOn (fun t : ℝ ↦ (C₁ * (y₀ / 2) ^ (-1 : ℝ)) * C₃ * t ^ (-1 / 2 : ℝ)) (Set.Ioc 0 1) :=
            (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).1.const_mul _
          exact h1.congr_fun (fun t ht ↦ by simp [bound', ht.2]) measurableSet_Ioc
        · have h2 : IntegrableOn (fun t : ℝ ↦ (C₁ * (y₀ / 2) ^ (-1 : ℝ)) * C₂ * t ^ (-2 : ℝ)) (Set.Ioi 1) :=
            (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
          exact h2.congr_fun (fun t ht ↦ by simp [bound', not_le.2 (Set.mem_Ioi.1 ht)]) measurableSet_Ioi
      have h_cont : ContinuousAt (New.multConv (New.gaussianMonomial j) (New.heckeWeight (j' :: l))) y₀ := by
        refine MeasureTheory.continuousAt_of_dominated (bound := bound')
          (F := fun y t ↦ New.gaussianMonomial j (y / t) * New.heckeWeight (j' :: l) t / t) ?_ ?_ hbound_int ?_
        · filter_upwards [Ioi_mem_nhds hy₀_pos] with y _
          exact (((New.measurable_gaussianMonomial j).comp (measurable_const.div measurable_id)).mul
            (New.measurable_heckeWeight (j' :: l))).div measurable_id |>.aestronglyMeasurable
        · filter_upwards [Ioi_mem_nhds (half_lt_self hy₀_pos)] with y hy
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht_pos : 0 < t := ht
          have hy_pos : 0 < y := (half_pos hy₀_pos).trans hy
          have hdiv_pos : 0 < y / t := div_pos hy_pos ht_pos
          have hgm : New.gaussianMonomial j (y / t) ≤ C₁ * (y / t) ^ (-1 : ℝ) := by
            simpa [New.heckeWeight] using hW₁ (y / t) hdiv_pos
          have hgm2 : New.gaussianMonomial j (y / t) ≤ C₁ * (y₀ / 2) ^ (-1 : ℝ) * t := by
            have hy_inv : y ^ (-1 : ℝ) ≤ (y₀ / 2) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (half_pos hy₀_pos) (le_of_lt hy) (by norm_num)
            calc New.gaussianMonomial j (y / t)
              _ ≤ C₁ * (y / t) ^ (-1 : ℝ) := hgm
              _ = C₁ * y ^ (-1 : ℝ) * t := by
                    rw [Real.div_rpow hy_pos.le ht_pos.le, Real.rpow_neg_one, Real.rpow_neg_one,
                      div_inv_eq_mul]; ring
              _ ≤ C₁ * (y₀ / 2) ^ (-1 : ℝ) * t := by gcongr
          rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (New.gaussianMonomial_nonneg j hdiv_pos.le)
            (New.heckeWeight_nonneg _ ht_pos)) ht_pos.le)]
          by_cases ht1 : t ≤ 1
          · simp only [bound', ite_eq_left ht1]
            have hw := hW₃ t ht_pos
            calc New.gaussianMonomial j (y / t) * New.heckeWeight (j' :: l) t / t
              _ ≤ (C₁ * (y₀ / 2) ^ (-1 : ℝ) * t) * (C₃ * t ^ (-(1 / 2 : ℝ))) / t := by
                    gcongr; exact New.heckeWeight_nonneg _ ht_pos
              _ = C₁ * (y₀ / 2) ^ (-1 : ℝ) * C₃ * t ^ (-1 / 2 : ℝ) := by
                    have : -(1 / 2 : ℝ) = -1 / 2 := by ring
                    rw [this]; field_simp [ht_pos.ne']
          · simp only [bound', ite_eq_right ht1]
            have hw := hW₂ t ht_pos
            calc New.gaussianMonomial j (y / t) * New.heckeWeight (j' :: l) t / t
              _ ≤ (C₁ * (y₀ / 2) ^ (-1 : ℝ) * t) * (C₂ * t ^ (-2 : ℝ)) / t := by
                    gcongr; exact New.heckeWeight_nonneg _ ht_pos
              _ = C₁ * (y₀ / 2) ^ (-1 : ℝ) * C₂ * t ^ (-2 : ℝ) := by field_simp [ht_pos.ne']
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have hgm_c : Continuous (New.gaussianMonomial j) := by unfold New.gaussianMonomial; fun_prop
          exact (((hgm_c.continuousAt.comp (continuousAt_id.div_const t)).mul continuousAt_const).div_const t)
      exact h_cont.continuousWithinAt

omit [NumberField.IsTotallyReal k] in
/-- Continuity of `New.idealThetaSeries k a c` on `(0, ∞)` when `c ⊥ = 0` and `‖c I‖ ≤ 1`. -/
lemma continuousOn_idealThetaSeries {a : List (Fin 2)} (ha : a ≠ [])
    {c : Ideal (𝓞 k) → ℂ} (hc_bot : c ⊥ = 0) (hc_norm : ∀ I, ‖c I‖ ≤ 1) :
    ContinuousOn (New.idealThetaSeries k a c) (Set.Ioi 0) := by
  intro u₀ hu₀
  have hu₀_pos : 0 < u₀ := hu₀
  have h_open : Set.Ioi (u₀ / 2) ∈ 𝓝 u₀ := Ioi_mem_nhds (half_lt_self hu₀_pos)
  obtain ⟨C, hC_pos, hW⟩ := New.exists_heckeWeight_le_rpow ha (B := 2) two_pos
  have h_summ : Summable (fun I : Ideal (𝓞 k) ↦
      C * (u₀ / 2) ^ (-2 : ℝ) * (I.absNorm : ℝ) ^ (-2 : ℝ)) :=
    (New.summable_absNorm_rpow (K := k) (s := 2) one_lt_two).mul_left _
  have h_cont_sub : ContinuousOn (New.idealThetaSeries k a c) (Set.Ioi (u₀ / 2)) := by
    unfold New.idealThetaSeries
    refine continuousOn_tsum
      (f := fun (I : Ideal (𝓞 k)) (u : ℝ) ↦ c I * (New.heckeWeight a ((I.absNorm : ℝ) * u) : ℂ))
      (u := fun I : Ideal (𝓞 k) ↦ C * (u₀ / 2) ^ (-2 : ℝ) * (I.absNorm : ℝ) ^ (-2 : ℝ))
      (fun I ↦ ?_) h_summ fun I u hu ↦ ?_
    · by_cases hI : I = ⊥
      · subst hI
        simpa [hc_bot] using (continuousOn_const (c := (0 : ℂ)) (s := Set.Ioi (u₀ / 2)))
      · have hI_pos : (0 : ℝ) < I.absNorm :=
          Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI))
        refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
        exact (continuousOn_heckeWeight ha).comp (continuousOn_const.mul continuousOn_id)
          fun u hu ↦ mul_pos hI_pos ((half_pos hu₀_pos).trans hu)
    · by_cases hI : I = ⊥
      · subst hI
        simp [hc_bot]
      · have hI_pos : (0 : ℝ) < I.absNorm :=
          Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI))
        have hu_pos : 0 < u := (half_pos hu₀_pos).trans hu
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (New.heckeWeight_nonneg a (mul_pos hI_pos hu_pos))]
        calc ‖c I‖ * New.heckeWeight a ((I.absNorm : ℝ) * u)
          _ ≤ 1 * (C * ((I.absNorm : ℝ) * u) ^ (-2 : ℝ)) :=
                mul_le_mul (hc_norm I) (hW _ (mul_pos hI_pos hu_pos))
                  (New.heckeWeight_nonneg a (mul_pos hI_pos hu_pos)) zero_le_one
          _ = C * u ^ (-2 : ℝ) * (I.absNorm : ℝ) ^ (-2 : ℝ) := by
                rw [one_mul, Real.mul_rpow hI_pos.le hu_pos.le]; ring
          _ ≤ C * (u₀ / 2) ^ (-2 : ℝ) * (I.absNorm : ℝ) ^ (-2 : ℝ) := by
                have h1 : u ^ (-2 : ℝ) ≤ (u₀ / 2) ^ (-2 : ℝ) :=
                  Real.rpow_le_rpow_of_nonpos (half_pos hu₀_pos) (le_of_lt hu) (by norm_num)
                gcongr
  exact (h_cont_sub.continuousAt h_open).continuousWithinAt

/-- Uniqueness of continuous functions on `(0, ∞)` with identical Mellin transform on `Re s = 2`,
proved via Fourier inversion on `u = exp x` (`Continuous.fourierInv_fourier_eq`). -/
private lemma eq_on_Ioi_of_hasMellin_eq_on_two {f g : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hM : ∀ t : ℝ, ∃ M : ℂ, HasMellin f (2 + (t : ℂ) * Complex.I) M ∧
      HasMellin g (2 + (t : ℂ) * Complex.I) M) :
    ∀ u : ℝ, 0 < u → f u = g u := by
  let h : ℝ → ℂ := fun x ↦ ((Real.exp (2 * x) : ℝ) : ℂ) * (f (Real.exp x) - g (Real.exp x))
  have hh_cont : Continuous h := by
    have h1 : Continuous (fun x : ℝ ↦ ((Real.exp (2 * x) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have h2 : Continuous (fun x : ℝ ↦ f (Real.exp x)) :=
      hf_cont.comp_continuous Real.continuous_exp fun x ↦ Real.exp_pos x
    have h3 : Continuous (fun x : ℝ ↦ g (Real.exp x)) :=
      hg_cont.comp_continuous Real.continuous_exp fun x ↦ Real.exp_pos x
    exact h1.mul (h2.sub h3)
  have h_sub_mellin (t : ℝ) : HasMellin (fun u ↦ f u - g u) (2 + (t : ℂ) * Complex.I) 0 := by
    obtain ⟨M, hfM, hgM⟩ := hM t
    have := hasMellin_sub hfM.1 hgM.1
    simpa [hfM.2, hgM.2] using this
  have h_exp_mp : MeasurePreserving Real.exp volume Theta.positiveRadialHaar :=
    ⟨Real.continuous_exp.measurable, RayParity.OrbitSlabMellin.RadialPullback.map_exp_volume_eq⟩
  have h_int_sub (t : ℝ) :
      Integrable (fun u : ℝ ↦ (u : ℂ) ^ (2 + (t : ℂ) * Complex.I) * (f u - g u)) Theta.positiveRadialHaar ∧
      (∫ u : ℝ, (u : ℂ) ^ (2 + (t : ℂ) * Complex.I) * (f u - g u) ∂Theta.positiveRadialHaar) = 0 := by
    have hmc := (h_sub_mellin t).1
    have hm0 := (h_sub_mellin t).2
    have h_int : Integrable (fun u : ℝ ↦ (u : ℂ) ^ (2 + (t : ℂ) * Complex.I) * (f u - g u))
        Theta.positiveRadialHaar := by
      rw [Theta.positiveRadialHaar,
        integrable_withDensity_iff_integrable_smul' (by fun_prop)
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine hmc.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hu)
      rw [ENNReal.toReal_ofReal (inv_pos.2 hu).le, RCLike.real_smul_eq_coe_mul, smul_eq_mul,
        Complex.cpow_sub _ 1 hu0, Complex.cpow_one, div_eq_mul_inv,
        show RCLike.ofReal u⁻¹ = (u : ℂ)⁻¹ from Complex.ofReal_inv u]
      ring
    refine ⟨h_int, ?_⟩
    rw [Theta.positiveRadialHaar,
      integral_withDensity_eq_integral_toReal_smul (by measurability)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have h_eq : (∫ u in Set.Ioi (0 : ℝ), (ENNReal.ofReal u⁻¹).toReal •
        ((u : ℂ) ^ (2 + (t : ℂ) * Complex.I) * (f u - g u))) =
        mellin (fun u ↦ f u - g u) (2 + (t : ℂ) * Complex.I) := by
      unfold mellin
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hu)
      rw [ENNReal.toReal_ofReal (inv_pos.2 hu).le, RCLike.real_smul_eq_coe_mul, smul_eq_mul,
        Complex.cpow_sub _ 1 hu0, Complex.cpow_one, div_eq_mul_inv,
        show RCLike.ofReal u⁻¹ = (u : ℂ)⁻¹ from Complex.ofReal_inv u]
      ring
    rw [h_eq, hm0]
  have hh_int : Integrable h volume := by
    have h0 := h_exp_mp.integrable_comp_of_integrable (h_int_sub 0).1
    refine h0.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [h, Function.comp_apply, Complex.ofReal_zero, zero_mul, add_zero]
    rw [show ((Real.exp x : ℝ) : ℂ) ^ (2 : ℂ) = ((Real.exp (2 * x) : ℝ) : ℂ) by
      rw [Complex.cpow_ofNat, ← Complex.ofReal_pow, ← Real.exp_nat_mul]; simp]
  have hh_fourier : FourierTransform.fourier h = 0 := by
    funext ξ
    rw [Real.fourier_eq', Pi.zero_apply]
    have h_int_ξ := (h_int_sub (-(2 * Real.pi * ξ))).1
    have h_val_ξ := (h_int_sub (-(2 * Real.pi * ξ))).2
    have hm_ξ : AEStronglyMeasurable
        (fun u : ℝ ↦ (u : ℂ) ^ (2 + (-(2 * Real.pi * ξ) : ℝ) * Complex.I) * (f u - g u))
        (Measure.map Real.exp volume) := by
      rw [h_exp_mp.map_eq]; exact h_int_ξ.aestronglyMeasurable
    have h1 : (∫ x : ℝ, ((Real.exp x : ℝ) : ℂ) ^ (2 + (-(2 * Real.pi * ξ) : ℝ) * Complex.I) *
        (f (Real.exp x) - g (Real.exp x))) = 0 := by
      rw [← integral_map h_exp_mp.measurable.aemeasurable hm_ξ, h_exp_mp.map_eq, h_val_ξ]
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [h, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos x).ne'),
      ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
    have hexp : Complex.exp (((-2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (2 * x) : ℝ) : ℂ) =
        Complex.exp ((x : ℂ) * (2 + (-(2 * Real.pi * ξ) : ℝ) * Complex.I)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [← mul_assoc, hexp]
  have hh_hat_int : Integrable (FourierTransform.fourier h) volume := by
    rw [hh_fourier]; exact integrable_zero _ _ _
  intro u hu
  have hx := hh_int.fourierInv_fourier_eq hh_hat_int (hh_cont.continuousAt (x := Real.log u))
  have h0 : FourierTransform.fourierInv (FourierTransform.fourier h) (Real.log u) = 0 := by
    rw [Real.fourierInv_eq_fourier_neg, hh_fourier, Real.fourier_eq']
    simp
  rw [h0] at hx
  have h_eval : ((Real.exp (2 * Real.log u) : ℝ) : ℂ) * (f u - g u) = 0 := by
    simpa [h, Real.exp_log hu] using hx.symm
  have hexp_ne : ((Real.exp (2 * Real.log u) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  exact sub_eq_zero.1 ((mul_eq_zero.1 h_eval).resolve_left hexp_ne)

/-- Exact identification `realThetaSum hm η δ u = New.idealThetaSeries k (parityList k δ) η u`
for every `u > 0`, obtained by Mellin calibration + Fourier inversion on `Re s = 2`. -/
private theorem realThetaSum_eq_idealThetaSeries {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (δ : Finset (RayCoset.RealPlaces k))
    {u : ℝ} (hu : 0 < u) :
    realThetaSum hm η δ u = New.idealThetaSeries k (parityList k δ) η u := by
  have hη_bot : η ⊥ = 0 := (η.eq_zero_iff' ⊥).2 (Or.inl rfl)
  have hη_norm (I : Ideal (𝓞 k)) : ‖η I‖ ≤ 1 := by
    by_cases h0 : η I = 0
    · simp [h0]
    · have hnot : ¬ (I = ⊥ ∨ I ⊔ m ≠ ⊤) := fun hbad ↦ h0 ((η.eq_zero_iff' _).2 hbad)
      push Not at hnot
      exact le_of_eq (rayClassCharacter_norm_eq_one hm η _ hnot.1 hnot.2)
  refine eq_on_Ioi_of_hasMellin_eq_on_two
    (continuousOn_realThetaSum hm η δ)
    (continuousOn_idealThetaSeries (parityList_ne_nil k δ) hη_bot hη_norm)
    (fun t ↦ ?_) u hu
  set s : ℂ := 2 + (t : ℂ) * Complex.I
  have hs : 1 < s.re := by simp [s]
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have h1 := hasMellin_realThetaSum hm η δ hs
  have h2 := New.hasMellin_idealThetaSeries k (parityList_ne_nil k δ) hη_bot hη_norm hs
  rw [heckeGamma_parityList_eq_kappa k δ hs0] at h2
  exact ⟨_, h1, h2⟩

end RealThetaMellin

/-! ### Section 4: Shifted Poisson summation and dual conjugacy (`realThetaSum_inv`) -/

section RealThetaPoisson

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma traceConjugation_eq_id (x : NumberField.mixedEmbedding.euclidean.mixedSpace k) :
    Theta.traceConjugation k x = x := by
  have := isEmpty_complexPlaces_of_isTotallyReal k
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply WithLp.ofLp_injective
    funext w
    exact (IsEmpty.false w).elim

private lemma inner_traceEmbedding_eq_trace (x y : k) :
    inner ℝ (Theta.traceEmbedding k x) (Theta.traceEmbedding k y) = Algebra.trace ℚ k (x * y) := by
  have h := Theta.inner_traceEmbedding_traceConjugation k x y
  rwa [traceConjugation_eq_id] at h

private lemma dualLattice_traceIdealLattice_eq (J : (FractionalIdeal (𝓞 k)⁰ k)ˣ) :
    Theta.dualLattice (Theta.traceIdealLattice k J) =
      Theta.traceIdealLattice k (Theta.traceDualIdealUnit k J) := by
  rw [Theta.dualLattice_traceIdealLattice]
  ext v
  simp only [Theta.conjugateTraceIdealLattice, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change Theta.traceConjugation k y ∈ _
    rwa [traceConjugation_eq_id]
  · intro hv
    exact ⟨v, hv, traceConjugation_eq_id v⟩

private lemma Q_smul_eq (q : NumberField.InfinitePlace k → ℝ) (c : ℝ)
    (x : NumberField.mixedEmbedding.euclidean.mixedSpace k) :
    RayParity.Q k q (c • x) = RayParity.Q k (fun v ↦ c * q v) x := by
  apply (Theta.traceToMixed k).injective
  simp only [RayParity.Q, ContinuousLinearEquiv.apply_symm_apply, map_smul]
  apply Prod.ext
  · funext v
    simp only [Prod.fst_mul, Prod.smul_fst, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
      NumberField.mixedEmbedding.mixedSpaceOfRealSpace, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
    ring
  · funext v
    exact ((isEmpty_complexPlaces_of_isTotallyReal k).false v).elim

omit [NumberField.IsTotallyReal k] in
private lemma J_const_mul (c : ℝ) (q : NumberField.InfinitePlace k → ℝ) :
    RayParity.J k (fun v ↦ c * q v) = c ^ Module.finrank ℚ k * RayParity.J k q := by
  unfold RayParity.J
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [NumberField.InfinitePlace.sum_mult_eq (K := k)]

/-- Shifted Poisson summation for `Theta.traceIdealLattice k J` over a totally real field `k`. -/
private lemma poisson_traceIdealLattice (J : (FractionalIdeal (𝓞 k)⁰ k)ˣ)
    (δ : Finset (RayCoset.RealPlaces k)) (c : ℝ) (hc : 0 < c)
    (q : NumberField.InfinitePlace k → ℝ) (hq : ∀ v, 0 < q v) (r : k) :
    Summable (fun ℓ : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)} ↦
      ‖RayParity.gδ k δ (RayParity.Q k q (c • Theta.traceEmbedding k (r + ℓ.val)))‖) ∧
    Summable (fun β : {x : k // x ∈ (Theta.traceDualIdealUnit k J : FractionalIdeal (𝓞 k)⁰ k)} ↦
      ‖Complex.exp ((2 * Real.pi : ℝ) * Complex.I * ((Algebra.trace ℚ k (β.val * r) : ℚ) : ℂ)) *
        RayParity.gδ k δ (RayParity.Q k (fun v ↦ (q v)⁻¹) (c⁻¹ • Theta.traceEmbedding k β.val))‖) ∧
    (∑' ℓ : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)},
        RayParity.gδ k δ (RayParity.Q k q (c • Theta.traceEmbedding k (r + ℓ.val)))) =
      (((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 k)⁰ k) : ℝ) *
          Real.sqrt |(NumberField.discr k : ℝ)| * c ^ Module.finrank ℚ k * RayParity.J k q : ℝ) : ℂ)⁻¹ *
        RayParity.εδ k δ *
        ∑' β : {x : k // x ∈ (Theta.traceDualIdealUnit k J : FractionalIdeal (𝓞 k)⁰ k)},
          Complex.exp ((2 * Real.pi : ℝ) * Complex.I * ((Algebra.trace ℚ k (β.val * r) : ℚ) : ℂ)) *
            RayParity.gδ k δ (RayParity.Q k (fun v ↦ (q v)⁻¹) (c⁻¹ • Theta.traceEmbedding k β.val)) := by
  let L := Theta.traceIdealLattice k J
  let Ldual := Theta.traceIdealLattice k (Theta.traceDualIdealUnit k J)
  have hP := RayParity.ShiftedPoisson.poisson k L δ (fun v ↦ c * q v)
    (fun v ↦ mul_pos hc (hq v)) (Theta.traceEmbedding k r)
  let embJ : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)} ≃ L :=
    Equiv.ofBijective (fun x ↦ ⟨Theta.traceEmbedding k x.val,
      (Theta.traceEmbedding_mem_traceIdealLattice k J).2 x.property⟩) ⟨by
      intro x y h
      apply Subtype.ext
      have h1 : Theta.traceEmbedding k x.val = Theta.traceEmbedding k y.val := congrArg Subtype.val h
      apply NumberField.mixedEmbedding_injective k
      simpa [Theta.traceEmbedding] using congrArg (Theta.traceToMixed k) h1,
      fun y ↦ by
        obtain ⟨x, hx, hxy⟩ := Theta.exists_traceEmbedding_eq_of_mem_traceIdealLattice k J y.property
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let embDual : {x : k // x ∈ (Theta.traceDualIdealUnit k J : FractionalIdeal (𝓞 k)⁰ k)} ≃
      Theta.dualLattice L :=
    Equiv.ofBijective (fun x ↦ ⟨Theta.traceEmbedding k x.val, by
      rw [dualLattice_traceIdealLattice_eq]
      exact (Theta.traceEmbedding_mem_traceIdealLattice k (Theta.traceDualIdealUnit k J)).2 x.property⟩) ⟨by
      intro x y h
      apply Subtype.ext
      have h1 : Theta.traceEmbedding k x.val = Theta.traceEmbedding k y.val := congrArg Subtype.val h
      apply NumberField.mixedEmbedding_injective k
      simpa [Theta.traceEmbedding] using congrArg (Theta.traceToMixed k) h1,
      fun y ↦ by
        have hy : y.val ∈ Ldual := by dsimp only [Ldual]; rw [← dualLattice_traceIdealLattice_eq]; exact y.property
        obtain ⟨x, hx, hxy⟩ :=
          Theta.exists_traceEmbedding_eq_of_mem_traceIdealLattice k (Theta.traceDualIdealUnit k J) hy
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have hterm_primal (ℓ : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)}) :
      RayParity.gδ k δ (RayParity.Q k q (c • Theta.traceEmbedding k (r + ℓ.val))) =
        RayParity.gδ k δ (RayParity.Q k (fun v ↦ c * q v)
          (Theta.traceEmbedding k r + (embJ ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k))) := by
    rw [Q_smul_eq]
    have hadd : Theta.traceEmbedding k (r + ℓ.val) =
        Theta.traceEmbedding k r + Theta.traceEmbedding k ℓ.val := by
      simp only [Theta.traceEmbedding, map_add]
    rw [hadd]; rfl
  have hterm_dual (β : {x : k // x ∈ (Theta.traceDualIdealUnit k J : FractionalIdeal (𝓞 k)⁰ k)}) :
      Complex.exp ((2 * Real.pi : ℝ) * Complex.I * ((Algebra.trace ℚ k (β.val * r) : ℚ) : ℂ)) *
        RayParity.gδ k δ (RayParity.Q k (fun v ↦ (q v)⁻¹) (c⁻¹ • Theta.traceEmbedding k β.val)) =
      Complex.exp (2 * Real.pi * Complex.I *
          (inner ℝ (embDual β : NumberField.mixedEmbedding.euclidean.mixedSpace k)
            (Theta.traceEmbedding k r) : ℂ)) *
        RayParity.gδ k δ (RayParity.Q k (fun v ↦ (c * q v)⁻¹)
          (embDual β : NumberField.mixedEmbedding.euclidean.mixedSpace k)) := by
    have hinner : (inner ℝ (embDual β : NumberField.mixedEmbedding.euclidean.mixedSpace k)
        (Theta.traceEmbedding k r) : ℂ) = ((Algebra.trace ℚ k (β.val * r) : ℚ) : ℂ) := by
      change (inner ℝ (Theta.traceEmbedding k β.val) (Theta.traceEmbedding k r) : ℂ) = _
      rw [inner_traceEmbedding_eq_trace]
      simp
    rw [hinner, Q_smul_eq]
    have hq_inv : (fun v ↦ c⁻¹ * (q v)⁻¹) = (fun v ↦ (c * q v)⁻¹) :=
      funext fun v ↦ (mul_inv c (q v)).symm
    rw [hq_inv]
    exact congrArg (· * _) (congrArg Complex.exp (by push_cast; ring))
  refine ⟨?_, ?_, ?_⟩
  · exact (embJ.summable_iff.2 hP.1).congr fun ℓ ↦ congrArg norm (hterm_primal ℓ).symm
  · exact (embDual.summable_iff.2 hP.2.1).congr fun β ↦ congrArg norm (hterm_dual β).symm
  · have h_lhs : (∑' ℓ : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)},
        RayParity.gδ k δ (RayParity.Q k q (c • Theta.traceEmbedding k (r + ℓ.val)))) =
        ∑' ℓ : L, RayParity.gδ k δ (RayParity.Q k (fun v ↦ c * q v)
          (Theta.traceEmbedding k r + (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k))) := by
      rw [← embJ.tsum_eq]
      exact tsum_congr hterm_primal
    have h_rhs : (∑' β : {x : k // x ∈ (Theta.traceDualIdealUnit k J : FractionalIdeal (𝓞 k)⁰ k)},
        Complex.exp ((2 * Real.pi : ℝ) * Complex.I * ((Algebra.trace ℚ k (β.val * r) : ℚ) : ℂ)) *
          RayParity.gδ k δ (RayParity.Q k (fun v ↦ (q v)⁻¹) (c⁻¹ • Theta.traceEmbedding k β.val))) =
        ∑' ξ : Theta.dualLattice L,
          Complex.exp (2 * Real.pi * Complex.I *
            (inner ℝ (ξ : NumberField.mixedEmbedding.euclidean.mixedSpace k)
              (Theta.traceEmbedding k r) : ℂ)) *
          RayParity.gδ k δ (RayParity.Q k (fun v ↦ (c * q v)⁻¹)
            (ξ : NumberField.mixedEmbedding.euclidean.mixedSpace k)) := by
      rw [← embDual.tsum_eq]
      exact tsum_congr hterm_dual
    rw [h_lhs, h_rhs, hP.2.2.tsum_eq, Theta.covolume_traceIdealLattice, J_const_mul, ← mul_assoc]

/-- The integral different ideal `𝔡_k : Ideal (𝓞 k)` whose fractional ideal is
`(Theta.traceDualIdealUnit k 1)⁻¹`. -/
private lemma exists_differentIdeal (k : Type) [Field k] [NumberField k] :
    ∃ d : Ideal (𝓞 k), d ≠ ⊥ ∧
      (d : FractionalIdeal (𝓞 k)⁰ k) = ((Theta.traceDualIdealUnit k 1 : FractionalIdeal (𝓞 k)⁰ k))⁻¹ := by
  have hle : ((Theta.traceDualIdealUnit k 1 : FractionalIdeal (𝓞 k)⁰ k))⁻¹ ≤ 1 := by
    have h1 : (1 : FractionalIdeal (𝓞 k)⁰ k) ≤ (Theta.traceDualIdealUnit k 1 : FractionalIdeal (𝓞 k)⁰ k) := by
      change (1 : FractionalIdeal (𝓞 k)⁰ k) ≤ FractionalIdeal.dual ℤ ℚ 1
      intro x hx
      rw [FractionalIdeal.mem_dual]
      · intro y hy
        rw [Algebra.traceForm_apply]
        have hxy : x * y ∈ (1 : FractionalIdeal (𝓞 k)⁰ k) := by
          simpa using FractionalIdeal.mul_mem_mul hx hy
        rw [FractionalIdeal.mem_one_iff] at hxy
        obtain ⟨a, ha⟩ := hxy
        rw [← ha]
        have htr : Algebra.trace ℚ k (algebraMap (𝓞 k) k a) = (Algebra.trace ℤ (𝓞 k) a : ℚ) := by
          have h := Algebra.trace_localization ℤ (nonZeroDivisors ℤ) (S := 𝓞 k) (Sₘ := k) (Rₘ := ℚ) a
          simpa using h
        rw [htr]
        exact ⟨Algebra.trace ℤ (𝓞 k) a, rfl⟩
      · exact one_ne_zero
    calc ((Theta.traceDualIdealUnit k 1 : FractionalIdeal (𝓞 k)⁰ k))⁻¹
      _ = ((Theta.traceDualIdealUnit k 1 : FractionalIdeal (𝓞 k)⁰ k))⁻¹ * 1 := (mul_one _).symm
      _ ≤ ((Theta.traceDualIdealUnit k 1 : FractionalIdeal (𝓞 k)⁰ k))⁻¹ *
            (Theta.traceDualIdealUnit k 1 : FractionalIdeal (𝓞 k)⁰ k) :=
            mul_le_mul (le_refl _) h1 bot_le bot_le
      _ = 1 := inv_mul_cancel₀ (Units.ne_zero (Theta.traceDualIdealUnit k 1))
  obtain ⟨d, hd⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hle
  refine ⟨d, ?_, hd⟩
  intro hbot
  rw [hbot, FractionalIdeal.coeIdeal_bot] at hd
  exact inv_ne_zero (Units.ne_zero (Theta.traceDualIdealUnit k 1)) hd.symm

omit [NumberField.IsTotallyReal k] in
/-- `realWeightedIntegrand η δ I u` and its `h ↦ -h` reflection are integrable on
`RayCoset.rayUnitHalfOpenDomain k m hm` for every `u > 0`. -/
private lemma integrableOn_realWeightedIntegrand {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (δ : Finset (RayCoset.RealPlaces k))
    (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun h ↦ realWeightedIntegrand η δ I u h)
      (RayCoset.rayUnitHalfOpenDomain k m hm) (Theta.normalizedLogHaar k) ∧
    IntegrableOn (fun h ↦ realWeightedIntegrand η δ I u (-h))
      (RayCoset.rayUnitHalfOpenDomain k m hm) (Theta.normalizedLogHaar k) := by
  let c : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
    (-1 / (Module.finrank ℚ k : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (fractionalIdeal_absNorm_pos I) _
  let L := Theta.traceIdealLattice k I
  let embEquiv : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} ≃ L :=
    Equiv.ofBijective (fun x ↦ ⟨Theta.traceEmbedding k x.val,
      (Theta.traceEmbedding_mem_traceIdealLattice k I).2 x.property⟩) ⟨by
      intro x y h
      apply Subtype.ext
      have h1 : Theta.traceEmbedding k x.val = Theta.traceEmbedding k y.val := congrArg Subtype.val h
      apply NumberField.mixedEmbedding_injective k
      simpa [Theta.traceEmbedding] using congrArg (Theta.traceToMixed k) h1,
      fun y ↦ by
        obtain ⟨x, hx, hxy⟩ := Theta.exists_traceEmbedding_eq_of_mem_traceIdealLattice k I y.property
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let coeff (ℓ : L) : ℂ :=
    η (Theta.integralElementIdeal I (embEquiv.symm ℓ)) *
      realSignProd k δ (embEquiv.symm ℓ).val
  have hcoeff_norm (ℓ : L) : ‖coeff ℓ‖ ≤ 1 := by
    rw [norm_mul]
    have h1 : ‖η (Theta.integralElementIdeal I (embEquiv.symm ℓ))‖ ≤ 1 := by
      by_cases h0 : η (Theta.integralElementIdeal I (embEquiv.symm ℓ)) = 0
      · simp [h0]
      · have hnot : ¬ (Theta.integralElementIdeal I (embEquiv.symm ℓ) = ⊥ ∨
            Theta.integralElementIdeal I (embEquiv.symm ℓ) ⊔ m ≠ ⊤) :=
          fun hbad ↦ h0 ((η.eq_zero_iff' _).2 hbad)
        push Not at hnot
        exact le_of_eq (rayClassCharacter_norm_eq_one hm η _ hnot.1 hnot.2)
    have h2 : ‖realSignProd k δ (embEquiv.symm ℓ).val‖ ≤ 1 := by
      unfold realSignProd
      rw [norm_prod]
      calc (∏ v ∈ δ, ‖(Real.sign (RayCoset.realEmbedding k v (embEquiv.symm ℓ).val) : ℂ)‖)
        _ ≤ ∏ _v ∈ δ, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ by
              rw [Complex.norm_real, Real.norm_eq_abs]
              rcases lt_trichotomy (RayCoset.realEmbedding k v (embEquiv.symm ℓ).val) 0 with h | h | h
              · simp [Real.sign_of_neg h]
              · simp [h]
              · simp [Real.sign_of_pos h]
        _ = 1 := Finset.prod_const_one
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
  obtain ⟨P, C, hP, hC, hb⟩ := thetaParityShapeBounds k δ
    (closure (RayCoset.rayUnitHalfOpenDomain k m hm))
    (RayCoset.isCompact_closure_rayUnitHalfOpenDomain k m hm)
  let A : ℝ := C * u ^ (2 / (Module.finrank ℚ k : ℝ)) * c ^ 2
  have hA : 0 < A := by positivity
  let G (ℓ : L) : ℝ := P * Real.exp (-A * ‖(0 : NumberField.mixedEmbedding.euclidean.mixedSpace k) +
    (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k)‖ ^ 2)
  have hG_summ : Summable G := (summable_shiftedGaussian L 0 hA).mul_left P
  let S := RayCoset.rayUnitHalfOpenDomain k m hm
  let μ := (Theta.normalizedLogHaar k).restrict S
  have : IsFiniteMeasure μ := ⟨by
    dsimp [μ]; rw [Measure.restrict_apply_univ]
    exact RayCoset.measure_rayUnitHalfOpenDomain_lt_top k m hm⟩
  have hq_eq (h : RayCoset.logHyperplane k) :
      (fun v : NumberField.InfinitePlace k ↦ u ^ (1 / (Module.finrank ℚ k : ℝ)) * Real.exp (h.val v)) =
        RayTheta.q k u h :=
    funext fun v ↦ by simp only [RayTheta.q, one_div]
  have hbound_pos (h : RayCoset.logHyperplane k) (hh : h ∈ S) (ℓ : L) :
      ‖coeff ℓ * RayParity.gδ k δ (RayParity.Q k (RayTheta.q k u h)
        (c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k)))‖ ≤ G ℓ := by
    rw [norm_mul]
    have h1 := (hb u hu h (subset_closure hh)
      (c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k))).1
    rw [hq_eq h] at h1
    calc ‖coeff ℓ‖ * ‖RayParity.gδ k δ (RayParity.Q k (RayTheta.q k u h)
          (c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k)))‖
      _ ≤ 1 * (P * Real.exp (-C * u ^ (2 / (Module.finrank ℚ k : ℝ)) *
            ‖c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k)‖ ^ 2)) :=
            mul_le_mul (hcoeff_norm ℓ) h1 (norm_nonneg _) zero_le_one
      _ = G ℓ := by
            simp only [one_mul, G, zero_add, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow, A]
            congr 2; ring
  have hbound_neg (h : RayCoset.logHyperplane k) (hh : h ∈ S) (ℓ : L) :
      ‖coeff ℓ * RayParity.gδ k δ (RayParity.Q k (RayTheta.q k u (-h))
        (c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k)))‖ ≤ G ℓ := by
    rw [norm_mul]
    have h1 := (hb u hu h (subset_closure hh)
      (c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k))).2
    rw [hq_eq (-h)] at h1
    calc ‖coeff ℓ‖ * ‖RayParity.gδ k δ (RayParity.Q k (RayTheta.q k u (-h))
          (c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k)))‖
      _ ≤ 1 * (P * Real.exp (-C * u ^ (2 / (Module.finrank ℚ k : ℝ)) *
            ‖c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k)‖ ^ 2)) :=
            mul_le_mul (hcoeff_norm ℓ) h1 (norm_nonneg _) zero_le_one
      _ = G ℓ := by
            simp only [one_mul, G, zero_add, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow, A]
            congr 2; ring
  have h_eq (h : RayCoset.logHyperplane k) :
      realWeightedIntegrand η δ I u h = ∑' ℓ : L, coeff ℓ * RayParity.gδ k δ
        (RayParity.Q k (RayTheta.q k u h) (c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k))) := by
    unfold realWeightedIntegrand
    rw [← embEquiv.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    simp only [coeff, Equiv.symm_apply_apply]; rfl
  have hcont_ℓ (ℓ : L) : Continuous (fun h : RayCoset.logHyperplane k ↦
      coeff ℓ * RayParity.gδ k δ (RayParity.Q k (RayTheta.q k u h)
        (c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k)))) := by
    refine continuous_const.mul ?_
    have h1 := continuousOn_univ.1 ((continuousOn_thetaParityShape k δ).comp
      ((continuous_const (y := u)).prodMk (continuous_id.prodMk
        (continuous_const (y := c • (ℓ : NumberField.mixedEmbedding.euclidean.mixedSpace k))))).continuousOn
      fun _ _ ↦ hu)
    exact h1.congr fun h ↦ by dsimp only [Function.comp_apply, id_eq]; rw [hq_eq h]
  refine ⟨?_, ?_⟩
  · have hmeas : Measurable (fun h ↦ realWeightedIntegrand η δ I u h) := by
      simp_rw [h_eq]
      exact Measurable.tsum fun ℓ ↦ (hcont_ℓ ℓ).measurable
    refine (integrable_const (μ := μ) (∑' ℓ : L, G ℓ)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (RayCoset.measurableSet_rayUnitHalfOpenDomain k m hm)] with h hh
    rw [h_eq h]
    exact (norm_tsum_le_tsum_norm (hG_summ.of_norm_bounded (hbound_pos h hh)).norm).trans
      ((hG_summ.of_norm_bounded (hbound_pos h hh)).norm.tsum_le_tsum (hbound_pos h hh) hG_summ)
  · have hmeas : Measurable (fun h ↦ realWeightedIntegrand η δ I u (-h)) := by
      simp_rw [h_eq]
      exact Measurable.tsum fun ℓ ↦ ((hcont_ℓ ℓ).comp continuous_neg).measurable
    refine (integrable_const (μ := μ) (∑' ℓ : L, G ℓ)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (RayCoset.measurableSet_rayUnitHalfOpenDomain k m hm)] with h hh
    rw [h_eq (-h)]
    exact (norm_tsum_le_tsum_norm (hG_summ.of_norm_bounded (hbound_neg h hh)).norm).trans
      ((hG_summ.of_norm_bounded (hbound_neg h hh)).norm.tsum_le_tsum (hbound_neg h hh) hG_summ)

/-- The finite Gauss sum in Dasgupta–Kakde, Constant Terms, Definition 4.1,
in coordinates on the inverse different modulo its conductor. A generator
β identifies the trace quotient with O/m; its principal ideal contributes
the ideal b = (β) m d and its archimedean signs. At conductor one the
trace quotient is trivial and the different supplies the indicated value. -/
def narrowRayGaussSum {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (η : RayClassCharacter k m) : ℂ :=
  if h : m = ⊤ then η (exists_differentIdeal k).choose else
    letI : Finite (𝓞 k ⧸ m) := m.finiteQuotientOfFreeOfNeBot hm
    letI : Fintype (𝓞 k ⧸ m) := Fintype.ofFinite _
    let β := (rayTraceQuotientGenerator_exists_coprime_lift m hm h).choose
    let b := (rayTraceQuotientGenerator_exists_coprime_lift m hm h).choose_spec.choose
    let e := rayTraceGeneratorChar m hm (fractionalIdealQuotientMk _ (codifferentFractionalIdeal k) β)
    let χ := (Units.coeHom ℂ).comp (realResidueChar hm h η)
    finiteRingGaussSum e χ * η b * realSignProd k (realSignFinset hm η) β.val

def gaussThetaFactor {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (η : RayClassCharacter k m) : ℂ :=
  let Δ : ℝ := (|NumberField.discr k| : ℤ)
  (Real.sqrt Δ / (Δ * m.absNorm) : ℝ) * RayParity.εδ k (realSignFinset hm η) * narrowRayGaussSum hm η

/-- Dual-conjugacy identity for unramified (`m = ⊤`) non-principal narrow ray-class characters. -/
private lemma realThetaSum_inv_top (hm : (⊤ : Ideal (𝓞 k)) ≠ ⊥)
    (η : RayClassCharacter k ⊤) (hnon : ¬ η.IsPrincipal) :
    ∀ u : ℝ, 0 < u →
      realThetaSum hm η (realSignFinset hm η)
        ((((|NumberField.discr k| : ℤ) : ℝ) * ((⊤ : Ideal (𝓞 k)).absNorm : ℝ)) * u)⁻¹ =
      gaussThetaFactor hm η * ((((|NumberField.discr k| : ℤ) : ℝ) * ((⊤ : Ideal (𝓞 k)).absNorm : ℝ)) * u : ℝ) *
        (starRingEnd ℂ) (realThetaSum hm η (realSignFinset hm η) u) := by
  let _ : Fintype (ClassGroup (𝓞 k)) := Fintype.ofFinite _
  set δ := realSignFinset hm η
  set D : ℝ := ((|NumberField.discr k| : ℤ) : ℝ)
  have hD_pos : 0 < D := by
    dsimp [D]
    exact_mod_cast abs_pos.2 (NumberField.discr_ne_zero k)
  have htop_norm : ((⊤ : Ideal (𝓞 k)).absNorm : ℝ) = 1 := by simp
  let dk := (exists_differentIdeal k).choose
  obtain ⟨hdk_ne,hdk_coe⟩ := (exists_differentIdeal k).choose_spec
  have hη_dk_norm : ‖η dk‖ = 1 := rayClassCharacter_norm_eq_one hm η dk hdk_ne (by simp)
  -- Value of `η(x * I⁻¹) * realSignProd δ x` on `I = (a : FractionalIdeal)` for `x ≠ 0` is `(η a)⁻¹`.
  have hval_primal (a : Ideal (𝓞 k)) (ha : a ≠ ⊥)
      (x : {x : k // x ∈ (rayIdealFractionalIdeal k a ha : FractionalIdeal (𝓞 k)⁰ k)})
      (hx : x.val ≠ 0) :
      η (Theta.integralElementIdeal (rayIdealFractionalIdeal k a ha) x) * realSignProd k δ x.val =
        (η a)⁻¹ := by
    have hx_mem : x.val ∈ (a : FractionalIdeal (𝓞 k)⁰ k) := x.property
    obtain ⟨α, hα_mem, hα_eq⟩ := (FractionalIdeal.mem_coeIdeal _).1 hx_mem
    have hα_ne : α ≠ 0 := fun h0 ↦ hx (by rw [← hα_eq, h0, map_zero])
    have hspan : Ideal.span {α} = Theta.integralElementIdeal (rayIdealFractionalIdeal k a ha) x * a := by
      apply FractionalIdeal.coeIdeal_injective (K := k)
      dsimp only
      rw [FractionalIdeal.coeIdeal_mul, Theta.integralElementIdeal_coe, ← hα_eq,
        FractionalIdeal.coeIdeal_span_singleton, rayIdealFractionalIdeal_coe, mul_assoc,
        inv_mul_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.2 ha), mul_one]
    have hη_span : η (Ideal.span {α}) = realSignProd k δ x.val := by
      rw [rayChar_span_congr_one_eq_realSignProd hm η hα_ne (by simp)]
      change realSignProd k δ (algebraMap (𝓞 k) k α) = realSignProd k δ x.val
      rw [hα_eq]
    rw [hspan, η.map_mul'] at hη_span
    have hη_a_ne : η a ≠ 0 := by
      rw [ne_eq, η.eq_zero_iff']; simp [ha]
    have hsq := realSignProd_mul_self δ hx
    calc η (Theta.integralElementIdeal (rayIdealFractionalIdeal k a ha) x) * realSignProd k δ x.val
      _ = (η (Theta.integralElementIdeal (rayIdealFractionalIdeal k a ha) x) * η a) *
            (η a)⁻¹ * realSignProd k δ x.val := by
              rw [mul_assoc (η _), mul_inv_cancel₀ hη_a_ne, mul_one]
      _ = realSignProd k δ x.val * (η a)⁻¹ * realSignProd k δ x.val := by rw [hη_span]
      _ = (η a)⁻¹ * (realSignProd k δ x.val * realSignProd k δ x.val) := by ring
      _ = (η a)⁻¹ := by rw [hsq, mul_one]
  -- Value of `(η a)⁻¹` on dual lattice `J = traceDualIdealUnit k I`: equals `η dk * star (η (β * J⁻¹)) * realSignProd δ β`.
  have hval_dual (a : Ideal (𝓞 k)) (ha : a ≠ ⊥)
      (β : {x : k // x ∈ (Theta.traceDualIdealUnit k (rayIdealFractionalIdeal k a ha) :
        FractionalIdeal (𝓞 k)⁰ k)}) (hβ : β.val ≠ 0) :
      (η a)⁻¹ = η dk * ((conjugateRayCharacter η)
        (Theta.integralElementIdeal (Theta.traceDualIdealUnit k (rayIdealFractionalIdeal k a ha)) β) *
        realSignProd k δ β.val) := by
    let I := rayIdealFractionalIdeal k a ha
    let J := Theta.traceDualIdealUnit k I
    obtain ⟨y, z, hz_mem, hyz⟩ := IsFractionRing.div_surjective (A := 𝓞 k) β.val
    have hz_ne : z ≠ 0 := nonZeroDivisors.ne_zero hz_mem
    have hz_k : (z : k) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hz_ne
    have hy_ne : y ≠ 0 := fun h0 ↦ hβ (by rw [← hyz, h0, map_zero, zero_div])
    have hJ_inv : (J : FractionalIdeal (𝓞 k)⁰ k)⁻¹ =
        (dk : FractionalIdeal (𝓞 k)⁰ k) * (a : FractionalIdeal (𝓞 k)⁰ k) := by
      have h1 : (J : FractionalIdeal (𝓞 k)⁰ k) =
          (Theta.traceDualIdealUnit k 1 : FractionalIdeal (𝓞 k)⁰ k) * (I : FractionalIdeal (𝓞 k)⁰ k)⁻¹ :=
        Theta.coe_traceDualIdealUnit_eq_dual_one_mul_inv k I
      rw [h1, mul_inv_rev, inv_inv, hdk_coe, mul_comm, rayIdealFractionalIdeal_coe]
    have hideal : Ideal.span {y} * dk * a = Ideal.span {z} * Theta.integralElementIdeal J β := by
      apply FractionalIdeal.coeIdeal_injective (K := k)
      dsimp only
      simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
      rw [Theta.integralElementIdeal_coe, hJ_inv, ← hyz, div_eq_mul_inv,
        map_mul (FractionalIdeal.spanSingleton (𝓞 k)⁰), ← FractionalIdeal.spanSingleton_inv]
      have hz_span : FractionalIdeal.spanSingleton (𝓞 k)⁰ (z : k) ≠ 0 :=
        FractionalIdeal.spanSingleton_ne_zero_iff.2 hz_k
      calc FractionalIdeal.spanSingleton (𝓞 k)⁰ (y : k) * (dk : FractionalIdeal (𝓞 k)⁰ k) *
            (a : FractionalIdeal (𝓞 k)⁰ k)
        _ = (FractionalIdeal.spanSingleton (𝓞 k)⁰ (z : k) *
              (FractionalIdeal.spanSingleton (𝓞 k)⁰ (z : k))⁻¹) *
              (FractionalIdeal.spanSingleton (𝓞 k)⁰ (y : k) *
                ((dk : FractionalIdeal (𝓞 k)⁰ k) * (a : FractionalIdeal (𝓞 k)⁰ k))) := by
              rw [mul_inv_cancel₀ hz_span, one_mul, mul_assoc]
        _ = FractionalIdeal.spanSingleton (𝓞 k)⁰ (z : k) *
              (FractionalIdeal.spanSingleton (𝓞 k)⁰ (y : k) *
                (FractionalIdeal.spanSingleton (𝓞 k)⁰ (z : k))⁻¹ *
                ((dk : FractionalIdeal (𝓞 k)⁰ k) * (a : FractionalIdeal (𝓞 k)⁰ k))) := by
              ac_rfl
    have hη_eq : realSignProd k δ (y : k) * η dk * η a =
        realSignProd k δ (z : k) * η (Theta.integralElementIdeal J β) := by
      have h1 := congrArg η hideal
      rw [η.map_mul', η.map_mul', η.map_mul',
        rayChar_span_congr_one_eq_realSignProd hm η hy_ne (by simp),
        rayChar_span_congr_one_eq_realSignProd hm η hz_ne (by simp)] at h1
      exact h1
    have hs_β : realSignProd k δ β.val = realSignProd k δ (y : k) * realSignProd k δ (z : k) := by
      rw [← hyz, div_eq_mul_inv, realSignProd_mul, realSignProd_inv]
    have hη_rel : η (Theta.integralElementIdeal J β) * realSignProd k δ β.val = η dk * η a := by
      have hsqz := realSignProd_mul_self δ hz_k
      rw [hs_β]
      calc η (Theta.integralElementIdeal J β) * (realSignProd k δ (y : k) * realSignProd k δ (z : k))
        _ = (realSignProd k δ (z : k) * η (Theta.integralElementIdeal J β)) * realSignProd k δ (y : k) := by
              ring
        _ = (realSignProd k δ (y : k) * η dk * η a) * realSignProd k δ (y : k) := by rw [← hη_eq]
        _ = (η dk * η a) * (realSignProd k δ (y : k) * realSignProd k δ (y : k)) := by ring
        _ = η dk * η a := by
              rw [realSignProd_mul_self δ (RingOfIntegers.coe_ne_zero_iff.2 hy_ne), mul_one]
    have hconj := congrArg (starRingEnd ℂ) hη_rel
    rw [map_mul, map_mul, realSignProd_conj] at hconj
    have hηa_norm : ‖η a‖ = 1 := rayClassCharacter_norm_eq_one hm η a ha (by simp)
    rw [← RCLike.inv_eq_conj hη_dk_norm, ← RCLike.inv_eq_conj hηa_norm] at hconj
    have hdk_ne0 : η dk ≠ 0 := norm_ne_zero_iff.1 (by rw [hη_dk_norm]; exact one_ne_zero)
    change (η a)⁻¹ = η dk * ((starRingEnd ℂ) (η (Theta.integralElementIdeal J β)) * realSignProd k δ β.val)
    rw [hconj, ← mul_assoc, mul_inv_cancel₀ hdk_ne0, one_mul]
  -- Zero-mode cancellation when `δ = ∅`: `∑ C, (η a_C)⁻¹ = 0`.
  have hsum_inv_zero (hδ : δ = ∅) :
      (∑ C : ClassGroup (𝓞 k),
        (η (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C : Ideal (𝓞 k)))⁻¹) = 0 := by
    have htriv_span : ∀ α : 𝓞 k, α ≠ 0 → η (Ideal.span {α}) = 1 := fun α hα ↦ by
      rw [rayChar_span_congr_one_eq_realSignProd hm η hα (by simp), show realSignFinset hm η = ∅ from hδ,
        realSignProd_empty]
    -- Show `C ↦ η(a_C)` is a nontrivial homomorphism `ClassGroup (𝓞 k) →* ℂˣ`.
    have h_desc (a b : Ideal (𝓞 k)) (ha : a ≠ ⊥) (hb : b ≠ ⊥)
        (hcls : ClassGroup.mk k (rayIdealFractionalIdeal k a ha) =
          ClassGroup.mk k (rayIdealFractionalIdeal k b hb)) : η a = η b := by
      have h1 : (ClassGroup.equiv k) (ClassGroup.mk k (rayIdealFractionalIdeal k a ha)) =
          (ClassGroup.equiv k) (ClassGroup.mk k (rayIdealFractionalIdeal k b hb)) :=
        congrArg (ClassGroup.equiv k) hcls
      simp only [ClassGroup.equiv_mk, QuotientGroup.mk'_eq_mk', MonoidHom.mem_range] at h1
      obtain ⟨_, ⟨γ, rfl⟩, hγ⟩ := h1
      have hcoe : (b : FractionalIdeal (𝓞 k)⁰ k) =
          FractionalIdeal.spanSingleton (𝓞 k)⁰ (γ : k) * (a : FractionalIdeal (𝓞 k)⁰ k) := by
        have hv := congrArg (fun u : (FractionalIdeal (𝓞 k)⁰ k)ˣ ↦ (u : FractionalIdeal (𝓞 k)⁰ k)) hγ
        simpa [mul_comm] using hv.symm
      obtain ⟨y, z, hz_mem, hyz⟩ := IsFractionRing.div_surjective (A := 𝓞 k) (γ : k)
      have hz_ne : z ≠ 0 := nonZeroDivisors.ne_zero hz_mem
      have hy_ne : y ≠ 0 := fun h0 ↦ Units.ne_zero γ (by rw [← hyz, h0, map_zero, zero_div])
      have hideal : Ideal.span {z} * b = Ideal.span {y} * a := by
        apply FractionalIdeal.coeIdeal_injective (K := k)
        dsimp only
        simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
        rw [hcoe, ← hyz, div_eq_mul_inv, map_mul (FractionalIdeal.spanSingleton (𝓞 k)⁰),
          ← FractionalIdeal.spanSingleton_inv]
        have hz_span : FractionalIdeal.spanSingleton (𝓞 k)⁰ (z : k) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 hz_ne)
        calc FractionalIdeal.spanSingleton (𝓞 k)⁰ (z : k) *
              (FractionalIdeal.spanSingleton (𝓞 k)⁰ (y : k) *
                (FractionalIdeal.spanSingleton (𝓞 k)⁰ (z : k))⁻¹ *
                (a : FractionalIdeal (𝓞 k)⁰ k))
          _ = (FractionalIdeal.spanSingleton (𝓞 k)⁰ (z : k) *
                (FractionalIdeal.spanSingleton (𝓞 k)⁰ (z : k))⁻¹) *
                (FractionalIdeal.spanSingleton (𝓞 k)⁰ (y : k) * (a : FractionalIdeal (𝓞 k)⁰ k)) := by
                ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ hz_span, one_mul]
      have hη_eq := congrArg η hideal
      rw [η.map_mul', η.map_mul', htriv_span z hz_ne, htriv_span y hy_ne, one_mul, one_mul] at hη_eq
      exact hη_eq.symm
    let ψ : ClassGroup (𝓞 k) →* ℂ :=
      { toFun := fun C ↦ (η (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C : Ideal (𝓞 k)))⁻¹
        map_one' := by
          have ha := nonZeroDivisors.ne_zero (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm 1).property
          have hcls : ClassGroup.mk k (rayIdealFractionalIdeal k
              (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm 1 : Ideal (𝓞 k)) ha) =
              ClassGroup.mk k (rayIdealFractionalIdeal k ⊤ top_ne_bot) := by
            have h1 := Theta.mk_inverseOrdinaryClassCoprimeRepresentative k ⊤ hm 1
            rw [inv_one] at h1
            have h2 : rayIdealFractionalIdeal k ⊤ top_ne_bot = 1 := Units.ext (by simp)
            rw [h2, map_one]
            exact h1
          rw [h_desc _ ⊤ ha top_ne_bot hcls, η.map_top', inv_one]
        map_mul' := fun C₁ C₂ ↦ by
          let a₁ := (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C₁ : Ideal (𝓞 k))
          let a₂ := (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C₂ : Ideal (𝓞 k))
          let a₁₂ := (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm (C₁ * C₂) : Ideal (𝓞 k))
          have ha₁ : a₁ ≠ ⊥ := nonZeroDivisors.ne_zero (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C₁).property
          have ha₂ : a₂ ≠ ⊥ := nonZeroDivisors.ne_zero (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C₂).property
          have ha₁₂ : a₁₂ ≠ ⊥ := nonZeroDivisors.ne_zero (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm (C₁ * C₂)).property
          have hcls : ClassGroup.mk k (rayIdealFractionalIdeal k a₁₂ ha₁₂) =
              ClassGroup.mk k (rayIdealFractionalIdeal k (a₁ * a₂) (mul_ne_zero ha₁ ha₂)) := by
            have hm1 : rayIdealFractionalIdeal k (a₁ * a₂) (mul_ne_zero ha₁ ha₂) =
                rayIdealFractionalIdeal k a₁ ha₁ * rayIdealFractionalIdeal k a₂ ha₂ :=
              Units.ext (by simp [FractionalIdeal.coeIdeal_mul])
            rw [hm1, map_mul]
            change ClassGroup.mk k (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm (C₁ * C₂))) =
              ClassGroup.mk k (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C₁)) *
              ClassGroup.mk k (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C₂))
            rw [Theta.mk_inverseOrdinaryClassCoprimeRepresentative,
              Theta.mk_inverseOrdinaryClassCoprimeRepresentative,
              Theta.mk_inverseOrdinaryClassCoprimeRepresentative, mul_inv]
          rw [h_desc a₁₂ (a₁ * a₂) ha₁₂ (mul_ne_zero ha₁ ha₂) hcls, η.map_mul', mul_inv] }
    have hψ_ne : ψ ≠ 1 := by
      intro h1
      apply hnon
      intro I hI _
      let C := (ClassGroup.mk k (rayIdealFractionalIdeal k I hI))⁻¹
      let aC := (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C : Ideal (𝓞 k))
      have haC : aC ≠ ⊥ := nonZeroDivisors.ne_zero (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C).property
      have hcls : ClassGroup.mk k (rayIdealFractionalIdeal k I hI) =
          ClassGroup.mk k (rayIdealFractionalIdeal k aC haC) := by
        change ClassGroup.mk k (rayIdealFractionalIdeal k I hI) =
          ClassGroup.mk k (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C))
        rw [Theta.mk_inverseOrdinaryClassCoprimeRepresentative, inv_inv]
      have hval := DFunLike.congr_fun h1 C
      change (η aC)⁻¹ = 1 at hval
      rw [h_desc I aC hI haC hcls, inv_eq_one.1 hval]
    obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ClassGroup (𝓞 k), ψ C₀ ≠ 1 := by
      by_contra hall; push Not at hall; exact hψ_ne (MonoidHom.ext hall)
    have hshift : (∑ C : ClassGroup (𝓞 k), ψ C) = ψ C₀ * ∑ C : ClassGroup (𝓞 k), ψ C := by
      rw [Finset.mul_sum]
      exact (Equiv.sum_comp (Equiv.mulLeft C₀) ψ).symm.trans
        (Finset.sum_congr rfl fun C _ ↦ map_mul ψ C₀ C)
    have hprod : (1 - ψ C₀) * (∑ C : ClassGroup (𝓞 k), ψ C) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    exact (mul_eq_zero.1 hprod).resolve_left (sub_ne_zero.2 hC₀.symm)
  -- Assemble the functional equation with `w = (√D)⁻¹ * εδ k δ * η dk`.
  intro u hu
  have hroot : gaussThetaFactor hm η = ((Real.sqrt D : ℝ) : ℂ)⁻¹ * RayParity.εδ k δ * η dk := by
    unfold gaussThetaFactor narrowRayGaussSum
    simp only [htop_norm, mul_one]
    change ((Real.sqrt D / D : ℝ) : ℂ) * _ * _ = _
    rw [show Real.sqrt D / D = (Real.sqrt D)⁻¹ by
      apply (div_eq_iff hD_pos.ne').mpr
      calc
        Real.sqrt D = (Real.sqrt D)⁻¹ * (Real.sqrt D * Real.sqrt D) :=
          (inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hD_pos).ne' _).symm
        _ = _ := by rw [Real.mul_self_sqrt hD_pos.le]]
    push_cast
    rfl
  rw [hroot]
  rw [htop_norm, mul_one]
  -- Pointwise Poisson relation summed over `C : ClassGroup (𝓞 k)` for fixed `h`.
  have h_sum_h (h : RayCoset.logHyperplane k) :
      (∑ C : ClassGroup (𝓞 k),
        realWeightedIntegrand η δ
          (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C))
          (D * u)⁻¹ h) =
      (((Real.sqrt D : ℝ) : ℂ)⁻¹ * RayParity.εδ k δ * η dk) * ((D * u : ℝ) : ℂ) *
        ∑ C : ClassGroup (𝓞 k),
          realWeightedIntegrand (conjugateRayCharacter η) δ
            (Theta.traceDualIdealUnit k
              (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C)))
            u (-h) := by
    have h_each_C (C : ClassGroup (𝓞 k)) :
        let a := Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C
        let I := FractionalIdeal.mk0 k a
        let J := Theta.traceDualIdealUnit k I
        realWeightedIntegrand η δ I (D * u)⁻¹ h =
          ((Real.sqrt D * u : ℝ) : ℂ) * RayParity.εδ k δ * η dk *
            realWeightedIntegrand (conjugateRayCharacter η) δ J u (-h) +
          (η (a : Ideal (𝓞 k)))⁻¹ *
            (((Real.sqrt D * u : ℝ) : ℂ) * RayParity.εδ k δ * RayParity.gδ k δ 0 -
              RayParity.gδ k δ 0) := by
      intro a I J
      have ha : (a : Ideal (𝓞 k)) ≠ ⊥ := nonZeroDivisors.ne_zero a.property
      have hI_eq : I = rayIdealFractionalIdeal k (a : Ideal (𝓞 k)) ha := Units.ext rfl
      set cI : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
        (-1 / (Module.finrank ℚ k : ℝ))
      have hcI_pos : 0 < cI := Real.rpow_pos_of_pos (fractionalIdeal_absNorm_pos I) _
      have hP := poisson_traceIdealLattice I δ cI hcI_pos (RayTheta.q k (D * u)⁻¹ h)
        (fun v ↦ mul_pos (Real.rpow_pos_of_pos (inv_pos.2 (mul_pos hD_pos hu)) _) (Real.exp_pos _)) 0
      -- Pull out `x = 0` from the primal sum.
      let z0 : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} := ⟨0, (I : FractionalIdeal (𝓞 k)⁰ k).zero_mem⟩
      have hQ0 (q : NumberField.InfinitePlace k → ℝ) : RayParity.Q k q 0 = 0 := by simp [RayParity.Q]
      have hprimal_split :
          realWeightedIntegrand η δ I (D * u)⁻¹ h =
            (η (a : Ideal (𝓞 k)))⁻¹ *
              ((∑' x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)},
                  RayParity.gδ k δ (RayParity.Q k (RayTheta.q k (D * u)⁻¹ h) (cI • Theta.traceEmbedding k (0 + x.val)))) -
                RayParity.gδ k δ 0) := by
        have hs_g : Summable (fun x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} ↦
            RayParity.gδ k δ (RayParity.Q k (RayTheta.q k (D * u)⁻¹ h) (cI • Theta.traceEmbedding k (0 + x.val)))) :=
          Summable.of_norm hP.1
        have hz0_val : RayParity.gδ k δ (RayParity.Q k (RayTheta.q k (D * u)⁻¹ h)
            (cI • Theta.traceEmbedding k (0 + z0.val))) = RayParity.gδ k δ 0 := by
          change RayParity.gδ k δ (RayParity.Q k (RayTheta.q k (D * u)⁻¹ h)
            (cI • Theta.traceEmbedding k (0 + 0))) = _
          rw [add_zero, Theta.traceEmbedding, map_zero, map_zero, smul_zero, hQ0]
        have hsp := (hs_g.mul_left (η (a : Ideal (𝓞 k)))⁻¹).sum_add_tsum_subtype_compl ({z0} : Finset _)
        rw [Finset.sum_singleton, hz0_val] at hsp
        have h_compl : (∑' x : {x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} // x ∉ ({z0} : Finset _)},
              (η (a : Ideal (𝓞 k)))⁻¹ *
                RayParity.gδ k δ (RayParity.Q k (RayTheta.q k (D * u)⁻¹ h) (cI • Theta.traceEmbedding k (0 + x.1.val)))) =
            (η (a : Ideal (𝓞 k)))⁻¹ *
              ((∑' x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)},
                  RayParity.gδ k δ (RayParity.Q k (RayTheta.q k (D * u)⁻¹ h) (cI • Theta.traceEmbedding k (0 + x.val)))) -
                RayParity.gδ k δ 0) := by
          rw [mul_sub, ← tsum_mul_left]
          exact eq_sub_of_add_eq' hsp
        rw [← h_compl]
        unfold realWeightedIntegrand
        have hdrop : (∑' x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)},
            η (Theta.integralElementIdeal I x) * realSignProd k δ x.val *
              RayParity.gδ k δ (RayParity.Q k (RayTheta.q k (D * u)⁻¹ h)
                ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
                  (-1 / (Module.finrank ℚ k : ℝ)) • Theta.traceEmbedding k x.val))) =
            ∑' x : {x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} // x ∉ ({z0} : Finset _)},
              η (Theta.integralElementIdeal I x.1) * realSignProd k δ x.1.val *
                RayParity.gδ k δ (RayParity.Q k (RayTheta.q k (D * u)⁻¹ h)
                  ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
                    (-1 / (Module.finrank ℚ k : ℝ)) • Theta.traceEmbedding k x.1.val)) := by
          symm
          exact tsum_subtype_eq_of_support_subset
            (s := {x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} | x ∉ ({z0} : Finset _)})
            (f := fun x ↦ η (Theta.integralElementIdeal I x) * realSignProd k δ x.val *
              RayParity.gδ k δ (RayParity.Q k (RayTheta.q k (D * u)⁻¹ h)
                ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
                  (-1 / (Module.finrank ℚ k : ℝ)) • Theta.traceEmbedding k x.val)))
            (fun x hx hmem ↦ by
              simp only [Finset.mem_singleton] at hmem
              subst hmem
              simp [z0, integralElementIdeal_zero, (η.eq_zero_iff' ⊥).2 (Or.inl rfl)] at hx)
        rw [hdrop]
        refine tsum_congr fun x ↦ ?_
        have hx_ne : x.1.val ≠ 0 := fun h0 ↦ (by simpa using x.2 : x.1 ≠ z0) (Subtype.ext h0)
        have hvp : η (Theta.integralElementIdeal I x.1) * realSignProd k δ x.1.val = (η (a : Ideal (𝓞 k)))⁻¹ := by
          have hx_mem' : x.1.val ∈ (rayIdealFractionalIdeal k (a : Ideal (𝓞 k)) ha : FractionalIdeal (𝓞 k)⁰ k) := by
            rw [← hI_eq]; exact x.1.property
          have h1 := hval_primal (a : Ideal (𝓞 k)) ha ⟨x.1.val, hx_mem'⟩ hx_ne
          have h2 : Theta.integralElementIdeal I x.1 =
              Theta.integralElementIdeal (rayIdealFractionalIdeal k (a : Ideal (𝓞 k)) ha)
                ⟨x.1.val, hx_mem'⟩ := by
            apply FractionalIdeal.coeIdeal_injective (K := k)
            dsimp only
            rw [Theta.integralElementIdeal_coe, Theta.integralElementIdeal_coe]
            exact congrArg (FractionalIdeal.spanSingleton (𝓞 k)⁰ x.1.val * ·)
              (congrArg (fun u : (FractionalIdeal (𝓞 k)⁰ k)ˣ ↦ (u : FractionalIdeal (𝓞 k)⁰ k)⁻¹) hI_eq)
          rwa [h2]
        rw [hvp, zero_add]
      -- Compute the prefactor `((Nm I * √D * cI^n * J q)⁻¹ : ℂ) = √D * u`.
      have hpref : (((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) *
            Real.sqrt |(NumberField.discr k : ℝ)| * cI ^ Module.finrank ℚ k *
            RayParity.J k (RayTheta.q k (D * u)⁻¹ h) : ℝ) : ℂ)⁻¹ =
          ((Real.sqrt D * u : ℝ) : ℂ) := by
        have hcn : cI ^ Module.finrank ℚ k =
            ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ))⁻¹ := by
          dsimp [cI]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (fractionalIdeal_absNorm_pos I).le]
          have hn : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
          rw [show (-1 / (Module.finrank ℚ k : ℝ)) * (Module.finrank ℚ k : ℝ) = -1 by field_simp [hn],
            Real.rpow_neg_one]
        have hJ_q : RayParity.J k (RayTheta.q k (D * u)⁻¹ h) = (D * u)⁻¹ := by
          unfold RayParity.J RayTheta.q
          have hmult_sum : ∑ v : NumberField.InfinitePlace k, (v.mult : ℝ) = (Module.finrank ℚ k : ℝ) := by
            exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := k)
          have hn : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
          have hexp_sum : ∑ v : NumberField.InfinitePlace k, (v.mult : ℝ) * h.val v = 0 := by
            have hmem : RayCoset.weightedLogSum k h.val = 0 := h.property
            rw [RayCoset.weightedLogSum] at hmem
            simpa only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
              smul_eq_mul] using hmem
          have hpos_du : 0 < (D * u)⁻¹ := inv_pos.2 (mul_pos hD_pos hu)
          have hterm (v : NumberField.InfinitePlace k) :
              ((D * u)⁻¹ ^ (Module.finrank ℚ k : ℝ)⁻¹ * Real.exp (h.val v)) ^ v.mult =
                (D * u)⁻¹ ^ ((v.mult : ℝ) / (Module.finrank ℚ k : ℝ)) * Real.exp ((v.mult : ℝ) * h.val v) := by
            rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hpos_du.le, ← Real.exp_nat_mul]
            congr 2; ring
          simp_rw [hterm]
          rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hpos_du, ← Real.exp_sum, ← Finset.sum_div,
            hmult_sum, div_self hn, Real.rpow_one, hexp_sum, Real.exp_zero, mul_one]
        have hD_eq : |(NumberField.discr k : ℝ)| = D := by dsimp [D]; norm_cast
        have hN_ne : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ≠ 0 :=
          (fractionalIdeal_absNorm_pos I).ne'
        rw [hcn, hJ_q, hD_eq, ← Complex.ofReal_inv]
        refine congrArg Complex.ofReal ?_
        have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD_pos.le
        have hsq_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.2 hD_pos).ne'
        field_simp [hN_ne, hD_pos.ne', hu.ne', hsq_ne]
        nlinarith [hsq]
      -- Match the dual kernel `(fun v ↦ (RayTheta.q k (D*u)⁻¹ h v)⁻¹)` with `RayTheta.q k u (-h)` and `cJ`.
      have hdual_ker (β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)}) :
          RayParity.gδ k δ (RayParity.Q k (fun v ↦ (RayTheta.q k (D * u)⁻¹ h v)⁻¹)
            (cI⁻¹ • Theta.traceEmbedding k β.val)) =
          RayParity.gδ k δ (RayParity.Q k (RayTheta.q k u (-h))
            ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
              (-1 / (Module.finrank ℚ k : ℝ)) • Theta.traceEmbedding k β.val)) := by
        rw [Q_smul_eq, Q_smul_eq]
        refine congrArg (RayParity.gδ k δ) ?_
        have hNJ : (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 k)⁰ k) : ℝ) =
            (D * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ))⁻¹ := by
          have h1 := Theta.absNorm_traceDualIdealUnit k I
          rw [Theta.absNorm_traceDual_one] at h1
          have h2 := congrArg (fun r : ℚ ↦ (r : ℝ)) h1
          simp only [Rat.cast_mul, Rat.cast_inv, Rat.cast_abs, Rat.cast_intCast] at h2
          rw [h2, show |(NumberField.discr k : ℝ)| = D by dsimp [D]; norm_cast, mul_inv]
        have hvec : (fun v ↦ cI⁻¹ * (RayTheta.q k (D * u)⁻¹ h v)⁻¹) =
            fun v ↦ (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
              (-1 / (Module.finrank ℚ k : ℝ)) * RayTheta.q k u (-h) v := by
          funext v
          set r : ℝ := (Module.finrank ℚ k : ℝ)⁻¹
          have h1 : -1 / (Module.finrank ℚ k : ℝ) = -r := by dsimp [r]; ring
          rw [hNJ, RayTheta.q, RayTheta.q, h1]
          simp only [Submodule.coe_neg, Pi.neg_apply, Real.exp_neg, mul_inv]
          have hcI_inv : cI⁻¹ = (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^ r := by
            dsimp [cI]; rw [h1, Real.rpow_neg (fractionalIdeal_absNorm_pos I).le, inv_inv]
          have hdu_inv : (((D * u)⁻¹) ^ r)⁻¹ = D ^ r * u ^ r := by
            rw [Real.inv_rpow (mul_pos hD_pos hu).le, inv_inv, Real.mul_rpow hD_pos.le hu.le]
          have hNJ_pow : (D⁻¹ * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ)⁻¹) ^ (-r) =
              D ^ r * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^ r := by
            rw [Real.mul_rpow (inv_pos.2 hD_pos).le (inv_pos.2 (fractionalIdeal_absNorm_pos I)).le,
              Real.rpow_neg (inv_pos.2 hD_pos).le, Real.inv_rpow hD_pos.le, inv_inv,
              Real.rpow_neg (inv_pos.2 (fractionalIdeal_absNorm_pos I)).le,
              Real.inv_rpow (fractionalIdeal_absNorm_pos I).le, inv_inv]
          rw [hcI_inv, ← mul_inv D u, hdu_inv, hNJ_pow]
          ring
        rw [hvec]
      -- Pull out `β = 0` from the dual sum and apply `hval_dual`.
      let zJ : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)} := ⟨0, (J : FractionalIdeal (𝓞 k)⁰ k).zero_mem⟩
      have hdual_split :
          (η (a : Ideal (𝓞 k)))⁻¹ *
            (∑' β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)},
              Complex.exp ((2 * Real.pi : ℝ) * Complex.I * ((Algebra.trace ℚ k (β.val * 0) : ℚ) : ℂ)) *
                RayParity.gδ k δ (RayParity.Q k (fun v ↦ (RayTheta.q k (D * u)⁻¹ h v)⁻¹)
                  (cI⁻¹ • Theta.traceEmbedding k β.val))) =
          η dk * realWeightedIntegrand (conjugateRayCharacter η) δ J u (-h) +
            (η (a : Ideal (𝓞 k)))⁻¹ * RayParity.gδ k δ 0 := by
        have hs_d : Summable (fun β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)} ↦
            Complex.exp ((2 * Real.pi : ℝ) * Complex.I * ((Algebra.trace ℚ k (β.val * 0) : ℚ) : ℂ)) *
              RayParity.gδ k δ (RayParity.Q k (fun v ↦ (RayTheta.q k (D * u)⁻¹ h v)⁻¹)
                (cI⁻¹ • Theta.traceEmbedding k β.val))) :=
          Summable.of_norm hP.2.1
        have hsp := (hs_d.mul_left (η (a : Ideal (𝓞 k)))⁻¹).sum_add_tsum_subtype_compl ({zJ} : Finset _)
        rw [Finset.sum_singleton] at hsp
        have hzJ_val : Complex.exp ((2 * Real.pi : ℝ) * Complex.I * ((Algebra.trace ℚ k (zJ.val * 0) : ℚ) : ℂ)) *
            RayParity.gδ k δ (RayParity.Q k (fun v ↦ (RayTheta.q k (D * u)⁻¹ h v)⁻¹)
              (cI⁻¹ • Theta.traceEmbedding k zJ.val)) = RayParity.gδ k δ 0 := by
          change Complex.exp ((2 * Real.pi : ℝ) * Complex.I * ((Algebra.trace ℚ k (0 * 0) : ℚ) : ℂ)) *
            RayParity.gδ k δ (RayParity.Q k (fun v ↦ (RayTheta.q k (D * u)⁻¹ h v)⁻¹)
              (cI⁻¹ • Theta.traceEmbedding k 0)) = _
          rw [mul_zero, map_zero, Rat.cast_zero, mul_zero, Complex.exp_zero, one_mul,
            Theta.traceEmbedding, map_zero, map_zero, smul_zero, hQ0]
        rw [hzJ_val] at hsp
        rw [← tsum_mul_left, ← hsp, add_comm]
        refine congrArg (· + _) ?_
        unfold realWeightedIntegrand
        rw [← tsum_mul_left]
        have h_rw : (∑' β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)},
            η dk * ((conjugateRayCharacter η) (Theta.integralElementIdeal J β) * realSignProd k δ β.val *
              RayParity.gδ k δ (RayParity.Q k (RayTheta.q k u (-h))
                ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
                  (-1 / (Module.finrank ℚ k : ℝ)) • Theta.traceEmbedding k β.val)))) =
            ∑' β : {β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)} // β ∉ ({zJ} : Finset _)},
              η dk * ((conjugateRayCharacter η) (Theta.integralElementIdeal J β.1) * realSignProd k δ β.1.val *
                RayParity.gδ k δ (RayParity.Q k (RayTheta.q k u (-h))
                  ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
                    (-1 / (Module.finrank ℚ k : ℝ)) • Theta.traceEmbedding k β.1.val))) := by
          symm
          exact tsum_subtype_eq_of_support_subset
            (s := {β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)} | β ∉ ({zJ} : Finset _)})
            (f := fun β ↦ η dk * ((conjugateRayCharacter η) (Theta.integralElementIdeal J β) * realSignProd k δ β.val *
              RayParity.gδ k δ (RayParity.Q k (RayTheta.q k u (-h))
                ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
                  (-1 / (Module.finrank ℚ k : ℝ)) • Theta.traceEmbedding k β.val))))
            (fun β hβ hmem ↦ by
              simp only [Finset.mem_singleton] at hmem
              subst hmem
              simp [zJ, integralElementIdeal_zero, conjugateRayCharacter_apply,
                (η.eq_zero_iff' ⊥).2 (Or.inl rfl)] at hβ)
        rw [h_rw]
        refine tsum_congr fun β ↦ ?_
        have hβ_ne : β.1.val ≠ 0 := fun h0 ↦ (by simpa using β.2 : β.1 ≠ zJ) (Subtype.ext h0)
        rw [mul_zero, map_zero, Rat.cast_zero, mul_zero, Complex.exp_zero, one_mul, hdual_ker]
        have hJ_eq : J = Theta.traceDualIdealUnit k (rayIdealFractionalIdeal k (a : Ideal (𝓞 k)) ha) := by
          dsimp [J]; rw [hI_eq]
        have hvd : (η (a : Ideal (𝓞 k)))⁻¹ = η dk * ((conjugateRayCharacter η) (Theta.integralElementIdeal J β.1) *
            realSignProd k δ β.1.val) := by
          have hβ_mem' : β.1.val ∈ (Theta.traceDualIdealUnit k (rayIdealFractionalIdeal k (a : Ideal (𝓞 k)) ha) :
              FractionalIdeal (𝓞 k)⁰ k) := by
            rw [← hJ_eq]; exact β.1.property
          have h1 := hval_dual (a : Ideal (𝓞 k)) ha ⟨β.1.val, hβ_mem'⟩ hβ_ne
          have h2 : Theta.integralElementIdeal J β.1 =
              Theta.integralElementIdeal
                (Theta.traceDualIdealUnit k (rayIdealFractionalIdeal k (a : Ideal (𝓞 k)) ha))
                ⟨β.1.val, hβ_mem'⟩ := by
            apply FractionalIdeal.coeIdeal_injective (K := k)
            dsimp only
            rw [Theta.integralElementIdeal_coe, Theta.integralElementIdeal_coe]
            exact congrArg (FractionalIdeal.spanSingleton (𝓞 k)⁰ β.1.val * ·)
              (congrArg (fun u : (FractionalIdeal (𝓞 k)⁰ k)ˣ ↦ (u : FractionalIdeal (𝓞 k)⁰ k)⁻¹) hJ_eq)
          rwa [h2]
        rw [hvd]
        ring
      rw [hprimal_split, hP.2.2, hpref, mul_sub]
      have h_assoc : (η (a : Ideal (𝓞 k)))⁻¹ * (((Real.sqrt D * u : ℝ) : ℂ) * RayParity.εδ k δ *
          ∑' β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)},
            Complex.exp ((2 * Real.pi : ℝ) * Complex.I * ((Algebra.trace ℚ k (β.val * 0) : ℚ) : ℂ)) *
              RayParity.gδ k δ (RayParity.Q k (fun v ↦ (RayTheta.q k (D * u)⁻¹ h v)⁻¹)
                (cI⁻¹ • Theta.traceEmbedding k β.val))) =
          ((Real.sqrt D * u : ℝ) : ℂ) * RayParity.εδ k δ *
            ((η (a : Ideal (𝓞 k)))⁻¹ * ∑' β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)},
              Complex.exp ((2 * Real.pi : ℝ) * Complex.I * ((Algebra.trace ℚ k (β.val * 0) : ℚ) : ℂ)) *
                RayParity.gδ k δ (RayParity.Q k (fun v ↦ (RayTheta.q k (D * u)⁻¹ h v)⁻¹)
                  (cI⁻¹ • Theta.traceEmbedding k β.val))) := by ring
      rw [h_assoc, hdual_split]
      ring
    simp_rw [h_each_C, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hzero_term : (∑ C : ClassGroup (𝓞 k),
        (η (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C : Ideal (𝓞 k)))⁻¹) *
        (((Real.sqrt D * u : ℝ) : ℂ) * RayParity.εδ k δ * RayParity.gδ k δ 0 -
          RayParity.gδ k δ 0) = 0 := by
      by_cases hδ : δ = ∅
      · rw [hsum_inv_zero hδ, zero_mul]
      · have hg0 : RayParity.gδ k δ 0 = 0 := by
          unfold RayParity.gδ
          obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hδ
          rw [Finset.prod_eq_zero hv (by simp), zero_mul]
        rw [hg0, mul_zero, sub_zero, mul_zero]
    rw [hzero_term, add_zero]
    refine congrArg (· * _) ?_
    have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD_pos.le
    have hsq_ne : ((Real.sqrt D : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hD_pos).ne'
    have hD_cast : ((D : ℝ) : ℂ) = ((Real.sqrt D : ℝ) : ℂ) * ((Real.sqrt D : ℝ) : ℂ) := by
      exact_mod_cast hsq.symm
    push_cast
    rw [hD_cast]
    field_simp [hsq_ne]
  -- Integrate `h_sum_h` over `RayCoset.rayUnitHalfOpenDomain k ⊤ hm` and reindex `ClassGroup (𝓞 k)`.
  rw [realThetaSum_conj]
  unfold realThetaSum
  have hdu_pos : 0 < (D * u)⁻¹ := inv_pos.2 (mul_pos hD_pos hu)
  have h_int_eq (C : ClassGroup (𝓞 k)) :
      realWeightedBlock hm (conjugateRayCharacter η) δ
        (Theta.traceDualIdealUnit k
          (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C))) u =
      realWeightedBlock hm (conjugateRayCharacter η) δ
        (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm
          (ramifiedTraceDualClassEquiv k ⊤ hm C))) u := by
    refine realWeightedBlock_class_invariant hm (conjugateRayCharacter η) δ _ _ ?_ u
    have h1 := Theta.mk_traceDual_mul_modulus_inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C
    have htop1 : rayIdealFractionalIdeal k ⊤ hm = 1 := Units.ext (by simp)
    simpa [htop1] using h1
  have h_sum_lhs : (∑ C : ClassGroup (𝓞 k), realWeightedBlock hm η δ
        (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C)) (D * u)⁻¹) =
      (((RayCoset.U k ⊤).index * RayCoset.rayUnitTorsionCard k ⊤ : ℕ) : ℂ)⁻¹ *
        ∫ h in RayCoset.rayUnitHalfOpenDomain k ⊤ hm,
          (∑ C : ClassGroup (𝓞 k), realWeightedIntegrand η δ
            (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C))
            (D * u)⁻¹ h) ∂Theta.normalizedLogHaar k := by
    simp only [realWeightedBlock, ite_eq_left hdu_pos, ← Finset.mul_sum]
    exact congrArg (_ * ·)
      (integral_finsetSum _ fun C _ ↦ (integrableOn_realWeightedIntegrand hm η δ _ hdu_pos).1).symm
  have h_sum_rhs : (∑ C : ClassGroup (𝓞 k), realWeightedBlock hm (conjugateRayCharacter η) δ
        (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C)) u) =
      (((RayCoset.U k ⊤).index * RayCoset.rayUnitTorsionCard k ⊤ : ℕ) : ℂ)⁻¹ *
        ∫ h in RayCoset.rayUnitHalfOpenDomain k ⊤ hm,
          (∑ C : ClassGroup (𝓞 k), realWeightedIntegrand (conjugateRayCharacter η) δ
            (Theta.traceDualIdealUnit k
              (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C)))
            u (-h)) ∂Theta.normalizedLogHaar k := by
    rw [← Equiv.sum_comp (ramifiedTraceDualClassEquiv k ⊤ hm)
      (fun C ↦ realWeightedBlock hm (conjugateRayCharacter η) δ
        (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k ⊤ hm C)) u)]
    simp_rw [← h_int_eq, realWeightedBlock_eq_neg hm (conjugateRayCharacter η) δ _ hu, ← Finset.mul_sum]
    exact congrArg (_ * ·)
      (integral_finsetSum _ fun C _ ↦
        (integrableOn_realWeightedIntegrand hm (conjugateRayCharacter η) δ _ hu).2).symm
  rw [h_sum_lhs, h_sum_rhs, integral_congr_ae (Filter.Eventually.of_forall h_sum_h),
    integral_const_mul]
  ring

omit [NumberField.IsTotallyReal k] in
/-- Helper: given coprime ideals `a ⊔ m = ⊤` (`a ≠ ⊥`, `m ≠ ⊥`), there exists a totally positive
`γ ∈ a` with `γ - 1 ∈ m`. -/
private lemma exists_totPos_mem_congr_one {a m : Ideal (𝓞 k)} (ha : a ≠ ⊥) (hm : m ≠ ⊥)
    (hcop : a ⊔ m = ⊤) :
    ∃ γ : 𝓞 k, γ ∈ a ∧ γ - 1 ∈ m ∧ (∀ φ : k →+* ℝ, 0 < φ (γ : k)) := by
  obtain ⟨γ₀, hγ₀_a, δ₀, hδ₀_m, hsum⟩ := Ideal.isCoprime_iff_exists.1 (Ideal.isCoprime_iff_sup_eq.2 hcop)
  obtain ⟨γ, hγ_pos, hγ_sub⟩ := exists_totPos_congr_mod (mul_ne_zero ha hm) γ₀
  have hγ_a : γ ∈ a := by
    have h1 : γ - γ₀ ∈ a := Ideal.mul_le_left hγ_sub
    simpa using a.add_mem h1 hγ₀_a
  have hγ_m : γ - 1 ∈ m := by
    have h1 : γ - γ₀ ∈ m := Ideal.mul_le_right hγ_sub
    have h2 : γ₀ - 1 ∈ m := by
      have heq : γ₀ - 1 = -δ₀ := by linear_combination hsum
      rw [heq]; exact m.neg_mem hδ₀_m
    simpa using m.add_mem h1 h2
  exact ⟨γ, hγ_a, hγ_m, hγ_pos⟩

/-- Dual-conjugacy identity for ramified (`m ≠ ⊤`) primitive narrow ray-class characters. -/
private lemma realThetaSum_inv_ne_top {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : RayClassCharacter k m) (hprim : η.IsPrimitive) :
    ∀ u : ℝ, 0 < u →
      realThetaSum hm η (realSignFinset hm η)
        ((((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)) * u)⁻¹ =
      gaussThetaFactor hm η * ((((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)) * u : ℝ) *
        (starRingEnd ℂ) (realThetaSum hm η (realSignFinset hm η) u) := by
  let _ : Fintype (ClassGroup (𝓞 k)) := Fintype.ofFinite _
  have : Finite (𝓞 k ⧸ m) := m.finiteQuotientOfFreeOfNeBot hm
  let _ : Fintype (𝓞 k ⧸ m) := Fintype.ofFinite _
  have : Nontrivial (𝓞 k ⧸ m) := Ideal.Quotient.nontrivial_iff.2 hmt
  let _ := rayTraceQuotientModule m hm
  set δ := realSignFinset hm η
  set D : ℝ := ((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)
  have hdiscr_pos : (0 : ℝ) < ((|NumberField.discr k| : ℤ) : ℝ) := by
    exact_mod_cast abs_pos.2 (NumberField.discr_ne_zero k)
  have hm_norm_pos : (0 : ℝ) < (m.absNorm : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hm))
  have hD_pos : 0 < D := mul_pos hdiscr_pos hm_norm_pos
  -- Fix the primitive trace-quotient generator `β₀`, coprime ideal `b`, additive character `e₀`,
  -- finite residue character `χ`, and Gauss sum `τ`.
  let β₀ := (rayTraceQuotientGenerator_exists_coprime_lift m hm hmt).choose
  let b := (rayTraceQuotientGenerator_exists_coprime_lift m hm hmt).choose_spec.choose
  obtain ⟨hlift, hβ₀_ne, hb_ne, hbcop, hbimage, hβ₀_span⟩ :=
    (rayTraceQuotientGenerator_exists_coprime_lift m hm hmt).choose_spec.choose_spec
  have hgen : Function.Bijective (LinearMap.toSpanSingleton (𝓞 k ⧸ m) (rayTraceQuotient m)
      (fractionalIdealQuotientMk _ (codifferentFractionalIdeal k) β₀)) := by
    rw [hlift]; exact rayTraceQuotientGenerator_bijective m hm
  let e₀ : AddChar (𝓞 k ⧸ m) ℂ :=
    rayTraceGeneratorChar m hm (fractionalIdealQuotientMk _ (codifferentFractionalIdeal k) β₀)
  have he₀ : IsPrimitiveRingAddChar e₀ :=
    rayTraceGeneratorChar_primitive m hm _ hgen
  let χ : (𝓞 k ⧸ m)ˣ →* ℂ := (Units.coeHom ℂ).comp (realResidueChar hm hmt η)
  have hχ : IsPrimitiveRingUnitChar χ := isPrimitiveRingUnitChar_realResidueChar hm hmt η hprim
  let τ : ℂ := finiteRingGaussSum e₀ χ
  have hηb_norm : ‖η b‖ = 1 := rayClassCharacter_norm_eq_one hm η b hb_ne (sup_comm m b ▸ hbcop)
  let M : (FractionalIdeal (𝓞 k)⁰ k)ˣ := rayIdealFractionalIdeal k m hm
  let L : (FractionalIdeal (𝓞 k)⁰ k)ˣ := Theta.traceDualIdealUnit k M
  have hL_coe : (L : FractionalIdeal (𝓞 k)⁰ k) =
      (m : FractionalIdeal (𝓞 k)⁰ k)⁻¹ * codifferentFractionalIdeal k := by
    rw [Theta.coe_traceDualIdealUnit_eq_dual_one_mul_inv]
    exact mul_comm _ _
  -- Universal scalar `w`.
  let w : ℂ := ((Real.sqrt ((|NumberField.discr k| : ℤ) : ℝ) / D : ℝ) : ℂ) *
    RayParity.εδ k δ * τ * η b * realSignProd k δ β₀.val
  intro u hu
  have hroot : gaussThetaFactor hm η = w := by
    simp only [gaussThetaFactor, narrowRayGaussSum, dite_eq_right hmt]
    change _ * _ * (τ * η b * realSignProd k δ β₀.val) = _
    unfold w
    ring
  rw [hroot]
  have hdu_pos : 0 < (D * u)⁻¹ := inv_pos.2 (mul_pos hD_pos hu)
  have h_span_unitChar (α : 𝓞 k) :
      η (Ideal.span {α}) * realSignProd k δ (α : k) = unitCharExtend χ (Ideal.Quotient.mk m α) :=
    signedRayValue_eq_finitePart hm hmt η α
  -- Pointwise dual-conjugacy on each ordinary ideal class `C : ClassGroup (𝓞 k)`.
  have h_each_C (C : ClassGroup (𝓞 k)) (h : RayCoset.logHyperplane k) :
      let a := Theta.inverseOrdinaryClassCoprimeRepresentative k m hm C
      let I := FractionalIdeal.mk0 k a
      let J := Theta.traceDualIdealUnit k (I * M)
      realWeightedIntegrand η δ I (D * u)⁻¹ h =
        w * ((D * u : ℝ) : ℂ) *
          realWeightedIntegrand (conjugateRayCharacter η) δ J u (-h) := by
    intro a I J
    have ha : (a : Ideal (𝓞 k)) ≠ ⊥ := nonZeroDivisors.ne_zero a.property
    have hcop : (a : Ideal (𝓞 k)) ⊔ m = ⊤ :=
      Theta.inverseOrdinaryClassCoprimeRepresentative_coprime k m hm C
    have hI_eq : I = rayIdealFractionalIdeal k (a : Ideal (𝓞 k)) ha := Units.ext rfl
    have hηa_norm : ‖η (a : Ideal (𝓞 k))‖ = 1 := rayClassCharacter_norm_eq_one hm η _ ha hcop
    have hηa_ne : η (a : Ideal (𝓞 k)) ≠ 0 := norm_ne_zero_iff.1 (by rw [hηa_norm]; exact one_ne_zero)
    -- Residue quotient `R = I / (I * M)` is finite and isomorphic to `𝓞 k ⧸ m`.
    have := Theta.coprimeIdealResidue_finite m (a : Ideal (𝓞 k)) hm ha hcop
    let _ := Fintype.ofFinite (Theta.coprimeIdealResidue k m (a : Ideal (𝓞 k)) hm ha)
    let R := Theta.coprimeIdealResidue k m (a : Ideal (𝓞 k)) hm ha
    let κ (q : R) : ℂ :=
      (η (a : Ideal (𝓞 k)))⁻¹ * unitCharExtend χ
        (Theta.coprimeIdealResidueReduction k m (a : Ideal (𝓞 k)) hm ha hcop q)
    -- For every `x ∈ I`, `η(x * I⁻¹) * realSignProd δ x = κ (mk x)`.
    let I0 := rayIdealFractionalIdeal k (a : Ideal (𝓞 k)) ha
    have h1 : (I : FractionalIdeal (𝓞 k)⁰ k) = (I0 : FractionalIdeal (𝓞 k)⁰ k) :=
      congrArg Units.val hI_eq
    have h2 : ((I * M : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k) =
        (I0 : FractionalIdeal (𝓞 k)⁰ k) * (M : FractionalIdeal (𝓞 k)⁰ k) := by
      rw [Units.val_mul, h1]
    have hκ_eq (x : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)}) :
        η (Theta.integralElementIdeal I x) * realSignProd k δ x.val =
          κ (fractionalIdealQuotientMk (I0 : FractionalIdeal (𝓞 k)⁰ k)
            ((I0 : FractionalIdeal (𝓞 k)⁰ k) * (M : FractionalIdeal (𝓞 k)⁰ k))
            ⟨x.val, by rw [← h1]; exact x.property⟩) := by
      have hx_mem : x.val ∈ ((a : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k) := by
        simpa [I] using x.property
      obtain ⟨α, hα_mem, hα_eq⟩ := (FractionalIdeal.mem_coeIdeal _).1 hx_mem
      have hmk_eq : (⟨x.val, by rw [← h1]; exact x.property⟩ :
          {y : k // y ∈ (I0 : FractionalIdeal (𝓞 k)⁰ k)}) =
          ⟨algebraMap (𝓞 k) k α, by
            dsimp only [I0]; rw [rayIdealFractionalIdeal_coe]
            exact (FractionalIdeal.mem_coeIdeal _).2 ⟨α, hα_mem, rfl⟩⟩ := Subtype.ext hα_eq.symm
      dsimp only [κ]
      rw [hmk_eq]
      change η (Theta.integralElementIdeal I x) * realSignProd k δ x.val =
        (η (a : Ideal (𝓞 k)))⁻¹ * unitCharExtend χ
          (Theta.coprimeIdealResidueReduction k m (a : Ideal (𝓞 k)) hm ha hcop
            (fractionalIdealQuotientMk (rayIdealFractionalIdeal k (a : Ideal (𝓞 k)) ha : FractionalIdeal (𝓞 k)⁰ k)
              ((rayIdealFractionalIdeal k (a : Ideal (𝓞 k)) ha : FractionalIdeal (𝓞 k)⁰ k) *
                (rayIdealFractionalIdeal k m hm : FractionalIdeal (𝓞 k)⁰ k))
              ⟨algebraMap (𝓞 k) k α, _⟩))
      rw [Theta.coprimeIdealResidueReduction_mk m (a : Ideal (𝓞 k)) hm ha hcop α hα_mem]
      have hspan : Ideal.span {α} = Theta.integralElementIdeal I x * (a : Ideal (𝓞 k)) := by
        apply FractionalIdeal.coeIdeal_injective (K := k)
        dsimp only
        rw [FractionalIdeal.coeIdeal_mul, Theta.integralElementIdeal_coe,
          FractionalIdeal.coeIdeal_span_singleton, hα_eq]
        change FractionalIdeal.spanSingleton (𝓞 k)⁰ x.val =
          FractionalIdeal.spanSingleton (𝓞 k)⁰ x.val *
            ((a : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k)⁻¹ *
            ((a : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k)
        rw [mul_assoc, inv_mul_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.2 ha), mul_one]
      have hval := h_span_unitChar α
      rw [hspan, η.map_mul'] at hval
      have hsx : realSignProd k δ (α : k) = realSignProd k δ x.val := by
        change realSignProd k δ (algebraMap (𝓞 k) k α) = realSignProd k δ x.val
        rw [hα_eq]
      rw [hsx] at hval
      calc η (Theta.integralElementIdeal I x) * realSignProd k δ x.val
        _ = (η (a : Ideal (𝓞 k)))⁻¹ * (η (Theta.integralElementIdeal I x) *
              η (a : Ideal (𝓞 k)) * realSignProd k δ x.val) := by
                have : (η (a : Ideal (𝓞 k)))⁻¹ * η (a : Ideal (𝓞 k)) = 1 := inv_mul_cancel₀ hηa_ne
                linear_combination -(η (Theta.integralElementIdeal I x) * realSignProd k δ x.val) * this
        _ = (η (a : Ideal (𝓞 k)))⁻¹ * unitCharExtend χ (Ideal.Quotient.mk m α) := by rw [hval]
    -- Choose lifts `lift : R → I` and partition the primal sum modulo `I * M`.
    have hIM_le : ((I * M : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k) ≤
        (I : FractionalIdeal (𝓞 k)⁰ k) := by
      change ((a : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k) * (m : FractionalIdeal (𝓞 k)⁰ k) ≤ _
      rw [← FractionalIdeal.coeIdeal_mul]
      exact (FractionalIdeal.coeIdeal_le_coeIdeal k).2 Ideal.mul_le_left
    let lift (q : R) : {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} :=
      let z := (fractionalIdealQuotientMk_surjective
        (I0 : FractionalIdeal (𝓞 k)⁰ k)
        ((I0 : FractionalIdeal (𝓞 k)⁰ k) * (M : FractionalIdeal (𝓞 k)⁰ k)) q).choose
      ⟨z.val, by rw [h1]; exact z.property⟩
    have hlift_spec (q : R) :
        fractionalIdealQuotientMk (I0 : FractionalIdeal (𝓞 k)⁰ k)
          ((I0 : FractionalIdeal (𝓞 k)⁰ k) * (M : FractionalIdeal (𝓞 k)⁰ k))
          ⟨(lift q).val, by rw [← h1]; exact (lift q).property⟩ = q :=
      (fractionalIdealQuotientMk_surjective _ _ q).choose_spec
    set cI : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
      (-1 / (Module.finrank ℚ k : ℝ))
    have hcI_pos : 0 < cI := Real.rpow_pos_of_pos (fractionalIdeal_absNorm_pos I) _
    have hP_q (q : R) := poisson_traceIdealLattice (I * M) δ cI hcI_pos (RayTheta.q k (D * u)⁻¹ h)
      (fun v ↦ mul_pos (Real.rpow_pos_of_pos hdu_pos _) (Real.exp_pos _)) (lift q).val
    -- Partition `realWeightedIntegrand η δ I (D * u)⁻¹ h` over `q : R`.
    have hmk_add (q : R) (ℓ : {ℓ : k // ℓ ∈ ((I * M : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k)}) :
        fractionalIdealQuotientMk (I0 : FractionalIdeal (𝓞 k)⁰ k)
          ((I0 : FractionalIdeal (𝓞 k)⁰ k) * (M : FractionalIdeal (𝓞 k)⁰ k))
          ⟨(lift q).val + ℓ.val, by
            rw [← h1]
            exact (I : FractionalIdeal (𝓞 k)⁰ k).coeToSubmodule.add_mem (lift q).property (hIM_le ℓ.property)⟩ = q := by
      let x1 : (I0 : FractionalIdeal (𝓞 k)⁰ k).coeToSubmodule :=
        ⟨(lift q).val + ℓ.val, by
          rw [← h1]
          exact (I : FractionalIdeal (𝓞 k)⁰ k).coeToSubmodule.add_mem (lift q).property (hIM_le ℓ.property)⟩
      let x2 : (I0 : FractionalIdeal (𝓞 k)⁰ k).coeToSubmodule :=
        ⟨(lift q).val, by rw [← h1]; exact (lift q).property⟩
      have hsub : (x1 - x2).val ∈ (I0 : FractionalIdeal (𝓞 k)⁰ k) * (M : FractionalIdeal (𝓞 k)⁰ k) := by
        change (lift q).val + ℓ.val - (lift q).val ∈ _
        rw [add_sub_cancel_left, ← h2]
        exact ℓ.property
      have h0 : fractionalIdealQuotientMk (I0 : FractionalIdeal (𝓞 k)⁰ k)
          ((I0 : FractionalIdeal (𝓞 k)⁰ k) * (M : FractionalIdeal (𝓞 k)⁰ k)) (x1 - x2) = 0 :=
        (fractionalIdealQuotientMk_eq_zero_iff _ _ _).2 hsub
      rw [map_sub, sub_eq_zero] at h0
      exact h0.trans (hlift_spec q)
    let partEquiv : R × {ℓ : k // ℓ ∈ ((I * M : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k)} ≃
        {x : k // x ∈ (I : FractionalIdeal (𝓞 k)⁰ k)} :=
      Equiv.ofBijective (fun p ↦ ⟨(lift p.1).val + p.2.val,
        (I : FractionalIdeal (𝓞 k)⁰ k).coeToSubmodule.add_mem (lift p.1).property (hIM_le p.2.property)⟩) ⟨by
        rintro ⟨q₁, ℓ₁⟩ ⟨q₂, ℓ₂⟩ hpair
        have hv : (lift q₁).val + ℓ₁.val = (lift q₂).val + ℓ₂.val := congrArg Subtype.val hpair
        have hq : q₁ = q₂ := by
          rw [← hmk_add q₁ ℓ₁, ← hmk_add q₂ ℓ₂]
          exact congrArg (fractionalIdealQuotientMk _ _) (Subtype.ext hv)
        subst hq
        exact Prod.ext rfl (Subtype.ext (add_left_cancel hv)),
        fun x ↦ by
          let q := fractionalIdealQuotientMk (I0 : FractionalIdeal (𝓞 k)⁰ k)
            ((I0 : FractionalIdeal (𝓞 k)⁰ k) * (M : FractionalIdeal (𝓞 k)⁰ k))
            ⟨x.val, by rw [← h1]; exact x.property⟩
          have hd : x.val - (lift q).val ∈ ((I * M : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k) := by
            rw [h2]
            let y1 : (I0 : FractionalIdeal (𝓞 k)⁰ k).coeToSubmodule := ⟨x.val, by rw [← h1]; exact x.property⟩
            let y2 : (I0 : FractionalIdeal (𝓞 k)⁰ k).coeToSubmodule := ⟨(lift q).val, by rw [← h1]; exact (lift q).property⟩
            have hsub : fractionalIdealQuotientMk (I0 : FractionalIdeal (𝓞 k)⁰ k)
                ((I0 : FractionalIdeal (𝓞 k)⁰ k) * (M : FractionalIdeal (𝓞 k)⁰ k)) (y1 - y2) = 0 := by
              rw [map_sub, hlift_spec q, sub_self]
            exact (fractionalIdealQuotientMk_eq_zero_iff _ _ _).1 hsub
          exact ⟨(q, ⟨x.val - (lift q).val, hd⟩), Subtype.ext (by change (lift q).val + (x.val - (lift q).val) = x.val; ring)⟩⟩
    have h_primal_part : realWeightedIntegrand η δ I (D * u)⁻¹ h =
        ∑ q : R, κ q * ∑' ℓ : {ℓ : k // ℓ ∈ ((I * M : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k)},
          RayParity.gδ k δ (RayParity.Q k (RayTheta.q k (D * u)⁻¹ h)
            (cI • Theta.traceEmbedding k ((lift q).val + ℓ.val))) := by
      unfold realWeightedIntegrand
      rw [← partEquiv.tsum_eq]
      have hterm_eq (p : R × {ℓ : k // ℓ ∈ ((I * M : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k)}) :
          η (Theta.integralElementIdeal I (partEquiv p)) * realSignProd k δ (partEquiv p).val *
            RayParity.gδ k δ (RayParity.Q k (RayTheta.q k (D * u)⁻¹ h)
              ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
                (-1 / (Module.finrank ℚ k : ℝ)) • Theta.traceEmbedding k (partEquiv p).val)) =
          κ p.1 * RayParity.gδ k δ (RayParity.Q k (RayTheta.q k (D * u)⁻¹ h)
            (cI • Theta.traceEmbedding k ((lift p.1).val + p.2.val))) := by
        rw [hκ_eq (partEquiv p)]
        have hp_mk : fractionalIdealQuotientMk (I0 : FractionalIdeal (𝓞 k)⁰ k)
            ((I0 : FractionalIdeal (𝓞 k)⁰ k) * (M : FractionalIdeal (𝓞 k)⁰ k))
            ⟨(partEquiv p).val, by rw [← h1]; exact (partEquiv p).property⟩ = p.1 :=
          hmk_add p.1 p.2
        rw [hp_mk]
        rfl
      rw [tsum_congr hterm_eq]
      have h_summ : Summable (fun p : R × {ℓ : k // ℓ ∈ ((I * M : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k)} ↦
          κ p.1 * RayParity.gδ k δ (RayParity.Q k (RayTheta.q k (D * u)⁻¹ h)
            (cI • Theta.traceEmbedding k ((lift p.1).val + p.2.val)))) := by
        refine Summable.of_norm ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2
          ⟨fun q ↦ ((hP_q q).1.mul_left ‖κ q‖).congr fun ℓ ↦ (norm_mul _ _).symm,
           (hasSum_fintype _).summable⟩)
      rw [h_summ.tsum_prod, tsum_fintype]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hsq : HasSum (fun ℓ : {ℓ : k // ℓ ∈ ((I * M : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k)} ↦
          RayParity.gδ k δ (RayParity.Q k (RayTheta.q k (D * u)⁻¹ h)
            (cI • Theta.traceEmbedding k ((lift q).val + ℓ.val))))
          (∑' ℓ : {ℓ : k // ℓ ∈ ((I * M : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k)},
            RayParity.gδ k δ (RayParity.Q k (RayTheta.q k (D * u)⁻¹ h)
              (cI • Theta.traceEmbedding k ((lift q).val + ℓ.val)))) :=
        (Summable.of_norm (hP_q q).1).hasSum
      exact (hsq.mul_left (κ q)).tsum_eq
    -- Evaluate the Poisson prefactor: `((Nm(I*M) * √|discr k| * cI^n * J q)⁻¹ : ℂ) = √|discr k| * u`.
    have hpref : (((FractionalIdeal.absNorm ((I * M : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k) : ℝ) *
          Real.sqrt |(NumberField.discr k : ℝ)| * cI ^ Module.finrank ℚ k *
          RayParity.J k (RayTheta.q k (D * u)⁻¹ h) : ℝ) : ℂ)⁻¹ =
        ((Real.sqrt ((|NumberField.discr k| : ℤ) : ℝ) * u : ℝ) : ℂ) := by
      have hcn : cI ^ Module.finrank ℚ k =
          ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ))⁻¹ := by
        dsimp [cI]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (fractionalIdeal_absNorm_pos I).le]
        have hn : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
        rw [show (-1 / (Module.finrank ℚ k : ℝ)) * (Module.finrank ℚ k : ℝ) = -1 by field_simp [hn],
          Real.rpow_neg_one]
      have hJ_q : RayParity.J k (RayTheta.q k (D * u)⁻¹ h) = (D * u)⁻¹ := by
        unfold RayParity.J RayTheta.q
        have hmult_sum : ∑ v : NumberField.InfinitePlace k, (v.mult : ℝ) = (Module.finrank ℚ k : ℝ) := by
          exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := k)
        have hn : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
        have hexp_sum : ∑ v : NumberField.InfinitePlace k, (v.mult : ℝ) * h.val v = 0 := by
          have hmem : RayCoset.weightedLogSum k h.val = 0 := h.property
          rw [RayCoset.weightedLogSum] at hmem
          simpa only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
            smul_eq_mul] using hmem
        have hterm (v : NumberField.InfinitePlace k) :
            ((D * u)⁻¹ ^ (Module.finrank ℚ k : ℝ)⁻¹ * Real.exp (h.val v)) ^ v.mult =
              (D * u)⁻¹ ^ ((v.mult : ℝ) / (Module.finrank ℚ k : ℝ)) * Real.exp ((v.mult : ℝ) * h.val v) := by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hdu_pos.le, ← Real.exp_nat_mul]
          congr 2; ring
        simp_rw [hterm]
        rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hdu_pos, ← Real.exp_sum, ← Finset.sum_div,
          hmult_sum, div_self hn, Real.rpow_one, hexp_sum, Real.exp_zero, mul_one]
      have hNIM : (FractionalIdeal.absNorm ((I * M : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k) : ℝ) =
          (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) * (m.absNorm : ℝ) := by
        rw [Units.val_mul, map_mul, rayIdealFractionalIdeal_coe, FractionalIdeal.coeIdeal_absNorm,
          Rat.cast_mul, Rat.cast_natCast]
      have hd_eq : |(NumberField.discr k : ℝ)| = ((|NumberField.discr k| : ℤ) : ℝ) := by norm_cast
      have hN_ne : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ≠ 0 :=
        (fractionalIdeal_absNorm_pos I).ne'
      have hsq : Real.sqrt ((|NumberField.discr k| : ℤ) : ℝ) * Real.sqrt ((|NumberField.discr k| : ℤ) : ℝ) =
          ((|NumberField.discr k| : ℤ) : ℝ) := Real.mul_self_sqrt hdiscr_pos.le
      have hsq_ne : Real.sqrt ((|NumberField.discr k| : ℤ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hdiscr_pos).ne'
      rw [hNIM, hcn, hJ_q, hd_eq, ← Complex.ofReal_inv]
      congr 1
      dsimp [D]
      field_simp [hN_ne, hm_norm_pos.ne', hu.ne', hsq_ne, hdiscr_pos.ne']
      nlinarith [hsq]
    -- Match the dual kernel with `RayTheta.q k u (-h)` and `cJ`.
    have hdual_ker (β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)}) :
        RayParity.gδ k δ (RayParity.Q k (fun v ↦ (RayTheta.q k (D * u)⁻¹ h v)⁻¹)
          (cI⁻¹ • Theta.traceEmbedding k β.val)) =
        RayParity.gδ k δ (RayParity.Q k (RayTheta.q k u (-h))
          ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^
            (-1 / (Module.finrank ℚ k : ℝ)) • Theta.traceEmbedding k β.val)) := by
      rw [Q_smul_eq, Q_smul_eq]
      congr 1
      have hNJ : (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 k)⁰ k) : ℝ) =
          (D * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ))⁻¹ := by
        have h1 := Theta.absNorm_traceDualIdealUnit k (I * M)
        rw [Theta.absNorm_traceDual_one, Units.val_mul, map_mul, rayIdealFractionalIdeal_coe,
          FractionalIdeal.coeIdeal_absNorm] at h1
        have h2 := congrArg (fun r : ℚ ↦ (r : ℝ)) h1
        simp only [Rat.cast_mul, Rat.cast_inv, Rat.cast_abs, Rat.cast_intCast, Rat.cast_natCast] at h2
        rw [h2, show |(NumberField.discr k : ℝ)| = ((|NumberField.discr k| : ℤ) : ℝ) by norm_cast]
        dsimp [D]; field_simp [hdiscr_pos.ne', hm_norm_pos.ne', (fractionalIdeal_absNorm_pos I).ne']
      congr 1
      funext v
      set r : ℝ := (Module.finrank ℚ k : ℝ)⁻¹
      have h1 : -1 / (Module.finrank ℚ k : ℝ) = -r := by dsimp [r]; ring
      rw [hNJ, RayTheta.q, RayTheta.q, h1]
      simp only [Submodule.coe_neg, Pi.neg_apply, Real.exp_neg, mul_inv]
      have hcI_inv : cI⁻¹ = (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^ r := by
        dsimp [cI]; rw [h1, Real.rpow_neg (fractionalIdeal_absNorm_pos I).le, inv_inv]
      have hdu_inv : (((D * u)⁻¹) ^ r)⁻¹ = D ^ r * u ^ r := by
        rw [Real.inv_rpow (mul_pos hD_pos hu).le, inv_inv, Real.mul_rpow hD_pos.le hu.le]
      have hNJ_pow : (D⁻¹ * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ)⁻¹) ^ (-r) =
          D ^ r * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 k)⁰ k) : ℝ) ^ r := by
        rw [Real.mul_rpow (inv_pos.2 hD_pos).le (inv_pos.2 (fractionalIdeal_absNorm_pos I)).le,
          Real.rpow_neg (inv_pos.2 hD_pos).le, Real.inv_rpow hD_pos.le, inv_inv,
          Real.rpow_neg (inv_pos.2 (fractionalIdeal_absNorm_pos I)).le,
          Real.inv_rpow (fractionalIdeal_absNorm_pos I).le, inv_inv]
      rw [hcI_inv, ← mul_inv D u, hdu_inv, hNJ_pow]
      ring
    -- Evaluate the finite Gauss-sum packet for every `β ∈ J`.
    have h_packet (β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)}) :
        (∑ q : R, κ q * Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
            ((Algebra.trace ℚ k (β.val * (lift q).val) : ℚ) : ℂ))) =
        τ * η b * realSignProd k δ β₀.val *
          ((conjugateRayCharacter η) (Theta.integralElementIdeal J β) * realSignProd k δ β.val) := by
      -- Pick totally positive `γ ∈ a` with `γ - 1 ∈ m` and totally positive `c_b ∈ b` with `c_b - 1 ∈ m`.
      obtain ⟨γ, hγ_a, hγ_m, hγ_pos⟩ := exists_totPos_mem_congr_one ha hm hcop
      obtain ⟨c_b, hcb_b, hcb_m, hcb_pos⟩ := exists_totPos_mem_congr_one hb_ne hm (sup_comm m b ▸ hbcop)
      have hIJ : (I : FractionalIdeal (𝓞 k)⁰ k) * (J : FractionalIdeal (𝓞 k)⁰ k) =
          (L : FractionalIdeal (𝓞 k)⁰ k) := by
        have hJ_coe := Theta.coe_traceDualIdealUnit_eq_dual_one_mul_inv k (I * M)
        have hL_coe' := Theta.coe_traceDualIdealUnit_eq_dual_one_mul_inv k M
        change (I : FractionalIdeal (𝓞 k)⁰ k) *
            (Theta.traceDualIdealUnit k (I * M) : FractionalIdeal (𝓞 k)⁰ k) =
          (Theta.traceDualIdealUnit k M : FractionalIdeal (𝓞 k)⁰ k)
        rw [hJ_coe, hL_coe', Units.val_mul, mul_inv_rev]
        calc (I : FractionalIdeal (𝓞 k)⁰ k) *
              (FractionalIdeal.dual ℤ ℚ 1 * ((M : FractionalIdeal (𝓞 k)⁰ k)⁻¹ * (I : FractionalIdeal (𝓞 k)⁰ k)⁻¹))
          _ = FractionalIdeal.dual ℤ ℚ 1 * (M : FractionalIdeal (𝓞 k)⁰ k)⁻¹ *
                ((I : FractionalIdeal (𝓞 k)⁰ k) * (I : FractionalIdeal (𝓞 k)⁰ k)⁻¹) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ (Units.ne_zero I), mul_one]
      have hγ_I : (γ : k) ∈ (I : FractionalIdeal (𝓞 k)⁰ k) := by
        change algebraMap (𝓞 k) k γ ∈ ((a : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k)
        exact (FractionalIdeal.mem_coeIdeal _).2 ⟨γ, hγ_a, rfl⟩
      have hξ_L : (γ : k) * β.val ∈ (L : FractionalIdeal (𝓞 k)⁰ k) := by
        rw [← hIJ]; exact FractionalIdeal.mul_mem_mul hγ_I β.property
      let t_ξ : rayTraceQuotient m := fractionalIdealQuotientMk _ (codifferentFractionalIdeal k)
        ⟨(γ : k) * β.val, by rw [← hL_coe]; exact hξ_L⟩
      let t₀ : rayTraceQuotient m := fractionalIdealQuotientMk _ (codifferentFractionalIdeal k) β₀
      obtain ⟨u_k, hu_k⟩ := hgen.2 t_ξ
      have htk : t_ξ = u_k • t₀ := hu_k.symm
      -- Phase relation: for every `q : R`, `exp(2πi Tr(β * lift q)) = e₀ (u_k * red q)`.
      have hphase (q : R) :
          Complex.exp ((2 * Real.pi : ℝ) * Complex.I * ((Algebra.trace ℚ k (β.val * (lift q).val) : ℚ) : ℂ)) =
            e₀ (u_k * Theta.coprimeIdealResidueReduction k m (a : Ideal (𝓞 k)) hm ha hcop q) := by
        have hlift_mem : (lift q).val ∈ ((a : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k) := by
          simpa [I] using (lift q).property
        obtain ⟨α, hα_a, hα_eq⟩ := (FractionalIdeal.mem_coeIdeal _).1 hlift_mem
        have hred : Theta.coprimeIdealResidueReduction k m (a : Ideal (𝓞 k)) hm ha hcop q =
            Ideal.Quotient.mk m α := by
          rw [← hlift_spec q]
          have hsub_eq : (⟨(lift q).val, by rw [← h1]; exact (lift q).property⟩ :
              {y : k // y ∈ (I0 : FractionalIdeal (𝓞 k)⁰ k)}) =
              ⟨algebraMap (𝓞 k) k α, by
                dsimp only [I0]; rw [rayIdealFractionalIdeal_coe]
                exact (FractionalIdeal.mem_coeIdeal _).2 ⟨α, hα_a, rfl⟩⟩ :=
            Subtype.ext hα_eq.symm
          rw [hsub_eq]
          change Theta.coprimeIdealResidueReduction k m (a : Ideal (𝓞 k)) hm ha hcop
            (fractionalIdealQuotientMk (rayIdealFractionalIdeal k (a : Ideal (𝓞 k)) ha : FractionalIdeal (𝓞 k)⁰ k)
              ((rayIdealFractionalIdeal k (a : Ideal (𝓞 k)) ha : FractionalIdeal (𝓞 k)⁰ k) *
                (rayIdealFractionalIdeal k m hm : FractionalIdeal (𝓞 k)⁰ k))
              ⟨algebraMap (𝓞 k) k α, _⟩) = Ideal.Quotient.mk m α
          rw [Theta.coprimeIdealResidueReduction_mk m (a : Ideal (𝓞 k)) hm ha hcop α hα_a]
        rw [hred]
        have hphase_eq : Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
              ((Algebra.trace ℚ k (β.val * (lift q).val) : ℚ) : ℂ)) =
            rationalTracePhase (Algebra.trace ℚ k ((α : k) * ((γ : k) * β.val))) := by
          have hdiff_mem : ((α : k) * ((γ : k) * β.val) - β.val * (lift q).val) ∈
              codifferentFractionalIdeal k := by
            have h1 : ((α : k) * ((γ : k) * β.val) - β.val * (lift q).val) =
                ((γ - 1 : 𝓞 k) : k) * (lift q).val * β.val := by
              rw [← hα_eq]; simp [map_sub, map_one]; ring
            rw [h1]
            have hγm_M : ((γ - 1 : 𝓞 k) : k) ∈ (M : FractionalIdeal (𝓞 k)⁰ k) := by
              rw [rayIdealFractionalIdeal_coe]
              exact (FractionalIdeal.mem_coeIdeal _).2 ⟨γ - 1, hγ_m, rfl⟩
            have hprod_IM : ((γ - 1 : 𝓞 k) : k) * (lift q).val ∈
                ((I * M : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k) := by
              rw [Units.val_mul, mul_comm (I : FractionalIdeal (𝓞 k)⁰ k)]
              exact FractionalIdeal.mul_mem_mul hγm_M (lift q).property
            have hprod_dual : ((γ - 1 : 𝓞 k) : k) * (lift q).val * β.val ∈
                (Theta.traceDualIdealUnit k 1 : FractionalIdeal (𝓞 k)⁰ k) := by
              have hJJ : ((I * M : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k) *
                  (J : FractionalIdeal (𝓞 k)⁰ k) = (Theta.traceDualIdealUnit k 1 : FractionalIdeal (𝓞 k)⁰ k) := by
                have hJ_coe := Theta.coe_traceDualIdealUnit_eq_dual_one_mul_inv k (I * M)
                change ((I * M : (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k) *
                    (Theta.traceDualIdealUnit k (I * M) : FractionalIdeal (𝓞 k)⁰ k) =
                  FractionalIdeal.dual ℤ ℚ 1
                rw [hJ_coe, mul_comm (FractionalIdeal.dual ℤ ℚ 1), ← mul_assoc,
                  mul_inv_cancel₀ (Units.ne_zero (I * M)), one_mul]
              rw [← hJJ]
              exact FractionalIdeal.mul_mem_mul hprod_IM β.property
            exact hprod_dual
          have htr_int : ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ k ((α : k) * ((γ : k) * β.val) - β.val * (lift q).val) := by
            have hmem : ((α : k) * ((γ : k) * β.val) - β.val * (lift q).val) ∈
                FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 k)⁰ k) := hdiff_mem
            rw [FractionalIdeal.mem_dual one_ne_zero] at hmem
            have h1 := hmem 1 (by simp)
            rw [Algebra.traceForm_apply, mul_one] at h1
            exact h1
          have htr_phase : rationalTracePhase (Algebra.trace ℚ k ((α : k) * ((γ : k) * β.val))) =
              rationalTracePhase (Algebra.trace ℚ k (β.val * (lift q).val)) := by
            have h1 : rationalTracePhase (Algebra.trace ℚ k ((α : k) * ((γ : k) * β.val) - β.val * (lift q).val)) = 1 :=
              (rationalTracePhase_eq_one_iff _).2 htr_int
            rw [map_sub, AddChar.map_sub_eq_div,
              div_eq_one_iff_eq (show rationalTracePhase _ ≠ 0 from Complex.exp_ne_zero _)] at h1
            exact h1
          rw [htr_phase, rationalTracePhase_apply]
          congr 1; push_cast; ring
        rw [hphase_eq]
        dsimp only [e₀]
        rw [rayTraceGeneratorChar_apply, rayTraceQuotientPairing_balance, ← htk]
        have hp := rayTraceQuotientPairing_mk m hm α
          (⟨(γ : k) * β.val, by rw [← hL_coe]; exact hξ_L⟩ :
            ((m : FractionalIdeal (𝓞 k)⁰ k)⁻¹ * codifferentFractionalIdeal k).coeToSubmodule)
        exact hp.symm
      -- Rewrite the finite sum as `(η a)⁻¹ * finiteRingFourier e₀ (unitCharExtend χ) u_k`.
      have h_fourier : (∑ q : R, κ q * Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
            ((Algebra.trace ℚ k (β.val * (lift q).val) : ℚ) : ℂ))) =
          (η (a : Ideal (𝓞 k)))⁻¹ * (starRingEnd ℂ) (unitCharExtend χ u_k) * τ := by
        simp_rw [hphase]
        have h_sum_eq : (∑ q : R, κ q * e₀ (u_k * Theta.coprimeIdealResidueReduction k m (a : Ideal (𝓞 k)) hm ha hcop q)) =
            (η (a : Ideal (𝓞 k)))⁻¹ * finiteRingFourier e₀ (unitCharExtend χ) u_k := by
          unfold finiteRingFourier
          rw [Finset.mul_sum]
          calc (∑ q : R, κ q * e₀ (u_k * Theta.coprimeIdealResidueReduction k m (a : Ideal (𝓞 k)) hm ha hcop q))
            _ = ∑ q : R, (η (a : Ideal (𝓞 k)))⁻¹ *
                  (unitCharExtend χ (Theta.coprimeIdealResidueReduction k m (a : Ideal (𝓞 k)) hm ha hcop q) *
                    e₀ (u_k * Theta.coprimeIdealResidueReduction k m (a : Ideal (𝓞 k)) hm ha hcop q)) :=
                  Finset.sum_congr rfl fun q _ ↦ by dsimp [κ]; ring
            _ = _ := Equiv.sum_comp
                  (Theta.coprimeIdealResidueReduction k m (a : Ideal (𝓞 k)) hm ha hcop).toEquiv
                  (fun z : 𝓞 k ⧸ m ↦ (η (a : Ideal (𝓞 k)))⁻¹ * (unitCharExtend χ z * e₀ (u_k * z)))
        rw [h_sum_eq, primitiveUnitChar_fourier e₀ he₀ χ hχ u_k]
        dsimp [τ]; ring
      -- Connect `unitCharExtend χ u_k` to `η(J_β) * realSignProd δ β`.
      have h_rel : (η (a : Ideal (𝓞 k)))⁻¹ * η (Theta.integralElementIdeal J β) *
            realSignProd k δ β.val * realSignProd k δ β₀.val =
          unitCharExtend χ u_k * η b := by
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective u_k
        have hdiff_codiff : ((γ : k) * β.val - (r : k) * β₀.val) ∈ codifferentFractionalIdeal k := by
          have hsub0 : fractionalIdealQuotientMk _ (codifferentFractionalIdeal k)
              (⟨(γ : k) * β.val, by rw [← hL_coe]; exact hξ_L⟩ - r • β₀) = 0 := by
            rw [map_sub, map_smul]
            change t_ξ - Ideal.Quotient.mk m r • t₀ = 0
            rw [hr, htk, sub_self]
          exact (fractionalIdealQuotientMk_eq_zero_iff _ _ _).1 hsub0
        have hL_eq_bβ₀ : FractionalIdeal.spanSingleton (𝓞 k)⁰ β₀.val =
            (b : FractionalIdeal (𝓞 k)⁰ k) * (L : FractionalIdeal (𝓞 k)⁰ k) := by
          rw [hL_coe]; exact hβ₀_span
        have hcb_div_β₀ : (c_b : k) * β₀.val⁻¹ ∈ (L : FractionalIdeal (𝓞 k)⁰ k)⁻¹ := by
          have hmem : (c_b : k) ∈ (b : FractionalIdeal (𝓞 k)⁰ k) :=
            (FractionalIdeal.mem_coeIdeal _).2 ⟨c_b, hcb_b, rfl⟩
          have hβ₀_inv : β₀.val⁻¹ ∈ (FractionalIdeal.spanSingleton (𝓞 k)⁰ β₀.val)⁻¹ := by
            rw [FractionalIdeal.spanSingleton_inv]
            exact FractionalIdeal.mem_spanSingleton_self _ _
          have hprod : (c_b : k) * β₀.val⁻¹ ∈ (b : FractionalIdeal (𝓞 k)⁰ k) *
              (FractionalIdeal.spanSingleton (𝓞 k)⁰ β₀.val)⁻¹ :=
            FractionalIdeal.mul_mem_mul hmem hβ₀_inv
          rw [hL_eq_bβ₀, mul_inv_rev, ← mul_assoc, mul_comm (b : FractionalIdeal (𝓞 k)⁰ k),
            mul_assoc, mul_inv_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.2 hb_ne), mul_one] at hprod
          exact hprod
        have hα_int : (c_b : k) * β₀.val⁻¹ * ((γ : k) * β.val) ∈ (1 : FractionalIdeal (𝓞 k)⁰ k) := by
          have := FractionalIdeal.mul_mem_mul hcb_div_β₀ hξ_L
          rwa [inv_mul_cancel₀ (Units.ne_zero L)] at this
        obtain ⟨α, hα_eq⟩ := (FractionalIdeal.mem_one_iff (𝓞 k)⁰).1 hα_int
        have hα_mod : Ideal.Quotient.mk m α = u_k := by
          have hsub_m : (α : k) - (c_b * r : 𝓞 k) ∈ (m : FractionalIdeal (𝓞 k)⁰ k) := by
            have heq : (α : k) - (c_b * r : 𝓞 k) =
                ((c_b : k) * β₀.val⁻¹) * ((γ : k) * β.val - (r : k) * β₀.val) := by
              have hα_val : (α : k) = (c_b : k) * β₀.val⁻¹ * ((γ : k) * β.val) := hα_eq
              have hn : β₀.val ≠ 0 := hβ₀_ne
              rw [hα_val, show ((c_b * r : 𝓞 k) : k) = (c_b : k) * (r : k) from rfl, mul_sub]
              congr 1
              calc
                (c_b : k) * (r : k) = (c_b : k) * (β₀.val⁻¹ * β₀.val) * (r : k) := by rw [inv_mul_cancel₀ hn, mul_one]
                _ = _ := by ring
            rw [heq]
            have hprod := FractionalIdeal.mul_mem_mul hcb_div_β₀ hdiff_codiff
            have hLcod : (L : FractionalIdeal (𝓞 k)⁰ k)⁻¹ * codifferentFractionalIdeal k =
                (m : FractionalIdeal (𝓞 k)⁰ k) := by
              have hcod_ne : codifferentFractionalIdeal k ≠ 0 :=
                Units.ne_zero (Theta.traceDualIdealUnit k 1)
              rw [hL_coe, mul_inv_rev, inv_inv, mul_comm (codifferentFractionalIdeal k)⁻¹,
                mul_assoc, inv_mul_cancel₀ hcod_ne, mul_one]
            rwa [hLcod] at hprod
          have hsub_mem : α - c_b * r ∈ m := by
            obtain ⟨w_m, hw_m, hw_eq⟩ := (FractionalIdeal.mem_coeIdeal _).1 hsub_m
            have heq : w_m = α - c_b * r := RingOfIntegers.coe_injective (by simpa [map_sub] using hw_eq)
            rwa [← heq]
          have hmk1 : Ideal.Quotient.mk m α = Ideal.Quotient.mk m (c_b * r) :=
            Ideal.Quotient.eq.2 hsub_mem
          rw [hmk1, map_mul, (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 hcb_m, one_mul, hr]
        -- Relate `Ideal.span {α} * b * a = Ideal.span {c_b} * Ideal.span {γ} * Theta.integralElementIdeal J β`.
        have h_real_nonempty : Nonempty (RayCoset.RealPlaces k) := Fintype.card_pos_iff.1 (by
          change 0 < NumberField.InfinitePlace.nrRealPlaces k
          rw [nrRealPlaces_eq_finrank_of_isTotallyReal k]; exact Module.finrank_pos)
        obtain ⟨v_real⟩ := h_real_nonempty
        have hcb_ne : c_b ≠ 0 := fun h0 ↦ by
          have := hcb_pos (RayCoset.realEmbedding k v_real); simp [h0] at this
        have hγ_ne : γ ≠ 0 := fun h0 ↦ by
          have := hγ_pos (RayCoset.realEmbedding k v_real); simp [h0] at this
        have hideal : Ideal.span {α} * b * (a : Ideal (𝓞 k)) =
            Ideal.span {c_b} * Ideal.span {γ} * Theta.integralElementIdeal J β := by
          apply FractionalIdeal.coeIdeal_injective (K := k)
          dsimp only
          simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
          rw [Theta.integralElementIdeal_coe]
          have hα_span : FractionalIdeal.spanSingleton (𝓞 k)⁰ (α : k) =
              FractionalIdeal.spanSingleton (𝓞 k)⁰ (c_b : k) *
                (FractionalIdeal.spanSingleton (𝓞 k)⁰ β₀.val)⁻¹ *
                (FractionalIdeal.spanSingleton (𝓞 k)⁰ (γ : k) *
                  FractionalIdeal.spanSingleton (𝓞 k)⁰ β.val) := by
            have hα_val : (α : k) = (c_b : k) * β₀.val⁻¹ * ((γ : k) * β.val) := hα_eq
            rw [hα_val, map_mul (FractionalIdeal.spanSingleton (𝓞 k)⁰),
              map_mul (FractionalIdeal.spanSingleton (𝓞 k)⁰),
              map_mul (FractionalIdeal.spanSingleton (𝓞 k)⁰),
              ← FractionalIdeal.spanSingleton_inv]
          have hJ_inv : (J : FractionalIdeal (𝓞 k)⁰ k)⁻¹ =
              (I : FractionalIdeal (𝓞 k)⁰ k) * (L : FractionalIdeal (𝓞 k)⁰ k)⁻¹ := by
            have := congrArg Inv.inv hIJ
            rw [mul_inv_rev] at this
            calc (J : FractionalIdeal (𝓞 k)⁰ k)⁻¹
              _ = (I : FractionalIdeal (𝓞 k)⁰ k) * ((I : FractionalIdeal (𝓞 k)⁰ k)⁻¹ * (J : FractionalIdeal (𝓞 k)⁰ k)⁻¹) := by
                    rw [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero I), one_mul]
              _ = (I : FractionalIdeal (𝓞 k)⁰ k) * ((J : FractionalIdeal (𝓞 k)⁰ k)⁻¹ * (I : FractionalIdeal (𝓞 k)⁰ k)⁻¹) := by
                    rw [mul_comm (I : FractionalIdeal (𝓞 k)⁰ k)⁻¹]
              _ = (I : FractionalIdeal (𝓞 k)⁰ k) * (L : FractionalIdeal (𝓞 k)⁰ k)⁻¹ := by rw [← this]
          rw [hα_span, hL_eq_bβ₀, mul_inv_rev, hJ_inv]
          change FractionalIdeal.spanSingleton (𝓞 k)⁰ (c_b : k) *
              ((L : FractionalIdeal (𝓞 k)⁰ k)⁻¹ * (b : FractionalIdeal (𝓞 k)⁰ k)⁻¹) *
              (FractionalIdeal.spanSingleton (𝓞 k)⁰ (γ : k) * FractionalIdeal.spanSingleton (𝓞 k)⁰ β.val) *
              (b : FractionalIdeal (𝓞 k)⁰ k) * (I : FractionalIdeal (𝓞 k)⁰ k) = _
          calc FractionalIdeal.spanSingleton (𝓞 k)⁰ (c_b : k) *
                ((L : FractionalIdeal (𝓞 k)⁰ k)⁻¹ * (b : FractionalIdeal (𝓞 k)⁰ k)⁻¹) *
                (FractionalIdeal.spanSingleton (𝓞 k)⁰ (γ : k) * FractionalIdeal.spanSingleton (𝓞 k)⁰ β.val) *
                (b : FractionalIdeal (𝓞 k)⁰ k) * (I : FractionalIdeal (𝓞 k)⁰ k)
            _ = FractionalIdeal.spanSingleton (𝓞 k)⁰ (c_b : k) * FractionalIdeal.spanSingleton (𝓞 k)⁰ (γ : k) *
                  (FractionalIdeal.spanSingleton (𝓞 k)⁰ β.val *
                    ((I : FractionalIdeal (𝓞 k)⁰ k) * (L : FractionalIdeal (𝓞 k)⁰ k)⁻¹)) *
                  ((b : FractionalIdeal (𝓞 k)⁰ k)⁻¹ * (b : FractionalIdeal (𝓞 k)⁰ k)) := by ac_rfl
            _ = _ := by rw [inv_mul_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.2 hb_ne), mul_one]
        have hη_id := congrArg η hideal
        rw [η.map_mul', η.map_mul', η.map_mul', η.map_mul',
          η.map_span' c_b hcb_ne hcb_m hcb_pos,
          η.map_span' γ hγ_ne hγ_m hγ_pos, one_mul, one_mul] at hη_id
        have hs_α : realSignProd k δ (α : k) = realSignProd k δ β.val * realSignProd k δ β₀.val := by
          change realSignProd k δ (algebraMap (𝓞 k) k α) = _
          rw [hα_eq, realSignProd_mul, realSignProd_mul, realSignProd_mul, realSignProd_inv,
            realSignProd_eq_one_of_totPos δ hcb_pos, realSignProd_eq_one_of_totPos δ hγ_pos,
            one_mul, one_mul, mul_comm]
        have hu_val := h_span_unitChar α
        rw [hα_mod, hs_α] at hu_val
        calc (η (a : Ideal (𝓞 k)))⁻¹ * η (Theta.integralElementIdeal J β) *
              realSignProd k δ β.val * realSignProd k δ β₀.val
          _ = (η (a : Ideal (𝓞 k)))⁻¹ * (η (Ideal.span {α}) * η b * η (a : Ideal (𝓞 k))) *
                (realSignProd k δ β.val * realSignProd k δ β₀.val) := by rw [hη_id]; ring
          _ = (η (Ideal.span {α}) * (realSignProd k δ β.val * realSignProd k δ β₀.val)) * η b *
                ((η (a : Ideal (𝓞 k)))⁻¹ * η (a : Ideal (𝓞 k))) := by ring
          _ = unitCharExtend χ u_k * η b := by rw [hu_val, inv_mul_cancel₀ hηa_ne, mul_one]
      -- Take conjugate of `h_rel` and substitute into `h_fourier`!
      have h_rel_conj := congrArg (starRingEnd ℂ) h_rel
      rw [map_mul, map_mul, map_mul, map_mul, map_inv₀, realSignProd_conj, realSignProd_conj,
        ← RCLike.inv_eq_conj hηa_norm, inv_inv, ← RCLike.inv_eq_conj hηb_norm] at h_rel_conj
      have hηb_ne : η b ≠ 0 := norm_ne_zero_iff.1 (by rw [hηb_norm]; exact one_ne_zero)
      have hsq_β₀ : realSignProd k δ β₀.val * realSignProd k δ β₀.val = 1 :=
        realSignProd_mul_self δ hβ₀_ne
      rw [h_fourier]
      change (η (a : Ideal (𝓞 k)))⁻¹ * (starRingEnd ℂ) (unitCharExtend χ u_k) * τ =
        τ * η b * realSignProd k δ β₀.val *
          ((starRingEnd ℂ) (η (Theta.integralElementIdeal J β)) * realSignProd k δ β.val)
      have hstar_u : (starRingEnd ℂ) (unitCharExtend χ u_k) =
          η b * (η (a : Ideal (𝓞 k)) * (starRingEnd ℂ) (η (Theta.integralElementIdeal J β)) *
            realSignProd k δ β.val * realSignProd k δ β₀.val) := by
        rw [h_rel_conj, ← mul_assoc, mul_comm (η b), mul_assoc, mul_inv_cancel₀ hηb_ne, mul_one]
      rw [hstar_u]
      have h_cancel : (η (a : Ideal (𝓞 k)))⁻¹ * η (a : Ideal (𝓞 k)) = 1 := inv_mul_cancel₀ hηa_ne
      linear_combination (τ * η b * (starRingEnd ℂ) (η (Theta.integralElementIdeal J β)) *
        realSignProd k δ β.val * realSignProd k δ β₀.val) * h_cancel
    -- Substitute `hP_q`, `hpref`, swap finite sum over `q` with `∑' β ∈ J`, and apply `h_packet` + `hdual_ker`!
    rw [h_primal_part]
    simp_rw [(hP_q _).2.2, hpref]
    have h_swap : (∑ q : R, κ q * (((Real.sqrt ((|NumberField.discr k| : ℤ) : ℝ) * u : ℝ) : ℂ) *
          RayParity.εδ k δ * ∑' β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)},
            Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
              ((Algebra.trace ℚ k (β.val * (lift q).val) : ℚ) : ℂ)) *
            RayParity.gδ k δ (RayParity.Q k (fun v ↦ (RayTheta.q k (D * u)⁻¹ h v)⁻¹)
              (cI⁻¹ • Theta.traceEmbedding k β.val)))) =
        ((Real.sqrt ((|NumberField.discr k| : ℤ) : ℝ) * u : ℝ) : ℂ) * RayParity.εδ k δ *
          ∑' β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)},
            (∑ q : R, κ q * Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
              ((Algebra.trace ℚ k (β.val * (lift q).val) : ℚ) : ℂ))) *
            RayParity.gδ k δ (RayParity.Q k (fun v ↦ (RayTheta.q k (D * u)⁻¹ h v)⁻¹)
              (cI⁻¹ • Theta.traceEmbedding k β.val)) := by
      have h_mul_pull (q : R) :
          κ q * (((Real.sqrt ((|NumberField.discr k| : ℤ) : ℝ) * u : ℝ) : ℂ) * RayParity.εδ k δ *
            ∑' β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)},
              Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
                ((Algebra.trace ℚ k (β.val * (lift q).val) : ℚ) : ℂ)) *
              RayParity.gδ k δ (RayParity.Q k (fun v ↦ (RayTheta.q k (D * u)⁻¹ h v)⁻¹)
                (cI⁻¹ • Theta.traceEmbedding k β.val))) =
          ((Real.sqrt ((|NumberField.discr k| : ℤ) : ℝ) * u : ℝ) : ℂ) * RayParity.εδ k δ *
            ∑' β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)},
              (κ q * Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
                ((Algebra.trace ℚ k (β.val * (lift q).val) : ℚ) : ℂ))) *
              RayParity.gδ k δ (RayParity.Q k (fun v ↦ (RayTheta.q k (D * u)⁻¹ h v)⁻¹)
                (cI⁻¹ • Theta.traceEmbedding k β.val)) := by
        calc κ q * (((Real.sqrt ((|NumberField.discr k| : ℤ) : ℝ) * u : ℝ) : ℂ) * RayParity.εδ k δ *
              ∑' β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)},
                Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
                  ((Algebra.trace ℚ k (β.val * (lift q).val) : ℚ) : ℂ)) *
                RayParity.gδ k δ (RayParity.Q k (fun v ↦ (RayTheta.q k (D * u)⁻¹ h v)⁻¹)
                  (cI⁻¹ • Theta.traceEmbedding k β.val)))
          _ = ((Real.sqrt ((|NumberField.discr k| : ℤ) : ℝ) * u : ℝ) : ℂ) * RayParity.εδ k δ *
                (κ q * ∑' β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)},
                  Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
                    ((Algebra.trace ℚ k (β.val * (lift q).val) : ℚ) : ℂ)) *
                  RayParity.gδ k δ (RayParity.Q k (fun v ↦ (RayTheta.q k (D * u)⁻¹ h v)⁻¹)
                    (cI⁻¹ • Theta.traceEmbedding k β.val))) := by ring
          _ = _ := by
                apply congr_arg
                rw [← tsum_mul_left]
                exact tsum_congr fun β ↦ by ring
      simp_rw [h_mul_pull, ← Finset.mul_sum]
      apply congr_arg
      have h_summ_q (q : R) : Summable (fun β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)} ↦
          (κ q * Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
            ((Algebra.trace ℚ k (β.val * (lift q).val) : ℚ) : ℂ))) *
          RayParity.gδ k δ (RayParity.Q k (fun v ↦ (RayTheta.q k (D * u)⁻¹ h v)⁻¹)
            (cI⁻¹ • Theta.traceEmbedding k β.val))) := by
        refine Summable.of_norm (((hP_q q).2.1.mul_left ‖κ q‖).congr fun β ↦ ?_)
        rw [← norm_mul, ← mul_assoc]
      rw [← Summable.tsum_finsetSum (fun q _ ↦ h_summ_q q)]
      exact tsum_congr fun β ↦ (Finset.sum_mul _ _ _).symm
    rw [h_swap]
    have h_tsum_eq : (∑' β : {x : k // x ∈ (J : FractionalIdeal (𝓞 k)⁰ k)},
          (∑ q : R, κ q * Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
            ((Algebra.trace ℚ k (β.val * (lift q).val) : ℚ) : ℂ))) *
          RayParity.gδ k δ (RayParity.Q k (fun v ↦ (RayTheta.q k (D * u)⁻¹ h v)⁻¹)
            (cI⁻¹ • Theta.traceEmbedding k β.val))) =
        (τ * η b * realSignProd k δ β₀.val) *
          realWeightedIntegrand (conjugateRayCharacter η) δ J u (-h) := by
      unfold realWeightedIntegrand
      rw [← tsum_mul_left]
      refine tsum_congr fun β ↦ ?_
      rw [h_packet β, hdual_ker β]
      ring
    rw [h_tsum_eq]
    have hcoeff : ((Real.sqrt ((|NumberField.discr k| : ℤ) : ℝ) * u : ℝ) : ℂ) *
        RayParity.εδ k δ * (τ * η b * realSignProd k δ β₀.val) = w * ((D * u : ℝ) : ℂ) := by
      dsimp [w]
      push_cast
      have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD_pos.ne'
      field_simp [hD_ne]
    rw [← mul_assoc, hcoeff]
  -- Integrate `h_each_C` over `rayUnitHalfOpenDomain k m hm` and reindex `ClassGroup (𝓞 k)`.
  rw [realThetaSum_conj]
  unfold realThetaSum
  have h_block_eq (C : ClassGroup (𝓞 k)) :
      realWeightedBlock hm η δ
        (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k m hm C)) (D * u)⁻¹ =
      w * ((D * u : ℝ) : ℂ) * realWeightedBlock hm (conjugateRayCharacter η) δ
        (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k m hm
          (ramifiedTraceDualClassEquiv k m hm C))) u := by
    have hcls : realWeightedBlock hm (conjugateRayCharacter η) δ
        (Theta.traceDualIdealUnit k
          (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k m hm C) * M)) u =
        realWeightedBlock hm (conjugateRayCharacter η) δ
        (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k m hm
          (ramifiedTraceDualClassEquiv k m hm C))) u :=
      realWeightedBlock_class_invariant hm (conjugateRayCharacter η) δ _ _
        (Theta.mk_traceDual_mul_modulus_inverseOrdinaryClassCoprimeRepresentative k m hm C) u
    rw [← hcls, realWeightedBlock_eq_neg hm (conjugateRayCharacter η) δ _ hu]
    unfold realWeightedBlock
    rw [ite_eq_left hdu_pos,
      integral_congr_ae (Filter.Eventually.of_forall (h_each_C C)),
      integral_const_mul]
    ring
  simp_rw [h_block_eq, ← Finset.mul_sum]
  exact congrArg (_ * ·) (Equiv.sum_comp (ramifiedTraceDualClassEquiv k m hm)
    (fun C ↦ realWeightedBlock hm (conjugateRayCharacter η) δ
      (FractionalIdeal.mk0 k (Theta.inverseOrdinaryClassCoprimeRepresentative k m hm C)) u))

/-- Unified dual-conjugacy identity for every primitive non-principal narrow ray-class character
over a totally real number field `k`. -/
private theorem realThetaSum_inv {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (hprim : η.IsPrimitive) (hnon : ¬ η.IsPrincipal) :
    ∀ u : ℝ, 0 < u →
      realThetaSum hm η (realSignFinset hm η)
        ((((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)) * u)⁻¹ =
      gaussThetaFactor hm η * ((((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)) * u : ℝ) *
        (starRingEnd ℂ) (realThetaSum hm η (realSignFinset hm η) u) := by
  by_cases hmt : m = ⊤
  · subst hmt; exact realThetaSum_inv_top hm η hnon
  · exact realThetaSum_inv_ne_top hm hmt η hprim

end RealThetaPoisson

/-! ### Section 5: `New.HasThetaFold` for every primitive non-principal narrow ray-class character -/

section HasThetaFoldMain

variable (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Poisson inversion for a primitive narrow-ray character with the explicit
complex root factor, together with its Mellin-normalized ideal theta series. -/
theorem gaussThetaFold_of_isPrimitive {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (hprim : η.IsPrimitive) (hnon : ¬ η.IsPrincipal) :
    let D : ℝ := ((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)
    let a := parityList k (realSignFinset hm η)
    let ε := gaussThetaFactor hm η * (Real.sqrt D : ℂ)
    (‖ε‖ = 1 ∧ ∀ u : ℝ, 0 < u → idealTheta k a η (D * u)⁻¹ =
      ε * (starRingEnd ℂ) (idealTheta k a η u)) ∧
      New.HasThetaFold k a η (New.entireRayHeckeL k η) D := by
  set δ := realSignFinset hm η
  set a := parityList k δ
  set D : ℝ := ((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)
  have hdiscr_ge : (1 : ℝ) ≤ ((|NumberField.discr k| : ℤ) : ℝ) := by
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)
  have hm_ge : (1 : ℝ) ≤ (m.absNorm : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hm)
  have hD_ge : 1 ≤ D := one_le_mul_of_one_le_of_one_le hdiscr_ge hm_ge
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge
  have hη_bot : η ⊥ = 0 := (η.eq_zero_iff' ⊥).2 (Or.inl rfl)
  have hη_norm (I : Ideal (𝓞 k)) : ‖η I‖ ≤ 1 := by
    by_cases h0 : η I = 0
    · simp [h0]
    · have hnot : ¬ (I = ⊥ ∨ I ⊔ m ≠ ⊤) := fun hbad ↦ h0 ((η.eq_zero_iff' _).2 hbad)
      push Not at hnot
      exact le_of_eq (rayClassCharacter_norm_eq_one hm η _ hnot.1 hnot.2)
  obtain ⟨L_ent, hL_ent, _⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt k hm η
  have hL_spec : New.IsEntireRayHeckeL k η (New.entireRayHeckeL k η) := by
    rw [New.entireRayHeckeL_eq_of_isEntireRayHeckeL hL_ent]
    exact hL_ent
  have hL_eq (s : ℂ) (hs : 1 < s.re) :
      New.entireRayHeckeL k η s = ∑' I : Ideal (𝓞 k), η I * (I.absNorm : ℂ) ^ (-s) := by
    have h := hL_spec.2 s hs
    rw [ite_eq_right hnon, one_mul] at h
    exact h
  -- Derive `‖idealTheta k a η (D * u)⁻¹‖ = ‖idealTheta k a η u‖` from `realThetaSum_inv` + `realThetaSum_eq_idealThetaSeries`.
  let w := gaussThetaFactor hm η
  have hw := realThetaSum_inv hm η hprim hnon
  set c : ℂ := w * ((Real.sqrt D : ℝ) : ℂ)
  have h_theta_rel (u : ℝ) (hu : 0 < u) :
      New.idealTheta k a η (D * u)⁻¹ = c * (starRingEnd ℂ) (New.idealTheta k a η u) := by
    have hdu_pos : 0 < (D * u)⁻¹ := inv_pos.2 (mul_pos hD_pos hu)
    unfold New.idealTheta
    rw [← realThetaSum_eq_idealThetaSeries hm η δ hdu_pos,
      ← realThetaSum_eq_idealThetaSeries hm η δ hu,
      hw u hu, map_mul, Complex.conj_ofReal]
    have hsq_du : ((Real.sqrt (D * u)⁻¹ : ℝ) : ℂ) * ((D * u : ℝ) : ℂ) =
        ((Real.sqrt D : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ) := by
      have h1 : Real.sqrt (D * u)⁻¹ * (D * u) = Real.sqrt D * Real.sqrt u := by
        rw [Real.sqrt_inv, Real.sqrt_mul hD_pos.le]
        have hsqD : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD_pos.le
        have hsqu : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
        have hneD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.2 hD_pos).ne'
        have hneu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hu).ne'
        field_simp [hneD, hneu]
        nlinarith [hsqD, hsqu]
      exact_mod_cast h1
    dsimp [c]
    calc ((Real.sqrt (D * u)⁻¹ : ℝ) : ℂ) * (w * ((D * u : ℝ) : ℂ) * (starRingEnd ℂ) (realThetaSum hm η δ u))
      _ = w * (((Real.sqrt (D * u)⁻¹ : ℝ) : ℂ) * ((D * u : ℝ) : ℂ)) * (starRingEnd ℂ) (realThetaSum hm η δ u) := by ring
      _ = w * (((Real.sqrt D : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ)) * (starRingEnd ℂ) (realThetaSum hm η δ u) := by rw [hsq_du]
      _ = (w * ((Real.sqrt D : ℝ) : ℂ)) * (((Real.sqrt u : ℝ) : ℂ) * (starRingEnd ℂ) (realThetaSum hm η δ u)) := by ring
  -- Show `idealTheta k a η` is not identically zero on `(0, ∞)` (since its Mellin transform at `s = 2` is nonzero!).
  have h_exists_nz : ∃ u₀ : ℝ, 0 < u₀ ∧ New.idealTheta k a η u₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h_series_zero (u : ℝ) (hu : 0 < u) : New.idealThetaSeries k a η u = 0 := by
      have h1 := hall u hu
      unfold New.idealTheta at h1
      exact (mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hu).ne')
    have hm_zero : mellin (New.idealThetaSeries k a η) 2 = 0 := by
      unfold mellin
      rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ by rw [h_series_zero u hu, smul_zero])]
      simp
    have hm_val := (New.hasMellin_idealThetaSeries k (parityList_ne_nil k δ) hη_bot hη_norm
      (s := 2) (by norm_num)).2
    rw [hm_zero, ← hL_eq 2 (by norm_num)] at hm_val
    have hL2_ne : New.entireRayHeckeL k η 2 ≠ 0 :=
      New.entireRayHeckeL_ne_zero_of_re_gt k hm η (s := 2) (by norm_num)
    have hG2_ne : New.heckeGamma a 2 ≠ 0 := by
      rw [heckeGamma_parityList_eq_kappa k δ (by norm_num)]
      unfold RayParity.κδ
      rw [nrComplexPlaces_eq_zero_of_isTotallyReal k]
      simp only [pow_zero, inv_one, mul_one]
      refine mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by norm_num))) ?_
      rw [Finset.prod_ne_zero_iff]
      intro v _
      split_ifs
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
    exact mul_ne_zero hG2_ne hL2_ne hm_val.symm
  -- Apply `h_theta_rel` twice at `u₀` to force `‖c‖ = 1`!
  have hc_norm : ‖c‖ = 1 := by
    obtain ⟨u₀, hu₀, hnz⟩ := h_exists_nz
    have h2 := h_theta_rel (D * u₀)⁻¹ (inv_pos.2 (mul_pos hD_pos hu₀))
    have hinv : (D * (D * u₀)⁻¹)⁻¹ = u₀ := by field_simp [hD_pos.ne', hu₀.ne']
    rw [hinv, h_theta_rel u₀ hu₀, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at h2
    have hnorm := congrArg norm h2
    simp only [norm_mul, Complex.norm_conj] at hnorm
    have hsq : ‖c‖ * ‖c‖ = 1 :=
      mul_right_cancel₀ (norm_ne_zero_iff.2 hnz) (by linarith [hnorm])
    nlinarith [norm_nonneg c]
  refine ⟨⟨hc_norm,h_theta_rel⟩,?_⟩
  exact
    { c_top := η.map_top'
      c_bot := hη_bot
      c_mul := η.map_mul'
      c_norm := hη_norm
      D_ge_one := hD_ge
      L_diff := hL_spec.1
      L_eq := hL_eq
      theta_inv := fun u hu ↦ by
        rw [h_theta_rel u hu, norm_mul, hc_norm, one_mul, Complex.norm_conj] }

/-- **Hecke Theta Fold (`(F1)`) over every totally real number field `k`**:
for every nonzero modulus `m : Ideal (𝓞 k)` and every primitive non-principal narrow ray-class
character `η : DedekindZetaZeroFree.RayClassCharacter k m`, `New.HasThetaFold` holds with parity
list `parityList k (realSignFinset hm η)` (length `[k : ℚ]`), entire `L`-function
`New.entireRayHeckeL k η`, and conductor `D = |NumberField.discr k| * m.absNorm`. -/
theorem hasThetaFold_of_isPrimitive {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (hprim : η.IsPrimitive) (hnon : ¬ η.IsPrincipal) :
    New.HasThetaFold k (parityList k (realSignFinset hm η)) η
      (New.entireRayHeckeL k η) (((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)) :=
  (gaussThetaFold_of_isPrimitive k hm η hprim hnon).2

/-- **Unconditional M1 Closure (`ERH.target1_choice_of_d`)**: for **EVERY** totally real number
field `k` (abelian or non-abelian!), `ERH.Target1_choice_of_d k` holds unconditionally, wiring
`New.hasThetaFold_of_isPrimitive` directly into `ERH.target1_choice_of_d_of_hasThetaFold`. -/
theorem _root_.ERH.target1_choice_of_d
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k] :
    ERH.Target1_choice_of_d k :=
  ERH.target1_choice_of_d_of_hasThetaFold k fun m hm η hprim hnon ↦
    ⟨New.parityList k (New.realSignFinset hm η), New.entireRayHeckeL k η,
      New.parityList_length k _,
      fun hwide ↦ by rw [New.realSignFinset_eq_empty_of_wide hm η hwide, New.parityList_empty],
      by simpa only [Int.cast_abs] using New.hasThetaFold_of_isPrimitive k hm η hprim hnon⟩

/-- **M9 Intrinsic Assembly with Target 1 discharged unconditionally**: for every totally real
number field `k`, the uniform intrinsic polar-family one-sided bound alone implies nonvanishing of
every norm-composed Hecke `L`-function `New.entireRayHeckeL k (New.normRayClassChar k χ)` on
`Re ρ > 1 / 2`. -/
theorem _root_.ERH.main_of_polar_family_uncond
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (h_polar_all : ∀ (q₀ : ℕ) [NeZero q₀]
      (hq₀ : 18480 * New.discrRad k * New.abelianConductor k ∣ q₀),
      ∀ {β : ℝ}, 1 / 2 < β →
      ∀ (δ : 𝓞 k)
        (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
        (_hδ_prime : (Ideal.span {δ}).absNorm.Prime)
        (_hδ_discr : ¬((Ideal.span {δ}).absNorm : ℤ) ∣ NumberField.discr k)
        (hδ_cong : (q₀ : 𝓞 k) ∣ δ - ((q₀ / 2 - 1 : ℕ) : 𝓞 k)),
        let h16 : 16 ∣ q₀ :=
          ((by decide : 16 ∣ 18480).trans (dvd_mul_right _ _)).trans
            ((dvd_mul_right _ _).trans hq₀)
        let h8q : 8 ∣ q₀ := (by decide : 8 ∣ 16).trans h16
        let hδ₀_8 : (8 : 𝓞 k) ∣ ((q₀ / 2 - 1 : ℕ) : 𝓞 k) + 1 := by
          obtain ⟨m, hm⟩ := h16
          have hpos : 0 < m := by
            rcases Nat.eq_zero_or_pos m with rfl | hpos
            · simp [hm] at hq₀; exact absurd (by simpa using hm) (NeZero.ne q₀)
            · exact hpos
          exact ⟨(m : 𝓞 k), by exact_mod_cast (show q₀ / 2 - 1 + 1 = 8 * m by omega)⟩
        let η := New.quadRayClassChar k hδ_pos (New.four_dvd_one_add_of_cong h8q hδ₀_8 hδ_cong)
        ∃ (u : ℝ → ℝ) (r : ℂ → ℂ),
          New.IsPolar u r ∧
          r 1 = 0 ∧
          (∀ s : ℂ, s ≠ 1 → r s =
            (((∑ ξ : DirichletCharacter ℂ q₀,
                  analyticOrderNatAt (New.entireRayHeckeL k (New.normRayClassChar k ξ)) s : ℕ) : ℂ) -
              ((∑ ξ : DirichletCharacter ℂ q₀,
                  analyticOrderNatAt
                    (New.entireRayHeckeL k
                      (DedekindZetaZeroFree.LargeSieve.RayOperations.mul
                        (New.normRayClassChar k ξ) η)) s : ℕ) : ℂ)) /
            (Nat.totient q₀ : ℝ) / (s * (1 - s))) ∧
          ∀ᶠ v : ℝ in atTop, u v ≤ Real.exp ((β - 1) * v))
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k χ) ρ ≠ 0 :=
  ERH.main_of_polar_family k (ERH.target1_choice_of_d k) h_polar_all q χ hρ

/-- **M9 Dedekind Zeta Specialisation with Target 1 discharged unconditionally**: for every totally
real number field `k`, under the uniform intrinsic polar-family one-sided bound, the completed
Dedekind zeta function `New.entireRayHeckeL k (New.normRayClassChar k 1)` has no zero in
`Re ρ > 1 / 2`. -/
theorem _root_.ERH.dedekindZeta_nonvanishing_of_polar_family_uncond
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (h_polar_all : ∀ (q₀ : ℕ) [NeZero q₀]
      (hq₀ : 18480 * New.discrRad k * New.abelianConductor k ∣ q₀),
      ∀ {β : ℝ}, 1 / 2 < β →
      ∀ (δ : 𝓞 k)
        (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
        (_hδ_prime : (Ideal.span {δ}).absNorm.Prime)
        (_hδ_discr : ¬((Ideal.span {δ}).absNorm : ℤ) ∣ NumberField.discr k)
        (hδ_cong : (q₀ : 𝓞 k) ∣ δ - ((q₀ / 2 - 1 : ℕ) : 𝓞 k)),
        let h16 : 16 ∣ q₀ :=
          ((by decide : 16 ∣ 18480).trans (dvd_mul_right _ _)).trans
            ((dvd_mul_right _ _).trans hq₀)
        let h8q : 8 ∣ q₀ := (by decide : 8 ∣ 16).trans h16
        let hδ₀_8 : (8 : 𝓞 k) ∣ ((q₀ / 2 - 1 : ℕ) : 𝓞 k) + 1 := by
          obtain ⟨m, hm⟩ := h16
          have hpos : 0 < m := by
            rcases Nat.eq_zero_or_pos m with rfl | hpos
            · simp [hm] at hq₀; exact absurd (by simpa using hm) (NeZero.ne q₀)
            · exact hpos
          exact ⟨(m : 𝓞 k), by exact_mod_cast (show q₀ / 2 - 1 + 1 = 8 * m by omega)⟩
        let η := New.quadRayClassChar k hδ_pos (New.four_dvd_one_add_of_cong h8q hδ₀_8 hδ_cong)
        ∃ (u : ℝ → ℝ) (r : ℂ → ℂ),
          New.IsPolar u r ∧
          r 1 = 0 ∧
          (∀ s : ℂ, s ≠ 1 → r s =
            (((∑ ξ : DirichletCharacter ℂ q₀,
                  analyticOrderNatAt (New.entireRayHeckeL k (New.normRayClassChar k ξ)) s : ℕ) : ℂ) -
              ((∑ ξ : DirichletCharacter ℂ q₀,
                  analyticOrderNatAt
                    (New.entireRayHeckeL k
                      (DedekindZetaZeroFree.LargeSieve.RayOperations.mul
                        (New.normRayClassChar k ξ) η)) s : ℕ) : ℂ)) /
            (Nat.totient q₀ : ℝ) / (s * (1 - s))) ∧
          ∀ᶠ v : ℝ in atTop, u v ≤ Real.exp ((β - 1) * v))
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  ERH.dedekindZeta_nonvanishing_of_polar_family k (ERH.target1_choice_of_d k) h_polar_all hρ

/-! ### Section 6: Exact completed functional equation and `s = 0 ↔ 1` logarithmic-derivative reflection -/

/-- Exact sum of logarithmic derivatives of `Complex.Gammaℝ` at `s = 1` and `s = 2`:
`(Γ_ℝ' / Γ_ℝ)(1) + (Γ_ℝ' / Γ_ℝ)(2) = -(γ + log (2π))`. -/
lemma logDeriv_Gammaℝ_one_add_two :
    logDeriv Complex.Gammaℝ 1 + logDeriv Complex.Gammaℝ 2 =
      -((Real.eulerMascheroniConstant + Real.log (2 * Real.pi) : ℝ) : ℂ) := by
  have hGamma_deriv_real {x : ℝ} (hx : 0 < x) {d : ℝ} (hd : HasDerivAt Real.Gamma d x) :
      HasDerivAt Complex.Gamma (d : ℂ) (x : ℂ) := by
    have hdiff : DifferentiableAt ℂ Complex.Gamma (x : ℂ) :=
      Complex.differentiableAt_Gamma (x : ℂ) fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcomp_C : HasDerivAt (fun t : ℝ ↦ Complex.Gamma (t : ℂ)) (deriv Complex.Gamma (x : ℂ)) x :=
      hdiff.hasDerivAt.comp_ofReal
    have hcomp_R : HasDerivAt (fun t : ℝ ↦ Complex.Gamma (t : ℂ)) (d : ℂ) x := by
      have h_eq : (fun t : ℝ ↦ Complex.Gamma (t : ℂ)) = fun t : ℝ ↦ ((Real.Gamma t : ℝ) : ℂ) :=
        funext fun t ↦ Complex.Gamma_ofReal t
      rw [h_eq]
      exact hd.ofReal_comp
    rw [← hcomp_C.unique hcomp_R]
    exact hdiff.hasDerivAt
  have h_logDeriv_Gammaℝ {x : ℝ} (hx : 0 < x) {d : ℝ} (hd : HasDerivAt Real.Gamma d (x / 2)) :
      logDeriv Complex.Gammaℝ (x : ℂ) =
        -((Real.log Real.pi / 2 : ℝ) : ℂ) + ((d / (2 * Real.Gamma (x / 2)) : ℝ) : ℂ) := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
    have hx2_pos : 0 < x / 2 := half_pos hx
    have hG_ne : Complex.Gamma ((x : ℂ) / 2) ≠ 0 := by
      rw [show ((x : ℂ) / 2) = (((x / 2 : ℝ) : ℂ)) by push_cast; rfl, Complex.Gamma_ofReal]
      exact Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos hx2_pos).ne'
    have hG_deriv : HasDerivAt (fun s : ℂ ↦ Complex.Gamma (s / 2)) ((d : ℂ) * (1 / 2)) (x : ℂ) := by
      have h1 : HasDerivAt (fun s : ℂ ↦ s / 2) (1 / 2 : ℂ) (x : ℂ) := (hasDerivAt_id (x : ℂ)).div_const 2
      have h2 := hGamma_deriv_real hx2_pos hd
      rw [show ((x / 2 : ℝ) : ℂ) = (x : ℂ) / 2 by push_cast; rfl] at h2
      exact HasDerivAt.comp (x : ℂ) h2 h1
    have hpow_deriv : HasDerivAt (fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s / 2))
        ((Real.pi : ℂ) ^ (-(x : ℂ) / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2)) (x : ℂ) := by
      have h1 : HasDerivAt (fun s : ℂ ↦ -s / 2) (-1 / 2 : ℂ) (x : ℂ) :=
        (hasDerivAt_id (x : ℂ)).neg.div_const 2
      exact h1.const_cpow (Or.inl hpi_ne)
    have hGammaℝ_eq : Complex.Gammaℝ = fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) :=
      funext fun s ↦ Complex.Gammaℝ_def s
    have hpow_ne : (Real.pi : ℂ) ^ (-(x : ℂ) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hpi_ne)
    rw [hGammaℝ_eq, logDeriv_fun_mul (x := (x : ℂ)) hpow_ne hG_ne hpow_deriv.differentiableAt
      hG_deriv.differentiableAt, logDeriv_apply, logDeriv_apply, hpow_deriv.deriv, hG_deriv.deriv]
    rw [show (x : ℂ) / 2 = (((x / 2 : ℝ) : ℂ)) by push_cast; rfl, Complex.Gamma_ofReal,
      ← Complex.ofReal_log Real.pi_pos.le]
    have hGr_ne : (Real.Gamma (x / 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos hx2_pos).ne'
    push_cast
    field_simp [hpow_ne, hGr_ne]
  have h1 := h_logDeriv_Gammaℝ (x := 1) one_pos (by simpa using Real.hasDerivAt_Gamma_one_half)
  have h2 := h_logDeriv_Gammaℝ (x := 2) two_pos (by simpa using Real.hasDerivAt_Gamma_one)
  simp only [Complex.ofReal_one, Complex.ofReal_ofNat] at h1 h2
  rw [h1, h2]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [Real.Gamma_one_half_eq, div_self two_ne_zero, Real.Gamma_one,
    Real.log_mul two_ne_zero Real.pi_pos.ne']
  push_cast
  field_simp [hsqrt_ne]
  ring

/-- **Exact completed Hecke functional equation** for any totally real number field `k`, any nonzero
modulus `m : Ideal (𝓞 k)`, and any primitive, non-principal, real-valued, totally odd narrow
ray-class character `η : RayClassCharacter k m` (in particular `P.quadChar` of conductor `(P.δ)`):
there exists a root number `c : ℂ` with `‖c‖ = 1` such that on the entire open strip `-1 < Re s < 2`,
`D ^ ((1 - s) / 2) * Γ_ℝ(2 - s) ^ [k : ℚ] * L(1 - s, η) = c * D ^ (s / 2) * Γ_ℝ(s + 1) ^ [k : ℚ] * L(s, η)`
with `D = |discr k| * Nm(m)`. -/
theorem completedFunctionalEq_of_totallyOdd (m : Ideal (𝓞 k)) (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (hprim : η.IsPrimitive) (hnon : ¬ η.IsPrincipal)
    (hreal : ∀ I : Ideal (𝓞 k), (η I).im = 0)
    (hodd : realSignFinset hm η = Finset.univ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      let D : ℝ := ((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)
      ∀ s : ℂ, -1 < s.re → s.re < 2 →
        (D : ℂ) ^ ((1 - s) / 2) * Complex.Gammaℝ (2 - s) ^ Module.finrank ℚ k *
            New.entireRayHeckeL k η (1 - s) =
          c * ((D : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + 1) ^ Module.finrank ℚ k *
            New.entireRayHeckeL k η s) := by
  set δ := realSignFinset hm η
  set a := parityList k δ
  set D : ℝ := ((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)
  have hdiscr_ge : (1 : ℝ) ≤ ((|NumberField.discr k| : ℤ) : ℝ) := by
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)
  have hm_ge : (1 : ℝ) ≤ (m.absNorm : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hm)
  have hD_ge : 1 ≤ D := one_le_mul_of_one_le_of_one_le hdiscr_ge hm_ge
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge
  have hη_bot : η ⊥ = 0 := (η.eq_zero_iff' ⊥).2 (Or.inl rfl)
  have hη_norm (I : Ideal (𝓞 k)) : ‖η I‖ ≤ 1 := by
    by_cases h0 : η I = 0
    · simp [h0]
    · have hnot : ¬ (I = ⊥ ∨ I ⊔ m ≠ ⊤) := fun hbad ↦ h0 ((η.eq_zero_iff' _).2 hbad)
      push Not at hnot
      exact le_of_eq (rayClassCharacter_norm_eq_one hm η _ hnot.1 hnot.2)
  obtain ⟨L_ent, hL_ent, _⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt k hm η
  have hL_spec : New.IsEntireRayHeckeL k η (New.entireRayHeckeL k η) := by
    rw [New.entireRayHeckeL_eq_of_isEntireRayHeckeL hL_ent]
    exact hL_ent
  have hL_eq (s : ℂ) (hs : 1 < s.re) :
      New.entireRayHeckeL k η s = ∑' I : Ideal (𝓞 k), η I * (I.absNorm : ℂ) ^ (-s) := by
    have h := hL_spec.2 s hs
    rw [ite_eq_right hnon, one_mul] at h
    exact h
  -- Step 1: Complex theta inversion with `‖c‖ = 1` and real-valuedness of `idealThetaSeries`.
  let w := gaussThetaFactor hm η
  have hw := realThetaSum_inv hm η hprim hnon
  set c : ℂ := w * ((Real.sqrt D : ℝ) : ℂ)
  have h_theta_rel (u : ℝ) (hu : 0 < u) :
      New.idealTheta k a η (D * u)⁻¹ = c * (starRingEnd ℂ) (New.idealTheta k a η u) := by
    have hdu_pos : 0 < (D * u)⁻¹ := inv_pos.2 (mul_pos hD_pos hu)
    unfold New.idealTheta
    rw [← realThetaSum_eq_idealThetaSeries hm η δ hdu_pos,
      ← realThetaSum_eq_idealThetaSeries hm η δ hu,
      hw u hu, map_mul, Complex.conj_ofReal]
    have hsq_du : ((Real.sqrt (D * u)⁻¹ : ℝ) : ℂ) * ((D * u : ℝ) : ℂ) =
        ((Real.sqrt D : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ) := by
      have h1 : Real.sqrt (D * u)⁻¹ * (D * u) = Real.sqrt D * Real.sqrt u := by
        rw [Real.sqrt_inv, Real.sqrt_mul hD_pos.le]
        have hsqD : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD_pos.le
        have hsqu : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
        have hneD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.2 hD_pos).ne'
        have hneu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hu).ne'
        field_simp [hneD, hneu]
        nlinarith [hsqD, hsqu]
      exact_mod_cast h1
    dsimp [c]
    calc ((Real.sqrt (D * u)⁻¹ : ℝ) : ℂ) * (w * ((D * u : ℝ) : ℂ) * (starRingEnd ℂ) (realThetaSum hm η δ u))
      _ = w * (((Real.sqrt (D * u)⁻¹ : ℝ) : ℂ) * ((D * u : ℝ) : ℂ)) * (starRingEnd ℂ) (realThetaSum hm η δ u) := by ring
      _ = w * (((Real.sqrt D : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ)) * (starRingEnd ℂ) (realThetaSum hm η δ u) := by rw [hsq_du]
      _ = (w * ((Real.sqrt D : ℝ) : ℂ)) * (((Real.sqrt u : ℝ) : ℂ) * (starRingEnd ℂ) (realThetaSum hm η δ u)) := by ring
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := New.exists_norm_idealThetaSeries_le_rpow k (parityList_ne_nil k δ)
    (B := 3) (by norm_num)
  have h_series_conj (u : ℝ) (hu : 0 < u) :
      (starRingEnd ℂ) (New.idealThetaSeries k a η u) = New.idealThetaSeries k a η u := by
    have hsum := (hC₃ hη_bot hη_norm u hu).1
    rw [Complex.conj_eq_iff_im, New.idealThetaSeries, Complex.im_tsum hsum]
    have hzero (I : Ideal (𝓞 k)) : (η.toFun I * (New.heckeWeight a (I.absNorm * u) : ℂ)).im = 0 := by
      rw [Complex.mul_im, hreal I, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
    rw [tsum_congr hzero, tsum_zero]
  have h_theta_conj (u : ℝ) (hu : 0 < u) :
      (starRingEnd ℂ) (New.idealTheta k a η u) = New.idealTheta k a η u := by
    rw [New.idealTheta, map_mul, Complex.conj_ofReal, h_series_conj u hu]
  have h_series_inv (u : ℝ) (hu : 0 < u) :
      New.idealThetaSeries k a η (D * u)⁻¹ =
        c * ((Real.sqrt D : ℝ) : ℂ) * (u : ℂ) * New.idealThetaSeries k a η u := by
    have h1 := h_theta_rel u hu
    rw [h_theta_conj u hu, New.idealTheta, New.idealTheta] at h1
    have hsqrt_du_ne : ((Real.sqrt (D * u)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (inv_pos.2 (mul_pos hD_pos hu))).ne'
    have hratio : ((Real.sqrt u : ℝ) : ℂ) / ((Real.sqrt (D * u)⁻¹ : ℝ) : ℂ) =
        ((Real.sqrt D : ℝ) : ℂ) * (u : ℂ) := by
      have hR : Real.sqrt u / Real.sqrt (D * u)⁻¹ = Real.sqrt D * u := by
        rw [Real.sqrt_inv, div_inv_eq_mul, Real.sqrt_mul hD_pos.le,
          show Real.sqrt u * (Real.sqrt D * Real.sqrt u) = Real.sqrt D * (Real.sqrt u * Real.sqrt u) by ring,
          Real.mul_self_sqrt hu.le]
      exact_mod_cast hR
    calc New.idealThetaSeries k a η (D * u)⁻¹
      _ = (((Real.sqrt (D * u)⁻¹ : ℝ) : ℂ) * New.idealThetaSeries k a η (D * u)⁻¹) /
            ((Real.sqrt (D * u)⁻¹ : ℝ) : ℂ) := (mul_div_cancel_left₀ _ hsqrt_du_ne).symm
      _ = (c * (((Real.sqrt u : ℝ) : ℂ) * New.idealThetaSeries k a η u)) /
            ((Real.sqrt (D * u)⁻¹ : ℝ) : ℂ) := by rw [h1]
      _ = c * (((Real.sqrt u : ℝ) : ℂ) / ((Real.sqrt (D * u)⁻¹ : ℝ) : ℂ)) *
            New.idealThetaSeries k a η u := by ring
      _ = c * ((Real.sqrt D : ℝ) : ℂ) * (u : ℂ) * New.idealThetaSeries k a η u := by rw [hratio]; ring
  have hc_norm : ‖c‖ = 1 := by
    have h_exists_nz : ∃ u₀ : ℝ, 0 < u₀ ∧ New.idealTheta k a η u₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h_series_zero (u : ℝ) (hu : 0 < u) : New.idealThetaSeries k a η u = 0 := by
        have h1 := hall u hu
        unfold New.idealTheta at h1
        exact (mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hu).ne')
      have hm_zero : mellin (New.idealThetaSeries k a η) 2 = 0 := by
        unfold mellin
        rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ by rw [h_series_zero u hu, smul_zero])]
        simp
      have hm_val := (New.hasMellin_idealThetaSeries k (parityList_ne_nil k δ) hη_bot hη_norm
        (s := 2) (by norm_num)).2
      rw [hm_zero, ← hL_eq 2 (by norm_num)] at hm_val
      have hL2_ne : New.entireRayHeckeL k η 2 ≠ 0 :=
        New.entireRayHeckeL_ne_zero_of_re_gt k hm η (s := 2) (by norm_num)
      have hG2_ne : New.heckeGamma a 2 ≠ 0 := by
        rw [heckeGamma_parityList_eq_kappa k δ (by norm_num)]
        unfold RayParity.κδ
        rw [nrComplexPlaces_eq_zero_of_isTotallyReal k]
        simp only [pow_zero, inv_one, mul_one]
        refine mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by norm_num))) ?_
        rw [Finset.prod_ne_zero_iff]
        intro v _
        split_ifs <;> exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
      exact mul_ne_zero hG2_ne hL2_ne hm_val.symm
    obtain ⟨u₀, hu₀, hnz⟩ := h_exists_nz
    have h2 := h_theta_rel (D * u₀)⁻¹ (inv_pos.2 (mul_pos hD_pos hu₀))
    have hinv : (D * (D * u₀)⁻¹)⁻¹ = u₀ := by field_simp [hD_pos.ne', hu₀.ne']
    rw [hinv, h_theta_rel u₀ hu₀, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at h2
    have hnorm := congrArg norm h2
    simp only [norm_mul, Complex.norm_conj] at hnorm
    have hsq : ‖c‖ * ‖c‖ = 1 :=
      mul_right_cancel₀ (norm_ne_zero_iff.2 hnz) (by linarith [hnorm])
    nlinarith [norm_nonneg c]
  -- Step 2: Super-quadratic vanishing at `0` and cubic decay at `∞` give holomorphy of `mellin f` on `-2 < Re s < 3`.
  let f : ℝ → ℂ := New.idealThetaSeries k a η
  have hf_inf (u : ℝ) (hu : 0 < u) : ‖f u‖ ≤ C₃ * u ^ (-3 : ℝ) := (hC₃ hη_bot hη_norm u hu).2
  have hf_zero (u : ℝ) (hu : 0 < u) : ‖f u‖ ≤ C₃ * D ^ (5 / 2 : ℝ) * u ^ (2 : ℝ) := by
    have hDu_pos : 0 < (D * u)⁻¹ := inv_pos.2 (mul_pos hD_pos hu)
    have h_fold : √u * ‖f u‖ = √((D * u)⁻¹) * ‖f (D * u)⁻¹‖ := by
      rw [← New.norm_idealTheta, ← New.norm_idealTheta, h_theta_rel u hu, norm_mul, hc_norm,
        one_mul, Complex.norm_conj]
    have h_bd : ‖f (D * u)⁻¹‖ ≤ C₃ * (D * u) ^ (3 : ℝ) := by
      have h1 := hf_inf (D * u)⁻¹ hDu_pos
      rwa [inv_rpow (mul_pos hD_pos hu).le, rpow_neg (mul_pos hD_pos hu).le, inv_inv] at h1
    have h_step : √u * ‖f u‖ ≤ √u * (C₃ * D ^ (5 / 2 : ℝ) * u ^ (2 : ℝ)) := by
      calc √u * ‖f u‖
        _ = (D * u) ^ (-(1 / 2 : ℝ)) * ‖f (D * u)⁻¹‖ := by
              rw [h_fold, sqrt_eq_rpow, inv_rpow (mul_pos hD_pos hu).le,
                ← rpow_neg (mul_pos hD_pos hu).le]
        _ ≤ (D * u) ^ (-(1 / 2 : ℝ)) * (C₃ * (D * u) ^ (3 : ℝ)) :=
              mul_le_mul_of_nonneg_left h_bd (rpow_nonneg (mul_pos hD_pos hu).le _)
        _ = C₃ * (D * u) ^ (5 / 2 : ℝ) := by
              rw [mul_left_comm, ← rpow_add (mul_pos hD_pos hu)]; ring_nf
        _ = √u * (C₃ * D ^ (5 / 2 : ℝ) * u ^ (2 : ℝ)) := by
              rw [mul_rpow hD_pos.le hu.le, sqrt_eq_rpow]
              have hu_split : u ^ (1 / 2 : ℝ) * u ^ (2 : ℝ) = u ^ (5 / 2 : ℝ) := by
                rw [← rpow_add hu]; ring_nf
              calc C₃ * (D ^ (5 / 2 : ℝ) * u ^ (5 / 2 : ℝ))
                _ = C₃ * (D ^ (5 / 2 : ℝ) * (u ^ (1 / 2 : ℝ) * u ^ (2 : ℝ))) := by rw [hu_split]
                _ = u ^ (1 / 2 : ℝ) * (C₃ * D ^ (5 / 2 : ℝ) * u ^ (2 : ℝ)) := by ring
    exact le_of_mul_le_mul_left h_step (sqrt_pos.2 hu)
  have hf_loc : LocallyIntegrableOn f (Set.Ioi 0) := fun x _ ↦
    (volume.finiteAt_nhdsWithin x (Set.Ioi 0)).integrableAtFilter
      (New.measurable_idealThetaSeries k a η).stronglyMeasurable.stronglyMeasurableAtFilter
      ⟨C₃ * D ^ (5 / 2 : ℝ) + C₃, eventually_nhdsWithin_of_forall fun u hu ↦ by
        have hu_pos : 0 < u := hu
        rcases le_total u 1 with hu1 | hu1
        · have hu2 : u ^ (2 : ℝ) ≤ 1 := by rw [rpow_two]; nlinarith [hu_pos.le]
          exact (hf_zero u hu_pos).trans
            ((mul_le_of_le_one_right (by positivity) hu2).trans (le_add_of_nonneg_right hC₃_pos.le))
        · have hu3 : u ^ (-3 : ℝ) ≤ 1 := by
            rw [rpow_neg (zero_lt_one.trans_le hu1).le]
            exact inv_le_one_of_one_le₀ (one_le_rpow hu1 (by norm_num))
          exact (hf_inf u hu_pos).trans
            ((mul_le_of_le_one_right hC₃_pos.le hu3).trans (le_add_of_nonneg_left (by positivity)))⟩
  have hf_top : f =O[atTop] fun u : ℝ ↦ u ^ (-(3 : ℝ)) := by
    refine .of_bound C₃ ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.norm_of_nonneg (rpow_nonneg hu.le _)]
    exact hf_inf u hu
  have hf_bot : f =O[𝓝[>] (0 : ℝ)] fun u : ℝ ↦ u ^ (-(-2 : ℝ)) := by
    refine .of_bound (C₃ * D ^ (5 / 2 : ℝ)) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu_pos : 0 < u := hu
    rw [neg_neg, Real.norm_of_nonneg (rpow_nonneg hu_pos.le _)]
    exact hf_zero u hu_pos
  have hf_mellin_diff (s : ℂ) (hs1 : -2 < s.re) (hs2 : s.re < 3) :
      DifferentiableAt ℂ (mellin f) s :=
    mellin_differentiableAt_of_isBigO_rpow hf_loc hf_top hs2 hf_bot hs1
  -- Step 3: Mellin functional equation via change of variables `u ↦ (D * u)⁻¹`.
  have hmellin_inv (s : ℂ) :
      mellin f (1 - s) = c * (D : ℂ) ^ (s - 1 / 2) * mellin f s := by
    have h_img : (fun u : ℝ ↦ (D * u)⁻¹) '' Set.Ioi 0 = Set.Ioi 0 := by
      ext y; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨u, hu, hy⟩ ↦ hy ▸ inv_pos.2 (mul_pos hD_pos hu),
        fun hy ↦ ⟨(D * y)⁻¹, inv_pos.2 (mul_pos hD_pos hy), by field_simp [hD_pos.ne', hy.ne']⟩⟩
    have h_deriv (u : ℝ) (hu : u ∈ Set.Ioi (0 : ℝ)) :
        HasDerivWithinAt (fun u : ℝ ↦ (D * u)⁻¹) (-D / (D * u) ^ 2) (Set.Ioi 0) u :=
      (hasDerivAt_const_mul _).hasDerivWithinAt.fun_inv (mul_pos hD_pos hu).ne'
    have h_inj : InjOn (fun u : ℝ ↦ (D * u)⁻¹) (Set.Ioi (0 : ℝ)) :=
      fun u _ v _ hEq ↦ by simp_all [hD_pos.ne']
    have h_integrand (u : ℝ) (hu : u ∈ Set.Ioi (0 : ℝ)) :
        |-D / (D * u) ^ 2| • ((((D * u)⁻¹ : ℝ) : ℂ) ^ ((1 - s) - 1) • f (D * u)⁻¹) =
          (c * (D : ℂ) ^ (s - 1 / 2)) • ((u : ℂ) ^ (s - 1) • f u) := by
      have hu_pos : 0 < u := hu
      have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD_pos.ne'
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu_pos.ne'
      have habs : |-D / (D * u) ^ 2| = D⁻¹ * u ^ (-2 : ℝ) := by
        rw [neg_div, abs_neg, abs_of_pos (by positivity), mul_pow, rpow_neg hu_pos.le, rpow_two]
        field_simp [hD_pos.ne', hu_pos.ne']
      dsimp only [f]
      rw [habs, h_series_inv u hu_pos, Complex.real_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hcpow_inv : (((D * u)⁻¹ : ℝ) : ℂ) ^ ((1 - s) - 1) = (D : ℂ) ^ s * (u : ℂ) ^ s := by
        rw [show (1 - s) - 1 = -s by ring,
          show (((D * u)⁻¹ : ℝ) : ℂ) = (((D * u : ℝ) : ℂ))⁻¹ by push_cast; rfl,
          Complex.inv_cpow_eq_ite, ite_eq_right (by
            rw [Complex.arg_ofReal_of_nonneg (mul_pos hD_pos hu_pos).le]
            exact Real.pi_ne_zero.symm),
          Complex.cpow_neg, inv_inv, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg hD_pos.le hu_pos.le]
      have hD_fac : ((D⁻¹ : ℝ) : ℂ) * (D : ℂ) ^ s * ((Real.sqrt D : ℝ) : ℂ) =
          (D : ℂ) ^ (s - 1 / 2) := by
        rw [show ((D⁻¹ : ℝ) : ℂ) = (D : ℂ) ^ (-1 : ℂ) by simp [Complex.cpow_neg_one],
          show ((Real.sqrt D : ℝ) : ℂ) = (D : ℂ) ^ (1 / 2 : ℂ) by
            rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hD_pos.le]; norm_num,
          ← Complex.cpow_add _ _ hD_ne, ← Complex.cpow_add _ _ hD_ne]
        congr 1; ring
      have hu_fac : ((u ^ (-2 : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ s * (u : ℂ) = (u : ℂ) ^ (s - 1) := by
        rw [Complex.ofReal_cpow hu_pos.le, ← Complex.cpow_add _ _ hu_ne]
        calc (u : ℂ) ^ (((-2 : ℝ) : ℂ) + s) * (u : ℂ)
          _ = (u : ℂ) ^ (((-2 : ℝ) : ℂ) + s) * (u : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
          _ = (u : ℂ) ^ (((-2 : ℝ) : ℂ) + s + 1) := (Complex.cpow_add _ _ hu_ne).symm
          _ = (u : ℂ) ^ (s - 1) := by congr 1; push_cast; ring
      rw [hcpow_inv]
      calc ((D⁻¹ * u ^ (-2 : ℝ) : ℝ) : ℂ) * ((D : ℂ) ^ s * (u : ℂ) ^ s *
              (c * ((Real.sqrt D : ℝ) : ℂ) * (u : ℂ) * f u))
        _ = c * (((D⁻¹ : ℝ) : ℂ) * (D : ℂ) ^ s * ((Real.sqrt D : ℝ) : ℂ)) *
              (((u ^ (-2 : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ s * (u : ℂ)) * f u := by push_cast; ring
        _ = c * (D : ℂ) ^ (s - 1 / 2) * ((u : ℂ) ^ (s - 1) * f u) := by rw [hD_fac, hu_fac]; ring
    unfold mellin
    conv_lhs => rw [← h_img]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi h_deriv h_inj,
      setIntegral_congr_fun measurableSet_Ioi h_integrand, integral_smul, smul_eq_mul]
  -- Step 4: Identify `mellin f s = 2^(-d) * Γ_ℝ(s + 1)^d * entireRayHeckeL k η s` on `-1 < Re s < 2`.
  let U : Set ℂ := {z : ℂ | -1 < z.re} ∩ {z : ℂ | z.re < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hU_preconn : IsPreconnected U := by
    have hU_eq : U = Complex.reCLM.toLinearMap ⁻¹' Ioo (-1 : ℝ) 2 := by
      ext z; simp [U, Set.mem_Ioo]
    rw [hU_eq]
    exact ((convex_Ioo (-1 : ℝ) 2).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  let rhs : ℂ → ℂ := fun z ↦
    ((2 : ℂ) ^ Module.finrank ℚ k)⁻¹ * Complex.Gammaℝ (z + 1) ^ Module.finrank ℚ k *
      New.entireRayHeckeL k η z
  have hGammaℝ_diff {z : ℂ} (hz : -1 < z.re) : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gammaℝ (w + 1)) z := by
    have hEq : (fun w : ℂ ↦ Complex.Gammaℝ (w + 1)) =
        fun w : ℂ ↦ (Real.pi : ℂ) ^ (-(w + 1) / 2) * Complex.Gamma ((w + 1) / 2) :=
      funext fun w ↦ Complex.Gammaℝ_def (w + 1)
    rw [hEq]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
    refine (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpi_ne)).mul ?_
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp z (by fun_prop)
    have hre := congrArg Complex.re hm
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re, Complex.neg_re,
      Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hf_diff_U : DifferentiableOn ℂ (mellin f) U := fun z hz ↦ by
    have hz1 : -1 < z.re := hz.1
    have hz2 : z.re < 2 := hz.2
    exact (hf_mellin_diff z (by linarith) (by linarith)).differentiableWithinAt
  have hrhs_diff_U : DifferentiableOn ℂ rhs U := fun z hz ↦
    ((differentiableAt_const _).mul ((hGammaℝ_diff hz.1).pow _)).mul
      (hL_spec.1 z) |>.differentiableWithinAt
  have h_eq_near : mellin f =ᶠ[𝓝 (3 / 2 : ℂ)] rhs := by
    let V : Set ℂ := {z : ℂ | 1 < z.re} ∩ {z : ℂ | z.re < 2}
    have hV_open : IsOpen V :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    filter_upwards [hV_open.mem_nhds (show (3 / 2 : ℂ) ∈ V by simp [V]; norm_num)] with z hz
    have hm_val := (New.hasMellin_idealThetaSeries k (parityList_ne_nil k δ) hη_bot hη_norm hz.1).2
    rw [← hL_eq z hz.1] at hm_val
    have hκ := heckeGamma_parityList_eq_kappa k δ (zero_lt_one.trans hz.1)
    have hκ_val : RayParity.κδ k δ z =
        ((2 : ℂ) ^ Module.finrank ℚ k)⁻¹ * Complex.Gammaℝ (z + 1) ^ Module.finrank ℚ k := by
      rw [RayParity.κδ, nrComplexPlaces_eq_zero_of_isTotallyReal k,
        nrRealPlaces_eq_finrank_of_isTotallyReal k]
      simp only [pow_zero, inv_one, mul_one, δ, hodd, Finset.mem_univ, ↓reduceIte,
        Finset.prod_const, Finset.card_univ, ← nrRealPlaces_eq_finrank_of_isTotallyReal k]
    rw [hm_val, hκ, hκ_val]
  have h_eq_U : Set.EqOn (mellin f) rhs U :=
    (hf_diff_U.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      (hrhs_diff_U.analyticOnNhd hU_open) hU_preconn
      (show (3 / 2 : ℂ) ∈ U by simp [U]; norm_num) h_eq_near
  refine ⟨c, hc_norm, fun s hs1 hs2 ↦ ?_⟩
  have hsU : s ∈ U := ⟨hs1, hs2⟩
  have h1sU : 1 - s ∈ U := ⟨by simp; linarith, by simp; linarith⟩
  have h_fe := hmellin_inv s
  rw [h_eq_U h1sU, h_eq_U hsU] at h_fe
  dsimp only [rhs] at h_fe
  have h2_ne : ((2 : ℂ) ^ Module.finrank ℚ k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by norm_num))
  have h_cancel : Complex.Gammaℝ (1 - s + 1) ^ Module.finrank ℚ k * New.entireRayHeckeL k η (1 - s) =
      c * (D : ℂ) ^ (s - 1 / 2) *
        (Complex.Gammaℝ (s + 1) ^ Module.finrank ℚ k * New.entireRayHeckeL k η s) := by
    apply mul_left_cancel₀ h2_ne
    calc ((2 : ℂ) ^ Module.finrank ℚ k)⁻¹ *
            (Complex.Gammaℝ (1 - s + 1) ^ Module.finrank ℚ k * New.entireRayHeckeL k η (1 - s))
      _ = ((2 : ℂ) ^ Module.finrank ℚ k)⁻¹ * Complex.Gammaℝ (1 - s + 1) ^ Module.finrank ℚ k *
            New.entireRayHeckeL k η (1 - s) := by ring
      _ = c * (D : ℂ) ^ (s - 1 / 2) *
            (((2 : ℂ) ^ Module.finrank ℚ k)⁻¹ * Complex.Gammaℝ (s + 1) ^ Module.finrank ℚ k *
              New.entireRayHeckeL k η s) := h_fe
      _ = ((2 : ℂ) ^ Module.finrank ℚ k)⁻¹ * (c * (D : ℂ) ^ (s - 1 / 2) *
            (Complex.Gammaℝ (s + 1) ^ Module.finrank ℚ k * New.entireRayHeckeL k η s)) := by ring
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD_pos.ne'
  have hD_split : (D : ℂ) ^ ((1 - s) / 2) * (D : ℂ) ^ (s - 1 / 2) = (D : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ hD_ne]; congr 1; ring
  have h2s : (1 - s) + 1 = 2 - s := by ring
  rw [h2s] at h_cancel
  calc (D : ℂ) ^ ((1 - s) / 2) * Complex.Gammaℝ (2 - s) ^ Module.finrank ℚ k *
          New.entireRayHeckeL k η (1 - s)
    _ = (D : ℂ) ^ ((1 - s) / 2) *
          (Complex.Gammaℝ (2 - s) ^ Module.finrank ℚ k * New.entireRayHeckeL k η (1 - s)) := by ring
    _ = (D : ℂ) ^ ((1 - s) / 2) * (c * (D : ℂ) ^ (s - 1 / 2) *
          (Complex.Gammaℝ (s + 1) ^ Module.finrank ℚ k * New.entireRayHeckeL k η s)) := by rw [h_cancel]
    _ = c * (((D : ℂ) ^ ((1 - s) / 2) * (D : ℂ) ^ (s - 1 / 2)) *
          Complex.Gammaℝ (s + 1) ^ Module.finrank ℚ k * New.entireRayHeckeL k η s) := by ring
    _ = c * ((D : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + 1) ^ Module.finrank ℚ k *
          New.entireRayHeckeL k η s) := by rw [hD_split]

/-- Nonvanishing at `s = 0` for every primitive, non-principal, real-valued, totally odd narrow
ray-class character `η` over a totally real field `k`. -/
theorem entireRayHeckeL_zero_ne_zero_of_totallyOdd (m : Ideal (𝓞 k)) (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (hprim : η.IsPrimitive) (hnon : ¬ η.IsPrincipal)
    (hreal : ∀ I : Ideal (𝓞 k), (η I).im = 0)
    (hodd : realSignFinset hm η = Finset.univ) :
    New.entireRayHeckeL k η 0 ≠ 0 := by
  obtain ⟨c, hc_norm, hfe⟩ := completedFunctionalEq_of_totallyOdd k m hm η hprim hnon hreal hodd
  set D : ℝ := ((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)
  have h1 := hfe 1 (by norm_num) (by norm_num)
  rw [sub_self] at h1
  have hD_pos : 0 < D := by
    have h1' : (1 : ℝ) ≤ ((|NumberField.discr k| : ℤ) : ℝ) := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)
    have h2' : (1 : ℝ) ≤ (m.absNorm : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hm)
    positivity
  have h_rhs_ne : c * ((D : ℂ) ^ ((1 : ℂ) / 2) *
      Complex.Gammaℝ (1 + 1) ^ Module.finrank ℚ k * New.entireRayHeckeL k η 1) ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.1 (by linarith))
      (mul_ne_zero
        (mul_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.ofReal_ne_zero.2 hD_pos.ne')))
          (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))))
        (New.entireRayHeckeL_ne_zero_of_re_gt k hm η (s := 1) (by norm_num)))
  rw [← h1] at h_rhs_ne
  exact right_ne_zero_of_mul h_rhs_ne

/-- **Exact `s = 0 ↔ 1` logarithmic-derivative reflection** for every primitive, non-principal,
real-valued, totally odd narrow ray-class character `η : RayClassCharacter k m` over a totally real
number field `k`:
`-(L'/L)(0, η) = (L'/L)(1, η) + log(|discr k| * Nm(m)) - [k : ℚ] * (γ + log (2π))`. -/
theorem logDeriv_entireRayHeckeL_zero_of_totallyOdd (m : Ideal (𝓞 k)) (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (hprim : η.IsPrimitive) (hnon : ¬ η.IsPrincipal)
    (hreal : ∀ I : Ideal (𝓞 k), (η I).im = 0)
    (hodd : realSignFinset hm η = Finset.univ) :
    -logDeriv (New.entireRayHeckeL k η) 0 =
      logDeriv (New.entireRayHeckeL k η) 1 +
        (Real.log (((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)) : ℂ) -
        (Module.finrank ℚ k : ℂ) * ((Real.eulerMascheroniConstant + Real.log (2 * Real.pi) : ℝ) : ℂ) := by
  obtain ⟨c, hc_norm, hfe⟩ := completedFunctionalEq_of_totallyOdd k m hm η hprim hnon hreal hodd
  set D : ℝ := ((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)
  have hD_pos : 0 < D := by
    have h1' : (1 : ℝ) ≤ ((|NumberField.discr k| : ℤ) : ℝ) := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)
    have h2' : (1 : ℝ) ≤ (m.absNorm : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hm)
    positivity
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD_pos.ne'
  let g : ℂ → ℂ := fun z ↦
    (D : ℂ) ^ (z / 2) * Complex.Gammaℝ (z + 1) ^ Module.finrank ℚ k * New.entireRayHeckeL k η z
  have h_ev : (fun s : ℂ ↦ g (1 - s)) =ᶠ[𝓝 (1 : ℂ)] fun s : ℂ ↦ c * g s := by
    let U : Set ℂ := {z : ℂ | -1 < z.re} ∩ {z : ℂ | z.re < 2}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    filter_upwards [hU.mem_nhds (show (1 : ℂ) ∈ U by simp [U])] with s hs
    have h1 := hfe s hs.1 hs.2
    simpa only [g, show (1 - s) + 1 = 2 - s by ring] using h1
  have h_ld_eq : logDeriv (fun s : ℂ ↦ g (1 - s)) 1 = logDeriv (fun s : ℂ ↦ c * g s) 1 := by
    simp only [logDeriv_apply, h_ev.deriv_eq, h_ev.eq_of_nhds]
  have h_ld_g (z : ℂ) (hz : -1 < z.re) (hLz : New.entireRayHeckeL k η z ≠ 0) :
      logDeriv g z =
        ((Real.log D : ℂ) / 2) +
          (Module.finrank ℚ k : ℂ) * logDeriv Complex.Gammaℝ (z + 1) +
          logDeriv (New.entireRayHeckeL k η) z := by
    have hpow_d : HasDerivAt (fun w : ℂ ↦ (D : ℂ) ^ (w / 2))
        ((D : ℂ) ^ (z / 2) * Complex.log (D : ℂ) * (1 / 2)) z :=
      ((hasDerivAt_id z).div_const 2).const_cpow (Or.inl hD_ne)
    have hG_d : DifferentiableAt ℂ Complex.Gammaℝ (z + 1) := by
      have hEq : Complex.Gammaℝ = fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) :=
        funext fun w ↦ Complex.Gammaℝ_def w
      rw [hEq]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
      refine (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpi_ne)).mul ?_
      refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp (z + 1) (by fun_prop)
      have hre := congrArg Complex.re hm
      simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re, Complex.neg_re,
        Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hG_comp : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gammaℝ (w + 1)) z :=
      DifferentiableAt.comp z hG_d (differentiableAt_id.add (differentiableAt_const 1))
    have hL_d : DifferentiableAt ℂ (New.entireRayHeckeL k η) z :=
      (New.analyticAt_entireRayHeckeL k η z).differentiableAt
    have hpow_ne : (D : ℂ) ^ (z / 2) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hD_ne)
    have hG_ne : Complex.Gammaℝ (z + 1) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hGpow_ne : Complex.Gammaℝ (z + 1) ^ Module.finrank ℚ k ≠ 0 := pow_ne_zero _ hG_ne
    have h_m1 : logDeriv g z =
        logDeriv (fun w : ℂ ↦ (D : ℂ) ^ (w / 2) * Complex.Gammaℝ (w + 1) ^ Module.finrank ℚ k) z +
          logDeriv (New.entireRayHeckeL k η) z :=
      logDeriv_mul z (mul_ne_zero hpow_ne hGpow_ne) hLz
        (hpow_d.differentiableAt.mul (hG_comp.pow _)) hL_d
    have h_m2 : logDeriv (fun w : ℂ ↦ (D : ℂ) ^ (w / 2) * Complex.Gammaℝ (w + 1) ^ Module.finrank ℚ k) z =
        logDeriv (fun w : ℂ ↦ (D : ℂ) ^ (w / 2)) z +
          logDeriv (fun w : ℂ ↦ Complex.Gammaℝ (w + 1) ^ Module.finrank ℚ k) z :=
      logDeriv_mul z hpow_ne hGpow_ne hpow_d.differentiableAt (hG_comp.pow _)
    have h_pow_ld : logDeriv (fun w : ℂ ↦ (D : ℂ) ^ (w / 2)) z = (Real.log D : ℂ) / 2 := by
      rw [logDeriv_apply, hpow_d.deriv, ← Complex.ofReal_log hD_pos.le]
      field_simp [hpow_ne]
    have h_Gpow_ld : logDeriv (fun w : ℂ ↦ Complex.Gammaℝ (w + 1) ^ Module.finrank ℚ k) z =
        (Module.finrank ℚ k : ℂ) * logDeriv Complex.Gammaℝ (z + 1) := by
      rw [logDeriv_fun_pow hG_comp, logDeriv_apply, logDeriv_apply]
      have hderiv_shift : deriv (fun w : ℂ ↦ Complex.Gammaℝ (w + 1)) z = deriv Complex.Gammaℝ (z + 1) := by
        have hcomp : HasDerivAt (Complex.Gammaℝ ∘ fun w : ℂ ↦ w + 1) (deriv Complex.Gammaℝ (z + 1) * 1) z :=
          HasDerivAt.comp z hG_d.hasDerivAt ((hasDerivAt_id' z).add_const 1)
        simpa [Function.comp_def] using hcomp.deriv
      rw [hderiv_shift]
    rw [h_m1, h_m2, h_pow_ld, h_Gpow_ld]
  have hL0_ne : New.entireRayHeckeL k η 0 ≠ 0 :=
    entireRayHeckeL_zero_ne_zero_of_totallyOdd k m hm η hprim hnon hreal hodd
  have hL1_ne : New.entireRayHeckeL k η 1 ≠ 0 :=
    New.entireRayHeckeL_ne_zero_of_re_gt k hm η (s := 1) (by norm_num)
  have hg_diff_0 : DifferentiableAt ℂ g 0 := by
    have hG_d : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gammaℝ (w + 1)) 0 := by
      have hEq : (fun w : ℂ ↦ Complex.Gammaℝ (w + 1)) =
          fun w : ℂ ↦ (Real.pi : ℂ) ^ (-(w + 1) / 2) * Complex.Gamma ((w + 1) / 2) :=
        funext fun w ↦ Complex.Gammaℝ_def (w + 1)
      rw [hEq]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
      refine (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpi_ne)).mul ?_
      refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp 0 (by fun_prop)
      have hre := congrArg Complex.re hm
      simp only [zero_add, Complex.div_ofNat_re, Complex.one_re, Complex.neg_re,
        Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ((DifferentiableAt.const_cpow (by fun_prop) (Or.inl hD_ne)).mul (hG_d.pow _)).mul
      (New.analyticAt_entireRayHeckeL k η 0).differentiableAt
  have h_lhs : logDeriv (fun s : ℂ ↦ g (1 - s)) 1 = -logDeriv g 0 := by
    rw [logDeriv_apply, logDeriv_apply, sub_self]
    have hd : HasDerivAt (fun s : ℂ ↦ g (1 - s)) (-deriv g 0) 1 := by
      have h1 : HasDerivAt (fun s : ℂ ↦ 1 - s) (-1 : ℂ) 1 := (hasDerivAt_id (1 : ℂ)).const_sub 1
      have h2 := hg_diff_0.hasDerivAt
      rw [show (0 : ℂ) = 1 - 1 by ring] at h2
      have hcomp : HasDerivAt (fun s : ℂ ↦ g (1 - s)) (deriv g (1 - 1) * -1) 1 :=
        HasDerivAt.comp 1 h2 h1
      simpa using hcomp
    rw [hd.deriv, neg_div]
  have h_rhs : logDeriv (fun s : ℂ ↦ c * g s) 1 = logDeriv g 1 :=
    logDeriv_const_mul 1 c (norm_ne_zero_iff.1 (by linarith))
  rw [h_lhs, h_rhs, h_ld_g 0 (by norm_num) hL0_ne, h_ld_g 1 (by norm_num) hL1_ne] at h_ld_eq
  rw [zero_add, show (1 : ℂ) + 1 = 2 by norm_num] at h_ld_eq
  have hGsum := logDeriv_Gammaℝ_one_add_two
  linear_combination h_ld_eq + (Module.finrank ℚ k : ℂ) * hGsum

/-- **Real-part averaged-Colmez reflection identity (`vacuum-and-height.md` §II.2 Step 2):**
for any totally real field `k` and any primitive, non-principal, real-valued, totally odd narrow
ray-class character `η : RayClassCharacter k m`,
`-(1/2) Re (L'/L)(0, η) - (1/4) log(|discr k| Nm(m)) = (1/4) log(|discr k| Nm(m)) + ([k:ℚ]/2) * (-(γ - Re(L'/L)(1, η)/[k:ℚ]) - log(2π))`. -/
theorem averagedColmez_reflection_of_totallyOdd (m : Ideal (𝓞 k)) (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (hprim : η.IsPrimitive) (hnon : ¬ η.IsPrincipal)
    (hreal : ∀ I : Ideal (𝓞 k), (η I).im = 0)
    (hodd : realSignFinset hm η = Finset.univ) :
    -(1 / 2 : ℝ) * (logDeriv (New.entireRayHeckeL k η) 0).re -
        (1 / 4 : ℝ) * Real.log (((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)) =
      (1 / 4 : ℝ) * Real.log (((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)) +
        (Module.finrank ℚ k : ℝ) / 2 *
          (-(Real.eulerMascheroniConstant -
              (logDeriv (New.entireRayHeckeL k η) 1).re / Module.finrank ℚ k) -
            Real.log (2 * Real.pi)) := by
  have h := congrArg Complex.re
    (logDeriv_entireRayHeckeL_zero_of_totallyOdd k m hm η hprim hnon hreal hodd)
  simp only [Complex.neg_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h
  have hk_ne : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  field_simp [hk_ne]
  linarith

/-- **Totally-odd sign parity of `New.quadRayClassChar` (all totally real `k`):**
for every totally real `k` and every totally positive `δ : 𝓞 k` with `(4 : 𝓞 k) ∣ 1 + δ`,
every real place of `k` has sign parity `-1` for `quadRayClassChar k hδ_pos hδ_4`, i.e.
`realSignFinset hm (quadRayClassChar k hδ_pos hδ_4) = Finset.univ`. -/
theorem realSignFinset_quadRayClassChar_eq_univ {δ : 𝓞 k}
    (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re) (hδ_4 : (4 : 𝓞 k) ∣ 1 + δ)
    (hm : Ideal.span {δ} ≠ ⊥) :
    realSignFinset hm (quadRayClassChar k hδ_pos hδ_4) = Finset.univ := by
  ext v
  simp only [realSignFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  set α := (exists_congr_one_with_signs hm (fun w ↦ if w = v then -1 else 1)).choose
  have hα := (exists_congr_one_with_signs hm (fun w ↦ if w = v then -1 else 1)).choose_spec
  rw [quadRayClassChar_span_eq_of_congr_one k hδ_pos hδ_4 hα.1 hα.2.1]
  -- Evaluate `Algebra.norm ℚ (α : k)` as the product over all real places `w : RayCoset.RealPlaces k`.
  let ePlace : RayCoset.RealPlaces k ≃ (k →ₐ[ℚ] ℂ) :=
    { toFun := fun w ↦ w.1.embedding.toRatAlgHom
      invFun := fun σ ↦ ⟨NumberField.InfinitePlace.mk σ.toRingHom,
        NumberField.IsTotallyReal.isReal _⟩
      left_inv := fun w ↦ by
        apply Subtype.ext
        exact NumberField.InfinitePlace.mk_embedding w.1
      right_inv := fun σ ↦ by
        ext x
        change (NumberField.InfinitePlace.mk σ.toRingHom).embedding x = σ x
        rw [NumberField.InfinitePlace.embedding_mk_eq_of_isReal
          (NumberField.IsTotallyReal.complexEmbedding_isReal σ.toRingHom)]
        rfl }
  have hnorm_eq : (Algebra.norm ℚ (α : k) : ℝ) =
      ∏ w : RayCoset.RealPlaces k, RayCoset.realEmbedding k w (α : k) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast, Complex.ofReal_prod]
    have hN : ((Algebra.norm ℚ (α : k) : ℚ) : ℂ) = ∏ σ : k →ₐ[ℚ] ℂ, σ (α : k) := by
      simpa using Algebra.norm_eq_prod_embeddings ℚ ℂ (α : k)
    rw [hN, ← Fintype.prod_equiv ePlace _ _ (fun w ↦ rfl)]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    change w.1.embedding (α : k) = ((RayCoset.realEmbedding k w (α : k) : ℝ) : ℂ)
    exact (NumberField.InfinitePlace.embedding_of_isReal_apply w.2 (α : k)).symm
  have hw_sign (w : RayCoset.RealPlaces k) :
      Real.sign (RayCoset.realEmbedding k w (α : k)) = if w = v then (-1 : ℝ) else 1 := by
    have h := hα.2.2 w
    by_cases hwv : w = v
    · rw [ite_eq_left hwv] at h ⊢
      simpa [α] using h
    · rw [ite_eq_right hwv] at h ⊢
      simpa [α] using h
  have hv_neg : RayCoset.realEmbedding k v (α : k) < 0 := by
    have h := hw_sign v
    rw [ite_eq_left rfl] at h
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with h0 | hpos
    · rw [← h0, Real.sign_zero] at h; norm_num at h
    · rw [Real.sign_of_pos hpos] at h; norm_num at h
  have hrest_pos : 0 < ∏ w ∈ Finset.univ.erase v, RayCoset.realEmbedding k w (α : k) := by
    refine Finset.prod_pos fun w hw ↦ ?_
    have h := hw_sign w
    rw [ite_eq_right (Finset.ne_of_mem_erase hw)] at h
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hneg
    · rw [h0, Real.sign_zero] at h; norm_num at h
    · rw [Real.sign_of_neg hneg] at h; norm_num at h
  have hnorm_neg : (Algebra.norm ℚ (α : k) : ℝ) < 0 := by
    rw [hnorm_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    exact mul_neg_of_neg_of_pos hv_neg hrest_pos
  have hnot_pos : ¬ (0 < Algebra.norm ℚ (α : k)) := fun hpos ↦ by
    have hposR : (0 : ℝ) < (Algebra.norm ℚ (α : k) : ℝ) := by exact_mod_cast hpos
    linarith
  rw [ite_eq_right hnot_pos]
  simp

/-- **Unconditional `s = 0 ↔ 1` averaged-Colmez reflection for `P.quadChar` (`lead-c` 19:28 UTC &
`vacuum-and-height.md` §II.2 Step 2):** for EVERY totally real number field `k` and EVERY
`P : Parameters k`, combining `New.quadRayClassChar_isPrimitive` (Check (a)),
`P.quadChar_not_isPrincipal`, `realSignFinset_quadRayClassChar_eq_univ`, and
`averagedColmez_reflection_of_totallyOdd` gives the exact identity
`-(1/2) Re (L'/L)(0, P.quadChar) - (1/4) log(|d_k| P.d) = (1/4) log(|d_k| P.d) + ([k:ℚ]/2) * (-P.colmezConst - log(2π))`. -/
theorem _root_.New.Parameters.averagedColmez_reflection_quadChar (P : New.Parameters k) :
    -(1 / 2 : ℝ) * (logDeriv (New.entireRayHeckeL k P.quadChar) 0).re -
        (1 / 4 : ℝ) * Real.log (((|NumberField.discr k| : ℤ) : ℝ) * (P.d : ℝ)) =
      (1 / 4 : ℝ) * Real.log (((|NumberField.discr k| : ℤ) : ℝ) * (P.d : ℝ)) +
        (Module.finrank ℚ k : ℝ) / 2 * (-P.colmezConst - Real.log (2 * Real.pi)) := by
  have hreal : ∀ I : Ideal (𝓞 k), (P.quadChar I).im = 0 := by
    intro I
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      have h0 : P.quadChar ⊥ = 0 := (P.quadChar.eq_zero_iff' ⊥).2 (Or.inl rfl)
      simp [h0]
    | h₂ u hu =>
      have hu1 : u = ⊤ := (Ideal.isUnit_iff.1 hu)
      rw [hu1, P.quadChar.map_top', Complex.one_im]
    | h₃ J Q hJ_ne hQ ih =>
      have hQ_prime : Q.IsPrime := Ideal.isPrime_of_prime hQ
      let q : New.FinPlace k := ⟨Q, hQ_prime, hQ.ne_zero⟩
      rw [P.quadChar.map_mul', Complex.mul_im, P.quadChar_prime_im q, ih]
      ring
  have h := averagedColmez_reflection_of_totallyOdd k (Ideal.span {P.δ}) P.isPrime_span_δ.2.1
    P.quadChar
    (New.quadRayClassChar_isPrimitive k P.δ_totPos P.four_dvd_one_add_δ P.isPrime_span_δ.1)
    P.quadChar_not_isPrincipal
    hreal
    (realSignFinset_quadRayClassChar_eq_univ k P.δ_totPos P.four_dvd_one_add_δ P.isPrime_span_δ.2.1)
  exact h

end HasThetaFoldMain

end New

/-! ### Section 9: Pointed bottom CM-type transitivity & exact marked-height identity (`lead-c` 19:28 UTC)

Proves in Lean (not cited) the transitivity of `Gal(galoisClosureC P.F / ℚ)` on all `2 ^ [k : ℚ]`
bottom CM types and all `[k : ℚ] * 2 ^ [k : ℚ]` pointed bottom CM types `(Φ, τ)` of `P.F = k(√−δ)`,
and combines it with our unconditionally proved `New.Parameters.averagedColmez_reflection_quadChar`,
`P.natAbs_discr_F_eq`, and the two named cited inputs `ERH.YuanZhangAveraged` (Yuan–Zhang, Ann. Math.
187 (2018), Thm 1.1) and `ERH.YuanZhangMarked` (Thm 2.2, 2.3, Cor 2.6) to deduce the exact marked-height
identities:
* Bottom host: `2 * h_mark Φ τ = Real.log (rootDiscr P.F / (2 * Real.pi)) - P.colmezConst`;
* Stage `E_s`: `2 * h_E = -Real.log (P.bigOmega s)`, i.e. `Real.exp (-2 * h_E) = P.bigOmega s`. -/

section MarkedHeightNormalization

open NumberField InfinitePlace Finset

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Complex conjugation on a `ℚ`-algebra embedding `P.F →ₐ[ℚ] ℂ`. -/
def conjEmb (P : Parameters k) (σ : P.F →ₐ[ℚ] ℂ) : P.F →ₐ[ℚ] ℂ :=
  ((starRingEnd ℂ).comp σ.toRingHom).toRatAlgHom

lemma conjEmb_conjEmb (P : Parameters k) (σ : P.F →ₐ[ℚ] ℂ) :
    P.conjEmb (P.conjEmb σ) = σ := by
  ext x; simp [conjEmb]

lemma conjEmb_ne_self (P : Parameters k) (σ : P.F →ₐ[ℚ] ℂ) :
    P.conjEmb σ ≠ σ := by
  intro hEq
  have h1 := AlgHom.congr_fun hEq P.rF
  change star (σ P.rF) = σ P.rF at h1
  have h2 : star (σ P.rF) = -σ P.rF := by
    change star (σ.toRingHom P.rF) = -σ.toRingHom P.rF
    rw [← map_star_complex σ.toRingHom, P.star_rF, map_neg]
  have h0 : (2 : ℂ) * σ P.rF = 0 := by linear_combination h2 - h1
  exact P.rF_ne_zero (σ.injective ((mul_eq_zero.1 h0).resolve_left two_ne_zero |>.trans (map_zero σ).symm))

/-- The real place of `k` underlying an embedding `σ : P.F →ₐ[ℚ] ℂ`. -/
def embRow (P : Parameters k) (σ : P.F →ₐ[ℚ] ℂ) : InfinitePlace k :=
  InfinitePlace.mk (σ.toRingHom.comp (algebraMap k P.F))

lemma embRow_embedding (P : Parameters k) (σ : P.F →ₐ[ℚ] ℂ) (a : k) :
    (P.embRow σ).embedding a = σ (algebraMap k P.F a) := by
  have hreal : ComplexEmbedding.IsReal (σ.toRingHom.comp (algebraMap k P.F)) :=
    IsTotallyReal.complexEmbedding_isReal _
  exact RingHom.congr_fun (InfinitePlace.embedding_mk_eq_of_isReal hreal) a

lemma embRow_conjEmb (P : Parameters k) (σ : P.F →ₐ[ℚ] ℂ) :
    P.embRow (P.conjEmb σ) = P.embRow σ := by
  have hemb : (P.embRow (P.conjEmb σ)).embedding = (P.embRow σ).embedding := by
    ext a
    rw [P.embRow_embedding, P.embRow_embedding]
    change star (σ (algebraMap k P.F a)) = σ (algebraMap k P.F a)
    have hreal : ComplexEmbedding.IsReal (σ.toRingHom.comp (algebraMap k P.F)) :=
      IsTotallyReal.complexEmbedding_isReal _
    exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) a
  rw [← InfinitePlace.mk_embedding (P.embRow (P.conjEmb σ)), hemb, InfinitePlace.mk_embedding]

/-- Two embeddings `σ₁, σ₂ : P.F →ₐ[ℚ] ℂ` over the same real place of `k` are either equal or
complex conjugates of each other (since `P.F = k[P.rF]` with `P.rF ^ 2 = -P.δ`). -/
lemma eq_or_eq_conjEmb_of_embRow_eq (P : Parameters k) {σ₁ σ₂ : P.F →ₐ[ℚ] ℂ}
    (hrow : P.embRow σ₁ = P.embRow σ₂) :
    σ₁ = σ₂ ∨ σ₁ = P.conjEmb σ₂ := by
  have hk (a : k) : σ₁ (algebraMap k P.F a) = σ₂ (algebraMap k P.F a) := by
    rw [← P.embRow_embedding, ← P.embRow_embedding, hrow]
  have hsq : σ₁ P.rF ^ 2 = σ₂ P.rF ^ 2 := by
    rw [← map_pow, ← map_pow, P.rF_sq, map_neg, map_neg, hk]
  have hext (τ : P.F →ₐ[ℚ] ℂ) (hτk : ∀ a : k, σ₁ (algebraMap k P.F a) = τ (algebraMap k P.F a))
      (hr : σ₁ P.rF = τ P.rF) : σ₁ = τ := by
    let S : Subalgebra k P.F :=
      { carrier := {x : P.F | σ₁ x = τ x}
        mul_mem' := fun {x y} hx hy ↦ by change σ₁ (x * y) = τ (x * y); rw [map_mul, map_mul, hx, hy]
        one_mem' := by change σ₁ 1 = τ 1; simp
        add_mem' := fun {x y} hx hy ↦ by change σ₁ (x + y) = τ (x + y); rw [map_add, map_add, hx, hy]
        zero_mem' := by change σ₁ 0 = τ 0; simp
        algebraMap_mem' := hτk }
    have hle : Algebra.adjoin k ({P.rF} : Set P.F) ≤ S := by
      rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact hr
    ext x
    exact hle (P.adjoin_rF_eq_top ▸ Algebra.mem_top)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hr | hr
  · exact Or.inl (hext σ₂ hk hr)
  · refine Or.inr (hext (P.conjEmb σ₂) (fun a ↦ ?_) ?_)
    · rw [← P.embRow_embedding, ← P.embRow_embedding, P.embRow_conjEmb, hrow]
    · change σ₁ P.rF = star (σ₂.toRingHom P.rF)
      rw [← map_star_complex σ₂.toRingHom, P.star_rF, map_neg, hr]
      rfl

/-- Left action of `Gal(galoisClosureC P.F / ℚ)` on embeddings `P.F →ₐ[ℚ] ℂ`. -/
def galActEmb (P : Parameters k) (γ : Gal(galoisClosureC P.F / ℚ)) (σ : P.F →ₐ[ℚ] ℂ) :
    P.F →ₐ[ℚ] ℂ :=
  (galoisClosureC P.F).val.comp (γ.toAlgHom.comp (toGaloisClosureC P.F σ.toRingHom))

lemma galActEmb_one (P : Parameters k) (σ : P.F →ₐ[ℚ] ℂ) : P.galActEmb 1 σ = σ := by
  ext x; rfl

lemma galActEmb_mul (P : Parameters k) (γ₁ γ₂ : Gal(galoisClosureC P.F / ℚ))
    (σ : P.F →ₐ[ℚ] ℂ) :
    P.galActEmb (γ₁ * γ₂) σ = P.galActEmb γ₁ (P.galActEmb γ₂ σ) := by
  ext x
  change ((γ₁ (γ₂ (toGaloisClosureC P.F σ.toRingHom x))) : ℂ) =
    (γ₁ (toGaloisClosureC P.F (P.galActEmb γ₂ σ).toRingHom x) : ℂ)
  congr 1

lemma galActEmb_conjEmb (P : Parameters k) (γ : Gal(galoisClosureC P.F / ℚ))
    (σ : P.F →ₐ[ℚ] ℂ) :
    P.galActEmb γ (P.conjEmb σ) = P.conjEmb (P.galActEmb γ σ) := by
  ext x
  have h1 : toGaloisClosureC P.F (P.conjEmb σ).toRingHom x =
      P.complexConjGal (toGaloisClosureC P.F σ.toRingHom x) := by
    apply Subtype.ext
    rw [P.coe_complexConjGal]
    rfl
  change (γ (toGaloisClosureC P.F (P.conjEmb σ).toRingHom x) : ℂ) =
    star (γ (toGaloisClosureC P.F σ.toRingHom x) : ℂ)
  rw [h1, ← P.coe_complexConjGal]
  have hcomm := AlgEquiv.congr_fun (P.complexConjGal_mul_comm γ) (toGaloisClosureC P.F σ.toRingHom x)
  exact congrArg ((↑) : galoisClosureC P.F → ℂ) hcomm.symm

lemma embRow_galActEmb (P : Parameters k) (γ : Gal(galoisClosureC P.F / ℚ))
    (σ : P.F →ₐ[ℚ] ℂ) :
    P.embRow (P.galActEmb γ σ) = P.galActPlace γ (P.embRow σ) := by
  have hemb : (P.embRow (P.galActEmb γ σ)).embedding = (P.galActPlace γ (P.embRow σ)).embedding := by
    ext a
    rw [P.embRow_embedding, P.galActPlace_embedding]
    have h_eq : toGaloisClosureC P.F σ.toRingHom (algebraMap k P.F a) =
        P.galoisInclK (toGaloisClosureC k (P.embRow σ).embedding a) := by
      apply Subtype.ext
      change σ (algebraMap k P.F a) = (P.embRow σ).embedding a
      exact (P.embRow_embedding σ a).symm
    exact congrArg (fun z : galoisClosureC P.F ↦ (γ z : ℂ)) h_eq
  rw [← InfinitePlace.mk_embedding (P.embRow (P.galActEmb γ σ)), hemb, InfinitePlace.mk_embedding]

lemma galActEmb_signFlipAut (P : Parameters k) (ε : InfinitePlace k → ℤˣ) (σ : P.F →ₐ[ℚ] ℂ) :
    P.galActEmb (P.signFlipAut ε) σ =
      if ε (P.embRow σ) = 1 then σ else P.conjEmb σ := by
  have hrow : P.embRow (P.galActEmb (P.signFlipAut ε) σ) = P.embRow σ := by
    rw [P.embRow_galActEmb, P.galActPlace_signFlipAut]
  have hr_eq : toGaloisClosureC P.F σ.toRingHom P.rF = P.rootNegDelta (P.embRow σ) ∨
      toGaloisClosureC P.F σ.toRingHom P.rF = -P.rootNegDelta (P.embRow σ) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.1
    apply Subtype.ext
    change (σ P.rF) ^ 2 = ((P.rootNegDelta (P.embRow σ) : ℂ) ^ 2)
    have hsq := congrArg ((↑) : galoisClosureC P.F → ℂ) (P.rootNegDelta_sq (P.embRow σ))
    rw [← map_pow, P.rF_sq, map_neg, ← P.embRow_embedding]
    exact hsq.symm
  have hr_act : (P.galActEmb (P.signFlipAut ε) σ) P.rF = (ε (P.embRow σ) : ℤ) • σ P.rF := by
    change (P.signFlipAut ε (toGaloisClosureC P.F σ.toRingHom P.rF) : ℂ) = _
    rcases hr_eq with h | h
    · rw [h, P.signFlipAut_rootNegDelta]
      have hc := congrArg ((↑) : galoisClosureC P.F → ℂ) h
      change σ P.rF = (P.rootNegDelta (P.embRow σ) : ℂ) at hc
      rw [hc]; simp
    · rw [h, map_neg, P.signFlipAut_rootNegDelta]
      have hc := congrArg ((↑) : galoisClosureC P.F → ℂ) h
      change σ P.rF = -(P.rootNegDelta (P.embRow σ) : ℂ) at hc
      rw [hc]
      simp [smul_neg]
  rcases Int.units_eq_one_or (ε (P.embRow σ)) with hε | hε
  · rw [ite_eq_left hε]
    rw [hε, Units.val_one, one_zsmul] at hr_act
    rcases P.eq_or_eq_conjEmb_of_embRow_eq hrow with h | h
    · exact h
    · exfalso
      have h1 := AlgHom.congr_fun h P.rF
      rw [hr_act] at h1
      change σ P.rF = star (σ P.rF) at h1
      have h2 : star (σ P.rF) = -σ P.rF := by
        change star (σ.toRingHom P.rF) = -σ.toRingHom P.rF
        rw [← map_star_complex σ.toRingHom, P.star_rF, map_neg]
      have h0 : (2 : ℂ) * σ P.rF = 0 := by linear_combination h1 + h2
      exact P.rF_ne_zero (σ.injective ((mul_eq_zero.1 h0).resolve_left two_ne_zero |>.trans (map_zero σ).symm))
  · have hne1 : ε (P.embRow σ) ≠ 1 := by rw [hε]; decide
    rw [ite_eq_right hne1]
    rw [hε, Units.val_neg, Units.val_one, neg_smul, one_zsmul] at hr_act
    rcases P.eq_or_eq_conjEmb_of_embRow_eq hrow with h | h
    · exfalso
      have h1 := AlgHom.congr_fun h P.rF
      rw [hr_act] at h1
      have h0 : (2 : ℂ) * σ P.rF = 0 := by linear_combination -h1
      exact P.rF_ne_zero (σ.injective ((mul_eq_zero.1 h0).resolve_left two_ne_zero |>.trans (map_zero σ).symm))
    · exact h

/-- A CM type of the intrinsic bottom CM host `P.F = k(√−δ)`: a subset `Φ` of `P.F →ₐ[ℚ] ℂ`
picking exactly one embedding from each complex-conjugate pair `{σ, conj ∘ σ}`. -/
abbrev BottomCMType (P : Parameters k) :=
  { Φ : Finset (P.F →ₐ[ℚ] ℂ) // ∀ σ : P.F →ₐ[ℚ] ℂ, σ ∈ Φ ↔ P.conjEmb σ ∉ Φ }

lemma card_bottomCMType_val (P : Parameters k) (Φ : P.BottomCMType) :
    Φ.1.card = Module.finrank ℚ k := by
  have hsum : Φ.1.card + (Φ.1.image P.conjEmb).card = Fintype.card (P.F →ₐ[ℚ] ℂ) := by
    have hdisj : Disjoint Φ.1 (Φ.1.image P.conjEmb) := by
      rw [Finset.disjoint_left]
      intro σ hσ hmem
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hmem
      exact (Φ.2 τ).1 hτ hσ
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : Φ.1 ∪ Φ.1.image P.conjEmb = Finset.univ := by
      ext σ
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
      by_cases hσ : σ ∈ Φ.1
      · exact Or.inl hσ
      · exact Or.inr ⟨P.conjEmb σ, (Φ.2 (P.conjEmb σ)).2 (by rwa [P.conjEmb_conjEmb]), P.conjEmb_conjEmb σ⟩
    rw [hunion, Finset.card_univ]
  have hcard_img : (Φ.1.image P.conjEmb).card = Φ.1.card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ by
      have := congrArg P.conjEmb h; simpa [P.conjEmb_conjEmb] using this
  have hcard_F : Fintype.card (P.F →ₐ[ℚ] ℂ) = 2 * Module.finrank ℚ k := by
    rw [AlgHom.card ℚ P.F ℂ, ← Module.finrank_mul_finrank ℚ k P.F, P.finrank_k_F, mul_comm]
  omega

/-- Left action of `Gal(galoisClosureC P.F / ℚ)` on `P.BottomCMType`. -/
def galActCMType (P : Parameters k) (γ : Gal(galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType) :
    P.BottomCMType :=
  ⟨Φ.1.image (P.galActEmb γ), fun σ ↦ by
    have hbij (τ : P.F →ₐ[ℚ] ℂ) : τ ∈ Φ.1.image (P.galActEmb γ) ↔ P.galActEmb γ⁻¹ τ ∈ Φ.1 := by
      constructor
      · intro h
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
        rwa [← P.galActEmb_mul, inv_mul_cancel, P.galActEmb_one]
      · intro h
        exact Finset.mem_image.2 ⟨P.galActEmb γ⁻¹ τ, h, by rw [← P.galActEmb_mul, mul_inv_cancel, P.galActEmb_one]⟩
    rw [hbij σ, hbij (P.conjEmb σ), P.galActEmb_conjEmb]
    exact Φ.2 (P.galActEmb γ⁻¹ σ)⟩

/-- Every real place `ψ : InfinitePlace k` has a unique embedding in any bottom CM type `Φ` of `P.F`. -/
lemma existsUnique_mem_bottomCMType_of_embRow (P : Parameters k) (Φ : P.BottomCMType)
    (ψ : InfinitePlace k) :
    ∃! σ : P.F →ₐ[ℚ] ℂ, σ ∈ Φ.1 ∧ P.embRow σ = ψ := by
  -- Construct an embedding `σ₀ : P.F →ₐ[ℚ] ℂ` above `ψ`.
  let : Algebra k ℂ := ψ.embedding.toAlgebra
  have : IsScalarTower ℚ k ℂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q ↦ by
    change algebraMap ℚ ℂ q = ψ.embedding (algebraMap ℚ k q); simp)
  let σ₀_k : P.F →ₐ[k] ℂ := IsAlgClosed.lift
  let σ₀ : P.F →ₐ[ℚ] ℂ := σ₀_k.restrictScalars ℚ
  have hrow₀ : P.embRow σ₀ = ψ := by
    have hemb : (P.embRow σ₀).embedding = ψ.embedding := by
      ext a
      rw [P.embRow_embedding]
      exact σ₀_k.commutes a
    rw [← InfinitePlace.mk_embedding (P.embRow σ₀), hemb, InfinitePlace.mk_embedding]
  have hex : ∃ σ : P.F →ₐ[ℚ] ℂ, σ ∈ Φ.1 ∧ P.embRow σ = ψ := by
    by_cases hσ : σ₀ ∈ Φ.1
    · exact ⟨σ₀, hσ, hrow₀⟩
    · exact ⟨P.conjEmb σ₀, (Φ.2 (P.conjEmb σ₀)).2 (by rwa [P.conjEmb_conjEmb]), by rw [P.embRow_conjEmb, hrow₀]⟩
  obtain ⟨σ, hσ_mem, hσ_row⟩ := hex
  refine ⟨σ, ⟨hσ_mem, hσ_row⟩, fun τ ⟨hτ_mem, hτ_row⟩ ↦ ?_⟩
  rcases P.eq_or_eq_conjEmb_of_embRow_eq (hτ_row.trans hσ_row.symm) with h | h
  · exact h
  · exfalso
    rw [h] at hτ_mem
    exact (Φ.2 σ).1 hσ_mem hτ_mem

/-- **Sign-flip transitivity on all `2 ^ [k : ℚ]` bottom CM types of `P.F = k(√−δ)`:**
for any two bottom CM types `Φ₁, Φ₂`, there is `ε : InfinitePlace k → ℤˣ` with
`P.galActCMType (P.signFlipAut ε) Φ₁ = Φ₂`. -/
theorem exists_signFlipAut_map_bottomCMType (P : Parameters k) (Φ₁ Φ₂ : P.BottomCMType) :
    ∃ ε : InfinitePlace k → ℤˣ, P.galActCMType (P.signFlipAut ε) Φ₁ = Φ₂ := by
  let ε : InfinitePlace k → ℤˣ := fun ψ ↦
    if (P.existsUnique_mem_bottomCMType_of_embRow Φ₁ ψ).choose =
        (P.existsUnique_mem_bottomCMType_of_embRow Φ₂ ψ).choose then 1 else -1
  refine ⟨ε, Subtype.ext ?_⟩
  ext σ
  constructor
  · intro hσ
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hσ
    set ψ := P.embRow τ
    have hτ_eq : τ = (P.existsUnique_mem_bottomCMType_of_embRow Φ₁ ψ).choose :=
      (P.existsUnique_mem_bottomCMType_of_embRow Φ₁ ψ).choose_spec.2 τ ⟨hτ, rfl⟩
    set τ₂ := (P.existsUnique_mem_bottomCMType_of_embRow Φ₂ ψ).choose
    have hτ₂ := (P.existsUnique_mem_bottomCMType_of_embRow Φ₂ ψ).choose_spec.1
    rw [P.galActEmb_signFlipAut]
    by_cases hEq : (P.existsUnique_mem_bottomCMType_of_embRow Φ₁ ψ).choose = τ₂
    · have hε1 : ε ψ = 1 := by dsimp only [ε]; rw [ite_eq_left hEq]
      rw [ite_eq_left hε1, hτ_eq, hEq]
      exact hτ₂.1
    · have hεm1 : ε ψ = -1 := by dsimp only [ε]; rw [ite_eq_right hEq]
      have hεne1 : ε ψ ≠ 1 := by rw [hεm1]; decide
      rw [ite_eq_right hεne1]
      rcases P.eq_or_eq_conjEmb_of_embRow_eq (hτ₂.2.symm : P.embRow τ = P.embRow τ₂) with h | h
      · exact absurd (hτ_eq.symm.trans h) hEq
      · rw [h, P.conjEmb_conjEmb]
        exact hτ₂.1
  · intro hσ
    set ψ := P.embRow σ
    have hσ_eq : σ = (P.existsUnique_mem_bottomCMType_of_embRow Φ₂ ψ).choose :=
      (P.existsUnique_mem_bottomCMType_of_embRow Φ₂ ψ).choose_spec.2 σ ⟨hσ, rfl⟩
    set τ₁ := (P.existsUnique_mem_bottomCMType_of_embRow Φ₁ ψ).choose
    have hτ₁ := (P.existsUnique_mem_bottomCMType_of_embRow Φ₁ ψ).choose_spec.1
    refine Finset.mem_image.2 ⟨τ₁, hτ₁.1, ?_⟩
    rw [P.galActEmb_signFlipAut, hτ₁.2]
    by_cases hEq : τ₁ = (P.existsUnique_mem_bottomCMType_of_embRow Φ₂ ψ).choose
    · have hε1 : ε ψ = 1 := by dsimp only [ε]; rw [ite_eq_left hEq]
      rw [ite_eq_left hε1, hEq, ← hσ_eq]
    · have hεm1 : ε ψ = -1 := by dsimp only [ε]; rw [ite_eq_right hEq]
      have hεne1 : ε ψ ≠ 1 := by rw [hεm1]; decide
      rw [ite_eq_right hεne1]
      rcases P.eq_or_eq_conjEmb_of_embRow_eq (hτ₁.2 : P.embRow τ₁ = P.embRow σ) with h | h
      · exact absurd (h.trans hσ_eq) hEq
      · have h' : τ₁ = P.conjEmb σ := h
        rw [h', P.conjEmb_conjEmb]

/-- **Galois transitivity on all `2 ^ [k : ℚ]` bottom CM types of `P.F = k(√−δ)` (`vacuum-and-height.md`
§II.2 Step 3, PROVED in Lean):** for any two bottom CM types `Φ₁, Φ₂`, there is a sign-flip
automorphism `γ = P.signFlipAut ε ∈ Gal(galoisClosureC P.F / ℚ)` with `P.galActCMType γ Φ₁ = Φ₂`. -/
theorem exists_gal_map_bottomCMType (P : Parameters k) (Φ₁ Φ₂ : P.BottomCMType) :
    ∃ γ : Gal(galoisClosureC P.F / ℚ), P.galActCMType γ Φ₁ = Φ₂ := by
  obtain ⟨ε, hε⟩ := P.exists_signFlipAut_map_bottomCMType Φ₁ Φ₂
  exact ⟨P.signFlipAut ε, hε⟩

/-- **Galois transitivity on all `[k : ℚ] * 2 ^ [k : ℚ]` pointed bottom CM types `(Φ, τ)` of
`P.F = k(√−δ)` (`lead-c` 19:28 UTC & `vacuum-and-height.md` §II.2 Step 3, PROVED in Lean):**
for any two bottom CM types `Φ₁, Φ₂` and any marks `τ₁ ∈ Φ₁`, `τ₂ ∈ Φ₂`, there exists
`γ ∈ Gal(galoisClosureC P.F / ℚ)` carrying `Φ₁` onto `Φ₂` and `τ₁` onto `τ₂`. -/
theorem exists_gal_map_pointedBottomCMType (P : Parameters k) (Φ₁ Φ₂ : P.BottomCMType)
    {τ₁ τ₂ : P.F →ₐ[ℚ] ℂ} (hτ₁ : τ₁ ∈ Φ₁.1) (hτ₂ : τ₂ ∈ Φ₂.1) :
    ∃ γ : Gal(galoisClosureC P.F / ℚ), P.galActCMType γ Φ₁ = Φ₂ ∧ P.galActEmb γ τ₁ = τ₂ := by
  let L := galoisClosureC P.F
  set ψ₁ : InfinitePlace k := P.embRow τ₁
  set ψ₂ : InfinitePlace k := P.embRow τ₂
  -- Step 1: Move the real place `ψ₁` to `ψ₂` using normality of `L / ℚ`.
  let f₁ : k →ₐ[ℚ] L := P.galoisInclK.comp (toGaloisClosureC k ψ₁.embedding)
  let f₂ : k →ₐ[ℚ] L := P.galoisInclK.comp (toGaloisClosureC k ψ₂.embedding)
  let eRange : f₁.fieldRange ≃ₐ[ℚ] f₂.fieldRange :=
    (AlgEquiv.ofInjectiveField f₁).symm.trans (AlgEquiv.ofInjectiveField f₂)
  let γ₀Hom : L →ₐ[ℚ] L := (f₂.fieldRange.val.comp eRange.toAlgHom).liftNormal L
  let γ₀ : Gal(L / ℚ) := AlgEquiv.ofBijective γ₀Hom
    ⟨γ₀Hom.injective, (LinearMap.injective_iff_surjective (f := γ₀Hom.toLinearMap)).1 γ₀Hom.injective⟩
  have hγ₀_row : P.galActPlace γ₀ ψ₁ = ψ₂ := by
    have hemb : (P.galActPlace γ₀ ψ₁).embedding = ψ₂.embedding := by
      ext a
      rw [P.galActPlace_embedding]
      change (γ₀Hom (f₁ a) : ℂ) = ψ₂.embedding a
      have hlift : γ₀Hom (f₁ a) = f₂ a := by
        have h1 := AlgHom.liftNormal_commutes (f₂.fieldRange.val.comp eRange.toAlgHom) L
          ⟨f₁ a, ⟨a, rfl⟩⟩
        have h2 : eRange ⟨f₁ a, ⟨a, rfl⟩⟩ = ⟨f₂ a, ⟨a, rfl⟩⟩ := by
          have hsymm : (AlgEquiv.ofInjectiveField f₁).symm ⟨f₁ a, ⟨a, rfl⟩⟩ = a :=
            (AlgEquiv.ofInjectiveField f₁).symm_apply_apply a
          change (AlgEquiv.ofInjectiveField f₂) ((AlgEquiv.ofInjectiveField f₁).symm ⟨f₁ a, ⟨a, rfl⟩⟩) =
            ⟨f₂ a, ⟨a, rfl⟩⟩
          rw [hsymm]
          rfl
        change γ₀Hom (f₁ a) = f₂ a
        simpa [γ₀Hom, h2] using h1
      rw [hlift]
      rfl
    rw [← InfinitePlace.mk_embedding (P.galActPlace γ₀ ψ₁), hemb, InfinitePlace.mk_embedding]
  -- Step 2: Match all signs by `P.signFlipAut ε`, keeping `ψ₂` fixed.
  obtain ⟨ε, hε⟩ := P.exists_signFlipAut_map_bottomCMType (P.galActCMType γ₀ Φ₁) Φ₂
  refine ⟨P.signFlipAut ε * γ₀, ?_, ?_⟩
  · apply Subtype.ext
    change Φ₁.1.image (P.galActEmb (P.signFlipAut ε * γ₀)) = Φ₂.1
    have hcomp : Φ₁.1.image (P.galActEmb (P.signFlipAut ε * γ₀)) =
        (Φ₁.1.image (P.galActEmb γ₀)).image (P.galActEmb (P.signFlipAut ε)) := by
      rw [Finset.image_image]
      exact Finset.image_congr fun σ _ ↦ P.galActEmb_mul _ _ σ
    rw [hcomp]
    exact congrArg Subtype.val hε
  · have hmem₂ : P.galActEmb (P.signFlipAut ε * γ₀) τ₁ ∈ Φ₂.1 := by
      rw [P.galActEmb_mul]
      have hmem1' : P.galActEmb γ₀ τ₁ ∈ (P.galActCMType γ₀ Φ₁).1 := Finset.mem_image_of_mem _ hτ₁
      have hmem2' : P.galActEmb (P.signFlipAut ε) (P.galActEmb γ₀ τ₁) ∈
          (P.galActCMType (P.signFlipAut ε) (P.galActCMType γ₀ Φ₁)).1 :=
        Finset.mem_image_of_mem _ hmem1'
      rwa [hε] at hmem2'
    have hrow₂ : P.embRow (P.galActEmb (P.signFlipAut ε * γ₀) τ₁) = ψ₂ := by
      rw [P.embRow_galActEmb, P.galActPlace_mul, P.galActPlace_signFlipAut, hγ₀_row]
    exact (P.existsUnique_mem_bottomCMType_of_embRow Φ₂ ψ₂).unique ⟨hmem₂, hrow₂⟩ ⟨hτ₂, rfl⟩

lemma nonempty_bottomCMType (P : Parameters k) : Nonempty P.BottomCMType := by
  let Φ₀ : Finset (P.F →ₐ[ℚ] ℂ) := Finset.univ.filter fun σ ↦ 0 < (σ P.rF).im
  refine ⟨⟨Φ₀, fun σ ↦ ?_⟩⟩
  simp only [Φ₀, Finset.mem_filter, Finset.mem_univ, true_and]
  have him_ne : (σ P.rF).im ≠ 0 := by
    intro him0
    have hre : (σ P.rF ^ 2).re = -((P.embRow σ).embedding (P.δ : k)).re := by
      rw [← map_pow, P.rF_sq, map_neg, ← P.embRow_embedding, Complex.neg_re]
    have hpos : 0 < ((P.embRow σ).embedding (P.δ : k)).re := P.δ_totPos (P.embRow σ).embedding
    simp only [sq, Complex.mul_re, him0, mul_zero, sub_zero] at hre
    nlinarith
  have hconj_im : ((P.conjEmb σ) P.rF).im = -(σ P.rF).im := by
    change (star (σ P.rF)).im = -(σ P.rF).im
    simp
  rw [hconj_im, not_lt]
  constructor
  · intro h; linarith
  · intro h; exact lt_of_le_of_ne (by linarith) him_ne.symm

end New.Parameters

namespace ERH

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Named cited input 1 (`lead-c` 19:28 UTC; Yuan–Zhang, *On the averaged Colmez conjecture*,
Ann. Math. 187 (2018), Thm 1.1):** the total Faltings height `h_tot` of the bottom CM host
`P.F = k(√−δ)` is Galois-invariant across bottom CM types and its average over all `2 ^ [k : ℚ]`
bottom CM types equals `-(1/2) Re (L'/L)(0, P.quadChar) - (1/4) log(|d_F| / |d_k|)`. -/
structure YuanZhangAveraged (P : New.Parameters k) (h_tot : P.BottomCMType → ℝ) : Prop where
  gal_invariant : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
    h_tot (P.galActCMType γ Φ) = h_tot Φ
  avg_eq :
    (∑ Φ : P.BottomCMType, h_tot Φ) / (Fintype.card P.BottomCMType : ℝ) =
      -(1 / 2 : ℝ) * (logDeriv (New.entireRayHeckeL k P.quadChar) 0).re -
        (1 / 4 : ℝ) * Real.log (((NumberField.discr P.F).natAbs : ℝ) / ((NumberField.discr k).natAbs : ℝ))

/-- **Named cited input 2 (`lead-c` 19:28 UTC; Yuan–Zhang, *On the averaged Colmez conjecture*,
Ann. Math. 187 (2018), Thm 2.2, Thm 2.3, Cor 2.6):** the marked heights `h_mark Φ τ` are
Galois-equivariant across pointed bottom CM types `(Φ, τ)` and the average discrepancy
`h_tot Φ - ∑ τ ∈ Φ, h_mark Φ τ` equals `-(1/4) log |d_k|`. -/
structure YuanZhangMarked (P : New.Parameters k) (h_tot : P.BottomCMType → ℝ)
    (h_mark : ∀ Φ : P.BottomCMType, Φ.1 → ℝ) : Prop where
  gal_equivariant : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType) (τ : Φ.1),
    h_mark (P.galActCMType γ Φ) ⟨P.galActEmb γ τ.1, Finset.mem_image_of_mem _ τ.2⟩ = h_mark Φ τ
  avg_diff_eq :
    (∑ Φ : P.BottomCMType, (h_tot Φ - ∑ τ : Φ.1, h_mark Φ τ)) / (Fintype.card P.BottomCMType : ℝ) =
      -(1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ)

/-- **Exact bottom-host marked-height identity (`lead-c` 19:28 UTC & `vacuum-and-height.md` §II.2):**
for EVERY totally real `k`, EVERY `P : New.Parameters k`, EVERY bottom CM type `Φ`, and EVERY
mark `τ ∈ Φ`, combining `YuanZhangAveraged`, `YuanZhangMarked`, our proved pointed-type
transitivity `P.exists_gal_map_pointedBottomCMType`, our proved `P.averagedColmez_reflection_quadChar`,
and `P.natAbs_discr_F_eq` yields the EXACT identity (with zero free constant):
`2 * h_mark Φ τ = Real.log (rootDiscr P.F / (2 * Real.pi)) - P.colmezConst`. -/
theorem bottomMarkedHeight_eq_of_yuanZhang (P : New.Parameters k)
    {h_tot : P.BottomCMType → ℝ} {h_mark : ∀ Φ : P.BottomCMType, Φ.1 → ℝ}
    (hAvg : YuanZhangAveraged P h_tot) (hMark : YuanZhangMarked P h_tot h_mark)
    (Φ : P.BottomCMType) (τ : Φ.1) :
    h_tot Φ =
      (1 / 4 : ℝ) * Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) +
        (Module.finrank ℚ k : ℝ) / 2 * (-P.colmezConst - Real.log (2 * Real.pi)) ∧
    2 * h_mark Φ τ = Real.log (rootDiscr P.F / (2 * Real.pi)) - P.colmezConst := by
  have : Nonempty P.BottomCMType := P.nonempty_bottomCMType
  have hcard_pos : (0 : ℝ) < (Fintype.card P.BottomCMType : ℝ) :=
    Nat.cast_pos.2 Fintype.card_pos
  have hdk_pos : (0 : ℝ) < ((NumberField.discr k).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k))
  have hd_pos : (0 : ℝ) < (P.d : ℝ) := Nat.cast_pos.2 P.d_prime.pos
  -- Step 1: `h_tot` is constant across all bottom CM types by `P.exists_gal_map_bottomCMType`.
  have h_tot_const (Φ' : P.BottomCMType) : h_tot Φ' = h_tot Φ := by
    obtain ⟨γ, hγ⟩ := P.exists_gal_map_bottomCMType Φ Φ'
    rw [← hγ, hAvg.gal_invariant]
  have h_tot_eq_avg : h_tot Φ = (∑ Φ' : P.BottomCMType, h_tot Φ') / (Fintype.card P.BottomCMType : ℝ) := by
    rw [Finset.sum_congr rfl (fun Φ' _ ↦ h_tot_const Φ'), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_pos.ne']
  -- Step 2: Evaluate `h_tot Φ` via `YuanZhangAveraged`, `P.natAbs_discr_F_eq`, and `P.averagedColmez_reflection_quadChar`.
  have h_ratio : ((NumberField.discr P.F).natAbs : ℝ) / ((NumberField.discr k).natAbs : ℝ) =
      ((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ) := by
    rw [P.natAbs_discr_F_eq, Nat.cast_mul, Nat.cast_pow, sq]
    field_simp [hdk_pos.ne']
  have h_refl := P.averagedColmez_reflection_quadChar
  have h_abs_discr : ((|NumberField.discr k| : ℤ) : ℝ) = ((NumberField.discr k).natAbs : ℝ) := by
    rw [Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h_abs_discr] at h_refl
  have h_tot_val : h_tot Φ =
      (1 / 4 : ℝ) * Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) +
        (Module.finrank ℚ k : ℝ) / 2 * (-P.colmezConst - Real.log (2 * Real.pi)) := by
    rw [h_tot_eq_avg, hAvg.avg_eq, h_ratio, h_refl]
  -- Step 3: `h_mark` is constant across all pointed bottom CM types by `P.exists_gal_map_pointedBottomCMType`.
  have h_mark_const (Φ' : P.BottomCMType) (τ' : Φ'.1) : h_mark Φ' τ' = h_mark Φ τ := by
    obtain ⟨γ, hγΦ, hγτ⟩ := P.exists_gal_map_pointedBottomCMType Φ Φ' τ.2 τ'.2
    have h1 := hMark.gal_equivariant γ Φ τ
    have h2 : (⟨P.galActEmb γ τ.1, Finset.mem_image_of_mem _ τ.2⟩ : (P.galActCMType γ Φ).1) =
        hγΦ ▸ τ' := by
      subst hγΦ; exact Subtype.ext hγτ
    subst hγΦ
    simpa [h2] using h1
  have h_sum_mark (Φ' : P.BottomCMType) :
      ∑ τ' : Φ'.1, h_mark Φ' τ' = (Module.finrank ℚ k : ℝ) * h_mark Φ τ := by
    rw [Finset.sum_congr rfl (fun τ' _ ↦ h_mark_const Φ' τ'), Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, P.card_bottomCMType_val Φ', nsmul_eq_mul]
  -- Step 4: Substitute into `YuanZhangMarked.avg_diff_eq` and simplify using `rootDiscr P.F`.
  have h_diff_eq : h_tot Φ - (Module.finrank ℚ k : ℝ) * h_mark Φ τ =
      -(1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) := by
    have h1 := hMark.avg_diff_eq
    have hconst : ∀ Φ' : P.BottomCMType,
        h_tot Φ' - ∑ τ' : Φ'.1, h_mark Φ' τ' = h_tot Φ - (Module.finrank ℚ k : ℝ) * h_mark Φ τ :=
      fun Φ' ↦ by rw [h_tot_const Φ', h_sum_mark Φ']
    rw [Finset.sum_congr rfl (fun Φ' _ ↦ hconst Φ'), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_pos.ne'] at h1
    exact h1
  have h_log_dF : Real.log ((NumberField.discr P.F).natAbs : ℝ) =
      2 * (Module.finrank ℚ k : ℝ) * Real.log (rootDiscr P.F) := by
    have hpow : rootDiscr P.F ^ (2 * Module.finrank ℚ k) = ((NumberField.discr P.F).natAbs : ℝ) := by
      have hfin : Module.finrank ℚ P.F = 2 * Module.finrank ℚ k := by
        rw [← Module.finrank_mul_finrank ℚ k P.F, P.finrank_k_F, mul_comm]
      have hnum : 2 * New.Core.numInfPlaces P.F = 2 * Module.finrank ℚ k := by
        rw [← hfin, ← New.finrank_eq_two_mul_card_infinitePlace]
      have hdisc := New.abs_discr_eq_rootDiscr_pow (K := P.F)
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hdisc
      have hsq : (rootDiscr P.F ^ New.Core.numInfPlaces P.F) ^ 2 =
          rootDiscr P.F ^ (2 * Module.finrank ℚ k) := by
        rw [← pow_mul, mul_comm _ 2, hnum]
      rw [← hsq, ← hdisc]
    rw [← hpow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have h_log_split :
      Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) +
          Real.log ((NumberField.discr k).natAbs : ℝ) =
        Real.log ((NumberField.discr P.F).natAbs : ℝ) := by
    rw [← Real.log_mul (mul_pos hdk_pos hd_pos).ne' hdk_pos.ne', P.natAbs_discr_F_eq,
      Nat.cast_mul, Nat.cast_pow, sq]
    congr 1; ring
  have hk_ne : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  refine ⟨h_tot_val, ?_⟩
  rw [Real.log_div (New.rootDiscr_pos (K := P.F)).ne' (by positivity)]
  have h_lin : (Module.finrank ℚ k : ℝ) * (2 * h_mark Φ τ) =
      (Module.finrank ℚ k : ℝ) * (Real.log (rootDiscr P.F) - Real.log (2 * Real.pi) - P.colmezConst) := by
    linarith [h_tot_val, h_diff_eq, h_log_dF, h_log_split]
  exact mul_left_cancel₀ hk_ne h_lin

/-- **Exact stage marked-height identity (`lead-c` 19:28 UTC & `vacuum-and-height.md` §II.1–II.2):**
for EVERY totally real `k`, EVERY `P : New.Parameters k`, and EVERY stage `s : ℕ`, if the stage
marked height `h_E` satisfies the induced-type shift
`2 * h_E - 2 * h_mark Φ τ = Real.log (rootDiscr (P.E s) / rootDiscr P.F)`, then
`2 * h_E = -Real.log (P.bigOmega s)` and `Real.exp (-2 * h_E) = P.bigOmega s` identically. -/
theorem stageMarkedHeight_eq_neg_log_bigOmega (P : New.Parameters k) (s : ℕ)
    {h_tot : P.BottomCMType → ℝ} {h_mark : ∀ Φ : P.BottomCMType, Φ.1 → ℝ}
    (hAvg : YuanZhangAveraged P h_tot) (hMark : YuanZhangMarked P h_tot h_mark)
    (Φ : P.BottomCMType) (τ : Φ.1) {h_E : ℝ}
    (h_shift : 2 * h_E - 2 * h_mark Φ τ = Real.log (rootDiscr (P.E s) / rootDiscr P.F)) :
    2 * h_E = -Real.log (P.bigOmega s) ∧ Real.exp (-2 * h_E) = P.bigOmega s := by
  have hbot := (bottomMarkedHeight_eq_of_yuanZhang P hAvg hMark Φ τ).2
  have h_big : Real.log (P.bigOmega s) =
      P.colmezConst + Real.log (2 * Real.pi) - Real.log (rootDiscr (P.E s)) := by
    rw [New.Parameters.bigOmega, Real.log_mul (Real.exp_pos _).ne'
      (div_pos (by positivity) (New.rootDiscr_pos (K := P.E s))).ne', Real.log_exp,
      Real.log_div (by positivity) (New.rootDiscr_pos (K := P.E s)).ne']
    ring
  have h_bot_split : Real.log (rootDiscr P.F / (2 * Real.pi)) =
      Real.log (rootDiscr P.F) - Real.log (2 * Real.pi) :=
    Real.log_div (New.rootDiscr_pos (K := P.F)).ne' (by positivity)
  have h_shift_split : Real.log (rootDiscr (P.E s) / rootDiscr P.F) =
      Real.log (rootDiscr (P.E s)) - Real.log (rootDiscr P.F) :=
    Real.log_div (New.rootDiscr_pos (K := P.E s)).ne' (New.rootDiscr_pos (K := P.F)).ne'
  have h2E : 2 * h_E = -Real.log (P.bigOmega s) := by linarith
  refine ⟨h2E, ?_⟩
  rw [show -2 * h_E = -(2 * h_E) by ring, h2E, neg_neg]
  exact Real.exp_log (by
    rw [New.Parameters.bigOmega]
    exact mul_pos (Real.exp_pos _) (div_pos (by positivity) (New.rootDiscr_pos (K := P.E s))))

end ERH

end MarkedHeightNormalization
