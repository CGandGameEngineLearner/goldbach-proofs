import Lib.ClassField.Places.DecompositionCompletion
import Lib.General.NumberTheory.PadicLimitsValuation
import New.Derivatives.Field.PrimeDecomposition

/-!
# Full sign group and exact all-reading Frobenius-pattern averaging

Let `k` be a totally real number field, `P : New.Parameters k`, `F = P.F = k(√−δ)`,
`K₀ = New.galoisClosureC k`, `L = New.galoisClosureC P.F`, and
`L⁺ = NumberField.maximalRealSubfield L`.

This file proves the full sign-group structure of `Gal(L / K₀)` and the exact all-reading
Frobenius-pattern averaging identity for the intrinsic CM host `P.F = k(√−δ)`:

1. **Prime-norm subset square-class independence
   (`New.Parameters.not_isSquare_prod_conjugates_in_galoisClosureC`):** because `(P.δ)` has prime
   norm `P.d` unramified in `k`, for every nonempty subset `S` of real places of `k`,
   `∏ ψ ∈ S, ψ(P.δ)` is not a square in `K₀`.
2. **Full sign group (`New.Parameters.existsUnique_signFlip_aut`, `signFlipAut`, `signFlipAut_sq`,
   `complexConjGal`, `coe_complexConjGal`, `galoisInclKMaxReal`, `toMaxReal`):** for every sign
   vector `ε : InfinitePlace k → ℤˣ`, there is a unique automorphism `τ ∈ Gal(L / ℚ)` fixing `K₀`
   pointwise and satisfying `τ (r_ψ) = ε ψ • r_ψ` for every `ψ : InfinitePlace k`, where
   `r_ψ = i √(ψ(P.δ)) ∈ L`. In particular, `complexConjGal = signFlipAut (fun _ ↦ -1)` acts as
   complex conjugation on `L` and is central in `Gal(L / ℚ)`.
3. **Exact all-reading Frobenius-pattern averaging
   (`New.Parameters.frobPartnerWeight`, `New.Parameters.avgOverPrimesAbove_frobPartnerWeight_mul`,
   `New.Parameters.avgOverPrimesAbove_tsum_frobPartnerWeight_mul`):**
   for every `p e : ℕ`, every base real place `ς : InfinitePlace k`, and every `F : FinPlace k → ℝ`,
   the pointwise Frobenius partner weight `P.frobPartnerWeight p w e ς ∈ [0, 1]` on `w : FinPlace L⁺`
   (independent of any `[PadicPlace p]` choice; equal to `{0, 1/2, 1}` via
   `((frobAtEmb φ ^ e) (P.rootNegDelta ς) : ℂ).im < 0` at every unramified prime `p ∤ discr k`
   including BOTH `p = 2` [when `2 ∤ discr k`] and `p = P.d`, never over-claiming on ordinary
   `(+,+)` orbits at `f(𝔮) ≥ 2`, and equal to `P.localWeight q e` at the fixed split-wild ramified
   support `p ∣ discr k`) satisfies unconditionally:
   ```
   avgOverPrimesAbove L⁺ p (fun w ↦ P.frobPartnerWeight p w e ς * F (FinPlace.comap (P.toMaxReal ς) w)) =
     avgOverPrimesAbove k p (fun q ↦ P.localWeight q e * F q)
   ```
   Pointwise equality holds whenever `e = 0`, `(p : ℤ) ∣ discr k`, `𝔮 = (P.δ)`, or `f(𝔮) ∣ e`
   (in particular at `k = ℚ` and whenever `SplitsCompletely P.F p`); when `¬(p : ℤ) ∣ discr k`,
   `¬(f(𝔮) ∣ e)`, and `𝔮 ≠ (P.δ)`, the single-place sign-flip involution `τ_{ψ₁} ∈ Gal(L / K₀)`
   pairs `0 ↔ 1` over each `Gal(L / K₀)`-fiber.
-/

noncomputable section

open NumberField InfinitePlace Ideal Finset Classical

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-! ## §1. Unramified prime-norm square-class independence in `galoisClosureC k` -/

private lemma algebra_norm_pos_of_totPos {δ : 𝓞 k}
    (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re) :
    0 < Algebra.norm ℤ δ := by
  have h_real (ψ : k →+* ℂ) : ψ (δ : k) = ((ψ (δ : k)).re : ℂ) := by
    have h_conj_eq : starRingEnd ℂ (ψ (δ : k)) = ψ (δ : k) :=
      RingHom.congr_fun
        (NumberField.ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal ψ))
        (δ : k)
    have h_im : (ψ (δ : k)).im = 0 := by
      have h1 := congrArg Complex.im h_conj_eq
      simp only [Complex.conj_im] at h1
      linarith
    exact Complex.ext rfl (by simpa using h_im)
  have h_prod : ((Algebra.norm ℚ (δ : k) : ℚ) : ℂ) = ∏ σ : k →ₐ[ℚ] ℂ, ((σ (δ : k)).re : ℂ) := by
    have h0 := Algebra.norm_eq_prod_embeddings ℚ ℂ (δ : k)
    have h_alg : algebraMap ℚ ℂ (Algebra.norm ℚ (δ : k)) = ((Algebra.norm ℚ (δ : k) : ℚ) : ℂ) := rfl
    rw [← h_alg, h0]
    exact Finset.prod_congr rfl fun σ _ ↦ h_real σ.toRingHom
  have h_norm_re : (Algebra.norm ℚ (δ : k) : ℝ) = ∏ σ : k →ₐ[ℚ] ℂ, (σ (δ : k)).re := by
    rw [← Complex.ofReal_prod] at h_prod
    have h1 := congrArg Complex.re h_prod
    rw [Complex.ofReal_re, Complex.ratCast_re] at h1
    exact h1
  have h_pos_rat : (0 : ℝ) < (Algebra.norm ℚ (δ : k) : ℝ) := by
    rw [h_norm_re]
    exact Finset.prod_pos fun σ _ ↦ hδ_pos σ.toRingHom
  have h_int : ((Algebra.norm ℤ δ : ℤ) : ℚ) = Algebra.norm ℚ (δ : k) :=
    Algebra.coe_norm_int δ
  have h_pos_int : (0 : ℝ) < (Algebra.norm ℤ δ : ℝ) := by
    rwa [← Rat.cast_intCast, h_int]
  exact_mod_cast h_pos_int

omit [IsTotallyReal k] in
private lemma natCast_notMem_sq_galoisClosureC {p : ℕ} [hp : Fact p.Prime]
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k)
    (w : FinPlace (galoisClosureC k)) (hw : (p : 𝓞 (galoisClosureC k)) ∈ w.asIdeal) :
    (p : 𝓞 (galoisClosureC k)) ∉ w.asIdeal ^ 2 := by
  have hram : w.asIdeal.ramificationIdx ℤ = 1 :=
    ramificationIdx_eq_one_of_not_dvd_discr
      (not_dvd_discr_galoisClosureC_of_not_dvd_discr hp_discr) hw
  intro hmem2
  have hmult := ramificationIdx_eq_multiplicity_natCast hw
  have hfin : FiniteMultiplicity w.asIdeal (Ideal.span {(p : 𝓞 (galoisClosureC k))}) :=
    FiniteMultiplicity.of_prime_left w.prime (by simp [hp.out.ne_zero])
  have h2le : 2 ≤ multiplicity w.asIdeal (Ideal.span {(p : 𝓞 (galoisClosureC k))}) :=
    hfin.le_multiplicity_of_pow_dvd
      (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hmem2))
  omega

private lemma isIntegral_of_sq {A : Type*} [CommRing A] {x : A} (hx : IsIntegral ℤ (x ^ 2)) :
    IsIntegral ℤ x := by
  obtain ⟨p, hp_monic, hp_eval⟩ := hx
  refine ⟨p.comp (Polynomial.X ^ 2), hp_monic.comp (Polynomial.monic_X_pow 2) (by simp), ?_⟩
  simpa [Polynomial.eval₂_comp] using hp_eval

/-- Canonical equivalence between the real places `InfinitePlace k` of a totally real number field
`k` and its complex embeddings `k →ₐ[ℚ] ℂ`. -/
def realPlaceEquivAlgHom : InfinitePlace k ≃ (k →ₐ[ℚ] ℂ) where
  toFun ς := ς.embedding.toRatAlgHom
  invFun ψ := InfinitePlace.mk ψ.toRingHom
  left_inv ς := InfinitePlace.mk_embedding ς
  right_inv ψ := by
    ext x
    have h_real : ComplexEmbedding.IsReal ψ.toRingHom :=
      IsTotallyReal.complexEmbedding_isReal ψ.toRingHom
    rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (InfinitePlace.mk ψ.toRingHom))
      with h | h
    · exact RingHom.congr_fun h x
    · have h1 := congrArg (starRingEnd ℂ) (RingHom.congr_fun h x)
      have h2 : starRingEnd ℂ (ψ x) = ψ x :=
        RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 h_real) x
      simpa [ComplexEmbedding.conjugate, h2] using h1

/-- **Prime-norm subset square-class independence in `K₀ = galoisClosureC k`:**
for every `P : Parameters k` and every nonempty set `S : Finset (InfinitePlace k)`,
`∏ ψ ∈ S, toGaloisClosureC k ψ.embedding P.δ` is not a square in `galoisClosureC k`. -/
theorem not_isSquare_prod_conjugates_in_galoisClosureC (P : Parameters k)
    {S : Finset (InfinitePlace k)} (hS : S.Nonempty) (z : galoisClosureC k) :
    (∏ ψ ∈ S, toGaloisClosureC k ψ.embedding (P.δ : k)) ≠ z ^ 2 := by
  intro h_sq
  have : Fact P.d.Prime := ⟨P.d_prime⟩
  let K₀ : IntermediateField ℚ ℂ := galoisClosureC k
  let dO (ψ : InfinitePlace k) : 𝓞 K₀ :=
    ⟨toGaloisClosureC k ψ.embedding (P.δ : k),
      P.δ.2.map (toGaloisClosureC k ψ.embedding).toRingHom.toIntAlgHom⟩
  have h_prod_K₀ : (∏ ψ : InfinitePlace k, toGaloisClosureC k ψ.embedding (P.δ : k)) = (P.d : K₀) := by
    apply Subtype.ext
    have h_norm_pos : 0 < Algebra.norm ℤ P.δ := algebra_norm_pos_of_totPos P.δ_totPos
    have h_P_int : (P.d : ℤ) = Algebra.norm ℤ P.δ := by
      rw [show P.d = (Ideal.span {P.δ}).absNorm from rfl, Ideal.absNorm_span_singleton,
        Int.natAbs_of_nonneg h_norm_pos.le]
    have h_P_rat : (P.d : ℚ) = Algebra.norm ℚ (P.δ : k) := by
      rw [← Algebra.coe_norm_int P.δ, ← h_P_int]; simp
    have h_emb := Algebra.norm_eq_prod_embeddings ℚ ℂ (P.δ : k)
    rw [← h_P_rat] at h_emb
    calc ((∏ ψ : InfinitePlace k, toGaloisClosureC k ψ.embedding (P.δ : k) : K₀) : ℂ)
      _ = K₀.val (∏ ψ : InfinitePlace k, toGaloisClosureC k ψ.embedding (P.δ : k)) := rfl
      _ = ∏ ψ : InfinitePlace k, ψ.embedding (P.δ : k) := by rw [map_prod K₀.val]; rfl
      _ = ∏ σ : k →ₐ[ℚ] ℂ, σ (P.δ : k) :=
          Fintype.prod_equiv (realPlaceEquivAlgHom (k := k)) _ _ fun _ ↦ rfl
      _ = (P.d : ℂ) := by simpa using h_emb.symm
  have h_prod_O : (∏ ψ : InfinitePlace k, dO ψ) = (P.d : 𝓞 K₀) := by
    apply Subtype.ext
    calc ((∏ ψ : InfinitePlace k, dO ψ : 𝓞 K₀) : K₀)
      _ = algebraMap (𝓞 K₀) K₀ (∏ ψ : InfinitePlace k, dO ψ) := rfl
      _ = ∏ ψ : InfinitePlace k, toGaloisClosureC k ψ.embedding (P.δ : k) :=
          map_prod (algebraMap (𝓞 K₀) K₀) _ _
      _ = (P.d : K₀) := h_prod_K₀
  obtain ⟨ψ₀, hψ₀⟩ := hS
  -- `dO ψ₀` is not a unit in `𝓞 K₀` since `Algebra.norm ℤ (dO ψ₀) = P.d ^ [K₀ : k] > 1`.
  have hd0_not_unit : ¬IsUnit (dO ψ₀) := by
    intro hu
    let incl : k →ₐ[ℚ] K₀ := toGaloisClosureC k ψ₀.embedding
    let : Algebra k K₀ := incl.toAlgebra
    have : IsScalarTower ℚ k K₀ := .of_algebraMap_eq' incl.comp_algebraMap.symm
    have h_norm_z : Algebra.norm ℚ (toGaloisClosureC k ψ₀.embedding (P.δ : k)) =
        (P.d : ℚ) ^ Module.finrank k K₀ := by
      have h_pos := algebra_norm_pos_of_totPos P.δ_totPos
      have h_P_int : (P.d : ℤ) = Algebra.norm ℤ P.δ := by
        rw [show P.d = (Ideal.span {P.δ}).absNorm from rfl, Ideal.absNorm_span_singleton,
          Int.natAbs_of_nonneg h_pos.le]
      have h_P_rat : Algebra.norm ℚ (P.δ : k) = (P.d : ℚ) := by
        rw [← Algebra.coe_norm_int P.δ, ← h_P_int]; simp
      have h1 : Algebra.norm ℚ (algebraMap k K₀ (P.δ : k)) =
          Algebra.norm ℚ (Algebra.norm k (algebraMap k K₀ (P.δ : k))) :=
        (Algebra.norm_norm (R := ℚ) (S := k) (A := K₀) (a := algebraMap k K₀ (P.δ : k))).symm
      rw [Algebra.norm_algebraMap, map_pow, h_P_rat] at h1
      exact h1
    have h_unit_norm : IsUnit (Algebra.norm ℤ (dO ψ₀)) := hu.map (Algebra.norm ℤ)
    have h_abs_one : (Algebra.norm ℤ (dO ψ₀)).natAbs = 1 :=
      Int.isUnit_iff_natAbs_eq.1 h_unit_norm
    have h_coe : ((Algebra.norm ℤ (dO ψ₀) : ℤ) : ℚ) = (P.d : ℚ) ^ Module.finrank k K₀ := by
      rw [Algebra.coe_norm_int (dO ψ₀)]; exact h_norm_z
    have h_int_eq : Algebra.norm ℤ (dO ψ₀) = (P.d : ℤ) ^ Module.finrank k K₀ := by
      exact_mod_cast h_coe
    have h_pow_one : P.d ^ Module.finrank k K₀ = 1 := by
      rw [← h_abs_one, h_int_eq, Int.natAbs_pow, Int.natAbs_natCast]
    have h_gt1 : 1 < P.d ^ Module.finrank k K₀ :=
      one_lt_pow₀ P.d_prime.one_lt Module.finrank_pos.ne'
    omega
  -- Choose a maximal (hence nonzero prime) ideal `w` of `𝓞 K₀` containing `dO ψ₀`.
  obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal (Ideal.span {dO ψ₀})
    (Ideal.span_singleton_ne_top hd0_not_unit)
  have hd0_mem : dO ψ₀ ∈ M := hM_le (Ideal.subset_span rfl)
  have hd_mem : (P.d : 𝓞 K₀) ∈ M := by
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem dO (Finset.mem_univ ψ₀)
    rw [← h_prod_O, hq]
    exact Ideal.mul_mem_right _ _ hd0_mem
  have hM_ne_bot : M ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Ideal.mem_bot] at hd_mem
    exact Nat.cast_ne_zero.2 P.d_prime.ne_zero hd_mem
  let w : FinPlace K₀ := ⟨M, hM_max.isPrime, hM_ne_bot⟩
  -- `z` is integral over `ℤ` because `z ^ 2` is an algebraic integer in `𝓞 K₀`.
  have hz_int : IsIntegral ℤ z := by
    have h_prod_coe : ((∏ ψ ∈ S, dO ψ : 𝓞 K₀) : K₀) =
        ∏ ψ ∈ S, toGaloisClosureC k ψ.embedding (P.δ : k) :=
      map_prod (algebraMap (𝓞 K₀) K₀) _ _
    have h_int_sq : IsIntegral ℤ (z ^ 2) := by
      rw [← h_sq, ← h_prod_coe]
      exact (∏ ψ ∈ S, dO ψ).2
    exact isIntegral_of_sq h_int_sq
  let zO : 𝓞 K₀ := ⟨z, hz_int⟩
  have h_prod_S : (∏ ψ ∈ S, dO ψ) = zO ^ 2 := by
    apply Subtype.ext
    change algebraMap (𝓞 K₀) K₀ (∏ ψ ∈ S, dO ψ) = algebraMap (𝓞 K₀) K₀ (zO ^ 2)
    rw [map_prod (algebraMap (𝓞 K₀) K₀), map_pow (algebraMap (𝓞 K₀) K₀)]
    exact h_sq
  have hzO_sq_mem : zO ^ 2 ∈ w.asIdeal := by
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem dO hψ₀
    rw [← h_prod_S, hq]
    exact Ideal.mul_mem_right _ _ hd0_mem
  have hzO_mem : zO ∈ w.asIdeal := w.isPrime.mem_of_pow_mem 2 hzO_sq_mem
  have h_prod_S_sq : (∏ ψ ∈ S, dO ψ) ∈ w.asIdeal ^ 2 := by
    rw [h_prod_S, sq, sq]
    exact Ideal.mul_mem_mul hzO_mem hzO_mem
  have hd_mem_sq : (P.d : 𝓞 K₀) ∈ w.asIdeal ^ 2 := by
    rw [← h_prod_O, ← Finset.prod_mul_prod_compl S dO]
    exact Ideal.mul_mem_right _ _ h_prod_S_sq
  exact natCast_notMem_sq_galoisClosureC P.d_not_dvd_discr w hd_mem hd_mem_sq

/-! ## §2. Full sign group `Gal(galoisClosureC P.F / galoisClosureC k) ≃ (InfinitePlace k → ℤˣ)` -/

/-- Canonical inclusion `galoisClosureC k ≤ galoisClosureC P.F`. -/
lemma galoisClosureC_k_le_F (P : Parameters k) :
    galoisClosureC k ≤ galoisClosureC P.F :=
  galoisClosureC_le_of_algHom (IsScalarTower.toAlgHom ℚ k P.F)

/-- Inclusion algebra map `galoisClosureC k →ₐ[ℚ] galoisClosureC P.F`. -/
def galoisInclK (P : Parameters k) : galoisClosureC k →ₐ[ℚ] galoisClosureC P.F :=
  IntermediateField.inclusion P.galoisClosureC_k_le_F

/-- Every element of `galoisClosureC k` is real (`im = 0`). -/
lemma galoisClosureC_k_im_eq_zero (x : galoisClosureC k) : (x : ℂ).im = 0 := by
  have h_conj : starRingEnd ℂ (x : ℂ) = (x : ℂ) :=
    RingHom.congr_fun
      (NumberField.ComplexEmbedding.isReal_iff.1
        (IsTotallyReal.complexEmbedding_isReal (galoisClosureC k).val.toRingHom)) x
  have him := congrArg Complex.im h_conj
  simp only [Complex.conj_im] at him
  linarith

lemma coe_toGaloisClosureC_real (ψ : InfinitePlace k) (x : k) :
    ((toGaloisClosureC k ψ.embedding x : galoisClosureC k) : ℂ) =
      ((ψ.embedding x).re : ℂ) :=
  Complex.ext rfl (by simpa using galoisClosureC_k_im_eq_zero (toGaloisClosureC k ψ.embedding x))

/-- The upper-half-plane square root `i √(ψ(P.δ))` lies in `galoisClosureC P.F`. -/
lemma rootNegDelta_mem_galoisClosureC (P : Parameters k) (ψ : InfinitePlace k) :
    Complex.I * (Real.sqrt (ψ.embedding (P.δ : k)).re : ℂ) ∈ galoisClosureC P.F := by
  -- Extend `ψ.embedding : k →ₐ[ℚ] ℂ` to `φ : P.F →ₐ[ℚ] ℂ`; then `φ(P.rF) = ± i √(ψ(δ))`.
  let : Algebra k ℂ := ψ.embedding.toRatAlgHom.toAlgebra
  have : IsScalarTower ℚ k ℂ := .of_algebraMap_eq' ψ.embedding.toRatAlgHom.comp_algebraMap.symm
  let φ : P.F →ₐ[k] ℂ := IsAlgClosed.lift
  have hφ_mem : φ P.rF ∈ galoisClosureC P.F := mem_galoisClosureC P.F φ.toRingHom P.rF
  have hφ_sq : (φ P.rF) ^ 2 = -((ψ.embedding (P.δ : k)).re : ℂ) := by
    rw [← map_pow, P.rF_sq, map_neg, φ.commutes]
    change -(ψ.embedding (P.δ : k)) = -((ψ.embedding (P.δ : k)).re : ℂ)
    exact congrArg Neg.neg (coe_toGaloisClosureC_real ψ (P.δ : k))
  have hr_sq : (Complex.I * (Real.sqrt (ψ.embedding (P.δ : k)).re : ℂ)) ^ 2 =
      -((ψ.embedding (P.δ : k)).re : ℂ) := by
    rw [mul_pow, Complex.I_sq, neg_one_mul]
    norm_cast
    rw [Real.sq_sqrt (P.δ_totPos ψ.embedding).le]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hr_sq.trans hφ_sq.symm) with h | h
  · exact h ▸ hφ_mem
  · exact h ▸ (galoisClosureC P.F).neg_mem hφ_mem

/-- The canonical upper-half-plane square root `r_ψ = i √(ψ(P.δ))` as an element of
`galoisClosureC P.F`. -/
def rootNegDelta (P : Parameters k) (ψ : InfinitePlace k) : galoisClosureC P.F :=
  ⟨Complex.I * (Real.sqrt (ψ.embedding (P.δ : k)).re : ℂ), P.rootNegDelta_mem_galoisClosureC ψ⟩

@[simp]
lemma coe_rootNegDelta (P : Parameters k) (ψ : InfinitePlace k) :
    (P.rootNegDelta ψ : ℂ) = Complex.I * (Real.sqrt (ψ.embedding (P.δ : k)).re : ℂ) := rfl

lemma rootNegDelta_im_pos (P : Parameters k) (ψ : InfinitePlace k) :
    0 < (P.rootNegDelta ψ : ℂ).im := by
  simp [Real.sqrt_pos.2 (P.δ_totPos ψ.embedding)]

lemma rootNegDelta_ne_zero (P : Parameters k) (ψ : InfinitePlace k) :
    P.rootNegDelta ψ ≠ 0 := fun h ↦ by
  have := P.rootNegDelta_im_pos ψ
  rw [h, ZeroMemClass.coe_zero, Complex.zero_im] at this
  exact lt_irrefl 0 this

lemma rootNegDelta_sq (P : Parameters k) (ψ : InfinitePlace k) :
    P.rootNegDelta ψ ^ 2 = -P.galoisInclK (toGaloisClosureC k ψ.embedding (P.δ : k)) := by
  apply Subtype.ext
  change (Complex.I * (Real.sqrt (ψ.embedding (P.δ : k)).re : ℂ)) ^ 2 = -(ψ.embedding (P.δ : k))
  rw [mul_pow, Complex.I_sq, neg_one_mul,
    show ψ.embedding (P.δ : k) = ((ψ.embedding (P.δ : k)).re : ℂ) from
      coe_toGaloisClosureC_real ψ (P.δ : k)]
  norm_cast
  rw [Real.sq_sqrt (P.δ_totPos ψ.embedding).le]

lemma isIntegral_rootNegDelta (P : Parameters k) (ψ : InfinitePlace k) :
    IsIntegral ℤ (P.rootNegDelta ψ) := by
  have hsq_int : IsIntegral ℤ (P.rootNegDelta ψ ^ 2) := by
    rw [P.rootNegDelta_sq]
    exact (P.δ.2.map (P.galoisInclK.comp (toGaloisClosureC k ψ.embedding)).toRingHom.toIntAlgHom).neg
  exact isIntegral_of_sq hsq_int

/-- `galoisClosureC P.F` is generated over `galoisClosureC k` by the square roots
`{P.rootNegDelta ψ | ψ : InfinitePlace k}`. -/
lemma galoisClosureC_F_eq_adjoin (P : Parameters k) :
    galoisClosureC P.F =
      IntermediateField.adjoin ℚ
        ((galoisClosureC k : Set ℂ) ∪ Set.range (fun ψ : InfinitePlace k ↦ (P.rootNegDelta ψ : ℂ))) := by
  let M : IntermediateField ℚ ℂ :=
    IntermediateField.adjoin ℚ
      ((galoisClosureC k : Set ℂ) ∪ Set.range (fun ψ : InfinitePlace k ↦ (P.rootNegDelta ψ : ℂ)))
  apply le_antisymm
  · let liftΩ : Ω →ₐ[ℚ] ℂ := IsAlgClosed.lift
    let EΩ : IntermediateField ℚ Ω := M.comap liftΩ
    have h_le : galoisClosureΩ P.F ≤ EΩ := by
      rw [galoisClosureΩ, normalClosure_def]
      refine iSup_le fun σ ↦ ?_
      rintro z ⟨⟨y, ⟨x, rfl⟩⟩, rfl⟩
      change liftΩ (σ ⟨Ω.fieldEmb P.F x, ⟨x, rfl⟩⟩) ∈ M
      let φ : P.F →+* ℂ := (liftΩ.comp (σ.comp (Ω.fieldEmb P.F).toRatAlgHom.rangeRestrict)).toRingHom
      let ψ : InfinitePlace k := InfinitePlace.mk (φ.comp (algebraMap k P.F))
      have hψ_emb : ψ.embedding = φ.comp (algebraMap k P.F) := by
        have h_real : ComplexEmbedding.IsReal (φ.comp (algebraMap k P.F)) :=
          IsTotallyReal.complexEmbedding_isReal _
        rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding ψ) with h | h
        · exact h
        · ext y
          have h1 : ψ.embedding y = starRingEnd ℂ (φ (algebraMap k P.F y)) := by
            simpa [ComplexEmbedding.conjugate] using congrArg (starRingEnd ℂ) (RingHom.congr_fun h y)
          have h2 : starRingEnd ℂ (φ (algebraMap k P.F y)) = φ (algebraMap k P.F y) :=
            RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 h_real) y
          exact h1.trans h2
      have h_k_mem (a : k) : φ (algebraMap k P.F a) ∈ M :=
        IntermediateField.subset_adjoin _ _ (Or.inl (mem_galoisClosureC k (φ.comp (algebraMap k P.F)) a))
      have h_rF_mem : φ P.rF ∈ M := by
        have hsq : (φ P.rF) ^ 2 = (P.rootNegDelta ψ : ℂ) ^ 2 := by
          rw [← map_pow, P.rF_sq, map_neg]
          change -(φ.comp (algebraMap k P.F) (P.δ : k)) = (P.rootNegDelta ψ : ℂ) ^ 2
          rw [← hψ_emb]
          have h1 := congrArg ((↑) : galoisClosureC P.F → ℂ) (P.rootNegDelta_sq ψ)
          exact h1.symm
        have hr_mem : (P.rootNegDelta ψ : ℂ) ∈ M :=
          IntermediateField.subset_adjoin _ _ (Or.inr ⟨ψ, rfl⟩)
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
        · exact h ▸ hr_mem
        · exact h ▸ M.neg_mem hr_mem
      -- Every `x : P.F` lies in `Algebra.adjoin k {P.rF} = ⊤`.
      have h_sub : (⊤ : Subalgebra k P.F) ≤
          ({ carrier := {u : P.F | φ u ∈ M}
             add_mem' := fun {u v} hu hv ↦ by change φ (u + v) ∈ M; rw [map_add]; exact M.add_mem hu hv
             zero_mem' := by change φ 0 ∈ M; rw [map_zero]; exact M.zero_mem
             mul_mem' := fun {u v} hu hv ↦ by change φ (u * v) ∈ M; rw [map_mul]; exact M.mul_mem hu hv
             one_mem' := by change φ 1 ∈ M; rw [map_one]; exact M.one_mem
             algebraMap_mem' := h_k_mem } : Subalgebra k P.F) := by
        rw [← P.adjoin_rF_eq_top, Algebra.adjoin_le_iff]
        rintro _ rfl
        exact h_rF_mem
      exact h_sub trivial
    rintro z ⟨y, rfl⟩
    exact h_le y.2
  · rw [IntermediateField.adjoin_le_iff]
    rintro z (hz | ⟨ψ, rfl⟩)
    · exact P.galoisClosureC_k_le_F hz
    · exact (P.rootNegDelta ψ).2

private lemma intermediateField_adjoin_eq_on {K L A : Type*} [Field K] [Field L] [Field A]
    [Algebra K L] [Algebra K A] {S : Set L}
    {f g : IntermediateField.adjoin K S →ₐ[K] A}
    (h : ∀ s (hs : s ∈ S), f ⟨s, IntermediateField.subset_adjoin K S hs⟩ =
      g ⟨s, IntermediateField.subset_adjoin K S hs⟩) :
    f = g := by
  ext ⟨x, hx⟩
  let eqF : IntermediateField K L :=
    { carrier := {y : L | ∃ hy : y ∈ IntermediateField.adjoin K S, f ⟨y, hy⟩ = g ⟨y, hy⟩}
      add_mem' := fun ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ ↦ ⟨(IntermediateField.adjoin K S).add_mem h₁ h₂, by
        change f (⟨_, h₁⟩ + ⟨_, h₂⟩) = g (⟨_, h₁⟩ + ⟨_, h₂⟩); rw [map_add, map_add, e₁, e₂]⟩
      zero_mem' := ⟨(IntermediateField.adjoin K S).zero_mem, by
        change f 0 = g 0; rw [map_zero, map_zero]⟩
      mul_mem' := fun ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ ↦ ⟨(IntermediateField.adjoin K S).mul_mem h₁ h₂, by
        change f (⟨_, h₁⟩ * ⟨_, h₂⟩) = g (⟨_, h₁⟩ * ⟨_, h₂⟩); rw [map_mul, map_mul, e₁, e₂]⟩
      one_mem' := ⟨(IntermediateField.adjoin K S).one_mem, by
        change f 1 = g 1; rw [map_one, map_one]⟩
      algebraMap_mem' := fun c ↦ ⟨(IntermediateField.adjoin K S).algebraMap_mem c,
        (f.commutes c).trans (g.commutes c).symm⟩
      inv_mem' := fun {_} ⟨h₁, e₁⟩ ↦ ⟨(IntermediateField.adjoin K S).inv_mem h₁, by
        change f (⟨_, h₁⟩⁻¹) = g (⟨_, h₁⟩⁻¹); rw [map_inv₀, map_inv₀, e₁]⟩ }
  have hle : IntermediateField.adjoin K S ≤ eqF :=
    IntermediateField.adjoin_le_iff.2 fun s hs ↦ ⟨IntermediateField.subset_adjoin K S hs, h s hs⟩
  exact (hle hx).2

private lemma quad_adjoin_span_and_ext {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {S : Set L} {r : L} {d : K}
    (hr_not : r ∉ IntermediateField.adjoin K S) (hr_sq : r ^ 2 = algebraMap K L d) :
    let E := IntermediateField.adjoin K S
    let E' := IntermediateField.adjoin K (insert r S)
    have hle : E ≤ E' := IntermediateField.adjoin.mono K _ _ (Set.subset_insert r S)
    have hr' : r ∈ E' := IntermediateField.subset_adjoin K _ (Set.mem_insert r S)
    (∀ x ∈ E', ∃ u v : E, x = (u : L) + (v : L) * r) ∧
    (∀ (σ₀ : E ≃ₐ[K] E) (η : ℤˣ), ∃ σ : E' ≃ₐ[K] E',
      (∀ u : E, (σ ⟨u.1, hle u.2⟩ : L) = (σ₀ u : L)) ∧
      (σ ⟨r, hr'⟩ : L) = (η : ℤ) • r) := by
  intro E E' hle hr'
  let dE : E := algebraMap K E d
  have hdE : (dE : L) = r ^ 2 := hr_sq.symm
  have h_span : ∀ x ∈ E', ∃ u v : E, x = (u : L) + (v : L) * r := by
    let Q : IntermediateField K L :=
      { carrier := {x : L | ∃ u v : E, x = (u : L) + (v : L) * r}
        add_mem' := by rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩; exact ⟨u₁ + u₂, v₁ + v₂, by push_cast; ring⟩
        zero_mem' := ⟨0, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
          refine ⟨u₁ * u₂ + v₁ * v₂ * dE, u₁ * v₂ + v₁ * u₂, ?_⟩
          push_cast; rw [hdE]; ring
        one_mem' := ⟨1, 0, by simp⟩
        algebraMap_mem' := fun c ↦ ⟨algebraMap K E c, 0, by simp⟩
        inv_mem' := by
          rintro x ⟨u, v, rfl⟩
          by_cases hx0 : (u : L) + (v : L) * r = 0
          · rw [hx0, inv_zero]; exact ⟨0, 0, by simp⟩
          · have h_conj_ne : (u : L) - (v : L) * r ≠ 0 := by
              intro h0
              by_cases hv : v = 0
              · rw [hv, ZeroMemClass.coe_zero, zero_mul, sub_zero] at h0; exact hx0 (by simp [h0, hv])
              · apply hr_not
                have hv_ne : (v : L) ≠ 0 := fun h ↦ hv (Subtype.ext h)
                have h_eq : r = ((u / v : E) : L) := by
                  push_cast; exact eq_div_of_mul_eq hv_ne (by linear_combination -h0)
                exact h_eq ▸ (u / v).2
            let den : E := u ^ 2 - v ^ 2 * dE
            have hden_coe : (den : L) = ((u : L) + (v : L) * r) * ((u : L) - (v : L) * r) := by
              simp only [den]; push_cast; rw [hdE]; ring
            have hden_ne : (den : L) ≠ 0 := hden_coe ▸ mul_ne_zero hx0 h_conj_ne
            refine ⟨u / den, -(v / den), ?_⟩
            push_cast; field_simp [hx0, hden_ne]; linear_combination hden_coe }
    have hsub : E' ≤ Q := IntermediateField.adjoin_le_iff.2 fun x hx ↦ by
      rcases Set.mem_insert_iff.1 hx with rfl | hxS
      · exact ⟨0, 1, by simp⟩
      · exact ⟨⟨x, IntermediateField.subset_adjoin K S hxS⟩, 0, by simp⟩
    exact fun x hx ↦ hsub hx
  have h_uniq {u₁ v₁ u₂ v₂ : E}
      (heq : (u₁ : L) + (v₁ : L) * r = (u₂ : L) + (v₂ : L) * r) : u₁ = u₂ ∧ v₁ = v₂ := by
    have hv : v₁ = v₂ := by
      by_contra hne
      apply hr_not
      have hsub_ne : ((v₁ - v₂ : E) : L) ≠ 0 := fun h ↦ hne (sub_eq_zero.1 (Subtype.ext h))
      have h_eq : r = (((u₂ - u₁) / (v₁ - v₂) : E) : L) := by
        push_cast; exact eq_div_of_mul_eq hsub_ne (by linear_combination heq)
      exact h_eq ▸ ((u₂ - u₁) / (v₁ - v₂)).2
    subst hv
    exact ⟨Subtype.ext (by linear_combination heq), rfl⟩
  refine ⟨h_span, fun σ₀ η ↦ ?_⟩
  let uOf (x : E') : E := (h_span x.1 x.2).choose
  let vOf (x : E') : E := (h_span x.1 x.2).choose_spec.choose
  have huv (x : E') : (x : L) = (uOf x : L) + (vOf x : L) * r :=
    (h_span x.1 x.2).choose_spec.choose_spec
  let σ₀L : E →+* L := E.val.toRingHom.comp σ₀.toRingHom
  let f_fun (x : E') : E' :=
    ⟨σ₀L (uOf x) + (η : ℤ) • σ₀L (vOf x) * r,
      E'.add_mem (hle (σ₀ (uOf x)).2)
        (E'.mul_mem (by rw [zsmul_eq_mul]; exact E'.mul_mem (intCast_mem _ _) (hle (σ₀ (vOf x)).2)) hr')⟩
  have h_f_eq {x : E'} {u v : E} (h : (x : L) = (u : L) + (v : L) * r) :
      (f_fun x : L) = σ₀L u + (η : ℤ) • σ₀L v * r := by
    obtain ⟨hu, hv⟩ := h_uniq ((huv x).symm.trans h)
    change σ₀L (uOf x) + (η : ℤ) • σ₀L (vOf x) * r = _
    rw [hu, hv]
  have hε_sq : ((η : ℤ) : L) ^ 2 = 1 := by
    rcases Int.units_eq_one_or η with h1 | h1 <;> simp [h1]
  have hσ₀_d : σ₀L dE = r ^ 2 := (congrArg ((↑) : E → L) (σ₀.commutes d)).trans hdE
  let fHom : E' →ₐ[K] E' :=
    { toFun := f_fun
      map_one' := Subtype.ext <| by rw [h_f_eq (u := 1) (v := 0) (by simp), map_one, map_zero]; simp
      map_zero' := Subtype.ext <| by rw [h_f_eq (u := 0) (v := 0) (by simp), map_zero]; simp
      map_add' := fun x y ↦ Subtype.ext <| by
        have hxy : ((x + y : E') : L) = ((uOf x + uOf y : E) : L) + ((vOf x + vOf y : E) : L) * r := by
          change (x : L) + (y : L) = _; rw [huv x, huv y]; push_cast; ring
        rw [h_f_eq hxy]; change _ = (f_fun x : L) + (f_fun y : L)
        rw [h_f_eq (huv x), h_f_eq (huv y), map_add, map_add]; simp only [zsmul_eq_mul]; ring
      map_mul' := fun x y ↦ Subtype.ext <| by
        have hxy : ((x * y : E') : L) =
            ((uOf x * uOf y + vOf x * vOf y * dE : E) : L) +
              ((uOf x * vOf y + vOf x * uOf y : E) : L) * r := by
          change (x : L) * (y : L) = _; rw [huv x, huv y]; push_cast; rw [hdE]; ring
        rw [h_f_eq hxy]; change _ = (f_fun x : L) * (f_fun y : L)
        rw [h_f_eq (huv x), h_f_eq (huv y), map_add, map_add, map_mul, map_mul, map_mul, map_mul,
          map_mul, hσ₀_d]
        simp only [zsmul_eq_mul]
        linear_combination -(σ₀L (vOf x) * σ₀L (vOf y) * r ^ 2) * hε_sq
      commutes' := fun c ↦ Subtype.ext <| by
        rw [h_f_eq (u := algebraMap K E c) (v := 0) (by simp), map_zero, smul_zero, zero_mul, add_zero]
        exact congrArg ((↑) : E → L) (σ₀.commutes c) }
  refine ⟨AlgEquiv.ofBijective fHom
      ⟨fHom.injective, LinearMap.surjective_of_injective (f := fHom.toLinearMap) fHom.injective⟩,
    fun u ↦ ?_, ?_⟩
  · change (f_fun ⟨u.1, hle u.2⟩ : L) = σ₀L u
    rw [h_f_eq (u := u) (v := 0) (by simp), map_zero, smul_zero, zero_mul, add_zero]
  · change (f_fun ⟨r, hr'⟩ : L) = (η : ℤ) • r
    rw [h_f_eq (u := 0) (v := 1) (by simp), map_zero, map_one]; simp

/-- **Full sign group theorem (`Gal(L / K₀) ≃ (InfinitePlace k → ℤˣ)`):**
for every totally real `k`, every `P : Parameters k`, and every sign vector
`ε : InfinitePlace k → ℤˣ`, there exists a unique `τ : Gal(galoisClosureC P.F / ℚ)` fixing
`galoisClosureC k` pointwise and sending `P.rootNegDelta ψ ↦ ε ψ • P.rootNegDelta ψ` for every
`ψ : InfinitePlace k`. -/
private lemma existsUnique_signFlip_aut_aux {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [CharZero L] [Fintype ι] [DecidableEq ι]
    (r : ι → L) (d : ι → K)
    (hr_sq : ∀ i, r i ^ 2 = algebraMap K L (d i))
    (hr_ne : ∀ i, r i ≠ 0)
    (h_no_sq : ∀ S : Finset ι, S.Nonempty → ∀ c : K, c ^ 2 ≠ ∏ i ∈ S, d i)
    (h_top : IntermediateField.adjoin K (Set.range r) = ⊤)
    (ε : ι → ℤˣ) :
    ∃! τ : L ≃ₐ[K] L, ∀ i, τ (r i) = (ε i : ℤ) • r i := by
  let M (T : Finset ι) : IntermediateField K L :=
    IntermediateField.adjoin K ((T : Set ι).image r)
  have h_mem_M {T : Finset ι} {i : ι} (hi : i ∈ T) : r i ∈ M T :=
    IntermediateField.subset_adjoin K _ ⟨i, hi, rfl⟩
  have h_sq_M {T : Finset ι} (σ : M T ≃ₐ[K] M T) {i : ι} (hi : r i ∈ M T) :
      (σ ⟨r i, hi⟩ : L) = r i ∨ (σ ⟨r i, hi⟩ : L) = -r i := by
    apply sq_eq_sq_iff_eq_or_eq_neg.1
    have h1 : (⟨r i, hi⟩ : M T) ^ 2 = algebraMap K (M T) (d i) :=
      Subtype.ext (hr_sq i)
    rw [← Subalgebra.coe_pow, ← map_pow σ, h1, σ.commutes]
    exact (hr_sq i).symm
  have h_ind (T : Finset ι) :
      (∀ η : ι → ℤˣ, ∃ σ : M T ≃ₐ[K] M T,
        ∀ i (hi : i ∈ T), (σ ⟨r i, h_mem_M hi⟩ : L) = (η i : ℤ) • r i) ∧
      (∀ x : M T, (∀ σ : M T ≃ₐ[K] M T, σ x = x) → ∃ c : K, (x : L) = algebraMap K L c) := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨fun _ ↦ ⟨AlgEquiv.refl, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩, fun x _ ↦ ?_⟩
      have hbot : M ∅ = ⊥ := by simp [M]
      have hx : (x : L) ∈ (⊥ : IntermediateField K L) := hbot ▸ x.2
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hx
      exact ⟨c, hc.symm⟩
    | @insert a T ha ih =>
      obtain ⟨ih_aut, ih_fix⟩ := ih
      have hr_notMem : r a ∉ M T := by
        intro hmem
        let ra : M T := ⟨r a, hmem⟩
        let singleFlip (i : ι) : ι → ℤˣ := Function.update 1 i (-1)
        let σ_s (i : ι) : M T ≃ₐ[K] M T := (ih_aut (singleFlip i)).choose
        have hσ_s (i j : ι) (hj : j ∈ T) :
            (σ_s i ⟨r j, h_mem_M hj⟩ : L) = (singleFlip i j : ℤ) • r j :=
          (ih_aut (singleFlip i)).choose_spec j hj
        let S : Finset ι := T.filter fun i ↦ (σ_s i ra : L) = -r a
        let wM : M T := ra * ∏ i ∈ S.attach, ⟨r i.1, h_mem_M (Finset.mem_filter.1 i.2).1⟩
        have h_each_fix (i : ι) (hi : i ∈ T) : σ_s i wM = wM := by
          apply Subtype.ext
          let fi : M T →+* L := (M T).val.toRingHom.comp (σ_s i).toRingHom
          have h_prod : fi (∏ j ∈ S.attach, (⟨r j.1, h_mem_M (Finset.mem_filter.1 j.2).1⟩ : M T)) =
              (if i ∈ S then (-1 : ℤ) else 1) • (∏ j ∈ S.attach, r j.1) := by
            rw [map_prod fi]
            have h_term (j : {x // x ∈ S}) :
                fi ⟨r j.1, h_mem_M (Finset.mem_filter.1 j.2).1⟩ =
                  (if j.1 = i then (-1 : ℤ) else 1) • r j.1 := by
              change (σ_s i ⟨r j.1, _⟩ : L) = _
              rw [hσ_s i j.1 (Finset.mem_filter.1 j.2).1]
              by_cases h : j.1 = i <;> simp [singleFlip, h]
            simp_rw [h_term, zsmul_eq_mul, Finset.prod_mul_distrib]
            congr 1
            by_cases hiS : i ∈ S
            · rw [ite_eq_left hiS, Finset.prod_eq_single ⟨i, hiS⟩
                (fun j _ hne ↦ by have hne' : j.1 ≠ i := fun h ↦ hne (Subtype.ext h); simp [hne'])
                (fun h ↦ absurd (Finset.mem_attach S ⟨i, hiS⟩) h)]; simp
            · rw [ite_eq_right hiS, Finset.prod_eq_one fun j _ ↦ by
                have hne' : j.1 ≠ i := fun h ↦ hiS (h ▸ j.2); simp [hne']]; simp
          have h_ra : fi ra = (if i ∈ S then (-1 : ℤ) else 1) • r a := by
            change (σ_s i ra : L) = _
            by_cases hiS : i ∈ S
            · rw [ite_eq_left hiS, neg_one_zsmul]; exact (Finset.mem_filter.1 hiS).2
            · rw [ite_eq_right hiS, one_zsmul]
              exact (h_sq_M (σ_s i) hmem).resolve_right fun h ↦ hiS (Finset.mem_filter.2 ⟨hi, h⟩)
          change fi wM = (M T).val.toRingHom wM
          simp only [wM, map_mul fi, map_mul (M T).val.toRingHom, h_ra, h_prod,
            map_prod (M T).val.toRingHom]
          by_cases hiS : i ∈ S <;> simp [hiS, ra]
        have hσ_fix_wM (σ : M T ≃ₐ[K] M T) : σ wM = wM := by
          let F_neg : Finset ι :=
            T.filter fun i ↦ ∃ hi : i ∈ T, (σ ⟨r i, h_mem_M hi⟩ : L) = -r i
          have h_exists_prod (U : Finset ι) (hU : U ⊆ T) :
              ∃ τ₀ : M T ≃ₐ[K] M T, τ₀ wM = wM ∧
                ∀ j (hj : j ∈ T), (τ₀ ⟨r j, h_mem_M hj⟩ : L) =
                  (if j ∈ U then (-1 : ℤ) else 1) • r j := by
            induction U using Finset.induction_on with
            | empty => exact ⟨AlgEquiv.refl, rfl, fun _ _ ↦ by simp⟩
            | @insert u U hu ihU =>
              obtain ⟨τ₁, hτ₁_w, hτ₁_gen⟩ := ihU ((Finset.subset_insert u U).trans hU)
              have huT : u ∈ T := hU (Finset.mem_insert_self u U)
              refine ⟨(σ_s u).trans τ₁, by simp [h_each_fix u huT, hτ₁_w], fun j hj ↦ ?_⟩
              let gτ₁ : M T →+* L := (M T).val.toRingHom.comp τ₁.toRingHom
              change gτ₁ (σ_s u ⟨r j, h_mem_M hj⟩) = _
              by_cases hju : j = u
              · subst hju
                have hsu : σ_s j ⟨r j, h_mem_M hj⟩ = -⟨r j, h_mem_M hj⟩ :=
                  Subtype.ext (by rw [hσ_s j j hj]; simp [singleFlip])
                rw [hsu, map_neg gτ₁]; change -(τ₁ ⟨r j, h_mem_M hj⟩ : L) = _
                rw [hτ₁_gen j hj]; simp [hu]
              · have hsu : σ_s u ⟨r j, h_mem_M hj⟩ = ⟨r j, h_mem_M hj⟩ :=
                  Subtype.ext (by rw [hσ_s u j hj]; simp [singleFlip, Function.update_of_ne hju])
                rw [hsu]; change (τ₁ ⟨r j, h_mem_M hj⟩ : L) = _
                rw [hτ₁_gen j hj]; simp [hju]
          obtain ⟨τ₀, hτ₀_w, hτ₀_gen⟩ := h_exists_prod F_neg (Finset.filter_subset _ T)
          have hσ_eq : (M T).val.comp σ.toAlgHom = (M T).val.comp τ₀.toAlgHom := by
            refine intermediateField_adjoin_eq_on ?_
            rintro _ ⟨j, hj, rfl⟩
            change (σ ⟨r j, h_mem_M hj⟩ : L) = (τ₀ ⟨r j, h_mem_M hj⟩ : L)
            rw [hτ₀_gen j hj]
            by_cases hneg : (σ ⟨r j, h_mem_M hj⟩ : L) = -r j
            · rw [ite_eq_left (Finset.mem_filter.2 ⟨hj, hj, hneg⟩), neg_one_zsmul, hneg]
            · rw [ite_eq_right (fun h ↦ hneg (Finset.mem_filter.1 h).2.2), one_zsmul]
              exact (h_sq_M σ (h_mem_M hj)).resolve_right hneg
          exact (Subtype.ext (AlgHom.congr_fun hσ_eq wM)).trans hτ₀_w
        obtain ⟨c₀, hc₀⟩ := ih_fix wM hσ_fix_wM
        have haS : a ∉ S := fun h ↦ ha (Finset.mem_filter.1 h).1
        apply h_no_sq (insert a S) (Finset.insert_nonempty a S) c₀
        apply (algebraMap K L).injective
        have hwM_val : (wM : L) = r a * ∏ i ∈ S.attach, r i.1 := by
          change (M T).val (ra * ∏ i ∈ S.attach, (⟨r i.1, _⟩ : M T)) = _
          rw [map_mul, map_prod (M T).val]; rfl
        rw [map_pow, ← hc₀, hwM_val, mul_pow, ← Finset.prod_pow, hr_sq]
        simp_rw [hr_sq]
        rw [Finset.prod_attach S (fun i ↦ algebraMap K L (d i)),
          map_prod, Finset.prod_insert haS]
      have h_ins_eq : ((insert a T : Finset ι) : Set ι).image r = insert (r a) ((T : Set ι).image r) := by
        simp [Finset.coe_insert, Set.image_insert_eq]
      have hM_eq : M (insert a T) = IntermediateField.adjoin K (insert (r a) ((T : Set ι).image r)) := by
        simp only [M, h_ins_eq]
      let eIns : M (insert a T) ≃ₐ[K]
          IntermediateField.adjoin K (insert (r a) ((T : Set ι).image r)) :=
        IntermediateField.equivOfEq hM_eq
      have h_quad := quad_adjoin_span_and_ext (K := K) (L := L)
        (S := (T : Set ι).image r) (r := r a) (d := d a) hr_notMem (hr_sq a)
      have hM_le : M T ≤ M (insert a T) :=
        IntermediateField.adjoin.mono K _ _
          (Set.image_mono (Finset.coe_subset.2 (Finset.subset_insert a T)))
      have h_ext_from (σ₀ : M T ≃ₐ[K] M T) (ηa : ℤˣ) :
          ∃ σ : M (insert a T) ≃ₐ[K] M (insert a T),
            (∀ u : M T, (σ ⟨u.1, hM_le u.2⟩ : L) = (σ₀ u : L)) ∧
            (σ ⟨r a, h_mem_M (Finset.mem_insert_self a T)⟩ : L) = (ηa : ℤ) • r a := by
        obtain ⟨σ', hσ'_MT, hσ'_a⟩ := h_quad.2 σ₀ ηa
        exact ⟨eIns.trans (σ'.trans eIns.symm), fun u ↦ hσ'_MT u, hσ'_a⟩
      have h_ext (η : ι → ℤˣ) : ∃ σ : M (insert a T) ≃ₐ[K] M (insert a T),
          ∀ i (hi : i ∈ insert a T), (σ ⟨r i, h_mem_M hi⟩ : L) = (η i : ℤ) • r i := by
        obtain ⟨σ₀, hσ₀⟩ := ih_aut η
        obtain ⟨σ, hσ_MT, hσ_a⟩ := h_ext_from σ₀ (η a)
        refine ⟨σ, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hiT
        · exact hσ_a
        · exact (hσ_MT ⟨r i, h_mem_M hiT⟩).trans (hσ₀ i hiT)
      refine ⟨h_ext, fun x hx ↦ ?_⟩
      obtain ⟨u, v, huv⟩ := h_quad.1 x.1 (hM_eq ▸ x.2)
      obtain ⟨σ_a, hσ_a_MT, hσ_a_ra⟩ := h_ext_from AlgEquiv.refl (-1)
      have h_x_eq : x = ⟨u.1, hM_le u.2⟩ +
          ⟨v.1, hM_le v.2⟩ * ⟨r a, h_mem_M (Finset.mem_insert_self a T)⟩ := Subtype.ext huv
      let σ_aL : M (insert a T) →+* L := (M (insert a T)).val.toRingHom.comp σ_a.toRingHom
      have h_act : σ_aL x = (x : L) := congrArg ((↑) : M (insert a T) → L) (hx σ_a)
      have h_act' : (u : L) + (v : L) * (-r a) = (u : L) + (v : L) * r a := by
        rw [← huv, ← h_act, h_x_eq, map_add σ_aL, map_mul σ_aL]
        change _ = (σ_a ⟨u.1, hM_le u.2⟩ : L) + (σ_a ⟨v.1, hM_le v.2⟩ : L) *
            (σ_a ⟨r a, h_mem_M (Finset.mem_insert_self a T)⟩ : L)
        rw [hσ_a_MT u, hσ_a_MT v, hσ_a_ra]; simp
      have hv0 : (v : L) = 0 := by
        have h2v : (2 : L) * (v : L) * r a = 0 := by linear_combination -h_act'
        exact (mul_eq_zero.1 ((mul_eq_zero.1 h2v).resolve_right (hr_ne a))).resolve_left two_ne_zero
      rw [hv0, zero_mul, add_zero] at huv
      rw [huv]
      refine ih_fix u fun σ₀ ↦ ?_
      obtain ⟨σ₁, hσ₁_MT, -⟩ := h_ext_from σ₀ 1
      apply Subtype.ext
      have hx_u : x = ⟨u.1, hM_le u.2⟩ := Subtype.ext huv
      have h1 : (σ₁ x : L) = (x : L) := congrArg ((↑) : M (insert a T) → L) (hx σ₁)
      rw [hx_u, hσ₁_MT u] at h1
      exact h1
  have hM_top : M Finset.univ = ⊤ := by
    simpa [M, Set.image_univ] using h_top
  let eTop : M Finset.univ ≃ₐ[K] L :=
    IntermediateField.equivOfEq hM_top |>.trans IntermediateField.topEquiv
  obtain ⟨σ_univ, hσ_univ⟩ := (h_ind Finset.univ).1 ε
  let τ : L ≃ₐ[K] L := eTop.symm.trans (σ_univ.trans eTop)
  refine ⟨τ, fun i ↦ hσ_univ i (Finset.mem_univ i), fun τ' hτ' ↦ ?_⟩
  have h_eq_alg : (M Finset.univ).val.comp (eTop.trans (τ'.trans eTop.symm)).toAlgHom =
      (M Finset.univ).val.comp σ_univ.toAlgHom := by
    refine intermediateField_adjoin_eq_on ?_
    rintro _ ⟨i, hi, rfl⟩
    change τ' (r i) = (σ_univ ⟨r i, h_mem_M hi⟩ : L)
    rw [hτ' i, hσ_univ i hi]
  ext x
  exact AlgHom.congr_fun h_eq_alg (eTop.symm x)

/-- **Full sign group theorem (`Gal(L / K₀) ≃ (InfinitePlace k → ℤˣ)`):**
for every totally real `k`, every `P : Parameters k`, and every sign vector
`ε : InfinitePlace k → ℤˣ`, there exists a unique `τ : Gal(galoisClosureC P.F / ℚ)` fixing
`galoisClosureC k` pointwise and sending `P.rootNegDelta ψ ↦ ε ψ • P.rootNegDelta ψ` for every
`ψ : InfinitePlace k`. -/
theorem existsUnique_signFlip_aut (P : Parameters k) (ε : InfinitePlace k → ℤˣ) :
    ∃! τ : Gal(galoisClosureC P.F / ℚ),
      (∀ x : galoisClosureC k, τ (P.galoisInclK x) = P.galoisInclK x) ∧
      (∀ ψ : InfinitePlace k, τ (P.rootNegDelta ψ) = (ε ψ : ℤ) • P.rootNegDelta ψ) := by
  let K₀ := galoisClosureC k
  let L := galoisClosureC P.F
  let : Algebra K₀ L := P.galoisInclK.toAlgebra
  have : IsScalarTower ℚ K₀ L := .of_algebraMap_eq' P.galoisInclK.comp_algebraMap.symm
  have h_no_sq (S : Finset (InfinitePlace k)) (hS : S.Nonempty) (c₀ : K₀) :
      c₀ ^ 2 ≠ ∏ ψ ∈ S, (-toGaloisClosureC k ψ.embedding (P.δ : k)) := by
    intro hsq
    rw [Finset.prod_neg] at hsq
    rcases Nat.even_or_odd S.card with heven | hodd
    · rw [heven.neg_one_pow, one_mul] at hsq
      exact P.not_isSquare_prod_conjugates_in_galoisClosureC hS c₀ hsq.symm
    · rw [hodd.neg_one_pow, neg_one_mul] at hsq
      have hre := congrArg (fun x : K₀ ↦ (x : ℂ).re) hsq
      have hc₀_re_sq : ((c₀ ^ 2 : K₀) : ℂ).re = ((c₀ : ℂ).re) ^ 2 := by
        have him := galoisClosureC_k_im_eq_zero c₀
        change ((c₀ : ℂ) ^ 2).re = _
        rw [sq, Complex.mul_re, him, mul_zero, sub_zero, sq]
      have hprod_pos : 0 < ((∏ ψ ∈ S, toGaloisClosureC k ψ.embedding (P.δ : k) : K₀) : ℂ).re := by
        have h_coe : ((∏ ψ ∈ S, toGaloisClosureC k ψ.embedding (P.δ : k) : K₀) : ℂ) =
            ((∏ ψ ∈ S, (ψ.embedding (P.δ : k)).re : ℝ) : ℂ) := by
          rw [show ((∏ ψ ∈ S, toGaloisClosureC k ψ.embedding (P.δ : k) : K₀) : ℂ) =
              K₀.val (∏ ψ ∈ S, toGaloisClosureC k ψ.embedding (P.δ : k)) from rfl,
            map_prod K₀.val, Complex.ofReal_prod]
          exact Finset.prod_congr rfl fun ψ _ ↦ coe_toGaloisClosureC_real ψ (P.δ : k)
        rw [h_coe, Complex.ofReal_re]
        exact Finset.prod_pos fun ψ _ ↦ P.δ_totPos ψ.embedding
      rw [hc₀_re_sq] at hre
      have hneg : ((-(∏ ψ ∈ S, toGaloisClosureC k ψ.embedding (P.δ : k) : K₀) : K₀) : ℂ).re =
          -((∏ ψ ∈ S, toGaloisClosureC k ψ.embedding (P.δ : k) : K₀) : ℂ).re := rfl
      rw [hneg] at hre
      nlinarith [sq_nonneg (c₀ : ℂ).re]
  have h_top : IntermediateField.adjoin K₀ (Set.range P.rootNegDelta) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hxC : (x : ℂ) ∈ IntermediateField.adjoin ℚ
        ((K₀ : Set ℂ) ∪ Set.range (fun ψ : InfinitePlace k ↦ (P.rootNegDelta ψ : ℂ))) :=
      P.galoisClosureC_F_eq_adjoin ▸ x.2
    let M_C : IntermediateField ℚ ℂ :=
      IntermediateField.map (L.val.comp (IntermediateField.adjoin K₀ (Set.range P.rootNegDelta)).val.toRatAlgHom) ⊤
    have h_sub : IntermediateField.adjoin ℚ
        ((K₀ : Set ℂ) ∪ Set.range (fun ψ : InfinitePlace k ↦ (P.rootNegDelta ψ : ℂ))) ≤ M_C := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (hz | ⟨ψ, rfl⟩)
      · exact ⟨algebraMap K₀ _ ⟨z, hz⟩, trivial, rfl⟩
      · exact ⟨⟨P.rootNegDelta ψ, IntermediateField.subset_adjoin K₀ _ ⟨ψ, rfl⟩⟩, trivial, rfl⟩
    obtain ⟨y, -, hyx⟩ := h_sub hxC
    exact Subtype.ext hyx ▸ y.2
  obtain ⟨τ_K₀, hτ_K₀, hτ_uniq⟩ := existsUnique_signFlip_aut_aux (K := K₀) (L := L)
    P.rootNegDelta (fun ψ ↦ -toGaloisClosureC k ψ.embedding (P.δ : k))
    (fun ψ ↦ by change P.rootNegDelta ψ ^ 2 = P.galoisInclK _; rw [P.rootNegDelta_sq, map_neg])
    P.rootNegDelta_ne_zero h_no_sq h_top ε
  refine ⟨τ_K₀.restrictScalars ℚ, ⟨fun x ↦ τ_K₀.commutes x, hτ_K₀⟩, fun τ' ⟨hτ'_K, hτ'_r⟩ ↦ ?_⟩
  let τ'_K₀ : L ≃ₐ[K₀] L := { τ' with commutes' := hτ'_K }
  exact AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun (hτ_uniq τ'_K₀ hτ'_r) x

/-- The unique sign-flip automorphism `τ_ε ∈ Gal(galoisClosureC P.F / ℚ)` fixing
`galoisClosureC k` pointwise and sending `P.rootNegDelta ψ ↦ ε ψ • P.rootNegDelta ψ`. -/
def signFlipAut (P : Parameters k) (ε : InfinitePlace k → ℤˣ) : Gal(galoisClosureC P.F / ℚ) :=
  (P.existsUnique_signFlip_aut ε).choose

lemma signFlipAut_galoisInclK (P : Parameters k) (ε : InfinitePlace k → ℤˣ)
    (x : galoisClosureC k) :
    P.signFlipAut ε (P.galoisInclK x) = P.galoisInclK x :=
  (P.existsUnique_signFlip_aut ε).choose_spec.1.1 x

lemma signFlipAut_rootNegDelta (P : Parameters k) (ε : InfinitePlace k → ℤˣ)
    (ψ : InfinitePlace k) :
    P.signFlipAut ε (P.rootNegDelta ψ) = (ε ψ : ℤ) • P.rootNegDelta ψ :=
  (P.existsUnique_signFlip_aut ε).choose_spec.1.2 ψ

lemma signFlipAut_sq (P : Parameters k) (ε : InfinitePlace k → ℤˣ) :
    P.signFlipAut ε * P.signFlipAut ε = 1 := by
  have h1 := (P.existsUnique_signFlip_aut 1).choose_spec.2
  have h_one : (1 : Gal(galoisClosureC P.F / ℚ)) = P.signFlipAut 1 :=
    h1 1 ⟨fun _ ↦ rfl, fun _ ↦ by simp⟩
  rw [h_one]
  refine h1 (P.signFlipAut ε * P.signFlipAut ε) ⟨fun x ↦ ?_, fun ψ ↦ ?_⟩
  · change P.signFlipAut ε (P.signFlipAut ε (P.galoisInclK x)) = P.galoisInclK x
    rw [P.signFlipAut_galoisInclK, P.signFlipAut_galoisInclK]
  · change P.signFlipAut ε (P.signFlipAut ε (P.rootNegDelta ψ)) = _
    rw [P.signFlipAut_rootNegDelta, map_zsmul, P.signFlipAut_rootNegDelta, smul_smul]
    rcases Int.units_eq_one_or (ε ψ) with h | h <;> simp [h]

/-- Complex conjugation on `galoisClosureC P.F`, realized as the all-minus sign flip. -/
def complexConjGal (P : Parameters k) : Gal(galoisClosureC P.F / ℚ) :=
  P.signFlipAut (fun _ ↦ -1)

lemma coe_complexConjGal (P : Parameters k) (x : galoisClosureC P.F) :
    (P.complexConjGal x : ℂ) = star (x : ℂ) := by
  let L := galoisClosureC P.F
  let S : Set ℂ := (galoisClosureC k : Set ℂ) ∪ Set.range (fun ψ : InfinitePlace k ↦ (P.rootNegDelta ψ : ℂ))
  let eL : IntermediateField.adjoin ℚ S ≃ₐ[ℚ] L := IntermediateField.equivOfEq P.galoisClosureC_F_eq_adjoin.symm
  let f : IntermediateField.adjoin ℚ S →ₐ[ℚ] ℂ := (L.val.comp P.complexConjGal.toAlgHom).comp eL.toAlgHom
  let g : IntermediateField.adjoin ℚ S →ₐ[ℚ] ℂ :=
    { toRingHom := (starRingEnd ℂ).comp (L.val.comp eL.toAlgHom).toRingHom
      commutes' := fun r ↦ by simp }
  have hfg : f = g := by
    refine intermediateField_adjoin_eq_on ?_
    rintro z (hz | ⟨ψ, rfl⟩)
    · have h1 := congrArg ((↑) : L → ℂ) (P.signFlipAut_galoisInclK (fun _ ↦ -1) ⟨z, hz⟩)
      change (P.signFlipAut (fun _ ↦ -1) (P.galoisInclK ⟨z, hz⟩) : ℂ) = starRingEnd ℂ z
      rw [h1]
      exact (Complex.conj_eq_iff_im.2 (galoisClosureC_k_im_eq_zero ⟨z, hz⟩)).symm
    · have h1 := congrArg ((↑) : L → ℂ) (P.signFlipAut_rootNegDelta (fun _ ↦ -1) ψ)
      change (P.signFlipAut (fun _ ↦ -1) (P.rootNegDelta ψ) : ℂ) = starRingEnd ℂ (P.rootNegDelta ψ : ℂ)
      rw [h1]; simp [Complex.conj_I]
  exact AlgHom.congr_fun hfg (eL.symm x)

/-- Every element of `galoisClosureC k` lies in `maximalRealSubfield (galoisClosureC P.F)`. -/
lemma galoisInclK_mem_maximalRealSubfield (P : Parameters k) (x : galoisClosureC k) :
    P.galoisInclK x ∈ NumberField.maximalRealSubfield (galoisClosureC P.F) := fun φ ↦
  RingHom.congr_fun
    (NumberField.ComplexEmbedding.isReal_iff.1
      (IsTotallyReal.complexEmbedding_isReal (φ.comp P.galoisInclK.toRingHom))) x

/-- Canonical inclusion `galoisClosureC k →+* maximalRealSubfield (galoisClosureC P.F)`. -/
def galoisInclKMaxReal (P : Parameters k) :
    galoisClosureC k →+* NumberField.maximalRealSubfield (galoisClosureC P.F) :=
  P.galoisInclK.toRingHom.codRestrict (NumberField.maximalRealSubfield (galoisClosureC P.F))
    P.galoisInclK_mem_maximalRealSubfield

/-- Canonical embedding `k →+* maximalRealSubfield (galoisClosureC P.F)` induced by a real place
`ς : InfinitePlace k`. -/
def toMaxReal (P : Parameters k) (ς : InfinitePlace k) :
    k →+* NumberField.maximalRealSubfield (galoisClosureC P.F) :=
  P.galoisInclKMaxReal.comp (toGaloisClosureC k ς.embedding).toRingHom

/-- At the base real place `P.basePlace`, `P.toMaxReal P.basePlace` coincides with
`toMaximalRealGaloisClosureC P.F.val.toRingHom`. -/
lemma toMaxReal_basePlace_eq (P : Parameters k) :
    P.toMaxReal P.basePlace =
      (toMaximalRealGaloisClosureC (k := k) P.F.val.toRingHom).toRingHom := by
  ext a
  rfl

/-! ## §3. Exact all-reading Frobenius-pattern averaging on `maximalRealSubfield (galoisClosureC P.F)` -/

/-- Exact discriminant formula `|discr P.F| = |discr k|^2 * P.d` for the intrinsic CM host
`P.F = k(√−δ)`. -/
lemma natAbs_discr_F_eq (P : Parameters k) :
    (NumberField.discr P.F).natAbs = (NumberField.discr k).natAbs ^ 2 * P.d := by
  have h1 : differentIdeal ℤ (𝓞 P.F) =
      (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 P.F)) * Ideal.span {P.rFInt} := by
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 k) (𝓞 P.F),
      P.differentIdeal_F_eq_span_rFInt, mul_comm]
  have h2 := congrArg Ideal.absNorm h1
  rw [NumberField.absNorm_differentIdeal P.F (𝓞 P.F), map_mul, P.absNorm_map_F,
    NumberField.absNorm_differentIdeal k (𝓞 k)] at h2
  have h_rF_norm : (Ideal.span {P.rFInt}).absNorm = P.d := by
    have h_sq : Ideal.span {P.rFInt} ^ 2 =
        (Ideal.span {P.δ}).map (algebraMap (𝓞 k) (𝓞 P.F)) := by
      rw [sq, Ideal.span_singleton_mul_span_singleton, Ideal.map_span, Set.image_singleton]
      have hr : P.rFInt * P.rFInt = -algebraMap (𝓞 k) (𝓞 P.F) P.δ := by
        apply RingOfIntegers.ext
        push_cast
        rw [P.coe_rFInt, ← sq, P.rF_sq]
        rfl
      rw [hr, Ideal.span_singleton_neg]
    have hn := congrArg Ideal.absNorm h_sq
    rw [map_pow, P.absNorm_map_F] at hn
    exact Nat.pow_left_injective two_ne_zero hn
  rw [h_rF_norm] at h2
  exact h2

/-- Any prime `p ≠ P.d` not dividing `NumberField.discr k` (including `p = 2`) does not divide
`NumberField.discr P.F`. -/
lemma not_dvd_discr_F (P : Parameters k) {p : ℕ} (hp : p.Prime)
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k) (hp_ne_d : p ≠ P.d) :
    ¬(p : ℤ) ∣ NumberField.discr P.F := by
  intro hdvd
  have hnat : p ∣ (NumberField.discr P.F).natAbs := Int.ofNat_dvd_left.1 hdvd
  rw [P.natAbs_discr_F_eq] at hnat
  rcases hp.dvd_mul.1 hnat with h1 | h2
  · exact hp_discr (Int.ofNat_dvd_left.2 (hp.dvd_of_dvd_pow h1))
  · exact hp_ne_d ((Nat.prime_dvd_prime_iff_eq hp P.d_prime).1 h2)

/-- Left action of `γ : Gal(galoisClosureC P.F / ℚ)` on real places `ψ : InfinitePlace k`:
the unique real place whose embedding is `γ ∘ toGaloisClosureC k ψ.embedding`. -/
def galActPlace (P : Parameters k) (γ : Gal(galoisClosureC P.F / ℚ)) (ψ : InfinitePlace k) :
    InfinitePlace k :=
  InfinitePlace.mk ((galoisClosureC P.F).val.toRingHom.comp
    (γ.toRingHom.comp (P.galoisInclK.toRingHom.comp (toGaloisClosureC k ψ.embedding).toRingHom)))

lemma galActPlace_embedding (P : Parameters k) (γ : Gal(galoisClosureC P.F / ℚ))
    (ψ : InfinitePlace k) (a : k) :
    (P.galActPlace γ ψ).embedding a =
      (γ (P.galoisInclK (toGaloisClosureC k ψ.embedding a)) : ℂ) := by
  have hreal : ComplexEmbedding.IsReal ((galoisClosureC P.F).val.toRingHom.comp
      (γ.toRingHom.comp (P.galoisInclK.toRingHom.comp (toGaloisClosureC k ψ.embedding).toRingHom))) :=
    IsTotallyReal.complexEmbedding_isReal _
  exact RingHom.congr_fun (InfinitePlace.embedding_mk_eq_of_isReal hreal) a

lemma galoisInclK_toGaloisClosureC_galActPlace (P : Parameters k)
    (γ : Gal(galoisClosureC P.F / ℚ)) (ψ : InfinitePlace k) (a : k) :
    γ (P.galoisInclK (toGaloisClosureC k ψ.embedding a)) =
      P.galoisInclK (toGaloisClosureC k (P.galActPlace γ ψ).embedding a) :=
  Subtype.ext (P.galActPlace_embedding γ ψ a).symm

lemma galActPlace_mul (P : Parameters k) (γ₁ γ₂ : Gal(galoisClosureC P.F / ℚ))
    (ψ : InfinitePlace k) :
    P.galActPlace (γ₁ * γ₂) ψ = P.galActPlace γ₁ (P.galActPlace γ₂ ψ) := by
  have hemb : (P.galActPlace (γ₁ * γ₂) ψ).embedding =
      (P.galActPlace γ₁ (P.galActPlace γ₂ ψ)).embedding := by
    ext a
    rw [P.galActPlace_embedding, P.galActPlace_embedding]
    change (γ₁ (γ₂ (P.galoisInclK (toGaloisClosureC k ψ.embedding a))) : ℂ) = _
    rw [P.galoisInclK_toGaloisClosureC_galActPlace γ₂ ψ a]
  rw [← InfinitePlace.mk_embedding (P.galActPlace (γ₁ * γ₂) ψ), hemb, InfinitePlace.mk_embedding]

lemma galActPlace_signFlipAut (P : Parameters k) (ε : InfinitePlace k → ℤˣ)
    (ψ : InfinitePlace k) :
    P.galActPlace (P.signFlipAut ε) ψ = ψ := by
  have hemb : (P.galActPlace (P.signFlipAut ε) ψ).embedding = ψ.embedding := by
    ext a
    rw [P.galActPlace_embedding, P.signFlipAut_galoisInclK]
    rfl
  rw [← InfinitePlace.mk_embedding (P.galActPlace (P.signFlipAut ε) ψ), hemb,
    InfinitePlace.mk_embedding]

lemma gal_rootNegDelta_eq_or_neg (P : Parameters k) (γ : Gal(galoisClosureC P.F / ℚ))
    (ψ : InfinitePlace k) :
    γ (P.rootNegDelta ψ) = P.rootNegDelta (P.galActPlace γ ψ) ∨
      γ (P.rootNegDelta ψ) = -P.rootNegDelta (P.galActPlace γ ψ) := by
  have hsq : (γ (P.rootNegDelta ψ)) ^ 2 = (P.rootNegDelta (P.galActPlace γ ψ)) ^ 2 := by
    rw [← map_pow, P.rootNegDelta_sq, map_neg, P.galoisInclK_toGaloisClosureC_galActPlace,
      P.rootNegDelta_sq]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq

/-- Complex conjugation `P.complexConjGal` is central in `Gal(galoisClosureC P.F / ℚ)`. -/
lemma complexConjGal_mul_comm (P : Parameters k) (γ : Gal(galoisClosureC P.F / ℚ)) :
    P.complexConjGal * γ = γ * P.complexConjGal := by
  let L := galoisClosureC P.F
  let S : Set ℂ := (galoisClosureC k : Set ℂ) ∪ Set.range (fun ψ : InfinitePlace k ↦ (P.rootNegDelta ψ : ℂ))
  let eL : IntermediateField.adjoin ℚ S ≃ₐ[ℚ] L := IntermediateField.equivOfEq P.galoisClosureC_F_eq_adjoin.symm
  have hfg : (L.val.comp (P.complexConjGal * γ).toAlgHom).comp eL.toAlgHom =
      (L.val.comp (γ * P.complexConjGal).toAlgHom).comp eL.toAlgHom := by
    refine intermediateField_adjoin_eq_on ?_
    rintro z (hz | ⟨ψ, rfl⟩)
    · change (P.complexConjGal (γ (P.galoisInclK ⟨z, hz⟩)) : ℂ) =
        (γ (P.complexConjGal (P.galoisInclK ⟨z, hz⟩)) : ℂ)
      have hreal : star (γ (P.galoisInclK ⟨z, hz⟩) : ℂ) = (γ (P.galoisInclK ⟨z, hz⟩) : ℂ) :=
        RingHom.congr_fun
          (ComplexEmbedding.isReal_iff.1
            (IsTotallyReal.complexEmbedding_isReal
              ((L.val.comp γ.toAlgHom).comp P.galoisInclK).toRingHom)) ⟨z, hz⟩
      rw [P.coe_complexConjGal, hreal, complexConjGal, P.signFlipAut_galoisInclK]
    · change (P.complexConjGal (γ (P.rootNegDelta ψ)) : ℂ) =
        (γ (P.complexConjGal (P.rootNegDelta ψ)) : ℂ)
      have h_c (φ : InfinitePlace k) : P.complexConjGal (P.rootNegDelta φ) = -P.rootNegDelta φ := by
        simpa [complexConjGal] using P.signFlipAut_rootNegDelta (fun _ ↦ -1) φ
      rw [h_c ψ, map_neg]
      rcases P.gal_rootNegDelta_eq_or_neg γ ψ with h | h
      · rw [h, h_c]
      · rw [h, map_neg, h_c]
  ext x
  exact AlgHom.congr_fun hfg (eL.symm x)

/-- Existence of a complex embedding `i₀ : P.F →+* ℂ` extending `ψ.embedding` with
`i₀ P.rF = (P.rootNegDelta ψ : ℂ)`. -/
private lemma exists_emb_F_rootNegDelta (P : Parameters k) (ψ : InfinitePlace k) :
    ∃ i₀ : P.F →+* ℂ, i₀.comp (algebraMap k P.F) = ψ.embedding ∧
      i₀ P.rF = (P.rootNegDelta ψ : ℂ) := by
  let : Algebra k ℂ := ψ.embedding.toRatAlgHom.toAlgebra
  have : IsScalarTower ℚ k ℂ := .of_algebraMap_eq' ψ.embedding.toRatAlgHom.comp_algebraMap.symm
  let φ : P.F →ₐ[k] ℂ := IsAlgClosed.lift
  have hφ_k : φ.toRingHom.comp (algebraMap k P.F) = ψ.embedding := by
    ext a; exact φ.commutes a
  have hsq : (φ P.rF) ^ 2 = (P.rootNegDelta ψ : ℂ) ^ 2 := by
    rw [← map_pow, P.rF_sq, map_neg]
    have h1 := congrArg ((↑) : galoisClosureC P.F → ℂ) (P.rootNegDelta_sq ψ)
    rw [← Subalgebra.coe_pow, h1]
    change -(φ (algebraMap k P.F (P.δ : k))) = -(ψ.embedding (P.δ : k))
    rw [φ.commutes]; rfl
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact ⟨φ.toRingHom, hφ_k, h⟩
  · refine ⟨(starRingEnd ℂ).comp φ.toRingHom, ?_, ?_⟩
    · ext a
      change starRingEnd ℂ (φ (algebraMap k P.F a)) = ψ.embedding a
      rw [φ.commutes]
      exact RingHom.congr_fun
        (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal ψ.embedding)) a
    · change starRingEnd ℂ (φ P.rF) = (P.rootNegDelta ψ : ℂ)
      rw [h, map_neg]
      change -star (P.rootNegDelta ψ : ℂ) = (P.rootNegDelta ψ : ℂ)
      rw [← P.coe_complexConjGal]
      have hc : P.complexConjGal (P.rootNegDelta ψ) = -P.rootNegDelta ψ := by
        simpa [complexConjGal] using P.signFlipAut_rootNegDelta (fun _ ↦ -1) ψ
      rw [hc]
      simp

/-- The action of `frobAtGal (galoisClosureC P.F) ^ e` on real places of `k` coincides with
`frobPlace k e`. -/
lemma galActPlace_frobAtGal_pow (P : Parameters k) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k) (e : ℕ) (ψ : InfinitePlace k) :
    P.galActPlace (frobAtGal (galoisClosureC P.F) ^ e) ψ = frobPlace k e ψ := by
  let L := galoisClosureC P.F
  let Fk := galoisClosureC k
  let e₁ : k →+* PadicAlgCl p :=
    (padicEmbOfPlace L).toRingHom.comp
      (((frobAtGal L ^ e).toRingHom.comp P.galoisInclK.toRingHom).comp
        (toGaloisClosureC k ψ.embedding).toRingHom)
  let e₂ : k →+* PadicAlgCl p :=
    (padicEmbOfPlace Fk).toRingHom.comp
      ((toGaloisClosureC k (frobPlace k e ψ).embedding).toRingHom)
  have h_cong : ∀ x : 𝓞 k, (intQpBar p).valuation (e₁ x - e₂ x) < 1 := by
    intro x
    have h_norm_lt : ‖e₁ x - e₂ x‖ < 1 := by
      rw [← norm_algebraMap' ℂ_[p], map_sub]
      have hm1 : algebraMap (PadicAlgCl p) ℂ_[p] (e₁ x) =
          ιₚ ((P.galActPlace (frobAtGal L ^ e) ψ).embedding (x : k)) := by
        change algebraMap (PadicAlgCl p) ℂ_[p]
          (padicEmbOfPlace L ((frobAtGal L ^ e) (P.galoisInclK (toGaloisClosureC k ψ.embedding (x : k))))) = _
        rw [algebraMap_padicEmbOfPlace L, P.galActPlace_embedding]
      have hm2 : algebraMap (PadicAlgCl p) ℂ_[p] (e₂ x) =
          ιₚ ((frobPlace k e ψ).embedding (x : k)) := by
        change algebraMap (PadicAlgCl p) ℂ_[p]
          (padicEmbOfPlace Fk (toGaloisClosureC k (frobPlace k e ψ).embedding (x : k))) = _
        rw [algebraMap_padicEmbOfPlace Fk]; rfl
      rw [hm1, hm2, ← map_sub]
      let xL : 𝓞 L := ⟨P.galoisInclK (toGaloisClosureC k ψ.embedding (x : k)),
        x.2.map (P.galoisInclK.comp (toGaloisClosureC k ψ.embedding)).toRingHom.toIntAlgHom⟩
      have hL_frob : ‖ιₚ ((P.galActPlace (frobAtGal L ^ e) ψ).embedding (x : k) -
          (ψ.embedding (x : k)) ^ (p ^ e))‖ < 1 := by
        have h := frobAtGal_pow_spec L e xL
        rw [P.galActPlace_embedding]
        exact h
      let xF : 𝓞 Fk := ⟨toGaloisClosureC k ψ.embedding (x : k),
        x.2.map (toGaloisClosureC k ψ.embedding).toRingHom.toIntAlgHom⟩
      have hF_frob : ‖ιₚ ((frobPlace k e ψ).embedding (x : k) -
          (ψ.embedding (x : k)) ^ (p ^ e))‖ < 1 := by
        have h := frobAtGal_pow_spec Fk e xF
        rw [frobPlace_embedding]
        exact h
      have hsub : (P.galActPlace (frobAtGal L ^ e) ψ).embedding (x : k) -
            (frobPlace k e ψ).embedding (x : k) =
          ((P.galActPlace (frobAtGal L ^ e) ψ).embedding (x : k) - (ψ.embedding (x : k)) ^ (p ^ e)) +
          -((frobPlace k e ψ).embedding (x : k) - (ψ.embedding (x : k)) ^ (p ^ e)) := by ring
      rw [hsub, map_add, map_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt hL_frob (by rw [norm_neg]; exact hF_frob))
    by_cases hz : e₁ x - e₂ x = 0
    · simp [hz]
    · have h_not_inv : (e₁ x - e₂ x)⁻¹ ∉ intQpBar p := by
        intro hmem
        have hle : ‖(e₁ x - e₂ x)⁻¹‖ ≤ 1 := hmem
        rw [_root_.norm_inv] at hle
        exact not_lt_of_ge ((inv_le_one₀ (norm_pos_iff.2 hz)).1 hle) h_norm_lt
      exact lt_of_not_ge fun hge ↦ h_not_inv <| by
        rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
        exact inv_le_one_of_one_le₀ hge
  have h_e_eq : e₁ = e₂ :=
    ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr (A := intQpBar p)
      (by simp [intQpBar, norm_p_lt_one]) hp_discr h_cong
  rw [← InfinitePlace.mk_embedding (P.galActPlace (frobAtGal L ^ e) ψ),
    ← InfinitePlace.mk_embedding (frobPlace k e ψ)]
  congr 1
  ext x
  have hx := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (RingHom.congr_fun h_e_eq x)
  have hm1 : algebraMap (PadicAlgCl p) ℂ_[p] (e₁ x) =
      ιₚ ((P.galActPlace (frobAtGal L ^ e) ψ).embedding x) := by
    change algebraMap (PadicAlgCl p) ℂ_[p]
      (padicEmbOfPlace L ((frobAtGal L ^ e) (P.galoisInclK (toGaloisClosureC k ψ.embedding x)))) = _
    rw [algebraMap_padicEmbOfPlace L, P.galActPlace_embedding]
  have hm2 : algebraMap (PadicAlgCl p) ℂ_[p] (e₂ x) = ιₚ ((frobPlace k e ψ).embedding x) := by
    change algebraMap (PadicAlgCl p) ℂ_[p]
      (padicEmbOfPlace Fk (toGaloisClosureC k (frobPlace k e ψ).embedding x)) = _
    rw [algebraMap_padicEmbOfPlace Fk]; rfl
  rw [hm1, hm2] at hx
  exact ιₚ.injective hx

lemma galActPlace_frobAtGal_pow_eq_self_iff (P : Parameters k) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k) (e : ℕ) (ψ : InfinitePlace k) :
    P.galActPlace (frobAtGal (galoisClosureC P.F) ^ e) ψ = ψ ↔
      (primeBelow ψ (p := p)).asIdeal.inertiaDeg ℤ ∣ e := by
  rw [P.galActPlace_frobAtGal_pow hp_discr e ψ]
  exact frobPlace_eq_self_iff ψ hp_discr e


end New.Parameters

namespace New

open NumberField Finset Ideal
open scoped Classical Pointwise

/-! ## §1. Decomposition, inertia, and Frobenius coset in `Gal(L / ℚ)` -/

section FiniteFrobCoset

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {p : ℕ} [hp : Fact p.Prime]

private lemma norm_sub_pow_prime_lt_one {a b : PadicAlgCl p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hab : ‖a - b‖ < 1) : ‖a ^ p - b ^ p‖ < 1 := by
  have hfac : a ^ p - b ^ p = (a - b) * ∑ i ∈ range p, a ^ i * b ^ (p - 1 - i) := by
    have h := geom_sum₂_mul a b p
    rw [mul_comm] at h
    exact h.symm
  rw [hfac, norm_mul]
  have hsum_le : ‖∑ i ∈ range p, a ^ i * b ^ (p - 1 - i)‖ ≤ 1 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ ?_
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) ha) (pow_le_one₀ (norm_nonneg _) hb)
      (pow_nonneg (norm_nonneg _) _) zero_le_one).trans_eq (one_mul 1)
  calc ‖a - b‖ * ‖∑ i ∈ range p, a ^ i * b ^ (p - 1 - i)‖
      ≤ ‖a - b‖ * 1 := mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
    _ < 1 := by simpa using hab

/-- `frobAtEmb e ^ n` acts as `x ↦ x ^ (p ^ n)` modulo the maximal ideal at `e` for every `n : ℕ`. -/
lemma frobAtEmb_pow_spec (e : L →ₐ[ℚ] PadicAlgCl p) :
    ∀ (n : ℕ) (x : 𝓞 L), ‖e ((frobAtEmb e ^ n) (x : L)) - e (x : L) ^ (p ^ n)‖ < 1 := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    let fx : 𝓞 L := ⟨(frobAtEmb e) (x : L),
      (x.prop).map (frobAtEmb e).toRingHom.toIntAlgHom⟩
    have h1 : ‖e ((frobAtEmb e ^ n) (fx : L)) - e (fx : L) ^ (p ^ n)‖ < 1 := ih fx
    have h2 : ‖e (fx : L) - e (x : L) ^ p‖ < 1 := frobAtEmb_spec e x
    have hpow_lt : ∀ m : ℕ, ‖e (fx : L) ^ (p ^ m) - (e (x : L) ^ p) ^ (p ^ m)‖ < 1 := by
      intro m
      induction m with
      | zero => simpa using h2
      | succ m ihm =>
        rw [pow_succ, pow_mul, pow_mul]
        have ha : ‖e (fx : L) ^ (p ^ m)‖ ≤ 1 := by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_ringOfIntegers_le e.toRingHom fx)
        have hb : ‖(e (x : L) ^ p) ^ (p ^ m)‖ ≤ 1 := by
          rw [norm_pow, norm_pow]
          exact pow_le_one₀ (pow_nonneg (norm_nonneg _) _)
            (pow_le_one₀ (norm_nonneg _) (norm_ringOfIntegers_le e.toRingHom x))
        exact norm_sub_pow_prime_lt_one ha hb ihm
    have h3 : ‖e (fx : L) ^ (p ^ n) - e (x : L) ^ (p ^ (n + 1))‖ < 1 := by
      have hpeq : (e (x : L) ^ p) ^ (p ^ n) = e (x : L) ^ (p ^ (n + 1)) := by
        rw [← pow_mul, ← pow_succ']
      simpa only [hpeq] using hpow_lt n
    have h_act : (frobAtEmb e ^ (n + 1)) (x : L) = (frobAtEmb e ^ n) (fx : L) := by
      rw [pow_succ]; rfl
    rw [h_act]
    have hsplit : e ((frobAtEmb e ^ n) (fx : L)) - e (x : L) ^ (p ^ (n + 1)) =
        (e ((frobAtEmb e ^ n) (fx : L)) - e (fx : L) ^ (p ^ n)) +
          (e (fx : L) ^ (p ^ n) - e (x : L) ^ (p ^ (n + 1))) := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h3)

/-- The decomposition subgroup of `Gal(L / ℚ)` at `e : L →ₐ[ℚ] PadicAlgCl p`. -/
def decompSubgroup (e : L →ₐ[ℚ] PadicAlgCl p) : Subgroup Gal(L / ℚ) where
  carrier := {g | ∀ x : 𝓞 L, ‖e (g (x : L))‖ < 1 ↔ ‖e (x : L)‖ < 1}
  one_mem' _ := Iff.rfl
  mul_mem' {a b} ha hb x := by
    let bx : 𝓞 L := ⟨b (x : L), x.prop.map b.toRingHom.toIntAlgHom⟩
    exact (ha bx).trans (hb x)
  inv_mem' {a} ha x := by
    let ax : 𝓞 L := ⟨a⁻¹ (x : L), x.prop.map a⁻¹.toRingHom.toIntAlgHom⟩
    have h := (ha ax).symm
    have hcancel : a (ax : L) = (x : L) := a.apply_symm_apply _
    rwa [hcancel] at h

/-- The inertia subgroup of `Gal(L / ℚ)` at `e : L →ₐ[ℚ] PadicAlgCl p`. -/
def inertiaSubgroup (e : L →ₐ[ℚ] PadicAlgCl p) : Subgroup Gal(L / ℚ) where
  carrier := {g | ∀ x : 𝓞 L, ‖e (g (x : L) - (x : L))‖ < 1}
  one_mem' x := by simp
  mul_mem' {a b} ha hb x := by
    let bx : 𝓞 L := ⟨b (x : L), x.prop.map b.toRingHom.toIntAlgHom⟩
    have hbx : (bx : L) = b (x : L) := rfl
    have hsplit : e ((a * b) (x : L) - (x : L)) =
        e (a (bx : L) - (bx : L)) + e (b (x : L) - (x : L)) := by
      rw [← map_add]; congr 1
      change a (b (x : L)) - (x : L) = (a (bx : L) - (bx : L)) + (b (x : L) - (x : L))
      rw [hbx]; ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (ha bx) (hb x))
  inv_mem' {a} ha x := by
    let ax : 𝓞 L := ⟨a⁻¹ (x : L), x.prop.map a⁻¹.toRingHom.toIntAlgHom⟩
    have h := ha ax
    have hcancel : a (ax : L) = (x : L) := a.apply_symm_apply _
    rw [hcancel, ← neg_sub, map_neg, norm_neg] at h
    exact h

omit [IsGalois ℚ L] in
lemma inertiaSubgroup_le_decompSubgroup (e : L →ₐ[ℚ] PadicAlgCl p) :
    inertiaSubgroup e ≤ decompSubgroup e := by
  intro g hg x
  have hgx := hg x
  rw [map_sub] at hgx
  constructor
  · intro hlt
    have hsub : e (x : L) = e (g (x : L)) + -(e (g (x : L)) - e (x : L)) := by ring
    rw [hsub]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt hlt (by rwa [norm_neg]))
  · intro hlt
    have hadd : e (g (x : L)) = (e (g (x : L)) - e (x : L)) + e (x : L) := by ring
    rw [hadd]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hgx hlt)

/-- The `n`-th Frobenius coset `{ g ∈ Gal(L / ℚ) | ∀ x : 𝓞 L, ‖e (g x - x ^ (p ^ n))‖ < 1 }`
at `e : L →ₐ[ℚ] PadicAlgCl p`. -/
def frobCoset (e : L →ₐ[ℚ] PadicAlgCl p) (n : ℕ) : Finset Gal(L / ℚ) :=
  Finset.univ.filter fun g ↦ ∀ x : 𝓞 L, ‖e (g (x : L) - (x : L) ^ (p ^ n))‖ < 1

omit [IsGalois ℚ L] in
lemma mem_frobCoset {e : L →ₐ[ℚ] PadicAlgCl p} {n : ℕ} {g : Gal(L / ℚ)} :
    g ∈ frobCoset e n ↔ ∀ x : 𝓞 L, ‖e (g (x : L) - (x : L) ^ (p ^ n))‖ < 1 := by
  simp [frobCoset]

lemma frobAtEmb_pow_mem_frobCoset (e : L →ₐ[ℚ] PadicAlgCl p) (n : ℕ) :
    frobAtEmb e ^ n ∈ frobCoset e n := by
  rw [mem_frobCoset]
  intro x
  simpa [map_sub, map_pow] using frobAtEmb_pow_spec e n x

lemma mem_frobCoset_iff_mul_inv_mem_inertia (e : L →ₐ[ℚ] PadicAlgCl p) (n : ℕ) (g : Gal(L / ℚ)) :
    g ∈ frobCoset e n ↔ g * (frobAtEmb e ^ n)⁻¹ ∈ inertiaSubgroup e := by
  rw [mem_frobCoset]
  constructor
  · intro hg y
    let x : 𝓞 L := ⟨(frobAtEmb e ^ n)⁻¹ (y : L),
      y.prop.map ((frobAtEmb e ^ n)⁻¹ : Gal(L / ℚ)).toRingHom.toIntAlgHom⟩
    have hx_coe : (x : L) = (frobAtEmb e ^ n)⁻¹ (y : L) := rfl
    have hfx : (frobAtEmb e ^ n) (x : L) = (y : L) := (frobAtEmb e ^ n).apply_symm_apply _
    have h1 := hg x
    have h2 : ‖e ((frobAtEmb e ^ n) (x : L) - (x : L) ^ (p ^ n))‖ < 1 := by
      simpa [map_sub, map_pow] using frobAtEmb_pow_spec e n x
    have hsplit : e ((g * (frobAtEmb e ^ n)⁻¹) (y : L) - (y : L)) =
        e (g (x : L) - (x : L) ^ (p ^ n)) + -e ((frobAtEmb e ^ n) (x : L) - (x : L) ^ (p ^ n)) := by
      rw [← map_neg, ← map_add]; congr 1
      change g ((frobAtEmb e ^ n)⁻¹ (y : L)) - (y : L) = _
      rw [hfx, ← hx_coe]; ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt h1 (by rwa [norm_neg]))
  · intro hI x
    let y : 𝓞 L := ⟨(frobAtEmb e ^ n) (x : L),
      x.prop.map (frobAtEmb e ^ n).toRingHom.toIntAlgHom⟩
    have h1 := hI y
    have h2 : ‖e ((y : L) - (x : L) ^ (p ^ n))‖ < 1 := by
      simpa [y, map_sub, map_pow] using frobAtEmb_pow_spec e n x
    have hcancel : (g * (frobAtEmb e ^ n)⁻¹) (y : L) = g (x : L) := by
      change g (((frobAtEmb e ^ n).symm) ((frobAtEmb e ^ n) (x : L))) = g (x : L)
      rw [AlgEquiv.symm_apply_apply]
    have hsplit : e (g (x : L) - (x : L) ^ (p ^ n)) =
        e ((g * (frobAtEmb e ^ n)⁻¹) (y : L) - (y : L)) + e ((y : L) - (x : L) ^ (p ^ n)) := by
      rw [← map_add]; congr 1; rw [hcancel]; ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

lemma card_frobCoset (e : L →ₐ[ℚ] PadicAlgCl p) (n : ℕ) :
    (frobCoset e n).card = Fintype.card (inertiaSubgroup e) := by
  have h_eq : frobCoset e n = (Finset.univ : Finset (inertiaSubgroup e)).image
      (fun γ : inertiaSubgroup e ↦ (γ : Gal(L / ℚ)) * frobAtEmb e ^ n) := by
    ext g
    simp only [mem_frobCoset_iff_mul_inv_mem_inertia, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨⟨g * (frobAtEmb e ^ n)⁻¹, h⟩, by simp⟩
    · rintro ⟨γ, rfl⟩; simp
  rw [h_eq, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (mul_right_cancel h)),
    Finset.card_univ]

lemma card_frobCoset_pos (e : L →ₐ[ℚ] PadicAlgCl p) (n : ℕ) : 0 < (frobCoset e n).card := by
  rw [card_frobCoset]; exact Fintype.card_pos

omit [IsGalois ℚ L] in
/-- Exact conjugation covariance of `frobCoset` at every prime `p`. -/
lemma mem_frobCoset_comp_iff (e : L →ₐ[ℚ] PadicAlgCl p) (σ : Gal(L / ℚ)) (n : ℕ) (g : Gal(L / ℚ)) :
    g ∈ frobCoset (e.comp σ.toAlgHom) n ↔ σ * g * σ⁻¹ ∈ frobCoset e n := by
  simp only [mem_frobCoset]
  constructor
  · intro h y
    let x : 𝓞 L := ⟨σ⁻¹ (y : L), y.prop.map σ⁻¹.toRingHom.toIntAlgHom⟩
    have hσx : σ (x : L) = (y : L) := σ.apply_symm_apply _
    have hx := h x
    change ‖e (σ (g (x : L) - (x : L) ^ (p ^ n)))‖ < 1 at hx
    rw [map_sub, map_pow, hσx] at hx
    exact hx
  · intro h x
    let y : 𝓞 L := ⟨σ (x : L), x.prop.map σ.toRingHom.toIntAlgHom⟩
    have hy := h y
    have hcancel : σ.symm (σ (x : L)) = (x : L) := σ.symm_apply_apply (x : L)
    change ‖e (σ (g (σ.symm (σ (x : L)))) - (σ (x : L)) ^ (p ^ n))‖ < 1 at hy
    rw [hcancel, ← map_pow, ← map_sub] at hy
    exact hy

omit [IsGalois ℚ L] in
lemma frobCoset_comp_of_mem_decomp (e : L →ₐ[ℚ] PadicAlgCl p) {h : Gal(L / ℚ)}
    (hh : h ∈ decompSubgroup e) (n : ℕ) :
    frobCoset (e.comp h.toAlgHom) n = frobCoset e n := by
  ext g
  rw [mem_frobCoset, mem_frobCoset]
  refine forall_congr' fun x ↦ ?_
  let z : 𝓞 L := ⟨g (x : L) - (x : L) ^ (p ^ n),
    sub_mem (x.prop.map g.toRingHom.toIntAlgHom) (x.prop.pow _)⟩
  exact hh z

omit [IsGalois ℚ L] in
lemma mem_decompSubgroup_iff_placeOfEmb_eq (e : L →ₐ[ℚ] PadicAlgCl p) (g : Gal(L / ℚ)) :
    g ∈ decompSubgroup e ↔ placeOfEmb (e.comp g.toAlgHom).toRingHom = placeOfEmb e.toRingHom := by
  rw [IsDedekindDomain.HeightOneSpectrum.ext_iff, SetLike.ext_iff]
  constructor
  · intro hg x; simpa [mem_placeOfEmb] using hg x
  · intro hg x; simpa [mem_placeOfEmb] using hg x

end FiniteFrobCoset

/-! ## §2. Pro-Galois ramification index & residue-degree characterization -/

section ProGaloisRamification

open AlgebraicClosure

/-- **Core Lemma 1:** for `A : ClosurePlace` above a prime `p` (`hA_rat : IsPlaceOver A (ratPlace hp)`)
and any open subgroup `U ≤ Gal(Ω / ℚ)` with `w : FinPlace (fixedFieldOf U)` satisfying
`hw : IsPlaceOver A w`, there exists `g ∈ U` with `IsFrob A (p ^ n) g` iff `w.asIdeal.inertiaDeg ℤ ∣ n`. -/
lemma exists_mem_isFrob_pow_iff_inertiaDeg_dvd {p : ℕ} [hp : Fact p.Prime] {A : ClosurePlace}
    (hA_rat : IsPlaceOver A (ratPlace hp.out)) (U : Subgroup Gal(Ω / ℚ)) [hU_open : Fact U.IsOpen]
    {w : FinPlace (fixedFieldOf U)} (hw : IsPlaceOver A w) (n : ℕ) :
    (∃ g ∈ U, IsFrob A (p ^ n) g) ↔ w.asIdeal.inertiaDeg ℤ ∣ n := by
  have hp_mem : (p : 𝓞 (fixedFieldOf U)) ∈ w.asIdeal := by
    have h1 : A p < 1 := hA_rat.valuation_natCast_lt_one_iff.2 (Ideal.subset_span rfl)
    exact hw.valuation_natCast_lt_one_iff.1 h1
  have hwq : w.q = p ^ w.asIdeal.inertiaDeg ℤ := w.q_eq_pow_inertiaDeg hp_mem
  constructor
  · rintro ⟨g, hgU, hgf⟩
    rw [w.inertiaDeg_dvd_iff_forall_pow_eq hp_mem]
    intro x
    rw [← map_pow, Ideal.Quotient.eq, ← neg_sub, Ideal.neg_mem_iff]
    have h_int : A.valuation ((x : fixedFieldOf U) : Ω) ≤ 1 := by
      rw [ValuationSubring.valuation_le_one_iff]
      exact Cohomology.algebraMap_ringOfIntegers_mem A x
    have h_lt : A.valuation (g • ((x : fixedFieldOf U) : Ω) -
        ((x : fixedFieldOf U) : Ω) ^ (p ^ n)) < 1 := hgf.valuation_sub_pow_lt_one h_int
    have h_fix : g • ((x : fixedFieldOf U) : Ω) = ((x : fixedFieldOf U) : Ω) :=
      (x : fixedFieldOf U).2 ⟨g, hgU⟩
    rw [h_fix] at h_lt
    have h_sub_coe : ((x - x ^ (p ^ n) : 𝓞 (fixedFieldOf U)) : Ω) =
        ((x : fixedFieldOf U) : Ω) - ((x : fixedFieldOf U) : Ω) ^ (p ^ n) := by
      simp [map_sub, map_pow]
    rw [← h_sub_coe] at h_lt
    exact (hw (x - x ^ (p ^ n))).1 h_lt
  · rintro ⟨m, rfl⟩
    obtain ⟨φ_w, hφ_w⟩ := hw.exists_isFrob U
    refine ⟨(φ_w : Gal(Ω / ℚ)) ^ m, U.pow_mem φ_w.2 m, ?_⟩
    have h1 : IsFrob A (w.q ^ m) ((φ_w : Gal(Ω / ℚ)) ^ m) := by
      have h_emb : IsFrob A w.q (φ_w : Gal(Ω / ℚ)) := hφ_w
      exact h_emb.pow m
    rwa [hwq, ← pow_mul] at h1

/-- **Core Lemma 2:** for `A : ClosurePlace` above `p` and any open subgroup `U ≤ Gal(Ω / ℚ)` with
`hw : IsPlaceOver A w`, the relative index of `U` in `inertiaGroup Gal(Ω / ℚ) A` equals the
ramification index `w.asIdeal.ramificationIdx ℤ`. -/
lemma relIndex_inertiaGroup_eq_ramificationIdx {p : ℕ} [hp : Fact p.Prime] {A : ClosurePlace}
    (hA_rat : IsPlaceOver A (ratPlace hp.out)) (U : Subgroup Gal(Ω / ℚ)) [hU_open : Fact U.IsOpen]
    {w : FinPlace (fixedFieldOf U)} (hw : IsPlaceOver A w) :
    U.relIndex (inertiaGroup Gal(Ω / ℚ) A) = w.asIdeal.ramificationIdx ℤ := by
  have hp_mem : (p : 𝓞 (fixedFieldOf U)) ∈ w.asIdeal :=
    hw.valuation_natCast_lt_one_iff.1 (hA_rat.valuation_natCast_lt_one_iff.2 (Ideal.subset_span rfl))
  have h_below : ratPlace hp.out = w.below ℚ := hA_rat.unique hw.isPlaceOver_below
  have : w.asIdeal.LiesOver (ratPlace hp.out).asIdeal := by rw [h_below]; exact ⟨rfl⟩
  have h_under_Z : w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
    have hle : Ideal.span {(p : ℤ)} ≤ w.asIdeal.under ℤ :=
      (Ideal.span_singleton_le_iff_mem _).2 hp_mem
    exact (Ideal.IsMaximal.eq_of_le (PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.1 hp.out).irreducible)
      (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ w.asIdeal)) hle).symm
  have : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨h_under_Z.symm⟩
  have hf_eq : w.asIdeal.inertiaDeg ℤ = w.asIdeal.inertiaDeg (𝓞 ℚ) := by
    have h1 : p ^ w.asIdeal.inertiaDeg ℤ = w.q := (w.q_eq_pow_inertiaDeg hp_mem).symm
    have h2 : (ratPlace hp.out).q ^ w.asIdeal.inertiaDeg (𝓞 ℚ) = w.q :=
      Ideal.absNorm_pow_inertiaDeg (ratPlace hp.out).asIdeal w.asIdeal
    rw [q_ratPlace hp.out] at h2
    exact Nat.pow_right_injective hp.out.one_lt (h1.trans h2.symm)
  have h_under_Q : w.asIdeal.under (𝓞 ℚ) = (ratPlace hp.out).asIdeal :=
    congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h_below.symm
  have he_eq : w.asIdeal.ramificationIdx ℤ = w.asIdeal.ramificationIdx (𝓞 ℚ) := by
    have hZ_ne : w.asIdeal.under ℤ ≠ ⊥ := by rw [h_under_Z]; simp [hp.out.ne_zero]
    have hQ_ne : w.asIdeal.under (𝓞 ℚ) ≠ ⊥ := by rw [h_under_Q]; exact (ratPlace hp.out).ne_bot
    rw [← (w.asIdeal.under ℤ).ramificationIdx'_eq_ramificationIdx w.asIdeal hZ_ne,
      ← (w.asIdeal.under (𝓞 ℚ)).ramificationIdx'_eq_ramificationIdx w.asIdeal hQ_ne,
      h_under_Z, h_under_Q]
    simp only [Ideal.ramificationIdx', ratPlace, IsDedekindDomain.HeightOneSpectrum.ofPrime,
      Ideal.map_span, Set.image_singleton, map_natCast]
  let D : Subgroup Gal(Ω / ℚ) := decompGroup Gal(Ω / ℚ) A
  let I : Subgroup Gal(Ω / ℚ) := inertiaGroup Gal(Ω / ℚ) A
  have hI_le_D : I ≤ D := fun _ hg ↦ hg.1
  let V : Subgroup D := U.subgroupOf D
  let I' : Subgroup D := I.subgroupOf D
  have hI_norm : I'.Normal := by
    constructor
    intro g hg d
    change (d : Gal(Ω / ℚ)) * (g : Gal(Ω / ℚ)) * (d : Gal(Ω / ℚ))⁻¹ ∈ I
    rw [mem_inertiaGroup_iff]
    have hg1 : IsFrob A 1 (g : Gal(Ω / ℚ)) := hg
    have hd_smul : (d : Gal(Ω / ℚ)) • (A : ValuationSubring Ω) = (A : ValuationSubring Ω) := d.2
    have hc := hg1.conj (d : Gal(Ω / ℚ))
    rwa [hd_smul] at hc
  let W : Subgroup D := V ⊔ I'
  have hV_open : V.IsOpen := hU_open.out.preimage_val
  have hW_open : W.IsOpen := Subgroup.isOpen_mono le_sup_left hV_open
  let Wopen : OpenSubgroup D := ⟨W, hW_open⟩
  have hW_disc : DiscreteTopology (D ⧸ (Wopen : Subgroup D)) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro q
    refine Quotient.inductionOn' q fun d ↦ ?_
    have h_pre : (QuotientGroup.mk : D → D ⧸ (Wopen : Subgroup D)) ⁻¹' {QuotientGroup.mk d} =
        (fun x : D ↦ x⁻¹ * d) ⁻¹' (W : Set D) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.eq]
      rfl
    rw [← QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage, h_pre]
    exact hW_open.preimage (continuous_inv.mul continuous_const)
  have h_ef : V.index = w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ := by
    rw [he_eq, hf_eq]
    exact hA_rat.relIndex_decompGroup_eq U hw
  set f : ℕ := w.asIdeal.inertiaDeg ℤ
  have hf_pos : 0 < f := w.asIdeal.inertiaDeg_pos ℤ
  obtain ⟨φ, hφ⟩ := hA_rat.exists_isFrob Gal(Ω / ℚ)
  rw [q_ratPlace hp.out] at hφ
  let φD : D := ⟨φ, hφ.mem_decompGroup⟩
  have hle_V : V ≤ W := le_sup_left
  have hle_I : I' ≤ W := le_sup_right
  have hφf_mem_W : φD ^ f ∈ W := by
    obtain ⟨g, hgU, hgf⟩ := (exists_mem_isFrob_pow_iff_inertiaDeg_dvd hA_rat U hw f).2 dvd_rfl
    let gD : D := ⟨g, hgf.mem_decompGroup⟩
    have hg_mem_V : gD ∈ V := hgU
    have hinv_I : gD⁻¹ * φD ^ f ∈ I' := by
      change g⁻¹ * φ ^ f ∈ I
      rw [mem_inertiaGroup_iff]
      exact hgf.inv_mul_mem_inertiaGroup (hφ.pow f)
    have hmul : φD ^ f = gD * (gD⁻¹ * φD ^ f) := by group
    rw [hmul]
    exact W.mul_mem (hle_V hg_mem_V) (hle_I hinv_I)
  have hW_surj : Function.Surjective
      (fun r : Fin f ↦ ((φD ^ r.val : D) : D ⧸ (Wopen : Subgroup D))) := by
    have hφD_frob : IsFrob A (residueCard (fixedFieldOf D) A) φD := by
      rwa [hA_rat.residueCard_fixedFieldOf_decompGroup Gal(Ω / ℚ), q_ratPlace hp.out]
    obtain ⟨-, h_gen, -⟩ := (hA_rat.isLocalGalois_decompGroup Gal(Ω / ℚ)).frobenius_spec
    have h_dense : DenseRange fun q : ℕ × inertiaGroup D A ↦ φD ^ q.1 * (q.2 : D) :=
      h_gen hφD_frob
    have h_cover (γ : D) :
        (γ : D ⧸ (Wopen : Subgroup D)) ∈
          Set.range fun r : Fin f ↦ ((φD ^ r.val : D) : D ⧸ (Wopen : Subgroup D)) := by
      refine isClosed_property h_dense
        ((Set.finite_range _).isClosed.preimage (by fun_prop)) (fun q ↦ ?_) γ
      refine ⟨⟨q.1 % f, Nat.mod_lt q.1 hf_pos⟩, ?_⟩
      have hiW : (q.2 : D) ∈ W := hle_I q.2.2
      have hdiv : φD ^ (f * (q.1 / f)) ∈ W := by rw [pow_mul]; exact W.pow_mem hφf_mem_W _
      have h_eq : φD ^ q.1 * (q.2 : D) =
          φD ^ (q.1 % f) * (φD ^ (f * (q.1 / f)) * (q.2 : D)) := by
        rw [← mul_assoc, ← pow_add, add_comm (q.1 % f), Nat.div_add_mod]
      rw [h_eq]
      exact (QuotientGroup.eq.2 (by
        have h1 : (φD ^ (q.1 % f) * (φD ^ (f * (q.1 / f)) * (q.2 : D)))⁻¹ * φD ^ (q.1 % f) =
            (φD ^ (f * (q.1 / f)) * (q.2 : D))⁻¹ := by group
        change (φD ^ (q.1 % f) * (φD ^ (f * (q.1 / f)) * (q.2 : D)))⁻¹ * φD ^ (q.1 % f) ∈ W
        rw [h1]
        exact W.inv_mem (W.mul_mem hdiv hiW))).symm
    exact fun x ↦ Quotient.inductionOn' x h_cover
  have hW_fin : Finite (D ⧸ (Wopen : Subgroup D)) := Finite.of_surjective _ hW_surj
  have hW_le : W.index ≤ f := by
    have hle := Nat.card_le_card_of_surjective _ hW_surj
    simpa [Subgroup.index, Nat.card_eq_fintype_card] using hle
  have hf_le_W : f ≤ W.index := by
    have hinj : Function.Injective
        (fun r : Fin f ↦ ((φD ^ r.val : D) : D ⧸ (Wopen : Subgroup D))) := by
      intro r₁ r₂ hEq
      wlog hle : r₁.val ≤ r₂.val generalizing r₁ r₂
      · exact (this hEq.symm (le_of_not_ge hle)).symm
      have hmemW : φD ^ (r₂.val - r₁.val) ∈ W := by
        have h1 : (φD ^ r₁.val)⁻¹ * φD ^ r₂.val ∈ W := QuotientGroup.eq.1 hEq
        rwa [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
          show -(r₁.val : ℤ) + (r₂.val : ℤ) = ((r₂.val - r₁.val : ℕ) : ℤ) by omega,
          zpow_natCast] at h1
      have hW_eq_mul : (W : Set D) = (V : Set D) * (I' : Set D) :=
        Subgroup.mul_normal V I'
      have hmem_mul : φD ^ (r₂.val - r₁.val) ∈ (V : Set D) * (I' : Set D) := by
        rwa [← hW_eq_mul]
      rcases Set.mem_mul.1 hmem_mul with ⟨v, hv, i, hi, hvi⟩
      have hvf : IsFrob A (p ^ (r₂.val - r₁.val)) (v : Gal(Ω / ℚ)) := by
        have hvi' : (v : Gal(Ω / ℚ)) = φ ^ (r₂.val - r₁.val) * (i : Gal(Ω / ℚ))⁻¹ := by
          have := congrArg Subtype.val hvi
          simp only [Subgroup.coe_mul, Subgroup.coe_pow] at this
          rw [← this]; group
        rw [hvi']
        have h_inv_I : (i : Gal(Ω / ℚ))⁻¹ ∈ I := I.inv_mem hi
        have h1 := (hφ.pow (r₂.val - r₁.val)).mul_iff (q' := 1) (τ := (i : Gal(Ω / ℚ))⁻¹)
        simpa [mul_one] using h1.2 h_inv_I
      have hdvd : f ∣ r₂.val - r₁.val :=
        (exists_mem_isFrob_pow_iff_inertiaDeg_dvd hA_rat U hw (r₂.val - r₁.val)).1 ⟨v, hv, hvf⟩
      have hzero : r₂.val - r₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      exact Fin.ext (by omega)
    have hle := Nat.card_le_card_of_injective _ hinj
    simpa [Subgroup.index, Nat.card_eq_fintype_card] using hle
  have hW_eq : W.index = f := le_antisymm hW_le hf_le_W
  have h_mul : V.relIndex W * W.index = V.index := Subgroup.relIndex_mul_index hle_V
  have h_rel_eq : V.relIndex W = U.relIndex I := by
    have hW_mul : (W : Set D) = (I' : Set D) * (V : Set D) := by
      simpa only [W, sup_comm] using Subgroup.normal_mul I' V
    let e_map : I' → W ⧸ V.subgroupOf W :=
      fun i ↦ QuotientGroup.mk ⟨(i : D), hle_I i.2⟩
    have h_surj : Function.Surjective e_map := fun q ↦ Quotient.inductionOn' q fun w_el ↦ by
      have hmem : (w_el : D) ∈ (I' : Set D) * (V : Set D) := by rw [← hW_mul]; exact w_el.2
      rcases Set.mem_mul.1 hmem with ⟨i, hi, v, hv, hiv⟩
      refine ⟨⟨i, hi⟩, ?_⟩
      change QuotientGroup.mk (⟨i, hle_I hi⟩ : W) = QuotientGroup.mk w_el
      rw [QuotientGroup.eq]
      change i⁻¹ * (w_el : D) ∈ V
      rw [← hiv]; simpa [mul_assoc] using hv
    have h_eq_iff (i₁ i₂ : I') : e_map i₁ = e_map i₂ ↔ (i₁ : D)⁻¹ * (i₂ : D) ∈ V := by
      change QuotientGroup.mk (⟨i₁, hle_I i₁.2⟩ : W) =
        QuotientGroup.mk (⟨i₂, hle_I i₂.2⟩ : W) ↔ _
      rw [QuotientGroup.eq]; rfl
    let q_map : I' ⧸ V.subgroupOf I' → W ⧸ V.subgroupOf W :=
      Quotient.lift e_map fun i₁ i₂ h ↦
        (h_eq_iff i₁ i₂).2 ((QuotientGroup.leftRel_apply (s := V.subgroupOf I')).1 h)
    have hq_bij : Function.Bijective q_map := by
      refine ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂' q₁ q₂ (fun i₁ i₂ h' ↦ ?_) h,
        fun q ↦ let ⟨i, hi⟩ := h_surj q; ⟨QuotientGroup.mk i, hi⟩⟩
      exact QuotientGroup.eq.2 ((h_eq_iff i₁ i₂).1 h')
    have h_card1 : V.relIndex W = V.relIndex I' := by
      change Nat.card (W ⧸ V.subgroupOf W) = Nat.card (I' ⧸ V.subgroupOf I')
      exact (Nat.card_congr (Equiv.ofBijective q_map hq_bij)).symm
    have h_card2 : V.relIndex I' = U.relIndex I := by
      let eI : I' ≃* I :=
        { toFun := fun i ↦ ⟨(i.1 : Gal(Ω / ℚ)), i.2⟩
          invFun := fun i ↦ ⟨⟨(i : Gal(Ω / ℚ)), hI_le_D i.2⟩, i.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      have h_sub : (V.subgroupOf I').map eI.toMonoidHom = U.subgroupOf I := by
        ext ⟨i, hi⟩
        simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
        exact ⟨fun ⟨x, hx, hxe⟩ ↦ by cases hxe; exact hx,
          fun h ↦ ⟨⟨⟨i, hI_le_D hi⟩, hi⟩, h, rfl⟩⟩
      change (V.subgroupOf I').index = (U.subgroupOf I).index
      rw [← h_sub, ← Subgroup.index_map_equiv (V.subgroupOf I') eI]
      rfl
    exact h_card1.trans h_card2
  rw [h_rel_eq, hW_eq, h_ef] at h_mul
  exact Nat.eq_of_mul_eq_mul_right hf_pos h_mul

private lemma inertiaDeg_and_ramificationIdx_eq_of_ringEquiv {K₁ K₂ : Type}
    [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] {p : ℕ} [hp : Fact p.Prime]
    (r : 𝓞 K₁ ≃+* 𝓞 K₂) {w₁ : FinPlace K₁} {w₂ : FinPlace K₂}
    (hp₁ : (p : 𝓞 K₁) ∈ w₁.asIdeal) (hp₂ : (p : 𝓞 K₂) ∈ w₂.asIdeal)
    (hmap : w₁.asIdeal.map r.toRingHom = w₂.asIdeal) :
    w₁.asIdeal.inertiaDeg ℤ = w₂.asIdeal.inertiaDeg ℤ ∧
    w₁.asIdeal.ramificationIdx ℤ = w₂.asIdeal.ramificationIdx ℤ := by
  constructor
  · have h_eq : (𝓞 K₁ ⧸ w₁.asIdeal) ≃+* (𝓞 K₂ ⧸ w₂.asIdeal) :=
      Ideal.quotientEquiv w₁.asIdeal w₂.asIdeal r hmap.symm
    have hq_norm : w₁.q = w₂.q := by
      rw [FinPlace.q, FinPlace.q, Ideal.absNorm_apply, Ideal.absNorm_apply,
        Submodule.cardQuot_apply, Submodule.cardQuot_apply]
      exact Nat.card_congr h_eq.toEquiv
    rw [w₁.q_eq_pow_inertiaDeg hp₁, w₂.q_eq_pow_inertiaDeg hp₂] at hq_norm
    exact Nat.pow_right_injective hp.out.one_lt hq_norm
  · rw [ramificationIdx_eq_multiplicity_natCast hp₁, ramificationIdx_eq_multiplicity_natCast hp₂]
    have hdvd_iff (m : ℕ) :
        w₁.asIdeal ^ m ∣ Ideal.span {(p : 𝓞 K₁)} ↔ w₂.asIdeal ^ m ∣ Ideal.span {(p : 𝓞 K₂)} := by
      have hspan : (Ideal.span {(p : 𝓞 K₁)}).map r.toRingHom = Ideal.span {(p : 𝓞 K₂)} := by
        rw [Ideal.map_span, Set.image_singleton, map_natCast]
      have hpow : (w₁.asIdeal ^ m).map r.toRingHom = w₂.asIdeal ^ m := by
        rw [Ideal.map_pow, hmap]
      rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, ← hspan, ← hpow]
      constructor
      · exact Ideal.map_mono
      · intro hle x hx
        have hmem : r x ∈ (w₁.asIdeal ^ m).map r.toRingHom :=
          hle (Ideal.mem_map_of_mem r.toRingHom hx)
        rw [Ideal.mem_map_iff_of_surjective r.toRingHom r.surjective] at hmem
        rcases hmem with ⟨y, hy, hyx⟩
        exact r.injective hyx ▸ hy
    have h_em : emultiplicity w₁.asIdeal (Ideal.span {(p : 𝓞 K₁)}) =
        emultiplicity w₂.asIdeal (Ideal.span {(p : 𝓞 K₂)}) := by
      simp only [emultiplicity, FiniteMultiplicity, hdvd_iff]
    rw [multiplicity, multiplicity, h_em]

/-- **Finite-Galois descent of Core Lemmas 1 & 2:**
for any Galois number field `L`, prime `p`, embedding `e₀ : L →ₐ[ℚ] PadicAlgCl p`, and any number
field `E` embedded via `incl : E →ₐ[ℚ] L`, let `q = placeOfEmb (e₀ ∘ incl) : FinPlace E` and
`H_E = { g ∈ Gal(L / ℚ) | ∀ x : E, g (incl x) = incl x }`. Then:
1. `((frobCoset e₀ n).filter (· ∈ H_E)).Nonempty ↔ q.asIdeal.inertiaDeg ℤ ∣ n`;
2. `q.asIdeal.inertiaDeg ℤ ∣ n → ((frobCoset e₀ n).filter (· ∈ H_E)).card * q.asIdeal.ramificationIdx ℤ = (frobCoset e₀ n).card`;
3. `Fintype.card (inertiaSubgroup e₀ ⊓ H_E : Subgroup Gal(L / ℚ)) * q.asIdeal.ramificationIdx ℤ = Fintype.card (inertiaSubgroup e₀)`. -/
theorem frobCoset_inter_fixing_card {L E : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
    (e₀ : L →ₐ[ℚ] PadicAlgCl p) (incl : E →ₐ[ℚ] L) (n : ℕ) :
    let q : FinPlace E := placeOfEmb (e₀.comp incl).toRingHom
    let H_E : Subgroup Gal(L / ℚ) :=
      { carrier := {g | ∀ x : E, g (incl x) = incl x}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {a b} ha hb x ↦ by change a (b (incl x)) = incl x; rw [hb x, ha x]
        inv_mem' := fun {a} ha x ↦ by
          change a.symm (incl x) = incl x
          exact a.injective (by rw [AlgEquiv.apply_symm_apply, ha x]) }
    (((frobCoset e₀ n).filter (· ∈ H_E)).Nonempty ↔ q.asIdeal.inertiaDeg ℤ ∣ n) ∧
    (q.asIdeal.inertiaDeg ℤ ∣ n →
      ((frobCoset e₀ n).filter (· ∈ H_E)).card * q.asIdeal.ramificationIdx ℤ =
        (frobCoset e₀ n).card) ∧
    Fintype.card (inertiaSubgroup e₀ ⊓ H_E : Subgroup Gal(L / ℚ)) *
        q.asIdeal.ramificationIdx ℤ = Fintype.card (inertiaSubgroup e₀) := by
  intro q H_E
  -- Embed `L ↪ Ω` and lift `e₀` to `Ψ : Ω →ₐ[ℚ] PadicAlgCl p` so `A = (intQpBar p).comap Ψ`.
  let ι_Ω : L →ₐ[ℚ] Ω := (Ω.fieldEmb L).toRatAlgHom
  let L_range : IntermediateField ℚ Ω := ι_Ω.fieldRange
  have : FiniteDimensional ℚ L_range := (AlgEquiv.ofInjectiveField ι_Ω).toLinearEquiv.finiteDimensional
  let U_L : Subgroup Gal(Ω / ℚ) := fixingSubgroup Gal(Ω / ℚ) (L_range : Set Ω)
  have hUL_open : Fact U_L.IsOpen := ⟨L_range.fixingSubgroup_isOpen⟩
  let L' : IntermediateField ℚ Ω := fixedFieldOf U_L
  have hL'_eq : L' = L_range := fixedFieldOf_fixingSubgroup L_range
  let eL : L ≃ₐ[ℚ] L' := (AlgEquiv.ofInjectiveField ι_Ω).trans (IntermediateField.equivOfEq hL'_eq.symm)
  have : FiniteDimensional ℚ L' := eL.toLinearEquiv.finiteDimensional
  have : NumberField L' := {}
  -- Extend `e₀ ∘ eL.symm : L' →ₐ[ℚ] PadicAlgCl p` to `Ψ : Ω →ₐ[ℚ] PadicAlgCl p`.
  have h_exists_Ψ : ∃ Ψ : Ω →ₐ[ℚ] PadicAlgCl p, ∀ x : L, Ψ (ι_Ω x) = e₀ x := by
    let : Algebra L' (PadicAlgCl p) := (e₀.comp eL.symm.toAlgHom).toRingHom.toAlgebra
    let Ψ_raw : Ω →ₐ[L'] PadicAlgCl p := IsAlgClosed.lift
    refine ⟨Ψ_raw.restrictScalars ℚ, fun x ↦ ?_⟩
    have h1 : (eL x : Ω) = ι_Ω x := rfl
    rw [← h1]
    have hcomm := Ψ_raw.commutes (eL x)
    change Ψ_raw (algebraMap L' Ω (eL x)) = (e₀.comp eL.symm.toAlgHom) (eL x) at hcomm
    simpa using hcomm
  obtain ⟨Ψ, hΨ_ι⟩ := h_exists_Ψ
  let A : ClosurePlace := (intQpBar p).comap Ψ.toRingHom
  have hA_p : A p < 1 := valuation_comap_intQpBar_lt_one Ψ.toRingHom
  have hA_rat : IsPlaceOver A (ratPlace hp.out) :=
    isPlaceOver_ratPlace_of_valuation_lt_one hp.out hA_p
  -- Restriction homomorphism `resL : Gal(Ω / ℚ) →* Gal(L / ℚ)` with kernel `U_L`.
  have hL_inv (g : Gal(Ω / ℚ)) (x : L) : g (ι_Ω x) ∈ L_range := by
    let P_min := minpoly ℚ x
    have hP_monic : P_min.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
    have hsplits : (P_min.map (algebraMap ℚ L)).Splits :=
      Normal.splits (F := ℚ) (K := L) inferInstance x
    have h_eval : ((P_min.map (algebraMap ℚ L)).map ι_Ω.toRingHom).eval (g (ι_Ω x)) = 0 := by
      rw [Polynomial.map_map, show ι_Ω.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ Ω from
        RingHom.ext fun r ↦ by simp, Polynomial.eval_map, ← Polynomial.aeval_def]
      have h0 : Polynomial.aeval x P_min = 0 := minpoly.aeval ℚ x
      have h1 : (g.toAlgHom.comp ι_Ω) (Polynomial.aeval x P_min) = 0 := by rw [h0, map_zero]
      simpa [Polynomial.aeval_algHom_apply] using h1
    obtain ⟨z, hz⟩ := exists_map_eq_of_splits ι_Ω.toRingHom (hP_monic.map _) hsplits h_eval
    exact ⟨z, hz⟩
  let resL_fun (g : Gal(Ω / ℚ)) : Gal(L / ℚ) :=
    let f : L →ₐ[ℚ] L := (AlgEquiv.ofInjectiveField ι_Ω).symm.toAlgHom.comp
      (((g.toAlgHom.comp ι_Ω).codRestrict L_range.toSubalgebra (hL_inv g)))
    AlgEquiv.ofBijective f ⟨f.injective, LinearMap.surjective_of_injective (f := f.toLinearMap) f.injective⟩
  have hresL_fun_apply (g : Gal(Ω / ℚ)) (x : L) : ι_Ω (resL_fun g x) = g (ι_Ω x) := by
    change ι_Ω ((AlgEquiv.ofInjectiveField ι_Ω).symm ⟨g (ι_Ω x), hL_inv g x⟩) = g (ι_Ω x)
    exact congrArg Subtype.val (AlgEquiv.apply_symm_apply (AlgEquiv.ofInjectiveField ι_Ω) _)
  let resL : Gal(Ω / ℚ) →* Gal(L / ℚ) :=
    { toFun := resL_fun
      map_one' := by
        ext x; apply ι_Ω.injective
        change ι_Ω (resL_fun 1 x) = ι_Ω x
        rw [hresL_fun_apply]; rfl
      map_mul' := fun a b ↦ by
        ext x; apply ι_Ω.injective
        change ι_Ω (resL_fun (a * b) x) = ι_Ω (resL_fun a (resL_fun b x))
        rw [hresL_fun_apply, hresL_fun_apply, hresL_fun_apply]; rfl }
  have hresL_apply (g : Gal(Ω / ℚ)) (x : L) : ι_Ω (resL g x) = g (ι_Ω x) :=
    hresL_fun_apply g x
  have hresL_ker : resL.ker = U_L := by
    ext g
    simp only [MonoidHom.mem_ker, AlgEquiv.ext_iff, U_L, _root_.mem_fixingSubgroup_iff]
    constructor
    · rintro hg _ ⟨x, rfl⟩
      change g (ι_Ω x) = ι_Ω x
      rw [← hresL_apply]; exact congrArg ι_Ω (hg x)
    · intro hg x
      apply ι_Ω.injective
      change ι_Ω (resL g x) = ι_Ω x
      rw [hresL_apply]; exact hg (ι_Ω x) ⟨x, rfl⟩
  -- Embed `E ↪ L ↪ Ω` and relate `U_E`, `w_E`, `q`, `H_E`.
  let ι_E : E →ₐ[ℚ] Ω := ι_Ω.comp incl
  let E_range : IntermediateField ℚ Ω := ι_E.fieldRange
  have : FiniteDimensional ℚ E_range := (AlgEquiv.ofInjectiveField ι_E).toLinearEquiv.finiteDimensional
  let U_E : Subgroup Gal(Ω / ℚ) := fixingSubgroup Gal(Ω / ℚ) (E_range : Set Ω)
  have hUE_open : Fact U_E.IsOpen := ⟨E_range.fixingSubgroup_isOpen⟩
  let E' : IntermediateField ℚ Ω := fixedFieldOf U_E
  have hE'_eq : E' = E_range := fixedFieldOf_fixingSubgroup E_range
  let eE : E ≃ₐ[ℚ] E' := (AlgEquiv.ofInjectiveField ι_E).trans (IntermediateField.equivOfEq hE'_eq.symm)
  have : FiniteDimensional ℚ E' := eE.toLinearEquiv.finiteDimensional
  have : NumberField E' := {}
  have hresL_mem_HE (g : Gal(Ω / ℚ)) : resL g ∈ H_E ↔ g ∈ U_E := by
    simp only [U_E, _root_.mem_fixingSubgroup_iff]
    constructor
    · rintro hg _ ⟨x, rfl⟩
      change g (ι_Ω (incl x)) = ι_Ω (incl x)
      rw [← hresL_apply]; exact congrArg ι_Ω (hg x)
    · intro hg x
      apply ι_Ω.injective
      change ι_Ω (resL g (incl x)) = ι_Ω (incl x)
      rw [hresL_apply]; exact hg (ι_E x) ⟨x, rfl⟩
  -- Places `w_L : FinPlace L'` and `w_E : FinPlace E'` under `A`, matching `placeOfEmb e₀` and `q`.
  let w_L : FinPlace L' := placeOfEmb (Ψ.comp L'.val).toRingHom
  have hw_L : IsPlaceOver A w_L := isPlaceOver_placeOfEmb (K := L') Ψ.toRingHom
  let w_E : FinPlace E' := placeOfEmb (Ψ.comp E'.val).toRingHom
  have hw_E : IsPlaceOver A w_E := isPlaceOver_placeOfEmb (K := E') Ψ.toRingHom
  -- `w_E` corresponds to `q` via `eE : E ≃ₐ[ℚ] E'`, so same `inertiaDeg` and `ramificationIdx`!
  let ringE : 𝓞 E ≃+* 𝓞 E' := NumberField.RingOfIntegers.mapRingEquiv eE.toRingEquiv
  have hq_map : q.asIdeal.map ringE.toRingHom = w_E.asIdeal := by
    ext y
    obtain ⟨x, rfl⟩ := ringE.surjective y
    rw [Ideal.mem_map_iff_of_surjective ringE.toRingHom ringE.surjective]
    constructor
    · rintro ⟨x', hx', hxx'⟩
      obtain rfl := ringE.injective hxx'.symm
      rw [mem_placeOfEmb] at hx' ⊢
      have heq : Ψ ((ringE x : E') : Ω) = e₀ (incl (x : E)) := by
        change Ψ (ι_E (x : E)) = e₀ (incl (x : E))
        exact hΨ_ι (incl (x : E))
      change ‖Ψ ((ringE x : E') : Ω)‖ < 1
      rwa [heq]
    · intro hy
      refine ⟨x, ?_, rfl⟩
      rw [mem_placeOfEmb] at hy ⊢
      have heq : Ψ ((ringE x : E') : Ω) = e₀ (incl (x : E)) := hΨ_ι (incl (x : E))
      change ‖Ψ ((ringE x : E') : Ω)‖ < 1 at hy
      rwa [heq] at hy
  have hp_E : (p : 𝓞 E') ∈ w_E.asIdeal :=
    hw_E.valuation_natCast_lt_one_iff.1 (hA_rat.valuation_natCast_lt_one_iff.2 (Ideal.subset_span rfl))
  have hp_q : (p : 𝓞 E) ∈ q.asIdeal := natCast_mem_placeOfEmb (σ := (e₀.comp incl).toRingHom)
  obtain ⟨hf_E_eq', he_E_eq'⟩ :=
    inertiaDeg_and_ramificationIdx_eq_of_ringEquiv ringE hp_q hp_E hq_map
  have hf_E_eq : w_E.asIdeal.inertiaDeg ℤ = q.asIdeal.inertiaDeg ℤ := hf_E_eq'.symm
  have he_E_eq : w_E.asIdeal.ramificationIdx ℤ = q.asIdeal.ramificationIdx ℤ := he_E_eq'.symm
  -- Step A: `resL` maps `decompGroup` onto `decompSubgroup e₀` and `inertiaGroup` onto `inertiaSubgroup e₀`!
  have hintQp_lt_one (z : PadicAlgCl p) (hz : (intQpBar p).valuation z < 1) : ‖z‖ < 1 := by
    by_contra hge
    have h1le : 1 ≤ ‖z‖ := not_lt.1 hge
    have hne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h1le; linarith
    have hinv_mem : z⁻¹ ∈ intQpBar p := by
      show ‖z⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ h1le
    have hinv_le : (intQpBar p).valuation z⁻¹ ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff (intQpBar p) z⁻¹).2 hinv_mem
    have hmul : (intQpBar p).valuation z * (intQpBar p).valuation z⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hne, map_one]
    have hlt1 : (intQpBar p).valuation z * (intQpBar p).valuation z⁻¹ < 1 :=
      calc (intQpBar p).valuation z * (intQpBar p).valuation z⁻¹
          ≤ (intQpBar p).valuation z * 1 := mul_le_mul_of_nonneg_left hinv_le zero_le
        _ = (intQpBar p).valuation z := mul_one _
        _ < 1 := hz
    rw [hmul] at hlt1
    exact lt_irrefl _ hlt1
  have hresL_mem_inertia (g : Gal(Ω / ℚ)) (hg : g ∈ inertiaGroup Gal(Ω / ℚ) A) :
      resL g ∈ inertiaSubgroup e₀ := by
    intro x
    have h_int : A.valuation (ι_Ω (x : L)) ≤ 1 := by
      rw [ValuationSubring.valuation_le_one_iff]
      let x' : 𝓞 L' := NumberField.RingOfIntegers.mapRingEquiv eL.toRingEquiv x
      exact Cohomology.algebraMap_ringOfIntegers_mem A x'
    have h_lt : A (g • ι_Ω (x : L) - ι_Ω (x : L)) < 1 := by
      simpa [pow_one] using hg.valuation_sub_pow_lt_one h_int
    change ‖e₀ (resL g (x : L) - (x : L))‖ < 1
    rw [← hΨ_ι, map_sub, hresL_apply]
    exact hintQp_lt_one _ (comap_apply_lt_one_iff.1 h_lt)
  have hresL_isFrob_mem (g : Gal(Ω / ℚ)) (hg : IsFrob A (p ^ n) g) :
      resL g ∈ frobCoset e₀ n := by
    rw [mem_frobCoset]
    intro x
    have h_int : A.valuation (ι_Ω (x : L)) ≤ 1 := by
      rw [ValuationSubring.valuation_le_one_iff]
      let x' : 𝓞 L' := NumberField.RingOfIntegers.mapRingEquiv eL.toRingEquiv x
      exact Cohomology.algebraMap_ringOfIntegers_mem A x'
    have h_lt : A (g • ι_Ω (x : L) - ι_Ω (x : L) ^ (p ^ n)) < 1 :=
      hg.valuation_sub_pow_lt_one h_int
    change ‖e₀ (resL g (x : L) - (x : L) ^ (p ^ n))‖ < 1
    rw [← hΨ_ι, map_sub, map_pow, hresL_apply]
    exact hintQp_lt_one _ (comap_apply_lt_one_iff.1 h_lt)
  -- Prove `resL (inertiaGroup Gal(Ω / ℚ) A) = inertiaSubgroup e₀` by cardinality!
  have h_map_I_card :
      Fintype.card ((inertiaGroup Gal(Ω / ℚ) A).map resL) = w_L.asIdeal.ramificationIdx ℤ := by
    have h_rel := relIndex_inertiaGroup_eq_ramificationIdx hA_rat U_L hw_L
    rw [← h_rel]
    let fI : inertiaGroup Gal(Ω / ℚ) A →* (inertiaGroup Gal(Ω / ℚ) A).map resL :=
      resL.subgroupMap (inertiaGroup Gal(Ω / ℚ) A)
    have hfI_surj : Function.Surjective fI := by
      rintro ⟨y, g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
    have hfI_ker : fI.ker = U_L.subgroupOf (inertiaGroup Gal(Ω / ℚ) A) := by
      ext ⟨g, hg⟩
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ← hresL_ker, MonoidHom.mem_ker]
      exact Subtype.ext_iff
    have h_iso := QuotientGroup.quotientKerEquivOfSurjective fI hfI_surj
    have h_card : Nat.card ((inertiaGroup Gal(Ω / ℚ) A).map resL) = fI.ker.index :=
      (Nat.card_congr h_iso.toEquiv).symm
    rw [← Nat.card_eq_fintype_card, h_card, hfI_ker]
    rfl
  have h_decomp_card : Fintype.card (decompSubgroup e₀) =
      w_L.asIdeal.ramificationIdx ℤ * w_L.asIdeal.inertiaDeg ℤ := by
    -- `card (decompSubgroup e₀)` equals the number of embeddings `L →ₐ[ℚ] PadicAlgCl p` inducing `placeOfEmb e₀`!
    let w₀ : FinPlace L := placeOfEmb e₀.toRingHom
    have hw₀ : w₀ ∈ finPlacesAbove L p :=
      (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_placeOfEmb (σ := e₀.toRingHom))
    have h_emb_card := card_filter_placeOfEmb_eq_localDeg L hw₀
    let G_emb : Gal(L / ℚ) → (L →ₐ[ℚ] PadicAlgCl p) := fun σ ↦ e₀.comp σ.toAlgHom
    have hG_bij : Function.Bijective G_emb := by
      have hinj : Function.Injective G_emb := fun σ₁ σ₂ h ↦ by
        ext x; exact e₀.injective (AlgHom.congr_fun h x)
      have hcard : Fintype.card Gal(L / ℚ) = Fintype.card (L →ₐ[ℚ] PadicAlgCl p) := by
        rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, AlgHom.card ℚ L (PadicAlgCl p)]
      exact (Fintype.bijective_iff_injective_and_card G_emb).2 ⟨hinj, hcard⟩
    let eG : Gal(L / ℚ) ≃ (L →ₐ[ℚ] PadicAlgCl p) := Equiv.ofBijective G_emb hG_bij
    have h_card_D : Fintype.card (decompSubgroup e₀) = w₀.localDeg := by
      rw [← h_emb_card, ← Fintype.card_subtype]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨σ, hσ⟩ ↦ ⟨eG σ, (mem_decompSubgroup_iff_placeOfEmb_eq e₀ σ).1 hσ⟩
          invFun := fun ⟨τ, hτ⟩ ↦ ⟨eG.symm τ, (mem_decompSubgroup_iff_placeOfEmb_eq e₀ _).2 (by
            have h2 : G_emb (eG.symm τ) = τ := eG.apply_symm_apply τ
            simpa [G_emb, h2, w₀] using hτ)⟩
          left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (eG.symm_apply_apply σ)
          right_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (eG.apply_symm_apply τ) }
    -- `w₀` corresponds to `w_L` via `eL : L ≃ₐ[ℚ] L'`.
    let ringL : 𝓞 L ≃+* 𝓞 L' := NumberField.RingOfIntegers.mapRingEquiv eL.toRingEquiv
    have hw₀_map : w₀.asIdeal.map ringL.toRingHom = w_L.asIdeal := by
      ext y; obtain ⟨x, rfl⟩ := ringL.surjective y
      rw [Ideal.mem_map_iff_of_surjective ringL.toRingHom ringL.surjective]
      constructor
      · rintro ⟨x', hx', hxx'⟩; obtain rfl := ringL.injective hxx'.symm
        rw [mem_placeOfEmb] at hx' ⊢
        change ‖Ψ (ι_Ω (x : L))‖ < 1; rwa [hΨ_ι]
      · intro hy; refine ⟨x, ?_, rfl⟩
        rw [mem_placeOfEmb] at hy ⊢
        change ‖Ψ (ι_Ω (x : L))‖ < 1 at hy; rwa [hΨ_ι] at hy
    have hp_L' : (p : 𝓞 L') ∈ w_L.asIdeal :=
      hw_L.valuation_natCast_lt_one_iff.1 (hA_rat.valuation_natCast_lt_one_iff.2 (Ideal.subset_span rfl))
    have hp_w₀ : (p : 𝓞 L) ∈ w₀.asIdeal := natCast_mem_placeOfEmb (σ := e₀.toRingHom)
    obtain ⟨hf_L_eq, he_L_eq⟩ :=
      inertiaDeg_and_ramificationIdx_eq_of_ringEquiv ringL hp_w₀ hp_L' hw₀_map
    rw [h_card_D, FinPlace.localDeg, he_L_eq, hf_L_eq]
  have h_inertia_card_le : Fintype.card (inertiaSubgroup e₀) ≤ w_L.asIdeal.ramificationIdx ℤ := by
    let fL : ℕ := w_L.asIdeal.inertiaDeg ℤ
    have hfL_pos : 0 < fL := w_L.asIdeal.inertiaDeg_pos ℤ
    let I_in_D : Subgroup (decompSubgroup e₀) :=
      (inertiaSubgroup e₀).subgroupOf (decompSubgroup e₀)
    have h_frob_mem_D : frobAtEmb e₀ ∈ decompSubgroup e₀ := by
      intro x
      have h1 := frobAtEmb_spec e₀ x
      constructor
      · intro hlt
        have hpow : ‖e₀ (x : L) ^ p‖ < 1 := by
          have hsub : e₀ (x : L) ^ p = e₀ (frobAtEmb e₀ (x : L)) + -(e₀ (frobAtEmb e₀ (x : L)) - e₀ (x : L) ^ p) := by ring
          rw [hsub]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt (by rwa [norm_neg]))
        rw [norm_pow] at hpow
        by_contra hge
        have h1' : 1 ≤ ‖e₀ (x : L)‖ := not_lt.1 hge
        exact not_lt_of_ge (one_le_pow₀ h1') hpow
      · intro hlt
        have hpow : ‖e₀ (x : L) ^ p‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg _) hlt hp.out.ne_zero
        have hadd : e₀ (frobAtEmb e₀ (x : L)) = (e₀ (frobAtEmb e₀ (x : L)) - e₀ (x : L) ^ p) + e₀ (x : L) ^ p := by ring
        rw [hadd]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 hpow)
    let φL : decompSubgroup e₀ := ⟨frobAtEmb e₀, h_frob_mem_D⟩
    have hinj : Function.Injective (fun r : Fin fL ↦ (QuotientGroup.mk (φL ^ r.val) :
        decompSubgroup e₀ ⧸ I_in_D)) := by
      intro r₁ r₂ hEq
      wlog hle : r₁.val ≤ r₂.val generalizing r₁ r₂
      · exact (this hEq.symm (le_of_not_ge hle)).symm
      have hmem : (frobAtEmb e₀) ^ (r₂.val - r₁.val) ∈ inertiaSubgroup e₀ := by
        have h1 : (φL ^ r₁.val)⁻¹ * φL ^ r₂.val ∈ I_in_D := QuotientGroup.eq.1 hEq
        have h2 : (φL ^ r₁.val)⁻¹ * φL ^ r₂.val = φL ^ (r₂.val - r₁.val) := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
            show -(r₁.val : ℤ) + (r₂.val : ℤ) = ((r₂.val - r₁.val : ℕ) : ℤ) by omega, zpow_natCast]
        rw [h2] at h1
        exact h1
      -- Hence `∀ x : 𝓞 L, ‖e₀ (x - x ^ (p ^ (r₂ - r₁)))‖ < 1`, so `fL ∣ r₂ - r₁`!
      have h_pow_id : ∀ x : 𝓞 L', Ideal.Quotient.mk w_L.asIdeal x ^ (p ^ (r₂.val - r₁.val)) =
          Ideal.Quotient.mk w_L.asIdeal x := by
        intro x'
        let ringL : 𝓞 L ≃+* 𝓞 L' := NumberField.RingOfIntegers.mapRingEquiv eL.toRingEquiv
        obtain ⟨x, rfl⟩ := ringL.surjective x'
        rw [← map_pow, Ideal.Quotient.eq, ← neg_sub, Ideal.neg_mem_iff]
        have h1 : ‖e₀ ((frobAtEmb e₀ ^ (r₂.val - r₁.val)) (x : L) - (x : L))‖ < 1 := hmem x
        have h2 : ‖e₀ ((frobAtEmb e₀ ^ (r₂.val - r₁.val)) (x : L)) - e₀ (x : L) ^ (p ^ (r₂.val - r₁.val))‖ < 1 :=
          frobAtEmb_pow_spec e₀ (r₂.val - r₁.val) x
        have h3 : ‖e₀ ((x : L) - (x : L) ^ (p ^ (r₂.val - r₁.val)))‖ < 1 := by
          have hsp : e₀ ((x : L) - (x : L) ^ (p ^ (r₂.val - r₁.val))) =
              -(e₀ ((frobAtEmb e₀ ^ (r₂.val - r₁.val)) (x : L) - (x : L))) +
                (e₀ ((frobAtEmb e₀ ^ (r₂.val - r₁.val)) (x : L)) - e₀ (x : L) ^ (p ^ (r₂.val - r₁.val))) := by
            rw [map_sub, map_sub, map_pow]; ring
          rw [hsp]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_neg]) h2)
        rw [mem_placeOfEmb]
        have h_coe : Ψ (((ringL x - ringL x ^ (p ^ (r₂.val - r₁.val)) : 𝓞 L') : L') : Ω) =
            e₀ ((x : L) - (x : L) ^ (p ^ (r₂.val - r₁.val))) := by
          rw [← hΨ_ι]; simp [ringL, map_sub, map_pow]; rfl
        change ‖Ψ (((ringL x - ringL x ^ (p ^ (r₂.val - r₁.val)) : 𝓞 L') : L') : Ω)‖ < 1
        rwa [h_coe]
      have hp_L' : (p : 𝓞 L') ∈ w_L.asIdeal :=
        hw_L.valuation_natCast_lt_one_iff.1 (hA_rat.valuation_natCast_lt_one_iff.2 (Ideal.subset_span rfl))
      have hdvd : fL ∣ r₂.val - r₁.val :=
        (w_L.inertiaDeg_dvd_iff_forall_pow_eq hp_L' (r₂.val - r₁.val)).2 h_pow_id
      have hzero : r₂.val - r₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      exact Fin.ext (by omega)
    have h_fL_le : fL ≤ I_in_D.index := by
      have := Fintype.card_le_of_injective _ hinj
      simpa [Subgroup.index, Nat.card_eq_fintype_card] using this
    have h_lag : Fintype.card I_in_D * I_in_D.index = Fintype.card (decompSubgroup e₀) := by
      have h1 := Subgroup.card_mul_index I_in_D
      simpa [Nat.card_eq_fintype_card] using h1
    have h_cardI : Fintype.card I_in_D = Fintype.card (inertiaSubgroup e₀) := by
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, inertiaSubgroup_le_decompSubgroup e₀ x.2⟩, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h_cardI, h_decomp_card] at h_lag
    have h_mul_le : Fintype.card (inertiaSubgroup e₀) * fL ≤ w_L.asIdeal.ramificationIdx ℤ * fL :=
      (Nat.mul_le_mul_left _ h_fL_le).trans_eq h_lag
    exact Nat.le_of_mul_le_mul_right h_mul_le hfL_pos
  have h_map_I_eq : (inertiaGroup Gal(Ω / ℚ) A).map resL = inertiaSubgroup e₀ := by
    have hle : (inertiaGroup Gal(Ω / ℚ) A).map resL ≤ inertiaSubgroup e₀ := by
      rintro _ ⟨g, hg, rfl⟩; exact hresL_mem_inertia g hg
    have hcard_le : Fintype.card (inertiaSubgroup e₀) ≤
        Fintype.card ((inertiaGroup Gal(Ω / ℚ) A).map resL) := by
      rw [h_map_I_card]; exact h_inertia_card_le
    exact Subgroup.eq_of_le_of_card_ge hle (by simpa [Nat.card_eq_fintype_card] using hcard_le)
  -- Also `frobCoset e₀ n` is the exact image of `{ g | IsFrob A (p ^ n) g }` under `resL`!
  have h_frobCoset_eq (gL : Gal(L / ℚ)) :
      gL ∈ frobCoset e₀ n ↔ ∃ g : Gal(Ω / ℚ), IsFrob A (p ^ n) g ∧ resL g = gL := by
    constructor
    · intro hgL
      obtain ⟨φ, hφ⟩ := hA_rat.exists_isFrob Gal(Ω / ℚ)
      rw [q_ratPlace hp.out] at hφ
      have hφn_mem : resL (φ ^ n) ∈ frobCoset e₀ n := hresL_isFrob_mem (φ ^ n) (hφ.pow n)
      have h_diff_I : gL * (resL (φ ^ n))⁻¹ ∈ inertiaSubgroup e₀ := by
        have h1 := (mem_frobCoset_iff_mul_inv_mem_inertia e₀ n gL).1 hgL
        have h2 := (mem_frobCoset_iff_mul_inv_mem_inertia e₀ n (resL (φ ^ n))).1 hφn_mem
        have hmul : gL * (resL (φ ^ n))⁻¹ =
            (gL * (frobAtEmb e₀ ^ n)⁻¹) * ((resL (φ ^ n)) * (frobAtEmb e₀ ^ n)⁻¹)⁻¹ := by group
        rw [hmul]
        exact (inertiaSubgroup e₀).mul_mem h1 ((inertiaSubgroup e₀).inv_mem h2)
      rw [← h_map_I_eq] at h_diff_I
      rcases h_diff_I with ⟨γ, hγI, hγ_eq⟩
      refine ⟨γ * φ ^ n, ?_, ?_⟩
      · have h1 := (hφ.pow n).mul_iff (q' := 1) (τ := (φ ^ n)⁻¹ * (γ * φ ^ n))
        have hconj : (φ ^ n)⁻¹ * (γ * φ ^ n) = (φ ^ n)⁻¹ * γ * φ ^ n := by group
        have h_in_I : (φ ^ n)⁻¹ * γ * φ ^ n ∈ inertiaGroup Gal(Ω / ℚ) A := by
          rw [mem_inertiaGroup_iff]
          have hsmul : (φ ^ n)⁻¹ • (A : ValuationSubring Ω) = (A : ValuationSubring Ω) :=
            (decompGroup Gal(Ω / ℚ) A).inv_mem ((hφ.pow n).mem_decompGroup)
          have hc := hγI.conj (φ ^ n)⁻¹
          simpa [hsmul, inv_inv] using hc
        have hmul_eq : φ ^ n * ((φ ^ n)⁻¹ * (γ * φ ^ n)) = γ * φ ^ n := by group
        rw [← hmul_eq]
        simpa [mul_one, hconj] using h1.2 h_in_I
      · rw [map_mul, hγ_eq, inv_mul_cancel_right]
    · rintro ⟨g, hg, rfl⟩
      exact hresL_isFrob_mem g hg
  -- Now prove all 3 conclusions directly from Core Lemmas 1 & 2!
  have h_part3 :
      Fintype.card (inertiaSubgroup e₀ ⊓ H_E : Subgroup Gal(L / ℚ)) *
          q.asIdeal.ramificationIdx ℤ = Fintype.card (inertiaSubgroup e₀) := by
    rw [← he_E_eq, ← relIndex_inertiaGroup_eq_ramificationIdx hA_rat U_E hw_E]
    have h_ind_eq :
        (inertiaSubgroup e₀ ⊓ H_E).relIndex (inertiaSubgroup e₀) =
          U_E.relIndex (inertiaGroup Gal(Ω / ℚ) A) := by
      let fI : inertiaGroup Gal(Ω / ℚ) A →* inertiaSubgroup e₀ :=
        { toFun := fun g ↦ ⟨resL g.1, hresL_mem_inertia g.1 g.2⟩
          map_one' := Subtype.ext (map_one resL)
          map_mul' := fun a b ↦ Subtype.ext (map_mul resL a.1 b.1) }
      have hfI_surj : Function.Surjective fI := by
        rintro ⟨y, hy⟩
        rw [← h_map_I_eq] at hy
        rcases hy with ⟨g, hg, rfl⟩
        exact ⟨⟨g, hg⟩, rfl⟩
      have h_comap : ((inertiaSubgroup e₀ ⊓ H_E).subgroupOf (inertiaSubgroup e₀)).comap fI =
          U_E.subgroupOf (inertiaGroup Gal(Ω / ℚ) A) := by
        ext ⟨g, hg⟩
        simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf, Subgroup.mem_inf, fI]
        change (resL g ∈ inertiaSubgroup e₀ ∧ resL g ∈ H_E) ↔ g ∈ U_E
        rw [hresL_mem_HE]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hresL_mem_inertia g hg, h⟩⟩
      change ((inertiaSubgroup e₀ ⊓ H_E).subgroupOf (inertiaSubgroup e₀)).index =
        (U_E.subgroupOf (inertiaGroup Gal(Ω / ℚ) A)).index
      rw [← h_comap, Subgroup.index_comap_of_surjective _ hfI_surj]
    have h_lag : Fintype.card ((inertiaSubgroup e₀ ⊓ H_E).subgroupOf (inertiaSubgroup e₀)) *
        (inertiaSubgroup e₀ ⊓ H_E).relIndex (inertiaSubgroup e₀) = Fintype.card (inertiaSubgroup e₀) := by
      have h1 := Subgroup.card_mul_index ((inertiaSubgroup e₀ ⊓ H_E).subgroupOf (inertiaSubgroup e₀))
      simpa [Subgroup.relIndex, Nat.card_eq_fintype_card] using h1
    have h_card_sub : Fintype.card ((inertiaSubgroup e₀ ⊓ H_E).subgroupOf (inertiaSubgroup e₀)) =
        Fintype.card (inertiaSubgroup e₀ ⊓ H_E : Subgroup Gal(L / ℚ)) := by
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h_card_sub, h_ind_eq] at h_lag
    exact h_lag
  have h_part1 : ((frobCoset e₀ n).filter (· ∈ H_E)).Nonempty ↔ q.asIdeal.inertiaDeg ℤ ∣ n := by
    rw [← hf_E_eq, ← exists_mem_isFrob_pow_iff_inertiaDeg_dvd hA_rat U_E hw_E n]
    constructor
    · rintro ⟨gL, hgL⟩
      rw [Finset.mem_filter] at hgL
      obtain ⟨g, hgf, rfl⟩ := (h_frobCoset_eq gL).1 hgL.1
      exact ⟨g, (hresL_mem_HE g).1 hgL.2, hgf⟩
    · rintro ⟨g, hgU, hgf⟩
      exact ⟨resL g, Finset.mem_filter.2 ⟨hresL_isFrob_mem g hgf, (hresL_mem_HE g).2 hgU⟩⟩
  refine ⟨h_part1, fun hdvd ↦ ?_, h_part3⟩
  obtain ⟨g₀, hg₀⟩ := h_part1.2 hdvd
  rw [Finset.mem_filter] at hg₀
  have h_eq_img : (frobCoset e₀ n).filter (· ∈ H_E) =
      (Finset.univ : Finset (inertiaSubgroup e₀ ⊓ H_E : Subgroup Gal(L / ℚ))).image
        (fun γ ↦ γ.1 * g₀) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hg_frob, hg_HE⟩
      have h_mul_I : g * g₀⁻¹ ∈ inertiaSubgroup e₀ := by
        have h1 := (mem_frobCoset_iff_mul_inv_mem_inertia e₀ n g).1 hg_frob
        have h2 := (mem_frobCoset_iff_mul_inv_mem_inertia e₀ n g₀).1 hg₀.1
        have hmul : g * g₀⁻¹ = (g * (frobAtEmb e₀ ^ n)⁻¹) * (g₀ * (frobAtEmb e₀ ^ n)⁻¹)⁻¹ := by group
        rw [hmul]
        exact (inertiaSubgroup e₀).mul_mem h1 ((inertiaSubgroup e₀).inv_mem h2)
      have h_mul_HE : g * g₀⁻¹ ∈ H_E := H_E.mul_mem hg_HE (H_E.inv_mem hg₀.2)
      exact ⟨⟨g * g₀⁻¹, h_mul_I, h_mul_HE⟩, Finset.mem_univ _, by simp⟩
    · rintro ⟨γ, -, rfl⟩
      refine ⟨?_, H_E.mul_mem γ.2.2 hg₀.2⟩
      rw [mem_frobCoset_iff_mul_inv_mem_inertia, mul_assoc]
      exact (inertiaSubgroup e₀).mul_mem γ.2.1 ((mem_frobCoset_iff_mul_inv_mem_inertia e₀ n g₀).1 hg₀.1)
  rw [h_eq_img, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (mul_right_cancel h)),
    Finset.card_univ, card_frobCoset]
  exact h_part3

end ProGaloisRamification

/-! ## §4. Unconditional all-prime inertia-averaged exit fraction `P.exitFraction` -/

section ExitFractionSection

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

namespace Parameters

/-- Any two `p`-adic embeddings of `L = galoisClosureC P.F` inducing the same place of
`L⁺ = maximalRealSubfield L` have the **exact same** `n`-th Frobenius coset `frobCoset φ n`
(for every prime `p`, including `p ∣ discr k`, `p = 2`, and `p = P.d`). -/
theorem frobCoset_eq_of_placeOfEmb_maxReal_eq (P : Parameters k) {p : ℕ} [hp : Fact p.Prime]
    {φ₁ φ₂ : galoisClosureC P.F →ₐ[ℚ] PadicAlgCl p} (n : ℕ)
    (hw : placeOfEmb (φ₁.comp (IsScalarTower.toAlgHom ℚ
        (NumberField.maximalRealSubfield (galoisClosureC P.F)) (galoisClosureC P.F))).toRingHom =
      placeOfEmb (φ₂.comp (IsScalarTower.toAlgHom ℚ
        (NumberField.maximalRealSubfield (galoisClosureC P.F)) (galoisClosureC P.F))).toRingHom) :
    frobCoset φ₁ n = frobCoset φ₂ n := by
  let L := galoisClosureC P.F
  let Lplus := NumberField.maximalRealSubfield L
  let incl : Lplus →ₐ[ℚ] L := IsScalarTower.toAlgHom ℚ Lplus L
  -- `φ₂ = φ₁ ∘ τ` for a unique `τ : Gal(L / ℚ)`.
  have h_exists_τ : ∃ τ : Gal(L / ℚ), φ₂ = φ₁.comp τ.toAlgHom := by
    let G_emb : Gal(L / ℚ) → (L →ₐ[ℚ] PadicAlgCl p) := fun σ ↦ φ₁.comp σ.toAlgHom
    have hG_bij : Function.Bijective G_emb := by
      have hinj : Function.Injective G_emb := fun σ₁ σ₂ h ↦
        AlgEquiv.ext fun x ↦ φ₁.injective (AlgHom.congr_fun h x)
      have hcard : Fintype.card Gal(L / ℚ) = Fintype.card (L →ₐ[ℚ] PadicAlgCl p) := by
        rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, AlgHom.card ℚ L (PadicAlgCl p)]
      exact (Fintype.bijective_iff_injective_and_card G_emb).2 ⟨hinj, hcard⟩
    obtain ⟨τ, hτ⟩ := hG_bij.2 φ₂
    exact ⟨τ, hτ.symm⟩
  obtain ⟨τ, rfl⟩ := h_exists_τ
  -- `placeOfEmb (φ₁ ∘ τ)` lies over the same place of `L⁺` as `placeOfEmb φ₁`, so
  -- `placeOfEmb (φ₁ ∘ τ) = placeOfEmb φ₁` or `placeOfEmb (φ₁ ∘ P.complexConjGal)`.
  let p₁ : FinPlace L := placeOfEmb φ₁.toRingHom
  let p₁c : FinPlace L := placeOfEmb (φ₁.comp P.complexConjGal.toAlgHom).toRingHom
  let p₂ : FinPlace L := placeOfEmb (φ₁.comp τ.toAlgHom).toRingHom
  have h_union : (p₂.asIdeal : Set (𝓞 L)) ⊆ (p₁.asIdeal : Set (𝓞 L)) ∪ (p₁c.asIdeal : Set (𝓞 L)) := by
    intro x hx
    by_contra hnot
    rcases not_or.1 hnot with ⟨hx₁, hx₁c⟩
    -- Form `N(x) = x * P.complexConjGal x ∈ 𝓞 L⁺`.
    have hNx_mem_Lplus : (x : L) * P.complexConjGal (x : L) ∈ Lplus := by
      intro ψ
      have h_real : star (((x : L) * P.complexConjGal (x : L) : L) : ℂ) =
          (((x : L) * P.complexConjGal (x : L) : L) : ℂ) := by
        simp [P.coe_complexConjGal, mul_comm]
      -- `ψ (N(x))` is real because `ψ` is `L.val ∘ γ` for some `γ : Gal(L / ℚ)` and `P.complexConjGal` is central!
      have h_exists_γ : ∃ γ : Gal(L / ℚ), ψ = (L.val.comp γ.toAlgHom).toRingHom := by
        let G_c : Gal(L / ℚ) → (L →ₐ[ℚ] ℂ) := fun σ ↦ L.val.comp σ.toAlgHom
        have hbij : Function.Bijective G_c := by
          have hinj : Function.Injective G_c := fun σ₁ σ₂ h ↦
            AlgEquiv.ext fun z ↦ L.val.injective (AlgHom.congr_fun h z)
          have hcard : Fintype.card Gal(L / ℚ) = Fintype.card (L →ₐ[ℚ] ℂ) := by
            rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, AlgHom.card ℚ L ℂ]
          exact (Fintype.bijective_iff_injective_and_card G_c).2 ⟨hinj, hcard⟩
        obtain ⟨γ, hγ⟩ := hbij.2 ψ.toRatAlgHom
        exact ⟨γ, by ext z; exact (AlgHom.congr_fun hγ z).symm⟩
      obtain ⟨γ, rfl⟩ := h_exists_γ
      have hcomm : P.complexConjGal (γ (x : L)) = γ (P.complexConjGal (x : L)) :=
        AlgEquiv.congr_fun (P.complexConjGal_mul_comm γ) (x : L)
      change star (γ ((x : L) * P.complexConjGal (x : L)) : ℂ) =
        (γ ((x : L) * P.complexConjGal (x : L)) : ℂ)
      rw [map_mul, Subalgebra.coe_mul, ← hcomm, P.coe_complexConjGal, star_mul', star_star, mul_comm]
    let y : 𝓞 Lplus := ⟨⟨(x : L) * P.complexConjGal (x : L), hNx_mem_Lplus⟩, by
      have hint : IsIntegral ℤ ((x : L) * P.complexConjGal (x : L)) :=
        mul_mem x.prop (x.prop.map P.complexConjGal.toRingHom.toIntAlgHom)
      exact (isIntegral_algebraMap_iff (A := Lplus) (B := L)).1 hint⟩
    have hy_in_2 : y ∈ (placeOfEmb ((φ₁.comp τ.toAlgHom).comp incl).toRingHom).asIdeal := by
      rw [mem_placeOfEmb]
      have hcomm : τ (P.complexConjGal (x : L)) = P.complexConjGal (τ (x : L)) :=
        (AlgEquiv.congr_fun (P.complexConjGal_mul_comm τ) (x : L)).symm
      change ‖φ₁ (τ ((x : L) * P.complexConjGal (x : L)))‖ < 1
      rw [map_mul, map_mul, norm_mul]
      have hlt : ‖φ₁ (τ (x : L))‖ < 1 := (mem_placeOfEmb (σ := (φ₁.comp τ.toAlgHom).toRingHom) x).1 hx
      have hle : ‖φ₁ (τ (P.complexConjGal (x : L)))‖ ≤ 1 := by
        let z : 𝓞 L := ⟨τ (P.complexConjGal (x : L)),
          (x.prop.map P.complexConjGal.toRingHom.toIntAlgHom).map τ.toRingHom.toIntAlgHom⟩
        exact norm_le_one_of_isIntegral (φ₁.toRingHom) z.prop
      calc ‖φ₁ (τ (x : L))‖ * ‖φ₁ (τ (P.complexConjGal (x : L)))‖
          ≤ ‖φ₁ (τ (x : L))‖ * 1 := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        _ = ‖φ₁ (τ (x : L))‖ := mul_one _
        _ < 1 := hlt
    rw [← hw] at hy_in_2
    rw [mem_placeOfEmb] at hy_in_2
    change ‖φ₁ ((x : L) * P.complexConjGal (x : L))‖ < 1 at hy_in_2
    rw [map_mul, norm_mul] at hy_in_2
    have h1 : 1 ≤ ‖φ₁ (x : L)‖ := not_lt.1 (fun h ↦ hx₁ ((mem_placeOfEmb (σ := φ₁.toRingHom) x).2 h))
    have h2 : 1 ≤ ‖φ₁ (P.complexConjGal (x : L))‖ :=
      not_lt.1 (fun h ↦ hx₁c ((mem_placeOfEmb (σ := (φ₁.comp P.complexConjGal.toAlgHom).toRingHom) x).2 h))
    have hprod : 1 ≤ ‖φ₁ (x : L)‖ * ‖φ₁ (P.complexConjGal (x : L))‖ := one_le_mul_of_one_le_of_one_le h1 h2
    linarith
  have h_eq_or : p₂ = p₁ ∨ p₂ = p₁c := by
    have h_or : p₂.asIdeal ≤ p₁.asIdeal ∨ p₂.asIdeal ≤ p₁c.asIdeal := by
      by_contra h
      push Not at h
      rcases IsConcreteLE.not_le_iff_exists.1 h.1 with ⟨a, ha2, ha1⟩
      rcases IsConcreteLE.not_le_iff_exists.1 h.2 with ⟨b, hb2, hb1c⟩
      have ha1c : a ∈ p₁c.asIdeal := (h_union ha2).resolve_left ha1
      have hb1 : b ∈ p₁.asIdeal := (h_union hb2).resolve_right hb1c
      rcases h_union (p₂.asIdeal.add_mem ha2 hb2) with hab1 | hab1c
      · exact ha1 (by simpa using p₁.asIdeal.sub_mem hab1 hb1)
      · exact hb1c (by simpa using p₁c.asIdeal.sub_mem hab1c ha1c)
    rcases h_or with hle | hle
    · left
      exact IsDedekindDomain.HeightOneSpectrum.ext
        (p₂.isMaximal.eq_of_le p₁.isPrime.ne_top hle)
    · right
      exact IsDedekindDomain.HeightOneSpectrum.ext
        (p₂.isMaximal.eq_of_le p₁c.isPrime.ne_top hle)
  rcases h_eq_or with h_eq | h_eq
  · have hτ : τ ∈ decompSubgroup φ₁ := (mem_decompSubgroup_iff_placeOfEmb_eq φ₁ τ).2 h_eq
    exact (frobCoset_comp_of_mem_decomp φ₁ hτ n).symm
  · have hc_sq : P.complexConjGal * P.complexConjGal = 1 := P.signFlipAut_sq (fun _ ↦ -1)
    have hc_inv : P.complexConjGal⁻¹ = P.complexConjGal := inv_eq_of_mul_eq_one_right hc_sq
    let h : Gal(L / ℚ) := P.complexConjGal * τ
    have hh_decomp : h ∈ decompSubgroup φ₁ := by
      rw [mem_decompSubgroup_iff_placeOfEmb_eq]
      have h_comp : φ₁.comp h.toAlgHom = (φ₁.comp P.complexConjGal.toAlgHom).comp τ.toAlgHom := rfl
      -- Check `placeOfEmb (φ₁ ∘ c ∘ τ) = placeOfEmb φ₁`: since `placeOfEmb (φ₁ ∘ τ) = placeOfEmb (φ₁ ∘ c)` and `c` is central & involutive!
      apply IsDedekindDomain.HeightOneSpectrum.ext
      ext x
      simp only [mem_placeOfEmb]
      have hcomm : P.complexConjGal (τ (x : L)) = τ (P.complexConjGal (x : L)) :=
        AlgEquiv.congr_fun (P.complexConjGal_mul_comm τ) (x : L)
      let y : 𝓞 L := ⟨P.complexConjGal (x : L), x.prop.map P.complexConjGal.toRingHom.toIntAlgHom⟩
      have hEq : y ∈ p₂.asIdeal ↔ y ∈ p₁c.asIdeal := by rw [h_eq]
      simp only [p₂, p₁c, mem_placeOfEmb] at hEq
      have hcc : P.complexConjGal (P.complexConjGal (x : L)) = (x : L) :=
        AlgEquiv.congr_fun hc_sq (x : L)
      change ‖φ₁ (P.complexConjGal (τ (x : L)))‖ < 1 ↔ ‖φ₁ (x : L)‖ < 1
      rw [hcomm]
      change ‖(φ₁.comp τ.toAlgHom).toRingHom (y : L)‖ < 1 ↔ ‖φ₁ (x : L)‖ < 1
      rw [hEq]
      change ‖φ₁ (P.complexConjGal (P.complexConjGal (x : L)))‖ < 1 ↔ ‖φ₁ (x : L)‖ < 1
      rw [hcc]
    have hτ_eq : τ = h * P.complexConjGal := by
      dsimp only [h]
      rw [P.complexConjGal_mul_comm, mul_assoc, hc_sq, mul_one]
    have h_comp_eq : φ₁.comp τ.toAlgHom = (φ₁.comp h.toAlgHom).comp P.complexConjGal.toAlgHom := by
      ext z; change φ₁ (τ z) = φ₁ (h (P.complexConjGal z)); rw [hτ_eq]; rfl
    rw [h_comp_eq]
    ext g
    rw [mem_frobCoset_comp_iff, hc_inv, ← P.complexConjGal_mul_comm, ← mul_assoc, hc_sq, one_mul,
      frobCoset_comp_of_mem_decomp φ₁ hh_decomp]

/-- **Inertia-averaged exit fraction `P.exitFractionAt p e ς w ∈ [0, 1]`** on finite places
`w : FinPlace (maximalRealSubfield (galoisClosureC P.F))`:
for `p.Prime`, `e ≠ 0`, and any `p`-adic embedding `φ : galoisClosureC P.F →ₐ[ℚ] PadicAlgCl p`
inducing `w` on `L⁺`, it is the fraction of `g ∈ frobCoset φ e` that invert the sign of
`Im(P.rootNegDelta ς)`. Independent of `φ` by `frobCoset_eq_of_placeOfEmb_maxReal_eq`, valid
uniformly at EVERY rational prime `p` (including `p ∣ discr k`, `p = 2`, and `p = P.d`). -/
def exitFractionAt (P : Parameters k) (p e : ℕ) (ς : InfinitePlace k)
    (w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F))) : ℝ :=
  if hpe : p.Prime ∧ e ≠ 0 then
    have : Fact p.Prime := ⟨hpe.1⟩
    let incl := IsScalarTower.toAlgHom ℚ
      (NumberField.maximalRealSubfield (galoisClosureC P.F)) (galoisClosureC P.F)
    if hφ : ∃ φ : galoisClosureC P.F →ₐ[ℚ] PadicAlgCl p,
        placeOfEmb (φ.comp incl).toRingHom = w then
      (((frobCoset hφ.choose e).filter fun g ↦
          ((g (P.rootNegDelta ς) : ℂ).im < 0)).card : ℝ) / ((frobCoset hφ.choose e).card : ℝ)
    else 0
  else 0

/-- The base-place exit fraction `P.exitFraction p e w := P.exitFractionAt p e P.basePlace w`. -/
def exitFraction (P : Parameters k) (p e : ℕ)
    (w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F))) : ℝ :=
  P.exitFractionAt p e P.basePlace w

lemma exitFractionAt_zero (P : Parameters k) (p : ℕ) (ς : InfinitePlace k)
    (w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F))) :
    P.exitFractionAt p 0 ς w = 0 := by
  simp [exitFractionAt]

lemma exitFractionAt_nonneg (P : Parameters k) (p e : ℕ) (ς : InfinitePlace k)
    (w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F))) :
    0 ≤ P.exitFractionAt p e ς w := by
  unfold exitFractionAt
  dsimp only
  split_ifs
  · positivity
  all_goals exact le_rfl

lemma exitFractionAt_le_one (P : Parameters k) (p e : ℕ) (ς : InfinitePlace k)
    (w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F))) :
    P.exitFractionAt p e ς w ≤ 1 := by
  unfold exitFractionAt
  dsimp only
  split_ifs with hpe hφ
  · have : Fact p.Prime := ⟨hpe.1⟩
    have hpos : (0 : ℝ) < ((frobCoset hφ.choose e).card : ℝ) := by
      exact_mod_cast card_frobCoset_pos hφ.choose e
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le _ _
  all_goals norm_num

lemma exitFraction_nonneg (P : Parameters k) (p e : ℕ)
    (w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F))) :
    0 ≤ P.exitFraction p e w :=
  P.exitFractionAt_nonneg p e P.basePlace w

lemma exitFraction_le_one (P : Parameters k) (p e : ℕ)
    (w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F))) :
    P.exitFraction p e w ≤ 1 :=
  P.exitFractionAt_le_one p e P.basePlace w

/-- Exact formula for `P.exitFractionAt` at any `p`-adic lift `φ` of `w` (all primes `p`,
including `p ∣ discr k`). -/
lemma exitFractionAt_eq_of_emb (P : Parameters k) {p : ℕ} [hp : Fact p.Prime]
    {e : ℕ} (he : e ≠ 0) (ς : InfinitePlace k)
    (φ : galoisClosureC P.F →ₐ[ℚ] PadicAlgCl p) :
    let incl := IsScalarTower.toAlgHom ℚ
      (NumberField.maximalRealSubfield (galoisClosureC P.F)) (galoisClosureC P.F)
    P.exitFractionAt p e ς (placeOfEmb (φ.comp incl).toRingHom) =
      (((frobCoset φ e).filter fun g ↦
          ((g (P.rootNegDelta ς) : ℂ).im < 0)).card : ℝ) / ((frobCoset φ e).card : ℝ) := by
  intro incl
  unfold exitFractionAt
  have hpe : p.Prime ∧ e ≠ 0 := ⟨hp.out, he⟩
  have hφ : ∃ φ' : galoisClosureC P.F →ₐ[ℚ] PadicAlgCl p,
      placeOfEmb (φ'.comp incl).toRingHom = placeOfEmb (φ.comp incl).toRingHom := ⟨φ, rfl⟩
  rw [dite_eq_left hpe, dite_eq_left hφ]
  have hcoset : frobCoset hφ.choose e = frobCoset φ e :=
    P.frobCoset_eq_of_placeOfEmb_maxReal_eq e hφ.choose_spec
  rw [hcoset]

/-- Exact ramification index and inertia degree of a prime `Q` of `P.F` lying over `q : FinPlace k`,
classified by `P.quadChar q.asIdeal ∈ {0, 1, -1}` (valid for EVERY prime `p`, including `p ∣ discr k`,
`p = 2`, and `p = P.d`). -/
private lemma quadChar_F_inertiaDeg_ramificationIdx (P : Parameters k) {p : ℕ} [hp : Fact p.Prime]
    {q : FinPlace k} {Q : FinPlace P.F} (hp_q : (p : 𝓞 k) ∈ q.asIdeal)
    (hQ_over : Q.asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F)) = q.asIdeal) :
    (P.quadChar q.asIdeal = 0 →
      Q.asIdeal.inertiaDeg ℤ = q.asIdeal.inertiaDeg ℤ ∧
      Q.asIdeal.ramificationIdx ℤ = 2 * q.asIdeal.ramificationIdx ℤ) ∧
    (P.quadChar q.asIdeal = 1 →
      Q.asIdeal.inertiaDeg ℤ = q.asIdeal.inertiaDeg ℤ ∧
      Q.asIdeal.ramificationIdx ℤ = q.asIdeal.ramificationIdx ℤ) ∧
    (P.quadChar q.asIdeal = -1 →
      Q.asIdeal.inertiaDeg ℤ = 2 * q.asIdeal.inertiaDeg ℤ ∧
      Q.asIdeal.ramificationIdx ℤ = q.asIdeal.ramificationIdx ℤ) := by
  let ι := algebraMap (𝓞 k) (𝓞 P.F)
  have hp_Q : (p : 𝓞 P.F) ∈ Q.asIdeal := by
    have h1 : ι (p : 𝓞 k) ∈ Q.asIdeal := by rwa [← Ideal.mem_comap, hQ_over]
    simpa [ι] using h1
  have : Q.asIdeal.LiesOver q.asIdeal := ⟨hQ_over.symm⟩
  have h_under_Z_q : q.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
    have hle : Ideal.span {(p : ℤ)} ≤ q.asIdeal.under ℤ :=
      (Ideal.span_singleton_le_iff_mem _).2 (by simpa using hp_q)
    exact (Ideal.IsMaximal.eq_of_le (PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.1 hp.out).irreducible)
      (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ q.asIdeal)) hle).symm
  have : q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨h_under_Z_q.symm⟩
  have h_under_Z_Q : Q.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
    have hle : Ideal.span {(p : ℤ)} ≤ Q.asIdeal.under ℤ :=
      (Ideal.span_singleton_le_iff_mem _).2 (by simpa using hp_Q)
    exact (Ideal.IsMaximal.eq_of_le (PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.1 hp.out).irreducible)
      (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ Q.asIdeal)) hle).symm
  have : Q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨h_under_Z_Q.symm⟩
  have h_tower : Q.asIdeal.ramificationIdx ℤ =
      q.asIdeal.ramificationIdx ℤ * Q.asIdeal.ramificationIdx (𝓞 k) :=
    Ideal.ramificationIdx_tower (R := ℤ) q.asIdeal Q.asIdeal
  have h_rel_e : Q.asIdeal.ramificationIdx (𝓞 k) =
      multiplicity Q.asIdeal (q.asIdeal.map ι) := by
    have hmap_ne : q.asIdeal.map ι ≠ ⊥ := by
      intro hbot
      have h1 : (p : 𝓞 P.F) ∈ (⊥ : Ideal (𝓞 P.F)) := by
        rw [← hbot]
        simpa [ι] using Ideal.mem_map_of_mem ι hp_q
      rw [Ideal.mem_bot] at h1
      exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) h1
    exact Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity q.asIdeal Q.asIdeal hmap_ne
  have h_q_norm_eq : (q.asIdeal.map ι).absNorm = q.q ^ 2 := P.absNorm_map_F q.asIdeal
  have hQ_not_unit : ¬IsUnit Q.asIdeal := fun hu ↦ Q.isPrime.ne_top (Ideal.isUnit_iff.1 hu)
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun hm1 ↦ ?_⟩
  · obtain ⟨w, hw⟩ := (P.quadChar_eq_zero_iff_ramified q).1 h0
    have hw_eq : w = Q := by
      have hle : w.asIdeal ^ 2 ≤ Q.asIdeal := by
        rw [← hw]; exact Ideal.map_le_iff_le_comap.2 hQ_over.symm.le
      have hle' : w.asIdeal ≤ Q.asIdeal := Q.isPrime.le_of_pow_le hle
      exact IsDedekindDomain.HeightOneSpectrum.ext (w.isMaximal.eq_of_le Q.isPrime.ne_top hle')
    rw [hw_eq] at hw
    have hQq : Q.q = q.q := by
      have hsq : Q.q ^ 2 = q.q ^ 2 := by
        rw [← h_q_norm_eq, hw, map_pow]
      nlinarith [Q.one_lt_q, q.one_lt_q]
    have hf : Q.asIdeal.inertiaDeg ℤ = q.asIdeal.inertiaDeg ℤ := by
      rw [Q.q_eq_pow_inertiaDeg hp_Q, q.q_eq_pow_inertiaDeg hp_q] at hQq
      exact Nat.pow_right_injective hp.out.one_lt hQq
    have he_rel : Q.asIdeal.ramificationIdx (𝓞 k) = 2 := by
      rw [h_rel_e, hw, multiplicity_pow_self Q.ne_bot hQ_not_unit]
    exact ⟨hf, by rw [h_tower, he_rel, mul_comm]⟩
  · obtain ⟨w₁, w₂, hne, hmul⟩ := (P.quadChar_eq_one_iff_splits q).1 h1
    have hle : w₁.asIdeal * w₂.asIdeal ≤ Q.asIdeal := by
      rw [← hmul]; exact Ideal.map_le_iff_le_comap.2 hQ_over.symm.le
    have hQ_eq : Q = w₁ ∨ Q = w₂ := by
      rcases Q.isPrime.mul_le.1 hle with h1' | h2'
      · left; exact (IsDedekindDomain.HeightOneSpectrum.ext (w₁.isMaximal.eq_of_le Q.isPrime.ne_top h1')).symm
      · right; exact (IsDedekindDomain.HeightOneSpectrum.ext (w₂.isMaximal.eq_of_le Q.isPrime.ne_top h2')).symm
    have h_other : ∃ Q' : FinPlace P.F, Q' ≠ Q ∧ q.asIdeal.map ι = Q.asIdeal * Q'.asIdeal := by
      rcases hQ_eq with rfl | rfl
      · exact ⟨w₂, hne.symm, hmul⟩
      · exact ⟨w₁, hne, by rw [hmul, mul_comm]⟩
    obtain ⟨Q', hQ'_ne, hmap_eq⟩ := h_other
    have hQq : Q.q = q.q :=
      (P.quadChar_ne_neg_one_iff_q_eq hQ_over).1 (by rw [h1]; norm_num)
    have hf : Q.asIdeal.inertiaDeg ℤ = q.asIdeal.inertiaDeg ℤ := by
      rw [Q.q_eq_pow_inertiaDeg hp_Q, q.q_eq_pow_inertiaDeg hp_q] at hQq
      exact Nat.pow_right_injective hp.out.one_lt hQq
    have he_rel : Q.asIdeal.ramificationIdx (𝓞 k) = 1 := by
      rw [h_rel_e, hmap_eq]
      have hndvd : ¬(Q.asIdeal ∣ Q'.asIdeal) := fun hdvd ↦
        hQ'_ne (IsDedekindDomain.HeightOneSpectrum.ext
          (Q'.isMaximal.eq_of_le Q.isPrime.ne_top (Ideal.le_of_dvd hdvd)))
      have hndvd2 : ¬(Q.asIdeal ^ 2 ∣ Q.asIdeal * Q'.asIdeal) := by
        intro hdvd
        rw [sq] at hdvd
        exact hndvd ((mul_dvd_mul_iff_left Q.ne_bot).1 hdvd)
      have hdvd1 : Q.asIdeal ^ 1 ∣ Q.asIdeal * Q'.asIdeal := by
        rw [pow_one]; exact dvd_mul_right _ _
      exact multiplicity_eq_of_dvd_of_not_dvd hdvd1 hndvd2
    exact ⟨hf, by rw [h_tower, he_rel, mul_one]⟩
  · have hprime : (q.asIdeal.map ι).IsPrime := (P.quadChar_eq_neg_one_iff_inert q).1 hm1
    have hmap_eq : q.asIdeal.map ι = Q.asIdeal := by
      have hle : q.asIdeal.map ι ≤ Q.asIdeal := Ideal.map_le_iff_le_comap.2 hQ_over.symm.le
      have hne : q.asIdeal.map ι ≠ ⊥ := by
        intro hbot
        have h1 : (p : 𝓞 P.F) ∈ (⊥ : Ideal (𝓞 P.F)) := by
          rw [← hbot]; simpa [ι] using Ideal.mem_map_of_mem ι hp_q
        rw [Ideal.mem_bot] at h1; exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) h1
      exact Ideal.IsMaximal.eq_of_le (hprime.isMaximal hne) Q.isPrime.ne_top hle
    have hQq : Q.q = q.q ^ 2 := by
      rw [← h_q_norm_eq, hmap_eq]
    have hf : Q.asIdeal.inertiaDeg ℤ = 2 * q.asIdeal.inertiaDeg ℤ := by
      rw [Q.q_eq_pow_inertiaDeg hp_Q, q.q_eq_pow_inertiaDeg hp_q, ← pow_mul, mul_comm] at hQq
      exact Nat.pow_right_injective hp.out.one_lt hQq
    have he_rel : Q.asIdeal.ramificationIdx (𝓞 k) = 1 := by
      rw [h_rel_e, hmap_eq]
      simpa using multiplicity_pow_self (n := 1) Q.ne_bot hQ_not_unit
    exact ⟨hf, by rw [h_tower, he_rel, mul_one]⟩

/-- **Unconditional all-prime averaging theorem for the inertia-averaged exit fraction:**
for EVERY totally real number field `k`, EVERY `P : Parameters k`, EVERY `p e : ℕ` (including
primes dividing `discr k`, `p = 2`, `p = P.d`, and non-primes), EVERY base real place
`ς : InfinitePlace k`, and EVERY `G : FinPlace k → ℝ`:
```
avgOverPrimesAbove L⁺ p (fun w ↦ P.exitFractionAt p e ς w * G (FinPlace.comap (P.toMaxReal ς) w)) =
  avgOverPrimesAbove k p (fun q ↦ P.localWeight q e * G q).
``` -/
theorem avgOverPrimesAbove_exitFractionAt_mul (P : Parameters k) (p e : ℕ)
    (ς : InfinitePlace k) (G : FinPlace k → ℝ) :
    avgOverPrimesAbove (NumberField.maximalRealSubfield (galoisClosureC P.F)) p
        (fun w ↦ P.exitFractionAt p e ς w * G (FinPlace.comap (P.toMaxReal ς) w)) =
      avgOverPrimesAbove k p (fun q ↦ P.localWeight q e * G q) := by
  set L := galoisClosureC P.F
  set Lplus := NumberField.maximalRealSubfield L
  by_cases hp_prime : p.Prime
  · have : Fact p.Prime := ⟨hp_prime⟩
    rcases eq_or_ne e 0 with rfl | he
    · simp [P.exitFractionAt_zero, P.localWeight_zero, avgOverPrimesAbove]
    · let incl : Lplus →ₐ[ℚ] L := IsScalarTower.toAlgHom ℚ Lplus L
      let inclK : k →ₐ[ℚ] L := P.galoisInclK.comp (toGaloisClosureC k ς.embedding)
      let e₀ : L →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
      have h_toMax : incl.toRingHom.comp (P.toMaxReal ς) = inclK.toRingHom := by
        ext a; rfl
      rw [avgOverPrimesAbove_eq_div_card_gal incl e₀,
        avgOverPrimesAbove_eq_div_card_gal inclK e₀]
      congr 1
      let wOf (σ : Gal(L / ℚ)) : FinPlace Lplus :=
        placeOfEmb ((e₀.comp σ.toAlgHom).comp incl).toRingHom
      let qOf (σ : Gal(L / ℚ)) : FinPlace k :=
        placeOfEmb ((e₀.comp σ.toAlgHom).comp inclK).toRingHom
      have hcomap (σ : Gal(L / ℚ)) : FinPlace.comap (P.toMaxReal ς) (wOf σ) = qOf σ := by
        apply IsDedekindDomain.HeightOneSpectrum.ext
        ext a
        simp only [FinPlace.mem_comap, wOf, qOf, mem_placeOfEmb]
        have h1 : incl (P.toMaxReal ς (a : k)) = inclK (a : k) := RingHom.congr_fun h_toMax (a : k)
        change ‖e₀ (σ (incl (P.toMaxReal ς (a : k))))‖ < 1 ↔ ‖e₀ (σ (inclK (a : k)))‖ < 1
        rw [h1]
      -- Rewrite each `P.exitFractionAt p e ς (wOf σ)` as an average over `g ∈ frobCoset e₀ e` via conjugation `h = σ⁻¹ * g * σ`.
      let exitInd (h : Gal(L / ℚ)) : ℝ :=
        if ((h (P.rootNegDelta ς) : ℂ).im < 0) then 1 else 0
      have h_ef_eq (σ : Gal(L / ℚ)) :
          P.exitFractionAt p e ς (wOf σ) =
            (∑ g ∈ frobCoset e₀ e, exitInd (σ⁻¹ * g * σ)) / ((frobCoset e₀ e).card : ℝ) := by
        rw [P.exitFractionAt_eq_of_emb he ς (e₀.comp σ.toAlgHom)]
        have h_img : frobCoset (e₀.comp σ.toAlgHom) e =
            (frobCoset e₀ e).image (fun g ↦ σ⁻¹ * g * σ) := by
          ext h
          simp only [mem_frobCoset_comp_iff, Finset.mem_image]
          constructor
          · intro hh; exact ⟨σ * h * σ⁻¹, hh, by group⟩
          · rintro ⟨g, hg, rfl⟩; simpa [mul_assoc] using hg
        have hinj : Function.Injective (fun g : Gal(L / ℚ) ↦ σ⁻¹ * g * σ) := fun a b h ↦ by
          have := mul_right_cancel h; exact mul_left_cancel this
        have hcard : (frobCoset (e₀.comp σ.toAlgHom) e).card = (frobCoset e₀ e).card := by
          rw [h_img, Finset.card_image_of_injective _ hinj]
        rw [hcard, h_img, Finset.filter_image, Finset.card_image_of_injective _ hinj,
          Finset.card_filter, Nat.cast_sum]
        congr 1
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        dsimp only [exitInd]
        split_ifs <;> simp
      -- Swap `∑ σ` and `∑ g ∈ frobCoset e₀ e`!
      have hN_pos : (0 : ℝ) < ((frobCoset e₀ e).card : ℝ) := by
        exact_mod_cast card_frobCoset_pos e₀ e
      have hN_ne : ((frobCoset e₀ e).card : ℝ) ≠ 0 := hN_pos.ne'
      calc ∑ σ : Gal(L / ℚ), P.exitFractionAt p e ς (wOf σ) * G (FinPlace.comap (P.toMaxReal ς) (wOf σ))
          = ∑ σ : Gal(L / ℚ),
              ((∑ g ∈ frobCoset e₀ e, exitInd (σ⁻¹ * g * σ)) / ((frobCoset e₀ e).card : ℝ)) * G (qOf σ) := by
            refine Finset.sum_congr rfl fun σ _ ↦ by rw [hcomap, h_ef_eq]
        _ = (∑ g ∈ frobCoset e₀ e, ∑ σ : Gal(L / ℚ), exitInd (σ⁻¹ * g * σ) * G (qOf σ)) /
              ((frobCoset e₀ e).card : ℝ) := by
            simp only [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
            rw [Finset.sum_comm]
        _ = (∑ σ : Gal(L / ℚ),
              (∑ g ∈ frobCoset e₀ e,
                (if P.galActPlace g (P.galActPlace σ ς) = P.galActPlace σ ς then
                  (if ((g (P.rootNegDelta (P.galActPlace σ ς)) : ℂ).im < 0) then (1 : ℝ) else 0)
                else (1 / 2 : ℝ))) * G (qOf σ)) /
              ((frobCoset e₀ e).card : ℝ) := by
            congr 1
            simp_rw [Finset.sum_mul]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            -- For fixed `g`, pair `σ` with `inv_g σ = s_{ψ₁} * σ` whenever `P.galActPlace g ψ₁ ≠ ψ₁`!
            let invG (σ : Gal(L / ℚ)) : Gal(L / ℚ) :=
              let ψ₁ := P.galActPlace σ ς
              if P.galActPlace g ψ₁ = ψ₁ then σ
              else P.signFlipAut (Function.update 1 ψ₁ (-1)) * σ
            have hinv_place (σ : Gal(L / ℚ)) : P.galActPlace (invG σ) ς = P.galActPlace σ ς := by
              dsimp only [invG]
              split_ifs
              · rfl
              · rw [P.galActPlace_mul, P.galActPlace_signFlipAut]
            have hinv_q (σ : Gal(L / ℚ)) : qOf (invG σ) = qOf σ := by
              apply IsDedekindDomain.HeightOneSpectrum.ext
              ext a
              simp only [qOf, mem_placeOfEmb]
              have h_emb : (invG σ) (inclK (a : k)) = σ (inclK (a : k)) := by
                apply Subtype.ext
                change ((invG σ) (P.galoisInclK (toGaloisClosureC k ς.embedding (a : k))) : ℂ) =
                  (σ (P.galoisInclK (toGaloisClosureC k ς.embedding (a : k))) : ℂ)
                rw [← P.galActPlace_embedding, ← P.galActPlace_embedding, hinv_place]
              change ‖e₀ ((invG σ) (inclK (a : k)))‖ < 1 ↔ ‖e₀ (σ (inclK (a : k)))‖ < 1
              rw [h_emb]
            have hinv_invol (σ : Gal(L / ℚ)) : invG (invG σ) = σ := by
              have hp1 := hinv_place σ
              dsimp only [invG]
              rw [hp1]
              split_ifs
              · rfl
              · rw [← mul_assoc, P.signFlipAut_sq, one_mul]
            have h_pair (σ : Gal(L / ℚ)) :
                exitInd (σ⁻¹ * g * σ) + exitInd ((invG σ)⁻¹ * g * (invG σ)) =
                  2 * (if P.galActPlace g (P.galActPlace σ ς) = P.galActPlace σ ς then
                    (if ((g (P.rootNegDelta (P.galActPlace σ ς)) : ℂ).im < 0) then (1 : ℝ) else 0)
                  else (1 / 2 : ℝ)) := by
              set ψ₁ := P.galActPlace σ ς
              by_cases hfix : P.galActPlace g ψ₁ = ψ₁
              · have h_inv_eq : invG σ = σ := by dsimp only [invG]; rw [ite_eq_left hfix]
                rw [h_inv_eq, ite_eq_left hfix]
                -- Show `(σ⁻¹ * g * σ) (r_ς)` has the SAME sign of `Im` as `g (r_{ψ₁})`!
                have h_g_r : g (P.rootNegDelta ψ₁) = P.rootNegDelta ψ₁ ∨
                    g (P.rootNegDelta ψ₁) = -P.rootNegDelta ψ₁ := by
                  simpa [hfix] using P.gal_rootNegDelta_eq_or_neg g ψ₁
                have h_same : ((σ⁻¹ * g * σ) (P.rootNegDelta ς) : ℂ).im < 0 ↔
                    (g (P.rootNegDelta ψ₁) : ℂ).im < 0 := by
                  rcases P.gal_rootNegDelta_eq_or_neg σ ς with hσ | hσ <;>
                    rcases h_g_r with hg | hg
                  · have h1 : (σ⁻¹ * g * σ) (P.rootNegDelta ς) = P.rootNegDelta ς := by
                      change σ⁻¹ (g (σ (P.rootNegDelta ς))) = P.rootNegDelta ς
                      rw [hσ, hg, ← hσ]; exact σ.symm_apply_apply _
                    rw [h1, hg]
                    have hp1 := P.rootNegDelta_im_pos ς
                    have hp2 := P.rootNegDelta_im_pos ψ₁
                    constructor <;> intro h <;> linarith
                  · have h1 : (σ⁻¹ * g * σ) (P.rootNegDelta ς) = -P.rootNegDelta ς := by
                      change σ⁻¹ (g (σ (P.rootNegDelta ς))) = -P.rootNegDelta ς
                      rw [hσ, hg, map_neg, ← hσ]; exact congrArg Neg.neg (σ.symm_apply_apply _)
                    rw [h1, hg]
                    have hp1 := P.rootNegDelta_im_pos ς
                    have hp2 := P.rootNegDelta_im_pos ψ₁
                    simp only [NegMemClass.coe_neg, Complex.neg_im, neg_lt_zero]
                    exact ⟨fun _ ↦ hp2, fun _ ↦ hp1⟩
                  · have h1 : (σ⁻¹ * g * σ) (P.rootNegDelta ς) = P.rootNegDelta ς := by
                      change σ⁻¹ (g (σ (P.rootNegDelta ς))) = P.rootNegDelta ς
                      rw [hσ, map_neg, hg, ← hσ]; exact σ.symm_apply_apply _
                    rw [h1, hg]
                    have hp1 := P.rootNegDelta_im_pos ς
                    have hp2 := P.rootNegDelta_im_pos ψ₁
                    constructor <;> intro h <;> linarith
                  · have h1 : (σ⁻¹ * g * σ) (P.rootNegDelta ς) = -P.rootNegDelta ς := by
                      change σ⁻¹ (g (σ (P.rootNegDelta ς))) = -P.rootNegDelta ς
                      rw [hσ, map_neg, hg, neg_neg]
                      have h_neg : σ (-P.rootNegDelta ς) = P.rootNegDelta ψ₁ := by rw [map_neg, hσ, neg_neg]
                      rw [← h_neg]; exact σ.symm_apply_apply _
                    rw [h1, hg]
                    have hp1 := P.rootNegDelta_im_pos ς
                    have hp2 := P.rootNegDelta_im_pos ψ₁
                    simp only [NegMemClass.coe_neg, Complex.neg_im, neg_lt_zero]
                    exact ⟨fun _ ↦ hp2, fun _ ↦ hp1⟩
                dsimp only [exitInd]
                simp only [h_same]; ring
              · rw [ite_eq_right hfix]
                set τ₀ : Gal(L / ℚ) := P.signFlipAut (Function.update 1 ψ₁ (-1))
                have h_inv_eq : invG σ = τ₀ * σ := by dsimp only [invG]; rw [ite_eq_right hfix]
                have hτ₀_inv : τ₀⁻¹ = τ₀ := inv_eq_of_mul_eq_one_right (P.signFlipAut_sq _)
                set ψ₂ := P.galActPlace g ψ₁
                have h_conj_neg : ((invG σ)⁻¹ * g * (invG σ)) (P.rootNegDelta ς) =
                    -((σ⁻¹ * g * σ) (P.rootNegDelta ς)) := by
                  rw [h_inv_eq, mul_inv_rev, hτ₀_inv]
                  change σ⁻¹ (τ₀ (g (τ₀ (σ (P.rootNegDelta ς))))) = -(σ⁻¹ (g (σ (P.rootNegDelta ς))))
                  have hτ_ψ₁ : τ₀ (P.rootNegDelta ψ₁) = -P.rootNegDelta ψ₁ := by
                    simpa [τ₀] using P.signFlipAut_rootNegDelta (Function.update 1 ψ₁ (-1)) ψ₁
                  have hτ_ψ₂ : τ₀ (P.rootNegDelta ψ₂) = P.rootNegDelta ψ₂ := by
                    have hne : ψ₂ ≠ ψ₁ := hfix
                    simpa [τ₀, Function.update_of_ne hne] using
                      P.signFlipAut_rootNegDelta (Function.update 1 ψ₁ (-1)) ψ₂
                  have hτ_g : τ₀ (g (P.rootNegDelta ψ₁)) = g (P.rootNegDelta ψ₁) := by
                    rcases P.gal_rootNegDelta_eq_or_neg g ψ₁ with h | h
                    · rw [h, hτ_ψ₂]
                    · rw [h, map_neg, hτ_ψ₂]
                  rcases P.gal_rootNegDelta_eq_or_neg σ ς with h | h
                  · rw [h, hτ_ψ₁, map_neg, map_neg, hτ_g, map_neg]
                  · rw [h, map_neg, hτ_ψ₁, neg_neg, hτ_g, map_neg, map_neg, neg_neg]
                have h_im_ne : (((σ⁻¹ * g * σ) (P.rootNegDelta ς) : ℂ)).im ≠ 0 := by
                  rcases P.gal_rootNegDelta_eq_or_neg (σ⁻¹ * g * σ) ς with h | h
                  · rw [h]; exact (P.rootNegDelta_im_pos _).ne'
                  · rw [h, NegMemClass.coe_neg, Complex.neg_im]; exact neg_ne_zero.2 (P.rootNegDelta_im_pos _).ne'
                dsimp only [exitInd]
                rw [h_conj_neg, NegMemClass.coe_neg, Complex.neg_im]
                split_ifs with h1 h2
                · linarith
                · norm_num
                · norm_num
                · exfalso; exact h_im_ne (by linarith)
            -- Sum `h_pair` over `σ : Gal(L / ℚ)` using the bijection `invG`!
            let eInv : Gal(L / ℚ) ≃ Gal(L / ℚ) :=
              { toFun := invG, invFun := invG, left_inv := hinv_invol, right_inv := hinv_invol }
            have h_sum_inv :
                ∑ σ : Gal(L / ℚ), exitInd ((invG σ)⁻¹ * g * (invG σ)) * G (qOf σ) =
                  ∑ σ : Gal(L / ℚ), exitInd (σ⁻¹ * g * σ) * G (qOf σ) := by
              conv_lhs =>
                arg 2; ext σ
                rw [← hinv_q σ]
              exact Equiv.sum_comp eInv (fun σ ↦ exitInd (σ⁻¹ * g * σ) * G (qOf σ))
            have h_two :
                2 * ∑ σ : Gal(L / ℚ), exitInd (σ⁻¹ * g * σ) * G (qOf σ) =
                  2 * ∑ σ : Gal(L / ℚ),
                    (if P.galActPlace g (P.galActPlace σ ς) = P.galActPlace σ ς then
                      (if ((g (P.rootNegDelta (P.galActPlace σ ς)) : ℂ).im < 0) then (1 : ℝ) else 0)
                    else (1 / 2 : ℝ)) * G (qOf σ) := by
              calc 2 * ∑ σ : Gal(L / ℚ), exitInd (σ⁻¹ * g * σ) * G (qOf σ)
                  = ∑ σ : Gal(L / ℚ), exitInd (σ⁻¹ * g * σ) * G (qOf σ) +
                      ∑ σ : Gal(L / ℚ), exitInd ((invG σ)⁻¹ * g * (invG σ)) * G (qOf σ) := by
                    rw [h_sum_inv, two_mul]
                _ = ∑ σ : Gal(L / ℚ), (exitInd (σ⁻¹ * g * σ) + exitInd ((invG σ)⁻¹ * g * (invG σ))) * G (qOf σ) := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun σ _ ↦ by ring
                _ = ∑ σ : Gal(L / ℚ),
                      (2 * (if P.galActPlace g (P.galActPlace σ ς) = P.galActPlace σ ς then
                        (if ((g (P.rootNegDelta (P.galActPlace σ ς)) : ℂ).im < 0) then (1 : ℝ) else 0)
                      else (1 / 2 : ℝ))) * G (qOf σ) := by
                    refine Finset.sum_congr rfl fun σ _ ↦ by rw [h_pair σ]
                _ = 2 * ∑ σ : Gal(L / ℚ),
                      (if P.galActPlace g (P.galActPlace σ ς) = P.galActPlace σ ς then
                        (if ((g (P.rootNegDelta (P.galActPlace σ ς)) : ℂ).im < 0) then (1 : ℝ) else 0)
                      else (1 / 2 : ℝ)) * G (qOf σ) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ by ring
            exact mul_left_cancel₀ two_ne_zero h_two
        _ = ∑ σ : Gal(L / ℚ), P.localWeight (qOf σ) e * G (qOf σ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [mul_div_right_comm]
            congr 1
            -- For fixed `σ` with `ψ₁ = P.galActPlace σ ς` and `q = qOf σ`, apply `frobCoset_inter_fixing_card`
            -- to `E = k` (embedded via `incl_{k, ψ₁}`) and `E = P.F` (embedded via `incl_{F, ψ₁}`)!
            set ψ₁ := P.galActPlace σ ς
            set q := qOf σ
            let inclK₁ : k →ₐ[ℚ] L := P.galoisInclK.comp (toGaloisClosureC k ψ₁.embedding)
            have hq_eq : q = placeOfEmb (e₀.comp inclK₁).toRingHom := by
              apply IsDedekindDomain.HeightOneSpectrum.ext
              ext a
              simp only [q, qOf, mem_placeOfEmb]
              have h1 : σ (inclK (a : k)) = inclK₁ (a : k) := by
                apply Subtype.ext
                exact (P.galActPlace_embedding σ ς (a : k)).symm
              change ‖e₀ (σ (inclK (a : k)))‖ < 1 ↔ ‖e₀ (inclK₁ (a : k))‖ < 1
              rw [h1]
            let Hk : Subgroup Gal(L / ℚ) :=
              { carrier := {g | ∀ x : k, g (inclK₁ x) = inclK₁ x}
                one_mem' := fun _ ↦ rfl
                mul_mem' := fun {a b} ha hb x ↦ by change a (b (inclK₁ x)) = inclK₁ x; rw [hb x, ha x]
                inv_mem' := fun {a} ha x ↦ by
                  change a.symm (inclK₁ x) = inclK₁ x
                  exact a.injective (by rw [AlgEquiv.apply_symm_apply, ha x]) }
            have hmem_Hk (g : Gal(L / ℚ)) : g ∈ Hk ↔ P.galActPlace g ψ₁ = ψ₁ := by
              constructor
              · intro hg
                conv_lhs => rw [← InfinitePlace.mk_embedding (P.galActPlace g ψ₁)]
                conv_rhs => rw [← InfinitePlace.mk_embedding ψ₁]
                congr 1; ext x
                have h1 : (g (inclK₁ x) : ℂ) = ψ₁.embedding x := congrArg ((↑) : L → ℂ) (hg x)
                exact (P.galActPlace_embedding g ψ₁ x).trans h1
              · intro hg x
                apply Subtype.ext
                have h2 := P.galActPlace_embedding g ψ₁ x
                rw [hg] at h2
                exact h2.symm
            -- Lift `ψ₁.embedding` to `i₀ : P.F →+* ℂ` with `i₀ P.rF = (P.rootNegDelta ψ₁ : ℂ)`.
            have h_exists_iF : ∃ i₀ : P.F →+* ℂ,
                i₀.comp (algebraMap k P.F) = ψ₁.embedding ∧ i₀ P.rF = (P.rootNegDelta ψ₁ : ℂ) := by
              let : Algebra k ℂ := ψ₁.embedding.toRatAlgHom.toAlgebra
              have : IsScalarTower ℚ k ℂ := .of_algebraMap_eq' ψ₁.embedding.toRatAlgHom.comp_algebraMap.symm
              let φ : P.F →ₐ[k] ℂ := IsAlgClosed.lift
              have hφ_k : φ.toRingHom.comp (algebraMap k P.F) = ψ₁.embedding := by
                ext a; exact φ.commutes a
              have hsq : (φ P.rF) ^ 2 = (P.rootNegDelta ψ₁ : ℂ) ^ 2 := by
                rw [← map_pow, P.rF_sq, map_neg]
                have h1 := congrArg ((↑) : L → ℂ) (P.rootNegDelta_sq ψ₁)
                rw [← Subalgebra.coe_pow, h1]
                change -(φ (algebraMap k P.F (P.δ : k))) = -(ψ₁.embedding (P.δ : k))
                rw [φ.commutes]; rfl
              rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
              · exact ⟨φ.toRingHom, hφ_k, h⟩
              · refine ⟨(starRingEnd ℂ).comp φ.toRingHom, ?_, ?_⟩
                · ext a
                  change starRingEnd ℂ (φ (algebraMap k P.F a)) = ψ₁.embedding a
                  rw [φ.commutes]
                  exact RingHom.congr_fun
                    (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal ψ₁.embedding)) a
                · change starRingEnd ℂ (φ P.rF) = (P.rootNegDelta ψ₁ : ℂ)
                  rw [h, map_neg]
                  change -star (P.rootNegDelta ψ₁ : ℂ) = (P.rootNegDelta ψ₁ : ℂ)
                  rw [← P.coe_complexConjGal]
                  have hc : P.complexConjGal (P.rootNegDelta ψ₁) = -P.rootNegDelta ψ₁ := by
                    simpa [complexConjGal] using P.signFlipAut_rootNegDelta (fun _ ↦ -1) ψ₁
                  rw [hc]; simp
            obtain ⟨i₀, hi₀_k, hi₀_rF⟩ := h_exists_iF
            let inclF₁ : P.F →ₐ[ℚ] L := toGaloisClosureC P.F i₀
            have hinclF_k (a : k) : inclF₁ (algebraMap k P.F a) = inclK₁ a := by
              apply Subtype.ext
              change i₀ (algebraMap k P.F a) = ψ₁.embedding a
              exact RingHom.congr_fun hi₀_k a
            have hinclF_rF : inclF₁ P.rF = P.rootNegDelta ψ₁ := Subtype.ext hi₀_rF
            let Q : FinPlace P.F := placeOfEmb (e₀.comp inclF₁).toRingHom
            have hQ_over : Q.asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F)) = q.asIdeal := by
              ext a
              rw [hq_eq, Ideal.mem_comap, mem_placeOfEmb, mem_placeOfEmb]
              change ‖e₀ (inclF₁ (algebraMap k P.F (a : k)))‖ < 1 ↔ ‖e₀ (inclK₁ (a : k))‖ < 1
              rw [hinclF_k]
            let HF : Subgroup Gal(L / ℚ) :=
              { carrier := {g | ∀ x : P.F, g (inclF₁ x) = inclF₁ x}
                one_mem' := fun _ ↦ rfl
                mul_mem' := fun {a b} ha hb x ↦ by change a (b (inclF₁ x)) = inclF₁ x; rw [hb x, ha x]
                inv_mem' := fun {a} ha x ↦ by
                  change a.symm (inclF₁ x) = inclF₁ x
                  exact a.injective (by rw [AlgEquiv.apply_symm_apply, ha x]) }
            have hmem_HF (g : Gal(L / ℚ)) : g ∈ HF ↔ g ∈ Hk ∧ g (P.rootNegDelta ψ₁) = P.rootNegDelta ψ₁ := by
              constructor
              · intro hg
                refine ⟨fun a ↦ ?_, by rw [← hinclF_rF]; exact hg P.rF⟩
                rw [← hinclF_k]; exact hg (algebraMap k P.F a)
              · rintro ⟨hgk, hgr⟩ x
                have hx : x ∈ Algebra.adjoin k ({P.rF} : Set P.F) := P.adjoin_rF_eq_top ▸ Algebra.mem_top
                refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
                · rintro _ rfl; rw [hinclF_rF]; exact hgr
                · intro a; rw [hinclF_k]; exact hgk a
                · intro _ _ _ _ ha hb; rw [map_add, map_add, ha, hb]
                · intro _ _ _ _ ha hb; rw [map_mul, map_mul, ha, hb]
            have hHF_le_Hk : HF ≤ Hk := fun g hg ↦ (hmem_HF g).1 hg |>.1
            -- Apply `frobCoset_inter_fixing_card` to `inclK₁` and `inclF₁`!
            have hHk_spec := frobCoset_inter_fixing_card e₀ inclK₁ e
            have hHF_spec := frobCoset_inter_fixing_card e₀ inclF₁ e
            -- Partition `frobCoset e₀ e` into `A = filter (· ∈ Hk)` and its complement `B = filter (· ∉ Hk)`,
            -- and partition `A` into `A₀ = filter (· ∈ HF)` (where `im > 0`, contrib `0`) and `A₁ = A \ A₀` (where `im < 0`, contrib `1`)!
            set S := frobCoset e₀ e
            set A := S.filter (· ∈ Hk)
            set A₀ := S.filter (· ∈ HF)
            have hA₀_sub : A₀ ⊆ A := fun g hg ↦ by
              rw [Finset.mem_filter] at hg ⊢; exact ⟨hg.1, hHF_le_Hk hg.2⟩
            have h_sum_eq :
                ∑ g ∈ S, (if P.galActPlace g ψ₁ = ψ₁ then
                    (if ((g (P.rootNegDelta ψ₁) : ℂ).im < 0) then (1 : ℝ) else 0)
                  else (1 / 2 : ℝ)) =
                ((S.card - A.card : ℕ) : ℝ) * (1 / 2 : ℝ) + ((A.card - A₀.card : ℕ) : ℝ) := by
              have h_split :
                  ∑ g ∈ S, (if P.galActPlace g ψ₁ = ψ₁ then
                      (if ((g (P.rootNegDelta ψ₁) : ℂ).im < 0) then (1 : ℝ) else 0)
                    else (1 / 2 : ℝ)) =
                  ∑ g ∈ A, (if ((g (P.rootNegDelta ψ₁) : ℂ).im < 0) then (1 : ℝ) else 0) +
                    ∑ g ∈ S.filter (· ∉ Hk), (1 / 2 : ℝ) := by
                rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ Hk)]
                congr 1
                · refine Finset.sum_congr rfl fun g hg ↦ ?_
                  rw [ite_eq_left ((hmem_Hk g).1 (Finset.mem_filter.1 hg).2)]
                · refine Finset.sum_congr rfl fun g hg ↦ ?_
                  rw [ite_eq_right (fun h ↦ (Finset.mem_filter.1 hg).2 ((hmem_Hk g).2 h))]
              rw [h_split]
              have h_comp_card : (S.filter (· ∉ Hk)).card = S.card - A.card := by
                have h_add : A.card + (S.filter (· ∉ Hk)).card = S.card := by
                  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not S S (· ∈ Hk)),
                    Finset.filter_union_filter_not_eq]
                omega
              have h_B : ∑ _g ∈ S.filter (· ∉ Hk), (1 / 2 : ℝ) = ((S.card - A.card : ℕ) : ℝ) * (1 / 2 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, h_comp_card]
              have h_A : ∑ g ∈ A, (if ((g (P.rootNegDelta ψ₁) : ℂ).im < 0) then (1 : ℝ) else 0) =
                  ((A.card - A₀.card : ℕ) : ℝ) := by
                have h_eq_sdiff : A.filter (fun g ↦ ((g (P.rootNegDelta ψ₁) : ℂ).im < 0)) = A \ A₀ := by
                  ext g
                  simp only [Finset.mem_filter, Finset.mem_sdiff, A, A₀]
                  constructor
                  · rintro ⟨⟨hgS, hgHk⟩, him⟩
                    refine ⟨⟨hgS, hgHk⟩, fun ⟨_, hgHF⟩ ↦ ?_⟩
                    have hfix := ((hmem_HF g).1 hgHF).2
                    rw [hfix] at him
                    linarith [P.rootNegDelta_im_pos ψ₁]
                  · rintro ⟨⟨hgS, hgHk⟩, hnot⟩
                    refine ⟨⟨hgS, hgHk⟩, ?_⟩
                    rcases P.gal_rootNegDelta_eq_or_neg g ψ₁ with h | h
                    · rw [(hmem_Hk g).1 hgHk] at h
                      exfalso; exact hnot ⟨hgS, (hmem_HF g).2 ⟨hgHk, h⟩⟩
                    · rw [(hmem_Hk g).1 hgHk] at h
                      rw [h, NegMemClass.coe_neg, Complex.neg_im, neg_lt_zero]
                      exact P.rootNegDelta_im_pos ψ₁
                rw [← Finset.sum_filter, h_eq_sdiff, Finset.sum_const, nsmul_eq_mul, mul_one,
                  Finset.card_sdiff_of_subset hA₀_sub]
              rw [h_A, h_B, add_comm]
            rw [h_sum_eq, Parameters.localWeight, ite_eq_right he]
            have hA_le_S : A.card ≤ S.card := Finset.card_filter_le _ _
            have hA₀_le_A : A₀.card ≤ A.card := Finset.card_le_card hA₀_sub
            have h_sub_S : ((S.card - A.card : ℕ) : ℝ) = (S.card : ℝ) - (A.card : ℝ) := Nat.cast_sub hA_le_S
            have h_sub_A : ((A.card - A₀.card : ℕ) : ℝ) = (A.card : ℝ) - (A₀.card : ℝ) := Nat.cast_sub hA₀_le_A
            rw [h_sub_S, h_sub_A]
            -- Simplify `((S - A) * (1/2) + (A - A₀)) / S = (1 + (A - 2 * A₀) / S) / 2`!
            have h_alg :
                (((S.card : ℝ) - (A.card : ℝ)) * (1 / 2 : ℝ) + ((A.card : ℝ) - (A₀.card : ℝ))) / (S.card : ℝ) =
                  (1 - (2 * (A₀.card : ℝ) - (A.card : ℝ)) / (S.card : ℝ)) / 2 := by
              field_simp [hN_ne]; ring
            rw [h_alg]
            -- Now evaluate `(2 * A₀.card - A.card) / S.card` in all cases!
            have hp_q : (p : 𝓞 k) ∈ q.asIdeal := by
              rw [hq_eq]; exact natCast_mem_placeOfEmb (σ := (e₀.comp inclK₁).toRingHom)
            have he_q_pos : (0 : ℝ) < (q.asIdeal.ramificationIdx ℤ : ℝ) := by
              exact_mod_cast q.asIdeal.ramificationIdx_pos ℤ
            have he_q_ne : (q.asIdeal.ramificationIdx ℤ : ℝ) ≠ 0 := he_q_pos.ne'
            by_cases hfd : q.asIdeal.inertiaDeg ℤ ∣ e
            · rw [ite_eq_left hfd]
              have hA_card : (A.card : ℝ) * (q.asIdeal.ramificationIdx ℤ : ℝ) = (S.card : ℝ) := by
                have h1 := hHk_spec.2.1 (by rwa [← hq_eq])
                rw [← hq_eq] at h1
                exact_mod_cast h1
              have hA_val : (A.card : ℝ) = (S.card : ℝ) / (q.asIdeal.ramificationIdx ℤ : ℝ) :=
                eq_div_of_mul_eq he_q_ne hA_card
              have h_qc := P.quadChar_F_inertiaDeg_ramificationIdx hp_q hQ_over
              rcases P.quadChar_prime_values q with h0 | h1 | hm1
              · -- `q` ramified in `P.F / k`: `f(Q) = f(q) ∣ e`, `e(Q) = 2 * e(q)`, so `2 * A₀ = A`!
                obtain ⟨hfQ, heQ⟩ := h_qc.1 h0
                have hA₀_card : (A₀.card : ℝ) * (2 * (q.asIdeal.ramificationIdx ℤ : ℝ)) = (S.card : ℝ) := by
                  have h1' := hHF_spec.2.1 (by rwa [hfQ])
                  rw [heQ] at h1'
                  exact_mod_cast h1'
                have h2A₀ : 2 * (A₀.card : ℝ) = (A.card : ℝ) := by
                  apply mul_right_cancel₀ he_q_ne
                  linarith
                have hpow0 : (P.quadChar q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ)).re = 0 := by
                  have hdiv_pos : e / q.asIdeal.inertiaDeg ℤ ≠ 0 := by
                    rcases hfd with ⟨m, hm⟩
                    have hm0 : m ≠ 0 := fun hm0 ↦ he (by simpa [hm0] using hm)
                    rw [hm, Nat.mul_div_cancel_left m (q.asIdeal.inertiaDeg_pos ℤ)]
                    exact hm0
                  rw [h0, zero_pow hdiv_pos, Complex.zero_re]
                rw [h2A₀, sub_self, zero_div, hpow0, zero_div]
              · -- `q` split in `P.F / k`: `f(Q) = f(q) ∣ e`, `e(Q) = e(q)`, so `A₀ = A`!
                obtain ⟨hfQ, heQ⟩ := h_qc.2.1 h1
                have hA₀_card : (A₀.card : ℝ) * (q.asIdeal.ramificationIdx ℤ : ℝ) = (S.card : ℝ) := by
                  have h1' := hHF_spec.2.1 (by rwa [hfQ])
                  rw [heQ] at h1'
                  exact_mod_cast h1'
                have hA₀_eq : (A₀.card : ℝ) = (A.card : ℝ) := mul_right_cancel₀ he_q_ne (hA₀_card.trans hA_card.symm)
                rw [hA₀_eq, h1, one_pow, Complex.one_re]
                have h_num : (2 * (A.card : ℝ) - (A.card : ℝ)) / (S.card : ℝ) =
                    1 / (q.asIdeal.ramificationIdx ℤ : ℝ) := by
                  rw [hA_val]; field_simp [hN_ne, he_q_ne]; ring
                rw [h_num]
              · -- `q` inert in `P.F / k`: `f(Q) = 2 * f(q)`, `e(Q) = e(q)`!
                obtain ⟨hfQ, heQ⟩ := h_qc.2.2 hm1
                rcases Nat.even_or_odd (e / q.asIdeal.inertiaDeg ℤ) with hev | hodd
                · -- `Even (e / f(q))` ⟹ `2 * f(q) ∣ e` ⟹ `A₀ = A`!
                  have hfQ_dvd : Q.asIdeal.inertiaDeg ℤ ∣ e := by
                    rw [hfQ]
                    rcases hev with ⟨m, hm⟩
                    have heq : q.asIdeal.inertiaDeg ℤ * (e / q.asIdeal.inertiaDeg ℤ) = e :=
                      Nat.mul_div_cancel' hfd
                    refine ⟨m, ?_⟩
                    rw [← heq, hm]; ring
                  have hA₀_card : (A₀.card : ℝ) * (q.asIdeal.ramificationIdx ℤ : ℝ) = (S.card : ℝ) := by
                    have h1' := hHF_spec.2.1 hfQ_dvd
                    rw [heQ] at h1'
                    exact_mod_cast h1'
                  have hA₀_eq : (A₀.card : ℝ) = (A.card : ℝ) := mul_right_cancel₀ he_q_ne (hA₀_card.trans hA_card.symm)
                  rw [hA₀_eq, hm1, hev.neg_one_pow, Complex.one_re]
                  have h_num : (2 * (A.card : ℝ) - (A.card : ℝ)) / (S.card : ℝ) =
                      1 / (q.asIdeal.ramificationIdx ℤ : ℝ) := by
                    rw [hA_val]; field_simp [hN_ne, he_q_ne]; ring
                  rw [h_num]
                · -- `Odd (e / f(q))` ⟹ `¬(2 * f(q) ∣ e)` ⟹ `A₀ = ∅`!
                  have hfQ_ndvd : ¬(Q.asIdeal.inertiaDeg ℤ ∣ e) := by
                    rw [hfQ]
                    rintro ⟨m, hm⟩
                    have hdiv : e / q.asIdeal.inertiaDeg ℤ = 2 * m := by
                      have : e = q.asIdeal.inertiaDeg ℤ * (2 * m) := by rw [hm]; ring
                      rw [this, Nat.mul_div_cancel_left _ (q.asIdeal.inertiaDeg_pos ℤ)]
                    have hev : Even (e / q.asIdeal.inertiaDeg ℤ) := ⟨m, by omega⟩
                    exact (Nat.not_even_iff_odd.2 hodd) hev
                  have hA₀_empty : A₀ = ∅ := by
                    by_contra hne
                    exact hfQ_ndvd (hHF_spec.1.1 (Finset.nonempty_iff_ne_empty.2 hne))
                  rw [hA₀_empty, Finset.card_empty, Nat.cast_zero, hm1, hodd.neg_one_pow,
                    Complex.neg_re, Complex.one_re]
                  have h_num : (2 * (0 : ℝ) - (A.card : ℝ)) / (S.card : ℝ) =
                      -(1 : ℝ) / (q.asIdeal.ramificationIdx ℤ : ℝ) := by
                    rw [hA_val]; field_simp [hN_ne, he_q_ne]; ring
                  rw [h_num]
            · rw [ite_eq_right hfd]
              have hA_empty : A = ∅ := by
                by_contra hne
                exact hfd (by rw [hq_eq]; exact hHk_spec.1.1 (Finset.nonempty_iff_ne_empty.2 hne))
              have hA₀_empty : A₀ = ∅ := Finset.subset_empty.1 (hA₀_sub.trans (by rw [hA_empty]))
              rw [hA_empty, hA₀_empty, Finset.card_empty, Nat.cast_zero]
              ring
  · simp [avgOverPrimesAbove, finPlacesAbove, hp_prime]

end Parameters


namespace Parameters

open NumberField Finset Ideal
open scoped Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Pointwise inertia-averaged Frobenius partner weight (`frobPartnerWeight := exitFractionAt`):**
unified across ALL rational primes `p` (including `p ∣ discr k`, `p = 2`, and `p = P.d`) via
`New.Parameters.exitFractionAt`. At every unramified prime `p ∤ discr k` it agrees identically with
`if P.quadChar q = 0 then 1/2 else if ((frobAtEmb φ ^ e)(P.rootNegDelta ς)).im < 0 then 1 else 0`
(`frobPartnerWeight_eq_of_emb`); at `p ∣ discr k` it gives the exact inertia-averaged exit fraction
(vanishing at every `F`-ordinary reading while still averaging identically to `P.localWeight q e`
over `w ∈ finPlacesAbove L⁺ p`). -/
def frobPartnerWeight (P : Parameters k) (p : ℕ)
    (w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F)))
    (e : ℕ) (ς : InfinitePlace k) : ℝ :=
  if p.Prime then P.exitFractionAt p e ς w else 0

lemma frobPartnerWeight_eq_exitFractionAt (P : Parameters k) (p : ℕ)
    (w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F)))
    (e : ℕ) (ς : InfinitePlace k) :
    P.frobPartnerWeight p w e ς = P.exitFractionAt p e ς w := by
  by_cases hp : p.Prime
  · simp [frobPartnerWeight, hp]
  · simp [frobPartnerWeight, exitFractionAt, hp]

lemma frobPartnerWeight_zero (P : Parameters k) (p : ℕ)
    (w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F)))
    (ς : InfinitePlace k) :
    P.frobPartnerWeight p w 0 ς = 0 := by
  rw [frobPartnerWeight_eq_exitFractionAt]
  exact P.exitFractionAt_zero p ς w

lemma frobPartnerWeight_nonneg (P : Parameters k) (p : ℕ)
    (w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F)))
    (e : ℕ) (ς : InfinitePlace k) :
    0 ≤ P.frobPartnerWeight p w e ς := by
  rw [frobPartnerWeight_eq_exitFractionAt]
  exact P.exitFractionAt_nonneg p e ς w

lemma frobPartnerWeight_le_one (P : Parameters k) (p : ℕ)
    (w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F)))
    (e : ℕ) (ς : InfinitePlace k) :
    P.frobPartnerWeight p w e ς ≤ 1 := by
  rw [frobPartnerWeight_eq_exitFractionAt]
  exact P.exitFractionAt_le_one p e ς w

/-- **Well-definedness of `P.frobPartnerWeight` across all `p`-adic lifts `φ` above `w`:**
for every prime `p` with `¬(p : ℤ) ∣ NumberField.discr k` (including BOTH `p = 2` and `p = P.d`),
every `e ≠ 0`, and every `φ : galoisClosureC P.F →ₐ[ℚ] PadicAlgCl p` inducing `w` on `L⁺`,
`P.frobPartnerWeight p w e ς` equals `1 / 2` if `P.quadChar q.asIdeal = 0`, and
`if ((frobAtEmb φ ^ e) (P.rootNegDelta ς) : ℂ).im < 0 then 1 else 0` otherwise. -/
lemma frobPartnerWeight_eq_of_emb (P : Parameters k) {p : ℕ} [hp : Fact p.Prime]
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k) {e : ℕ} (he : e ≠ 0) (ς : InfinitePlace k)
    (φ : galoisClosureC P.F →ₐ[ℚ] PadicAlgCl p) :
    let incl := IsScalarTower.toAlgHom ℚ
      (NumberField.maximalRealSubfield (galoisClosureC P.F)) (galoisClosureC P.F)
    let w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F)) :=
      placeOfEmb (φ.comp incl).toRingHom
    let q : FinPlace k := FinPlace.comap (P.toMaxReal ς) w
    P.frobPartnerWeight p w e ς =
      if P.quadChar q.asIdeal = 0 then 1 / 2
      else if ((frobAtEmb φ ^ e) (P.rootNegDelta ς) : ℂ).im < 0 then 1 else 0 := by
  intro incl w q
  rw [frobPartnerWeight_eq_exitFractionAt, P.exitFractionAt_eq_of_emb he ς φ]
  let L := galoisClosureC P.F
  set ς' : InfinitePlace k := P.galActPlace (frobAtEmb φ ^ e) ς
  let inclK' : k →ₐ[ℚ] L := P.galoisInclK.comp (toGaloisClosureC k ς'.embedding)
  have hq'_eq : placeOfEmb (φ.comp inclK').toRingHom = q := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext a
    rw [FinPlace.mem_comap, mem_placeOfEmb, mem_placeOfEmb]
    have hact : inclK' (a : k) = (frobAtEmb φ ^ e) (incl (P.toMaxReal ς (a : k))) := by
      apply Subtype.ext
      change ς'.embedding (a : k) =
        ((frobAtEmb φ ^ e) (P.galoisInclK (toGaloisClosureC k ς.embedding (a : k))) : ℂ)
      rw [P.galActPlace_embedding]
    change ‖φ (inclK' (a : k))‖ < 1 ↔ ‖φ (incl (P.toMaxReal ς (a : k)))‖ < 1
    rw [hact]
    let x : 𝓞 L := ⟨incl (P.toMaxReal ς (a : k)),
      a.2.map (incl.toRingHom.comp (P.toMaxReal ς)).toIntAlgHom⟩
    have hspec := frobAtEmb_pow_spec φ e x
    have hpow : ‖φ (x : L) ^ (p ^ e)‖ < 1 ↔ ‖φ (x : L)‖ < 1 := by
      rw [norm_pow]
      constructor
      · intro hlt; by_contra hge; push Not at hge
        exact (not_lt_of_ge (one_le_pow₀ hge)) hlt
      · intro hlt; exact pow_lt_one₀ (norm_nonneg _) hlt (pow_ne_zero e hp.out.ne_zero)
    change ‖φ ((frobAtEmb φ ^ e) (x : L))‖ < 1 ↔ ‖φ (x : L)‖ < 1
    rw [← hpow]
    constructor
    · intro hlt
      have hsplit : φ (x : L) ^ (p ^ e) = φ ((frobAtEmb φ ^ e) (x : L)) +
          -(φ ((frobAtEmb φ ^ e) (x : L)) - φ (x : L) ^ (p ^ e)) := by ring
      rw [hsplit]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt (by rwa [norm_neg]))
    · intro hlt
      have hsplit : φ ((frobAtEmb φ ^ e) (x : L)) =
          (φ ((frobAtEmb φ ^ e) (x : L)) - φ (x : L) ^ (p ^ e)) + φ (x : L) ^ (p ^ e) := by ring
      rw [hsplit]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hspec hlt)
  have hp_q : (p : 𝓞 k) ∈ q.asIdeal := by
    rw [← hq'_eq]; exact natCast_mem_placeOfEmb (σ := (φ.comp inclK').toRingHom)
  have hram_q : q.asIdeal.ramificationIdx ℤ = 1 :=
    ramificationIdx_eq_one_of_not_dvd_discr hp_discr hp_q
  obtain ⟨iF', hiF'_k, hiF'_rF⟩ := P.exists_emb_F_rootNegDelta ς'
  let inclF' : P.F →ₐ[ℚ] L := toGaloisClosureC P.F iF'
  let Q' : FinPlace P.F := placeOfEmb (φ.comp inclF').toRingHom
  have hQ'_over : Q'.asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F)) = q.asIdeal := by
    rw [← hq'_eq]
    apply Ideal.ext; intro a
    rw [Ideal.mem_comap, mem_placeOfEmb, mem_placeOfEmb]
    have hcomp : inclF' (algebraMap k P.F (a : k)) = inclK' (a : k) := by
      apply Subtype.ext
      change iF' (algebraMap k P.F (a : k)) = ς'.embedding (a : k)
      exact RingHom.congr_fun hiF'_k (a : k)
    change ‖φ (inclF' (algebraMap k P.F (a : k)))‖ < 1 ↔ ‖φ (inclK' (a : k))‖ < 1
    rw [hcomp]
  have h_qc := P.quadChar_F_inertiaDeg_ramificationIdx hp_q hQ'_over
  have hmem0 (g : Gal(L / ℚ)) : g ∈ frobCoset φ 0 ↔ g ∈ inertiaSubgroup φ := by
    rw [mem_frobCoset_iff_mul_inv_mem_inertia, pow_zero, inv_one, mul_one]
  have hI_fixes_k : ∀ γ ∈ inertiaSubgroup φ, ∀ a : k, γ (inclK' a) = inclK' a := by
    have hcard := (frobCoset_inter_fixing_card φ inclK' 0).2.1 (dvd_zero _)
    rw [hq'_eq, hram_q, mul_one] at hcard
    have hcard' : ((frobCoset φ 0).filter (fun g ↦ ∀ x : k, g (inclK' x) = inclK' x)).card =
        (frobCoset φ 0).card := by
      convert hcard using 2
    have hsub : (frobCoset φ 0).filter (fun g ↦ ∀ x : k, g (inclK' x) = inclK' x) =
        frobCoset φ 0 :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard'.ge
    intro γ hγ
    have hmem : γ ∈ (frobCoset φ 0).filter (fun g ↦ ∀ x : k, g (inclK' x) = inclK' x) := by
      rw [hsub]; exact (hmem0 γ).2 hγ
    exact (Finset.mem_filter.1 hmem).2
  have hfrob_root : (frobAtEmb φ ^ e) (P.rootNegDelta ς) = P.rootNegDelta ς' ∨
      (frobAtEmb φ ^ e) (P.rootNegDelta ς) = -P.rootNegDelta ς' :=
    P.gal_rootNegDelta_eq_or_neg (frobAtEmb φ ^ e) ς
  have hI_root (γ : Gal(L / ℚ)) (hγ : γ ∈ inertiaSubgroup φ) :
      γ (P.rootNegDelta ς') = P.rootNegDelta ς' ∨
        γ (P.rootNegDelta ς') = -P.rootNegDelta ς' := by
    have hrow : P.galActPlace γ ς' = ς' := by
      have hemb : (P.galActPlace γ ς').embedding = ς'.embedding := by
        ext a; rw [P.galActPlace_embedding]; exact congrArg ((↑) : L → ℂ) (hI_fixes_k γ hγ a)
      rw [← InfinitePlace.mk_embedding (P.galActPlace γ ς'), hemb, InfinitePlace.mk_embedding]
    simpa only [hrow] using P.gal_rootNegDelta_eq_or_neg γ ς'
  have hmem_fixF (γ : Gal(L / ℚ)) (hγ : γ ∈ inertiaSubgroup φ) :
      (∀ x : P.F, γ (inclF' x) = inclF' x) ↔ γ (P.rootNegDelta ς') = P.rootNegDelta ς' := by
    have hrF : inclF' P.rF = P.rootNegDelta ς' := Subtype.ext hiF'_rF
    constructor
    · intro h; rw [← hrF]; exact h P.rF
    · intro h x
      have hmem : x ∈ Algebra.adjoin k ({P.rF} : Set P.F) := by rw [P.adjoin_rF_eq_top]; trivial
      induction hmem using Algebra.adjoin_induction with
      | mem z hz => rcases Set.mem_singleton_iff.1 hz with rfl; rw [hrF]; exact h
      | algebraMap a =>
        have hcomp : inclF' (algebraMap k P.F a) = inclK' a :=
          Subtype.ext (RingHom.congr_fun hiF'_k a)
        rw [hcomp]; exact hI_fixes_k γ hγ a
      | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb]
      | mul _ _ _ _ ha hb => rw [map_mul, map_mul, ha, hb]
  by_cases hq0 : P.quadChar q.asIdeal = 0
  · rw [ite_eq_left hq0]
    have heQ : Q'.asIdeal.ramificationIdx ℤ = 2 := by rw [(h_qc.1 hq0).2, hram_q, mul_one]
    have hcardF := (frobCoset_inter_fixing_card φ inclF' 0).2.1 (dvd_zero _)
    change ((frobCoset φ 0).filter (fun g ↦ ∀ x : P.F, g (inclF' x) = inclF' x)).card *
        Q'.asIdeal.ramificationIdx ℤ = (frobCoset φ 0).card at hcardF
    rw [heQ] at hcardF
    set S₀ := (frobCoset φ 0).filter (fun g ↦ ∀ x : P.F, g (inclF' x) = inclF' x)
    set S₁ := (frobCoset φ 0).filter (fun g ↦ ¬∀ x : P.F, g (inclF' x) = inclF' x)
    have hS₁_card : S₁.card = S₀.card := by
      have hsum : S₀.card + S₁.card = (frobCoset φ 0).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
          Finset.filter_union_filter_not_eq]
      omega
    have hbij_card :
        ((frobCoset φ e).filter fun g ↦ ((g (P.rootNegDelta ς) : ℂ).im < 0)).card = S₀.card := by
      rcases hfrob_root with hf_pos | hf_neg
      · rw [← hS₁_card]
        refine Finset.card_bij (fun g _ ↦ g * (frobAtEmb φ ^ e)⁻¹) ?_ ?_ ?_
        · intro g hg
          obtain ⟨hg_cos, hg_lt⟩ := Finset.mem_filter.1 hg
          have hγ : g * (frobAtEmb φ ^ e)⁻¹ ∈ inertiaSubgroup φ :=
            (mem_frobCoset_iff_mul_inv_mem_inertia φ e g).1 hg_cos
          rw [Finset.mem_filter]
          refine ⟨(hmem0 _).2 hγ, fun hF ↦ ?_⟩
          have hfix := (hmem_fixF _ hγ).1 hF
          have hact : g (P.rootNegDelta ς) = P.rootNegDelta ς' := by
            have : (g * (frobAtEmb φ ^ e)⁻¹) ((frobAtEmb φ ^ e) (P.rootNegDelta ς)) =
                g (P.rootNegDelta ς) := by
              change g ((frobAtEmb φ ^ e).symm ((frobAtEmb φ ^ e) (P.rootNegDelta ς))) = _
              rw [(frobAtEmb φ ^ e).symm_apply_apply]
            rw [← this, hf_pos, hfix]
          rw [hact] at hg_lt
          linarith [P.rootNegDelta_im_pos ς']
        · intro a _ b _ hab; exact mul_right_cancel hab
        · intro γ hγ_mem
          obtain ⟨hγ_cos, hnotF⟩ := Finset.mem_filter.1 hγ_mem
          have hγ : γ ∈ inertiaSubgroup φ := (hmem0 γ).1 hγ_cos
          refine ⟨γ * frobAtEmb φ ^ e, ?_, by simp⟩
          rw [Finset.mem_filter]
          refine ⟨(mem_frobCoset_iff_mul_inv_mem_inertia φ e _).2 (by simpa using hγ), ?_⟩
          have hneg : γ (P.rootNegDelta ς') = -P.rootNegDelta ς' :=
            (hI_root γ hγ).resolve_left (fun h ↦ hnotF ((hmem_fixF γ hγ).2 h))
          change (γ ((frobAtEmb φ ^ e) (P.rootNegDelta ς)) : ℂ).im < 0
          rw [hf_pos, hneg, IntermediateField.coe_neg, Complex.neg_im]
          linarith [P.rootNegDelta_im_pos ς']
      · refine Finset.card_bij (fun g _ ↦ g * (frobAtEmb φ ^ e)⁻¹) ?_ ?_ ?_
        · intro g hg
          obtain ⟨hg_cos, hg_lt⟩ := Finset.mem_filter.1 hg
          have hγ : g * (frobAtEmb φ ^ e)⁻¹ ∈ inertiaSubgroup φ :=
            (mem_frobCoset_iff_mul_inv_mem_inertia φ e g).1 hg_cos
          rw [Finset.mem_filter]
          refine ⟨(hmem0 _).2 hγ, ?_⟩
          rw [hmem_fixF _ hγ]
          refine (hI_root _ hγ).resolve_right fun hneg ↦ ?_
          have hact : g (P.rootNegDelta ς) = P.rootNegDelta ς' := by
            have : (g * (frobAtEmb φ ^ e)⁻¹) ((frobAtEmb φ ^ e) (P.rootNegDelta ς)) =
                g (P.rootNegDelta ς) := by
              change g ((frobAtEmb φ ^ e).symm ((frobAtEmb φ ^ e) (P.rootNegDelta ς))) = _
              rw [(frobAtEmb φ ^ e).symm_apply_apply]
            rw [← this, hf_neg, map_neg, hneg, neg_neg]
          rw [hact] at hg_lt
          linarith [P.rootNegDelta_im_pos ς']
        · intro a _ b _ hab; exact mul_right_cancel hab
        · intro γ hγ_mem
          obtain ⟨hγ_cos, hF⟩ := Finset.mem_filter.1 hγ_mem
          have hγ : γ ∈ inertiaSubgroup φ := (hmem0 γ).1 hγ_cos
          refine ⟨γ * frobAtEmb φ ^ e, ?_, by simp⟩
          rw [Finset.mem_filter]
          refine ⟨(mem_frobCoset_iff_mul_inv_mem_inertia φ e _).2 (by simpa using hγ), ?_⟩
          have hfix : γ (P.rootNegDelta ς') = P.rootNegDelta ς' := (hmem_fixF γ hγ).1 hF
          change (γ ((frobAtEmb φ ^ e) (P.rootNegDelta ς)) : ℂ).im < 0
          rw [hf_neg, map_neg, hfix, IntermediateField.coe_neg, Complex.neg_im]
          linarith [P.rootNegDelta_im_pos ς']
    have hcard_eq : (frobCoset φ e).card = S₀.card * 2 := by
      rw [card_frobCoset, ← card_frobCoset φ 0, hcardF]
    have hS₀_pos : (0 : ℝ) < (S₀.card : ℝ) := by
      have hpos : 0 < (frobCoset φ e).card := card_frobCoset_pos φ e
      exact Nat.cast_pos.2 (by omega)
    rw [hbij_card, hcard_eq]
    push_cast
    field_simp [hS₀_pos.ne']
  · rw [ite_eq_right hq0]
    have heQ : Q'.asIdeal.ramificationIdx ℤ = 1 := by
      rcases P.quadChar_prime_values q with h0 | h1 | hm1
      · exact absurd h0 hq0
      · rw [(h_qc.2.1 h1).2, hram_q]
      · rw [(h_qc.2.2 hm1).2, hram_q]
    have hcardF := (frobCoset_inter_fixing_card φ inclF' 0).2.1 (dvd_zero _)
    change ((frobCoset φ 0).filter (fun g ↦ ∀ x : P.F, g (inclF' x) = inclF' x)).card *
        Q'.asIdeal.ramificationIdx ℤ = (frobCoset φ 0).card at hcardF
    rw [heQ, mul_one] at hcardF
    have hsub : (frobCoset φ 0).filter (fun g ↦ ∀ x : P.F, g (inclF' x) = inclF' x) =
        frobCoset φ 0 :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcardF.ge
    have hall_eq : ∀ g ∈ frobCoset φ e,
        g (P.rootNegDelta ς) = (frobAtEmb φ ^ e) (P.rootNegDelta ς) := by
      intro g hg
      have hγ := (mem_frobCoset_iff_mul_inv_mem_inertia φ e g).1 hg
      have hF : ∀ x : P.F, (g * (frobAtEmb φ ^ e)⁻¹) (inclF' x) = inclF' x := by
        have hmem : g * (frobAtEmb φ ^ e)⁻¹ ∈
            (frobCoset φ 0).filter (fun h ↦ ∀ x : P.F, h (inclF' x) = inclF' x) := by
          rw [hsub]; exact (hmem0 _).2 hγ
        exact (Finset.mem_filter.1 hmem).2
      have hfix := (hmem_fixF _ hγ).1 hF
      have hback : (g * (frobAtEmb φ ^ e)⁻¹) ((frobAtEmb φ ^ e) (P.rootNegDelta ς)) =
          g (P.rootNegDelta ς) := by
        change g ((frobAtEmb φ ^ e).symm ((frobAtEmb φ ^ e) (P.rootNegDelta ς))) = _
        rw [(frobAtEmb φ ^ e).symm_apply_apply]
      rw [← hback]
      rcases hfrob_root with hf_pos | hf_neg
      · rw [hf_pos, hfix]
      · rw [hf_neg, map_neg, hfix]
    have hpos_card : (0 : ℝ) < ((frobCoset φ e).card : ℝ) :=
      Nat.cast_pos.2 (card_frobCoset_pos φ e)
    by_cases hlt : (((frobAtEmb φ ^ e) (P.rootNegDelta ς) : ℂ).im < 0)
    · rw [ite_eq_left hlt]
      have hfil : (frobCoset φ e).filter (fun g ↦ ((g (P.rootNegDelta ς) : ℂ).im < 0)) =
          frobCoset φ e :=
        Finset.filter_true_of_mem fun g hg ↦ by rwa [hall_eq g hg]
      rw [hfil, div_self hpos_card.ne']
    · rw [ite_eq_right hlt]
      have hfil : (frobCoset φ e).filter (fun g ↦ ((g (P.rootNegDelta ς) : ℂ).im < 0)) = ∅ :=
        Finset.filter_false_of_mem fun g hg ↦ by rwa [hall_eq g hg]
      rw [hfil, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Direct evaluation of `P.frobPartnerWeight` at the canonical place
`primeBelow (realPlaceGaloisClosureC P.F)` for any `[PadicPlace p]`. -/
lemma frobPartnerWeight_primeBelow (P : Parameters k) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k) {e : ℕ} (he : e ≠ 0) (ς : InfinitePlace k) :
    P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e ς =
      if P.quadChar (primeBelow ς (p := p)).asIdeal = 0 then 1 / 2
      else if ((frobAtGal (galoisClosureC P.F) ^ e) (P.rootNegDelta ς) : ℂ).im < 0 then 1 else 0 := by
  let incl := IsScalarTower.toAlgHom ℚ
    (NumberField.maximalRealSubfield (galoisClosureC P.F)) (galoisClosureC P.F)
  let φ : galoisClosureC P.F →ₐ[ℚ] PadicAlgCl p := padicEmbOfPlace (galoisClosureC P.F)
  have hw_eq : placeOfEmb (φ.comp incl).toRingHom =
      primeBelow (realPlaceGaloisClosureC P.F) (p := p) := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext x
    rw [mem_placeOfEmb]
    change ‖φ ((x : NumberField.maximalRealSubfield (galoisClosureC P.F)) : galoisClosureC P.F)‖ < 1 ↔
      ‖ιₚ ((realPlaceGaloisClosureC P.F).embedding x)‖ < 1
    rw [realPlaceGaloisClosureC_embedding, ← algebraMap_padicEmbOfPlace, norm_algebraMap']
  have hq_eq : FinPlace.comap (P.toMaxReal ς) (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) =
      primeBelow ς (p := p) := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext a
    rw [FinPlace.mem_comap]
    change ‖ιₚ ((realPlaceGaloisClosureC P.F).embedding (P.toMaxReal ς (a : k)))‖ < 1 ↔
      ‖ιₚ (ς.embedding (a : k))‖ < 1
    rw [realPlaceGaloisClosureC_embedding]
    rfl
  have h_res := P.frobPartnerWeight_eq_of_emb hp_discr he ς φ
  dsimp only at h_res
  rw [hw_eq, hq_eq] at h_res
  exact h_res

/-- **Exact all-reading Frobenius-pattern averaging (`avgOverPrimesAbove_frobPartnerWeight_mul`):**
unconditionally for every totally real `k`, every `P : Parameters k`, every `p e : ℕ` (including
primes dividing `discr k`, `p = 2`, `p = P.d`, and non-primes), every base real place
`ς : InfinitePlace k`, and every `F : FinPlace k → ℝ`:
```
avgOverPrimesAbove L⁺ p (fun w ↦ P.frobPartnerWeight p w e ς * F (FinPlace.comap (P.toMaxReal ς) w)) =
  avgOverPrimesAbove k p (fun q ↦ P.localWeight q e * F q)
```
where `L⁺ = NumberField.maximalRealSubfield (galoisClosureC P.F)`. -/
theorem avgOverPrimesAbove_frobPartnerWeight_mul (P : Parameters k) (p e : ℕ)
    (ς : InfinitePlace k) (F : FinPlace k → ℝ) :
    avgOverPrimesAbove (NumberField.maximalRealSubfield (galoisClosureC P.F)) p
        (fun w ↦ P.frobPartnerWeight p w e ς * F (FinPlace.comap (P.toMaxReal ς) w)) =
      avgOverPrimesAbove k p (fun q ↦ P.localWeight q e * F q) := by
  simp_rw [P.frobPartnerWeight_eq_exitFractionAt]
  exact P.avgOverPrimesAbove_exitFractionAt_mul p e ς F

/-- Whenever a rational prime `p` splits completely in `P.F`, `P.frobPartnerWeight p w e ς = 0`
for every `w ∈ finPlacesAbove L⁺ p`, `e : ℕ`, and `ς : InfinitePlace k`. -/
lemma frobPartnerWeight_eq_zero_of_splitsCompletely (P : Parameters k) {p : ℕ} (hp : p.Prime)
    (h_spl : SplitsCompletely P.F p)
    {w : FinPlace (NumberField.maximalRealSubfield (galoisClosureC P.F))}
    (hw : w ∈ finPlacesAbove (NumberField.maximalRealSubfield (galoisClosureC P.F)) p)
    (e : ℕ) (ς : InfinitePlace k) :
    P.frobPartnerWeight p w e ς = 0 := by
  let Lplus := NumberField.maximalRealSubfield (galoisClosureC P.F)
  have havg : avgOverPrimesAbove Lplus p (fun w' ↦ P.frobPartnerWeight p w' e ς * 1) = 0 := by
    rw [P.avgOverPrimesAbove_frobPartnerWeight_mul p e ς (fun _ ↦ 1)]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    dsimp only
    rw [P.localWeight_eq_zero_of_splitsCompletely hp h_spl hq e, zero_mul, mul_zero]
  have hterm : ((w.localDeg : ℝ) / Module.finrank ℚ Lplus) * (P.frobPartnerWeight p w e ς * 1) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun w' _ ↦
      mul_nonneg (by positivity) (by dsimp only; rw [mul_one]; exact P.frobPartnerWeight_nonneg p w' e ς)).1
      havg w hw
  have hwt_pos : (0 : ℝ) < (w.localDeg : ℝ) / Module.finrank ℚ Lplus :=
    div_pos (Nat.cast_pos.2 (mul_pos (w.asIdeal.ramificationIdx_pos ℤ) (w.asIdeal.inertiaDeg_pos ℤ)))
      (Nat.cast_pos.2 Module.finrank_pos)
  simpa [mul_one] using (mul_eq_zero.1 hterm).resolve_left hwt_pos.ne'

/-- **All-reading `tsum` Frobenius-pattern averaging:** for any summable family `g : FinPlace k → ℕ → ℝ`
above `p`, averaging `∑' e, P.frobPartnerWeight p w e ς * g (comap w) e` over `w ∣ p` in `L⁺` equals
`avgOverPrimesAbove k p (fun q ↦ ∑' e, P.localWeight q e * g q e)`. -/
theorem avgOverPrimesAbove_tsum_frobPartnerWeight_mul (P : Parameters k) (p : ℕ)
    (ς : InfinitePlace k) (g : FinPlace k → ℕ → ℝ)
    (hg : ∀ q ∈ finPlacesAbove k p, Summable (fun e ↦ ‖g q e‖)) :
    avgOverPrimesAbove (NumberField.maximalRealSubfield (galoisClosureC P.F)) p
        (fun w ↦ ∑' e : ℕ, P.frobPartnerWeight p w e ς * g (FinPlace.comap (P.toMaxReal ς) w) e) =
      avgOverPrimesAbove k p (fun q ↦ ∑' e : ℕ, P.localWeight q e * g q e) := by
  set Lplus := NumberField.maximalRealSubfield (galoisClosureC P.F)
  by_cases hp : p.Prime
  · have h_sum_w (w : FinPlace Lplus) (hw : w ∈ finPlacesAbove Lplus p) :
        Summable (fun e : ℕ ↦ ((w.localDeg : ℝ) / Module.finrank ℚ Lplus) *
          (P.frobPartnerWeight p w e ς * g (FinPlace.comap (P.toMaxReal ς) w) e)) := by
      have hq : FinPlace.comap (P.toMaxReal ς) w ∈ finPlacesAbove k p := by
        rw [mem_finPlacesAbove_iff hp] at hw ⊢
        rw [FinPlace.mem_comap]
        simpa using hw
      refine Summable.mul_left _ (Summable.of_norm_bounded (hg _ hq) fun e ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (P.frobPartnerWeight_nonneg p w e ς)]
      exact mul_le_of_le_one_left (norm_nonneg _) (P.frobPartnerWeight_le_one p w e ς)
    have h_sum_q (q : FinPlace k) (hq : q ∈ finPlacesAbove k p) :
        Summable (fun e : ℕ ↦ ((q.localDeg : ℝ) / Module.finrank ℚ k) *
          (P.localWeight q e * g q e)) := by
      refine Summable.mul_left _ (Summable.of_norm_bounded (hg q hq) fun e ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (P.localWeight_nonneg q e)]
      exact mul_le_of_le_one_left (norm_nonneg _) (P.localWeight_le_one q e)
    calc avgOverPrimesAbove Lplus p
            (fun w ↦ ∑' e : ℕ, P.frobPartnerWeight p w e ς * g (FinPlace.comap (P.toMaxReal ς) w) e)
        = ∑ w ∈ finPlacesAbove Lplus p, ∑' e : ℕ,
            ((w.localDeg : ℝ) / Module.finrank ℚ Lplus) *
              (P.frobPartnerWeight p w e ς * g (FinPlace.comap (P.toMaxReal ς) w) e) := by
          simp only [avgOverPrimesAbove, tsum_mul_left]
      _ = ∑' e : ℕ, avgOverPrimesAbove Lplus p
            (fun w ↦ P.frobPartnerWeight p w e ς * g (FinPlace.comap (P.toMaxReal ς) w) e) :=
          (Summable.tsum_finsetSum h_sum_w).symm
      _ = ∑' e : ℕ, avgOverPrimesAbove k p (fun q ↦ P.localWeight q e * g q e) :=
          tsum_congr fun e ↦ P.avgOverPrimesAbove_frobPartnerWeight_mul p e ς (fun q ↦ g q e)
      _ = ∑ q ∈ finPlacesAbove k p, ∑' e : ℕ,
            ((q.localDeg : ℝ) / Module.finrank ℚ k) * (P.localWeight q e * g q e) :=
          Summable.tsum_finsetSum h_sum_q
      _ = avgOverPrimesAbove k p (fun q ↦ ∑' e : ℕ, P.localWeight q e * g q e) := by
          simp only [avgOverPrimesAbove, tsum_mul_left]
  · simp [avgOverPrimesAbove, finPlacesAbove, hp]

end Parameters

end ExitFractionSection

end New

end
