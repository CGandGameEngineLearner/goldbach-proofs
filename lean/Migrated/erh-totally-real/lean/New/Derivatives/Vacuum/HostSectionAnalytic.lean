import New.Derivatives.Vacuum.RelativeThetaUpper
import Lib.Shimura.GoodReduction.GaussSums

/-!
# A theta function of the host field exists for every totally real base

For `P : New.Parameters k` over any totally real field `k`, the host field is `P.F = k(√-δ)`, a CM
field with the CM type `P.hostEmb ρ`, `ρ` a real place of `k`. This file proves that a host theta
section `ERH.HostSection P b₀` exists for some `b₀ ≠ 0` (`ERH.exists_hostSection`), by the classical
construction: the image of `b₀ 𝓞 P.F` in Fock's coordinates is a lattice of full rank, the standard
Hermitian form has an integral Riemann form on it, so with the canonical multiplier of
`β = (1 + √-δ) / 2` it is a positive Appell–Humbert datum, and such a datum has theta functions
without a common zero in degree four.

## Main results

* `New.Parameters.exists_eq_hostEmb_or_conj`: every complex embedding of `P.F` is `P.hostEmb ρ` or
  its complex conjugate, for a real place `ρ` of `k`.
* `New.Parameters.riemannForm_hostImage`: on the images of `x, y : P.F` in Fock's coordinates, the
  Riemann form of the standard Hermitian form is `Tr_{P.F/ℚ} (x̄ y / √-δ)`.
* `New.Parameters.isFullRankLattice_hostLattice`: the image of `b₀ 𝓞 P.F` is a lattice of full rank.
* `New.Parameters.isHermitianAction_hostLattice`: if `b₀ / √-δ` is integral, the image of
  `b₀ 𝓞 P.F` with the standard Hermitian form, the multiplications by `𝓞 P.F` and `β̄` are Hermitian
  data in the sense of `New.ThetaTori.IsHermitianAction`.
* `ERH.exists_hostSection`: some `ERH.HostSection P b₀` with `b₀ ≠ 0` exists.

No arithmetic of the values of the section is proved here.
-/

noncomputable section

open NumberField Complex ComplexConjugate Module New New.ThetaTori

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k)

/-! ## The complex embeddings of the host field -/

section Embeddings

lemma hostEmb_star (ρ : InfinitePlace k) (x : P.F) :
    P.hostEmb ρ (star x) = conj (P.hostEmb ρ x) :=
  map_star_complex (P.hostEmb ρ) x

/-- Every complex embedding of `P.F = k(√-δ)` is an embedding `P.hostEmb ρ` of the CM type or the
complex conjugate of one. -/
lemma exists_eq_hostEmb_or_conj (ψ : P.F →+* ℂ) :
    ∃ ρ : InfinitePlace k, ψ = P.hostEmb ρ ∨ ψ = (starRingEnd ℂ).comp (P.hostEmb ρ) := by
  have hreal : ComplexEmbedding.IsReal (ψ.comp (algebraMap k P.F)) :=
    IsTotallyReal.complexEmbedding_isReal _
  have hψk : ψ.comp (algebraMap k P.F) =
      (InfinitePlace.mk (ψ.comp (algebraMap k P.F))).embedding :=
    (InfinitePlace.embedding_mk_eq_of_isReal hreal).symm
  refine ⟨InfinitePlace.mk (ψ.comp (algebraMap k P.F)), ?_⟩
  generalize InfinitePlace.mk (ψ.comp (algebraMap k P.F)) = ρ at hψk
  rcases lt_or_gt_of_ne (P.conj_map_rF_eq_neg ψ).2 with h | h
  · right
    have hc : ((starRingEnd ℂ).comp ψ).comp (algebraMap k P.F) = ρ.embedding := by
      ext a
      change starRingEnd ℂ (ψ (algebraMap k P.F a)) = ρ.embedding a
      rw [show ψ (algebraMap k P.F a) = ρ.embedding a from RingHom.congr_fun hψk a]
      exact RingHom.congr_fun
        (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal ρ.embedding)) a
    have hpos : 0 < (((starRingEnd ℂ).comp ψ) P.rF).im := by
      change 0 < (starRingEnd ℂ (ψ P.rF)).im
      rw [Complex.conj_im]
      linarith
    have h1 : (starRingEnd ℂ).comp ψ = P.hostEmb ρ :=
      P.ringHom_ext_F
        (fun a ↦ by rw [P.hostEmb_algebraMap]; exact RingHom.congr_fun hc a)
        (by rw [P.map_rF_eq_of_im_pos hc hpos, P.hostEmb_rF])
    ext x
    have h2 := RingHom.congr_fun h1 x
    change ψ x = starRingEnd ℂ (P.hostEmb ρ x)
    rw [← h2]
    change ψ x = starRingEnd ℂ (starRingEnd ℂ (ψ x))
    rw [Complex.conj_conj]
  · left
    exact P.ringHom_ext_F
      (fun a ↦ by rw [P.hostEmb_algebraMap]; exact RingHom.congr_fun hψk a)
      (by rw [P.map_rF_eq_of_im_pos hψk h, P.hostEmb_rF])

/-- The embedding `P.hostEmb ρ` (second entry `false`) or its conjugate (second entry `true`). -/
def hostEmbPair (x : InfinitePlace k × Bool) : P.F →+* ℂ :=
  if x.2 then (starRingEnd ℂ).comp (P.hostEmb x.1) else P.hostEmb x.1

lemma hostEmbPair_comp (x : InfinitePlace k × Bool) :
    (P.hostEmbPair x).comp (algebraMap k P.F) = x.1.embedding := by
  obtain ⟨ρ, b⟩ := x
  cases b
  · exact P.hostEmb_comp ρ
  · ext a
    change starRingEnd ℂ (P.hostEmb ρ (algebraMap k P.F a)) = ρ.embedding a
    rw [P.hostEmb_algebraMap]
    exact RingHom.congr_fun
      (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal ρ.embedding)) a

lemma sqrt_delta_pos (ρ : InfinitePlace k) : 0 < Real.sqrt (ρ.embedding (P.δ : k)).re :=
  Real.sqrt_pos.2 (P.δ_totPos ρ.embedding)

lemma hostEmb_rF_im (ρ : InfinitePlace k) :
    (P.hostEmb ρ P.rF).im = Real.sqrt (ρ.embedding (P.δ : k)).re := by
  rw [P.hostEmb_rF]
  simp

lemma hostEmbPair_rF_im_pos_iff (x : InfinitePlace k × Bool) :
    0 < (P.hostEmbPair x P.rF).im ↔ x.2 = false := by
  obtain ⟨ρ, b⟩ := x
  have hpos := P.sqrt_delta_pos ρ
  cases b
  · simpa [hostEmbPair, P.hostEmb_rF_im] using hpos
  · have h : (P.hostEmbPair (ρ, true) P.rF).im = -Real.sqrt (ρ.embedding (P.δ : k)).re := by
      change (starRingEnd ℂ (P.hostEmb ρ P.rF)).im = _
      rw [Complex.conj_im, P.hostEmb_rF_im]
    rw [h]
    simp

/-- The embeddings of the CM type and their conjugates are all the complex embeddings of `P.F`,
each once. -/
lemma bijective_hostEmbPair : Function.Bijective P.hostEmbPair := by
  refine ⟨fun x y hxy ↦ ?_, fun ψ ↦ ?_⟩
  · have h1 : x.1 = y.1 := by
      have h := P.hostEmbPair_comp x
      rw [hxy, P.hostEmbPair_comp y] at h
      rw [← InfinitePlace.mk_embedding x.1, ← InfinitePlace.mk_embedding y.1, h]
    have h2 : x.2 = y.2 := by
      have hx := P.hostEmbPair_rF_im_pos_iff x
      have hy := P.hostEmbPair_rF_im_pos_iff y
      rw [hxy] at hx
      cases hx2 : x.2 <;> cases hy2 : y.2 <;> simp_all
    exact Prod.ext h1 h2
  · obtain ⟨ρ, rfl | rfl⟩ := P.exists_eq_hostEmb_or_conj ψ
    · exact ⟨(ρ, false), rfl⟩
    · exact ⟨(ρ, true), rfl⟩

/-- A sum over the complex embeddings of `P.F`, by conjugate pairs. -/
lemma sum_ringHom_eq (f : (P.F →+* ℂ) → ℂ) :
    ∑ ψ : P.F →+* ℂ, f ψ =
      ∑ ρ : InfinitePlace k, (f (P.hostEmb ρ) + f ((starRingEnd ℂ).comp (P.hostEmb ρ))) := by
  rw [← (Equiv.ofBijective _ P.bijective_hostEmbPair).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

lemma card_infinitePlace_mul_two :
    Fintype.card (InfinitePlace k) * 2 = finrank ℚ P.F := by
  rw [← NumberField.Embeddings.card P.F ℂ,
    ← Fintype.card_congr (Equiv.ofBijective _ P.bijective_hostEmbPair), Fintype.card_prod,
    Fintype.card_bool]

/-- The trace of `P.F` over `ℚ` as a sum over the CM type. -/
lemma sum_hostEmb_add_conj (x : P.F) :
    ∑ ρ : InfinitePlace k, (P.hostEmb ρ x + conj (P.hostEmb ρ x)) =
      algebraMap ℚ ℂ (Algebra.trace ℚ P.F x) := by
  have h : algebraMap ℚ ℂ (Algebra.trace ℚ P.F x) = ∑ σ : P.F →ₐ[ℚ] ℂ, σ x :=
    trace_eq_sum_embeddings ℂ
  rw [h]
  exact (P.sum_ringHom_eq fun ψ ↦ ψ x).symm.trans (Fintype.sum_equiv
    (RingHom.equivRatAlgHom P.F ℂ) _ _ fun ψ ↦ rfl)

/-- The trace of an integer of `P.F` is an integer. -/
lemma exists_int_trace_eq (u : 𝓞 P.F) : ∃ n : ℤ, Algebra.trace ℚ P.F (u : P.F) = n := by
  have h : IsIntegral ℤ (Algebra.trace ℚ P.F (u : P.F)) :=
    Algebra.isIntegral_trace (RingOfIntegers.isIntegral_coe u)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  exact ⟨n, by rw [← hn]; rfl⟩

end Embeddings

/-! ## The Riemann form on the images of the host field -/

section RiemannForm

lemma hostScale_ne_zero (ρ : InfinitePlace k) : P.hostScale ρ ≠ 0 := by
  rw [hostScale, Ne, ofReal_eq_zero, Real.sqrt_eq_zero']
  have h := P.sqrt_delta_pos ρ
  have : 0 < 2 * Real.pi * (Real.sqrt (ρ.embedding (P.δ : k)).re)⁻¹ := by positivity
  linarith

lemma conj_hostScale (ρ : InfinitePlace k) : conj (P.hostScale ρ) = P.hostScale ρ := by
  rw [hostScale, conj_ofReal]

lemma hostScale_mul_self (ρ : InfinitePlace k) :
    P.hostScale ρ * P.hostScale ρ =
      2 * Real.pi / (Real.sqrt (ρ.embedding (P.δ : k)).re : ℂ) := by
  have h := P.sqrt_delta_pos ρ
  rw [hostScale, ← ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rw [div_eq_mul_inv]

/-- The standard Hermitian form on the images of `x` and `y`. -/
lemma fockForm_hostImage (x y : P.F) :
    fockForm (InfinitePlace k) (P.hostImage x) (P.hostImage y) =
      ∑ ρ : InfinitePlace k, 2 * Real.pi / (Real.sqrt (ρ.embedding (P.δ : k)).re : ℂ) *
        P.hostEmb ρ (star x * y) := by
  rw [fockForm_apply, dotProduct]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [← P.hostScale_mul_self, map_mul, P.hostEmb_star]
  change conj (P.hostScale ρ * P.hostEmb ρ x) * (P.hostScale ρ * P.hostEmb ρ y) = _
  rw [map_mul, P.conj_hostScale]
  ring

/-- The antisymmetric part of the standard Hermitian form on the images of `x` and `y` is
`2 π i` times the trace of `x̄ y / √-δ`. -/
lemma fockForm_hostImage_sub (x y : P.F) :
    fockForm (InfinitePlace k) (P.hostImage x) (P.hostImage y) -
        fockForm (InfinitePlace k) (P.hostImage y) (P.hostImage x) =
      2 * Real.pi * I * algebraMap ℚ ℂ (Algebra.trace ℚ P.F (star x * y / P.rF)) := by
  rw [P.fockForm_hostImage, P.fockForm_hostImage, ← Finset.sum_sub_distrib,
    ← P.sum_hostEmb_add_conj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have hc : (Real.sqrt (ρ.embedding (P.δ : k)).re : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (P.sqrt_delta_pos ρ).ne'
  have h1 : P.hostEmb ρ (star y * x) = conj (P.hostEmb ρ (star x * y)) := by
    rw [← P.hostEmb_star, star_mul', star_star, mul_comm]
  have h2 : P.hostEmb ρ (star x * y / P.rF) =
      P.hostEmb ρ (star x * y) / (I * (Real.sqrt (ρ.embedding (P.δ : k)).re : ℂ)) := by
    rw [map_div₀, P.hostEmb_rF]
  rw [h1, h2]
  generalize P.hostEmb ρ (star x * y) = a
  rw [map_div₀, map_mul, conj_I, conj_ofReal]
  generalize (Real.sqrt (ρ.embedding (P.δ : k)).re : ℂ) = c at hc
  field_simp
  ring

/-- On the images of `x, y : P.F` in Fock's coordinates, the Riemann form of the standard Hermitian
form is the trace of `x̄ y / √-δ`. -/
lemma riemannForm_hostImage (x y : P.F) :
    (fockForm (InfinitePlace k)).riemannForm (P.hostImage x) (P.hostImage y) =
      ((Algebra.trace ℚ P.F (star x * y / P.rF) : ℚ) : ℝ) := by
  rw [riemannForm_def, P.fockForm_hostImage_sub]
  have h : (algebraMap ℚ ℂ (Algebra.trace ℚ P.F (star x * y / P.rF))) =
      (((Algebra.trace ℚ P.F (star x * y / P.rF) : ℚ) : ℝ) : ℂ) := by
    simp
  rw [h]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  generalize ((Algebra.trace ℚ P.F (star x * y / P.rF) : ℚ) : ℝ) = t
  have h2 : (2 * (Real.pi : ℂ) * I * (t : ℂ)).im = 2 * Real.pi * t := by
    simp
  rw [h2, mul_div_cancel_left₀ _ hpi]

end RiemannForm

/-! ## The lattice of the host field -/

section Lattice

/-- The map `x ↦ P.hostImage (b₀ x)` on the integers of `P.F`. -/
def hostLatticeHom (b₀ : ℕ) : 𝓞 P.F →+ (InfinitePlace k → ℂ) :=
  AddMonoidHom.mk' (fun x ↦ P.hostImage ((b₀ : P.F) * (x : P.F))) fun x y ↦ by
    rw [← P.hostImage_add, ← mul_add]
    rfl

lemma hostLatticeHom_apply (b₀ : ℕ) (x : 𝓞 P.F) :
    P.hostLatticeHom b₀ x = P.hostImage ((b₀ : P.F) * (x : P.F)) := rfl

/-- The image of `b₀ 𝓞 P.F` in Fock's coordinates on `ℂ ^ InfinitePlace k`. -/
def hostLattice (b₀ : ℕ) : Submodule ℤ (InfinitePlace k → ℂ) :=
  (P.hostLatticeHom b₀).range.toIntSubmodule

lemma mem_hostLattice {b₀ : ℕ} {v : InfinitePlace k → ℂ} :
    v ∈ P.hostLattice b₀ ↔ ∃ x : 𝓞 P.F, P.hostImage ((b₀ : P.F) * (x : P.F)) = v := Iff.rfl

/-- The images of `b₀` times an integral basis of `P.F` are linearly independent over `ℝ`. -/
lemma linearIndependent_hostImage_basis {b₀ : ℕ} (hb₀ : b₀ ≠ 0) :
    LinearIndependent ℝ fun j : Free.ChooseBasisIndex ℤ (𝓞 P.F) ↦
      P.hostLatticeHom b₀ (RingOfIntegers.basis P.F j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h1 (ρ : InfinitePlace k) :
      ∑ i, (g i : ℂ) * P.hostEmb ρ (RingOfIntegers.basis P.F i : P.F) = 0 := by
    have h := congrFun hg ρ
    simp only [Finset.sum_apply, Pi.smul_apply, hostLatticeHom_apply, hostImage, map_mul,
      map_natCast, Pi.zero_apply, real_smul] at h
    have h2 : P.hostScale ρ * (b₀ : ℂ) *
        ∑ i, (g i : ℂ) * P.hostEmb ρ (RingOfIntegers.basis P.F i : P.F) = 0 := by
      rw [Finset.mul_sum, ← h]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact (mul_eq_zero.1 h2).resolve_left
      (mul_ne_zero (P.hostScale_ne_zero ρ) (Nat.cast_ne_zero.2 hb₀))
  have h3 (ψ : P.F →+* ℂ) : ∑ i, (g i : ℂ) * ψ (RingOfIntegers.basis P.F i : P.F) = 0 := by
    obtain ⟨ρ, rfl | rfl⟩ := P.exists_eq_hostEmb_or_conj ψ
    · exact h1 ρ
    · have h := congrArg (starRingEnd ℂ) (h1 ρ)
      rw [map_sum, map_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, conj_ofReal]
      rfl
  have h4 : ∑ i, (g i : ℂ) • canonicalEmbedding.latticeBasis P.F i = 0 := by
    funext ψ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      canonicalEmbedding.latticeBasis_apply, canonicalEmbedding.apply_at, integralBasis_apply]
    exact h3 ψ
  have h5 := Fintype.linearIndependent_iff.1
    (canonicalEmbedding.latticeBasis P.F).linearIndependent _ h4 j
  exact_mod_cast h5

lemma card_chooseBasisIndex_eq :
    Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 P.F)) = finrank ℝ (InfinitePlace k → ℂ) := by
  rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
    ← P.card_infinitePlace_mul_two, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex]

/-- The basis of `ℂ ^ InfinitePlace k` over `ℝ` made of the images of `b₀` times an integral basis
of `P.F`. -/
def hostBasis {b₀ : ℕ} (hb₀ : b₀ ≠ 0) :
    Basis (Free.ChooseBasisIndex ℤ (𝓞 P.F)) ℝ (InfinitePlace k → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (P.linearIndependent_hostImage_basis hb₀)
    P.card_chooseBasisIndex_eq

lemma hostBasis_apply {b₀ : ℕ} (hb₀ : b₀ ≠ 0) (j : Free.ChooseBasisIndex ℤ (𝓞 P.F)) :
    P.hostBasis hb₀ j = P.hostLatticeHom b₀ (RingOfIntegers.basis P.F j) := by
  simp [hostBasis]

lemma hostLattice_eq_span {b₀ : ℕ} (hb₀ : b₀ ≠ 0) :
    P.hostLattice b₀ = Submodule.span ℤ (Set.range (P.hostBasis hb₀)) := by
  apply le_antisymm
  · rintro v ⟨x, rfl⟩
    have hx : P.hostLatticeHom b₀ x =
        ∑ i, (RingOfIntegers.basis P.F).repr x i • P.hostBasis hb₀ i := by
      conv_lhs => rw [← (RingOfIntegers.basis P.F).sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, P.hostBasis_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨RingOfIntegers.basis P.F i, (P.hostBasis_apply hb₀ i).symm⟩

/-- The image of `b₀ 𝓞 P.F` in Fock's coordinates is a lattice of full rank. -/
lemma isFullRankLattice_hostLattice {b₀ : ℕ} (hb₀ : b₀ ≠ 0) :
    IsFullRankLattice (P.hostLattice b₀) := by
  rw [P.hostLattice_eq_span hb₀]
  infer_instance

/-- Some positive integer is divisible by `√-δ` in the integers of `P.F`. -/
lemma exists_level : ∃ b₁ : ℕ, b₁ ≠ 0 ∧ ∃ c : 𝓞 P.F, (c : P.F) * P.rF = b₁ := by
  have halg : IsAlgebraic ℤ (P.rF)⁻¹ :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ P.F).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨m, hm, hint⟩ := halg.exists_integral_multiple
  refine ⟨m.natAbs * m.natAbs, mul_ne_zero (Int.natAbs_ne_zero.2 hm) (Int.natAbs_ne_zero.2 hm),
    ⟨m • (m • (P.rF)⁻¹), hint.smul m⟩, ?_⟩
  have h1 : ((m.natAbs * m.natAbs : ℕ) : P.F) = (m : P.F) * (m : P.F) := by
    rw [Nat.cast_mul, ← Int.cast_natCast (R := P.F), ← Int.cast_mul, Int.natAbs_mul_self',
      Int.cast_mul]
  rw [h1]
  change m • (m • (P.rF)⁻¹) * P.rF = _
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ P.rF_ne_zero, mul_one]

end Lattice

/-! ## The Hermitian data of the host torus -/

section HermitianAction

/-- The multiplications by the integers of `P.F` on `ℂ ^ InfinitePlace k`, through the CM type. -/
def hostAction : 𝓞 P.F →+* (InfinitePlace k → ℂ) →L[ℂ] (InfinitePlace k → ℂ) where
  toFun a := ContinuousLinearMap.pi fun ρ ↦ (P.hostEmb ρ (a : P.F)) • ContinuousLinearMap.proj ρ
  map_one' := by ext u ρ; simp
  map_mul' a b := by ext u ρ; simp [mul_assoc]
  map_zero' := by ext u ρ; simp
  map_add' a b := by ext u ρ; simp [add_mul]

lemma hostAction_apply (a : 𝓞 P.F) (u : InfinitePlace k → ℂ) (ρ : InfinitePlace k) :
    P.hostAction a u ρ = P.hostEmb ρ (a : P.F) * u ρ := rfl

lemma hostAction_hostImage (a : 𝓞 P.F) (x : P.F) :
    P.hostAction a (P.hostImage x) = P.hostImage ((a : P.F) * x) := by
  funext ρ
  rw [hostAction_apply, hostImage, hostImage, map_mul]
  ring

/-- The multiplication by `β̄` is the twist of `ERH.HostSection`. -/
lemma hostAction_star_betaF : P.hostAction (star P.betaF) = P.hostTwist := by
  ext u ρ
  rw [hostAction_apply, hostTwist_apply]
  congr 1
  exact P.hostEmb_star ρ (P.betaF : P.F)

/-- If `b₀ / √-δ` is an integer of `P.F`, the image of `b₀ 𝓞 P.F` in Fock's coordinates, the
standard Hermitian form, the multiplications by the integers of `P.F` and the element `β̄`,
`β = (1 + √-δ) / 2`, are Hermitian data: the Riemann form is integral on the lattice. -/
theorem isHermitianAction_hostLattice {b₀ : ℕ} (h : ∃ c : 𝓞 P.F, (c : P.F) * P.rF = b₀) :
    IsHermitianAction (P.hostLattice b₀)
      (fockForm (InfinitePlace k) : LatticeForm (P.hostLattice b₀))
      P.hostAction (star P.betaF) where
  map_mem a l hl := by
    obtain ⟨x, rfl⟩ := hl
    refine ⟨a * x, ?_⟩
    change P.hostImage ((b₀ : P.F) * ((a : P.F) * (x : P.F))) =
      P.hostAction a (P.hostImage ((b₀ : P.F) * (x : P.F)))
    rw [P.hostAction_hostImage, mul_left_comm]
  conj_symm x y := by
    simp only [fockForm_apply, dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def,
      starRingEnd_self_apply, mul_comm]
  pos x hx := by
    obtain ⟨p, hp⟩ : ∃ p : InfinitePlace k, x p ≠ 0 := Function.ne_iff.1 hx
    simpa [fockForm_apply, dotProduct, normSq_apply] using
      Finset.sum_pos' (fun p _ ↦ normSq_nonneg (x p)) ⟨p, Finset.mem_univ p, normSq_pos.2 hp⟩
  adjoint a x y := by
    simp only [fockForm_apply, dotProduct, hostAction_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have h_st : star (P.hostEmb ρ (a : P.F)) = P.hostEmb ρ ((star a : 𝓞 P.F) : P.F) :=
      (P.hostEmb_star ρ (a : P.F)).symm
    rw [star_mul', mul_comm (star (P.hostEmb ρ (a : P.F))), mul_assoc, h_st]
  riemannForm_integral l hl m hm := by
    obtain ⟨x, rfl⟩ := hl
    obtain ⟨y, rfl⟩ := hm
    obtain ⟨c, hc⟩ := h
    change ∃ n : ℤ, (fockForm (InfinitePlace k)).riemannForm
      (P.hostImage ((b₀ : P.F) * (x : P.F))) (P.hostImage ((b₀ : P.F) * (y : P.F))) = n
    rw [P.riemannForm_hostImage]
    have hu : star ((b₀ : P.F) * (x : P.F)) * ((b₀ : P.F) * (y : P.F)) / P.rF =
        (((b₀ : 𝓞 P.F) * star x * y * c : 𝓞 P.F) : P.F) := by
      rw [div_eq_iff P.rF_ne_zero]
      change star ((b₀ : P.F) * (x : P.F)) * ((b₀ : P.F) * (y : P.F)) =
        (b₀ : P.F) * star (x : P.F) * (y : P.F) * (c : P.F) * P.rF
      rw [star_mul', star_natCast]
      linear_combination (-((b₀ : P.F) * star (x : P.F) * (y : P.F))) * hc
    obtain ⟨n, hn⟩ := P.exists_int_trace_eq ((b₀ : 𝓞 P.F) * star x * y * c)
    exact ⟨n, by rw [hu, hn]; simp⟩
  star_eq_one_sub := by
    rw [star_star]
    exact eq_sub_of_add_eq P.betaF_add_star

end HermitianAction

end New.Parameters

/-! ## Existence of a host theta section -/

namespace ERH

open New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **A theta function of the host field exists.** For every totally real field `k` and every
`P : New.Parameters k` there are a positive integer `b₀` and an entire function `Θ` on
`ℂ ^ InfinitePlace k` with `Θ 0 = 1` that the normalised translations by the lattice `b₀ 𝓞 P.F`
fix, for the standard Hermitian form and the canonical multiplier of `β = (1 + √-δ) / 2`. -/
theorem exists_hostSection (P : New.Parameters k) :
    ∃ b₀ : ℕ, b₀ ≠ 0 ∧ Nonempty (ERH.HostSection P b₀) := by
  obtain ⟨b₁, hb₁, hc⟩ := P.exists_level
  let B : LatticeForm (P.hostLattice b₁) := fockForm (InfinitePlace k)
  have hAH : IsAppellHumbert B (canonicalMultiplier B P.hostTwist) := by
    have h := (P.isHermitianAction_hostLattice hc).isAppellHumbert
    rwa [IsHermitianAction.multiplier, P.hostAction_star_betaF] at h
  have hfull : IsFullRankLattice (P.hostLattice b₁) := P.isFullRankLattice_hostLattice hb₁
  have hpos : IsPosRiemann B := isPosRiemann_fockForm
  obtain ⟨f, hf, hf0⟩ := hAH.exists_mem_thetaSpace_nsmul_apply_ne_zero 0 4 (by norm_num)
  have hf_diff : Differentiable ℂ f := differentiable_of_mem_thetaSpace hf
  refine ⟨2 * b₁, by omega, ⟨{
    Θ := fun z ↦ f ((2 : ℂ)⁻¹ • z) / f 0
    differentiable := by fun_prop
    apply_zero := by simp [div_self hf0]
    normalizedShift_eq := fun x ↦ ?_ }⟩⟩
  set l : InfinitePlace k → ℂ := P.hostImage ((b₁ : P.F) * (x : P.F)) with hl_def
  have hl : l ∈ P.hostLattice b₁ := ⟨x, rfl⟩
  have h_arg : P.hostImage (((2 * b₁ : ℕ) : P.F) * (x : P.F)) = l + l := by
    have h2 : ((2 * b₁ : ℕ) : P.F) * (x : P.F) =
        (b₁ : P.F) * (x : P.F) + (b₁ : P.F) * (x : P.F) := by
      push_cast
      ring
    rw [h2, P.hostImage_add]
  rw [h_arg]
  funext z
  set X : ℂ := Real.pi * I * B.riemannForm (P.hostTwist l) l with hX
  have h_key : f ((2 : ℂ)⁻¹ • z + l) =
      (canonicalMultiplier B P.hostTwist ^ 4) l *
        exp ((4 • B) l ((2 : ℂ)⁻¹ • z) + (4 • B) l l / 2) * f ((2 : ℂ)⁻¹ • z) :=
    apply_add_of_mem_thetaSpace hf hl _
  have h_smul : (2 : ℂ)⁻¹ • (z + (l + l)) = (2 : ℂ)⁻¹ • z + l := by
    rw [smul_add, ← two_smul ℂ l, inv_smul_smul₀ two_ne_zero]
  have hχ : (canonicalMultiplier B P.hostTwist ^ 4) l = exp (4 * X) := by
    rw [Pi.pow_apply, canonicalMultiplier, ← Complex.exp_nat_mul, hX]
    norm_num
  have hχ2 : canonicalMultiplier B P.hostTwist (l + l) = exp (4 * X) := by
    have hE : B.riemannForm (P.hostTwist (l + l)) (l + l) =
        4 * B.riemannForm (P.hostTwist l) l := by
      simp only [map_add, LinearMap.add_apply]
      ring
    rw [canonicalMultiplier, hE, hX, ofReal_mul, ofReal_ofNat]
    exact congrArg exp (by ring)
  have hB1 : B (l + l) z = 2 * B l z := by
    simp only [map_add, _root_.add_apply]
    ring
  have hB2 : B (l + l) (l + l) = 4 * B l l := by
    simp only [map_add, _root_.add_apply]
    ring
  have hB3 : (4 • B) l ((2 : ℂ)⁻¹ • z) = 2 * B l z := by
    simp only [_root_.smul_apply, map_smul, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hB4 : (4 • B) l l = 4 * B l l := by
    simp only [_root_.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  change (canonicalMultiplier B P.hostTwist (l + l))⁻¹ *
      (exp (-(B (l + l) z + B (l + l) (l + l) / 2)) * (f ((2 : ℂ)⁻¹ • (z + (l + l))) / f 0)) =
    f ((2 : ℂ)⁻¹ • z) / f 0
  rw [h_smul, h_key, hχ, hχ2, hB1, hB2, hB3, hB4, ← exp_neg]
  have e1 : exp (-(4 * X)) * exp (4 * X) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have e2 : exp (-(2 * B l z + 4 * B l l / 2)) * exp (2 * B l z + 4 * B l l / 2) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  calc exp (-(4 * X)) * (exp (-(2 * B l z + 4 * B l l / 2)) *
        (exp (4 * X) * exp (2 * B l z + 4 * B l l / 2) * f ((2 : ℂ)⁻¹ • z) / f 0))
      = (exp (-(4 * X)) * exp (4 * X)) *
          (exp (-(2 * B l z + 4 * B l l / 2)) * exp (2 * B l z + 4 * B l l / 2)) *
          (f ((2 : ℂ)⁻¹ • z) / f 0) := by ring
    _ = f ((2 : ℂ)⁻¹ • z) / f 0 := by rw [e1, e2, one_mul, one_mul]

end ERH

end
