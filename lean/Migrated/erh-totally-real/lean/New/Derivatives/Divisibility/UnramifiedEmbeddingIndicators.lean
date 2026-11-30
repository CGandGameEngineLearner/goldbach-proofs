import Lib.Adelic.AutomorphicForms.PAdicGauge
import Lib.General.NumberTheory.TotallyRealBase

/-! # Integral embedding indicators at unramified primes -/

noncomputable section

open New NumberField
open scoped Classical

namespace ERH.CMCartierParameters

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]
local notation "𝒪p" => embValRing (p := p)

section Indicators

open Matrix

variable (K : Type) [Field K] [NumberField K]

/-- At an unramified prime the integral embedding matrix is invertible on
the valuative arc. Each individual embedding indicator is therefore an
integral linear combination of the actions of global algebraic integers. -/
theorem integral_embedding_indicators
    (hu : ∀ w : FinPlace K, (p : 𝓞 K) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (τ : K →+* ℂ) :
    ∃ (b : (K →+* ℂ) → 𝓞 K) (c : (K →+* ℂ) → 𝒪p),
      ∀ σ : K →+* ℂ, ∑ i, (c i : ℂ) * σ (b i : K) = if σ = τ then 1 else 0 := by
  classical
  have hd : ¬ (p : ℤ) ∣ discr K := by
    apply (not_dvd_discr_iff_forall_mem K (𝓞 K) (Int.prime_iff_natAbs_prime.mpr (by simpa using Fact.out (p := p.Prime)))).mpr
    intro Q hQ hmem
    have hm : (p : 𝓞 K) ∈ Q := by simpa using hmem
    have hn : Q ≠ ⊥ := fun e ↦ (Fact.out (p := p.Prime)).ne_zero (by simpa [e] using hm)
    let w : FinPlace K := ⟨Q,hQ,hn⟩
    exact Ideal.ramificationIdx_eq_one_iff.mp (hu w hm)
  let b (i : K →+* ℂ) := RingOfIntegers.basis K (equivReindex K i)
  let B : Matrix (K →+* ℂ) (K →+* ℂ) 𝒪p := fun i σ ↦
    ⟨σ (b i : K), norm_ringOfIntegers_le (ιₚ.comp σ) (b i)⟩
  have hB : (embValRing (p := p)).subtype.mapMatrix B = basisMatrix K := by
    ext i j
    change j (b i : K) = _
    simp only [b, basisMatrix, Matrix.of_apply, canonicalEmbedding.latticeBasis_apply, integralBasis_apply]
    rfl
  have hs : B.det ^ 2 = (discr K : 𝒪p) := by
    apply Subtype.ext
    change (embValRing (p := p)).subtype (B.det ^ 2) = (embValRing (p := p)).subtype (discr K : 𝒪p)
    rw [map_pow, RingHom.map_det, hB, map_intCast, discr_eq_basisMatrix_det_sq]
  have unit_discr : IsUnit (discr K : 𝒪p) := by
    have hc : p.Coprime (discr K).natAbs := (Fact.out (p := p.Prime)).coprime_iff_not_dvd.mpr
      (fun h ↦ hd (Int.natCast_dvd.mpr h))
    have norm : ‖ιₚ (discr K : ℂ)‖ = 1 := by
      rw [map_intCast, ← norm_natAbs]
      exact hc.norm_natCast_eq_one ℂ_[p]
    by_contra h
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, Valuation.mem_maximalIdeal_iff] at h
    exact norm.not_lt h
  have invB : IsUnit B := B.isUnit_iff_isUnit_det.mpr
    ((isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (hs.symm ▸ unit_discr))
  let c := (Pi.single τ (1 : 𝒪p)) ᵥ* B⁻¹
  have eq : c ᵥ* B = Pi.single τ (1 : 𝒪p) := by
    rw [show c = _ from rfl, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul B (B.isUnit_iff_isUnit_det.mp invB), Matrix.vecMul_one]
  refine ⟨b,c,fun σ ↦ ?_⟩
  simpa [Matrix.vecMul, dotProduct, B, Pi.single_apply, eq_comm] using
    congrArg (fun v : (K →+* ℂ) → 𝒪p ↦ embValRing.subtype (v σ)) eq

/-- The complex marked tangent directions of an integral CM representation
can be scaled, one direction at a time, to an integral basis. -/
theorem integral_marked_tangent_basis {J : Type} [Fintype J] [DecidableEq J]
    (hu : ∀ w : FinPlace K, (p : 𝓞 K) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (φ : J ↪ (K →+* ℂ)) (v : J → J → ℂ) (hv : ∀ i, v i ≠ 0)
    (m : 𝓞 K → Matrix J J 𝒪p)
    (eig : ∀ a i, (m a).map (embValRing (p := p)).subtype *ᵥ v i = φ i (a : K) • v i) :
    ∃ (t : J → ℂ) (B : Matrix J J 𝒪p), (∀ i, t i ≠ 0) ∧ IsUnit B ∧
      ∀ j i, (B j i : ℂ) = t i * v i j := by
  classical
  have primitive (i : J) : ∃ j, v i j ≠ 0 ∧ ∀ k, ‖ιₚ (v i k)‖ ≤ ‖ιₚ (v i j)‖ := by
    obtain ⟨k, hk⟩ : ∃ k, v i k ≠ 0 := by
      by_contra! h
      exact hv i (funext h)
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun j ↦ ‖ιₚ (v i j)‖)
      (Finset.univ_nonempty_iff.mpr ⟨k⟩)
    refine ⟨j, fun e ↦ ?_, fun l ↦ hj l (Finset.mem_univ _)⟩
    have pos : 0 < ‖ιₚ (v i k)‖ := norm_pos_iff.mpr ((map_ne_zero_iff _ ιₚ.injective).mpr hk)
    have hle := hj k (Finset.mem_univ _)
    simp [e, pos.not_ge] at hle
  choose j hj hle using primitive
  let t i := (v i (j i))⁻¹
  let B : Matrix J J 𝒪p := fun k i ↦ ⟨t i * v i k, by
    change ‖ιₚ ((v i (j i))⁻¹ * v i k)‖ ≤ 1
    rw [map_mul, map_inv₀, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr ((map_ne_zero_iff _ ιₚ.injective).mpr (hj i))), mul_one]
    exact hle i k⟩
  choose b c hc using fun i ↦ integral_embedding_indicators K hu (φ i)
  let L : Matrix J J 𝒪p := fun i k ↦ ∑ l, c i l * m (b i l) (j i) k
  have row (a : 𝓞 K) (i k : J) :
      ∑ q, (m a k q : ℂ) * (B q i : ℂ) = φ i (a : K) * (B k i : ℂ) := by
    have h := congrFun (eig a i) k
    change (∑ q, (m a k q : ℂ) * v i q) = φ i (a : K) * v i k at h
    change (∑ q, (m a k q : ℂ) * (t i * v i q)) = φ i (a : K) * (t i * v i k)
    simp_rw [mul_left_comm _ (t i), ← Finset.mul_sum, h]
  have hLB : L * B = 1 := by
    apply Matrix.ext
    intro i k
    apply Subtype.val_injective
    change (embValRing (p := p)).subtype ((L * B) i k) = (embValRing (p := p)).subtype ((1 : Matrix J J 𝒪p) i k)
    change (embValRing (p := p)).subtype (∑ q, (∑ l, c i l * (m (b i l)) (j i) q) * B q k) = _
    simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    change (∑ l, ∑ q, (c i l : ℂ) * ((m (b i l) (j i) q : ℂ) * (B q k : ℂ))) = _
    simp_rw [← Finset.mul_sum, row, ← mul_assoc, ← Finset.sum_mul, hc i (φ k)]
    by_cases he : i = k
    · subst k
      simp [B, t, hj]
    · simp [he, Ne.symm he]
  exact ⟨t, B, fun i ↦ inv_ne_zero (hj i),
    B.isUnit_iff_isUnit_det.mpr (Matrix.isUnit_det_of_left_inverse hLB), fun _ _ ↦ rfl⟩

end Indicators

end ERH.CMCartierParameters
