import Mathlib
open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin
namespace GD
variable {K M : Type} [Field K] [Field M] [Algebra K M]

theorem invField (K : Type) [Field K] [Algebra K M] (t : M) :
    IntermediateField.adjoin K {t⁻¹} = IntermediateField.adjoin K {t} := by
  apply le_antisymm
  · exact IntermediateField.adjoin_simple_le_iff.mpr
      (inv_mem (IntermediateField.mem_adjoin_simple_self K t))
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    simpa only [inv_inv] using inv_mem (IntermediateField.mem_adjoin_simple_self K t⁻¹)

theorem norm_poly (t : M) (ht : Transcendental K t)
    (z : M) (hz : IsIntegral (Algebra.adjoin K {t}) z) :
    ∃ p : K[X], aeval t p = (Algebra.norm (IntermediateField.adjoin K {t}) z).val := by
  haveI := ht.uniqueFactorizationMonoid_adjoin
  have hn := Algebra.isIntegral_norm (IntermediateField.adjoin K {t}) hz
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hn
  have h : (Algebra.norm (IntermediateField.adjoin K {t}) z).val ∈ Algebra.adjoin K {t} := by
    rw [← ha]
    exact a.property
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  exact h

theorem poly_zero (t : M) (ht : Transcendental K t) (n : ℕ) (hn : 0 < n)
    (p q : K[X]) (hp : aeval t⁻¹ q = t^n * aeval t p) : p = 0 := by
  have ht0 := ht.ne_zero
  letI : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht0)
  have he := eval₂_reverse_mul_pow (algebraMap K M) t⁻¹ q
  rw [invOf_eq_inv,inv_inv,inv_pow] at he
  change aeval t q.reverse * (t^q.natDegree)⁻¹ = aeval t⁻¹ q at he
  rw [hp] at he
  have eq : q.reverse = X^(n + q.natDegree) * p := by
    apply (transcendental_iff_injective.mp ht)
    rw [map_mul,map_pow,aeval_X,pow_add]
    calc
      _ = t ^ n * aeval t p * t ^ q.natDegree :=
        (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ ht0)).mp he
      _ = _ := by ring
  by_contra hne
  have h := q.reverse_natDegree_le
  rw [eq,natDegree_mul (pow_ne_zero _ X_ne_zero) hne,natDegree_X_pow] at h
  omega

set_option maxHeartbeats 400000 in
theorem noPole (t : M) (ht : Transcendental K t)
    [FiniteDimensional (IntermediateField.adjoin K {t}) M] (z : M)
    (hA : IsIntegral (Algebra.adjoin K {t}) z)
    (hB : IsIntegral (Algebra.adjoin K {t⁻¹}) (t*z)) : z = 0 := by
  have ht' : Transcendental K t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  obtain ⟨p,hp⟩ := norm_poly t ht z hA
  obtain ⟨q,hq⟩ := norm_poly t⁻¹ ht' (t*z) hB
  rw [invField K t] at hq
  let F := IntermediateField.adjoin K ({t} : Set M)
  let u : F := ⟨t,IntermediateField.mem_adjoin_simple_self K t⟩
  have he : aeval t⁻¹ q = t^(Module.finrank F M) * aeval t p := by
    rw [hq,hp,map_mul]
    have e : Algebra.norm F t = u ^ Module.finrank F M :=
      Algebra.norm_algebraMap (S := M) u
    rw [e]
    rfl
  have h0 := poly_zero t ht _ (Module.finrank_pos (R := F) (M := M)) p q he
  rw [h0,map_zero] at hp
  exact (Algebra.norm_eq_zero_iff (R := F)).mp (Subtype.ext hp.symm)

end GD
