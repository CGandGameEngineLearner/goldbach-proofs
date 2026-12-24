import Mathlib
namespace Dot1Sha.LocalQuotient
open Polynomial
variable {O : Type*} [CommRing O]
theorem polynomial_lift_pow (P : Ideal O) (e : ℕ) (s : O) (F : Polynomial ℤ)
    (hres : ∀ z : O, ∃ G : Polynomial ℤ, z - aeval s G ∈ P)
    (hu : aeval s F ∈ P)
    (hjoin : P ≤ Ideal.span ({aeval s F} : Set O) ⊔ P ^ e) :
    ∀ z : O, ∃ G : Polynomial ℤ, z - aeval s G ∈ P ^ e := by
  have hall : ∀ k : ℕ, k ≤ e → ∀ z : O,
      ∃ G : Polynomial ℤ, z - aeval s G ∈ P ^ k := by
    intro k
    induction k with
    | zero =>
      intro _ z
      refine ⟨0, ?_⟩
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ k ih =>
      intro hk z
      obtain ⟨G, hG⟩ := hres z
      obtain ⟨w, b, hb, heq⟩ := Ideal.mem_span_singleton_sup.mp (hjoin hG)
      obtain ⟨H, hH⟩ := ih (Nat.le_of_succ_le hk) w
      refine ⟨G + H * F, ?_⟩
      rw [map_add, map_mul]
      have hb' : b ∈ P ^ (k + 1) := Ideal.pow_le_pow_right hk hb
      have hm : (w - aeval s H) * aeval s F ∈ P ^ (k + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul hH hu
      have he : z - (aeval s G + aeval s H * aeval s F) =
          b + (w - aeval s H) * aeval s F := by
        linear_combination -heq
      rw [he]
      exact (P ^ (k + 1)).add_mem hb' hm
  exact hall e le_rfl
theorem principal_mod_power [IsDedekindDomain O] (P : Ideal O) [P.IsPrime] (hP : P ≠ ⊥)
    (e : ℕ) (he : 1 ≤ e) (u : O) (hu : u ∈ P) (hu2 : u ∉ P ^ 2) :
    P ≤ Ideal.span ({u} : Set O) ⊔ P ^ e := by
  let I : Ideal O := Ideal.span ({u} : Set O)
  have hu0 : u ≠ 0 := by
    intro h
    apply hu2
    rw [h]
    exact (P ^ 2).zero_mem
  have hI : I ≠ ⊥ := fun h => hu0 (Ideal.span_singleton_eq_bot.mp h)
  have h1 : I ≤ P ^ 1 := by
    rw [pow_one]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu)
  have h2 : ¬ I ≤ P ^ (1 + 1) := by
    intro h
    exact hu2 (h (Ideal.mem_span_singleton_self u))
  have hcount := Ideal.count_normalizedFactors_eq (p := P) (x := I) (n := 1) h1 h2
  have hirr : Irreducible P := (Ideal.prime_of_isPrime hP inferInstance).irreducible
  have hsup := Ideal.irreducible_pow_sup hI hirr e
  rw [hcount, min_eq_left he, pow_one] at hsup
  change P ≤ I ⊔ P ^ e
  rw [sup_comm, hsup]
end Dot1Sha.LocalQuotient
