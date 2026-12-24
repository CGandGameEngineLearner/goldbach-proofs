import Mathlib
open Finset

open NumberField

theorem Conjectures.CenterManuscripts.UnitPrimeNormProduct : (by
  classical
  exact let N := fun {K : Type} [Field K] [NumberField K] (v : NumberField.FinitePlace K) => Ideal.absNorm v.maximalIdeal.asIdeal; ∀ (K : Type) [Field K] [NumberField K], ∀ m : ℕ, 0 < m → ∃ T : Finset (NumberField.FinitePlace K), (∀ v, v ∈ T ↔ v (m : K) ≠ 1) ∧ (∏ v ∈ T, N v) ∣ m ^ Module.finrank ℚ K) := by
  classical
  intro N K _ _ m hm
  have hf : {v : FinitePlace K | v (m : K) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.mpr hm.ne' : (m : K) ≠ 0)
  let T := hf.toFinset
  have mem (v : FinitePlace K) : v ∈ T ↔ v (m : K) ≠ 1 := hf.mem_toFinset
  refine ⟨T,mem,?_⟩
  have hd : (∏ v ∈ T, v.maximalIdeal.asIdeal) ∣ Ideal.span {(m : 𝓞 K)} := by
    apply Finset.prod_dvd_of_coprime
    · intro v _ w _ hne
      apply Ideal.isCoprime_of_isMaximal
      exact fun h => hne (FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h))
    · intro v hv
      rw [Ideal.dvd_span_singleton]
      by_contra h
      have h1 := (FinitePlace.norm_eq_one_iff_notMem K v.maximalIdeal (m : 𝓞 K)).mpr h
      rw [map_natCast,FinitePlace.norm_embedding_eq] at h1
      exact (mem v).mp hv h1
  have hn := map_dvd Ideal.absNorm hd
  rw [map_prod,Ideal.absNorm_span_natCast,RingOfIntegers.rank] at hn
  exact hn

