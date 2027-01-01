import Conjectures.LanglandsBridges.Assembly.Centers
open IsDedekindDomain
namespace DanusWeil.Places
theorem infinitely_many (R : Type) [CommRing R] [IsDedekindDomain R] [IsJacobsonRing R]
    (hn : ¬ IsField R) : Infinite (HeightOneSpectrum R) := by
  classical
  refine ⟨fun h => ?_⟩
  let : Fintype (HeightOneSpectrum R) := Fintype.ofFinite _
  have ha (i : HeightOneSpectrum R) : ∃ a : R, a ∈ i.asIdeal ∧ a ≠ 0 := by
    by_contra! h
    exact i.ne_bot (bot_unique fun x hx => Ideal.mem_bot.mpr (h x hx))
  choose a ha hne using ha
  have hprod : ∏ i, a i ∈ (⊥ : Ideal R).jacobson := by
    apply Submodule.mem_sInf.mpr
    intro I hI
    let i : HeightOneSpectrum R := ⟨I,hI.2.isPrime,Ring.ne_bot_of_isMaximal_of_not_isField hI.2 hn⟩
    obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    rw [hb]
    rw [mul_comm];exact I.smul_mem b (ha i)
  rw [IsJacobsonRing.out (inferInstance : IsJacobsonRing R) Ideal.isRadical_bot,Ideal.mem_bot] at hprod
  exact (Finset.prod_ne_zero_iff.mpr fun i _ => hne i) hprod

variable (k F : Type) [Field k] [Field F] [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] constants finiteType
theorem good_places (U : Set (Point F k)) (h : (Uᶜ).Finite) : U.Infinite := by
  let O := FunctionField.ringOfIntegers k F
  have : IsJacobsonRing O := isJacobsonRing_of_finiteType (A := k)
  have : Infinite (HeightOneSpectrum O) := infinitely_many O (FunctionField.ringOfIntegers.not_isField k F)
  intro hf
  have hall := hf.union h
  rw [Set.union_compl_self] at hall
  exact (Set.infinite_range_of_injective (Sum.inl_injective :
    Function.Injective (Sum.inl : HeightOneSpectrum O → Point F k))) (hall.subset (Set.subset_univ _))
#print axioms good_places
end DanusWeil.Places
