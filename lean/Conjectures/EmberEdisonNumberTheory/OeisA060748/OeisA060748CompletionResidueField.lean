import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748CompletionRepresentatives
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LocalizationModPow
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

/-! Residue fields of principal primes in the global ring and its completion. -/

namespace OEIS.A060748

open IsDedekindDomain IsLocalRing
open scoped WithZero

variable {A K : Type*} [CommRing A] [IsDedekindDomain A]
  [Field K] [Algebra A K] [IsFractionRing A K]

theorem completion_map_mem_maximalIdeal (v : HeightOneSpectrum A) (x : A) :
    algebraMap A (v.adicCompletionIntegers K) x ∈ maximalIdeal (v.adicCompletionIntegers K) ↔
      x ∈ v.asIdeal := by
  let V : Valuation (v.adicCompletion K) ℤᵐ⁰ := Valued.v
  refine V.mem_maximalIdeal_iff.trans ?_
  change V (algebraMap A K x : v.adicCompletion K) < 1 ↔ _
  rw [v.valuedAdicCompletion_eq_valuation', v.valuation_of_algebraMap,
    v.intValuation_lt_one_iff_mem]

private theorem completion_residue_map_surjective (v : HeightOneSpectrum A)
    {p : A} (hspan : v.asIdeal = Ideal.span {p}) :
    Function.Surjective ((residue (v.adicCompletionIntegers K)).comp
      (algebraMap A (v.adicCompletionIntegers K))) := by
  let R := v.adicCompletionIntegers K
  let f := algebraMap A R
  let g := localizationToCompletionIntegers (K := K) v
  have hp : p ≠ 0 := fun h => v.ne_bot (hspan.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hfp : f p ≠ 0 := by
    simpa only [map_zero] using (FaithfulSMul.algebraMap_injective A R).ne hp
  have hcop (s : v.asIdeal.primeCompl) : IsCoprime (s : A) p := by
    apply (Ideal.isCoprime_span_singleton_iff _ _).mp
    rw [Ideal.isCoprime_iff_sup_eq, ← hspan]
    by_contra hproper
    obtain ⟨I, hmax, hle⟩ := Ideal.exists_le_maximal _ hproper
    have hvI : v.asIdeal ≤ I := le_trans le_sup_right hle
    have heq : v.asIdeal = I := v.isMaximal.eq_of_le hmax.ne_top hvI
    have hsI : (s : A) ∈ I :=
      le_trans le_sup_left hle (Ideal.subset_span (Set.mem_singleton s.val))
    exact (Ideal.mem_primeCompl_iff.mp s.property) (heq.symm ▸ hsI)
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y, hy⟩ := completionInteger_dvd_sub_localization v hfp x
  obtain ⟨a, ha⟩ := localization_has_representative_mod v.asIdeal.primeCompl p hcop y
  have hya : f p ∣ g y - f a := by
    simpa only [map_sub, localizationToCompletionIntegers_algebraMap, g, f] using map_dvd g ha
  have hxa : f p ∣ x - f a := by
    rw [← sub_add_sub_cancel x (g y) (f a)]
    exact dvd_add hy hya
  have hpm : f p ∈ maximalIdeal R := (completion_map_mem_maximalIdeal v p).mpr
    (hspan.symm ▸ Ideal.subset_span (Set.mem_singleton p))
  exact ⟨a, ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    (((maximalIdeal R).span_singleton_le_iff_mem.mpr hpm) (Ideal.mem_span_singleton.mpr hxa))).symm⟩

/-- The quotient by a principal height-one prime is the residue field of the
completed valuation ring at that prime. -/
noncomputable def completionResidueFieldEquiv (v : HeightOneSpectrum A)
    {p : A} (hspan : v.asIdeal = Ideal.span {p}) :
    (A ⧸ v.asIdeal) ≃+* ResidueField (v.adicCompletionIntegers K) := by
  let R := v.adicCompletionIntegers K
  let f := (residue R).comp (algebraMap A R)
  have hker (x : A) : f x = 0 ↔ x ∈ v.asIdeal :=
    (residue_eq_zero_iff _).trans (completion_map_mem_maximalIdeal v x)
  let g := Ideal.Quotient.lift v.asIdeal f (fun x hx => (hker x).mpr hx)
  apply RingEquiv.ofBijective g
  constructor
  · intro x y h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change f a = f b at h
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [← hker, map_sub, sub_eq_zero]
    exact h
  · intro z
    obtain ⟨a, rfl⟩ := completion_residue_map_surjective v hspan z
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩

@[simp]
theorem completionResidueFieldEquiv_mk (v : HeightOneSpectrum A)
    {p : A} (hspan : v.asIdeal = Ideal.span {p}) (x : A) :
    completionResidueFieldEquiv (K := K) v hspan (Ideal.Quotient.mk _ x) =
      residue (v.adicCompletionIntegers K) (algebraMap A (v.adicCompletionIntegers K) x) := rfl

end OEIS.A060748

#print axioms OEIS.A060748.completionResidueFieldEquiv_mk
