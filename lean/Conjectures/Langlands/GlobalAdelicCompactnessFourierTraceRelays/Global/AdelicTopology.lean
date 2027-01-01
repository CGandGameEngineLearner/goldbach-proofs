import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.NumberField

namespace LanglandsBCKit.GlobalInterfaces

/-! Countability for the actual adelic topology. The unrestricted
product topology on the same set of points would be too weak. -/

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain Topology TopologicalSpace Filter RestrictedProduct
open scoped NumberField.AdeleRing

theorem restrictedCountable {ι : Type*} [Countable ι] {R : ι → Type*}
    [∀ i, TopologicalSpace (R i)] [∀ i, SecondCountableTopology (R i)]
    {A : ∀ i, Set (R i)} (ho : ∀ i, IsOpen (A i)) :
    SecondCountableTopology (Πʳ i, [R i, A i]) := by
  let a (s : Finset ι) : cofinite ≤ principal (s : Set ι)ᶜ :=
    le_principal_iff.mpr s.finite_toSet.compl_mem_cofinite
  let U (s : Finset ι) := Set.range (inclusion R A (a s))
  have sc (s : Finset ι) : SecondCountableTopology (U s) := by
    let _ : SecondCountableTopology (Πʳ i, [R i, A i]_[principal (s : Set ι)ᶜ]) :=
      isEmbedding_coe_of_principal.secondCountableTopology
    exact (isEmbedding_inclusion_principal (a s)).toHomeomorph.symm.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := U) (fun s =>
    (isOpenEmbedding_inclusion_principal ho (a s)).isOpen_range)
  apply Set.eq_univ_of_forall
  intro x
  have hf : {i | x i ∈ A i}ᶜ.Finite := mem_cofinite.mp x.2
  refine Set.mem_iUnion.mpr ⟨hf.toFinset, ?_⟩
  dsimp only [U]
  rw [range_inclusion]
  exact eventually_principal.mpr (fun i hi =>
    of_not_not (fun h => hi (hf.mem_toFinset.mpr h)))

variable (K : Type*) [Field K] [NumberField K]

theorem countablePrimes : Countable (HeightOneSpectrum (𝓞 K)) := by
  let _ : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  let _ : Countable (𝓞 K) := (RingOfIntegers.coe_injective (K := K)).countable
  have h : Function.Surjective (fun s : Finset (𝓞 K) => Ideal.span (s : Set (𝓞 K))) :=
    fun I => IsNoetherian.noetherian I
  let _ := h.countable
  exact (show Function.Injective (HeightOneSpectrum.asIdeal (R := 𝓞 K)) from
    fun _ _ => HeightOneSpectrum.ext).countable

theorem finiteSecond (v : HeightOneSpectrum (𝓞 K)) :
    SecondCountableTopology (v.adicCompletion K) := by
  let _ : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  let _ : SeparableSpace (v.adicCompletion K) :=
    ⟨⟨_, Set.countable_range (algebraMap K (v.adicCompletion K)), v.denseRange_algebraMap K⟩⟩
  exact UniformSpace.secondCountable_of_separable _

theorem infiniteSecond (v : InfinitePlace K) : SecondCountableTopology v.Completion := by
  let _ : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  let _ : Countable (WithAbs v.val) := (WithAbs.equiv v.val).injective.countable
  let _ : SeparableSpace v.Completion :=
    ⟨⟨_, Set.countable_range (fun x : WithAbs v.val => (x : v.Completion)),
      AbsoluteValue.Completion.denseRange_coe v.val⟩⟩
  exact UniformSpace.secondCountable_of_separable _

theorem adeleSecond : SecondCountableTopology 𝔸[K] := by
  let _ := countablePrimes K
  let _ := finiteSecond K
  let _ := infiniteSecond K
  let _ : SecondCountableTopology K∞ :=
    inferInstanceAs (SecondCountableTopology ((w : InfinitePlace K) → w.Completion))
  let _ : SecondCountableTopology 𝔸ᶠ[K] :=
    restrictedCountable (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v => v.adicCompletionIntegers K) (fun _ => Valued.isOpen_valuationSubring _)
  exact inferInstanceAs (SecondCountableTopology (K∞ × 𝔸ᶠ[K]))

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
