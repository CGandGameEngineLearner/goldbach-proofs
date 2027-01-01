import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.CenterQuotient
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.Topology.Algebra.Group.Matrix

namespace LanglandsBCKit.GlobalInterfaces

/-! Specialization to the diagonal rational subgroup of adelic GL₂.
The only countability argument for the subgroup uses a finite rational
basis. Topological properties are passed as proofs, never registered. -/

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain Centered Automorphic MeasureTheory
open scoped NumberField.AdeleRing RestrictedProduct

variable (K : Type*) [Field K] [NumberField K]

abbrev Mat := Matrix (Fin 2) (Fin 2) 𝔸[K]
abbrev GroupOf := Matrix.GeneralLinearGroup (Fin 2) 𝔸[K]
abbrev rational := (Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap K 𝔸[K])).range
abbrev arithmetic := image (rational K)
abbrev Space := Centered.Space (rational K)

theorem countable : Countable (arithmetic K) := by
  let _ : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  let _ : Countable (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → K))
  let _ : Countable (Matrix.GeneralLinearGroup (Fin 2) K) := Units.val_injective.countable
  let _ : Countable (rational K) := MonoidHom.rangeRestrict_surjective _ |>.countable
  exact Centered.countable _

theorem hausdorff : T2Space 𝔸[K] := by
  let _ : T2Space K∞ := inferInstanceAs (T2Space ((w : InfinitePlace K) → w.Completion))
  let _ : T2Space 𝔸ᶠ[K] := inferInstanceAs
    (T2Space (Πʳ v : HeightOneSpectrum (𝓞 K), [v.adicCompletion K, v.adicCompletionIntegers K]))
  exact inferInstanceAs (T2Space (K∞ × 𝔸ᶠ[K]))

theorem adjHausdorff : T2Space (Adj (GroupOf K)) := by
  let _ := hausdorff K
  have e : (Subgroup.center (GroupOf K) : Set (GroupOf K)) =
      ⋂ g : GroupOf K, {x | g * x = x * g} := by
    ext x
    rw [Set.mem_iInter]
    exact Subgroup.mem_center_iff
  let _ : IsClosed (Subgroup.center (GroupOf K) : Set (GroupOf K)) := by
    rw [e]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  infer_instance

theorem adjLocallyCompact [LocallyCompactSpace 𝔸[K]] :
    LocallyCompactSpace (Adj (GroupOf K)) := by
  let _ := hausdorff K
  let _ : LocallyCompactSpace (Mat K) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → 𝔸[K]))
  let _ : LocallyCompactSpace (GroupOf K) :=
    (Units.isClosedEmbedding_embedProduct (α := Mat K)).locallyCompactSpace
  infer_instance

theorem adjSecondCountable [SecondCountableTopology 𝔸[K]] :
    SecondCountableTopology (Adj (GroupOf K)) := by
  let _ : SecondCountableTopology (Mat K) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → 𝔸[K]))
  let _ : SecondCountableTopology (Mat K)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  let _ : SecondCountableTopology (GroupOf K) :=
    (Units.isEmbedding_embedProduct (M := Mat K)).secondCountableTopology
  infer_instance

variable [MeasurableSpace (Adj (GroupOf K))] [BorelSpace (Adj (GroupOf K))]

theorem sectionExists [SecondCountableTopology 𝔸[K]] [DiscreteTopology (arithmetic K)] :
    Nonempty (Automorphic.Section (arithmetic K)) := by
  let _ := countable K
  let _ := adjSecondCountable K
  exact borelSection _

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
