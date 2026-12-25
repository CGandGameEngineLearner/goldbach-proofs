module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι]

theorem submoduleSystemSSup {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, SubmoduleSystem.GeneratedBy 𝒰 ι A) : SubmoduleSystem.GeneratedBy 𝒰 ι (sSup s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sSup_empty]; exact .bot ι
  | insert _ _ ih =>
    rw [sSup_insert]
    exact (h _ (Set.mem_insert _ _)).sup (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))

theorem submoduleSystemSInf {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, SubmoduleSystem.GeneratedBy 𝒰 ι A) : SubmoduleSystem.GeneratedBy 𝒰 ι (sInf s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sInf_empty]; exact .top ι
  | insert _ _ ih =>
    rw [sInf_insert]
    exact (h _ (Set.mem_insert _ _)).inf (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
