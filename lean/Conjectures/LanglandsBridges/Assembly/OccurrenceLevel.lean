import Conjectures.LanglandsBridges.Assembly.ArithmeticOccurrence
import Conjectures.LanglandsBridges.Assembly.Core.LocalFamily
import Conjectures.LanglandsBridges.AssemblyInverseCosetFunctional

open LiuSynthesis LiuAssembly AdjointSatake
namespace LiuCuspLink
variable {I : Type} {G : I → Type} [∀ i, Group (G i)] {K L : ∀ i, Subgroup (G i)}

theorem goodLevelSub (U : Set I) (good : ∀ i ∈ U, L i = K i) :
    level G K U ≤ productLevel G K L := by
  intro g hg i
  by_cases hi : i ∈ U
  · rw [good i hi]; exact hg.1 i hi
  · rw [hg.2 i hi]; exact (L i).one_mem

theorem goodLocalSub [DecidableEq I] (U : Set I) (good : ∀ i ∈ U, L i = K i)
    (v : I) (hv : v ∈ U) (a : G v) (ha : a ∈ K v) :
    RestrictedProduct.mulSingle K v a ∈ productLevel G K L := by
  intro i
  by_cases hi : i = v
  · subst i; simpa [good v hv] using ha
  · simp [hi]

theorem finiteMassOfCompact {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] (Γ M : Subgroup H) [DiscreteTopology Γ] (compact : IsCompact (M : Set H)) :
    FiniteMass Γ M := fun x => (Nat.card_pos_iff.mp (LiuPairCount.wt_pos Γ M compact x)).2

#print axioms goodLevelSub
#print axioms goodLocalSub
#print axioms finiteMassOfCompact
end LiuCuspLink
