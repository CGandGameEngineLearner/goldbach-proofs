import Conjectures.LanglandsBridges.Assembly.Core.FiniteRows
open LiuPairCount LiuMass LiuTrace
open scoped Classical
noncomputable section
namespace LiuAssembly
variable {G I P : Type} [Group G] (Γ M : Subgroup G) [TopologicalSpace G] [IsTopologicalGroup G]
  (D : P → RadicalData Γ) (ho : IsOpen (M : Set G))
  (c : I → ℂ) (n : I → ℕ) (b : ∀ i, Fin (n i) → G)

theorem originalTests (S : Finset G)
    (hs : ∀ g, (∃ s ∈ S, g ∈ DoubleCoset.doubleCoset s Γ M) ∨
      (∃ p, ∀ u : (D p).period.N, u.val * g ∈ DoubleCoset.doubleCoset g Γ M))
    (y : Q Γ M) (T : Finset ((P ⊕ I) × G)) :
    ∃ W : Finset (P × G), ∀ stalk : Q Γ M → ComplexData,
      let raw := fun x => str (stalk x)
      let cut := cutTrace Γ M (insert y (S.image (cls Γ M))) stalk
      (∀ z ∈ W, (D z.1).average M ho (fun g => raw (cls Γ M g)) z.2 = 0) →
      (∀ z ∈ T, scalarCheck Γ M D ho c n b raw z) →
      ∀ z ∈ T, scalarCheck Γ M D ho c n b cut z := by
  let S' := insert y (S.image (cls Γ M))
  let raw (a : Q Γ M → ComplexData) (g : G) := str (a (cls Γ M g))
  let van (z : P × G) (a : Q Γ M → ComplexData) := (D z.1).average M ho (raw a) z.2 = 0
  let same (g : G) (a : Q Γ M → ComplexData) := raw a g = cutTrace Γ M S' a (cls Γ M g)
  have agree (g : G) : ∃ W : Finset (P × G), ∀ a, (∀ z ∈ W, van z a) → same g a := by
    by_cases h : cls Γ M g ∈ S'
    · exact ⟨∅,fun a _ => (ite_eq_left h).symm⟩
    rcases hs g with ⟨s,hs',hg⟩ | ⟨p,hp⟩
    · obtain ⟨γ,hγ,k,hk,e⟩ := DoubleCoset.mem_doubleCoset.mp hg
      apply (h _).elim
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨s,hs',by rw [e,cr Γ M k hk,cl Γ M γ hγ]⟩
    · refine ⟨{(p,g)},fun a hv => ?_⟩
      unfold same cutTrace
      rw [ite_eq_right h]
      exact (collapsedAverage Γ M D ho p g hp (fun x => str (a x))).symm.trans
        (hv (p,g) (Finset.mem_singleton_self _))
  let ok (z : (P ⊕ I) × G) (a : Q Γ M → ComplexData) :=
    scalarCheck Γ M D ho c n b (fun x => str (a x)) z →
    scalarCheck Γ M D ho c n b (cutTrace Γ M S' a) z
  have row (z) : ∃ W : Finset (P × G), ∀ a, (∀ w ∈ W, van w a) → ok z a := by
    obtain ⟨F,hF⟩ := finiteRow Γ M D ho c n b z
    obtain ⟨W,hW⟩ := combineFinite van same agree F
    exact ⟨W,fun a ha => hF _ _ (hW a ha)⟩
  obtain ⟨W,hW⟩ := combineFinite van ok row T
  exact ⟨W,fun a ha ht z hz => hW a ha z hz (ht z hz)⟩
end LiuAssembly
#print axioms LiuAssembly.originalTests
