import Conjectures.LanglandsBridges.Assembly.ConstantTerm.Support
import Conjectures.LanglandsBridges.Assembly.Core.InverseTests

open LiuSynthesis Conjectures.LanglandsBridges

namespace LiuAssembly
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
    [DecidableEq I] (L : ∀ i, Subgroup (G i))
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, T2Space (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))]
    (U : Set I) (Γ : Subgroup (Adeles G K)) [DiscreteTopology Γ]
    {P : Type} (D : P → Period Γ)
    (J X : U → Type) [∀ v, CommGroup (X v)]
    (a : ∀ v, J v → G v.val)
    (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
    (t : ∀ v, X v →* ℂˣ)
    (n m : ∀ v, J v → ℕ)
    (b : ∀ v j, Fin (n v j) → G v.val) (q : ∀ v j, Fin (m v j) → G v.val)

/-- For a genuine cuspidal application D must cover all required proper
parabolics, with their unipotent radicals and invariant quotient measures.
Finite test functions need no support input. -/
theorem cuspidalInverseTests
    (hK : ∀ i, IsCompact (K i : Set (G i))) (hU : (Uᶜ).Finite)
    (hgood : ∀ i ∈ U, L i = K i)
    (hbad : ∀ i ∉ U, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (hr : ReductionBound D)
    (cover : ∀ (v : U) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    (hq : ∀ v j, Reps (K v.val) (a v j)⁻¹ (m v j) (q v j))
    (σ : ∀ v : U, G v.val → G v.val) (hi : ∀ v, Function.Involutive (σ v))
    (hm : ∀ v g h, σ v (g * h) = σ v h * σ v g)
    (hc : ∀ v g, σ v g ∈ DoubleCoset.doubleCoset g (K v.val) (K v.val))
    (htest : ∀ F : Finset (Σ v : U, J v), ∃ f ∈ locallyConstantQuotient Γ, f ≠ 0 ∧
      (∀ p g, (D p).term f g = 0) ∧
      (∀ z : Adeles G K, (∀ i, z i ∈ L i) → ∀ g, f (g * z) = f g) ∧
      ∀ z ∈ F, ∀ g, ∑ i, f (g * RestrictedProduct.mulSingle K z.1.val (q z.1 z.2 i)) =
        ev z.1 z.2 (t z.1) * f g) :
    ∃ ρ : Representation ℂ (Adeles G K) (cuspSpace D),
      (∀ a f g, (ρ a f).val g = f.val (g * a)) ∧ Realizes G K U ρ J X a ev t := by
  obtain ⟨τ,_,hτ⟩ := occursOfDoubleCosets Γ (cuspSpace D)
    (cuspSpace_left D) (cuspSpace_right D) (cuspSpace_loc D) (cuspSpace_mod D)
    (cuspSpace_finite D hr)
  have hop : ∀ i, IsOpen (K i : Set (G i)) := Fact.out
  obtain ⟨M,ho,hcomp,hM,_⟩ := AdelicUniformBadLevel I G K U (cuspSpace D) τ
    (fun i => ⟨hop i,hK i⟩) hU hτ.2.1 hτ.2.2 L hgood hbad
  apply inverseTests G K L U Γ (cuspSpace D) J X a ev t n m b q hK hU hgood hbad
    (cuspSpace_left D) (cuspSpace_right D) (cuspSpace_star D)
    (cuspSpace_loc D) (cuspSpace_mod D) (cuspSpace_finite D hr)
    cover hb hq σ hi hm hc
  intro F
  obtain ⟨f,hf,hne,ht,hfix,he⟩ := htest F
  have hker := (mem_periodKernel D f).mpr ⟨hf,ht⟩
  have hmem := mem_cuspSpace_of_level D hr M ho hcomp f hker
    (fun z hz => hfix z ((hM z).mp hz))
  refine ⟨f,hmem,hne,?_,he⟩
  intro i k hk
  apply hfix
  intro j
  by_cases e : j = i
  · subst j
    simpa
  · simp [e]

end LiuAssembly

#print axioms LiuAssembly.cuspidalInverseTests
