import Conjectures.LanglandsBridges.Assembly.ConstantTerm.Boundary

open LiuSynthesis
namespace LiuAssembly
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} {P I : Type}

/-- Unnormalized finite right convolution on actual functions. -/
noncomputable def rightSumOp {m : ℕ} (v : Fin m → G) : Module.End ℂ (G → ℂ) where
  toFun f g := ∑ j, f (g * v j)
  map_add' f h := by funext g; simp only [Pi.add_apply,Finset.sum_add_distrib]
  map_smul' a f := by
    funext g
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]

/-- Converts finite level tests on functions into tests with zero periods.
Each output witness can be obtained by running the original tests on F ∪ S. -/
theorem insertPeriodTests [Finite P] (D : P → Period Γ) (M : Subgroup G)
    (c : I → ℂ) (n : I → ℕ) (b : ∀ i, Fin (n i) → G)
    (hsep : ∀ p, SeparatesBoundary (fun i => rightSumOp (b i)) c (levelBoundary (D p) M))
    (ht : ∀ F : Finset I, ∃ f ∈ locallyConstantQuotient Γ, f ≠ 0 ∧
      (∀ k ∈ M, ∀ g, f (g * k) = f g) ∧
      ∀ i ∈ F, ∀ g, ∑ j, f (g * b i j) = c i * f g) :
    ∀ F : Finset I, ∃ f ∈ locallyConstantQuotient Γ, f ≠ 0 ∧
      (∀ p g, (D p).term f g = 0) ∧
      (∀ k ∈ M, ∀ g, f (g * k) = f g) ∧
      ∀ i ∈ F, ∀ g, ∑ j, f (g * b i j) = c i * f g := by
  classical
  obtain ⟨S,hS⟩ := finitePeriodVanishAtLevel D (fun i => rightSumOp (b i)) c n b
    (fun _ _ _ => rfl) M hsep
  intro F
  obtain ⟨f,hf,hne,hM,he⟩ := ht (F ∪ S)
  refine ⟨f,hf,hne,hS f hf hM ?_,hM,fun i hi => he i (Finset.mem_union.mpr (Or.inl hi))⟩
  exact fun i hi => funext (he i (Finset.mem_union.mpr (Or.inr hi)))

end LiuAssembly
#print axioms LiuAssembly.insertPeriodTests
