import Mathlib
namespace LiuSpherical
variable {F : Type} [Field F]

theorem separableFixed {B : Type} [Field B] [Algebra F B] [Normal F B] {x : B} (s : IsSeparable F x)
    (h : ∀ g : B ≃ₐ[F] B, g x = x) :
    ∃ a : F, algebraMap F B a = x := by
  let E := separableClosure F B
  let y : E := ⟨x, mem_separableClosure_iff.mpr s⟩
  have hy : y ∈ Set.range (algebraMap F E) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr
    intro g
    obtain ⟨a, rfl⟩ := AlgEquiv.restrictNormalHom_surjective B g
    apply Subtype.val_injective
    rw [AlgEquiv.restrictNormalHom_apply E a y]
    exact h a
  obtain ⟨a, ha⟩ := hy
  exact ⟨a, congrArg Subtype.val ha⟩


/-- The separable descent predicate in the quasi-split model can be checked
over any finite Galois splitting field of the permutation action. -/
theorem matrixDescent {I : Type} (L : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F L] [IsGalois F L]
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm I)
    (split : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (∀ x : L, g x.val = x.val) → σ g = 1)
    (a : Matrix I I (AlgebraicClosure F)) :
    ((∀ i j, IsSeparable F (a i j)) ∧
      ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        ∀ i j, a (σ g i) (σ g j) = g (a i j)) ↔
      ∃ b : Matrix I I L, (∀ i j, (b i j).val = a i j) ∧
        ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
          ∀ i j, (b (σ g i) (σ g j)).val = g (b i j).val := by
  constructor
  · rintro ⟨hs, he⟩
    have inside (i j : I) : a i j ∈ L := by
      have fixed (g : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure F) :
          g (a i j) = a i j := by
        have hg : σ (g.restrictScalars F) = 1 :=
          split _ (fun x => g.commutes x)
        have h := he (g.restrictScalars F) i j
        rw [hg] at h
        exact h.symm
      obtain ⟨y, hy⟩ := separableFixed (IsSeparable.tower_top L (hs i j)) fixed
      exact hy ▸ (show algebraMap L (AlgebraicClosure F) y ∈ L from y.property)
    exact ⟨Matrix.of fun i j => ⟨a i j, inside i j⟩, fun _ _ => rfl, he⟩
  · rintro ⟨b, hb, he⟩
    constructor
    · intro i j
      rw [← hb i j]
      exact (mem_separableClosure_iff.mp
        (show (b i j).val ∈ separableClosure F (AlgebraicClosure F) from
          le_separableClosure F (AlgebraicClosure F) L (b i j).property))
    · intro g i j
      rw [← hb, ← hb]
      exact he g i j

#print axioms matrixDescent
end LiuSpherical
