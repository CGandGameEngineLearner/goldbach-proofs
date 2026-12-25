import Conjectures.EmberEdisonNumberTheory.OeisBombieriLangConsequences.PoonenCollisionHypersurface
import Conjectures.EmberEdisonNumberTheory.OeisBombieriLangConsequences.PoonenProjectivePowerPullback

namespace PolynomialMapsFromAlpoge

open MvPolynomial

local notation "P" => (Projectivization ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)))

/-- A single odd-power change with finitely many off-diagonal rational pullback
points for each member of a finite cover suffices for polynomial injectivity. -/
theorem exists_injective_polynomial_of_finite_cover_pullbacks
    {G : MvPolynomial (Fin 2) ℚ} {d n : ℕ} (hG : G.IsHomogeneous d)
    (hd : Odd d) (hn : Odd n) (A : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ))
    (haxis : (poonenPowerPullback n A G).eval ![1, 0] ≠ 0)
    {C : Set (Set P)} (hC : C.Finite) (hCover : collisionHypersurfacePoints G ⊆ ⋃₀ C)
    (hFinite : ∀ T ∈ C,
      (poonenProjectivePowerChange n hn A ⁻¹' (T \ collisionDiagonal)).Finite) :
    ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun x : Fin 2 → ℚ => f.eval x := by
  apply exists_injective_polynomial_of_finite_projective_points
    (poonenPowerPullback n A G) (poonenPowerPullback_isHomogeneous hG n A) (hn.mul hd) haxis
  rw [projectiveCollisionPoints_poonenPowerPullback hG hn A]
  refine (hC.biUnion hFinite).subset ?_
  intro p hp
  have hOff : poonenProjectivePowerChange n hn A p ∈
      collisionHypersurfacePoints G \ collisionDiagonal := by
    rw [← projectiveCollisionPoints_eq_hypersurface_sdiff hG]
    exact hp
  obtain ⟨T, hT, hpT⟩ := Set.mem_sUnion.mp (hCover hOff.1)
  exact Set.mem_iUnion₂.mpr ⟨T, hT, hpT, hOff.2⟩

end PolynomialMapsFromAlpoge

#print axioms PolynomialMapsFromAlpoge.exists_injective_polynomial_of_finite_cover_pullbacks
