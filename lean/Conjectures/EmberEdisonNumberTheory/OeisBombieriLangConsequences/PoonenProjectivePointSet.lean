import Mathlib.LinearAlgebra.Projectivization.Basic
import Conjectures.EmberEdisonNumberTheory.OeisBombieriLangConsequences.PoonenProjectiveCollisions

namespace PolynomialMapsFromAlpoge

open MvPolynomial

/-- The projective classes of pairs of distinct rational inputs with the same value. -/
def projectiveCollisionPoints (G : MvPolynomial (Fin 2) ℚ) :
    Set (Projectivization ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ))) :=
  {p | ∃ (x y : Fin 2 → ℚ) (h : (x, y) ≠ 0),
    Projectivization.mk ℚ (x, y) h = p ∧ x ≠ y ∧ G.eval x = G.eval y}

/-- A finite set of off-diagonal projective collision points suffices for a
polynomial injection on the rational plane. -/
theorem exists_injective_polynomial_of_finite_projective_points
    (G : MvPolynomial (Fin 2) ℚ) {d : ℕ} (hG : G.IsHomogeneous d)
    (hd : Odd d) (haxis : G.eval ![1, 0] ≠ 0)
    (hfinite : (projectiveCollisionPoints G).Finite) :
    ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun x : Fin 2 → ℚ => f.eval x := by
  classical
  refine exists_injective_polynomial_of_finite_projective_collisions
    G hG hd haxis (hfinite.toFinset.image Projectivization.rep) ?_
  intro x y hxy hvalue
  have hp : (x, y) ≠ 0 := by
    intro h
    exact hxy ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
  let p := Projectivization.mk ℚ (x, y) hp
  have hmem : p ∈ hfinite.toFinset :=
    hfinite.mem_toFinset.mpr ⟨x, y, hp, rfl, hxy, hvalue⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ (x, y) p.rep hp p.rep_ne_zero).mp
    p.mk_rep.symm
  rw [Units.smul_def] at hc
  exact ⟨p.rep, Finset.mem_image_of_mem _ hmem, (c : ℚ), Units.ne_zero c,
    (congrArg Prod.fst hc).symm, (congrArg Prod.snd hc).symm⟩

end PolynomialMapsFromAlpoge

#print axioms PolynomialMapsFromAlpoge.exists_injective_polynomial_of_finite_projective_points
