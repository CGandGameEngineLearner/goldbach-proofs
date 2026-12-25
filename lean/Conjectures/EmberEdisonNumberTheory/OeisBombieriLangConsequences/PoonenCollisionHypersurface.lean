import Conjectures.EmberEdisonNumberTheory.OeisBombieriLangConsequences.PoonenProjectivePointSet

namespace PolynomialMapsFromAlpoge

open MvPolynomial

/-- The equation of Poonen's collision hypersurface in four homogeneous coordinates. -/
noncomputable def collisionEquation (G : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial (Fin 2 ⊕ Fin 2) ℚ :=
  rename Sum.inl G - rename Sum.inr G

theorem collisionEquation_isHomogeneous {G : MvPolynomial (Fin 2) ℚ} {d : ℕ}
    (hG : G.IsHomogeneous d) : (collisionEquation G).IsHomogeneous d :=
  hG.rename_isHomogeneous.sub hG.rename_isHomogeneous

@[simp]
theorem eval_collisionEquation (G : MvPolynomial (Fin 2) ℚ) (x y : Fin 2 → ℚ) :
    (collisionEquation G).eval (Sum.elim x y) = G.eval x - G.eval y := by
  rw [collisionEquation, map_sub, eval_rename, eval_rename]
  rfl

/-- The projective rational zeros of the collision equation for a homogeneous form. -/
def collisionHypersurfacePoints (G : MvPolynomial (Fin 2) ℚ) :
    Set (Projectivization ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ))) :=
  {p | (collisionEquation G).eval (Sum.elim p.rep.1 p.rep.2) = 0}

/-- The projective line on which the two inputs coincide. -/
def collisionDiagonal : Set (Projectivization ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ))) :=
  {p | p.rep.1 = p.rep.2}

/-- A homogeneous collision is non-diagonal precisely when its projective point
lies on the collision hypersurface outside the diagonal line. -/
theorem projectiveCollisionPoints_eq_hypersurface_sdiff
    {G : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hG : G.IsHomogeneous d) :
    projectiveCollisionPoints G = collisionHypersurfacePoints G \ collisionDiagonal := by
  ext p
  change (∃ (x y : Fin 2 → ℚ) (h : (x, y) ≠ 0),
      Projectivization.mk ℚ (x, y) h = p ∧ x ≠ y ∧ G.eval x = G.eval y) ↔
    (collisionEquation G).eval (Sum.elim p.rep.1 p.rep.2) = 0 ∧ p.rep.1 ≠ p.rep.2
  rw [eval_collisionEquation, sub_eq_zero]
  constructor
  · rintro ⟨x, y, h, hp, hxy, heq⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ (x, y) p.rep h p.rep_ne_zero).mp
      (hp.trans p.mk_rep.symm)
    rw [Units.smul_def] at hc
    have hx : (c : ℚ) • p.rep.1 = x := congrArg Prod.fst hc
    have hy : (c : ℚ) • p.rep.2 = y := congrArg Prod.snd hc
    constructor
    · rw [← hx, ← hy, hG.eval_smul, hG.eval_smul] at heq
      exact mul_left_cancel₀ (pow_ne_zero _ (Units.ne_zero c)) heq
    · intro hdiag
      apply hxy
      rw [← hx, ← hy, hdiag]
  · rintro ⟨heq, hxy⟩
    exact ⟨p.rep.1, p.rep.2, p.rep_ne_zero, p.mk_rep, hxy, heq⟩

/-- Finiteness outside the diagonal on the explicit hypersurface implies
the existence of a rational polynomial injection. -/
theorem exists_injective_polynomial_of_finite_off_diagonal_hypersurface
    (G : MvPolynomial (Fin 2) ℚ) {d : ℕ} (hG : G.IsHomogeneous d)
    (hd : Odd d) (haxis : G.eval ![1, 0] ≠ 0)
    (hfinite : (collisionHypersurfacePoints G \ collisionDiagonal).Finite) :
    ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun x : Fin 2 → ℚ => f.eval x := by
  apply exists_injective_polynomial_of_finite_projective_points G hG hd haxis
  rw [projectiveCollisionPoints_eq_hypersurface_sdiff hG]
  exact hfinite

end PolynomialMapsFromAlpoge

#print axioms PolynomialMapsFromAlpoge.projectiveCollisionPoints_eq_hypersurface_sdiff
#print axioms PolynomialMapsFromAlpoge.exists_injective_polynomial_of_finite_off_diagonal_hypersurface
