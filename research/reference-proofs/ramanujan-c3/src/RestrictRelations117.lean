import MatrixContinuity117
namespace ResearchSupport.Defs.Ramanujan.C3
open Module WordComparison
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
  {Γ U W : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]
  {G J : Subgroup Aˣ} {ℓ : ℕ} [Fact ℓ.Prime]
  (R : ExcursionWord Γ G J → Module.End ℂ W)
  (h : J ≤ G) (ι : PadicAlgCl ℓ ≃+* ℂ)

structure AmbientIdentities : Prop where
  constants : ∀ {n} (x : Fin n → Γ) (z : ℂ), R (wordOfTest h (algebraMap ℂ _ z) x) =
    algebraMap ℂ _ z
  additive : ∀ {n} (x : Fin n → Γ) f g, R (wordOfTest h (f+g) x) =
    R (wordOfTest h f x) + R (wordOfTest h g x)
  multiplicative : ∀ {n} (x : Fin n → Γ) f g, R (wordOfTest h (f*g) x) =
    R (wordOfTest h f x) * R (wordOfTest h g x)
  substitution : ∀ {n m} (s : Fin m → LegExpr n) (x : Fin n → Γ) f,
    R (wordOfTest h (LegExpr.pull G J s f) x) = R (wordOfTest h f (LegExpr.applyTo s x))
  matrix : ∀ {n} (f : invariantTuples G J n) (w : W) (l : Module.Dual ℂ W),
    Continuous fun x => ι.symm (l (R (wordOfTest h f x) w))

theorem restrict_relations [Module.Finite ℂ U]
    (L : ∀ n, LegMaps U Γ G J n)
    (e : U →ₗ[ℂ] W) (he : Function.Injective e)
    (ht : ∀ i u, e ((wordOperator L) i u) = R i (e u))
    (H : AmbientIdentities R h ι) : OperatorRelations (wordOperator L) h ι where
  representative i := by
    apply Subtype.ext
    let w := wordOfTest h i.asTest i.legs
    change threeSteps (L i.arity) i.legs (canonical w) = wordOperator L i
    apply wordOperator_eq
    intro a
    exact (cyclic_coefficient (evalLegs G w.test) a).trans
      (congrFun (test_roundtrip h i.legs i.asTest) a)
  constants x z := by
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    apply he
    change e ((wordOperator L) _ u) = e (z • u)
    rw [ht,H.constants,map_smul]
    rfl
  additive x f g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    apply he
    change e ((wordOperator L) _ u) = e ((wordOperator L) _ u + (wordOperator L) _ u)
    rw [map_add,ht,ht,ht,H.additive]
    rfl
  multiplicative x f g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    apply he
    change e ((wordOperator L) _ u) = e ((wordOperator L) _ ((wordOperator L) _ u))
    rw [ht,ht,ht,H.multiplicative]
    rfl
  substitution s x f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    apply he
    change e ((wordOperator L) _ u) = e ((wordOperator L) _ u)
    rw [ht,ht,H.substitution]
  continuous f l := by
    let E : wordAlgebra (wordOperator L) →ₗ[ℂ] (U →ₗ[ℂ] W) :=
      (LinearMap.compRight ℂ e).comp (wordAlgebra (wordOperator L)).val.toLinearMap
    have hi : Function.Injective E := by
      intro x y eq
      exact Subtype.ext (LinearMap.ext fun u => he (DFunLike.congr_fun eq u))
    apply matrix_continuity ι E hi (fun x => operatorTest (wordOperator L) h x f) _ l
    intro u q
    change Continuous fun x => ι.symm (q (e ((wordOperator L) (wordOfTest h f x) u)))
    simp_rw [ht]
    exact H.matrix f (e u) q

#print axioms restrict_relations
