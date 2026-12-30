import AmbientAction
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison
noncomputable section
attribute [local instance] SmoothModule.add SmoothModule.linear
variable {F : Type} [Field F] {n m : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]

  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e)
  (hu : Cuspidal G k π e) (hz : Λ.subgroup ≤ π.ker)

def neutralFunction (π : G.group.adelic →* End ℂ V) (e : V →ₗ[ℂ] ℂ) :
    V →ₗ[ℂ] (I.I → G.group.adelic → ℂ) := by
  classical
  exact { toFun := fun x i g => if i = I.neutral then e (π g x) else 0
          map_add' := by intros;ext i g;split <;> simp_all
          map_smul' := by intros;ext i g;split <;> simp_all }

omit [IsTopologicalGroup G.group.adelic] in
theorem neutral_right (a : G.group.adelic) (x : V) :
    neutralFunction I π e (π a x) = rightMove a (neutralFunction I π e x) := by
  classical
  funext i g
  change (if i = I.neutral then e (π g (π a x)) else 0) =
    (if i = I.neutral then e (π (g*a) x) else 0)
  rw [map_mul,mul_apply_eq_comp]

theorem level_evaluation (K : BundleLevel G.group.adelic) (x : fixedSpace π K.group) :
    (fun i => (embedCusp k I J Λ K.group hr hc hu hz K.op x i).val) =
      neutralFunction I π e x.val := by
  classical
  funext i g
  unfold embedCusp
  by_cases hi : i = I.neutral
  · subst i
    rw [atNeutral]
    simp [neutralFunction,evaluationMap]
  · rw [offNeutral I _ π e K.group _ x i hi]
    simp [neutralFunction,hi]
