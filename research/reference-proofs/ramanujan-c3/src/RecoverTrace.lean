import WeightedLevels
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison
noncomputable section
variable {F : Type} [Field F] {n m : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]


open scoped Classical
attribute [local instance] SmoothModule.add SmoothModule.linear





def localUnitImage (v : Ramanujan.Place F) (K : BundleLevel G.group.adelic) (i : I.I)
    (a : G.group.localPoints v) : (ambientBundle I J Λ).V :=
  traceGlue I J Λ v K i (Finsupp.single (↑a : G.group.localPoints v ⧸ localLevel G v K) (1 : ℂ))

theorem localUnitImage_eq (v : Ramanujan.Place F) (K : BundleLevel G.group.adelic) (i : I.I)
    (a : G.group.localPoints v) :
    localUnitImage I J Λ v K i a =
      glueWeight I J Λ K i • (ambientBundle I J Λ).π (atPlace G.group.level v a) (oneCell I J Λ K i 1) := by
  have e := glue_basis I J Λ v K i a 1
  rw [one_smul] at e
  exact congrArg (fun z : (ambientBundle I J Λ).V => glueWeight I J Λ K i • z) e

theorem recover_trace (K U : BundleLevel G.group.adelic) (h : U.group ≤ K.group)
    {d : ℕ} (t : Fin d → G.group.adelic) (ht : ∀ j, t j ∈ K.group)
    (hi : ∀ j l, (t j)⁻¹*t l ∈ U.group → j = l)
    (he : ∀ u ∈ K.group, ∃ j, (t j)⁻¹*u ∈ U.group)
    (hp : ∀ u ∈ K.group, ∃ p : Equiv.Perm (Fin d), ∀ j, (t (p j))⁻¹*(u*t j) ∈ U.group)
    (i : I.I) (v : Ramanujan.Place F) (a : G.group.localPoints v) :
    ∑ j, (ambientBundle I J Λ).π (atPlace G.group.level v a * t j)
      (localUnitImage I J Λ v U i 1) = localUnitImage I J Λ v K i a := by
  have e : localUnitImage I J Λ v U i 1 = glueWeight I J Λ U i • oneCell I J Λ U i 1 := by
    exact congrArg (fun z : (ambientBundle I J Λ).V => glueWeight I J Λ U i • z) (glue_unit I J Λ v U i)
  rw [e]
  exact (weighted_levels I J Λ K U h t ht hi he hp i _).trans (localUnitImage_eq I J Λ v K i a).symm
