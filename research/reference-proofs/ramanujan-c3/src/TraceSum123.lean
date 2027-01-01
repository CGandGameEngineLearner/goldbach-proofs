import TraceEntry123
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



variable (v : Ramanujan.Place F) (K : BundleLevel G.group.adelic) (i : I.I)

theorem trace_sum (j : I.I) (g : G.group.adelic)
    (x : G.group.localPoints v ⧸ localLevel G v K →₀ ℂ) :
    ambientValue I J Λ j g (traceGlue I J Λ v K i x) =
      x.sum (fun q c => c * fiberEntry I J Λ v K i j g q) := by
  let T : (G.group.localPoints v ⧸ localLevel G v K →₀ ℂ) →ₗ[ℂ] ℂ :=
    (ambientValue I J Λ j g).comp (traceGlue I J Λ v K i)
  have e : T = Finsupp.lift ℂ ℂ _ (fiberEntry I J Λ v K i j g) := by
    apply Finsupp.lhom_ext
    intro q c
    exact (trace_entry I J Λ v K i j g q c).trans (by simp [Finsupp.lift_apply])
  exact DFunLike.congr_fun e x

theorem trace_ext (x y : (ambientBundle I J Λ).V)
    (h : ∀ j g, ambientValue I J Λ j g x = ambientValue I J Λ j g y) : x = y := by
  exact Subtype.ext (funext fun j => funext fun g => h j g)

#print axioms trace_sum
#print axioms trace_ext
