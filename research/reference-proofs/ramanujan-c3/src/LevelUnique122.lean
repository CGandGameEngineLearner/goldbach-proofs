import LegIdentity122
import AmbientOnly122
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison GRPoint GRTrace
noncomputable section
attribute [local instance] SmoothModule.add SmoothModule.linear
variable {F : Type} [Field F] {n m : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  (R : AmbientLegs I J Λ B)

variable (L : ∀ K : BundleLevel G.group.adelic, ∀ i,
    LegMaps (CuspidalBundle k I J Λ K.group) (absoluteGaloisGroup F) B.G B.J i)

theorem level_words_unique (stable : PreservesLevels I J Λ R) (act : AmbientAction I J Λ L R) :
    (fun K => wordOperator (L K)) =
    (fun K => wordOperator (levelSystem I J Λ R stable K)) := by
  funext K w
  apply LinearMap.ext
  intro y
  apply ambient_injective I J Λ K
  rw [ambient_transition I J Λ L R act,
    ambient_transition I J Λ _ R (level_action I J Λ R stable act.2)]

theorem generators_from_levels (act : AmbientAction I J Λ L R)
    (hi : ∀ K, TraceLegUnramified B (L K)) : TraceOnGenerators I J Λ R := by
  intro K
  refine Exists.imp (fun S hh => ⟨hh.1,?_⟩) (hi K)
  intro v hv A hA a g x
  exact identity_on_orbit _ (R 2) (traceCoefficient B) (L K 2) (act.1 K 2)
    (pairLegs (show absoluteGaloisGroup F from a.val.val)) (hh.2 v hv A hA a) g x

#print axioms level_words_unique
#print axioms generators_from_levels
