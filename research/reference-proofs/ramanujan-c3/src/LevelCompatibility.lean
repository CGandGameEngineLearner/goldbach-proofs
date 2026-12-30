import BundleSum
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison
noncomputable section
variable {F : Type} [Field F] {n m : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  (L : ∀ K : BundleLevel G.group.adelic, ∀ i,
    LegMaps (CuspidalBundle k I J Λ K.group) (absoluteGaloisGroup F) B.G B.J i)

def LevelLegLaws : Prop :=
  (∀ (K M : BundleLevel G.group.adelic) (h : M.group ≤ K.group) i,
    LegComparison (MonoidHom.id _) (refineBundle k I J Λ h K.compact M.op) (L K i) (L M i)) ∧
  (∀ (K : BundleLevel G.group.adelic) (d : ℕ) (t : Fin d → G.group.adelic)
    (hs : StableCosets t K.group) i,
    LegComparison (MonoidHom.id _) (bundleSum I J Λ K t hs) (L K i) (L K i))

theorem level_compatibility (h : LevelLegLaws I J Λ L) :
    BundleCompatible k I J Λ (fun K => wordOperator (L K)) ∧
    BundleHecke k I J Λ (fun K => wordOperator (L K)) := by
  constructor
  · intro K M le w y
    exact (transport_three_steps (h.1 K M le w.arity) (canonical w) w.legs y).symm
  · intro K d t hs
    refine ⟨bundleSum I J Λ K t hs,?_,bundleSum_eval I J Λ K t hs⟩
    intro w
    exact LinearMap.ext fun y =>
      (transport_three_steps (h.2 K d t hs w.arity) (canonical w) w.legs y).symm

theorem sum_unique (K : BundleLevel G.group.adelic) (d : ℕ) (t : Fin d → G.group.adelic)
    (hs : StableCosets t K.group) (A : End ℂ (CuspidalBundle k I J Λ K.group))
    (h : ∀ y i g, (A y i).val g = ∑ j, (y i).val (g*t j)) : A = bundleSum I J Λ K t hs := by
  exact LinearMap.ext fun y => funext fun i => Subtype.ext (funext fun g => h y i g)
