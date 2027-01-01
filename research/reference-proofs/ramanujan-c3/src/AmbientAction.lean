import IntoAmbient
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
  (L : ∀ K : BundleLevel G.group.adelic, ∀ i,
    LegMaps (CuspidalBundle k I J Λ K.group) (absoluteGaloisGroup F) B.G B.J i)

abbrev AmbientLegs (B : MatrixFrame F m) :=
  ∀ i, LegMaps (ambientBundle I J Λ).V (absoluteGaloisGroup F) B.G B.J i

variable (R : AmbientLegs I J Λ B)
def AmbientAction : Prop :=
  (∀ K i, LegComparison (MonoidHom.id _) (intoAmbient I J Λ K) (L K i) (R i)) ∧
  ∀ g i, LegComparison (MonoidHom.id _) ((ambientBundle I J Λ).π g) (R i) (R i)

theorem ambient_transition (h : AmbientAction I J Λ L R) (K : BundleLevel G.group.adelic)
    (w : ExcursionWord (absoluteGaloisGroup F) B.G B.J) (y : CuspidalBundle k I J Λ K.group) :
    intoAmbient I J Λ K (wordOperator (L K) w y) = wordOperator R w (intoAmbient I J Λ K y) :=
  (transport_three_steps (h.1 K w.arity) (canonical w) w.legs y).symm

theorem ambient_compatible (h : AmbientAction I J Λ L R) :
    BundleCompatible k I J Λ (fun K => wordOperator (L K)) := by
  intro K M le w y
  apply ambient_injective I J Λ M
  exact (ambient_transition I J Λ L R h K w y).trans
    (ambient_transition I J Λ L R h M w (refineBundle k I J Λ le K.compact M.op y)).symm

theorem ambient_hecke (h : AmbientAction I J Λ L R) :
    BundleHecke k I J Λ (fun K => wordOperator (L K)) := by
  intro K d t hs
  refine ⟨bundleSum I J Λ K t hs,?_,bundleSum_eval I J Λ K t hs⟩
  intro w
  apply LinearMap.ext
  intro y
  change bundleSum I J Λ K t hs (wordOperator (L K) w y) =
    wordOperator (L K) w (bundleSum I J Λ K t hs y)
  apply ambient_injective I J Λ K
  let j := intoAmbient I J Λ K
  let π := (ambientBundle I J Λ).π
  let T := wordOperator R w
  have law (a : Fin d) : π (t a) (j (wordOperator (L K) w y)) = T (π (t a) (j y)) :=
    (congrArg (π (t a)) (ambient_transition I J Λ L R h K w y)).trans
      (transport_three_steps (h.2 (t a) w.arity) (canonical w) w.legs (j y)).symm
  exact (ambient_sum I J Λ K d t hs _).trans ((Finset.sum_congr rfl (fun a _ => law a)).trans
    ((map_sum T (fun a => π (t a) (j y)) Finset.univ).symm.trans
      ((congrArg T (ambient_sum I J Λ K d t hs y).symm).trans
        (ambient_transition I J Λ L R h K w _).symm)))
