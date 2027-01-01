import LegTest122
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

def PreservesLevels : Prop :=
  ∀ (K : BundleLevel G.group.adelic) i, LevelStable (intoAmbient I J Λ K) (R i)

def levelSystem (stable : PreservesLevels I J Λ R) (K : BundleLevel G.group.adelic) (i : ℕ) :
    LegMaps (CuspidalBundle k I J Λ K.group) (absoluteGaloisGroup F) B.G B.J i :=
  levelLeg _ (R i) (ambient_injective I J Λ K) (stable K i)

def AmbientEquivariance : Prop :=
  ∀ g i, LegComparison (MonoidHom.id _) ((ambientBundle I J Λ).π g) (R i) (R i)

theorem level_action (stable : PreservesLevels I J Λ R) (eqv : AmbientEquivariance I J Λ R) :
    AmbientAction I J Λ (levelSystem I J Λ R stable) R :=
  ⟨fun K i => level_compare _ (R i) (ambient_injective I J Λ K) (stable K i),eqv⟩

def TraceOnGenerators : Prop :=
  ∀ K : BundleLevel G.group.adelic, ∃ S : Set (Ramanujan.Place F), S.Finite ∧
    ∀ v ∉ S, ∀ A : ValuationSubring (AlgebraicClosure F), Above v A → ∀ a : A.inertiaSubgroup F,
    ∀ (g : Fin 2 → absoluteGaloisGroup F) (x : CuspidalBundle k I J Λ K.group),
      (R 2).act (traceCoefficient B) (pairLegs (show absoluteGaloisGroup F from a.val.val) * g)
        ((R 2).create (traceCoefficient B) (intoAmbient I J Λ K x)) =
      (R 2).act (traceCoefficient B) g ((R 2).create (traceCoefficient B) (intoAmbient I J Λ K x))

theorem trace_generators_iff (stable : PreservesLevels I J Λ R) :
    TraceOnGenerators I J Λ R ↔ ∀ K, TraceLegUnramified B (levelSystem I J Λ R stable K) := by
  unfold TraceOnGenerators TraceLegUnramified levelSystem
  simp only [orbit_trivial_iff]
  rfl

#print axioms level_action
#print axioms trace_generators_iff
