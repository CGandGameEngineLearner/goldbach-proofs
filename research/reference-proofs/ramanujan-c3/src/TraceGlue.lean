import SumGlue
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



def glueWeight : ℂ :=
  Nat.card (cellStab (innerRational (k := k) I J i) Λ.subgroup K.group)

def traceGlue : (cosetModule (localLevel G v K) (localLevel_open v K)).V →ₗ[ℂ]
    (ambientAt I J Λ v).V :=
  glueWeight I J Λ K i • localGlue I J Λ v K i

theorem traceGlue_apply (f : (cosetModule (localLevel G v K) (localLevel_open v K)).V) :
    traceGlue I J Λ v K i f = glueWeight I J Λ K i • localGlue I J Λ v K i f := rfl

theorem traceGlue_equivariant (a : G.group.localPoints v)
    (f : (cosetModule (localLevel G v K) (localLevel_open v K)).V) :
    traceGlue I J Λ v K i ((cosetModule (localLevel G v K) (localLevel_open v K)).π a f) =
      (ambientAt I J Λ v).π a (traceGlue I J Λ v K i f) := by
  exact (congrArg (fun z : (ambientAt I J Λ v).V => glueWeight I J Λ K i • z)
    (glue_equivariant I J Λ v K i a f)).trans
      (map_smul ((ambientAt I J Λ v).π a) _ _).symm

theorem glueWeight_ne (hd : DiscreteTopology ↥((G.group.diagonal k).range ⊔ Λ.subgroup)) :
    glueWeight I J Λ K i ≠ 0 := by
  let := stabilizer_finite _ _ (inner_mixed I J Λ hd i) K
  unfold glueWeight
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

def ambientValue (j : I.I) (g : G.group.adelic) :
    (ambientBundle I J Λ).V →ₗ[ℂ] ℂ :=
  (LinearMap.proj g).comp ((LinearMap.proj j).comp (shiftSpan (bundleFunctions I J Λ)).subtype)

theorem cell_eval (a g : G.group.adelic) :
    ambientValue I J Λ i g ((ambientBundle I J Λ).π a (oneCell I J Λ K i 1)) =
    deltaCell (innerRational (k := k) I J i) Λ.subgroup K.group 1 (g*a) := by
  let f : I.I → G.group.adelic → ℂ :=
    Pi.single i (deltaCell (innerRational (k := k) I J i) Λ.subgroup K.group 1)
  change f i (g*a) = _
  simp [f]

theorem traceGlue_value (a : G.group.localPoints v) (c : ℂ) (g : G.group.adelic) :
    ambientValue I J Λ i g
      (traceGlue I J Λ v K i (Finsupp.single (↑a : G.group.localPoints v ⧸ localLevel G v K) c)) =
    c * Nat.card (orbitFiber (innerRational (k := k) I J i) Λ.subgroup K.group
      (g*atPlace G.group.level v a)) := by
  let T := ambientValue I J Λ i g
  let w := glueWeight I J Λ K i
  have e := congrArg (fun z : (ambientBundle I J Λ).V => T (w • z)) (glue_basis I J Λ v K i a c)
  refine e.trans ?_
  dsimp only [T]
  rw [map_smul,map_smul,cell_eval,fiber_formula _ _ _ Λ.central,
    smul_eq_mul,smul_eq_mul,mul_left_comm]
  rfl
