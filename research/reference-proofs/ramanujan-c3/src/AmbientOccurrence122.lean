import LevelsIff122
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

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e)
  (hu : Cuspidal G k π e) (hz : Λ.subgroup ≤ π.ker)
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (s : GlobalLabel F ℓ ι B)

def AmbientOccursAt (K : BundleLevel G.group.adelic) : Prop :=
  ∃ T : ExcursionWord (absoluteGaloisGroup F) B.G B.J →
        Module.End ℂ (CuspidalBundle k I J Λ K.group),
    (∀ w y, intoAmbient I J Λ K (T w y) = wordOperator R w (intoAmbient I J Λ K y)) ∧
    AppearsOnBundle k I J Λ K.group T s hr hc hu hz K.op

def AmbientOccurs : Prop :=
  ∃ K, AmbientOccursAt I J Λ R hr hc hu hz s K

variable (L : ∀ K : BundleLevel G.group.adelic, ∀ i,
    LegMaps (CuspidalBundle k I J Λ K.group) (absoluteGaloisGroup F) B.G B.J i)

theorem ambient_occurs_at_iff (act : AmbientAction I J Λ L R) (K : BundleLevel G.group.adelic) :
    AmbientOccursAt I J Λ R hr hc hu hz s K ↔
    AppearsAt k I J Λ hr hc hu hz (fun M => wordOperator (L M)) s K := by
  constructor
  · rintro ⟨T,ht,h⟩
    have eT : T = wordOperator (L K) := by
      funext w
      apply LinearMap.ext
      intro y
      apply ambient_injective I J Λ K
      exact (ht w y).trans (ambient_transition I J Λ L R act K w y).symm
    subst T
    exact h
  exact fun h => ⟨_,ambient_transition I J Λ L R act K,h⟩

theorem ambient_occurs_iff (act : AmbientAction I J Λ L R) :
    AmbientOccurs I J Λ R hr hc hu hz s ↔
    AppearsSomewhere k I J Λ hr hc hu hz (fun M => wordOperator (L M)) s :=
  exists_congr (ambient_occurs_at_iff I J Λ R hr hc hu hz s L act)

#print axioms ambient_occurs_iff
