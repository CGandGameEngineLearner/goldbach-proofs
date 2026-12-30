import Support174
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (hr : RationalEval k (twistAction π η) e) (hc : CompactModuloCenter G k (twistAction π η) e)
  (hu : Cuspidal G k (twistAction π η) e) (hz : Λ.subgroup ≤ (twistAction π η).ker)
  (S : BundleOperators k I J Λ B)
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {τ : G.group.localPoints v →* Module.End ℂ W}
  {Q : LocalWD p.frame (localDual B p)}
  {legs : LeviLegFamily C p} {o : NormalizedOrders F}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

open GRPoint WordComparison Conjectures.GeneralizedRamanujan


variable (P : DegreeSetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

open SplitSatake

variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)


variable (K₀ : BundleLevel G.group.adelic)
    (A : ExcursionWord (absoluteGaloisGroup F) B.G B.J →
      End ℂ (cuspUnion k I J P.Λ K₀))


variable (T : BundleOperators k I J P.Λ B)
    (extA : CuspExtension k I J P.Λ K₀ T A)
    (hf : BundleFinite k I J P.Λ)
    (hπ : SmoothAdmissibleUnitary (twistAction π P.η))
    (comm : ∀ K i j, Commute (T K i) (T K j))
    (hecke : BundleHecke k I J P.Λ T)
include extA hf hπ comm hecke

theorem common_copy_test (s : GlobalLabel F ℓ ι B)
    (K : BundleLevel G.group.adelic) (x : fixedSpace (twistAction π P.η) K.group) (hx : x ≠ 0)
    (Q : End ℂ (CuspidalBundle k I J P.Λ K.group)) (hq : JointProjection (T K) (jointValue s.σ) Q) :
    OccursForRepresentation I J P K₀ A s ↔
    ∃ e' : V →ₗ[ℂ] ℂ, e' ≠ 0 ∧
    ∃ (hr' : RationalEval k (twistAction π P.η) e')
      (hc' : CompactModuloCenter G k (twistAction π P.η) e')
      (hu' : Cuspidal G k (twistAction π P.η) e'),
      Q (embedCusp k I J P.Λ K.group hr' hc' hu' P.hz K.op x) ≠ 0 := by
  unfold OccursForRepresentation
  apply exists_congr
  intro e'
  apply and_congr_right
  intro hne
  apply exists_congr
  intro hr'
  apply exists_congr
  intro hc'
  apply exists_congr
  intro hu'
  exact (cusp_occurs_iff I J P.Λ (cuspIn k I J P.Λ K₀) A hr' hc' hu' P.hz s T
    (fun _ _ _ => rfl) extA).trans
    (appearance_fixed_test k I J P.Λ hr' hc' hu' P.hz T s hf hπ hne comm
      (extension_compatible k I J P.Λ K₀ T A extA) hecke K x hx Q hq)
#print axioms common_copy_test
