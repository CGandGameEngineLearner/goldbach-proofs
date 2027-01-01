import Common174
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

theorem finite_all_copy_values (ι : PadicAlgCl ℓ ≃+* ℂ) :
    Set.Finite ((fun s : GlobalLabel F ℓ ι B => jointValue (J := B.J) s.σ) ''
      {s | OccursForRepresentation I J P K₀ A s}) := by
  obtain ⟨K,_,x,hx⟩ := any_copy_level hπ P.hne K₀
  let _ := hf K
  choose Q hQ using fun c => (jointProject (T K) (comm K) c).exists
  apply (finite_projection_family (T K) Q hQ (jointSpan (T K) (comm K))).subset
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨e',_,hr',hc',hu',hn⟩ := (common_copy_test I J P K₀ A T extA hf hπ comm hecke s
    K x hx _ (hQ _)).mp hs
  change Q (jointValue s.σ) ≠ 0
  intro eq
  exact hn (by rw [eq];rfl)
#print axioms finite_all_copy_values
