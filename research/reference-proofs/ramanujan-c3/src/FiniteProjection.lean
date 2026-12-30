import LocalGlobal
/- Full direct sum; nonzero projection of the zero-extended neutral copy. -/
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v} (T : WordCenter p B G)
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
  {τ : G.group.localPoints v →* Module.End ℂ W} (hτ : LocalFactor G π v τ)
  {Q : LocalWD p.frame (localDual B p)}
  {legs : LeviLegFamily C p} {o : NormalizedOrders F}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}


theorem annihilate_projection {U : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (A P : Module.End ℂ U) (a : ℂ)
    (h : ∀ y, P y ≠ 0 → ∃ n : ℕ, ((A - a • 1)^n) (P y) = 0) :
    (A - a • 1)^Module.finrank ℂ U * P = 0 := by
  apply LinearMap.ext
  intro y
  rw [mul_apply_eq_comp, LinearMap.zero_apply]
  by_cases hy : P y = 0
  · rw [hy, map_zero]
  have u := h y hy
  rw [← Module.End.mem_maxGenEigenspace, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
      Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at u
  exact u

def BundlePowerComparison (s : GlobalLabel F ℓ ι B) : Prop :=
  ∀ (K : BundleLevel G.group.adelic)
    (P : Module.End ℂ (CuspidalBundle k I J Λ K.group)),
    JointProjection (S K) (jointValue s.σ) P →
    ∀ b : ExcursionWord p.weil B.G B.J,
    b.arity = 2 * Module.finrank ℂ (Module.End ℂ (Fin m → ℂ)) →
    (S K (globalizeWord (B := B) p b) - localScalar T hτ.1 d b • 1) ^
      Module.finrank ℂ (CuspidalBundle k I J Λ K.group) * P = 0

theorem bundle_power_iff
    (hf : ∀ K : BundleLevel G.group.adelic, FiniteDimensional ℂ (CuspidalBundle k I J Λ K.group))
    (laws : LeviWordLaws legs o T) (g : LocalInductionGraph legs o τ Q)
    (hq : Q.openOrbit)
    (hp : ∀ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz S s →
      ∀ (t : TameSystem p ℓ) P, WDRestriction s p t P → PureZero P)
    (s : GlobalLabel F ℓ ι B) (hs : AppearsSomewhere k I J Λ hr hc hu hz S s)
    (t : TameSystem p ℓ) :

    BundlePowerComparison T I J Λ d S hτ s ↔ FullDegreeAgreement d C p s t Q := by
  constructor
  · intro h
    obtain ⟨K,hK⟩ := hs
    obtain ⟨P,x,hP,hne,_,_⟩ := bundle_witness k I J Λ K.group hr hc hu hz K.op (S K) s hK
    apply (projected_iff_full T hτ.1 d s t (S K) laws g (hp s ⟨K,hK⟩ t) hq _ hne (hP.1 _)).mp
    intro b hb
    exact ⟨_, DFunLike.congr_fun (h K P hP b hb) (embedCusp k I J Λ K.group hr hc hu hz K.op x)⟩
  intro hm K P hP b hb
  let _ := hf K
  apply annihilate_projection
  intro y hy
  exact (projected_iff_full T hτ.1 d s t (S K) laws g (hp s hs t) hq _ hy (hP.1 y)).mpr hm b hb

#print axioms bundle_power_iff
end ResearchSupport.Defs.Ramanujan.C3
