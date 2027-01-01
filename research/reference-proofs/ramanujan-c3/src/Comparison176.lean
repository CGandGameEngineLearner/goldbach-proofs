import Intrinsic176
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


theorem full_comparison_iff (fs : ∀ w, LeviFSAt C (Y w).place) (hf : GlobalCenterReadings Y fs) :
    FullComparison I J P.Λ P.d P.hz K₀ A ι
      (fun w => (Y w).place) (fun w => (Y w).centers) (fun w => (Y w).order) ↔
    RepresentationConclusion I J P Y K₀ A ι fs := by
  have he (w) (Q) : FSAssignment (fs w) (Y w).order Q π ↔
      V1Assignment (Y w).centers (Y w).order Q π :=
    assignment_reads_iff (fs w) (Y w).centers _ _ (levi_separation C (Y w).place)
      (hf w).1 (hf w).2 π
  constructor
  · rintro ⟨ht,hz,hu,hq,h⟩
    refine ⟨ht,hz,hu,fun w => (hq w).imp (fun Q => (he w Q).mpr),?_⟩
    intro s hs w Q hQ t
    exact (uniform_local_iff P.d C s (Y w).place t
      (fun U => V1Assignment (Y w).centers (Y w).order U π)).mpr
      (h s hs w t) Q ((he w Q).mp hQ)
  · rintro ⟨ht,hz,hu,hq,h⟩
    refine ⟨ht,hz,hu,fun w => (hq w).imp (fun Q => (he w Q).mp),?_⟩
    intro s hs w t
    apply (uniform_local_iff P.d C s (Y w).place t
      (fun U => V1Assignment (Y w).centers (Y w).order U π)).mp
    exact fun Q hQ => h s hs w Q ((he w Q).mpr hQ) t
#print axioms full_comparison_iff
