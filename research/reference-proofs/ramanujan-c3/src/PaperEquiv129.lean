import Conclusion129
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
variable (L : ∀ K : BundleLevel G.group.adelic, ∀ n,
    LegMaps (CuspidalBundle k I J P.Λ K.group) (absoluteGaloisGroup F) B.G B.J n)


attribute [local instance] SmoothModule.add SmoothModule.linear

theorem paper_equiv (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B) (act : AmbientAction I J P.Λ L R) :
    PaperConclusion I J P.Λ P.hr P.hc P.hu P.hz (fun K => wordOperator (L K)) ι P.d.element
      (fun w => (Y w).place) (fun w => (Y w).param) ↔
    (let Z := {s : GlobalLabel F ℓ ι B | AmbientOccurs I J P.Λ R P.hr P.hc P.hu P.hz s}
     EveryLocalTempered G π ∧ Z.Nonempty ∧ (∀ w, Nonempty (TameSystem (Y w).place ℓ)) ∧
       ∀ s ∈ Z, ∀ w, ∀ t : TameSystem (Y w).place ℓ,
         FullDegreeAgreement P.d C (Y w).place s t (Y w).param) := by
  have e : {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz
      (fun K => wordOperator (L K)) s} =
      {s | AmbientOccurs I J P.Λ R P.hr P.hc P.hu P.hz s} :=
    Set.ext fun s => (ambient_occurs_iff I J P.Λ R P.hr P.hc P.hu P.hz s L act).symm
  unfold PaperConclusion BundleParameterConclusion
  dsimp only
  rw [e]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact forall_congr' fun s => forall_congr' fun _ => forall_congr' fun w =>
    forall_congr' fun t => (full_iff_twisted P.d (Y w).place C (Y w).param s t).symm

#print axioms paper_equiv
