import EveryTest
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

variable (L : ∀ K : BundleLevel G.group.adelic, ∀ n,
    LegMaps (CuspidalBundle k I J Λ K.group) (absoluteGaloisGroup F) B.G B.J n)

theorem one_vector_all_places (C : PinnedAction D)
    (red : GeomReductive (neutral B))
    (esc : EscapeAll (G := G) k I J Λ)
    (rels : ∀ K, OperatorRelations (wordOperator (L K)) B.sub ι)
    (ha : ∀ K, SectorSupport B (L K)) (hi : ∀ K, TraceLegUnramified B (L K))
    (h0 : GenericUnitaryCusp G k π)
    (hπ : SmoothAdmissibleUnitary (twistAction π η)) (hne : e ≠ 0) (hℓ : ringChar F ≠ ℓ)
    (hg : GloballyGeneric G k (twistAction π η) e)
    (compat : BundleCompatible k I J Λ (fun K => wordOperator (L K)))
    (hecke : BundleHecke k I J Λ (fun K => wordOperator (L K))) :
    let A := fun K => wordOperator (L K)
    let Y := {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J Λ hr hc hu hz A s}
    Y.Nonempty ∧ (GlobalLabel.values '' Y).Finite ∧
      ∀ H : BundleLevel G.group.adelic,
        ∃ K : BundleLevel G.group.adelic, K.group ≤ H.group ∧
          (∃ x : fixedSpace (twistAction π η) K.group, x ≠ 0) ∧
          ∀ x : fixedSpace (twistAction π η) K.group, x ≠ 0 →
            EveryLabelTest I J Λ d hr hc hu hz A ι C K x := by
  let A := fun K => wordOperator (L K)
  have hf := finite_by_points k I J Λ esc
  have real : SpectralRealization (ι := ι) I J Λ hr hc hu hz A := by
    intro E hE
    exact (Set.ext_iff.mp (point_spectrum k I J Λ hr hc hu hz L red esc rels ha hi hπ hne hℓ) E).mp hE
  obtain ⟨fin,ne⟩ := point_spectrum_finite k I J Λ hr hc hu hz L red esc rels ha hi hπ hne hℓ hg compat hecke
  refine ⟨Set.image_nonempty.mp ne,fin,fun H => ?_⟩
  obtain ⟨_,_,K,hK,x,hx⟩ := full_support_finite k I J Λ hr hc hu hz A hf hπ
    (fun K => (rels K).commute) compat hecke hg H
  exact ⟨K,hK,⟨x,hx⟩,every_test I J Λ d hr hc hu hz A C hf rels real h0 hπ hne hℓ compat hecke K⟩
