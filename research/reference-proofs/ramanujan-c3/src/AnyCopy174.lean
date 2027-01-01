import TensorConsequence173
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


theorem any_copy_level (hπ : SmoothAdmissibleUnitary (twistAction π η))
    (hne : e ≠ 0) (K : BundleLevel G.group.adelic) :
    ∃ D : BundleLevel G.group.adelic, D.group ≤ K.group ∧
      ∃ x : fixedSpace (twistAction π η) D.group, x ≠ 0 := by
  obtain ⟨y,hy⟩ := DFunLike.ne_iff.mp hne
  obtain ⟨D,hd,hx⟩ := smooth_level K y hπ
  refine ⟨D,hd,⟨y,hx⟩,fun h => hy ?_⟩
  have z : y = 0 := congrArg Subtype.val h
  simp [z]

theorem any_copy_occurs (hf : BundleFinite k I J Λ)
    (rels : ∀ D, OperatorRelations (S D) B.sub ι)
    (hπ : SmoothAdmissibleUnitary (twistAction π η)) (hne : e ≠ 0)
    (D : BundleLevel G.group.adelic) (x : fixedSpace (twistAction π η) D.group) (hx : x ≠ 0) :
    ∃ E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι,
      OccurringValues k I J Λ hr hc hu hz S E := by
  let _ := hf D
  let j := embedCusp k I J Λ D.group hr hc hu hz D.op
  have hn : j x ≠ 0 := fun h => hx (embedCusp_injective k I J Λ D.group hr hc hu hz D.op
    hπ.1 hne (h.trans j.map_zero.symm))
  choose P hp using fun c => (jointProject (S D) (rels D).commute c).exists
  obtain ⟨c,hc'⟩ := spectrum_exists (S D) P hp (jointSpan _ (rels D).commute) (j x) hn
  obtain ⟨φ,hφ,_⟩ := (rels D).joint_projection (rels D).commute c (P c) (hp c) (j x) hc'
  exact ⟨(rels D).values φ,D,P c,by rw [hφ]; exact hp c,x,hc'⟩
#print axioms any_copy_level
#print axioms any_copy_occurs
