import ReadVector
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module
noncomputable section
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

def VectorPower (K : BundleLevel G.group.adelic)
    (x : fixedSpace (twistAction π η) K.group) : Prop :=
  ∀ b : ExcursionWord p.weil B.G B.J,
    b.arity = 2 * finrank ℂ (Module.End ℂ (Fin m → ℂ)) →
    ((S K (globalizeWord (B := B) p b) - localScalar T hτ.1 d b • 1) ^
      finrank ℂ (CuspidalBundle k I J Λ K.group))
      (embedCusp k I J Λ K.group hr hc hu hz K.op x) = 0

def SpectralRealization : Prop :=
    ∀ E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι,
      OccurringValues k I J Λ hr hc hu hz S E →
      ∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz S s ∧ s.values = E

theorem realized_component (hf : BundleFinite k I J Λ)
    (rels : ∀ K, OperatorRelations (S K) B.sub ι)
    (realize : SpectralRealization (ι := ι) I J Λ hr hc hu hz S)
    (K : BundleLevel G.group.adelic) (x : fixedSpace (twistAction π η) K.group)
    (c : ExcursionWord (absoluteGaloisGroup F) B.G B.J → ℂ)
    (P : End ℂ (CuspidalBundle k I J Λ K.group)) (hp : JointProjection (S K) c P)
    (hy : P (embedCusp k I J Λ K.group hr hc hu hz K.op x) ≠ 0) :
    ∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz S s ∧ jointValue s.σ = c := by
  have := hf K
  obtain ⟨χ,hχ,_⟩ := (rels K).joint_projection (rels K).commute c P hp _ hy
  obtain ⟨s,hs,he⟩ := realize ((rels K).values χ)
    ⟨K,P,by rw [hχ];exact hp,x,hy⟩
  exact ⟨s,hs,(congrArg ExcursionValues.readWord he).trans hχ⟩


theorem vector_all_labels (hf : BundleFinite k I J Λ)
    (rels : ∀ K, OperatorRelations (S K) B.sub ι)
    (realize : SpectralRealization (ι := ι) I J Λ hr hc hu hz S)
    (hπ : SmoothAdmissibleUnitary (twistAction π η)) (hne : e ≠ 0)
    (compat : BundleCompatible k I J Λ S) (hecke : BundleHecke k I J Λ S)
    (laws : LeviWordLaws legs o T) (g : LocalInductionGraph legs o τ Q)
    (hq : Q.openOrbit)
    (hp : ∀ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz S s →
      ∀ (t : TameSystem p ℓ) P, WDRestriction s p t P → PureZero P)
    (K : BundleLevel G.group.adelic) (x : fixedSpace (twistAction π η) K.group)
    (hx : x ≠ 0) (t : TameSystem p ℓ) :
    VectorPower T I J Λ d hr hc hu hz S hτ K x ↔
      ∀ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz S s →
        FullDegreeAgreement d C p s t Q := by
  have := hf K
  let y := embedCusp k I J Λ K.group hr hc hu hz K.op x
  have comm := fun K => (rels K).commute
  constructor
  · intro hv s hs
    obtain ⟨P,hP,_⟩ := jointProject (S K) (comm K) (jointValue s.σ)
    have hy : P y ≠ 0 :=
      (spectrum_test k I J Λ hr hc hu hz S _ hf hπ comm compat hecke K x hx P hP).mp
        ((label_values_appear k I J Λ hr hc hu hz S hf comm hπ.1 hne s).mp hs)
    apply (projected_iff_full T hτ.1 d s t (S K) laws g (hp s hs t) hq _ hy (hP.1 y)).mp
    intro b hb
    exact (single_component (S K) (comm K) _ _ y).mp (hv b hb) _ P hP hy
  · intro h b hb
    apply (single_component (S K) (comm K) _ _ y).mpr
    intro c P hP hy
    obtain ⟨s,hs,rfl⟩ := realized_component I J Λ hr hc hu hz S hf rels realize K x c P hP hy
    exact (projected_iff_full T hτ.1 d s t (S K) laws g (hp s hs t) hq _ hy (hP.1 y)).mpr
      (h s hs) b hb
