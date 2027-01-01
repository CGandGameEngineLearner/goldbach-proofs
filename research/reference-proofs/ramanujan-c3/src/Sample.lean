import Family
import KernelSample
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


variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (K : BundleLevel G.group.adelic)

def CheckWords (l : List (PlaceWord Y)) (x : fixedSpace (twistAction π η) K.group) : Prop :=
  ∀ i ∈ l, (errorAt I J Λ d S Y K i ^ finrank ℂ (CuspidalBundle k I J Λ K.group))
    (embedCusp k I J Λ K.group hr hc hu hz K.op x) = 0

theorem sample_words (hf : BundleFinite k I J Λ) (hπ : SmoothAdmissibleUnitary (twistAction π η))
    (comm : ∀ i j, Commute (S K i) (S K j)) :
    ∃ l : List (PlaceWord Y), l.length ≤ finrank ℂ (fixedSpace (twistAction π η) K.group) ∧
      ∀ x, CheckWords I J Λ d hr hc hu hz S Y K l x ↔ AcrossPlaces I J Λ d hr hc hu hz S Y K x := by
  have := hf K
  have := hπ.2.2.2.2 K.group K.op K.compact
  let n := finrank ℂ (CuspidalBundle k I J Λ K.group)
  let E := embedCusp k I J Λ K.group hr hc hu hz K.op
  let A := errorAt I J Λ d S Y K
  obtain ⟨l,hl,h⟩ := test_sample (fun i => (A i ^ n).comp E)
  refine ⟨l,hl,fun x => ⟨fun hx => ?_,fun hx i _ => ?_⟩⟩
  · exact mixed_zero A (error_commute I J Λ d S Y K comm) (E x) ((h x).mp hx)
  · have hi := hx (List.replicate n i) (by rw [List.length_replicate])
    rw [List.map_replicate,List.prod_replicate] at hi
    exact hi
