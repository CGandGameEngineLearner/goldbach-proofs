import AllPlaces
import Mixed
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

structure LocalChoice (C : PinnedAction D) (π : G.group.adelic →* End ℂ V)
    (v : Ramanujan.Place F) where
  place : PlaceLift v
  W : Type
  [norm : NormedAddCommGroup W]
  [ip : InnerProductSpace ℂ W]
  factor : G.group.localPoints v →* End ℂ W
  localFactor : LocalFactor G π v factor
  center : WordCenter place B G
  leg : LeviLegFamily C place
  order : NormalizedOrders F
  param : LocalWD place.frame (localDual B place)
  laws : LeviWordLaws leg order center
  graph : LocalInductionGraph leg order factor param
  open_orbit : param.openOrbit

attribute [instance] LocalChoice.norm LocalChoice.ip

variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (K : BundleLevel G.group.adelic)

abbrev PlaceWord := Σ w : Ramanujan.Place F, {b : ExcursionWord (Y w).place.weil B.G B.J //
    b.arity = 2 * finrank ℂ (End ℂ (Fin m → ℂ))}

def liftedWord (i : PlaceWord Y) :=
  globalizeWord (B := B) (Y i.1).place i.2.val

noncomputable def errorAt (i : PlaceWord Y) : End ℂ (CuspidalBundle k I J Λ K.group) :=
  S K (liftedWord Y i) - localScalar (Y i.1).center (Y i.1).localFactor.1 d i.2.val • 1

def AcrossPlaces (x : fixedSpace (twistAction π η) K.group) : Prop :=
  ∀ l : List (PlaceWord Y), finrank ℂ (CuspidalBundle k I J Λ K.group) ≤ l.length →
    (l.map (errorAt I J Λ d S Y K)).prod (embedCusp k I J Λ K.group hr hc hu hz K.op x) = 0

lemma subtract_centers {U : Type} [AddCommGroup U] [Module ℂ U] {A B : End ℂ U}
    (h : Commute A B) (a b : ℂ) : Commute (A - a • 1) (B - b • 1) :=
  (h.sub_right ((Commute.one_right A).smul_right b)).sub_left
    ((Commute.one_left (B - b • 1)).smul_left a)

omit [IsTopologicalGroup G.group.adelic] in
lemma error_commute (comm : ∀ i j, Commute (S K i) (S K j)) (i j : PlaceWord Y) :
    Commute (errorAt I J Λ d S Y K i) (errorAt I J Λ d S Y K j) := by
  exact subtract_centers (comm (liftedWord Y i) (liftedWord Y j)) _ _

theorem across_iff (hf : BundleFinite k I J Λ) (comm : ∀ i j, Commute (S K i) (S K j))
    (x : fixedSpace (twistAction π η) K.group) :
    AcrossPlaces I J Λ d hr hc hu hz S Y K x ↔
      ∀ w, VectorPower (Y w).center I J Λ d hr hc hu hz S (Y w).localFactor K x := by
  have := hf K
  constructor
  · intro h w b hb
    let i : PlaceWord Y := ⟨w,b,hb⟩
    have ha := h (List.replicate (finrank ℂ (CuspidalBundle k I J Λ K.group)) i)
      (by rw [List.length_replicate])
    rw [List.map_replicate,List.prod_replicate] at ha
    exact ha
  · intro h
    exact mixed_zero _ (error_commute I J Λ d S Y K comm) _
      (fun i => h i.1 i.2.val i.2.property)

def RestrictionPure (ι : PadicAlgCl ℓ ≃+* ℂ) : Prop :=
  ∀ (s : GlobalLabel F ℓ ι B), AppearsSomewhere k I J Λ hr hc hu hz S s →
    ∀ (w : Ramanujan.Place F) (t : TameSystem (Y w).place ℓ) P,
      WDRestriction s (Y w).place t P → PureZero P

def AllAgreements (ι : PadicAlgCl ℓ ≃+* ℂ) : Prop :=
  ∀ (s : GlobalLabel F ℓ ι B), AppearsSomewhere k I J Λ hr hc hu hz S s →
    ∀ (w : Ramanujan.Place F) (t : TameSystem (Y w).place ℓ),
      FullDegreeAgreement d C (Y w).place s t (Y w).param

theorem across_all (hf : BundleFinite k I J Λ)
    (comm : ∀ i j, Commute (S K i) (S K j))
    (pure : RestrictionPure I J Λ hr hc hu hz S Y ι)
    (x : fixedSpace (twistAction π η) K.group)
    (test : EveryLabelTest I J Λ d hr hc hu hz S ι C K x) :
    AcrossPlaces I J Λ d hr hc hu hz S Y K x ↔
    AllAgreements I J Λ d hr hc hu hz S Y ι := by
  have e (w : Ramanujan.Place F) :=
    (test w).2.2 (Y w).place |>.2 _ (Y w).factor (Y w).localFactor (Y w).center
      (Y w).leg (Y w).order (Y w).param (Y w).laws (Y w).graph (Y w).open_orbit
      (fun s hs => pure s hs w)
  rw [across_iff _ _ _ _ _ _ _ _ _ _ _ hf comm]
  exact ⟨fun h s hs w => (e w).mp (h w) s hs,
    fun h w => (e w).mpr (fun s hs => h s hs w)⟩
