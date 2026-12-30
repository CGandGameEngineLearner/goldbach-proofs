import FactorSpan
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison
noncomputable section
open scoped Classical
attribute [local instance] SmoothModule.add SmoothModule.linear
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* End ℂ V}
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (Y : LocalChoice C π v)

include d in
theorem local_twist_open (w : Ramanujan.Place F) :
    IsOpen ((η.comp (atPlace G.group.level w)).ker : Set (G.group.localPoints w)) :=
  d.smooth.preimage (LocalExtraction.continuous_atPlace G.group.level w)

def factorShift (d : DualDegreeData k D η) (Y : LocalChoice C π v) :=
  twistedFactor G.group.level v η (local_twist_open d v) Y.localFactor.1

abbrev PlaceLegs (Y : LocalChoice C π v) :=
  SmoothLegs (G.group.localPoints v) Y.place.weil B.G B.J

def TwistCenterLaw (L : PlaceLegs Y) : Prop :=
  ∀ b : ExcursionWord Y.place.weil B.G B.J, ∀ y : Y.W,
    (L.center b).op (factorShift d Y) y =
      (Y.center (d.degreeWord Y.place (Reynolds.based_orbit D).generates b)).op
        (admissibleSpace Y.localFactor.1) y

theorem factor_center (hi : SmoothIrreducible π) (L : PlaceLegs Y) (hL : TwistCenterLaw d Y L)
    (M : SmoothModule (G.group.localPoints v)) (f : V →ₗ[ℂ] M.V)
    (hf : ∀ g x, f (twistAction π η (atPlace G.group.level v g) x) = M.π g (f x))
    (b : ExcursionWord Y.place.weil B.G B.J) (x : V) :
    (L.center b).op M (f x) = localScalar Y.center Y.localFactor.1 d b • f x := by
  have hx := factor_span G.group.level v η (local_twist_open d v) Y.localFactor.1
    hi Y.localFactor.2 M f hf x
  apply smooth_scalar M (factorShift d Y) (L.center b) _ _ _ hx
  intro y
  exact (hL b y).trans (reading_scalar Y.localFactor.1 (G.group.level v)
    (level_compact_open k G.group v).1 (level_compact_open k G.group v).2 _ y)
