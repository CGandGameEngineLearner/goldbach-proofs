import DiscPoint179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section

variable {k K : Type} [Field k] [NormedField K]


variable {l : Type} [Field l] [IsUltrametricDist K]
  [Algebra (LaurentSeries k) (LaurentSeries l)]
local notation "σ" => algebraMap (LaurentSeries k) (LaurentSeries l)
structure IntegralChart (k l : Type) [Field k] [Field l]
    [Algebra (LaurentSeries k) (LaurentSeries l)] where
  i : PowerSeries k →+* PowerSeries l
  integral : i.IsIntegral
  comm : ∀ p, inc l (i p) = algebraMap (LaurentSeries k) (LaurentSeries l) (inc k p)
  positive : 0 < (algebraMap (LaurentSeries k) (LaurentSeries l) (coord k)).order

variable (C : IntegralChart k l)
variable (g : LaurentSeries k →+* K)

include C in
theorem extend_point [IsAlgClosed K] [FiniteDimensional (LaurentSeries k) (LaurentSeries l)]
    (h : BoundedPoint g) :
    ∃ G : LaurentSeries l →+* K, G.comp σ = g ∧ BoundedPoint G := by
  let _ := g.toAlgebra
  let q : LaurentSeries l →ₐ[LaurentSeries k] K := IsAlgClosed.lift
  have he (a : LaurentSeries k) : q.toRingHom (σ a) = g a := q.commutes a
  refine ⟨q.toRingHom,RingHom.ext he,?_⟩
  intro p
  apply integral_bound (i := C.i) (q.toRingHom.comp (inc l)) _ (C.integral p)
  intro a
  rw [RingHom.comp_apply,C.comm,he]
  exact h a
#print axioms extend_point
