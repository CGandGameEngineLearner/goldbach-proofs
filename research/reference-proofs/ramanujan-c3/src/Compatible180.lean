import Slice180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section

variable {E K : Type} [Field E] [NormedField K]

attribute [local instance] Slice.field Slice.finite
namespace Slice
variable (D L : Slice E K)

structure Above where
  φ : LaurentSeries D.k →+* LaurentSeries L.k
  factor : L.emb.comp φ = D.emb
  i : PowerSeries D.k →+* PowerSeries L.k
  integral : i.IsIntegral
  comm : ∀ p, inc L.k (i p) = φ (inc D.k p)
  c : D.k ≃+* L.k
  coeff : ∀ x, i (PowerSeries.C x) = PowerSeries.C (c x)
  fixed : D.j = L.j.comp c.toRingHom
  pos : 0 < (φ (coord D.k)).order
  low : D.a = L.a ^ (φ (coord D.k)).order.toNat
  high : D.b = L.b ^ (φ (coord D.k)).order.toNat

variable {D L} (A : Above D L)
include A in
theorem bounded_iff [IsUltrametricDist K] (G : LaurentSeries L.k →+* K) :
    BoundedPoint (G.comp A.φ) ↔ BoundedPoint G := by
  constructor
  · intro h p
    apply integral_bound (i := A.i) (G.comp (inc L.k)) _ (A.integral p)
    intro q
    rw [RingHom.comp_apply,A.comm]
    exact h q
  intro h p
  rw [RingHom.comp_apply,← A.comm]
  exact h _

theorem fixed_iff (A : Above D L) (G : LaurentSeries L.k →+* K) :
    constants (G.comp A.φ) = D.j ↔ constants G = L.j := by
  have he (x : D.k) : constants (G.comp A.φ) x = constants G (A.c x) := by
    change G (A.φ (inc D.k (PowerSeries.C x))) = G (inc L.k (PowerSeries.C (A.c x)))
    rw [← A.comm,A.coeff]
  rw [A.fixed]
  constructor
  · intro h
    ext y
    obtain ⟨x,rfl⟩ := A.c.surjective y
    rw [← he,h]
    rfl
  intro h
  ext x
  rw [he,h]
  rfl
#print axioms bounded_iff
#print axioms fixed_iff
