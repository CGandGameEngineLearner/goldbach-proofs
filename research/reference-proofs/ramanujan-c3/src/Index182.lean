import Valuation182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open IsLocalRing
variable {E : Type} [Field E] {p : ℕ} [Fact p.Prime]
namespace LocalModel
attribute [local instance] ring domain dvr char finite complete field algebra frac
variable (M N : LocalModel p E)

structure Parameter (t : E) where
  x : LaurentSeries M.k
  pos : 0 < x.order
  value : M.extended x = t

namespace Extension
variable {M N} (A : M.Extension N)

theorem commute (x : LaurentSeries M.k) : N.extended (A.φ x) = M.extended x := by
  change N.emb (N.laurent (N.laurent.symm (A.f (M.laurent x)))) = _
  rw [RingEquiv.apply_symm_apply]
  exact DFunLike.congr_fun A.factor (M.laurent x)

theorem index (x : LaurentSeries M.k) (hx : 0 < x.order) :
    (A.φ x).order.toNat = x.order.toNat * (A.φ (coord M.k)).order.toNat := by
  have hn : x ≠ 0 := by
    intro h
    rw [h,HahnSeries.order_zero] at hx
    exact lt_irrefl _ hx
  have hc : A.φ (coord M.k) ≠ 0 := by
    intro h
    have hh := A.positive
    rw [h,HahnSeries.order_zero] at hh
    exact lt_irrefl _ hh
  have hu := (order_part hn).map A.ψ
  have he := congrArg A.φ (expand_pos x hx)
  rw [map_mul,map_pow,← A.compat x.powerSeriesPart] at he
  conv_lhs => rw [← he,HahnSeries.order_mul (pow_ne_zero _ hc) (hu.map (inc N.k)).ne_zero,
    order_unit hu,add_zero,HahnSeries.order_pow]
  rw [nsmul_eq_mul,Int.toNat_mul (by positivity) A.positive.le,Int.toNat_natCast]

theorem scale {t : E} (u : M.Parameter t) (v : N.Parameter t) :
    v.x.order.toNat = u.x.order.toNat * (A.φ (coord M.k)).order.toNat := by
  have h : A.φ u.x = v.x := N.extended.injective (by rw [A.commute,u.value,v.value])
  rw [← h,A.index _ u.pos]
#print axioms scale
