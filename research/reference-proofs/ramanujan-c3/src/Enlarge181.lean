import Framed181
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section

variable {E K : Type} [Field E] [NormedField K]

attribute [local instance] Slice.field Slice.finite

variable {C : Type} [Field C] {c : C →+* E} {j : C →+* K}
namespace Framed
variable (D L : Framed c j)
structure Above where
  φ : LaurentSeries D.k →+* LaurentSeries L.k
  factor : L.emb.comp φ = D.emb
  i : PowerSeries D.k →+* PowerSeries L.k
  integral : i.IsIntegral
  comm : ∀ p, inc L.k (i p) = φ (inc D.k p)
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


theorem radii_iff (A : Above D L) (G : LaurentSeries L.k →+* K) (hG : BoundedPoint G) :
    ‖G (A.φ (coord D.k))‖ ∈ Set.Icc D.a D.b ↔ ‖G (coord L.k)‖ ∈ Set.Icc L.a L.b := by
  have hx : coord D.k ≠ 0 :=
    (map_ne_zero_iff (inc D.k) (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
  have hφ := (map_ne_zero_iff A.φ A.φ.injective).mpr hx
  have hn : (A.φ (coord D.k)).order.toNat ≠ 0 := by
    have := A.pos
    omega
  rw [hG.radial _ hφ,A.low,A.high,← Int.toNat_of_nonneg A.pos.le,zpow_natCast]
  simp only [Int.toNat_natCast,Set.mem_Icc]
  exact and_congr (pow_le_pow_iff_left₀ L.pos.le (norm_nonneg _) hn)
    (pow_le_pow_iff_left₀ (norm_nonneg _) (L.pos.le.trans L.ordered) hn)


theorem same [IsUltrametricDist K] (A : Above D L) : D.points = L.points := by
  ext g
  let G := g.comp L.emb
  change (g.comp c = j ∧ g.comp D.emb ∈ band D.k K D.a D.b) ↔
    g.comp c = j ∧ G ∈ band L.k K L.a L.b
  rw [← A.factor,← RingHom.comp_assoc]
  apply and_congr_right
  intro _
  change (BoundedPoint (G.comp A.φ) ∧ ‖G (A.φ (coord D.k))‖ ∈ Set.Icc D.a D.b) ↔
    (BoundedPoint G ∧ ‖G (coord L.k)‖ ∈ Set.Icc L.a L.b)
  rw [bounded_iff A]
  exact and_congr_right fun h => radii_iff A G h
#print axioms same
