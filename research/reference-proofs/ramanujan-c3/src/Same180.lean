import Compatible180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section

variable {E K : Type} [Field E] [NormedField K]

attribute [local instance] Slice.field Slice.finite
namespace Slice
variable (D L : Slice E K)

variable {D L}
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

theorem same [IsUltrametricDist K] (A : Above D L) : D.locus = L.locus := by
  ext g
  let G := g.comp L.emb
  change g.comp D.emb ∈ branch D.j D.a D.b ↔ G ∈ branch L.j L.a L.b
  rw [← A.factor,← RingHom.comp_assoc]
  change (BoundedPoint (G.comp A.φ) ∧ ‖G (A.φ (coord D.k))‖ ∈ Set.Icc D.a D.b) ∧
    constants (G.comp A.φ) = D.j ↔ (BoundedPoint G ∧ _) ∧ constants G = L.j
  rw [bounded_iff A,fixed_iff A]
  by_cases h : BoundedPoint G
  · rw [radii_iff A G h]
  simp [h]
#print axioms same
