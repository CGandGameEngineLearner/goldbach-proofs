import Radii179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section
variable {k K : Type} [Field k] [Finite k] [NormedField K] [CompleteSpace K]
  [IsUltrametricDist K] (j : k →+* K) (f : PowerSeries k) (u : K)

def disc (L : Type) [NormedField L] [IsUltrametricDist L] : ValuationSubring L where
  carrier := {x | ‖x‖ ≤ 1}
  one_mem' := (norm_one : ‖(1 : L)‖ = 1).le
  zero_mem' := (norm_zero : ‖(0 : L)‖ = 0).le.trans zero_le_one
  mul_mem' := by
    intro x y hx hy
    change ‖x*y‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  add_mem' := by
    intro x y hx hy
    exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  neg_mem' := by
    intro x hx
    change ‖-x‖ ≤ 1
    rwa [norm_neg]
  mem_or_inv_mem' := by
    intro x
    change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    rw [norm_inv]
    exact or_iff_not_imp_left.mpr fun h => inv_le_one_of_one_le₀ (le_of_not_ge h)

omit [CompleteSpace K] in
theorem integral_bound {A B : Type} [CommRing A] [CommRing B]
    {i : A →+* B} (g : B →+* K) (hb : ∀ a, ‖g (i a)‖ ≤ 1)
    {x : B} (hx : i.IsIntegralElem x) : ‖g x‖ ≤ 1 := by
  let p : A →+* disc K := (g.comp i).codRestrict (disc K) hb
  have hi : ((algebraMap (disc K) K).comp p).IsIntegralElem (g x) := hx.map g
  have ht : IsIntegral (disc K) (g x) := hi.of_comp
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  rw [← hy]
  exact y.property
#print axioms integral_bound
