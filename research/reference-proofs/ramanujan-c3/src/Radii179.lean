import Order179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section
variable {k K : Type} [Field k] [Finite k] [NormedField K] [CompleteSpace K]
  [IsUltrametricDist K] (j : k →+* K) (f : PowerSeries k) (u : K)

variable (hu : ‖u‖ < 1) (hp : 0 < ‖u‖)

theorem preimage_annulus (x : LaurentSeries k) (hx : x ≠ 0) (he : 0 < x.order)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖laurentHom j u hu hp x‖ ∈ Set.Icc (a ^ x.order.toNat) (b ^ x.order.toNat) ↔
    ‖u‖ ∈ Set.Icc a b := by
  have h : x.order = (x.order.toNat : ℤ) := (Int.toNat_of_nonneg he.le).symm
  have hn : x.order.toNat ≠ 0 := by omega
  rw [laurent_norm j u hu hp x hx, h,zpow_natCast]
  simp only [Int.toNat_natCast,Set.mem_Icc]
  exact and_congr (pow_le_pow_iff_left₀ ha hp.le hn) (pow_le_pow_iff_left₀ hp.le hb hn)

theorem unit_norm (x : LaurentSeries k) (hx : x ≠ 0) (he : x.order = 0) :
    ‖laurentHom j u hu hp x‖ = 1 := by
  rw [laurent_norm j u hu hp x hx,he,zpow_zero]
#print axioms preimage_annulus
#print axioms unit_norm
