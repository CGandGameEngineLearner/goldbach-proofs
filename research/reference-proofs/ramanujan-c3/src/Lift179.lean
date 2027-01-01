import Extend179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section

variable {k K : Type} [Field k] [NormedField K]


variable {l : Type} [Field l] [IsUltrametricDist K]
  [Algebra (LaurentSeries k) (LaurentSeries l)]
local notation "σ" => algebraMap (LaurentSeries k) (LaurentSeries l)

variable (C : IntegralChart k l) (g : LaurentSeries k →+* K)
def degreeIndex (_C : IntegralChart k l) := (σ (coord k)).order.toNat

theorem lift_annulus [IsAlgClosed K] [FiniteDimensional (LaurentSeries k) (LaurentSeries l)]
    (h : BoundedPoint g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : ‖g (coord k)‖ ∈ Set.Icc (a ^ degreeIndex C) (b ^ degreeIndex C)) :
    ∃ G : LaurentSeries l →+* K, G.comp σ = g ∧ BoundedPoint G ∧
      ‖G (coord l)‖ ∈ Set.Icc a b := by
  obtain ⟨G,hg,hG⟩ := extend_point C g h
  refine ⟨G,hg,hG,?_⟩
  have hX : coord k ≠ 0 := by
    exact (map_ne_zero_iff (inc k) (IsFractionRing.injective _ _)).mpr X_ne_zero
  have hx := (map_ne_zero_iff σ (σ).injective).mpr hX
  have he : ((degreeIndex C : ℕ) : ℤ) = (σ (coord k)).order :=
    Int.toNat_of_nonneg C.positive.le
  have hn : degreeIndex C ≠ 0 := by
    have hh := C.positive
    change 0 < (σ (coord k)).order at hh
    omega
  rw [← hg,RingHom.comp_apply,hG.radial _ hx,← he,zpow_natCast] at hr
  exact ⟨(pow_le_pow_iff_left₀ ha (norm_nonneg _) hn).mp hr.1,
    (pow_le_pow_iff_left₀ (norm_nonneg _) hb hn).mp hr.2⟩
#print axioms lift_annulus
