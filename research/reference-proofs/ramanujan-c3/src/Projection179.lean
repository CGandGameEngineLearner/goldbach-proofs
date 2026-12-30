import Geometric179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section

variable {k K : Type} [Field k] [NormedField K]


variable {l : Type} [Field l] [IsUltrametricDist K]
  [Algebra (LaurentSeries k) (LaurentSeries l)]
local notation "σ" => algebraMap (LaurentSeries k) (LaurentSeries l)



def band (k K : Type) [Field k] [NormedField K] (a b : ℝ) :
    Set (LaurentSeries k →+* K) :=
  {g | BoundedPoint g ∧ ‖g (coord k)‖ ∈ Set.Icc a b}

omit [IsUltrametricDist K] in
theorem project_band (D : IntegralChart k l) {a b : ℝ} (ha : 0 ≤ a)
    {G : LaurentSeries l →+* K} (hG : G ∈ band l K a b) :
    G.comp σ ∈ band k K (a ^ degreeIndex D) (b ^ degreeIndex D) := by
  refine ⟨?_,?_⟩
  · intro p
    rw [RingHom.comp_apply,← D.comm]
    exact hG.1 _
  have hX : coord k ≠ 0 :=
    (map_ne_zero_iff (inc k) (IsFractionRing.injective _ _)).mpr X_ne_zero
  have hx := (map_ne_zero_iff σ (σ).injective).mpr hX
  have he : ((degreeIndex D : ℕ) : ℤ) = (σ (coord k)).order :=
    Int.toNat_of_nonneg D.positive.le
  rw [RingHom.comp_apply,hG.1.radial _ hx,← he,zpow_natCast]
  exact ⟨pow_le_pow_left₀ ha hG.2.1 _,pow_le_pow_left₀ (norm_nonneg _) hG.2.2 _⟩

variable [IsAlgClosed K] [FiniteDimensional (LaurentSeries k) (LaurentSeries l)]

theorem image_band (D : IntegralChart k l) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (fun G => RingHom.comp G σ) '' band l K a b =
      band k K (a ^ degreeIndex D) (b ^ degreeIndex D) := by
  ext g
  constructor
  · rintro ⟨G,hG,rfl⟩
    exact project_band D ha hG
  intro hg
  obtain ⟨G,he,hG,hr⟩ := lift_annulus D g hg.1 ha hb hg.2
  exact ⟨G,⟨hG,hr⟩,he⟩
#print axioms image_band
