import Isometry179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section

variable {k K : Type} [Field k] [NormedField K]


variable {l : Type} [Field l] [IsUltrametricDist K]
  [Algebra (LaurentSeries k) (LaurentSeries l)]
local notation "σ" => algebraMap (LaurentSeries k) (LaurentSeries l)



def branch (j : k →+* K) (a b : ℝ) : Set (LaurentSeries k →+* K) :=
  {g | g ∈ band k K a b ∧ constants g = j}

variable [IsAlgClosed K] [FiniteDimensional (LaurentSeries k) (LaurentSeries l)]
variable (D : IntegralChart k l) (c : k ≃+* l)
  (hc : ∀ x, D.i (C x) = C (c x))

include hc in
omit [IsUltrametricDist K] [IsAlgClosed K] [FiniteDimensional (LaurentSeries k) (LaurentSeries l)] in
theorem constants_comp (G : LaurentSeries l →+* K) (x : k) :
    constants (G.comp σ) x = constants G (c x) := by
  change G (σ (inc k (C x))) = G (inc l (C (c x)))
  rw [← D.comm,hc]

include hc in
theorem image_branch (j : l →+* K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (fun G => RingHom.comp G σ) '' branch j a b =
      branch (j.comp c.toRingHom) (a ^ degreeIndex D) (b ^ degreeIndex D) := by
  ext g
  constructor
  · rintro ⟨G,⟨hG,hj⟩,rfl⟩
    refine ⟨project_band D ha hG,?_⟩
    ext x
    rw [constants_comp D c hc,hj]
    rfl
  rintro ⟨hg,hj⟩
  rw [← image_band D ha hb] at hg
  obtain ⟨G,hG,rfl⟩ := hg
  refine ⟨G,⟨hG,?_⟩,rfl⟩
  ext y
  obtain ⟨x,rfl⟩ := c.surjective y
  rw [← constants_comp D c hc,hj]
  rfl
#print axioms image_branch
