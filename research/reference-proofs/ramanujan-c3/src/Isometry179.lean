import Projection179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section

variable {k K : Type} [Field k] [NormedField K]


variable {l : Type} [Field l] [IsUltrametricDist K]
  [Algebra (LaurentSeries k) (LaurentSeries l)]
local notation "σ" => algebraMap (LaurentSeries k) (LaurentSeries l)



variable [IsAlgClosed K] [FiniteDimensional (LaurentSeries k) (LaurentSeries l)]
variable (D : IntegralChart k l) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
  {V : Type} [NormedAddCommGroup V] (f : (LaurentSeries k →+* K) → V)

include ha hb in
theorem norm_values :
    (fun G => ‖f (G.comp σ)‖) '' band l K a b =
      (fun g => ‖f g‖) '' band k K (a ^ degreeIndex D) (b ^ degreeIndex D) := by
  rw [← image_band D ha hb, Set.image_image]

include ha hb in
theorem sup_preserved :
    sSup ((fun G => ‖f (G.comp σ)‖) '' band l K a b) =
      sSup ((fun g => ‖f g‖) '' band k K (a ^ degreeIndex D) (b ^ degreeIndex D)) :=
  congrArg sSup (norm_values D ha hb f)

include ha hb in
theorem uniform_error (q : (LaurentSeries k →+* K) → V) (ε : ℝ) :
    (∀ G ∈ band l K a b, ‖f (G.comp σ) - q (G.comp σ)‖ < ε) ↔
    ∀ g ∈ band k K (a ^ degreeIndex D) (b ^ degreeIndex D), ‖f g - q g‖ < ε := by
  rw [← image_band D ha hb,Set.forall_mem_image]
#print axioms sup_preserved
#print axioms uniform_error
