-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.Crossings.InertiaFrobenius

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Rules MeasureTheory Set
open Motives (Onto constIndicatorProfile)
variable {Z Z' : Flow} {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] [Arith c] {p : Nat.Primes}

variable (Z) in
def ontoSelf : Onto Z Z := ⟨.id Z, Function.surjective_id, fun _ => rfl⟩

variable (c) in
theorem eventually_periodic (lie : Z.Lie) : ∀ᶠ p : Nat.Primes in cofinite, ∃ v : c.Periodic, Z.pos v.period = Real.log p := by
  refine (eventually_unramified c (ontoSelf Z) lie).mono fun p u => ?_
  obtain ⟨f, -, e, h⟩ := exists_frob c (ontoSelf Z) p
  obtain ⟨v, s⟩ := ((frequently_ord c p).mp (h u).image_stab).exists
  exact ⟨⟨v, f v, e v ▸ log_pos p, SetLike.coe_injective ((image_id _).symm.trans s)⟩, e v⟩

theorem IsFrob.regular {q : Onto Z Z'} {f} (h : IsFrob c q p f) {U} (m : MeasurableSet U) {t : ℝ} (n : 0 ≤ t) :
    c.Regular ((f ⁻¹' U).indicator (t • c.ord p)) := by
  have P := log_pos p
  refine c.C.regularLaws.congr (regular_real c (S := q ⁻¹' U ∩ level Z (Real.log p)) ((q.hom.continuous.measurable m).inter (measurableSet_level _))
    (measure_ne_top_of_subset inter_subset_right (c.crosses_total.radon.level P.ne')) (div_nonneg n P.le)) ?_
  filter_upwards [h.2, ae_over c p] with v e o
  obtain z | z := (ord_nonneg c p v).eq_or_lt
  · rw [measureReal_mono_null inter_subset_right (by simp [← log_mul_ord, ← z]) ((c.radon_κ v).level P.ne')]; by_cases k : f v ∈ U <;> simp [k, ← z]
  · rw [Measure.real, (o z).κ_preimage (e z)]; by_cases k : f v ∈ U <;> simp [k, P.le, z.le]; field_simp

end GaussianFoundations.Crossings
