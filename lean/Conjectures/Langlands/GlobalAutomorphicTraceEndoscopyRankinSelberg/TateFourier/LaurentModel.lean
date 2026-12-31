
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.LocalData
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.LaurentBalls
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar


/-!
# The self-dual measure and residue character on 𝔽ₚ((X))

Normalize Mathlib's additive Haar measure on the compact open unit ball.
Its volume on every other ball follows from the partition by the first
available digit. The character reads off the residue in degree −1.
-/

noncomputable section
open HahnSeries MeasureTheory Set TopologicalSpace

namespace LFInfra.TateFourier.Laurent

open scoped Laurent

variable (p : ℕ) [Fact p.Prime]

/-- The compact open set used to normalize Haar measure. -/
def unitBall : PositiveCompacts (LaurentSeries (ZMod p)) where
  carrier := ball p 0
  isCompact' := ball_compact p 0
  interior_nonempty' := by
    rw [(ball_open p 0).interior_eq]
    exact ⟨0, (ball p 0).zero_mem⟩

def μ := Measure.addHaarMeasure (unitBall p)

theorem haar : (μ p).IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_addHaarMeasure _

theorem unit_volume : μ p (ball p 0) = 1 :=
  Measure.addHaarMeasure_self (K₀ := unitBall p)

variable {p}

/-- Prescribe the first digit in the ball of order n. -/
def fiber (n : ℤ) (c : ZMod p) : Set (LaurentSeries (ZMod p)) :=
  (fun x => -single n c + x) ⁻¹' (ball p (n + 1) : Set (LaurentSeries (ZMod p)))

theorem mem_fiber {n : ℤ} {c : ZMod p} {x : LaurentSeries (ZMod p)} :
    x ∈ fiber n c ↔ x ∈ ball p n ∧ x.coeff n = c := by
  change -single n c + x ∈ ball p (n + 1) ↔ _
  rw [mem_iff, mem_iff]
  constructor
  · intro h
    constructor
    · intro i hi
      simpa [coeff_add, coeff_neg, coeff_single, hi.ne] using h i (by omega)
    · symm
      simpa [coeff_add, coeff_neg, neg_add_eq_zero] using h n (by omega)
  · rintro ⟨hx, hc⟩ i hi
    rcases eq_or_ne i n with rfl | h
    · simp [coeff_add, coeff_neg, hc]
    · simp [coeff_add, coeff_neg, h, hx i (by omega)]

variable (p)

theorem fiber_union (n : ℤ) :
    (ball p n : Set (LaurentSeries (ZMod p))) = ⋃ c : ZMod p, fiber n c := by
  ext x
  rw [Set.mem_iUnion]
  exact ⟨fun h => ⟨_, mem_fiber.mpr ⟨h, rfl⟩⟩, fun ⟨_, h⟩ => (mem_fiber.mp h).1⟩

theorem fiber_measure (n : ℤ) (c : ZMod p) :
    μ p (fiber n c) = μ p (ball p (n + 1)) := by
  have := haar p
  exact measure_preimage_add _ _ _

/-- Each ball has p translates of its successor, with equal volume. -/
theorem volume_step (n : ℤ) :
    ((μ p).real (ball p n) : ℂ) = (p : ℂ) * ((μ p).real (ball p (n + 1)) : ℂ) := by
  have := haar p
  have hd : Pairwise (Function.onFun Disjoint (fun c : ZMod p => fiber n c)) := by
    intro c d h
    exact Set.disjoint_left.mpr fun _ hc hd =>
      h ((mem_fiber.mp hc).2.symm.trans (mem_fiber.mp hd).2)
  have hm (c : ZMod p) : MeasurableSet (fiber n c) :=
    ((ball_open p (n+1)).preimage (continuous_const.add continuous_id)).measurableSet
  have hf (c : ZMod p) : μ p (fiber n c) ≠ ⊤ := by
    rw [fiber_measure]
    exact (ball_compact p (n+1)).measure_ne_top
  rw [fiber_union, measureReal_iUnion_fintype hd hm hf]
  simp [measureReal_def, fiber_measure, ZMod.card]

theorem volume (n : ℤ) : ((μ p).real (ball p n) : ℂ) = (p : ℂ) ^ (-n) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  have step (k : ℤ) : (p : ℂ) * (p : ℂ) ^ k = (p : ℂ) ^ (1 + k) := by
    rw [zpow_add₀ hp, zpow_one]
  induction n using Int.inductionOn' (b := 0) with
  | zero => simp [measureReal_def, unit_volume]
  | succ k _ ih =>
    apply mul_left_cancel₀ hp
    rw [← volume_step, ih, step]
    congr 1
    omega
  | pred k _ ih =>
    rw [volume_step, sub_add_cancel, ih, step]
    congr 1
    omega

/-- The standard residue character for the differential dX. -/
def residue : AddChar (LaurentSeries (ZMod p)) ℂ where
  toFun x := ZMod.stdAddChar (x.coeff (-1))
  map_zero_eq_one' := by rw [coeff_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' x y := by rw [coeff_add, AddChar.map_add_eq_mul]

/-- Conductor zero, with explicit witness X⁻¹. -/
theorem residue_pole : residue p (single (-1) 1) ≠ 1 := by
  change ZMod.stdAddChar ((single (-1) (1 : ZMod p)).coeff (-1 : ℤ)) ≠ 1
  rw [coeff_single, ite_eq_left rfl, ← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
  exact ZMod.injective_stdAddChar.ne one_ne_zero

/-- Actual local field, prime, Haar measure and character for every prime p. -/
def datum : Datum (LaurentSeries (ZMod p)) where
  v := HahnSeries.order
  mul_v := HahnSeries.order_mul
  p := single 1 1
  hp := single_ne_zero one_ne_zero
  vp := order_single one_ne_zero
  B := ball p
  mem := mem_order
  compact := ball_compact p
  opened := ball_open p
  basis := basis_zero p
  q := p
  hq := (Fact.out (p := p.Prime)).one_lt
  μ := μ p
  haar := haar p
  vol := volume p
  ψ := residue p
  trivial x hx := by
    change ZMod.stdAddChar (x.coeff (-1)) = 1
    rw [mem_iff.mp hx (-1) (by decide), AddChar.map_zero_eq_one]
  conductor := ⟨single (-1) 1,
    mem_order.mpr (.inr (order_single one_ne_zero).ge), residue_pole p⟩

variable {p}

theorem mem_ball {n : ℤ} {x : LaurentSeries (ZMod p)} :
    x ∈ (datum p).B n ↔ ∀ i < n, x.coeff i = 0 := Iff.rfl

theorem psi_apply (x : LaurentSeries (ZMod p)) :
    (datum p).ψ x = ZMod.stdAddChar (x.coeff (-1)) := rfl

end LFInfra.TateFourier.Laurent
