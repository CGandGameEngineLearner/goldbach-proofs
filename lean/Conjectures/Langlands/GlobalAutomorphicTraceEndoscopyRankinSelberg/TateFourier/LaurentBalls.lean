
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.Field.ZMod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Data.Int.Interval


/-!
# Compact open balls of 𝔽ₚ((X))

Use Mathlib's X-adic uniformity on Laurent series. Compactness follows from
the continuous parametrization by arbitrary coefficient sequences with a
fixed lower cutoff.
-/

noncomputable section
open Filter Topology HahnSeries MonoidWithZeroHom.ValueGroup₀ MeasureTheory Set

namespace LFInfra.TateFourier.Laurent

variable (p : ℕ) [Fact p.Prime]

/-- Local opt-in for the Borel measurable space. -/
scoped instance ms : MeasurableSpace (LaurentSeries (ZMod p)) := borel _



scoped instance bs : BorelSpace (LaurentSeries (ZMod p)) := ⟨rfl⟩



/-- Laurent series divisible by X^n in the sense of fractional ideals. -/
def ball (n : ℤ) : AddSubgroup (LaurentSeries (ZMod p)) :=
  { carrier := {x | ∀ i < n, x.coeff i = 0}, zero_mem' := fun _ _ => coeff_zero, add_mem' := by
      intro x y hx hy i hi
      rw [coeff_add, hx i hi, hy i hi, zero_add],
    neg_mem' := by
      intro x hx i hi
      rw [coeff_neg, hx i hi, neg_zero] }

variable {p} {n : ℤ} {x : LaurentSeries (ZMod p)}

theorem mem_iff : x ∈ ball p n ↔ ∀ i < n, x.coeff i = 0 := Iff.rfl

theorem mem_order : x ∈ ball p n ↔ x = 0 ∨ n ≤ x.order := by
  rw [mem_iff]
  constructor
  · intro hx
    exact or_iff_not_imp_left.mpr (fun h => le_of_not_gt
      (fun hlt => h (coeff_order_eq_zero.mp (hx x.order hlt))))
  · rintro (rfl | h) i hi
    · exact coeff_zero
    · exact coeff_eq_zero_of_lt_order (hi.trans_le h)

variable (p)

theorem ball_open (n : ℤ) : IsOpen (ball p n : Set (LaurentSeries (ZMod p))) := by
  let t : LaurentSeries (ZMod p) := single n 1
  have h : Valued.v.restrict t ≠ 0 := by
    rw [ne_eq, Valuation.restrict_eq_zero_iff, map_eq_zero]
    exact single_ne_zero one_ne_zero
  apply (ball p n).isOpen_of_mem_nhds (g := 0)
  refine Valued.mem_nhds_zero.mpr ⟨Units.mk0 _ h, fun y hy => ?_⟩
  have ht : Valued.v y < Valued.v t := Valued.v.restrict_lt_iff.mp hy
  rw [show Valued.v t = WithZero.exp (-n) from
    LaurentSeries.valuation_single_zpow (ZMod p) n] at ht
  exact (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (ZMod p)).mp ht.le

/-- The coefficient balls give a basis at every center. -/
theorem basis_sub {s : Set (LaurentSeries (ZMod p))} {a : LaurentSeries (ZMod p)}
    (hs : s ∈ 𝓝 a) : ∃ n, ∀ y, y - a ∈ ball p n → y ∈ s := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hs
  let n := -(WithZero.log (embedding γ.1) - 1)
  have he : WithZero.exp (-n) < embedding γ.1 := by
    rw [← WithZero.lt_log_iff_exp_lt (by simp)]
    simp [n]
  refine ⟨n, fun y hy => hγ ?_⟩
  exact Valued.v.restrict_lt_iff_lt_embedding.mpr
    (((LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (ZMod p)).mpr hy).trans_lt he)

theorem basis_zero {s : Set (LaurentSeries (ZMod p))} (hs : s ∈ 𝓝 0) :
    ∃ n, (ball p n : Set (LaurentSeries (ZMod p))) ⊆ s := by
  obtain ⟨n, hn⟩ := basis_sub p hs
  exact ⟨n, fun y hy => hn y (by rwa [sub_zero])⟩

/-- Extend freely chosen coefficients by zero in all degrees below n. -/
def series (n : ℤ) (f : ℤ → ZMod p) : LaurentSeries (ZMod p) :=
  HahnSeries.mk (fun i => if n ≤ i then f i else 0) (by
    apply Set.IsWF.isPWO
    apply BddBelow.wellFoundedOn_lt
    refine ⟨n, fun i hi => ?_⟩
    by_contra hn
    exact hi (ite_eq_right hn))

theorem series_range (n : ℤ) :
    Set.range (series p n) = (ball p n : Set (LaurentSeries (ZMod p))) := by
  ext y
  constructor
  · rintro ⟨f, rfl⟩
    exact mem_iff.mpr (fun _ hi => ite_eq_right (not_le.mpr hi))
  · intro hy
    refine ⟨y.coeff, HahnSeries.ext (funext fun i => ?_)⟩
    change (if n ≤ i then y.coeff i else 0) = y.coeff i
    split
    · rfl
    · exact (mem_iff.mp hy i (by omega)).symm

theorem continuous_series [TopologicalSpace (ZMod p)] [DiscreteTopology (ZMod p)] (n : ℤ) :
    Continuous (series p n) := by
  refine continuous_iff_continuousAt.mpr fun f => continuousAt_def.mpr fun s hs => ?_
  obtain ⟨m, hm⟩ := basis_sub p hs
  have h : ∀ᶠ g : ℤ → ZMod p in 𝓝 f, ∀ i ∈ Set.Ico n m, g i = f i := by
    refine (eventually_all_finite (Set.finite_Ico n m)).mpr fun i _ => ?_
    rw [← tendsto_pure, ← nhds_discrete]
    exact (continuous_apply i).continuousAt
  refine h.mono fun g hg => hm (series p n g) (mem_iff.mpr fun i hi => ?_)
  rw [coeff_sub, sub_eq_zero]
  change (if n ≤ i then g i else 0) = if n ≤ i then f i else 0
  split
  · exact hg i ⟨by assumption, hi⟩
  · rfl

theorem ball_compact (n : ℤ) : IsCompact (ball p n : Set (LaurentSeries (ZMod p))) := by
  let : TopologicalSpace (ZMod p) := ⊥
  let : DiscreteTopology (ZMod p) := ⟨rfl⟩
  rw [← series_range]
  exact isCompact_range (continuous_series p n)

end LFInfra.TateFourier.Laurent
