import Conjectures.Bsd.ClosureDotPort02.FiniteBoxOverlap
import Mathlib.Algebra.BigOperators.Ring.Finset

-- A single common right endpoint represents a finite signed step profile.
-- Endpoint conservation cancels the common boundary terms.
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace DotTwoBankOverlap

def endpointProfile {ι : Type} (F : Finset ι) (x α : ι → ℝ)
    (B t : ℝ) : ℝ :=
  ∑ i ∈ F, α i * (Ioc (x i) B).indicator (1 : ℝ → ℝ) t

def endpointCorrelation {ι : Type} (F : Finset ι) (x α : ι → ℝ)
    (s : ℝ) : ℝ :=
  -(∑ i ∈ F, ∑ j ∈ F, α i * α j * |s + x i - x j|) / 2

private theorem box_product_integrable (a b c d s : ℝ) :
    Integrable (fun t : ℝ => (Ioc a b).indicator (1 : ℝ → ℝ) t *
      (Ioc c d).indicator (1 : ℝ → ℝ) (t+s)) := by
  classical
  let V : Set ℝ := Ioc a b ∩ {t : ℝ | t+s ∈ Ioc c d}
  have hpre : MeasurableSet {t : ℝ | t+s ∈ Ioc c d} := by
    change MeasurableSet ((fun t : ℝ => t+s) ⁻¹' Ioc c d)
    exact measurableSet_Ioc.preimage (measurable_id.add measurable_const)
  have hV : MeasurableSet V := measurableSet_Ioc.inter hpre
  have hlt : (volume : Measure ℝ) V < ∞ :=
    (measure_mono (show V ⊆ Ioc a b from inter_subset_left)).trans_lt
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  have hi : Integrable (V.indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (C := (1 : ℝ)) hlt.ne).integrable_indicator hV
  have hp :
      (fun t : ℝ => (Ioc a b).indicator (1 : ℝ → ℝ) t *
        (Ioc c d).indicator (1 : ℝ → ℝ) (t+s)) = V.indicator (1 : ℝ → ℝ) := by
    funext t
    by_cases ha : t ∈ Ioc a b
    · by_cases hc : t+s ∈ Ioc c d
      · have hv : t ∈ V := ⟨ha,hc⟩
        rw [Set.indicator_of_mem ha (1 : ℝ → ℝ), Set.indicator_of_mem hc (1 : ℝ → ℝ),
          Set.indicator_of_mem hv (1 : ℝ → ℝ)] <;> simp
      · have hv : t ∉ V := fun h => hc h.2
        rw [Set.indicator_of_mem ha (1 : ℝ → ℝ), Set.indicator_of_notMem hc (1 : ℝ → ℝ),
          Set.indicator_of_notMem hv (1 : ℝ → ℝ)] <;> simp
    · by_cases hc : t+s ∈ Ioc c d
      · have hv : t ∉ V := fun h => ha h.1
        rw [Set.indicator_of_notMem ha (1 : ℝ → ℝ), Set.indicator_of_mem hc (1 : ℝ → ℝ),
          Set.indicator_of_notMem hv (1 : ℝ → ℝ)] <;> simp
      · have hv : t ∉ V := fun h => ha h.1
        rw [Set.indicator_of_notMem ha (1 : ℝ → ℝ), Set.indicator_of_notMem hc (1 : ℝ → ℝ),
          Set.indicator_of_notMem hv (1 : ℝ → ℝ)] <;> simp
  rw [hp]
  exact hi

private theorem row_cancels {ι : Type} (F : Finset ι) (α g : ι → ℝ)
    (hz : ∑ i ∈ F, α i = 0) :
    (∑ i ∈ F, ∑ j ∈ F, α i * α j * g i) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.sum_mul, ← Finset.mul_sum, hz] <;> ring

private theorem col_cancels {ι : Type} (F : Finset ι) (α g : ι → ℝ)
    (hz : ∑ i ∈ F, α i = 0) :
    (∑ i ∈ F, ∑ j ∈ F, α i * α j * g j) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  rw [← Finset.sum_mul, ← Finset.sum_mul, hz] <;> ring

theorem integral_profile_eq_endpointCorrelation {ι : Type}
    (F : Finset ι) (x α : ι → ℝ) (B s : ℝ)
    (hx : ∀ i ∈ F, x i ≤ B) (hz : ∑ i ∈ F, α i = 0) :
    (∫ t : ℝ, endpointProfile F x α B t * endpointProfile F x α B (t+s)) =
      endpointCorrelation F x α s := by
  classical
  let V (i j : ι) (t : ℝ) : ℝ :=
    (α i * α j) * ((Ioc (x i) B).indicator (1 : ℝ → ℝ) t *
      (Ioc (x j) B).indicator (1 : ℝ → ℝ) (t+s))
  have hV (i j : ι) : Integrable (V i j) :=
    (box_product_integrable (x i) B (x j) B s).const_mul (α i * α j)
  have hp :
      (fun t : ℝ => endpointProfile F x α B t * endpointProfile F x α B (t+s)) =
        fun t => ∑ i ∈ F, ∑ j ∈ F, V i j t := by
    funext t
    unfold endpointProfile
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp only [V]
    ring
  have hs :
      (∫ t : ℝ, endpointProfile F x α B t * endpointProfile F x α B (t+s)) =
      ∑ i ∈ F, ∑ j ∈ F,
        (α i * α j) *
          (-(|s+x i-x j| - |s+x i-B| - |s+B-x j| + |s+B-B|) / 2) := by
    rw [hp, integral_finsetSum F
      (fun i hi => integrable_finsetSum F (fun j hj => hV i j))]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum F (fun j hj => hV i j)]
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp only [V]
    rw [integral_const_mul, integral_ioc_shift_abs (x i) B (x j) B s (hx i hi) (hx j hj)]
  rw [hs]
  calc
    _ = (-1/2 : ℝ) *
        (∑ i ∈ F, ∑ j ∈ F,
          (α i * α j * |s+x i-x j| - α i * α j * |s+x i-B| -
            α i * α j * |s+B-x j| + α i * α j * |s+B-B|)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      ring
    _ = endpointCorrelation F x α s := by
      unfold endpointCorrelation
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [row_cancels F α (fun i => |s+x i-B|) hz,
        col_cancels F α (fun j => |s+B-x j|) hz,
        row_cancels F α (fun _ => |s+B-B|) hz]
      ring

theorem endpointCorrelation_eq_ramp {ι : Type}
    (F : Finset ι) (x α : ι → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hz : ∑ i ∈ F, α i = 0) :
    endpointCorrelation F x α s =
      -(∑ i ∈ F, ∑ j ∈ F, α i * α j * max (|x i-x j|-s) 0) / 2 := by
  classical
  let A := ∑ i ∈ F, ∑ j ∈ F, α i * α j * |s+x i-x j|
  let A' := ∑ i ∈ F, ∑ j ∈ F, α i * α j * |s-(x i-x j)|
  let H := ∑ i ∈ F, ∑ j ∈ F, α i * α j * max (|x i-x j|-s) 0
  let C := ∑ i ∈ F, ∑ j ∈ F, α i * α j * s
  have hsym : A = A' := by
    dsimp only [A,A']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show s+x j-x i = s-(x i-x j) by ring, mul_comm (α j) (α i)]
  have hC : C = 0 := row_cancels F α (fun _ => s) hz
  have hp : A + A' = 2 * (C + H) := by
    calc
      A + A' = ∑ i ∈ F, ∑ j ∈ F, (α i * α j * |s+x i-x j| +
          α i * α j * |s-(x i-x j)|) := by
        simp only [A,A',Finset.sum_add_distrib]
      _ = ∑ i ∈ F, ∑ j ∈ F, 2 * (α i * α j * s +
          α i * α j * max (|x i-x j|-s) 0) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [show s+x i-x j = s+(x i-x j) by ring,
          ← mul_add, abs_pair_shift_ramp s (x i-x j) hs]
        ring
      _ = 2 * (C + H) := by
        simp only [C,H,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  have hA : A = H := by linarith only [hsym,hC,hp]
  change -A / 2 = -H / 2
  rw [hA]

end DotTwoBankOverlap
