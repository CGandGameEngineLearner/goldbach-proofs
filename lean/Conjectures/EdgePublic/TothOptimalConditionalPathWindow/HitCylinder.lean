import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.GridLower
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.WeightedComparisonD10

namespace TothOCW

noncomputable section
open MeasureTheory
open scoped Classical

set_option maxHeartbeats 650000 in
theorem hit_cylinder_lower {d : ℕ} (hd3 : 3 ≤ d) (hr : UniformRemRate (d := d) (by omega)) :
    ∃ b₀ V : ℝ, 1 < b₀ ∧ 0 < V ∧
      ∀ {β : ℝ}, b₀ ≤ β →
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
          (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ),
        (∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
        (∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card)) →
        (∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
          (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
          (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
          (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
            ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
        ∀ π : ℝ → Ω → Equiv.Perm (Fin d → ℤ),
        (∀ t z, Measurable (fun ω => π t ω z)) →
        (∀ t : ℝ, 0 ≤ t → t ≤ β →
          μ {ω | ¬ (∀ u v, π t ω u = v ↔
            (∃ a : ℝ, a ≤ t ∧
              Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
                p.1 < r.1 ∧
                (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
                ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, u) (a, v) ∧
              ∀ e, touchesZ e v → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
        ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
          (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ),
        (∀ i s, Measurable (Nproc i s)) →
        (∀ i ξ, Nproc i 0 ξ = 0) →
        (∀ i ξ, Monotone (fun t => Nproc i t ξ)) →
        (∀ (m : ℕ) (e : Fin m → (Fin d × Bool)) (a b : Fin m → ℝ) (k : Fin m → ℕ),
          (∀ i, 0 ≤ a i ∧ a i < b i) →
          (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
          (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
            ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
        ∀ (x y : Fin d → ℤ), x ≠ y →
          let s : ℝ := (d : ℝ) / 2
          let D : ℝ := β ^ (s - 1)
          let J : ℝ := 1 + (∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2) / β
          let u : ℝ := J / D
          let err : ℝ := if s < 2 then u ^ (s - 1) else if s = 2 then u * (1 - Real.log u) else u
          let G := ∑' i : ℕ, (ν {ξ | (fun c : Fin d => x c +
            (Nproc (c, true) (((i : ℝ) + 1) * β) ξ : ℤ) - (Nproc (c, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y}).toReal
          J ≤ D →
          ∀ (flag : Bool),
            ∀ B : Set (PathSpace d), IsFinCyl B →
              (refMeasure ν Nproc β x y B).toReal ≤
                (realMeasure μ π β x y flag B).toReal + V * G * err := by
  have hd : 0 < d := by omega
  obtain ⟨M,b,C,hM,hb,hC,hret⟩ := hr
  obtain ⟨b',V,hb',hV,hbad⟩ := refM_compl_goodRW_le hd3 (M+2)
  refine ⟨max b b', V + 2*C, hb.trans_le (le_max_left _ _), by positivity, ?_⟩
  intro β hβ Ω _ μ _ bells hbell hm hp π hπm hπ Ξ _ ν _ Nproc hNm hN0 hmon hNlaw
    x y hxy s D J u err G hJD flag B hB
  have hβ1 : 1 ≤ β := hb.le.trans ((le_max_left _ _).trans hβ)
  obtain ⟨η,hη,hη',hηC,hctl⟩ := hret ((le_max_left _ _).trans hβ)
  let n := ⌊D⌋₊
  let K := ⌈(8 * (d : ℝ) * Real.exp 1) * β ^ s⌉₊
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hβ0 : 0 < β := by linarith
  have hsum : Summable (fun i : ℕ => (ν {ξ | (fun k : Fin d => x k + (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
      (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y}).toReal) := by
    have hp : Summable (fun i : ℕ => ((i : ℝ) + 1) ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) :=
      (TothGreen.powers (by linarith : -(d : ℝ) / 2 < -1)).mul_right _
    refine hp.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) (fun i => ?_)
    have hset : {ξ | (fun k : Fin d => x k + (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
        (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y} =
        {ξ | rwInc Nproc 0 (((i : ℝ) + 1) * β) ξ = y - x} := by
      ext ξ; simp only [Set.mem_ofPred_eq, rwInc_zero_eq_sub Nproc hN0]
      constructor <;> intro h <;> funext k <;> [have := congrFun h k; have := congrFun h k] <;>
        simp only [Pi.add_apply, Pi.sub_apply] at * <;> omega
    rw [hset, rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw le_rfl (by positivity) (y - x), sub_zero]
    have h1 := TothGreen.kernel_le (TothGreen.mesh_lower hβ1 i) (y - x)
    rwa [Real.mul_rpow (by positivity) hβ0.le] at h1
  have hrad_sq : TothGreen.radius (y - x) ^ 2 = ∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2 := by
    unfold TothGreen.radius
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    apply Finset.sum_congr rfl; intro i _; simp only [Pi.sub_apply, Int.cast_sub]; ring
  let Y := fun i : ℕ => {ξ | gridWalk Nproc x ξ (((i : ℝ)+1)*β) = y}
  let F := fun i : ℕ => {ξ | gridWalk Nproc x ξ (((i : ℝ)+1)*β) = y ∧
    ¬ GoodRW Nproc x y β n (M+2) K (i+1) ξ}
  let A := fun i : ℕ => goodGridLap Nproc β x y B n M K (i+1)
  let YB := fun i : ℕ => {ξ | gridWalk Nproc x ξ (((i : ℝ)+1)*β) = y ∧ recYFn Nproc β x (i+1) ξ ∈ B}
  have hbad' : ∑' i, ν.real (F i) ≤ V*G*err := by
    have h := hbad ((le_max_right _ _).trans hβ) Ξ ν Nproc hNm hN0 hmon hNlaw x y
    dsimp only at h
    rw [hrad_sq] at h
    exact h hJD
  have hD : 0 < D := by unfold D; positivity
  have hJ : 1 ≤ J := le_add_of_nonneg_right (by positivity)
  have hu : 0 < u := div_pos (zero_lt_one.trans_le hJ) hD
  have he : u ≤ err := (u_and_u_rpow_le_err hd3 hu ((div_le_one hD).mpr hJD)).1
  have hηe : η ≤ C*err := by
    refine hηC.trans (mul_le_mul_of_nonneg_left (le_trans ?_ he) hC.le)
    calc β ^ (-s) ≤ β ^ (-(s-1)) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
      _ = 1 / D := by rw [Real.rpow_neg hβ0.le,one_div]
      _ ≤ u := div_le_div_of_nonneg_right hJ hD.le
  have hy : Summable (fun i => ν.real (Y i)) := hsum
  have hf : Summable (fun i => ν.real (F i)) :=
    hy.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun _ => measureReal_mono (fun _ h => h.1))
  have hG : 0 ≤ G := tsum_nonneg fun _ => ENNReal.toReal_nonneg
  have hpoint (i : ℕ) :
      ν.real (YB i) ≤ μ.real (gridFullHit π β x y B (i+1)) + ν.real (F i) + 2*η*ν.real (Y i) := by
    have hcov : YB i ⊆ A i ∪ F i := by
      intro ξ h
      by_cases hg : GoodRW Nproc x y β n (M+2) K (i+1) ξ
      · exact Or.inl ⟨hg,by simpa only [Nat.cast_add, Nat.cast_one] using h.1, h.2⟩
      · exact Or.inr ⟨h.1,hg⟩
    have hle : ν.real (A i) ≤ ν.real (Y i) := by
      refine measureReal_mono ?_ (measure_ne_top ν (Y i))
      intro ξ h
      change gridWalk Nproc x ξ (((i : ℝ)+1)*β) = y
      simpa only [Nat.cast_add,Nat.cast_one] using h.2.1
    have hlow : (1-2*η) * ν.real (A i) ≤ μ.real (gridFullHit π β x y B (i+1)) :=
      grid_lower_lap μ π ν Nproc hNm hN0 hmon hNlaw hd hβ1 hM hxy hη hη' hctl hπm
        bells hbell hm hp hπ B hB n (i+1)
    have hle' := (measureReal_mono (μ := ν) hcov).trans (measureReal_union_le _ _)
    linarith only [hle',hlow,mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*η)]
  rw [refMeasure_apply_toReal ν Nproc hNm β x y (isFinCyl_measurable hB)]
  refine Real.tsum_le_of_sum_le (fun _ => ENNReal.toReal_nonneg) ?_
  intro I
  refine (Finset.sum_le_sum (s := I) fun i _ => hpoint i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := gridFullHit_sum_le μ hπm (isFinCyl_measurable hB) β x y flag I
  have h2 := (hf.sum_le_tsum I (fun _ _ => measureReal_nonneg)).trans hbad'
  have h3 : ∑ i ∈ I, ν.real (Y i) ≤ G := hy.sum_le_tsum I (fun _ _ => measureReal_nonneg)
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2*η),
    mul_le_mul_of_nonneg_right hηe hG]

end
end TothOCW
