import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.AdjWeights
import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.AdjPull

noncomputable section
namespace HC10.Adj
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology Finset Air495
open scoped Classical ENNReal
variable {b : ℕ} {m : ℕ → ℕ} {a : Fin b → ℝ}

theorem run_lift {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    (q : ∀ l, E d l × ℝ → Fin (m l)) (c : ∀ l, Fin (m l) → Fin b)
    (hq : ∀ l, Measurable (q l)) (fn : ℕ → Air495.Y → ℝ) (bf : ∀ n y, |fn n y| ≤ 1)
    (hup : ∀ n (t : ∀ l, E d l × ℝ → ℝ) (M t0 : ℝ),
      (∀ l, Measurable (t l)) → (∀ l z, t l z ∈ Set.Icc (0:ℝ) M) →
      Tendsto (fun l => ∫ z, t l z ∂Air495.mark d l β) atTop (𝓝 t0) →
      Tendsto (fun l => ∫ z, |rate (Air495.mark d l β) (t l) (fun u => fn n (score u)) z
        - t0 * fn (n+1) (score z)| ∂clocks d l β) atTop (𝓝 0))
    (hbal : ∀ n, Tendsto (fun l => ∫ z, fn (n+1) (score z)^2 -
       fn n (score z) * fn (n+2) (score z) ∂clocks d l β) atTop (𝓝 0)) :
    let D := fun l => vol d l β
    let ν := fun l => Air495.mark d l β
    let μ := fun l => cells (ν l) (D l) (q l)
    let u := fun l => mass (ν l) (D l) (q l)
    let F := fun l n => liftF (m := m l) (l := l) (d := d) (fn n)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ i, u l i < ε) →
    (∀ i, Tendsto (fun l => (∑ j, if c l j = i then u l j else 0)/D l)
      atTop (𝓝 (a i))) →
    (∀ i, 0 ≤ a i) →
    ∀ t : Fin b → ℝ, (∀ i, 0 ≤ t i) → ∀ n : ℕ, Tendsto
      (fun l => ∫ x, |gen (μ l) (fun j => t (c l j)) (D l) (F l n) x -
       2*(∑ i, t i*a i)*(F l n x - F l (n+1) x)| ∂Measure.pi (μ l)) atTop (𝓝 0) := by
  intro D ν μ u F hs hf ha t ht n
  let _ : ∀ l, IsProbabilityMeasure (ν l) := fun l => markProb d l hd hb
  let _ : ∀ l j, IsProbabilityMeasure (μ l j) := fun l j => cells_prob (ν l) (D l) (q l) j
  have hp : ∀ l, 0 < D l := fun l => markVolPos d l hd hb
  let M := ∑ i, t i
  let T := ∑ i, t i * a i
  let U := fun l j => t (c l j)
  have hM : 0 ≤ M := sum_nonneg fun i _ => ht i
  have hT : 0 ≤ T := sum_nonneg fun i _ => mul_nonneg (ht i) (ha i)
  have hU : ∀ l j, 0 ≤ U l j ∧ U l j ≤ M := fun l j =>
    ⟨ht _, single_le_sum (f:=t) (fun i _ => ht i) (mem_univ (c l j))⟩
  obtain ⟨δ,hδ,hmax⟩ := shrink hs
  have hmean := avg d hd hb q c hq t hf
  have htend : Tendsto (fun l => total (μ l) (U l) (D l) []) atTop (𝓝 T) := by
    have hz := hδ.const_mul M
    rw [mul_zero] at hz
    have hy : Tendsto (fun l => total (μ l) (U l) (D l) [] -
        ∫ y, U l (q l y) ∂ν l) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun l => ?_) hz
      rw [Real.norm_eq_abs]
      exact total_diff (ν l) (D l) (q l) (hp l) (hq l) (hmax l) (U l) hM (hU l)
    have hx := hy.add hmean
    rw [zero_add] at hx
    exact hx.congr' (Eventually.of_forall fun l => sub_add_cancel _ _)
  have ho (l j) : occ (μ l) [] j ≤ u l j := (occ_mass (ν l) (D l) (q l) (hp l) j).1
  refine gen_limit μ (fun _ => []) U D F (fun _ => empty_meas)
    (fun _ k => lift_meas _ _ _ (fn k)) (fun _ k _ => bf k _) hp (pointVolTop hd hb)
    hU hM hT (fun l => (sum_le_sum fun j _ => ho l j).trans_eq
      (mass_sum (ν l) (D l) (q l) (hp l) (hq l)))
    (fun l j => (ho l j).trans (hmax l j)) hδ htend ?_ ?_ n
  · intro k
    have hm : ∀ l, Measurable (fun z => U l (q l z)) :=
      fun l => (measurable_of_countable (U l)).comp (hq l)
    have h := (hup k (fun l z => U l (q l z)) M T hm
      (fun l z => hU l (q l z)) hmean).add (hδ.const_mul (4*M))
    rw [mul_zero,add_zero] at h
    exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
      (fun l => insert_L1 hd hb (hq l) hM (hU l) (hmax l) (bf k) (bf (k+1)) T) h
  · intro k
    refine (hbal k).congr' (Eventually.of_forall fun l => ?_)
    refine (lift_avg hd hb (hq l) (fun y => fn (k+1) y ^ 2 - fn k y * fn (k+2) y)
      ⟨2,fun y => ?_⟩).symm
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_pow]
    exact (add_le_add (pow_le_one₀ (abs_nonneg _) (bf _ _))
      ((mul_le_of_le_one_right (abs_nonneg _) (bf (k+2) y)).trans (bf k y))).trans (by norm_num)

end HC10.Adj
end
