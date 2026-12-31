import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Duration
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Fdd
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Tight
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Expect

noncomputable section
namespace DistantBridge
open MeasureTheory TothGreen Filter Topology
open scoped Classical

variable {d : ℕ} {κ : Measure (W d)} [IsProbabilityMeasure κ]

def Test (F : ℝ → W d → ℝ) : Prop :=
  Measurable (Function.uncurry F) ∧ (∀ t p, |F t p| ≤ 1) ∧
  ∀ s t p q (u : ℝ), 0 ≤ u → (∀ i a k, |p i a k-q i a k| ≤ u) →
    |F s p-F t q| ≤ |s-t|+u

lemma expect_limit (hd : 3 ≤ d) (hκ : IsBridge κ)
    (R : TothPTL.RWData d) {θ : Y d} {F : ℝ → W d → ℝ} (hF : Test F)
    {z : ℕ → Fin d → ℤ} (hr : Tendsto (fun n => radius (z n)^2) atTop atTop)
    (hv : ∀ i, Tendsto (fun n => (z n i:ℝ) / radius (z n)) atTop (𝓝 (θ i)))
    {x : ℝ} {y : ℕ → ℝ} (hx : 0 < x) (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => expectAt R F (z n) (y n)) atTop (𝓝 (target κ θ F x)) := by
  let b := fun n => radius (z n)^2 * y n
  let v := fun i => θ i / Real.sqrt x
  have hb : Tendsto b atTop atTop := hr.atTop_mul_pos hx hy
  have hi (i) : Tendsto (fun n => (z n i:ℝ) / Real.sqrt (b n)) atTop (𝓝 (v i)) := by
    refine ((hv i).div hy.sqrt (by positivity)).congr' ?_
    filter_upwards with n
    have hp : 0 ≤ radius (z n) := Real.sqrt_nonneg _
    simp only [Pi.div_apply, b, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp, div_div]
  have hp := Fdd.dens_prod_pos v
  have hl := (Fdd.mass_limit R hb hi).eventually (lt_mem_nhds (half_lt_self hp))
  exact expectation θ F hF.1 hF.2.1 hF.2.2 hx hy _ (weak hd R hκ hb hi)
    (tight hd R hb (half_pos hp) (hl.mono fun _ hn => hn.le))

theorem ref_limit (hd : 3 ≤ d) (hκ : IsBridge κ) (R : TothPTL.RWData d)
    {θ : Y d} {F : ℝ → W d → ℝ} (hF : Test F)
    {β : ℕ → ℝ} {x y : ℕ → TothPTL.Lat d} (hb : Tendsto β atTop atTop)
    (hz : Tendsto (fun n => radius (y n - x n) / Real.sqrt (β n)) atTop atTop)
    (hv : ∀ i, Tendsto (fun n => ((y n - x n) i:ℝ) / radius (y n - x n)) atTop (𝓝 (θ i))) :
    Tendsto (fun n => β n * radius (y n - x n)^(d-2) * refArg R (β n) (x n) (y n) F)
      atTop (𝓝 (∫ t in Set.Ioi (0:ℝ), normalProfile d t * target κ θ F t)) := by
  let z := fun n => y n - x n
  have h := moving_duration hd β z hb hz (fun n => expectAt R F (z n)) (target κ θ F)
    (fun n => expectAt_bound R F hF.2.1 _) (fun hr _ _ hx hy => expect_limit hd hκ R hF hr hv hx hy)
  refine h.congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 0),hz.eventually (eventually_gt_atTop 0)]
    with n hp hn
  have hr : 0 < radius (y n - x n) := (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hp)).mp hn
  rw [ref_eq R hp _ _ hr F hF.1]

lemma const_limit (hd : 3 ≤ d) (hκ : IsBridge κ) (R : TothPTL.RWData d)
    {θ : Y d} {β : ℕ → ℝ} {x y : ℕ → TothPTL.Lat d} (hb : Tendsto β atTop atTop)
    (hz : Tendsto (fun n => radius (y n - x n) / Real.sqrt (β n)) atTop atTop)
    (hv : ∀ i, Tendsto (fun n => ((y n - x n) i:ℝ) / radius (y n - x n)) atTop (𝓝 (θ i))) :
    Tendsto (fun n => β n * radius (y n - x n)^(d-2) *
      refArg R (β n) (x n) (y n) (fun _ _ => 1))
      atTop (𝓝 (∫ t in Set.Ioi (0:ℝ), normalProfile d t)) := by
  have ht : Test (d:=d) (fun _ _ => 1) := by
    refine ⟨measurable_const, by simp, ?_⟩
    intro s t p q u hu _
    simpa only [sub_self,abs_zero] using add_nonneg (abs_nonneg (s-t)) hu
  simpa only [target,integral_const,probReal_univ,one_smul,mul_one] using
    ref_limit hd hκ R ht (x:=x) (y:=y) hb hz hv

end DistantBridge
end
