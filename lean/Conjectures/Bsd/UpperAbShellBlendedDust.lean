import Mathlib
import Conjectures.Bsd.ClosureUpperAirBudgetV1

noncomputable section

namespace Conjectures.Bsd.UpperAbShellBlendedDustAux

open Filter Real MeasureTheory CompactlySupported
open scoped Topology
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.RailLift

section SpanPart

variable {I : Type*} (M : Conjectures.Bsd.UpperAirBudgetV1.RailLift.Span I)

lemma span_le (f g : I → ℝ) {C : ℝ} (h : ∀ i, f i ≤ g i ∧ g i - f i ≤ C) :
    M.eval f ≤ M.eval g := by
  have a := M.pos (g-f) C (fun i => ⟨sub_nonneg.mpr (h i).1, (h i).2⟩)
  rwa [map_sub,sub_nonneg] at a

lemma span_const (c : ℝ) : M.eval (fun _ => c) = c * M.mass := by
  rw [Conjectures.Bsd.UpperAirBudgetV1.RailLift.Span.mass, ← smul_eq_mul, ← map_smul]
  congr 1
  ext
  simp

lemma span_bound {f : I → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) :
    |M.eval f| ≤ c * M.mass := by
  apply abs_le.mpr
  rw [← neg_mul, ← span_const M, ← span_const M]
  constructor
  · exact span_le M _ _ (C:=2*c) fun i => by have := abs_le.mp (h i); constructor <;> linarith
  · exact span_le M _ _ (C:=2*c) fun i => by have := abs_le.mp (h i); constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]
variable (μ : I → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

def mixFunc : C_c(E, ℝ) →ₚ[ℝ] ℝ where
  toFun f := M.eval fun i => ∫ z, f z ∂μ i
  map_add' f g := by
    rw [← map_add]
    congr 1; ext i
    exact integral_add f.integrable g.integrable
  map_smul' c f := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1; ext i
    exact integral_const_mul c f
  monotone' := by
    intro f g h
    refine span_le M _ _ (C:=‖(g-f).toBoundedContinuousFunction‖) fun i =>
      ⟨integral_mono f.integrable g.integrable h, ?_⟩
    rw [← integral_sub g.integrable f.integrable]
    apply le_of_abs_le
    exact abs_int_le (fun z => by simpa using (g-f).toBoundedContinuousFunction.norm_coe_le_norm z)

def mixMeas := RealRMK.rieszMeasure (mixFunc M μ)

theorem finiteMix : IsFiniteMeasure (mixMeas M μ) := by
  constructor
  unfold mixMeas
  rw [isOpen_univ.measure_eq_iSup_isCompact]
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r:=M.mass))
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hk => ?_
  obtain ⟨f,hf,-,hc,h⟩ := exists_continuous_one_zero_of_isCompact hk isClosed_empty (by simp)
  apply (RealRMK.rieszMeasure_le_of_eq_one _ (f:=⟨f,hc⟩) (fun z => (h z).1) hk hf).trans
  apply ENNReal.ofReal_le_ofReal
  rw [← one_mul M.mass]
  apply le_of_abs_le
  exact span_bound M (fun _ => abs_int_le (fun z => by
    simpa [abs_of_nonneg (h z).1] using (h z).2))

theorem mixture {K : ℝ} (hi : ∀ i, Integrable (‖·‖) (μ i))
    (hk : ∀ i, ∫ z, ‖z‖ ∂μ i ≤ K) :
    ∃ ν : Measure E, IsFiniteMeasure ν ∧
      ∀ (f : E → ℝ), Continuous f → ∀ (C : ℝ), (∀ z, |f z| ≤ C) →
        ∫ z, f z ∂ν = M.eval (fun i => ∫ z, f z ∂μ i) := by
  let := finiteMix M μ
  refine ⟨mixMeas M μ, inferInstance, ?_⟩
  intro f hf C hc
  have hC : 0 ≤ C := (abs_nonneg _).trans (hc 0)
  let g (n : ℕ) : C_c(E, ℝ) :=
    ⟨⟨fun z => f z * max 0 (1 - ‖z‖/(n+1)), by fun_prop⟩, by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (n+1:ℝ))
      intro z (hz : f z * max 0 (1 - ‖z‖/(n+1)) ≠ 0)
      rw [Metric.mem_closedBall,dist_zero_right]
      by_contra! h
      have hn : (0:ℝ) < n+1 := by positivity
      have h2 : 1 - ‖z‖/(n+1) ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hn]; linarith
      rw [max_eq_left h2, mul_zero] at hz
      exact hz rfl⟩
  have zero (c : ℝ) : Tendsto (fun n : ℕ => c/(n+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun n => ∫ z, g n z ∂mixMeas M μ) atTop
      (𝓝 (∫ z, f z ∂mixMeas M μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun _ => (g _).continuous.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · refine fun n => Eventually.of_forall fun z => ?_
      change ‖f z * max 0 (1 - ‖z‖/(n+1))‖ ≤ _
      rw [norm_eq_abs]
      have hn : (0:ℝ) < n+1 := by positivity
      have h1 : max 0 (1 - ‖z‖/(n+1)) ≤ 1 :=
        max_le zero_le_one (by have := div_nonneg (norm_nonneg z) hn.le; linarith)
      have h0 : 0 ≤ max 0 (1 - ‖z‖/(n+1)) := le_max_left _ _
      rw [abs_mul, abs_of_nonneg h0]
      calc |f z| * max 0 (1 - ‖z‖/(n+1)) ≤ C * 1 := mul_le_mul (hc z) h1 h0 hC
        _ = C := mul_one C
    · refine Eventually.of_forall fun z => ?_
      have := ((tendsto_const_nhds (x:=(0:ℝ))).max
        ((zero ‖z‖).const_sub 1)).const_mul (f z)
      simp only [sub_zero, max_eq_right zero_le_one, mul_one] at this
      exact this
  have ha := (ht.sub_const (M.eval (fun i => ∫ z, f z ∂μ i))).abs
  have b := ((zero C).mul_const K).mul_const M.mass
  rw [zero_mul,zero_mul] at b
  suffices h : (|(∫ z, f z ∂mixMeas M μ) - M.eval (fun i => ∫ z, f z ∂μ i)|) ≤ 0 by
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  refine le_of_tendsto_of_tendsto' ha b fun n => ?_
  rw [mixMeas, RealRMK.integral_rieszMeasure]
  change |M.eval _ - M.eval _| ≤ _
  rw [← map_sub]
  refine span_bound M fun i => ?_
  rw [Pi.sub_apply, ← integral_sub (g n).integrable (intable_c hf.aestronglyMeasurable C hc)]
  apply abs_int_bound (fun z => C/(n+1)*‖z‖) ((hi i).const_mul _)
  · intro z
    change |f z * max 0 (1 - ‖z‖/(n+1)) - f z| ≤ _
    have hn : (0:ℝ) < n+1 := by positivity
    have t0 : 0 ≤ ‖z‖/(n+1) := div_nonneg (norm_nonneg z) hn.le
    have e : C/(n+1)*‖z‖ = C * (‖z‖/(n+1)) := by ring
    rw [e, show f z * max 0 (1 - ‖z‖/(n+1)) - f z = f z * (max 0 (1 - ‖z‖/(n+1)) - 1) by ring,
      abs_mul]
    have h1 : |max 0 (1 - ‖z‖/(n+1)) - 1| ≤ ‖z‖/(n+1) := by
      rw [abs_le]; constructor
      · have := le_max_right 0 (1 - ‖z‖/(n+1)); linarith
      · have : max 0 (1 - ‖z‖/(n+1)) ≤ 1 := max_le zero_le_one (by linarith)
        linarith
    exact mul_le_mul (hc z) h1 (abs_nonneg _) hC
  · rw [integral_const_mul]; gcongr; exact hk i

end SpanPart

section ShellPart

variable {I : Type*} {d θ : ℝ} (B : Dust I d θ)

def grain (i : I) : Measure RailPoint :=
  (B.wind i).μ.map (Prod.mk (B.pos i))

instance grain_prob (i : I) : IsProbabilityMeasure (grain B i) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

theorem grain_exp (i : I) (hθ : sin θ ≠ 0) :
    Integrable (‖·‖) (grain B i) ∧
    ∫ z, ‖z‖ ∂grain B i ≤ d + (1+|sin θ|⁻¹)*4 := by
  let R := B.wind i
  let c := 1+|sin θ|⁻¹
  have hs : 0 < |sin θ| := abs_pos.mpr hθ
  have hc : 1 ≤ c := by
    have : 0 ≤ |sin θ|⁻¹ := inv_nonneg.mpr hs.le
    show 1 ≤ 1 + |sin θ|⁻¹; linarith
  let f z := d + c * (|axis θ 0 z| + |axis θ 1 z|)
  have hx := B.range i
  have cmp (z : ℝ × ℝ) : ‖(B.pos i,z)‖ ≤ f z := by
    have e0 : axis θ 0 z = z.1 := by simp [axis, rot]
    have e1 : axis θ 1 z = cos θ * z.1 + sin θ * z.2 := by simp [axis, rot]
    show ‖(B.pos i,z)‖ ≤ d + c * (|axis θ 0 z| + |axis θ 1 z|)
    rw [e0, e1, Prod.norm_def, Prod.norm_def]
    simp only [Real.norm_eq_abs]
    have hy : |z.2| ≤ |sin θ|⁻¹ * (|z.1| + |cos θ*z.1+sin θ*z.2|) := by
      rw [le_inv_mul_iff₀ hs, ← abs_mul]
      calc |sin θ * z.2| = |(cos θ*z.1+sin θ*z.2) - cos θ * z.1| := by congr 1; ring
        _ ≤ |cos θ*z.1+sin θ*z.2| + |cos θ * z.1| := abs_sub _ _
        _ = |cos θ*z.1+sin θ*z.2| + |cos θ| * |z.1| := by rw [abs_mul]
        _ ≤ |cos θ*z.1+sin θ*z.2| + 1 * |z.1| := by
            gcongr; exact abs_cos_le_one θ
        _ = |z.1| + |cos θ*z.1+sin θ*z.2| := by ring
    have S0 : 0 ≤ |z.1| + |cos θ*z.1+sin θ*z.2| := by positivity
    have hinv : |sin θ|⁻¹ ≤ c := by show _ ≤ 1 + _; linarith
    have hcS : |z.1| + |cos θ*z.1+sin θ*z.2| ≤ c * (|z.1| + |cos θ*z.1+sin θ*z.2|) := by
      nlinarith
    have hy2 : |sin θ|⁻¹ * (|z.1| + |cos θ*z.1+sin θ*z.2|) ≤
        c * (|z.1| + |cos θ*z.1+sin θ*z.2|) := mul_le_mul_of_nonneg_right hinv S0
    have hp : |B.pos i| ≤ d := by rw [abs_of_nonneg hx.1]; exact hx.2
    have hz1 : |z.1| ≤ |z.1| + |cos θ*z.1+sin θ*z.2| := by
      have := abs_nonneg (cos θ*z.1+sin θ*z.2); linarith
    have d0 : 0 ≤ d := hx.1.trans hx.2
    refine max_le ?_ (max_le ?_ ?_)
    · nlinarith
    · nlinarith
    · nlinarith
  have h (n : ℤ) : Integrable (fun z => |axis θ n z|) R.μ := R.intable_abs n
  have hs' : Integrable (fun z => |axis θ 0 z| + |axis θ 1 z|) R.μ := (h 0).add (h 1)
  have hf : Integrable f R.μ := (integrable_const _).add (hs'.const_mul _)
  have hi : Integrable (fun z => ‖(B.pos i,z)‖) R.μ :=
    hf.mono' (by fun_prop) (Eventually.of_forall (fun z => by simpa only [norm_norm] using cmp z))
  constructor
  · exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hi
  · rw [grain, integral_map (by fun_prop) (by fun_prop)]
    apply (integral_mono hi hf cmp).trans
    rw [integral_add (integrable_const _) (hs'.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_add (h 0) (h 1)]
    rw [int_map (R.projects 0) (|·|) (by fun_prop), int_map (R.projects 1) (|·|) (by fun_prop)]
    have g2 := gauss_abs
    have c0 : 0 ≤ c := by linarith
    show d + c * (∫ x, |x| ∂gauss + ∫ x, |x| ∂gauss) ≤ d + c * 4
    nlinarith

theorem exists_blended (hθ : sin θ ≠ 0) : ∃ S : Shell d θ, B.Blended S := by
  obtain ⟨μ,hμ,sp⟩ := mixture B.avg (grain B) (fun i => (grain_exp B i hθ).1)
    (fun i => (grain_exp B i hθ).2)
  have s (f : RailPoint → ℝ) (hf : Continuous f) (C : ℝ) (hb : ∀ z, |f z| ≤ C) :
      ∫ z, f z ∂μ = B.avg.eval (B.sample f) := by
    rw [sp f hf C hb]
    refine congrArg _ (funext fun i => ?_)
    rw [grain, integral_map (by fun_prop) hf.aestronglyMeasurable]; rfl
  refine ⟨⟨μ,hμ,?_⟩, s⟩
  intro n
  have hax := axis_continuous θ n
  have hmeas : Measurable (fun z : RailPoint => (z.1, axis θ n z.2)) :=
    measurable_fst.prodMk ((axis_measurable θ n).comp measurable_snd)
  refine ⟨hmeas, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  have c : Continuous (fun x => ∫ v, f (x,v) ∂gauss) :=
    continuous_of_dominated (by fun_prop)
      (fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _)
      (integrable_const _) (Eventually.of_forall fun _ => by fun_prop)
  have hfc : Continuous (fun z : RailPoint => f (z.1, axis θ n z.2)) := by fun_prop
  rw [integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable,
    integral_prod f (f.integrable _),
    ← B.position _ c, s _ hfc ‖f‖ (fun _ => f.norm_coe_le_norm _)]
  refine congrArg _ (funext fun i => ?_)
  exact int_map ((B.wind i).projects n) (fun u => f (B.pos i,u)) (by fun_prop)

theorem dominates {S : Shell d θ} (hS : B.Blended S) (a b : ℝ)
    (f : RailPoint → ℝ) (hf : Continuous f)
    {C : ℝ} (hc : ∀ z, z.1 ∈ Set.Ioo a b → |f z| ≤ C)
    (A : I → ℝ) {K : ℝ} (hA : ∀ i, 0 ≤ A i ∧ A i ≤ K)
    (h : ∀ i, B.pos i ∈ Set.Ioo a b → B.sample f i ≤ A i) :
    ∫ z in Prod.fst ⁻¹' Set.Ioo a b, f z ∂S.μ ≤ B.avg.eval A := by
  haveI := S.finite
  let w (n : ℕ) (x : ℝ) : ℝ := min 1 (max 0 (n * min (x-a) (b-x)))
  let g (n : ℕ) (z : RailPoint) : ℝ := w n z.1 * f z
  have w01 (n : ℕ) (x : ℝ) : 0 ≤ w n x ∧ w n x ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have wn (n : ℕ) (x : ℝ) (hx : x ∉ Set.Ioo a b) : w n x = 0 := by
    have : min (x-a) (b-x) ≤ 0 := le_of_not_gt fun p =>
      hx ⟨by have := min_le_left (x-a) (b-x); linarith,
          by have := min_le_right (x-a) (b-x); linarith⟩
    have h2 : (n:ℝ) * min (x-a) (b-x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) this
    show min 1 (max 0 ((n:ℝ) * min (x-a) (b-x))) = 0
    rw [max_eq_left h2, min_eq_right zero_le_one]
  have cont (n : ℕ) : Continuous (g n) := by
    show Continuous (fun z : RailPoint => min 1 (max 0 ((n:ℝ) * min (z.1-a) (b-z.1))) * f z)
    fun_prop
  have gb (n : ℕ) (z : RailPoint) : |g n z| ≤ |C| := by
    show |w n z.1 * f z| ≤ |C|
    by_cases hz : z.1 ∈ Set.Ioo a b
    · rw [abs_mul, abs_of_nonneg (w01 n z.1).1]
      have h1 := hc z hz
      have h2 : C ≤ |C| := le_abs_self C
      have := w01 n z.1
      nlinarith [abs_nonneg (f z)]
    · rw [wn n _ hz, zero_mul, abs_zero]; exact abs_nonneg _
  have ge (n : ℕ) (i : I) : B.sample (g n) i ≤ A i := by
    have e : B.sample (g n) i = w n (B.pos i) * B.sample f i :=
      integral_const_mul (μ:=(B.wind i).μ) (w n (B.pos i)) (fun z => f (B.pos i,z))
    rw [e]
    by_cases hi : B.pos i ∈ Set.Ioo a b
    · have hs := h i hi
      have := w01 n (B.pos i)
      have hA0 := (hA i).1
      nlinarith [mul_nonneg this.1 (sub_nonneg.2 hs), mul_nonneg (sub_nonneg.2 this.2) hA0]
    · rw [wn n _ hi, zero_mul]; exact (hA i).1
  rw [← integral_indicator (measurable_fst measurableSet_Ioo)]
  have tend (z : RailPoint) :
      Tendsto (fun n => g n z) atTop (𝓝 ((Prod.fst ⁻¹' Set.Ioo a b).indicator f z)) := by
    by_cases hz : z ∈ Prod.fst ⁻¹' Set.Ioo a b
    · rw [Set.indicator_of_mem hz]
      change a < z.1 ∧ _ at hz
      have ht := (tendsto_natCast_atTop_atTop.atTop_mul_const
        (show 0 < min (z.1-a) (b-z.1) from lt_min (by linarith [hz.1]) (by linarith [hz.2]))).eventually
          (eventually_ge_atTop 1)
      apply tendsto_const_nhds.congr'
      filter_upwards [ht] with n hn
      show f z = min 1 (max 0 ((n:ℝ) * min (z.1-a) (b-z.1))) * f z
      rw [min_eq_left (hn.trans (le_max_right (0:ℝ) _)), one_mul]
    · rw [Set.indicator_of_notMem hz]
      have : ∀ n, g n z = 0 := fun n => by
        show w n z.1 * f z = 0
        rw [wn n _ hz, zero_mul]
      simp only [this]
      exact tendsto_const_nhds
  apply le_of_tendsto' (tendsto_integral_of_dominated_convergence
    (fun _ => |C|) (fun n => (cont n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (gb n)) (Eventually.of_forall tend))
  intro n
  rw [hS (g n) (cont n) |C| (gb n)]
  refine span_le B.avg (C:=K+|C|) _ _ fun i => ⟨ge n i, ?_⟩
  have : |B.sample (g n) i| ≤ |C| := abs_int_le (fun _ => gb n _)
  have := (abs_le.mp this).1
  linarith [(hA i).2]

end ShellPart

end Conjectures.Bsd.UpperAbShellBlendedDustAux

theorem Conjectures.Bsd.UpperAbShellBlendedDust :
    (Conjectures.Bsd.UpperAirBudgetV1.RailLift.AbShellBlendedDust) := by
  refine ⟨fun I d θ B hθ => Conjectures.Bsd.UpperAbShellBlendedDustAux.exists_blended B hθ, ?_⟩
  intro I d θ B S hS a b f hf C hc A K hA h
  exact Conjectures.Bsd.UpperAbShellBlendedDustAux.dominates B hS a b f hf hc A hA h
