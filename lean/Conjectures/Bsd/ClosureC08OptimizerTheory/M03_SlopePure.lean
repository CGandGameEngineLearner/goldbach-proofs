import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M01_Foundation

/-!
Auto-ported bundle `M03_SlopePure` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law --- -/
namespace Conjectures.Bsd.SeedC03.SLaw
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable (a b : SLaw) {s t : ℝ}

lemma mass_nonneg : 0 ≤ a.mass := measureReal_nonneg
lemma measureReal_le_mass (S : Set ℝ) : a.μ.real S ≤ a.mass :=
  measureReal_mono (subset_univ S)

lemma call_int (t : ℝ) : Integrable (fun x ↦ max (x - t) 0) a.μ :=
  Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strike.payoff a.integrable t
lemma put_int (t : ℝ) : Integrable (fun x ↦ max (t - x) 0) a.μ :=
  ((integrable_const _).sub a.integrable).sup (integrable_const 0)
lemma dev_int (t : ℝ) : Integrable (fun x ↦ |x - t|) a.μ :=
  (a.integrable.sub (integrable_const _)).abs

lemma call_nonneg (t : ℝ) : 0 ≤ a.call t :=
  integral_nonneg fun _ ↦ le_max_right ..
lemma put_nonneg (t : ℝ) : 0 ≤ a.put t :=
  integral_nonneg fun _ ↦ le_max_right ..
lemma dev_nonneg (t : ℝ) : 0 ≤ a.dev t :=
  integral_nonneg fun _ ↦ abs_nonneg ..

lemma call_antitone : Antitone a.call := fun _ _ h ↦
  integral_mono (a.call_int _) (a.call_int _)
    (fun _ ↦ max_le_max (sub_le_sub_left h _) le_rfl)

lemma put_monotone : Monotone a.put := fun _ _ h ↦
  integral_mono (a.put_int _) (a.put_int _)
    (fun _ ↦ max_le_max (sub_le_sub_right h _) le_rfl)

lemma parity (t : ℝ) : a.call t - a.put t = a.moment - a.mass * t := by
  rw [call, put, moment, mass, ← smul_eq_mul, ← integral_const,
    ← integral_sub a.integrable (integrable_const _),
    ← integral_sub (a.call_int _) (a.put_int _)]
  congr 1; funext x; grind

lemma call_add_put (t : ℝ) : a.call t + a.put t = a.dev t := by
  rw [call, put, dev, ← integral_add (a.call_int _) (a.put_int _)]
  congr 1; funext x; grind

lemma call_le_dev (t : ℝ) : a.call t ≤ a.dev t :=
  (le_add_of_nonneg_right (a.put_nonneg _)).trans_eq (a.call_add_put _)
lemma put_le_dev (t : ℝ) : a.put t ≤ a.dev t :=
  (le_add_of_nonneg_left (a.call_nonneg _)).trans_eq (a.call_add_put _)

lemma moment_eq : a.moment = a.call 0 - a.put 0 := by simp [a.parity]
lemma put_eq (t : ℝ) : a.put t = a.call t - (a.moment - a.mass * t) := by
  rw [← a.parity]; ring

lemma moment_sub_le_call (t : ℝ) : a.moment - a.mass * t ≤ a.call t := by
  rw [← a.parity]; exact sub_le_self _ (a.put_nonneg _)
lemma le_dev (t : ℝ) : |a.moment - a.mass * t| ≤ a.dev t := by
  rw [← a.parity, ← a.call_add_put]
  have := abs_add_le (a.call t) (-a.put t)
  rwa [abs_neg, abs_of_nonneg (a.put_nonneg t), abs_of_nonneg (a.call_nonneg t)] at this

@[simp] lemma mass_zero : (0 : SLaw).mass = 0 := by simp [mass]
@[simp] lemma mass_dirac (x) : (dirac x).mass = 1 := by simp [mass]
@[simp] lemma mass_one : (1 : SLaw).mass = 1 := by simp [mass]
@[simp] lemma mass_add : (a + b).mass = a.mass + b.mass :=
  by simp [mass, Measure.real, ENNReal.toReal_add]
@[simp] lemma mass_smul (r : ℝ≥0) : (r • a).mass = r * a.mass :=
  measureReal_nnreal_smul_apply _
lemma mass_scale {r : ℝ} (hr : 0 ≤ r) : (a.scale r).mass = r * a.mass := by
  rw [scale, mass_smul, Real.coe_toNNReal _ hr]
lemma mass_normalize : a.normalize.mass = a.mass / a.mass := by
  rw [normalize, mass_scale _ (inv_nonneg.mpr a.mass_nonneg), div_eq_inv_mul]

@[simp] lemma moment_zero : (0 : SLaw).moment = 0 := by simp [moment]
@[simp] lemma moment_dirac (x) : (dirac x).moment = x := by simp [moment]
@[simp] lemma moment_one : (1 : SLaw).moment = 0 := by simp [moment]
@[simp] lemma moment_add : (a + b).moment = a.moment + b.moment :=
  integral_add_measure a.integrable b.integrable
@[simp] lemma moment_smul (r : ℝ≥0) : (r • a).moment = r * a.moment :=
  integral_smul_nnreal_measure _ _
lemma moment_scale {r : ℝ} (hr : 0 ≤ r) : (a.scale r).moment = r * a.moment := by
  rw [scale, moment_smul, Real.coe_toNNReal _ hr]
lemma moment_normalize : a.normalize.moment = a.moment / a.mass := by
  rw [normalize, moment_scale _ (inv_nonneg.mpr a.mass_nonneg), div_eq_inv_mul]

@[simp] lemma call_zero (t) : (0 : SLaw).call t = 0 := by simp [call]
@[simp] lemma call_dirac (x) (t) : (dirac x).call t = max (x - t) 0 := by simp [call]
@[simp] lemma call_one (t) : (1 : SLaw).call t = max (-t) 0 := by simp [call]
@[simp] lemma call_add (t) : (a + b).call t = a.call t + b.call t :=
  integral_add_measure (a.call_int t) (b.call_int t)
@[simp] lemma call_smul (r : ℝ≥0) (t) : (r • a).call t = r * a.call t :=
  integral_smul_nnreal_measure _ _
lemma call_scale {r : ℝ} (hr : 0 ≤ r) (t) : (a.scale r).call t = r * a.call t := by
  rw [scale, call_smul, Real.coe_toNNReal _ hr]
lemma call_normalize (t) : a.normalize.call t = a.call t / a.mass := by
  rw [normalize, call_scale _ (inv_nonneg.mpr a.mass_nonneg), div_eq_inv_mul]

@[simp] lemma put_zero (t) : (0 : SLaw).put t = 0 := by simp [put]
@[simp] lemma put_dirac (x) (t) : (dirac x).put t = max (t - x) 0 := by simp [put]
@[simp] lemma put_one (t) : (1 : SLaw).put t = max t 0 := by simp [put]
@[simp] lemma put_add (t) : (a + b).put t = a.put t + b.put t :=
  integral_add_measure (a.put_int t) (b.put_int t)
@[simp] lemma put_smul (r : ℝ≥0) (t) : (r • a).put t = r * a.put t :=
  integral_smul_nnreal_measure _ _
lemma put_scale {r : ℝ} (hr : 0 ≤ r) (t) : (a.scale r).put t = r * a.put t := by
  rw [scale, put_smul, Real.coe_toNNReal _ hr]
lemma put_normalize (t) : a.normalize.put t = a.put t / a.mass := by
  rw [normalize, put_scale _ (inv_nonneg.mpr a.mass_nonneg), div_eq_inv_mul]

@[simp] lemma dev_zero (t) : (0 : SLaw).dev t = 0 := by simp [dev]
@[simp] lemma dev_dirac (x) (t) : (dirac x).dev t = |x - t| := by simp [dev]
@[simp] lemma dev_one (t) : (1 : SLaw).dev t = |t| := by simp [dev]
@[simp] lemma dev_add (t) : (a + b).dev t = a.dev t + b.dev t :=
  integral_add_measure (a.dev_int t) (b.dev_int t)
@[simp] lemma dev_smul (r : ℝ≥0) (t) : (r • a).dev t = r * a.dev t :=
  integral_smul_nnreal_measure _ _
lemma dev_scale {r : ℝ} (hr : 0 ≤ r) (t) : (a.scale r).dev t = r * a.dev t := by
  rw [scale, dev_smul, Real.coe_toNNReal _ hr]
lemma dev_normalize (t) : a.normalize.dev t = a.dev t / a.mass := by
  rw [normalize, dev_scale _ (inv_nonneg.mpr a.mass_nonneg), div_eq_inv_mul]

lemma μ_scale (r) : (a.scale r).μ = r.toNNReal • a.μ := rfl
lemma μ_normalize : a.normalize.μ = a.mass⁻¹.toNNReal • a.μ := rfl

section
variable {ι : Type*} (s : Finset ι) (f : ι → SLaw)
@[simp] lemma μ_sum : (∑ i ∈ s, f i).μ = ∑ i ∈ s, (f i).μ :=
  map_sum (⟨⟨fun u => u.μ, μ_zero⟩, μ_add⟩ : SLaw →+ _) _ _
@[simp] lemma mass_sum : (∑ i ∈ s, f i).mass = ∑ i ∈ s, (f i).mass :=
  map_sum (⟨⟨fun u => u.mass, mass_zero⟩, mass_add⟩ : SLaw →+ _) _ _
@[simp] lemma moment_sum : (∑ i ∈ s, f i).moment = ∑ i ∈ s, (f i).moment :=
  map_sum (⟨⟨fun u => u.moment, moment_zero⟩, moment_add⟩ : SLaw →+ _) _ _
@[simp] lemma call_sum (t) : (∑ i ∈ s, f i).call t = ∑ i ∈ s, (f i).call t :=
  map_sum (⟨⟨fun u => u.call t, call_zero t⟩, fun _ _ ↦ call_add _ _ _⟩ : SLaw →+ _) _ _
@[simp] lemma put_sum (t) : (∑ i ∈ s, f i).put t = ∑ i ∈ s, (f i).put t :=
  map_sum (⟨⟨fun u => u.put t, put_zero t⟩, fun _ _ ↦ put_add _ _ _⟩ : SLaw →+ _) _ _
@[simp] lemma dev_sum (t) : (∑ i ∈ s, f i).dev t = ∑ i ∈ s, (f i).dev t :=
  map_sum (⟨⟨fun u => u.dev t, dev_zero t⟩, fun _ _ ↦ dev_add _ _ _⟩ : SLaw →+ _) _ _
end

@[simp] lemma mass_eq_zero : a.mass = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ext ?_, by rintro rfl; simp⟩
  rwa [mass, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero] at h

lemma mass_pos : 0 < a.mass ↔ a ≠ 0 := by
  rw [a.mass_nonneg.lt_iff_ne, ne_comm, Ne, mass_eq_zero]

instance : Nontrivial SLaw := ⟨0, 1, by intro h; simpa using congrArg mass h⟩

lemma call_ext {a b : SLaw} (h : ∀ t, a.call t = b.call t) : a = b :=
  ext (Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strike.ext a.integrable b.integrable h)

instance : IsCancelAdd SLaw := by
  refine { add_left_cancel := ?_, add_right_cancel := ?_ }
  all_goals
    intros x y z h
    apply call_ext
    intro t
    simpa using congrArg (fun a => a.call t) h

@[simp] lemma add_eq_zero : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← mass_eq_zero, mass_add, add_eq_zero_iff_of_nonneg a.mass_nonneg b.mass_nonneg]
  simp

lemma scale_mass_normalize : a.normalize.scale a.mass = a := by
  by_cases h : a = 0
  · simp [h, scale]
  apply call_ext
  intro t
  rw [call_scale _ a.mass_nonneg, call_normalize,
    mul_div_cancel₀ _ (a.mass_pos.mpr h).ne']

@[simp] lemma normalize_zero : (0 : SLaw).normalize = 0 := by simp [normalize, scale]

section
variable (f : ℝ → ℝ) (hf : Integrable f a.μ)
@[simp] lemma μ_map : (a.map f hf).μ = a.μ.map f := rfl
@[simp] lemma mass_map : (a.map f hf).mass = a.mass := by
  rw [mass, μ_map, Measure.real, Measure.map_apply_of_aemeasurable hf.aemeasurable
    MeasurableSet.univ, preimage_univ]
  rfl
@[simp] lemma moment_map : (a.map f hf).moment = ∫ x, f x ∂a.μ :=
  integral_map hf.aemeasurable (by fun_prop)
@[simp] lemma call_map (t) : (a.map f hf).call t = ∫ x, max (f x - t) 0 ∂a.μ :=
  integral_map hf.aemeasurable (by fun_prop)
@[simp] lemma put_map (t) : (a.map f hf).put t = ∫ x, max (t - f x) 0 ∂a.μ :=
  integral_map hf.aemeasurable (by fun_prop)
@[simp] lemma dev_map (t) : (a.map f hf).dev t = ∫ x, |f x - t| ∂a.μ :=
  integral_map hf.aemeasurable (by fun_prop)
end

@[simp] lemma μ_reflect : a.reflect.μ = a.μ.map (- ·) := rfl
@[simp] lemma mass_reflect : a.reflect.mass = a.mass := mass_map ..
@[simp] lemma moment_reflect : a.reflect.moment = -a.moment := by
  rw [reflect, moment_map]; exact integral_neg _
@[simp] lemma call_reflect (t) : a.reflect.call t = a.put (-t) := by
  rw [reflect, call_map, put]; congr 1; funext; congr 1; ring
@[simp] lemma put_reflect (t) : a.reflect.put t = a.call (-t) := by
  rw [reflect, put_map, call]; congr 1; funext; congr 1; ring
@[simp] lemma dev_reflect (t) : a.reflect.dev t = a.dev (-t) := by
  rw [← call_add_put, call_reflect, put_reflect, add_comm, call_add_put]

lemma reflect_involutive : Function.Involutive reflect := by
  intro a; exact call_ext (by simp)
@[simp] lemma reflect_reflect : a.reflect.reflect = a := reflect_involutive a

lemma put_ext {a b : SLaw} (h : ∀ t, a.put t = b.put t) : a = b :=
  reflect_involutive.injective (call_ext (by simp [h]))

@[simp] lemma reflect_zero : reflect 0 = 0 := call_ext (by simp)
@[simp] lemma reflect_dirac (x) : (dirac x).reflect = dirac (-x) :=
  call_ext fun _ ↦ by rw [call_reflect, put_dirac, call_dirac]; congr 1; ring
@[simp] lemma reflect_one : reflect 1 = 1 := call_ext (by simp)
@[simp] lemma reflect_add : (a + b).reflect = a.reflect + b.reflect := call_ext (by simp)
@[simp] lemma reflect_smul (c : ℝ≥0) : (c • a).reflect = c • a.reflect := call_ext (by simp)

lemma upper_iff (t) : a.Upper t ↔ a.call t = 0 :=
  (Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strike.ae_le_iff a.integrable t).symm
lemma lower_iff (t) : a.Lower t ↔ a.put t = 0 := by
  rw [put, integral_eq_zero_iff_of_nonneg (f := fun x ↦ max (t - x) 0)
    (fun _ ↦ le_max_right ..) (a.put_int _)]
  exact eventually_congr (.of_forall fun _ ↦ (max_eq_right_iff.trans sub_nonpos).symm)

lemma upper_reflect_iff (t) : a.reflect.Upper t ↔ a.Lower (-t) := by
  rw [upper_iff, lower_iff, call_reflect]
lemma lower_reflect_iff (t) : a.reflect.Lower t ↔ a.Upper (-t) := by
  rw [upper_iff, lower_iff, put_reflect]

section
variable {a b}
lemma Upper.call (h : a.Upper t) : a.call t = 0 := (a.upper_iff _).mp h
lemma Lower.put (h : a.Lower t) : a.put t = 0 := (a.lower_iff _).mp h
lemma Upper.moment (h : a.Upper t) : a.moment ≤ a.mass * t := by
  rw [← sub_nonpos, ← a.parity, h.call]; exact sub_nonpos.mpr (a.put_nonneg _)
lemma Lower.moment (h : a.Lower t) : a.mass * t ≤ a.moment := by
  rw [← sub_nonneg, ← a.parity, h.put, sub_zero]; exact a.call_nonneg _

lemma Upper.mono (h : a.Upper s) (hst : s ≤ t) : a.Upper t :=
  Eventually.mono h (fun _ hx ↦ le_trans hx hst)
lemma Lower.mono (h : a.Lower s) (hts : t ≤ s) : a.Lower t :=
  Eventually.mono h (fun _ hx ↦ le_trans hts hx)

lemma Upper.lower (h : a.Upper t) (hm : a.moment = a.mass * t) : a.Lower t := by
  rw [lower_iff, put_eq, h.call, hm, sub_self, sub_self]
lemma Lower.upper (h : a.Lower t) (hm : a.moment = a.mass * t) : a.Upper t := by
  have := a.parity t
  rw [hm, sub_self, h.put, sub_zero] at this
  exact (a.upper_iff _).mpr this
end

lemma dev_eq_zero (t) : a.dev t = 0 ↔ a.Upper t ∧ a.Lower t := by
  rw [upper_iff, lower_iff, ← call_add_put, add_eq_zero_iff_of_nonneg (a.call_nonneg _) (a.put_nonneg _)]

lemma eq_dirac {a : SLaw} (hl : a.Lower t) (hu : a.Upper t) :
    a = (dirac t).scale a.mass := by
  apply call_ext
  intro s
  rw [call_scale _ a.mass_nonneg, call_dirac]
  rcases le_total t s with h|h
  · rw [(hu.mono h).call, max_eq_right (sub_nonpos.mpr h), mul_zero]
  have := a.parity s
  rw [(hl.mono h).put, sub_zero, le_antisymm hu.moment hl.moment] at this
  rw [max_eq_left (sub_nonneg.mpr h), this, mul_sub]

lemma dev_interval {a : SLaw} (hl : a.Lower s) (hu : a.Upper t) {x : ℝ}
    (hx : x ∈ Icc s t) : a.dev x ≤ a.mass * (t - s) := by
  rw [mass, ← smul_eq_mul, ← integral_const]
  apply integral_mono_ae (a.dev_int _) (integrable_const _)
  filter_upwards [hl, hu] with y hyl hyu
  exact abs_sub_le_iff.mpr ⟨sub_le_sub hyu hx.1, sub_le_sub hx.2 hyl⟩

@[simp] lemma upper_zero (t) : (0 : SLaw).Upper t := by simp [upper_iff]
@[simp] lemma lower_zero (t) : (0 : SLaw).Lower t := by simp [lower_iff]
@[simp] lemma upper_dirac_iff (s t) : (dirac s).Upper t ↔ s ≤ t := by simp [upper_iff]
@[simp] lemma lower_dirac_iff (s t) : (dirac s).Lower t ↔ t ≤ s := by simp [lower_iff]

@[simp] lemma upper_add_iff (t) : (a + b).Upper t ↔ a.Upper t ∧ b.Upper t := by
  simp only [upper_iff, call_add, add_eq_zero_iff_of_nonneg (a.call_nonneg _) (b.call_nonneg _)]
@[simp] lemma lower_add_iff (t) : (a + b).Lower t ↔ a.Lower t ∧ b.Lower t := by
  simp only [lower_iff, put_add, add_eq_zero_iff_of_nonneg (a.put_nonneg _) (b.put_nonneg _)]

@[simp] lemma μ_restrict (S) : (a.restrict S).μ = a.μ.restrict S := rfl
@[simp] lemma mass_restrict (S) : (a.restrict S).mass = a.μ.real S := by simp [mass]
lemma restrict_add_compl {S} (hS : MeasurableSet S) : a.restrict S + a.restrict Sᶜ = a :=
  ext (Measure.restrict_add_restrict_compl hS)
lemma lower_restrict_Ici (t) : (a.restrict (Ici t)).Lower t :=
  ae_restrict_mem measurableSet_Ici
lemma upper_restrict_Iic (t) : (a.restrict (Iic t)).Upper t :=
  ae_restrict_mem measurableSet_Iic

lemma call_secant (hst : s < t) :
    (a.call s - a.call t) / (t - s) ∈ Icc (a.μ.real (Ici t)) (a.μ.real (Ioi s)) :=
  Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strike.secant a.integrable hst

lemma call_spread (hst : s ≤ t) :
    a.call s - a.call t ∈
      Icc (a.μ.real (Ici t) * (t - s)) (a.μ.real (Ioi s) * (t - s)) := by
  change Conjectures.Bsd.SeedC03.HeckeWeil.AR.strike a.μ s - Conjectures.Bsd.SeedC03.HeckeWeil.AR.strike a.μ t ∈ _
  rw [Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strike.strike_sub a.integrable]
  exact Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strike.spread_bounds hst

lemma call_secant_left (t) :
    Tendsto (fun s ↦ (a.call s - a.call t) / (t - s)) (𝓝[<] t) (𝓝 (a.μ.real (Ici t))) :=
  Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strike.slope_left a.integrable t

lemma call_lip (s t) : |a.call s - a.call t| ≤ a.mass * |s - t| := by
  wlog h : s ≤ t
  · rw [abs_sub_comm, abs_sub_comm s]; exact this a _ _ (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (a.call_antitone h)), abs_sub_comm s,
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact (a.call_spread h).2.trans
    (mul_le_mul_of_nonneg_right (a.measureReal_le_mass _) (sub_nonneg.mpr h))

lemma put_lip (s t) : |a.put s - a.put t| ≤ a.mass * |s - t| := by
  simpa only [call_reflect, neg_neg, mass_reflect, neg_sub_neg, abs_sub_comm t]
    using a.reflect.call_lip (-s) (-t)

lemma dev_lip (s t) : |a.dev s - a.dev t| ≤ a.mass * |s - t| := by
  wlog h : s ≤ t
  · rw [abs_sub_comm, abs_sub_comm s]; exact this a _ _ (le_of_not_ge h)
  rw [← a.call_add_put, ← a.call_add_put, abs_le]
  have := (abs_le.mp (a.call_lip s t)).2
  have := (abs_le.mp (a.put_lip s t)).1
  constructor
  · linarith [a.call_antitone h]
  · linarith [a.put_monotone h]

lemma dev_le (s t) : a.dev s ≤ a.dev t + a.mass * |s - t| :=
  sub_le_iff_le_add'.mp (abs_le.mp (a.dev_lip s t)).2

lemma call_lipschitz : LipschitzWith ⟨a.mass, a.mass_nonneg⟩ a.call :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by rw [Real.dist_eq, Real.dist_eq]; exact a.call_lip s t
lemma put_lipschitz : LipschitzWith ⟨a.mass, a.mass_nonneg⟩ a.put :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by rw [Real.dist_eq, Real.dist_eq]; exact a.put_lip s t
lemma dev_lipschitz : LipschitzWith ⟨a.mass, a.mass_nonneg⟩ a.dev :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by rw [Real.dist_eq, Real.dist_eq]; exact a.dev_lip s t

lemma call_continuous : Continuous a.call := a.call_lipschitz.continuous
lemma put_continuous : Continuous a.put := a.put_lipschitz.continuous
lemma dev_continuous : Continuous a.dev := a.dev_lipschitz.continuous

lemma call_convex : ConvexOn ℝ univ a.call := by
  apply convexOn_of_slope_mono_adjacent convex_univ
  intro x y z _ _ hxy hyz
  rw [← neg_le_neg_iff, ← neg_div, ← neg_div, neg_sub, neg_sub]
  exact (a.call_secant hyz).2.trans
    ((measureReal_mono Ioi_subset_Ici_self).trans (a.call_secant hxy).1)

lemma put_convex : ConvexOn ℝ univ a.put := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ x y hx hy h
  simpa only [smul_neg, ← neg_add, call_reflect, neg_neg] using
    a.reflect.call_convex.2 (mem_univ (-s)) (mem_univ (-t)) hx hy h

lemma dev_convex : ConvexOn ℝ univ a.dev := by
  rw [← funext (a.call_add_put)]
  exact a.call_convex.add a.put_convex

lemma call_tail : Tendsto a.call atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := a.μ)]
  unfold call
  apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ max (x - 0) 0)
    (.of_forall fun t ↦ (a.call_int _).1) _ (a.call_int 0)
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop x] with t ht
    exact (max_eq_right (sub_nonpos.mpr ht)).symm
  · filter_upwards [eventually_ge_atTop 0] with t ht
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right ..)]
    exact max_le_max (sub_le_sub_left ht _) le_rfl

lemma put_neg_tail : Tendsto (fun t ↦ a.put (-t)) atTop (𝓝 0) := by
  simpa only [funext a.call_reflect] using a.reflect.call_tail

lemma put_tail : Tendsto a.put atBot (𝓝 0) := by
  simpa [Function.comp_def] using a.put_neg_tail.comp tendsto_neg_atBot_atTop

lemma exists_law {C P : ℝ → ℝ} {m M : ℝ} (hm : 0 ≤ m)
    (hc0 : ∀ t, 0 ≤ C t) (hp0 : ∀ t, 0 ≤ P t)
    (hc : Antitone C) (hp : Monotone P)
    (hpar : ∀ t, C t - P t = M - m * t)
    (hconv : ConvexOn ℝ univ C)
    (hcp : Tendsto C atTop (𝓝 0))
    (hpn : Tendsto P atBot (𝓝 0)) :
    ∃ a : SLaw, a.call = C ∧ a.put = P ∧ a.mass = m ∧ a.moment = M := by
  have h : Conjectures.Bsd.SeedC03.HeckeWeil.AR.PricePair C (fun t ↦ P (-t)) m M := {
    rate := hm
    call_nonneg := hc0
    put_nonneg := fun _ ↦ hp0 _
    anti_call := hc
    anti_put := fun _ _ h ↦ hp (neg_le_neg h)
    parity := by simpa
    cont := by
      apply LipschitzWith.continuous (K := ⟨m, hm⟩)
      refine LipschitzWith.of_dist_le_mul ?_
      intro s t
      rw [Real.dist_eq, Real.dist_eq]
      change |C s - C t| ≤ m * |s - t|
      rcases le_total s t with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr (hc h)),
          abs_of_nonpos (sub_nonpos.mpr h)]
        linarith [hp h, hpar s, hpar t]
      · rw [abs_of_nonpos (sub_nonpos.mpr (hc h)),
          abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [hp h, hpar s, hpar t]
    convex := hconv
    call_tail := hcp
    put_tail := hpn.comp tendsto_neg_atTop_atBot
  }
  let a : SLaw := ⟨_, h.int⟩
  have e : a.call = C := funext h.call
  have r : a.mass = m := h.mass
  have d : a.moment = M := h.mean
  refine ⟨a, e, ?_, r, d⟩
  funext t; rw [a.put_eq, r, d, e, ← hpar]; ring

end Conjectures.Bsd.SeedC03.SLaw

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv --- -/
namespace Conjectures.Bsd.SeedC03.SLaw
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable (a b : SLaw) {s t : ℝ}

@[simp] lemma mass_mul : (a * b).mass = a.mass * b.mass := by
  rw [mass, μ_mul, Measure.conv, Measure.real, Measure.map_apply (by fun_prop)
    MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

@[simp] lemma dirac_mul (s t) : dirac s * dirac t = dirac (s + t) :=
  ext (Measure.dirac_conv_dirac ..)
@[simp] lemma dirac_zero : dirac 0 = 1 := rfl

lemma prod_int {f : ℝ → ℝ} (hf : Integrable f (a * b).μ) :
    Integrable (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) (a.μ.prod b.μ) :=
  (integrable_map_measure (f := fun p : ℝ × ℝ ↦ p.1 + p.2) hf.1
    (by fun_prop)).mp hf

lemma integral_mul {f : ℝ → ℝ} (hf : Integrable f (a * b).μ) :
    ∫ z, f z ∂(a * b).μ = ∫ p : ℝ × ℝ, f (p.1 + p.2) ∂a.μ.prod b.μ :=
  integral_map (by fun_prop) hf.1

@[simp] lemma moment_mul :
    (a * b).moment = a.moment * b.mass + a.mass * b.moment := by
  rw [moment, integral_mul a b (a * b).integrable, integral_add
    (a.integrable.comp_fst _) (b.integrable.comp_snd _),
    integral_fun_fst (fun x ↦ x), integral_fun_snd (fun x ↦ x),
    mul_comm a.moment]
  rfl

@[simp] lemma reflect_mul : (a * b).reflect = a.reflect * b.reflect :=
  ext (Measure.map_conv_addMonoidHom (-AddMonoidHom.id ℝ) measurable_neg)

lemma integral_mul_iter {f : ℝ → ℝ} (hf : Integrable f (a * b).μ) :
    ∫ z, f z ∂(a * b).μ = ∫ x, ∫ y, f (x + y) ∂b.μ ∂a.μ := by
  rw [a.integral_mul b hf]
  exact integral_prod _ (a.prod_int b hf)

lemma call_mul (t) : (a * b).call t = ∫ x, b.call (t - x) ∂a.μ := by
  rw [call, a.integral_mul_iter b ((a * b).call_int t)]
  simp only [call, show ∀ x y, x + y - t = y - (t - x) by intros; ring]

lemma call_mul_int (t) : Integrable (fun x ↦ b.call (t - x)) a.μ := by
  simpa only [call, show ∀ x y, x + y - t = y - (t - x) by intros; ring]
    using (a.prod_int b ((a * b).call_int t)).integral_prod_left

lemma put_mul (t) : (a * b).put t = ∫ x, b.put (t - x) ∂a.μ := by
  rw [put, a.integral_mul_iter b ((a * b).put_int t)]
  simp only [put, ← sub_sub]

lemma put_mul_int (t) : Integrable (fun x ↦ b.put (t - x)) a.μ := by
  simpa only [put, ← sub_sub] using (a.prod_int b ((a * b).put_int t)).integral_prod_left

lemma dev_mul (t) : (a * b).dev t = ∫ x, b.dev (t - x) ∂a.μ := by
  rw [dev, a.integral_mul_iter b ((a * b).dev_int t)]
  simp only [dev, show ∀ x y, x + y - t = y - (t - x) by intros; ring]

lemma dev_mul_int (t) : Integrable (fun x ↦ b.dev (t - x)) a.μ := by
  simpa only [dev, show ∀ x y, x + y - t = y - (t - x) by intros; ring]
    using (a.prod_int b ((a * b).dev_int t)).integral_prod_left

lemma call_mul_le (s t) :
    (a * b).call (s + t) ≤ a.call s * b.mass + a.mass * b.call t := by
  rw [call, integral_mul _ _ ((a * b).call_int _), call, call,
    mul_comm _ b.mass, mass, mass, ← smul_eq_mul, ← smul_eq_mul,
    ← integral_fun_fst, ← integral_fun_snd, ← integral_add
      ((a.call_int s).comp_fst _) ((b.call_int t).comp_snd _)]
  refine integral_mono (a.prod_int b ((a * b).call_int _)) ?_ ?_
  · exact ((a.call_int s).comp_fst _).add ((b.call_int t).comp_snd _)
  · intro p; grind

lemma put_mul_le (s t) :
    (a * b).put (s + t) ≤ a.put s * b.mass + a.mass * b.put t := by
  simpa only [← reflect_mul, call_reflect, ← neg_add, neg_neg, mass_reflect]
    using a.reflect.call_mul_le b.reflect (-s) (-t)

lemma dev_mul_le (s t) :
    (a * b).dev (s + t) ≤ a.dev s * b.mass + a.mass * b.dev t := by
  simp only [← call_add_put]
  exact (add_le_add (a.call_mul_le b s t) (a.put_mul_le b s t)).trans_eq (by ring)

lemma le_call_mul (s) (ht : b.mass * t ≤ b.moment) :
    a.call s * b.mass ≤ (a * b).call (s + t) := by
  rw [call_mul, call, ← integral_mul_const]
  refine integral_mono ((a.call_int _).mul_const _) (a.call_mul_int ..) ?_
  intro x
  dsimp only
  rw [max_mul_of_nonneg _ _ b.mass_nonneg, zero_mul]
  refine max_le ?_ (b.call_nonneg _)
  linarith [b.moment_sub_le_call (s + t - x)]

lemma le_put_mul (s) (ht : b.moment ≤ b.mass * t) :
    a.put s * b.mass ≤ (a * b).put (s + t) := by
  have h : b.reflect.mass * -t ≤ b.reflect.moment := by simpa
  simpa only [← reflect_mul, call_reflect, ← neg_add, neg_neg, mass_reflect]
    using a.reflect.le_call_mul b.reflect (-s) h

lemma le_dev_mul (s) (ht : b.moment = b.mass * t) :
    a.dev s * b.mass ≤ (a * b).dev (s + t) := by
  rw [← call_add_put, add_mul, ← call_add_put]
  exact add_le_add (a.le_call_mul b s ht.ge) (a.le_put_mul b s ht.le)

lemma call_mul_ge (s t) :
    a.call s * b.mass - a.mass * b.put t ≤ (a * b).call (s + t) := by
  rw [call_mul, call, ← integral_mul_const, show a.mass * b.put t = a.μ.real univ • b.put t by rfl,
    ← integral_const, ← integral_sub ((a.call_int _).mul_const _) (integrable_const _)]
  apply integral_mono (((a.call_int _).mul_const _).sub (integrable_const _))
    (a.call_mul_int ..)
  intro x
  change max (x - s) 0 * b.mass - b.put t ≤ _
  rw [sub_le_iff_le_add, max_mul_of_nonneg _ _ b.mass_nonneg, zero_mul]
  refine max_le ?_ (add_nonneg (b.call_nonneg _) (b.put_nonneg _))
  linarith [b.parity t, b.call_nonneg t, b.moment_sub_le_call (s + t - x)]

lemma Upper.mul {a b : SLaw} (ha : a.Upper s) (hb : b.Upper t) : (a * b).Upper (s + t) := by
  rw [upper_iff]
  exact le_antisymm ((a.call_mul_le b s t).trans_eq (by simp [ha.call, hb.call]))
    ((a * b).call_nonneg _)
lemma Lower.mul {a b : SLaw} (ha : a.Lower s) (hb : b.Lower t) : (a * b).Lower (s + t) := by
  rw [lower_iff]
  exact le_antisymm ((a.put_mul_le b s t).trans_eq (by simp [ha.put, hb.put]))
    ((a * b).put_nonneg _)

lemma CallLE.mul_left {a b : SLaw} (h : a.CallLE b) (c : SLaw) : (c * a).CallLE (c * b) := by
  intro t; rw [call_mul, call_mul]
  exact integral_mono (c.call_mul_int ..) (c.call_mul_int ..) (fun _ ↦ h _)

namespace CallLE
variable {a b : SLaw} {c d : SLaw}

lemma rfl : a.CallLE a := fun _ ↦ le_rfl
lemma trans (h : a.CallLE b) (h' : b.CallLE c) : a.CallLE c :=
  fun _ ↦ le_trans (h _) (h' _)
lemma antisymm (h : a.CallLE b) (h' : b.CallLE a) : a = b :=
  call_ext fun _ ↦ le_antisymm (h _) (h' _)

lemma add (h : a.CallLE b) (k : c.CallLE d) : (a + c).CallLE (b + d) := by
  intro t; rw [call_add, call_add]; exact add_le_add (h _) (k _)

lemma smul (h : a.CallLE b) (r : ℝ≥0) : (r • a).CallLE (r • b) := by
  intro t; rw [call_smul, call_smul]
  exact mul_le_mul_of_nonneg_left (h _) r.coe_nonneg

lemma mul_right (h : a.CallLE b) (c : SLaw) : (a * c).CallLE (b * c) := by
  rw [mul_comm a, mul_comm b]; exact h.mul_left _

lemma mul (h : a.CallLE b) (k : c.CallLE d) : (a * c).CallLE (b * d) :=
  (h.mul_right _).trans (k.mul_left _)

end CallLE

lemma PutLE.mul_left {a b : SLaw} (h : a.PutLE b) (c : SLaw) : (c * a).PutLE (c * b) := by
  intro t; rw [put_mul, put_mul]
  exact integral_mono (c.put_mul_int ..) (c.put_mul_int ..) (fun _ ↦ h _)

namespace PutLE
variable {a b : SLaw} {c d : SLaw}

lemma rfl : a.PutLE a := fun _ ↦ le_rfl
lemma trans (h : a.PutLE b) (h' : b.PutLE c) : a.PutLE c :=
  fun _ ↦ le_trans (h _) (h' _)
lemma antisymm (h : a.PutLE b) (h' : b.PutLE a) : a = b :=
  put_ext fun _ ↦ le_antisymm (h _) (h' _)

lemma add (h : a.PutLE b) (k : c.PutLE d) : (a + c).PutLE (b + d) := by
  intro t; rw [put_add, put_add]; exact add_le_add (h _) (k _)

lemma smul (h : a.PutLE b) (r : ℝ≥0) : (r • a).PutLE (r • b) := by
  intro t; rw [put_smul, put_smul]
  exact mul_le_mul_of_nonneg_left (h _) r.coe_nonneg

lemma mul_right (h : a.PutLE b) (c : SLaw) : (a * c).PutLE (b * c) := by
  rw [mul_comm a, mul_comm b]; exact h.mul_left _

lemma mul (h : a.PutLE b) (k : c.PutLE d) : (a * c).PutLE (b * d) :=
  (h.mul_right _).trans (k.mul_left _)

end PutLE

section
variable {a b}

lemma CallLE.reflect (h : a.CallLE b) : a.reflect.PutLE b.reflect := by
  intro t; simpa only [put_reflect] using h (-t)
lemma PutLE.reflect (h : a.PutLE b) : a.reflect.CallLE b.reflect := by
  intro t; simpa only [call_reflect] using h (-t)

lemma callLE_iff_putLE (hm : a.mass = b.mass) (hM : a.moment = b.moment) :
    a.CallLE b ↔ a.PutLE b := by
  unfold CallLE PutLE
  simp only [put_eq, hm, hM, sub_le_sub_iff_right]

lemma CallLE.mass (h : a.CallLE b) : a.mass ≤ b.mass := by
  by_contra! hlt
  obtain ⟨t, ht, ht'⟩ := (eventually_gt_atTop
    ((b.moment - a.moment + b.put 0) / (a.mass - b.mass)) |>.and (eventually_ge_atTop 0)).exists
  have hmul := (div_lt_iff₀ (sub_pos.mpr hlt)).mp ht
  linarith [a.moment_sub_le_call (-t), h (-t), b.parity (-t),
    b.put_monotone (neg_nonpos.mpr ht')]

lemma CallLE.moment (h : a.CallLE b) (hm : a.mass = b.mass) : a.moment ≤ b.moment := by
  rw [← add_zero b.moment]
  apply ge_of_tendsto (tendsto_const_nhds.add b.put_tail)
  filter_upwards with t
  have := a.moment_sub_le_call t
  rw [hm] at this
  linarith [h t, b.parity t]

lemma PutLE.mass (h : a.PutLE b) : a.mass ≤ b.mass := by
  simpa using h.reflect.mass
lemma PutLE.moment (h : a.PutLE b) (hm : a.mass = b.mass) : b.moment ≤ a.moment := by
  simpa using h.reflect.moment (by simpa)

lemma CallLE.upper (h : a.CallLE b) (hb : b.Upper t) : a.Upper t :=
  (a.upper_iff _).mpr (le_antisymm ((h t).trans_eq hb.call) (a.call_nonneg t))
lemma PutLE.lower (h : a.PutLE b) (hb : b.Lower t) : a.Lower t :=
  (a.lower_iff _).mpr (le_antisymm ((h t).trans_eq hb.put) (a.put_nonneg t))

end

@[simp] lemma mass_shift (s) : (a.shift s).mass = a.mass := by simp [shift]
@[simp] lemma moment_shift (s) : (a.shift s).moment = a.moment + a.mass * s := by simp [shift]
@[simp] lemma call_shift (s t) : (a.shift s).call t = a.call (t - s) := by
  rw [shift, mul_comm, call_mul, μ_dirac, integral_dirac]
@[simp] lemma put_shift (s t) : (a.shift s).put t = a.put (t - s) := by
  rw [shift, mul_comm, put_mul, μ_dirac, integral_dirac]
@[simp] lemma dev_shift (s t) : (a.shift s).dev t = a.dev (t - s) := by
  rw [← call_add_put, call_shift, put_shift, call_add_put]
@[simp] lemma shift_zero : a.shift 0 = a := by simp [shift]
@[simp] lemma shift_shift (s t) : (a.shift s).shift t = a.shift (s + t) := by
  simp [shift, mul_assoc]
lemma shift_mul_shift (s t) : a.shift s * b.shift t = (a * b).shift (s+t) := by
  unfold shift; rw [mul_mul_mul_comm, dirac_mul]

@[simp] lemma μ_shift (t) : (a.shift t).μ = a.μ.map (· + t) := Measure.conv_dirac ..

instance : NoZeroDivisors SLaw where
  eq_zero_or_eq_zero_of_mul_eq_zero h := by simpa using congrArg mass h

lemma scale_mul_scale {s t : ℝ} (h : 0 ≤ s) :
    a.scale s * b.scale t = (a * b).scale (s * t) := by
  unfold scale; rw [Real.toNNReal_mul h, mul_smul, smul_mul_assoc,
    mul_comm a, smul_mul_assoc, mul_comm b]

lemma normalize_mul : (a * b).normalize = a.normalize * b.normalize := by
  unfold normalize
  rw [mass_mul, mul_inv, scale_mul_scale a b (inv_nonneg.mpr a.mass_nonneg)]

@[simp] lemma μ_dilate (c) : (a.dilate c).μ = a.μ.map (c * ·) := rfl
@[simp] lemma mass_dilate (c) : (a.dilate c).mass = a.mass := mass_map ..
@[simp] lemma moment_dilate (c) : (a.dilate c).moment = c * a.moment := by
  rw [dilate, moment_map]; exact integral_const_mul ..

lemma call_dilate {c : ℝ} (hc : 0 ≤ c) (t) :
    (a.dilate c).call (c * t) = c * a.call t := by
  rw [dilate, call_map, call, ← integral_const_mul]
  congr 1; funext x; rw [mul_max_of_nonneg _ _ hc, mul_zero, mul_sub]
lemma put_dilate {c : ℝ} (hc : 0 ≤ c) (t) :
    (a.dilate c).put (c * t) = c * a.put t := by
  rw [dilate, put_map, put, ← integral_const_mul]
  congr 1; funext x; rw [mul_max_of_nonneg _ _ hc, mul_zero, mul_sub]

lemma dev_dilate (c t) : (a.dilate c).dev (c * t) = |c| * a.dev t := by
  rw [dilate, dev_map, dev, ← integral_const_mul]
  congr 1; funext x; rw [← mul_sub, abs_mul]

@[simp] lemma dilate_mul (c) : (a * b).dilate c = a.dilate c * b.dilate c :=
  ext (Measure.map_conv_addMonoidHom (c • AddMonoidHom.id ℝ)
    (show Measurable (c * ·) by fun_prop))

lemma dilate_neg (c) : a.dilate (-c) = (a.dilate c).reflect := by
  apply ext
  rw [μ_dilate, μ_reflect, μ_dilate, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

@[simp] lemma dilate_dilate (c d) : (a.dilate c).dilate d = a.dilate (d * c) := by
  apply ext
  rw [μ_dilate, μ_dilate, μ_dilate, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, mul_assoc]

@[simp] lemma dilate_one : a.dilate 1 = a := by
  apply ext
  simp

lemma callLE_dirac (t) (h : a.mass * t ≤ a.moment) : ((dirac t).scale a.mass).CallLE a := by
  intro s
  rw [call_scale _ a.mass_nonneg, call_dirac, mul_max_of_nonneg _ _ a.mass_nonneg, mul_zero]
  exact max_le (by rw [mul_sub]; exact le_trans (sub_le_sub_right h _) (a.moment_sub_le_call s))
    (a.call_nonneg s)

lemma CallLE.cancel {a b c : SLaw} (h : a.CallLE b) (hc : c ≠ 0) (hm : c * a = c * b) : a = b := by
  have hae : ∀ᵐ x ∂c.μ, ∀ q : ℚ, b.call (q - x) - a.call (q - x) = 0 := by
    rw [ae_all_iff]
    intro q
    apply (integral_eq_zero_iff_of_nonneg _
      ((c.call_mul_int b q).sub (c.call_mul_int a q))).mp
    · rw [integral_sub' (c.call_mul_int ..) (c.call_mul_int ..),
        ← call_mul, ← call_mul, hm, sub_self]
    · intro x; exact sub_nonneg.mpr (h _)
  have : (ae c.μ).NeBot := ae_neBot.mpr fun H ↦ hc (ext H)
  obtain ⟨x, hx⟩ := hae.exists
  have heq : (fun t ↦ a.call (t - x)) = (fun t ↦ b.call (t - x)) :=
    Rat.denseRange_cast.equalizer (a.call_continuous.comp (continuous_id'.sub (continuous_const (y := x))))
      (b.call_continuous.comp (continuous_id'.sub (continuous_const (y := x))))
      (funext fun q ↦ (sub_eq_zero.mp (hx q)).symm)
  apply call_ext
  intro t; simpa using congrFun heq (t + x)

lemma eq_one_of_mul (ha : a ≠ 0) (h : a * b = a) : b = 1 := by
  have ha' := a.mass_pos.mpr ha
  have hb : b.mass = 1 := mul_left_cancel₀ ha'.ne' (by rw [← mass_mul, h, mul_one])
  have hm : b.moment = 0 := by
    have H := congrArg moment h
    rw [moment_mul, hb, mul_one, add_eq_left] at H
    exact (mul_eq_zero.mp H).resolve_left ha'.ne'
  have hc := b.callLE_dirac 0 (by simp [hm])
  rw [hb, scale, Real.toNNReal_one, one_smul, dirac_zero] at hc
  exact (hc.cancel ha (by rw [h, mul_one])).symm

end Conjectures.Bsd.SeedC03.SLaw

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Set Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology NNReal

 
class LenZero (L : Type*) [Len L] [Bot L] : Prop where
  len_bot : len (⊥ : L) = 0

instance {L : Type*} [RankLat L] : LenZero L := ⟨len_bot⟩
instance {C : Sheet} [C.Length] : LenZero C.Cut := ⟨Sheet.Cut.len_bot⟩

lemma LenZero.nonneg {L : Type*} [ValLat L] [OrderBot L] [LenZero L] (x : L) :
    0 ≤ len x := by rw [← LenZero.len_bot (L := L)]; exact len_mono bot_le

namespace Deg

variable {L : Type*} {D : Deg L ℝ}

 
structure Feasible [LE L] (D : Deg L ℝ) : Prop where
  nonempty : ∃ x, D.Reg x
  bdd : ∃ C : ℝ, ∀ ⦃x⦄, D.Reg x → D.deg x ≤ C
  host : ∃ x, ∀ ⦃y⦄, D.Reg y → y ≤ x := by exact ⟨⊤, fun _ _ ↦ le_top⟩

lemma Good.feasible [Lattice L] [OrderBot L] [TopologicalSpace L] (h : D.Good) :
    D.Feasible :=
  ⟨⟨⊥, h.bot⟩, h.bdd, h.host⟩

section
variable [ValLat L] [OrderBot L] [LenZero L]
variable {x u : L} {s t c : ℝ}

namespace Feasible

variable (h : D.Feasible)
include h

lemma score_bdd (t : ℝ) : ∃ c : ℝ, ∀ ⦃x⦄, D.Reg x → D.score t x ≤ c := by
  obtain ⟨u, hu⟩ := h.host
  obtain ⟨c, hc⟩ := h.bdd
  refine ⟨c + |t| * len u, fun x hx => ?_⟩
  rw [score, sub_eq_add_neg, ← neg_mul]
  exact add_le_add (hc hx)
    (mul_le_mul (neg_le_abs t) (len_mono (hu hx)) (LenZero.nonneg _) (abs_nonneg _))

lemma score_le_H (t : ℝ) (hx : D.Reg x) : D.score t x ≤ D.H t := by
  obtain ⟨c, hc⟩ := h.score_bdd t
  refine le_csSup ⟨c, ?_⟩ (mem_image_of_mem _ hx)
  rintro _ ⟨y, hy, rfl⟩
  exact hc hy

lemma H_le_iff : D.H t ≤ c ↔ ∀ x, D.Reg x → D.score t x ≤ c := by
  refine ⟨fun k x hx => (h.score_le_H t hx).trans k, fun k => ?_⟩
  refine csSup_le (Nonempty.image _ h.nonempty) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact k x hx

lemma lt_H_iff : c < D.H t ↔ ∃ x, D.Reg x ∧ c < D.score t x := by
  simp [← not_le, h.H_le_iff]

lemma antitone_H : Antitone D.H := by
  intro s t hst
  rw [h.H_le_iff]
  intro x hx
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hst (LenZero.nonneg x)) _).trans
    (h.score_le_H s hx)

lemma lipschitz_H' {k : ℝ≥0} (hk : ∀ x, D.Reg x → len x ≤ k) :
    LipschitzWith k D.H := by
  have aux (s t : ℝ) : D.H s ≤ D.H t + k * |t - s| := by
    rw [h.H_le_iff]
    intro x hx
    calc
      _ = D.score t x + len x * (t - s) := by unfold score; ring
      _ ≤ _ := add_le_add (h.score_le_H t hx)
        (mul_le_mul_of_nonneg_left (le_abs_self _) (LenZero.nonneg x) |>.trans
          (mul_le_mul_of_nonneg_right (hk x hx) (abs_nonneg _)))
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
  exact ⟨by rw [abs_sub_comm]; linarith [aux s t], by linarith [aux t s]⟩

lemma lipschitz_H (hu : ∀ x, D.Reg x → x ≤ u) :
    LipschitzWith (len u).toNNReal D.H :=
  h.lipschitz_H' fun x hx => (len_mono (hu x hx)).trans (Real.le_coe_toNNReal _)

lemma continuous_H : Continuous D.H :=
  let ⟨_, hu⟩ := h.host
  (h.lipschitz_H fun _ hx => hu hx).continuous

lemma convexOn_H : ConvexOn ℝ univ D.H := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb hab
  simp only [smul_eq_mul]
  rw [h.H_le_iff]
  intro x hx
  calc
    _ = a * D.score s x + b * D.score t x := by
      unfold score
      linear_combination -D.deg x * hab
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (h.score_le_H _ hx) ha)
      (mul_le_mul_of_nonneg_left (h.score_le_H _ hx) hb)

lemma opt_iff :
    D.Opt t x ↔ D.Reg x ∧ ∀ y, D.Reg y → D.score t y ≤ D.score t x := by
  rw [Opt, ← h.H_le_iff]
  exact and_congr_right fun hx => (h.score_le_H t hx).ge_iff_eq.symm

end Feasible

namespace Good
variable [TopologicalSpace L] (h : D.Good)
include h

lemma score_le_H (t : ℝ) (hx : D.Reg x) : D.score t x ≤ D.H t := h.feasible.score_le_H t hx
lemma H_le_iff : D.H t ≤ c ↔ ∀ x, D.Reg x → D.score t x ≤ c := h.feasible.H_le_iff
lemma lt_H_iff : c < D.H t ↔ ∃ x, D.Reg x ∧ c < D.score t x := h.feasible.lt_H_iff
lemma antitone_H : Antitone D.H := h.feasible.antitone_H
lemma continuous_H : Continuous D.H := h.feasible.continuous_H
lemma convexOn_H : ConvexOn ℝ univ D.H := h.feasible.convexOn_H
lemma opt_iff : D.Opt t x ↔ D.Reg x ∧ ∀ y, D.Reg y → D.score t y ≤ D.score t x :=
  h.feasible.opt_iff

lemma H_nonneg (t : ℝ) : 0 ≤ D.H t := by
  simpa [score, h.deg_bot, LenZero.len_bot] using h.score_le_H t h.bot

end Good

lemma FullOn.lipschitz_H [TopologicalSpace L] (h : D.FullOn u) :
    LipschitzWith (len u).toNNReal D.H :=
  h.feasible.lipschitz_H fun _ => h.le

variable {y : L}

omit [LenZero L] in
lemma Law.sort (h : D.Law) (hx : D.Reg x) (hy : D.Reg y) (s t : ℝ) :
    D.score s x + D.score t y + (t-s) * gap y x ≤
      D.score s (x ⊔ y) + D.score t (x ⊓ y) := by
  rw [gap, inf_comm y x]
  unfold score
  linear_combination h.supermod hx hy + s * len_val x y

omit [LenZero L] in
lemma Law.score_supermod (h : D.Law) (hx : D.Reg x) (hy : D.Reg y) (t : ℝ) :
    D.score t x + D.score t y ≤ D.score t (x ⊔ y) + D.score t (x ⊓ y) := by
  simpa only [sub_self, zero_mul, add_zero] using h.sort hx hy t t

namespace Good
variable [TopologicalSpace L] (h : D.Good)
include h

lemma gap_le (hx : D.Reg x) (hy : D.Reg y) (s t : ℝ) :
    (t-s) * gap y x ≤ (D.H s - D.score s x) + (D.H t - D.score t y) := by
  linarith [h.sort hx hy s t, h.score_le_H s (h.sup hx hy), h.score_le_H t (h.inf hx hy)]

lemma opt_sup (hx : D.Opt t x) (hy : D.Opt t y) : D.Opt t (x ⊔ y) := by
  refine ⟨h.sup hx.1 hy.1, (h.score_le_H t (h.sup hx.1 hy.1)).antisymm ?_⟩
  linarith [hx.2, hy.2, h.score_supermod hx.1 hy.1 t, h.score_le_H t (h.inf hx.1 hy.1)]

lemma opt_inf (hx : D.Opt t x) (hy : D.Opt t y) : D.Opt t (x ⊓ y) := by
  refine ⟨h.inf hx.1 hy.1, (h.score_le_H t (h.inf hx.1 hy.1)).antisymm ?_⟩
  linarith [hx.2, hy.2, h.score_supermod hx.1 hy.1 t, h.score_le_H t (h.sup hx.1 hy.1)]

lemma opt_le [Strict L] (hx : D.Opt s x) (hy : D.Opt t y) (hst : s < t) : y ≤ x := by
  by_contra hn
  have := mul_pos (sub_pos.mpr hst) ((gap_nonneg y x).lt_of_ne (Ne.symm (mt gap_eq_zero.mp hn)))
  linarith [hx.2, hy.2, h.gap_le hx.1 hy.1 s t]

lemma tangent_H (hx : D.Opt s x) (t : ℝ) :
    D.H s + (s-t) * len x ≤ D.H t := by
  rw [← hx.2]
  convert h.score_le_H t hx.1 using 1
  unfold score
  ring

 
lemma score_le (hx : D.Opt t x) (hy : D.Reg y) :
    D.score t y ≤ D.score t x :=
  hx.2.symm ▸ h.score_le_H t hy

variable [ContinuousLen L]

lemma isClosed_opt : IsClosed {p : ℝ × L | D.Opt p.1 p.2} := by
  have ch := h.continuous_H
  have cf : Continuous (fun p : ℝ × L => (p.2, D.H p.1 + p.1 * len p.2)) := continuous_snd.prodMk ((ch.comp continuous_fst).add (continuous_fst.mul (continuous_len.comp continuous_snd)))
  convert h.closed.preimage cf using 1
  ext p
  change _ ∧ _ ↔ _ ∧ _
  exact and_congr_right fun hx => (h.score_le_H p.1 hx).ge_iff_eq.symm.trans le_sub_iff_add_le

open Filter in
omit [LenZero L] in
lemma usc_score {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → L} {z v : ι → ℝ}
    (tp : Tendsto p l (𝓝 x)) (tz : Tendsto z l (𝓝 t)) (tv : Tendsto v l (𝓝 c))
    (hp : ∀ᶠ i in l, D.Reg (p i) ∧ v i ≤ D.score (z i) (p i)) :
    D.Reg x ∧ c ≤ D.score t x := by
  rw [score, le_sub_iff_add_le]
  exact h.closed.mem_of_tendsto (tp.prodMk_nhds (tv.add (tz.mul tp.len)))
    (hp.mono fun _ ⟨a,b⟩ => ⟨a, le_sub_iff_add_le.mp b⟩)

open Filter in
lemma opt_limit {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → L} {z : ι → ℝ}
    (tp : Tendsto p l (𝓝 x)) (tz : Tendsto z l (𝓝 t))
    (reg : ∀ᶠ i in l, D.Reg (p i))
    (top : Tendsto (fun i => D.score (z i) (p i)) l (𝓝 (D.H t))) :
    D.Opt t x := by
  obtain ⟨a,b⟩ := h.usc_score tp tz top (reg.mono fun _ r => ⟨r, le_rfl⟩)
  exact ⟨a, (h.score_le_H t a).antisymm b⟩

end Good

end

variable [Len L]

@[simp] lemma score_zero (D : Deg L ℝ) (x : L) : D.score 0 x = D.deg x := by simp [score]

@[simp] lemma reg_shift (c : ℝ) (x : L) : (D.shift c).Reg x ↔ D.Reg x := Iff.rfl

@[simp] lemma deg_shift (D : Deg L ℝ) (c : ℝ) (x : L) :
    (D.shift c).deg x = D.deg x + c * len x := rfl

lemma score_shift (D : Deg L ℝ) (c t : ℝ) (x : L) :
    (D.shift c).score t x = D.score (t-c) x := by
  rw [score, deg_shift, score]
  ring

@[simp] lemma H_shift (D : Deg L ℝ) (c t : ℝ) :
    (D.shift c).H t = D.H (t-c) := by
  rw [H, funext (D.score_shift c t)]
  rfl

@[simp] lemma opt_shift (c t : ℝ) (x : L) :
    (D.shift c).Opt t x ↔ D.Opt (t-c) x := by rw [Opt, score_shift, H_shift]; rfl

@[simp] lemma hi_shift [Nonempty L] (D : Deg L ℝ) (c t : ℝ) :
    (D.shift c).hi t = D.hi (t-c) := by simp only [hi, opt_shift]

@[simp] lemma lo_shift [Nonempty L] (D : Deg L ℝ) (c t : ℝ) :
    (D.shift c).lo t = D.lo (t-c) := by simp only [lo, opt_shift]

theorem H_eq_of_scores {M : Type*} [Len M] {E : Deg M ℝ} {s t : ℝ}
    (f : ∀ x, D.Reg x → ∃ y, E.Reg y ∧ D.score s x = E.score t y)
    (g : ∀ y, E.Reg y → ∃ x, D.Reg x ∧ D.score s x = E.score t y) : D.H s = E.H t := by
  unfold H
  congr 1
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, e⟩ := f x hx
    exact ⟨y, hy, e.symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, e⟩ := g y hy
    exact ⟨x, hx, e⟩

theorem slope_eq_of_H {M : Type*} [Len M] {E : Deg M ℝ} (eq : D.H = E.H) :
    D.slope = E.slope := by rw [slope, slope, eq]

namespace Same
variable {E : Deg L ℝ} (e : D.Same E)
include e

lemma score (t : ℝ) {x : L} (hx : D.Reg x) : D.score t x = E.score t x :=
  congrArg (· - _) (e.eq hx)

lemma H : D.H = E.H := by
  ext t
  apply H_eq_of_scores
  · exact fun x hx => ⟨x, (e.iff x).mp hx, e.score t hx⟩
  · intro x hx
    rw [← e.iff] at hx
    exact ⟨x, hx, e.score t hx⟩

lemma slope : D.slope = E.slope := slope_eq_of_H e.H

lemma opt : D.Opt = E.Opt := by
  ext t x
  rw [Opt, Opt, e.H, ← e.iff]
  exact and_congr_right fun hx => by rw [e.score t hx]

lemma hi [Nonempty L] : D.hi = E.hi := by unfold Deg.hi; rw [e.opt]
lemma lo [Nonempty L] : D.lo = E.lo := by unfold Deg.lo; rw [e.opt]

end Same
end Deg
end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops --- -/
namespace Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Set Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology

variable {L M V W : Type*}

section Basic

 
lemma ext {d e : Deg L V} (hr : ∀ x, d.Reg x ↔ e.Reg x)
    (hd : ∀ x, d.deg x = e.deg x) : d = e :=
  congrArg₂ Deg.mk (funext (fun x => propext (hr x))) (funext hd)

variable (d e : Deg L V)

@[simp] lemma reg_ofFun (f : L → V) (x) : (ofFun f).Reg x := trivial
@[simp] lemma deg_ofFun (f : L → V) : (ofFun f).deg = f := rfl
@[simp] lemma reg_zero [Zero V] (x) : (0 : Deg L V).Reg x := trivial
@[simp] lemma deg_zero [Zero V] (x) : (0 : Deg L V).deg x = 0 := rfl
@[simp] lemma reg_add [Add V] (x) : (d + e).Reg x ↔ d.Reg x ∧ e.Reg x := Iff.rfl
@[simp] lemma deg_add [Add V] (x) : (d + e).deg x = d.deg x + e.deg x := rfl
@[simp] lemma reg_comap (f : M → L) (x) : (d.comap f).Reg x ↔ d.Reg (f x) := Iff.rfl
@[simp] lemma deg_comap (f : M → L) (x) : (d.comap f).deg x = d.deg (f x) := rfl
@[simp] lemma reg_map (f : V → W) : (d.map f).Reg = d.Reg := rfl
@[simp] lemma deg_map (f : V → W) (x) : (d.map f).deg x = f (d.deg x) := rfl
@[simp] lemma reg_plus [Add V] (f : L → V) : (d.plus f).Reg = d.Reg := rfl
@[simp] lemma deg_plus [Add V] (f : L → V) (x) :
    (d.plus f).deg x = d.deg x + f x := rfl
@[simp] lemma reg_restrict (p) (x) : (d.restrict p).Reg x ↔ d.Reg x ∧ p x := Iff.rfl
@[simp] lemma deg_restrict (p) : (d.restrict p).deg = d.deg := rfl
@[simp] lemma reg_interval [Preorder L] [Sub V] (x y : L) (z : Icc x y) :
    (d.interval x y).Reg z ↔ d.Reg z := Iff.rfl
@[simp] lemma deg_interval [Preorder L] [Sub V] (x y : L) (z : Icc x y) :
    (d.interval x y).deg z = d.deg z - d.deg x := rfl

lemma _deg_ext {A B : Deg L V} (hr : ∀ x, A.Reg x ↔ B.Reg x) (hd : ∀ x, A.deg x = B.deg x) : A = B := by cases A; cases B; simp_all [funext_iff]
lemma plus_eq_add [Add V] (f : L → V) : d.plus f = d + ofFun f := _deg_ext (by simp) (by simp)

instance [AddCommMonoid V] : AddCommMonoid (Deg L V) := { add_zero := fun _ => _deg_ext (by simp) (by simp), zero_add := fun _ => _deg_ext (by simp) (by simp), add_assoc := fun _ _ _ => _deg_ext (by simp [and_assoc]) (by simp [add_assoc]), add_comm := fun _ _ => _deg_ext (by simp [and_comm]) (by simp [add_comm]), nsmul := nsmulRec }

@[simp] lemma reg_sum [AddCommMonoid V] {ι : Type*} (s : Finset ι) (D : ι → Deg L V) (x) :
    (∑ i ∈ s, D i).Reg x ↔ ∀ i ∈ s, (D i).Reg x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hn ih => simp [hn, ih]

@[simp] lemma deg_sum [AddCommMonoid V] {ι : Type*} (s : Finset ι) (D : ι → Deg L V) (x) :
    (∑ i ∈ s, D i).deg x = ∑ i ∈ s, (D i).deg x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hn ih => simp [hn, ih]

 
instance [SMul ℝ V] : SMul ℝ (Deg L V) := ⟨fun a D => D.map (a • ·)⟩

@[simp] lemma reg_smul [SMul ℝ V] (a : ℝ) : (a • d).Reg = d.Reg := rfl
@[simp] lemma deg_smul [SMul ℝ V] (a : ℝ) (x) : (a • d).deg x = a • d.deg x := rfl

instance [AddCommMonoid V] [Module ℝ V] : DistribMulAction ℝ (Deg L V) where
  one_smul _ := _deg_ext (by simp) (by simp)
  mul_smul _ _ _ := _deg_ext (by simp) (by simp [mul_smul])
  smul_zero _ := _deg_ext (by simp) (by simp)
  smul_add _ _ _ := _deg_ext (by simp) (by simp [smul_add])

end Basic

namespace Same

variable {d e f g : Deg L V}

lemma refl (d : Deg L V) : d.Same d := ⟨fun _ => Iff.rfl, fun _ => rfl⟩

lemma symm (h : d.Same e) : e.Same d :=
  ⟨fun _ => (h.iff _).symm, fun hx => (h.eq ((h.iff _).mpr hx)).symm⟩

lemma trans (h : d.Same e) (k : e.Same f) : d.Same f :=
  ⟨fun _ => (h.iff _).trans (k.iff _), fun hx => (h.eq hx).trans (k.eq ((h.iff _).mp hx))⟩

lemma of_eq (h : d = e) : d.Same e := by subst e; exact .refl d

lemma add [Add V] (h : d.Same e) (k : f.Same g) : (d + f).Same (e + g) :=
  ⟨fun _ => and_congr (h.iff _) (k.iff _), fun hx => congrArg₂ (· + ·) (h.eq hx.1) (k.eq hx.2)⟩

lemma restrict (h : d.Same e) (p) : (d.restrict p).Same (e.restrict p) :=
  ⟨fun _ => and_congr_left' (h.iff _), fun hx => h.eq hx.1⟩

lemma comap (h : d.Same e) (f : M → L) : (d.comap f).Same (e.comap f) :=
  ⟨fun _ => h.iff _, fun hx => h.eq hx⟩

lemma map (h : d.Same e) (f : V → W) : (d.map f).Same (e.map f) :=
  ⟨h.iff, fun hx => congrArg f (h.eq hx)⟩

lemma smul [SMul ℝ V] (h : d.Same e) (a : ℝ) : (a • d).Same (a • e) := h.map _

lemma plus [Add V] (h : d.Same e) (f : L → V) : (d.plus f).Same (e.plus f) := by
  rw [plus_eq_add, plus_eq_add]
  exact h.add (.refl _)

lemma interval [Preorder L] [Sub V] (h : d.Same e) {x} (hx : d.Reg x) (y) :
    (d.interval x y).Same (e.interval x y) :=
  ⟨fun _ => h.iff _, fun hz => congrArg₂ (· - ·) (h.eq hz) (h.eq hx)⟩

lemma edeg (h : d.Same e) : d.edeg = e.edeg := by
  funext x
  unfold Deg.edeg
  by_cases hx : d.Reg x
  · rw [ite_eq_left hx, ite_eq_left ((h.iff _).mp hx), h.eq hx]
  · rw [ite_eq_right hx, ite_eq_right ((h.iff _).not.mp hx)]

lemma law [Max L] [Min L] [Bot L] [Add V] [Zero V] [LE V]
    (h : d.Same e) (hd : d.Law) : e.Law where
  sup := by simpa only [← h.iff] using @hd.sup
  inf := by simpa only [← h.iff] using @hd.inf
  bot := (h.iff _).mp hd.bot
  deg_bot := by rw [← h.eq hd.bot, hd.deg_bot]
  supermod {x y} := by
    rw [← h.iff, ← h.iff]
    intro hx hy
    rw [← h.eq hx, ← h.eq hy, ← h.eq (hd.sup hx hy), ← h.eq (hd.inf hx hy)]
    exact hd.supermod hx hy

end Same

namespace Law

variable [Max L] [Min L] [Bot L] {d e : Deg L V}

section
variable [Add V] [Zero V] [LE V]

lemma comap [Max M] [Min M] [Bot M] (h : d.Law) (f : M → L)
    (bot : f ⊥ = ⊥)
    (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) : (d.comap f).Law where
  bot := by rw [reg_comap, bot]; exact h.bot
  deg_bot := by rw [deg_comap, bot]; exact h.deg_bot
  sup hx hy := by rw [reg_comap, sup]; exact h.sup hx hy
  inf hx hy := by rw [reg_comap, inf]; exact h.inf hx hy
  supermod hx hy := by simpa only [deg_comap, inf, sup] using h.supermod hx hy

lemma restrict (h : d.Law) (p : L → Prop)
    (bot : p ⊥)
    (sup : ∀ x y, p x → p y → p (x ⊔ y))
    (inf : ∀ x y, p x → p y → p (x ⊓ y)) :
    (d.restrict p).Law where
  bot := ⟨h.bot, bot⟩
  deg_bot := h.deg_bot
  sup hx hy := ⟨h.sup hx.1 hy.1, sup _ _ hx.2 hy.2⟩
  inf hx hy := ⟨h.inf hx.1 hy.1, inf _ _ hx.2 hy.2⟩
  supermod hx hy := h.supermod hx.1 hy.1

end

section
variable [AddCommMonoid V] [Preorder V]

lemma map [AddCommMonoid W] [Preorder W] (h : d.Law) (f : V → W)
    (zero : f 0 = 0) (add : ∀ x y, f (x+y) = f x + f y)
    (mono : Monotone f) : (d.map f).Law where
  bot := h.bot
  deg_bot := by rw [deg_map, h.deg_bot, zero]
  sup := h.sup
  inf := h.inf
  supermod hx hy := by simpa only [deg_map, ← add] using mono (h.supermod hx hy)

lemma smul [Module ℝ V] [PosSMulMono ℝ V] (h : d.Law) {a : ℝ} (ha : 0 ≤ a) :
    (a • d).Law :=
  h.map _ (smul_zero _) (smul_add _) (fun _ _ le => smul_le_smul_of_nonneg_left le ha)

lemma zero : (0 : Deg L V).Law where
  bot := trivial
  deg_bot := rfl
  sup _ _ := trivial
  inf _ _ := trivial
  supermod _ _ := le_rfl

variable [IsOrderedAddMonoid V]

lemma add (h : d.Law) (k : e.Law) : (d + e).Law where
  bot := ⟨h.bot, k.bot⟩
  deg_bot := by simp [h.deg_bot, k.deg_bot]
  sup hx hy := ⟨h.sup hx.1 hy.1, k.sup hx.2 hy.2⟩
  inf hx hy := ⟨h.inf hx.1 hy.1, k.inf hx.2 hy.2⟩
  supermod hx hy := by
    simp only [deg_add]
    rw [add_add_add_comm]
    exact (add_le_add (h.supermod hx.1 hy.1) (k.supermod hx.2 hy.2)).trans_eq
      (add_add_add_comm ..)

lemma sum {ι : Type*} {s : Finset ι} {D : ι → Deg L V} (h : ∀ i ∈ s, (D i).Law) :
    (∑ i ∈ s, D i).Law :=
  Finset.sum_induction D (·.Law) (fun _ _ => add) zero h

lemma plus (h : d.Law) (f : L → V)
    (bot : f ⊥ = 0)
    (supermod : ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y)) : (d.plus f).Law := by
  rw [plus_eq_add]
  exact h.add ⟨fun _ _ => trivial, fun _ _ => trivial, trivial, bot, fun _ _ => supermod _ _⟩

end
end Law

lemma Law.interval [Lattice L] [OrderBot L] [AddCommGroup V] [Preorder V]
    [IsOrderedAddMonoid V] {d : Deg L V}
    (h : d.Law) {x y : L} [Fact (x ≤ y)] (hx : d.Reg x) :
    (d.interval x y).Law where
  bot := hx
  deg_bot := sub_self _
  sup ha hb := h.sup ha hb
  inf ha hb := h.inf ha hb
  supermod ha hb := by
    simp only [deg_interval]
    rw [sub_add_sub_comm, sub_add_sub_comm]
    exact sub_le_sub_right (h.supermod ha hb) _

variable {d e : Deg L ℝ}

section Usc
variable [TopologicalSpace L]

def Usc (d : Deg L ℝ) : Prop :=
  IsClosed {p : L × ℝ | d.Reg p.1 ∧ p.2 ≤ d.deg p.1}

lemma Good.usc [Lattice L] [OrderBot L] (h : d.Good) : d.Usc := h.closed

lemma Usc.eventually {x : L} {t : ℝ} (h : d.Usc) (hx : d.Reg x → d.deg x < t) :
    ∀ᶠ y in 𝓝 x, d.Reg y → d.deg y < t := by
  have hc : IsClosed {y | d.Reg y ∧ t ≤ d.deg y} :=
    h.preimage (continuous_id.prodMk continuous_const)
  have : x ∈ {y | d.Reg y ∧ t ≤ d.deg y}ᶜ := fun k => (hx k.1).not_ge k.2
  filter_upwards [hc.isOpen_compl.mem_nhds this] with y hy ry
  exact lt_of_not_ge fun le => hy ⟨ry, le⟩

lemma usc_of_eventually
    (h : ∀ x t, (d.Reg x → d.deg x < t) → ∀ᶠ y in 𝓝 x, d.Reg y → d.deg y < t) :
    d.Usc := by
  rw [Usc, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, t⟩ hx
  obtain ⟨s, hxs, hst⟩ : ∃ s : ℝ, (d.Reg x → d.deg x < s) ∧ s < t := by
    by_cases r : d.Reg x
    · obtain ⟨s, hs, hs'⟩ := exists_between (show d.deg x < t from lt_of_not_ge fun l => hx ⟨r,l⟩)
      exact ⟨s, fun _ => hs, hs'⟩
    · exact ⟨t-1, fun k => (r k).elim, by linarith⟩
  filter_upwards [(continuous_fst.tendsto (x,t)).eventually (h x s hxs),
    (continuous_snd.tendsto (x,t)).eventually (lt_mem_nhds hst)] with p hp hp'
  exact fun k => ((hp k.1).trans hp').not_ge k.2

lemma Usc.add (h : d.Usc) (k : e.Usc) : (d+e).Usc := by
  apply usc_of_eventually
  intro x t ht
  obtain ⟨s, hd, he⟩ : ∃ s : ℝ,
      (d.Reg x → d.deg x < s) ∧ (e.Reg x → e.deg x < t - s) := by
    by_cases a : d.Reg x
    · by_cases b : e.Reg x
      · obtain ⟨s, hs, hs'⟩ := exists_between (lt_sub_iff_add_lt.mpr
          (show d.deg x + e.deg x < t from ht ⟨a,b⟩))
        exact ⟨s, fun _ => hs, fun _ => by linarith⟩
      · exact ⟨d.deg x + 1, fun _ => by linarith, fun be => (b be).elim⟩
    · exact ⟨t - e.deg x - 1, fun ad => (a ad).elim, fun _ => by linarith⟩
  filter_upwards [h.eventually hd, k.eventually he] with y hy hy' ry
  rw [deg_add]
  linarith [hy ry.1, hy' ry.2]

lemma usc_ofFun {f : L → ℝ} (hf : Continuous f) : (ofFun f).Usc := by
  simp only [Usc, reg_ofFun, true_and, deg_ofFun]
  exact isClosed_le continuous_snd (hf.comp continuous_fst)

lemma Usc.zero : (0 : Deg L ℝ).Usc := usc_ofFun continuous_const

lemma Usc.sum {ι : Type*} {s : Finset ι} {D : ι → Deg L ℝ}
    (h : ∀ i ∈ s, (D i).Usc) : (∑ i ∈ s, D i).Usc :=
  Finset.sum_induction D (·.Usc) (fun _ _ => Usc.add) Usc.zero h

lemma Usc.comap [TopologicalSpace M] (h : d.Usc) {f : M → L} (hf : Continuous f) :
    (d.comap f).Usc :=
  h.preimage ((hf.comp continuous_fst).prodMk continuous_snd)

lemma Usc.plus (h : d.Usc) {f : L → ℝ} (hf : Continuous f) : (d.plus f).Usc := by
  rw [plus_eq_add]
  exact h.add (usc_ofFun hf)

lemma Usc.smul (h : d.Usc) {a : ℝ} (ha : 0 < a) : (a • d).Usc := by
  have cf : Continuous (fun p : L × ℝ => (p.1, p.2/a)) := by fun_prop
  unfold Usc
  convert h.preimage cf using 1
  ext p
  change ((a • d).Reg p.1 ∧ p.2 ≤ (a • d).deg p.1) ↔ d.Reg p.1 ∧ p.2 / a ≤ d.deg p.1
  rw [reg_smul, deg_smul, smul_eq_mul, div_le_iff₀' ha]

lemma Usc.restrict (h : d.Usc) {p : L → Prop} (hp : IsClosed {x | p x}) :
    (d.restrict p).Usc := by
  unfold Usc
  convert h.inter (hp.preimage continuous_fst) using 1
  ext z
  change ((d.Reg z.1 ∧ p z.1) ∧ z.2 ≤ d.deg z.1) ↔
      (d.Reg z.1 ∧ z.2 ≤ d.deg z.1) ∧ p z.1
  exact and_right_comm

lemma Usc.interval [Preorder L] (h : d.Usc) (x y : L) : (d.interval x y).Usc := by
  have cf : Continuous (fun p : Icc x y × ℝ => (p.1.val, p.2 + d.deg x)) := by fun_prop
  unfold Usc
  convert h.preimage cf using 1
  ext p
  exact and_congr Iff.rfl le_sub_iff_add_le

lemma Same.usc (he : d.Same e) (hd : d.Usc) : e.Usc := by
  unfold Usc at *
  convert hd using 1
  ext p
  change _ ∧ _ ↔ _ ∧ _
  rw [← he.iff]
  exact and_congr_right fun hx => by rw [he.eq hx]

end Usc

namespace Good
variable [Lattice L] [OrderBot L] [TopologicalSpace L]

lemma add (h : d.Good) (k : e.Good) : (d+e).Good where
  toLaw := h.toLaw.add k.toLaw
  closed := h.usc.add k.usc
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    obtain ⟨b,hb⟩ := k.bdd
    exact ⟨c+b, fun _ hx => add_le_add (hc hx.1) (hb hx.2)⟩
  host := by
    obtain ⟨u,hu⟩ := h.host
    exact ⟨u, fun _ hx => hu hx.1⟩

lemma zero [OrderTop L] : (0 : Deg L ℝ).Good where
  toLaw := Law.zero
  closed := Usc.zero
  bdd := ⟨0, fun _ _ => le_rfl⟩

lemma sum [OrderTop L] {ι : Type*} {s : Finset ι} {D : ι → Deg L ℝ}
    (h : ∀ i ∈ s, (D i).Good) : (∑ i ∈ s, D i).Good :=
  Finset.sum_induction D (·.Good) (fun _ _ => add) zero h

lemma smul (h : d.Good) {a : ℝ} (ha : 0 < a) : (a • d).Good where
  toLaw := h.toLaw.smul ha.le
  closed := h.usc.smul ha
  host := h.host
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    exact ⟨a*c, fun _ hx => mul_le_mul_of_nonneg_left (hc hx) ha.le⟩

lemma comap [Lattice M] [OrderBot M] [OrderTop M] [TopologicalSpace M]
    (h : d.Good) (f : M → L) (bot : f ⊥ = ⊥)
    (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (cont : Continuous f) :
    (d.comap f).Good where
  toLaw := h.toLaw.comap f bot sup inf
  closed := h.usc.comap cont
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    exact ⟨c, fun _ hx => hc hx⟩

lemma restrict (h : d.Good) (p : L → Prop)
    (bot : p ⊥)
    (sup : ∀ x y, p x → p y → p (x ⊔ y))
    (inf : ∀ x y, p x → p y → p (x ⊓ y))
    (closed : IsClosed {x | p x}) :
    (d.restrict p).Good where
  toLaw := h.toLaw.restrict p bot sup inf
  closed := h.usc.restrict closed
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    exact ⟨c, fun _ hx => hc hx.1⟩
  host := by
    obtain ⟨u,hu⟩ := h.host
    exact ⟨u, fun _ hx => hu hx.1⟩

lemma restrict_le [OrderClosedTopology L] (h : d.Good) (u : L) :
    (d.restrict (· ≤ u)).Good :=
  h.restrict _ bot_le (fun _ _ => sup_le) (fun _ _ ha _ => inf_le_left.trans ha) isClosed_Iic

lemma plus (h : d.Good) (f : L → ℝ) (bot : f ⊥ = 0)
    (supermod : ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y))
    (cont : Continuous f)
    (bdd : ∃ c, ∀ x, d.Reg x → f x ≤ c) :
    (d.plus f).Good where
  toLaw := h.toLaw.plus f bot supermod
  closed := h.usc.plus cont
  host := h.host
  bdd := by
    obtain ⟨a,ha⟩ := h.bdd
    obtain ⟨c,hc⟩ := bdd
    exact ⟨a+c, fun _ hx => add_le_add (ha hx) (hc _ hx)⟩

lemma interval (h : d.Good) {x y : L} [Fact (x ≤ y)] (hx : d.Reg x) :
    (d.interval x y).Good where
  toLaw := h.toLaw.interval hx
  closed := h.usc.interval x y
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    exact ⟨c - d.deg x, fun _ hz => sub_le_sub_right (hc hz) _⟩

lemma full_interval (h : d.Good) {x y : L} [Fact (x ≤ y)] (hx : d.Reg x) (hy : d.Reg y) :
    (d.interval x y).Full where
  toGood := h.interval hx
  top := hy

end Good

section
variable [Lattice L] [OrderBot L] [TopologicalSpace L] {u : L}

lemma Same.good (he : d.Same e) (hd : d.Good) : e.Good where
  toLaw := he.law hd.toLaw
  closed := he.usc hd.usc
  bdd := by
    obtain ⟨c,hc⟩ := hd.bdd
    exact ⟨c, fun _ hx => (he.symm.eq hx).trans_le (hc ((he.iff _).mpr hx))⟩
  host := by simpa only [← he.iff] using hd.host

lemma Same.full (he : d.Same e) (hd : d.FullOn u) : e.FullOn u where
  toGood := he.good hd.toGood
  top := (he.iff _).mp hd.top
  le hx := hd.le ((he.iff _).mpr hx)

lemma Good.full [OrderTop L] (h : d.Good) (ht : d.Reg ⊤) : d.Full where
  toGood := h
  top := ht

lemma FullOn.add (h : d.FullOn u) (k : e.FullOn u) : (d + e).FullOn u where
  toGood := h.toGood.add k.toGood
  top := ⟨h.top, k.top⟩
  le hx := h.le hx.1

lemma FullOn.smul (h : d.FullOn u) {a : ℝ} (ha : 0 < a) : (a • d).FullOn u where
  toGood := h.toGood.smul ha
  top := h.top
  le := h.le

end

variable [ValLat L] [OrderBot L] [LenZero L]

lemma Law.shift (h : d.Law) (c : ℝ) : (d.shift c).Law := by
  refine h.plus _ (by simp [LenZero.len_bot]) ?_
  intro x y
  rw [← mul_add, ← mul_add, len_val]

lemma Feasible.shift (h : d.Feasible) (c : ℝ) : (d.shift c).Feasible where
  nonempty := h.nonempty
  host := h.host
  bdd := by
    obtain ⟨b,hb⟩ := h.score_bdd (-c)
    exact ⟨b, fun _ hx => by simpa [score] using hb hx⟩

variable [TopologicalSpace L] [ContinuousLen L]

lemma Good.shift (h : d.Good) (c : ℝ) : (d.shift c).Good where
  toLaw := h.toLaw.shift c
  closed := h.usc.plus (continuous_const.mul continuous_len)
  bdd := (h.feasible.shift c).bdd
  host := h.host

lemma FullOn.shift {u} (h : d.FullOn u) (c : ℝ) : (d.shift c).FullOn u where
  toGood := h.toGood.shift c
  top := h.top
  le := h.le

end Conjectures.Bsd.SeedC03.Deg

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.Sorted --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter
open scoped Topology

 
class DistRank (L : Type*) [ValLat L] [PseudoMetricSpace L] : Prop where
  eq (x y : L) : dist x y = d1 x y

instance {L : Type*} [RankLat L] : DistRank L := ⟨dist_eq_d1⟩
instance {C : Sheet} [C.Length] : DistRank C.Cut := ⟨Sheet.Cut.dist_eq⟩

namespace DistRank

section
variable {L : Type*} [ValLat L] [PseudoMetricSpace L] [DistRank L]

lemma tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → L} {x : L} :
    Tendsto f l (𝓝 x) ↔ Tendsto (fun i ↦ d1 (f i) x) l (𝓝 0) := by
  simp only [← DistRank.eq]
  exact tendsto_iff_dist_tendsto_zero

lemma len_lipschitz : LipschitzWith 1 (len : L → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq, DistRank.eq] using abs_sub_le_d1 x y

scoped instance (priority := low) : ContinuousLen L := ⟨len_lipschitz.continuous⟩

scoped instance (priority := low) : TopologicalLattice L where
  continuous_inf := by
    apply LipschitzWith.continuous (K := 1 + 1)
    apply LipschitzWith.uncurry
    · exact fun z ↦ .of_dist_le_mul fun x y ↦ by
        simpa [DistRank.eq] using d1_inf_right_le x y z
    · exact fun z ↦ .of_dist_le_mul fun x y ↦ by
        simpa [DistRank.eq] using d1_inf_left_le z x y
  continuous_sup := by
    apply LipschitzWith.continuous (K := 1 + 1)
    apply LipschitzWith.uncurry
    · exact fun z ↦ .of_dist_le_mul fun x y ↦ by
        simpa [DistRank.eq] using d1_sup_right_le x y z
    · exact fun z ↦ .of_dist_le_mul fun x y ↦ by
        simpa [DistRank.eq] using d1_sup_left_le z x y

end

variable {L : Type*} [ValLat L] [MetricSpace L] [DistRank L]

scoped instance (priority := low) : SortMetric L := rankSortMetric L DistRank.eq
scoped instance (priority := low) : OrderClosedTopology L := SortMetric.closed
scoped instance (priority := low) : Strict L := ⟨fun {x y} h ↦ by
  rw [← sub_pos, ← d1_of_le h.le, ← DistRank.eq]
  exact dist_pos.mpr h.ne⟩

end DistRank

namespace Deg

variable {L : Type*}

section
variable [Lattice L]

 
structure Sortable (D : Deg L ℝ) : Prop extends D.Feasible where
  sup {x y} : D.Reg x → D.Reg y → D.Reg (x ⊔ y)
  inf {x y} : D.Reg x → D.Reg y → D.Reg (x ⊓ y)
  supermod {x y} : D.Reg x → D.Reg y →
    D.deg x + D.deg y ≤ D.deg (x ⊓ y) + D.deg (x ⊔ y)

variable [TopologicalSpace L]

 
structure ClosedLaw (D : Deg L ℝ) : Prop extends D.Sortable where
  usc : D.Usc

 
structure RelativeLaw (D : Deg L ℝ) : Prop extends D.Sortable where
  usc : UpperSemicontinuousOn D.deg {x | D.Reg x}

variable {D : Deg L ℝ}

lemma Good.sortable [OrderBot L] (h : D.Good) : D.Sortable where
  toFeasible := h.feasible
  sup := h.sup
  inf := h.inf
  supermod := h.supermod

lemma Good.closedLaw [OrderBot L] (h : D.Good) : D.ClosedLaw :=
  ⟨h.sortable, h.usc⟩

lemma ClosedLaw.relativeLaw (h : D.ClosedLaw) : D.RelativeLaw where
  toSortable := h.toSortable
  usc _ _ _ hc := eventually_nhdsWithin_iff.mpr (h.usc.eventually fun _ ↦ hc)

lemma Good.relativeLaw [OrderBot L] (h : D.Good) : D.RelativeLaw :=
  h.closedLaw.relativeLaw

end

variable {D E : Deg L ℝ}

section Algebra
variable [Lattice L] {a b : L}

lemma Sortable.restrict (h : D.Sortable) {r : L → Prop}
    (ne : ∃ x, D.Reg x ∧ r x)
    (sup : ∀ x y, r x → r y → r (x ⊔ y))
    (inf : ∀ x y, r x → r y → r (x ⊓ y)) :
    (D.restrict r).Sortable where
  nonempty := ne
  bdd := h.bdd.imp fun _ hc _ hx ↦ hc hx.1
  host := h.host.imp fun _ hu _ hx ↦ hu hx.1
  sup hx hy := ⟨h.sup hx.1 hy.1, sup _ _ hx.2 hy.2⟩
  inf hx hy := ⟨h.inf hx.1 hy.1, inf _ _ hx.2 hy.2⟩
  supermod hx hy := h.supermod hx.1 hy.1

lemma Sortable.restrict_le (h : D.Sortable) (ne : ∃ x, D.Reg x ∧ x ≤ b) :
    (D.restrict (· ≤ b)).Sortable :=
  h.restrict ne (fun _ _ ↦ sup_le) (fun _ _ hx _ ↦ inf_le_left.trans hx)

lemma Sortable.restrict_ge (h : D.Sortable) (ne : ∃ x, D.Reg x ∧ a ≤ x) :
    (D.restrict (a ≤ ·)).Sortable :=
  h.restrict ne (fun _ _ hx _ ↦ hx.trans le_sup_left) (fun _ _ ↦ le_inf)

lemma Sortable.restrict_Icc (h : D.Sortable) (ne : ∃ x, D.Reg x ∧ x ∈ Icc a b) :
    (D.restrict (· ∈ Icc a b)).Sortable :=
  h.restrict ne (fun _ _ hx hy ↦ ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩)
    (fun _ _ hx hy ↦ ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩)

lemma Sortable.plus (h : D.Sortable) (f : L → ℝ)
    (supermod : ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y))
    (bdd : ∃ c, ∀ x, D.Reg x → f x ≤ c) :
    (D.plus f).Sortable where
  nonempty := h.nonempty
  bdd := by
    obtain ⟨u,hu⟩ := h.bdd
    obtain ⟨c,hc⟩ := bdd
    exact ⟨u+c, fun _ hx ↦ add_le_add (hu hx) (hc _ hx)⟩
  host := h.host
  sup := h.sup
  inf := h.inf
  supermod {x y} hx hy := by
    simp only [deg_plus]
    linear_combination h.supermod hx hy + supermod x y

lemma Sortable.smul (h : D.Sortable) {c : ℝ} (hc : 0 ≤ c) :
    (c • D).Sortable where
  nonempty := h.nonempty
  bdd := by
    obtain ⟨u,hu⟩ := h.bdd
    exact ⟨c*u, fun _ hx ↦ mul_le_mul_of_nonneg_left (hu hx) hc⟩
  host := h.host
  sup := h.sup
  inf := h.inf
  supermod hx hy := by
    simp only [deg_smul, smul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h.supermod hx hy) hc

variable [TopologicalSpace L]

lemma ClosedLaw.restrict (h : D.ClosedLaw) {r : L → Prop}
    (ne : ∃ x, D.Reg x ∧ r x)
    (sup : ∀ x y, r x → r y → r (x ⊔ y))
    (inf : ∀ x y, r x → r y → r (x ⊓ y))
    (hc : IsClosed {x | r x}) :
    (D.restrict r).ClosedLaw :=
  ⟨h.toSortable.restrict ne sup inf, h.usc.restrict hc⟩

lemma ClosedLaw.restrict_le [OrderClosedTopology L] (h : D.ClosedLaw)
    (ne : ∃ x, D.Reg x ∧ x ≤ b) :
    (D.restrict (· ≤ b)).ClosedLaw :=
  ⟨h.toSortable.restrict_le ne, h.usc.restrict isClosed_Iic⟩

lemma ClosedLaw.restrict_ge [OrderClosedTopology L] (h : D.ClosedLaw)
    (ne : ∃ x, D.Reg x ∧ a ≤ x) :
    (D.restrict (a ≤ ·)).ClosedLaw :=
  ⟨h.toSortable.restrict_ge ne, h.usc.restrict isClosed_Ici⟩

lemma ClosedLaw.restrict_Icc [OrderClosedTopology L] (h : D.ClosedLaw)
    (ne : ∃ x, D.Reg x ∧ x ∈ Icc a b) :
    (D.restrict (· ∈ Icc a b)).ClosedLaw :=
  ⟨h.toSortable.restrict_Icc ne, h.usc.restrict isClosed_Icc⟩

lemma ClosedLaw.plus (h : D.ClosedLaw) (f : L → ℝ)
    (supermod : ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y))
    (cont : Continuous f)
    (bdd : ∃ c, ∀ x, D.Reg x → f x ≤ c) :
    (D.plus f).ClosedLaw :=
  ⟨h.toSortable.plus f supermod bdd, h.usc.plus cont⟩

lemma ClosedLaw.smul (h : D.ClosedLaw) {c : ℝ} (hc : 0 < c) :
    (c • D).ClosedLaw := ⟨h.toSortable.smul hc.le, h.usc.smul hc⟩

lemma RelativeLaw.restrict (h : D.RelativeLaw) {r : L → Prop}
    (ne : ∃ x, D.Reg x ∧ r x)
    (sup : ∀ x y, r x → r y → r (x ⊔ y))
    (inf : ∀ x y, r x → r y → r (x ⊓ y)) :
    (D.restrict r).RelativeLaw :=
  ⟨h.toSortable.restrict ne sup inf, h.usc.mono fun _ hx ↦ hx.1⟩

lemma RelativeLaw.restrict_le (h : D.RelativeLaw)
    (ne : ∃ x, D.Reg x ∧ x ≤ b) :
    (D.restrict (· ≤ b)).RelativeLaw :=
  ⟨h.toSortable.restrict_le ne, h.usc.mono fun _ hx ↦ hx.1⟩

lemma RelativeLaw.restrict_ge (h : D.RelativeLaw)
    (ne : ∃ x, D.Reg x ∧ a ≤ x) :
    (D.restrict (a ≤ ·)).RelativeLaw :=
  ⟨h.toSortable.restrict_ge ne, h.usc.mono fun _ hx ↦ hx.1⟩

lemma RelativeLaw.restrict_Icc (h : D.RelativeLaw)
    (ne : ∃ x, D.Reg x ∧ x ∈ Icc a b) :
    (D.restrict (· ∈ Icc a b)).RelativeLaw :=
  ⟨h.toSortable.restrict_Icc ne, h.usc.mono fun _ hx ↦ hx.1⟩

lemma RelativeLaw.plus (h : D.RelativeLaw) (f : L → ℝ)
    (supermod : ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y))
    (cont : Continuous f)
    (bdd : ∃ c, ∀ x, D.Reg x → f x ≤ c) :
    (D.plus f).RelativeLaw :=
  ⟨h.toSortable.plus f supermod bdd, h.usc.add cont.continuousOn.upperSemicontinuousOn⟩

lemma RelativeLaw.smul (h : D.RelativeLaw) {c : ℝ} (hc : 0 ≤ c) :
    (c • D).RelativeLaw := by
  refine ⟨h.toSortable.smul hc, fun x hx v hv ↦ ?_⟩
  change c * D.deg x < v at hv
  rcases hc.eq_or_lt with he | hp
  · subst c
    exact Eventually.of_forall fun _ ↦ by simpa using hv
  exact (h.usc x hx _ ((lt_div_iff₀' hp).mpr hv)).mono fun _ hy ↦ (lt_div_iff₀' hp).mp hy

end Algebra

variable [ValLat L] [OrderBot L] [LenZero L]

lemma Sortable.shift (h : D.Sortable) (c : ℝ) :
    (D.shift c).Sortable where
  toFeasible := h.toFeasible.shift c
  sup := h.sup
  inf := h.inf
  supermod {x y} hx hy := by
    simp only [deg_shift]
    linear_combination h.supermod hx hy - c * len_val x y

section
variable [TopologicalSpace L] [ContinuousLen L]

lemma ClosedLaw.shift (h : D.ClosedLaw) (c : ℝ) : (D.shift c).ClosedLaw :=
  ⟨h.toSortable.shift c, h.usc.plus (continuous_const.mul continuous_len)⟩

lemma RelativeLaw.shift (h : D.RelativeLaw) (c : ℝ) : (D.shift c).RelativeLaw :=
  ⟨h.toSortable.shift c, h.usc.add
    (continuous_const.mul continuous_len).continuousOn.upperSemicontinuousOn⟩

end

variable {x y : L} {s t : ℝ}

namespace Feasible
variable (h : D.Feasible)
include h

lemma score_le_of_opt (hx : D.Opt t x) (hy : D.Reg y) :
    D.score t y ≤ D.score t x := hx.2 ▸ h.score_le_H t hy

lemma tangent_at (hx : D.Reg x) (t s : ℝ) :
    D.score t x + (t-s) * len x ≤ D.H s := by
  simpa [score, sub_mul] using h.score_le_H s hx

lemma tangent_of_opt (hx : D.Opt t x) (s : ℝ) :
    D.H t + (t-s) * len x ≤ D.H s := hx.2 ▸ h.tangent_at hx.1 t s

end Feasible

namespace Sortable
variable (h : D.Sortable)
include h

omit [OrderBot L] [LenZero L] in
lemma sort (hx : D.Reg x) (hy : D.Reg y) (s t : ℝ) :
    D.score s x + D.score t y + (t-s) * gap y x ≤
      D.score s (x ⊔ y) + D.score t (x ⊓ y) := by
  rw [gap, inf_comm y x]
  unfold score
  linear_combination h.supermod hx hy + s * len_val x y

omit [OrderBot L] [LenZero L] in
lemma score_supermod (hx : D.Reg x) (hy : D.Reg y) (t : ℝ) :
    D.score t x + D.score t y ≤ D.score t (x ⊔ y) + D.score t (x ⊓ y) := by
  simpa using h.sort hx hy t t

lemma gap_le (hx : D.Reg x) (hy : D.Reg y) (s t : ℝ) :
    (t-s) * gap y x ≤ D.H s - D.score s x + (D.H t - D.score t y) := by
  linear_combination h.sort hx hy s t + h.score_le_H s (h.sup hx hy) + h.score_le_H t (h.inf hx hy)

lemma d1_le (hx : D.Reg x) (hy : D.Reg y) (t a : ℝ) :
    a * d1 x y ≤ D.H (t+a) + D.H (t-a) - (D.score t x + D.score t y) := by
  rw [d1_eq_sub]
  linear_combination h.score_supermod hx hy t + h.tangent_at (h.sup hx hy) t (t-a)
    + h.tangent_at (h.inf hx hy) t (t+a)

lemma opt_sup_inf (hx : D.Opt t x) (hy : D.Opt t y) :
    D.Opt t (x ⊔ y) ∧ D.Opt t (x ⊓ y) := by
  have hs := h.sup hx.1 hy.1
  have hi := h.inf hx.1 hy.1
  have s := h.score_le_H t hs
  have i := h.score_le_H t hi
  have k := h.score_supermod hx.1 hy.1 t
  rw [hx.2, hy.2] at k
  refine ⟨⟨hs, s.antisymm ?_⟩, ⟨hi, i.antisymm ?_⟩⟩
  · linear_combination k + i
  · linear_combination k + s

lemma opt_sup (hx : D.Opt t x) (hy : D.Opt t y) : D.Opt t (x ⊔ y) :=
  (h.opt_sup_inf hx hy).1

lemma opt_inf (hx : D.Opt t x) (hy : D.Opt t y) : D.Opt t (x ⊓ y) :=
  (h.opt_sup_inf hx hy).2

lemma opt_le [Strict L] (hx : D.Opt s x) (hy : D.Opt t y) (hst : s < t) : y ≤ x := by
  have g := h.gap_le hx.1 hy.1 s t
  rw [hx.2, hy.2, sub_self, sub_self, zero_add] at g
  exact gap_eq_zero.mp ((nonpos_of_mul_nonpos_right g (sub_pos.mpr hst)).antisymm (gap_nonneg ..))

end Sortable

namespace ClosedLaw
variable [TopologicalSpace L] [ContinuousLen L] (h : D.ClosedLaw)
include h

lemma isClosed_opt : IsClosed {p : ℝ × L | D.Opt p.1 p.2} := by
  have c : Continuous (fun p : ℝ × L ↦ (p.2, D.H p.1 + p.1 * len p.2)) :=
    continuous_snd.prodMk ((h.continuous_H.comp continuous_fst).add
      (continuous_fst.mul continuous_snd.len))
  convert h.usc.preimage c using 1
  ext p
  change _ ∧ _ ↔ _ ∧ _
  exact and_congr_right fun hx ↦ (h.score_le_H p.1 hx).ge_iff_eq.symm.trans le_sub_iff_add_le

variable {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → L} {z v : ι → ℝ} {c : ℝ}

omit [OrderBot L] [LenZero L] in
lemma usc_score (tp : Tendsto p l (𝓝 x)) (tz : Tendsto z l (𝓝 t))
    (tv : Tendsto v l (𝓝 c))
    (hp : ∀ᶠ i in l, D.Reg (p i) ∧ v i ≤ D.score (z i) (p i)) :
    D.Reg x ∧ c ≤ D.score t x := by
  simp only [score, le_sub_iff_add_le] at hp ⊢
  exact h.usc.mem_of_tendsto (tp.prodMk_nhds (tv.add (tz.mul tp.len))) hp

lemma opt_limit (tp : Tendsto p l (𝓝 x)) (tz : Tendsto z l (𝓝 t))
    (reg : ∀ᶠ i in l, D.Reg (p i))
    (top : Tendsto (fun i ↦ D.score (z i) (p i)) l (𝓝 (D.H t))) :
    D.Opt t x :=
  let ⟨a,b⟩ := h.usc_score tp tz top (reg.mono fun _ r ↦ ⟨r, le_rfl⟩)
  ⟨a, (h.score_le_H t a).antisymm b⟩

end ClosedLaw
end Deg

 
class IicComplete (L : Type*) [Preorder L] [UniformSpace L] : Prop where
  complete (u : L) : IsComplete (Iic u)

instance {L : Type*} [RankLat L] : IicComplete L :=
  ⟨fun _ ↦ isClosed_Iic.isComplete⟩

instance {C : Sheet} [C.Length] [C.Complete] : IicComplete C.Cut :=
  ⟨Sheet.Cut.isComplete_Iic⟩

namespace IicComplete
variable {L ι : Type*}

lemma cauchy_tendsto [Preorder L] [UniformSpace L] [IicComplete L]
    {l : Filter ι} {f : ι → L} (h : Cauchy (map f l)) {u : L} (hb : ∀ᶠ i in l, f i ≤ u) :
    ∃ x, Tendsto f l (𝓝 x) :=
  let ⟨x, _, t⟩ := complete u _ h (le_principal_iff.mpr (mem_map.mpr hb))
  ⟨x, t⟩

variable [Lattice L] [MetricSpace L] [IicComplete L] [SortMetric L]
variable [Preorder ι] {f : ι → L}

lemma monotone [NeBot (atTop : Filter ι)]
    (h : Monotone f) (hb : BddAbove (range f)) :
    ∃ x, Tendsto f atTop (𝓝 x) :=
  let ⟨u, hu⟩ := hb
  cauchy_tendsto (SortMetric.cauchy h ⟨u, hu⟩)
    (Eventually.of_forall fun _ ↦ hu (mem_range_self _))

lemma antitone [OrderBot L] [NeBot (atTop : Filter ι)] (h : Antitone f) :
    ∃ x, Tendsto f atTop (𝓝 x) := by
  obtain ⟨i⟩ := nonempty_of_neBot (atTop : Filter ι)
  have hc : CauchySeq f := SortMetric.cauchy (L := Lᵒᵈ) h (OrderTop.bddAbove _)
  exact cauchy_tendsto hc ((eventually_ge_atTop i).mono fun _ hij ↦ h hij)

end IicComplete
end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter
open scoped Topology DistRank

lemma hasDerivAt_of_sides {f : ℝ → ℝ} {t v : ℝ}
    (hl : HasDerivWithinAt f v (Iio t) t)
    (hr : HasDerivWithinAt f v (Ioi t) t) :
    HasDerivAt f v t := by
  have := hasDerivWithinAt_iff_tendsto_slope.mp (hl.union hr)
  rw [hasDerivAt_iff_tendsto_slope]
  rwa [Iio_union_Ioi, sdiff_eq, inter_self] at this

lemma countable_not_diff {f : ℝ → ℝ} (h : ConvexOn ℝ univ f) :
    {x | ¬ DifferentiableAt ℝ f x}.Countable := by
  let a x := derivWithin f (Iio x) x
  let b x := derivWithin f (Ioi x) x
  have hi (x : ℝ) : x ∈ interior (univ : Set ℝ) := by simp
  have disj {x y} (hxy : x < y) : Disjoint (Ioo (a x) (b x)) (Ioo (a y) (b y)) := by
    refine disjoint_left.mpr fun z hz hz' ↦ hz.2.not_ge ?_
    exact (h.rightDeriv_le_slope_of_mem_interior (hi x) trivial hxy).trans
      ((h.slope_le_leftDeriv_of_mem_interior trivial (hi y) hxy).trans hz'.1.le)
  apply PairwiseDisjoint.countable_of_isOpen (s := fun x ↦ Ioo (a x) (b x))
  · intro x _ y _ ne
    rcases ne.lt_or_gt with l | g
    · exact disj l
    · exact (disj g).symm
  · exact fun _ _ ↦ isOpen_Ioo
  · intro x hx
    refine nonempty_Ioo.mpr ((h.leftDeriv_le_rightDeriv_of_mem_interior (hi x)).lt_of_ne fun he ↦ ?_)
    have hl := h.hasDerivWithinAt_leftDeriv_of_mem_interior (hi x)
    rw [he] at hl
    exact hx (hasDerivAt_of_sides hl
      (h.hasDerivWithinAt_rightDeriv_of_mem_interior (hi x))).differentiableAt

open MeasureTheory in
lemma dense_diff {f : ℝ → ℝ} (h : ConvexOn ℝ univ f) :
    Dense {x | DifferentiableAt ℝ f x} :=
  Measure.dense_of_ae (μ := volume) (ae_iff.mpr ((countable_not_diff h).measure_zero volume))

lemma tendsto_second_diff {f : ℝ → ℝ} {t : ℝ} (hd : DifferentiableAt ℝ f t) :
    Tendsto (fun a ↦ (f (t+a) + f (t-a) - 2*f t) / a) (𝓝[>] 0) (𝓝 0) := by
  have hs := hd.hasDerivAt.tendsto_slope_zero
  have hn : Tendsto Neg.neg (𝓝[>] (0 : ℝ)) (𝓝[<] 0) := by simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
  have h := (hs.mono_left (nhdsGT_le_nhdsNE _)).sub ((hs.mono_left (nhdsLT_le_nhdsNE _)).comp hn)
  rw [sub_self] at h
  refine h.congr fun a ↦ ?_
  simp only [Function.comp_apply, inv_neg, smul_eq_mul, sub_eq_add_neg]
  ring

lemma exists_small_second_diff {f : ℝ → ℝ} {t : ℝ} (hd : DifferentiableAt ℝ f t) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ f (t+a) + f (t-a) - 2*f t < a * ε :=
  let ⟨a, he, hp⟩ := (((tendsto_second_diff hd).eventually (gt_mem_nhds hε)).and
    (eventually_mem_nhdsWithin)).exists
  ⟨a, hp, (div_lt_iff₀' hp).mp he⟩

namespace Deg

variable {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
variable {D : Deg L ℝ} {x y : L} {s t : ℝ}

lemma Feasible.exists_seq_score_tendsto (h : D.Feasible) (t : ℝ) :
    ∃ u : ℕ → L, (∀ n, D.Reg (u n)) ∧ Tendsto (fun n ↦ D.score t (u n)) atTop (𝓝 (D.H t)) := by
  have ne : (D.score t '' {x | D.Reg x}).Nonempty := Nonempty.image _ h.nonempty
  have bd : BddAbove (D.score t '' {x | D.Reg x}) := by
    refine ⟨D.H t, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact h.score_le_H t hz
  obtain ⟨v, _, hv, hv'⟩ := exists_seq_tendsto_sSup ne bd
  choose u hu eq using hv'
  exact ⟨u, hu, hv.congr fun n ↦ (eq n).symm⟩

lemma Sortable.stable (h : D.Sortable) (hd : DifferentiableAt ℝ D.H t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x y⦄, D.Reg x → D.Reg y →
      D.H t - D.score t x ≤ δ → D.H t - D.score t y ≤ δ → d1 x y < ε := by
  obtain ⟨a, ha, hlt⟩ := exists_small_second_diff hd (half_pos hε)
  refine ⟨a * ε / 4, by positivity, fun x y hx hy h1 h2 ↦ (mul_lt_mul_iff_right₀ ha).mp ?_⟩
  linear_combination h.d1_le hx hy t a + hlt + h1 + h2

lemma Sortable.opt_unique [Strict L] (h : D.Sortable) (hd : DifferentiableAt ℝ D.H t)
    (hx : D.Opt t x) (hy : D.Opt t y) : x = y := by
  refine d1_eq_zero.mp ((le_of_forall_gt_imp_ge_of_dense ?_).antisymm (d1_nonneg ..))
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := h.stable hd hε
  exact (hs hx.1 hy.1 (by simpa [hx.2] using hδ.le) (by simpa [hy.2] using hδ.le)).le

variable [MetricSpace L] [DistRank L] [IicComplete L]

namespace ClosedLaw
variable (h : D.ClosedLaw)
include h

private lemma exists_opt_diff (hd : DifferentiableAt ℝ D.H t) : ∃ x, D.Opt t x := by
  obtain ⟨u, hu, tu⟩ := h.exists_seq_score_tendsto t
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hs⟩ := h.stable hd hε
    have he : ∀ᶠ n in atTop, D.H t - D.score t (u n) ≤ δ := by
      have td := (tendsto_const_nhds (x := D.H t)).sub tu
      rw [sub_self] at td
      exact td.eventually (ge_mem_nhds hδ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    exact ⟨N, fun m hm n hn ↦ by rw [DistRank.eq]; exact hs (hu m) (hu n) (hN m hm) (hN n hn)⟩
  obtain ⟨b, hb⟩ := h.host
  obtain ⟨x, tx⟩ := IicComplete.cauchy_tendsto hc (Eventually.of_forall fun n ↦ hb (hu n))
  exact ⟨x, h.opt_limit tx tendsto_const_nhds (Eventually.of_forall hu) tu⟩

private lemma hi_spec (t : ℝ) :
    D.Opt t (D.hi t) ∧
    (∀ y, D.Opt t y → y ≤ D.hi t) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[<] t, ∀ y, D.Opt s y → dist y (D.hi t) < ε) := by
  obtain ⟨s, hs, hsd, ts⟩ := (dense_diff h.convexOn_H).exists_seq_strictMono_tendsto t
  choose u hu using fun n ↦ h.exists_opt_diff (hsd n).2
  have mono : Antitone u := antitone_iff_forall_lt.mpr fun _ _ l ↦
    h.opt_le (hu _) (hu _) (hs l)
  obtain ⟨x, tx⟩ := IicComplete.antitone mono
  have hx : D.Opt t x := h.isClosed_opt.mem_of_tendsto
    (ts.prodMk_nhds tx) (Eventually.of_forall hu)
  have hi (y) (hy : D.Opt t y) : y ≤ x :=
    ge_of_tendsto' tx fun n ↦ h.opt_le (hu n) hy (hsd n).1
  have he : D.Opt t (D.hi t) ∧ ∀ y, D.Opt t y → len y ≤ len (D.hi t) := by
    apply Classical.epsilon_spec (p := fun x ↦ D.Opt t x ∧ ∀ y, D.Opt t y → len y ≤ len x)
    exact ⟨x, hx, fun y hy ↦ len_mono (hi y hy)⟩
  have eq : D.hi t = x :=
    eq_of_len_eq (hi _ he.1) ((len_mono (hi _ he.1)).antisymm (he.2 x hx))
  rw [eq]
  refine ⟨hx, hi, fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp tx ε hε).exists
  rw [eventually_nhdsWithin_iff]
  filter_upwards [lt_mem_nhds (show s n < t from (hsd n).1)] with r hr hrt y hy
  rw [dist_comm] at hn ⊢
  exact (dist_mono_left (h.opt_le hy hx hrt) (h.opt_le (hu n) hy hr)).trans_lt hn

private lemma lo_spec (t : ℝ) :
    D.Opt t (D.lo t) ∧
    (∀ y, D.Opt t y → D.lo t ≤ y) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] t, ∀ y, D.Opt s y → dist y (D.lo t) < ε) := by
  obtain ⟨s, hs, hsd, ts⟩ := (dense_diff h.convexOn_H).exists_seq_strictAnti_tendsto t
  choose u hu using fun n ↦ h.exists_opt_diff (hsd n).2
  have mono : Monotone u := monotone_iff_forall_lt.mpr fun _ _ l ↦
    h.opt_le (hu _) (hu _) (hs l)
  obtain ⟨b, hb⟩ := h.host
  have bd : BddAbove (range u) := ⟨b, by rintro _ ⟨n, rfl⟩; exact hb (hu n).1⟩
  obtain ⟨x, tx⟩ := IicComplete.monotone mono bd
  have hx : D.Opt t x := h.isClosed_opt.mem_of_tendsto
    (ts.prodMk_nhds tx) (Eventually.of_forall hu)
  have lo (y) (hy : D.Opt t y) : x ≤ y :=
    le_of_tendsto' tx fun n ↦ h.opt_le hy (hu n) (hsd n).1
  have he : D.Opt t (D.lo t) ∧ ∀ y, D.Opt t y → len (D.lo t) ≤ len y := by
    apply Classical.epsilon_spec (p := fun x ↦ D.Opt t x ∧ ∀ y, D.Opt t y → len x ≤ len y)
    exact ⟨x, hx, fun y hy ↦ len_mono (lo y hy)⟩
  have eq : D.lo t = x :=
    (eq_of_len_eq (lo _ he.1) ((len_mono (lo _ he.1)).antisymm (he.2 x hx))).symm
  rw [eq]
  refine ⟨hx, lo, fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp tx ε hε).exists
  rw [eventually_nhdsWithin_iff]
  filter_upwards [gt_mem_nhds (show t < s n from (hsd n).1)] with r hr hrt y hy
  exact (dist_mono_right (h.opt_le hy (hu n) hr) (h.opt_le hx hy hrt)).trans_lt hn

lemma hi_opt (t : ℝ) : D.Opt t (D.hi t) := (h.hi_spec t).1
lemma lo_opt (t : ℝ) : D.Opt t (D.lo t) := (h.lo_spec t).1
lemma hi_reg (t : ℝ) : D.Reg (D.hi t) := (h.hi_opt t).1
lemma lo_reg (t : ℝ) : D.Reg (D.lo t) := (h.lo_opt t).1

lemma le_hi (hx : D.Opt t x) : x ≤ D.hi t := (h.hi_spec t).2.1 x hx
lemma lo_le (hx : D.Opt t x) : D.lo t ≤ x := (h.lo_spec t).2.1 x hx
lemma lo_le_hi (t : ℝ) : D.lo t ≤ D.hi t := h.lo_le (h.hi_opt t)
lemma lo_hi (hst : s < t) : D.hi t ≤ D.lo s := h.opt_le (h.lo_opt s) (h.hi_opt t) hst

lemma antitone_hi : Antitone D.hi :=
  antitone_iff_forall_lt.mpr fun _ _ hst ↦ (h.lo_hi hst).trans (h.lo_le_hi _)
lemma antitone_lo : Antitone D.lo :=
  antitone_iff_forall_lt.mpr fun _ _ hst ↦ (h.lo_le_hi _).trans (h.lo_hi hst)

variable {ι : Type*} {l : Filter ι} {z : ι → ℝ} {p : ι → L}

lemma opt_left (tz : Tendsto z l (𝓝[<] t)) (hp : ∀ᶠ i in l, D.Opt (z i) (p i)) :
    Tendsto p l (𝓝 (D.hi t)) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦ ((tz.eventually ((h.hi_spec t).2.2 ε hε)).and hp).mono
    fun _ h ↦ h.1 _ h.2

lemma opt_right (tz : Tendsto z l (𝓝[>] t)) (hp : ∀ᶠ i in l, D.Opt (z i) (p i)) :
    Tendsto p l (𝓝 (D.lo t)) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦ ((tz.eventually ((h.lo_spec t).2.2 ε hε)).and hp).mono
    fun _ h ↦ h.1 _ h.2

lemma hi_left (t : ℝ) : Tendsto D.hi (𝓝[<] t) (𝓝 (D.hi t)) :=
  h.opt_left tendsto_id (Eventually.of_forall h.hi_opt)
lemma hi_right (t : ℝ) : Tendsto D.hi (𝓝[>] t) (𝓝 (D.lo t)) :=
  h.opt_right tendsto_id (Eventually.of_forall h.hi_opt)
lemma lo_left (t : ℝ) : Tendsto D.lo (𝓝[<] t) (𝓝 (D.hi t)) :=
  h.opt_left tendsto_id (Eventually.of_forall h.lo_opt)
lemma lo_right (t : ℝ) : Tendsto D.lo (𝓝[>] t) (𝓝 (D.lo t)) :=
  h.opt_right tendsto_id (Eventually.of_forall h.lo_opt)

lemma secant_bounds (hst : s < t) :
    len (D.hi t) ≤ (D.H s - D.H t)/(t-s) ∧ (D.H s - D.H t)/(t-s) ≤ len (D.lo s) := by
  rw [le_div_iff₀' (sub_pos.mpr hst), div_le_iff₀' (sub_pos.mpr hst)]
  constructor
  · linear_combination h.tangent_of_opt (h.hi_opt t) s
  · linear_combination h.tangent_of_opt (h.lo_opt s) t

lemma H_secant_left (t : ℝ) :
    Tendsto (fun s ↦ (D.H s - D.H t)/(t-s)) (𝓝[<] t) (𝓝 (len (D.hi t))) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.lo_left t).len
  · exact eventually_mem_nhdsWithin.mono fun _ hst ↦ (h.secant_bounds hst).1
  · exact eventually_mem_nhdsWithin.mono fun _ hst ↦ (h.secant_bounds hst).2

lemma H_secant_right (t : ℝ) :
    Tendsto (fun s ↦ (D.H t - D.H s)/(s-t)) (𝓝[>] t) (𝓝 (len (D.lo t))) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.hi_right t).len tendsto_const_nhds
  · exact eventually_mem_nhdsWithin.mono fun _ hst ↦ (h.secant_bounds hst).1
  · exact eventually_mem_nhdsWithin.mono fun _ hst ↦ (h.secant_bounds hst).2

lemma hasDerivWithinAt_H_left (t : ℝ) :
    HasDerivWithinAt D.H (-len (D.hi t)) (Iio t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply Tendsto.mono_left _ (nhdsWithin_mono t sdiff_subset)
  exact (h.H_secant_left t).neg.congr fun s ↦ by rw [slope_def_field, ← div_neg, neg_sub]

lemma hasDerivWithinAt_H_right (t : ℝ) :
    HasDerivWithinAt D.H (-len (D.lo t)) (Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply Tendsto.mono_left _ (nhdsWithin_mono t sdiff_subset)
  exact (h.H_secant_right t).neg.congr fun s ↦ by rw [slope_def_field, ← neg_div, neg_sub]

lemma differentiableAt_H_iff : DifferentiableAt ℝ D.H t ↔ D.hi t = D.lo t := by
  refine ⟨fun hd ↦ h.opt_unique hd (h.hi_opt t) (h.lo_opt t), fun he ↦ ?_⟩
  have hl := h.hasDerivWithinAt_H_left t
  rw [he] at hl
  exact (hasDerivAt_of_sides hl (h.hasDerivWithinAt_H_right t)).differentiableAt

lemma hasDerivAt_H (hd : DifferentiableAt ℝ D.H t) (hx : D.Opt t x) :
    HasDerivAt D.H (-len x) t := by
  have hl := h.hasDerivWithinAt_H_left t
  have hr := h.hasDerivWithinAt_H_right t
  rw [h.opt_unique hd (h.hi_opt t) hx] at hl
  rw [h.opt_unique hd (h.lo_opt t) hx] at hr
  exact hasDerivAt_of_sides hl hr

end ClosedLaw

namespace Good
variable (h : D.Good)
include h

lemma hi_opt (t : ℝ) : D.Opt t (D.hi t) :=
  h.closedLaw.hi_opt t

lemma lo_opt (t : ℝ) : D.Opt t (D.lo t) :=
  h.closedLaw.lo_opt t

lemma hi_reg (t : ℝ) : D.Reg (D.hi t) :=
  h.closedLaw.hi_reg t

lemma lo_reg (t : ℝ) : D.Reg (D.lo t) :=
  h.closedLaw.lo_reg t

lemma le_hi (hx : D.Opt t x) : x ≤ D.hi t :=
  h.closedLaw.le_hi hx

lemma lo_le (hx : D.Opt t x) : D.lo t ≤ x :=
  h.closedLaw.lo_le hx

lemma lo_le_hi (t : ℝ) : D.lo t ≤ D.hi t :=
  h.closedLaw.lo_le_hi t

lemma lo_hi (hst : s < t) : D.hi t ≤ D.lo s :=
  h.closedLaw.lo_hi hst

lemma antitone_hi : Antitone D.hi :=
  h.closedLaw.antitone_hi

lemma antitone_lo : Antitone D.lo :=
  h.closedLaw.antitone_lo

variable {ι : Type*} {l : Filter ι} {z : ι → ℝ} {p : ι → L}

lemma opt_left (tz : Tendsto z l (𝓝[<] t)) (hp : ∀ᶠ i in l, D.Opt (z i) (p i)) :
    Tendsto p l (𝓝 (D.hi t)) :=
  h.closedLaw.opt_left tz hp

lemma opt_right (tz : Tendsto z l (𝓝[>] t)) (hp : ∀ᶠ i in l, D.Opt (z i) (p i)) :
    Tendsto p l (𝓝 (D.lo t)) :=
  h.closedLaw.opt_right tz hp

lemma hi_left (t : ℝ) : Tendsto D.hi (𝓝[<] t) (𝓝 (D.hi t)) :=
  h.closedLaw.hi_left t

lemma hi_right (t : ℝ) : Tendsto D.hi (𝓝[>] t) (𝓝 (D.lo t)) :=
  h.closedLaw.hi_right t

lemma lo_left (t : ℝ) : Tendsto D.lo (𝓝[<] t) (𝓝 (D.hi t)) :=
  h.closedLaw.lo_left t

lemma lo_right (t : ℝ) : Tendsto D.lo (𝓝[>] t) (𝓝 (D.lo t)) :=
  h.closedLaw.lo_right t

lemma secant_bounds (hst : s < t) :
    len (D.hi t) ≤ (D.H s - D.H t)/(t-s) ∧ (D.H s - D.H t)/(t-s) ≤ len (D.lo s) :=
  h.closedLaw.secant_bounds hst

lemma H_secant_left (t : ℝ) :
    Tendsto (fun s ↦ (D.H s - D.H t)/(t-s)) (𝓝[<] t) (𝓝 (len (D.hi t))) :=
  h.closedLaw.H_secant_left t

lemma H_secant_right (t : ℝ) :
    Tendsto (fun s ↦ (D.H t - D.H s)/(s-t)) (𝓝[>] t) (𝓝 (len (D.lo t))) :=
  h.closedLaw.H_secant_right t

lemma hasDerivWithinAt_H_left (t : ℝ) :
    HasDerivWithinAt D.H (-len (D.hi t)) (Iio t) t :=
  h.closedLaw.hasDerivWithinAt_H_left t

lemma hasDerivWithinAt_H_right (t : ℝ) :
    HasDerivWithinAt D.H (-len (D.lo t)) (Ioi t) t :=
  h.closedLaw.hasDerivWithinAt_H_right t

lemma differentiableAt_H_iff : DifferentiableAt ℝ D.H t ↔ D.hi t = D.lo t :=
  h.closedLaw.differentiableAt_H_iff

lemma hasDerivAt_H (hd : DifferentiableAt ℝ D.H t) (hx : D.Opt t x) :
    HasDerivAt D.H (-len x) t :=
  h.closedLaw.hasDerivAt_H hd hx

end Good
end Deg
end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.Optimizer --- -/
namespace Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter
open scoped Topology DistRank

variable {L : Type*} [ValLat L] {D E : Deg L ℝ}
variable {x y : L} {s t : ℝ}

section Cone
variable [PseudoMetricSpace L] [DistRank L]

lemma Feasible.exists_cone_of_loc (h : D.Feasible) {c : ℝ}
    (loc : ∀ᶠ y in 𝓝 x, D.Reg y → D.deg y ≤ c) :
    ∃ K : ℝ, ∀ y, D.Reg y → D.deg y ≤ c + K * d1 y x := by
  obtain ⟨b, hb⟩ := h.bdd
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp loc
  let K := max 0 ((b-c)/r)
  have hk : 0 ≤ K := le_max_left ..
  refine ⟨K, fun y hy ↦ ?_⟩
  rw [← DistRank.eq]
  rcases lt_or_ge (dist y x) r with hl | hl
  · exact (hnear hl hy).trans (le_add_of_nonneg_right (mul_nonneg hk dist_nonneg))
  · have hc : b-c ≤ K*r := (div_le_iff₀ hr).mp (le_max_right ..)
    exact (hb hy).trans (sub_le_iff_le_add'.mp
      (hc.trans (mul_le_mul_of_nonneg_left hl hk)))

lemma RelativeLaw.exists_cone (h : D.RelativeLaw) (hx : D.Reg x) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ y, D.Reg y → D.deg y ≤ D.deg x + ε + K * d1 y x := by
  apply h.exists_cone_of_loc
  have loc := h.usc x hx _ (lt_add_of_pos_right _ hε)
  exact (eventually_nhdsWithin_iff.mp loc).mono fun _ h hy ↦ (h hy).le

end Cone

variable [OrderBot L] [LenZero L]

section Tail

variable [PseudoMetricSpace L] [DistRank L]

lemma RelativeLaw.H_tail_atTop (h : D.RelativeLaw) (hx : D.Reg x)
    (lo : ∀ ⦃y⦄, D.Reg y → x ≤ y) :
    Tendsto (fun t ↦ D.H t - D.score t x) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hl ↦ Eventually.of_forall fun t ↦
    hl.trans_le (sub_nonneg.mpr (h.score_le_H t hx)), fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := h.exists_cone hx (half_pos hε)
  filter_upwards [eventually_ge_atTop K] with t ht
  refine lt_of_le_of_lt (sub_le_iff_le_add'.mpr (h.H_le_iff.mpr fun y hy ↦ ?_)) (half_lt_self hε)
  rw [score, score]
  specialize hK y hy
  rw [d1_of_ge (lo hy)] at hK
  linear_combination hK + mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (len_mono (lo hy)))

lemma RelativeLaw.H_tail_atBot (h : D.RelativeLaw) (hx : D.Reg x)
    (hi : ∀ ⦃y⦄, D.Reg y → y ≤ x) :
    Tendsto (fun t ↦ D.H t - D.score t x) atBot (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hl ↦ Eventually.of_forall fun t ↦
    hl.trans_le (sub_nonneg.mpr (h.score_le_H t hx)), fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := h.exists_cone hx (half_pos hε)
  filter_upwards [eventually_le_atBot (-K)] with t ht
  refine lt_of_le_of_lt (sub_le_iff_le_add'.mpr (h.H_le_iff.mpr fun y hy ↦ ?_)) (half_lt_self hε)
  rw [score, score]
  specialize hK y hy
  rw [d1_of_le (hi hy)] at hK
  linear_combination hK + mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (len_mono (hi hy)))

lemma Good.H_tail (h : D.Good) : Tendsto D.H atTop (𝓝 0) := by
  simpa [score, h.deg_bot, LenZero.len_bot] using h.relativeLaw.H_tail_atTop h.bot (fun _ _ ↦ bot_le)

lemma FullOn.H_tail' (h : D.FullOn x) :
    Tendsto (fun t ↦ D.H t - D.score t x) atBot (𝓝 0) :=
  h.relativeLaw.H_tail_atBot h.top (fun _ ↦ h.le)

variable {ι : Type*} {l : Filter ι} {z : ι → ℝ} {p : ι → L}

lemma RelativeLaw.opt_atTop (h : D.RelativeLaw) (hx : D.Reg x)
    (lo : ∀ ⦃y⦄, D.Reg y → x ≤ y) (tz : Tendsto z l atTop)
    (hp : ∀ᶠ i in l, D.Opt (z i) (p i)) :
    Tendsto p l (𝓝 x) := by
  have tu : Tendsto (fun i ↦ z i - 1) l atTop := tendsto_atTop_add_const_right _ _ tz
  rw [DistRank.tendsto_iff]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ d1_nonneg ..) _
    ((h.H_tail_atTop hx lo).comp tu)
  filter_upwards [hp] with i hi
  rw [d1_of_ge (lo hi.1), Function.comp_apply]
  have k := h.score_le_H (z i) hx
  rw [score] at k ⊢
  linear_combination k + h.tangent_of_opt hi (z i - 1)

lemma RelativeLaw.opt_atBot (h : D.RelativeLaw) (hx : D.Reg x)
    (up : ∀ ⦃y⦄, D.Reg y → y ≤ x) (tz : Tendsto z l atBot)
    (hp : ∀ᶠ i in l, D.Opt (z i) (p i)) :
    Tendsto p l (𝓝 x) := by
  have tu : Tendsto (fun i ↦ z i + 1) l atBot := tendsto_atBot_add_const_right _ _ tz
  rw [DistRank.tendsto_iff]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ d1_nonneg ..) _
    ((h.H_tail_atBot hx up).comp tu)
  filter_upwards [hp] with i hi
  rw [d1_of_le (up hi.1), Function.comp_apply]
  have k := h.score_le_H (z i) hx
  rw [score] at k ⊢
  linear_combination k + h.tangent_of_opt hi (z i + 1)

end Tail

section
variable [MetricSpace L] [DistRank L] [IicComplete L]

lemma Good.tendsto_hi (h : D.Good) : Tendsto D.hi atTop (𝓝 ⊥) :=
  h.relativeLaw.opt_atTop h.bot (fun _ _ ↦ bot_le) tendsto_id (Eventually.of_forall h.hi_opt)

lemma Good.tendsto_lo (h : D.Good) : Tendsto D.lo atTop (𝓝 ⊥) :=
  h.relativeLaw.opt_atTop h.bot (fun _ _ ↦ bot_le) tendsto_id (Eventually.of_forall h.lo_opt)

lemma FullOn.tendsto_hi' (h : D.FullOn x) : Tendsto D.hi atBot (𝓝 x) :=
  h.relativeLaw.opt_atBot h.top (fun _ ↦ h.le) tendsto_id (Eventually.of_forall h.hi_opt)

lemma FullOn.tendsto_lo' (h : D.FullOn x) : Tendsto D.lo atBot (𝓝 x) :=
  h.relativeLaw.opt_atBot h.top (fun _ ↦ h.le) tendsto_id (Eventually.of_forall h.lo_opt)

end

 
structure SortLe (D E : Deg L ℝ) (b : ℝ) : Prop where
  inf {x y : L} : D.Reg x → E.Reg y → D.Reg (x ⊓ y)
  sup {x y : L} : D.Reg x → E.Reg y → E.Reg (x ⊔ y)
  le {x y : L} : D.Reg x → E.Reg y →
    D.deg x + E.deg y + b * gap x y ≤ D.deg (x ⊓ y) + E.deg (x ⊔ y)

variable {b l u : ℝ}

namespace SortLe

section
omit [OrderBot L] [LenZero L]

lemma refl (h : D.Sortable) : D.SortLe D 0 where
  inf := h.inf
  sup := h.sup
  le hx hy := by simpa using h.supermod hx hy

lemma of_increment (hd : D.Sortable) (e : ∀ x, D.Reg x ↔ E.Reg x)
    (inc : ∀ ⦃x y⦄, D.Reg x → D.Reg y → x ≤ y →
      b * (len y - len x) ≤ E.deg y - D.deg y - (E.deg x - D.deg x)) :
    D.SortLe E b where
  inf hx hy := hd.inf hx ((e _).mpr hy)
  sup hx hy := (e _).mp (hd.sup hx ((e _).mpr hy))
  le {x y} hx hy := by
    rw [← e y] at hy
    rw [gap_eq_sup]
    linear_combination hd.supermod hx hy + inc hy (hd.sup hx hy) le_sup_right

variable (h : D.SortLe E b)
include h

lemma mono {a : ℝ} (hab : a ≤ b) : D.SortLe E a where
  inf := h.inf
  sup := h.sup
  le hx hy := (add_le_add le_rfl (mul_le_mul_of_nonneg_right hab (gap_nonneg ..))).trans (h.le hx hy)

lemma restrict {p q : L → Prop}
    (inf : ∀ x y, p x → q y → p (x ⊓ y))
    (sup : ∀ x y, p x → q y → q (x ⊔ y)) :
    (D.restrict p).SortLe (E.restrict q) b where
  inf hx hy := ⟨h.inf hx.1 hy.1, inf _ _ hx.2 hy.2⟩
  sup hx hy := ⟨h.sup hx.1 hy.1, sup _ _ hx.2 hy.2⟩
  le hx hy := h.le hx.1 hy.1

lemma restrict_le {a c : L} (le : a ≤ c) :
    (D.restrict (· ≤ a)).SortLe (E.restrict (· ≤ c)) b :=
  h.restrict (fun _ _ hx _ ↦ inf_le_left.trans hx) (fun _ _ hx hy ↦ sup_le (hx.trans le) hy)

lemma restrict_ge {a c : L} (le : a ≤ c) :
    (D.restrict (a ≤ ·)).SortLe (E.restrict (c ≤ ·)) b :=
  h.restrict (fun _ _ hx hy ↦ le_inf hx (le.trans hy)) (fun _ _ _ hy ↦ hy.trans le_sup_right)

lemma restrict_Icc {a c a' c' : L} (ha : a ≤ a') (hc : c ≤ c') :
    (D.restrict (· ∈ Icc a c)).SortLe (E.restrict (· ∈ Icc a' c')) b :=
  h.restrict (fun _ _ hx hy ↦ ⟨le_inf hx.1 (ha.trans hy.1), inf_le_left.trans hx.2⟩)
    (fun _ _ hx hy ↦ ⟨hy.1.trans le_sup_right, sup_le (hx.2.trans hc) hy.2⟩)

lemma sort (hx : D.Reg x) (hy : E.Reg y) (s t : ℝ) :
    D.score s x + E.score t y + (s+b-t) * gap x y ≤
      D.score s (x ⊓ y) + E.score t (x ⊔ y) := by
  unfold score
  have hg : gap x y = len x - len (x ⊓ y) := rfl
  linear_combination h.le hx hy + s * hg
    - t * gap_eq_sup x y

lemma sort_strikes (hx : D.Reg x) (hy : E.Reg y) (hst : s ≤ t) :
    D.score s x + E.score (t+b) y ≤ D.score t (x ⊓ y) + E.score (s+b) (x ⊔ y) := by
  have hh := mul_nonneg (sub_nonneg.mpr hst)
    (sub_nonneg.mpr (len_mono (show x ⊓ y ≤ y from inf_le_right)))
  unfold score
  linear_combination h.le hx hy + hh + s * len_val x y - b * gap_eq_sup x y

end

section
variable (h : D.SortLe E b) (hd : D.Feasible) (he : E.Feasible)
include h hd he

lemma gap_le (hx : D.Reg x) (hy : E.Reg y) (s t : ℝ) :
    (s+b-t) * gap x y ≤ D.H s - D.score s x + (E.H t - E.score t y) := by
  linear_combination h.sort hx hy s t + hd.score_le_H s (h.inf hx hy)
    + he.score_le_H t (h.sup hx hy)

lemma opt (hx : D.Opt s x) (hy : E.Opt t y) (le : t ≤ s+b) :
    D.Opt s (x ⊓ y) ∧ E.Opt t (x ⊔ y) := by
  have hi := h.inf hx.1 hy.1
  have hs := h.sup hx.1 hy.1
  have si := hd.score_le_H s hi
  have ss := he.score_le_H t hs
  have k := (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr le) (gap_nonneg x y))).trans (h.sort hx.1 hy.1 s t)
  rw [hx.2, hy.2] at k
  refine ⟨⟨hi, si.antisymm ?_⟩, ⟨hs, ss.antisymm ?_⟩⟩
  · linear_combination k + ss
  · linear_combination k + si

lemma opt_le [Strict L] (hx : D.Opt s x) (hy : E.Opt t y) (lt : t < s+b) : x ≤ y := by
  have k := h.gap_le hd he hx.1 hy.1 s t
  rw [hx.2, hy.2, sub_self, sub_self, zero_add] at k
  exact gap_eq_zero.mp ((nonpos_of_mul_nonpos_right k (sub_pos.mpr lt)).antisymm (gap_nonneg ..))

lemma antitone_sub_H : Antitone (fun t ↦ E.H (t+b) - D.H t) := by
  intro s t hst
  change _ - _ ≤ _ - _
  rw [sub_le_iff_le_add, sub_add_eq_add_sub, he.H_le_iff]
  intro y hy
  rw [le_sub_comm, hd.H_le_iff]
  intro x hx
  linear_combination h.sort_strikes hx hy hst + hd.score_le_H t (h.inf hx hy)
    + he.score_le_H (s+b) (h.sup hx hy)

end

variable [MetricSpace L] [DistRank L] [IicComplete L]
variable (h : D.SortLe E b)
include h

lemma le_hi (hd : D.Feasible) (he : E.ClosedLaw) (hx : D.Opt s x) (le : t ≤ s+b) :
    x ≤ E.hi t :=
  le_sup_left.trans (he.le_hi (h.opt hd he.toFeasible hx (he.hi_opt t) le).2)

lemma lo_le (hd : D.ClosedLaw) (he : E.Feasible) (hy : E.Opt t y) (le : t ≤ s+b) :
    D.lo s ≤ y :=
  (hd.lo_le (h.opt hd.toFeasible he (hd.lo_opt s) hy le).1).trans inf_le_right

lemma hi (hd : D.ClosedLaw) (he : E.ClosedLaw) (le : t ≤ s+b) :
    D.hi s ≤ E.hi t :=
  h.le_hi hd.toFeasible he (hd.hi_opt s) le

lemma lo (hd : D.ClosedLaw) (he : E.ClosedLaw) (le : t ≤ s+b) :
    D.lo s ≤ E.lo t :=
  h.lo_le hd he.toFeasible (he.lo_opt t) le

end SortLe

namespace Increment

lemma symm {M : Type*} [LE M] [Len M] {D E : Deg M ℝ} (h : D.Increment E l u) :
    E.Increment D (-u) (-l) where
  iff x := (h.iff x).symm
  lower hx hy le := by
    linear_combination h.upper ((h.iff _).mpr hx) ((h.iff _).mpr hy) le
  upper hx hy le := by
    linear_combination h.lower ((h.iff _).mpr hx) ((h.iff _).mpr hy) le

variable (h : D.Increment E l u)
include h

omit [OrderBot L] [LenZero L] in
lemma sortLe (hd : D.Sortable) : D.SortLe E l :=
  SortLe.of_increment hd h.iff fun _ _ ↦ h.lower

variable [MetricSpace L] [DistRank L] [IicComplete L]

lemma hi (hd : D.Good) (he : E.Good) (t : ℝ) :
    D.hi t ≤ E.hi (t+l) ∧ E.hi (t+u) ≤ D.hi t :=
  ⟨(h.sortLe hd.sortable).hi hd.closedLaw he.closedLaw le_rfl,
   (h.symm.sortLe he.sortable).hi he.closedLaw hd.closedLaw (by simp)⟩

lemma lo (hd : D.Good) (he : E.Good) (t : ℝ) :
    D.lo t ≤ E.lo (t+l) ∧ E.lo (t+u) ≤ D.lo t :=
  ⟨(h.sortLe hd.sortable).lo hd.closedLaw he.closedLaw le_rfl,
   (h.symm.sortLe he.sortable).lo he.closedLaw hd.closedLaw (by simp)⟩

end Increment

variable [MetricSpace L] [DistRank L] [IicComplete L]

lemma Good.H_zero_iff (h : D.Good) : D.H t = 0 ↔ D.lo t = ⊥ := by
  have hb : D.score t ⊥ = 0 := by simp [score, h.deg_bot, LenZero.len_bot]
  refine ⟨fun he ↦ bot_unique (h.lo_le ⟨h.bot, hb.trans he.symm⟩), fun he ↦ ?_⟩
  rw [← (h.lo_opt t).2, he, hb]

lemma FullOn.H_eq_score_iff (h : D.FullOn x) :
    D.H t = D.score t x ↔ D.hi t = x :=
  ⟨fun he ↦ (h.le (h.hi_reg _)).antisymm (h.le_hi ⟨h.top, he.symm⟩),
    fun he ↦ by rw [← (h.hi_opt t).2, he]⟩

lemma ClosedLaw.le_hi_of_score (h : D.ClosedLaw) (hx : D.Reg x)
    (hu : ∀ y, D.Reg y → y ≤ x → D.score t y ≤ D.score t x) : x ≤ D.hi t := by
  have hy := h.hi_opt t
  have s := h.sup hx hy.1
  refine le_sup_left.trans (h.le_hi ⟨s, (h.score_le_H t s).antisymm ?_⟩)
  linear_combination h.score_supermod hx hy.1 t + hu _ (h.inf hx hy.1) inf_le_left - hy.2

lemma ClosedLaw.lo_le_of_score (h : D.ClosedLaw) (hx : D.Reg x)
    (hu : ∀ y, D.Reg y → x ≤ y → D.score t y ≤ D.score t x) : D.lo t ≤ x := by
  have hy := h.lo_opt t
  have i := h.inf hx hy.1
  refine (h.lo_le ⟨i, (h.score_le_H t i).antisymm ?_⟩).trans inf_le_left
  linear_combination h.score_supermod hx hy.1 t + hu _ (h.sup hx hy.1) le_sup_left - hy.2

lemma Good.le_hi_of_score (h : D.Good) (hx : D.Reg x)
    (hu : ∀ y, D.Reg y → y ≤ x → D.score t y ≤ D.score t x) : x ≤ D.hi t :=
  h.closedLaw.le_hi_of_score hx hu

lemma Good.lo_le_of_score (h : D.Good) (hx : D.Reg x)
    (hu : ∀ y, D.Reg y → x ≤ y → D.score t y ≤ D.score t x) : D.lo t ≤ x :=
  h.closedLaw.lo_le_of_score hx hu

end Conjectures.Bsd.SeedC03.Deg

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope --- -/
namespace Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Set Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {L : Type*} {D : Deg L ℝ} {u x : L} {t : ℝ}

lemma slope_eq [Len L] {a : SLaw} (h : ∀ t, D.H t = a.call t) : D.slope = a :=
  have ex : ∃ b : SLaw, b.call = D.H := ⟨a, (funext h).symm⟩
  SLaw.call_ext fun t => (congrFun (Classical.epsilon_spec ex) t).trans (h t)

lemma slope_congr {M : Type*} [Len L] [Len M] {E : Deg M ℝ}
    (h : ∀ t, D.H t = E.H t) : D.slope = E.slope := by
  rw [slope, slope, funext h]

variable [ValLat L] [OrderBot L] [LenZero L]

lemma Feasible.monotone_sub (h : D.Feasible) (le : ∀ ⦃x⦄, D.Reg x → len x ≤ len u) :
    Monotone (fun t => D.H t - D.score t u) := by
  intro s t st
  dsimp only
  rw [sub_le_iff_le_add, h.H_le_iff]
  intro x hx
  have p := h.score_le_H t hx
  unfold score at p ⊢
  linear_combination p + mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr (le hx))

open scoped Topology in
lemma Feasible.slope_law (h : D.Feasible) (hu : D.Reg u)
    (le : ∀ ⦃x⦄, D.Reg x → x ≤ u)
    (ct : Tendsto D.H atTop (𝓝 0))
    (pt : Tendsto (fun t => D.H t - D.score t u) atBot (𝓝 0)) :
    (∀ t, D.slope.call t = D.H t) ∧
    (∀ t, D.slope.put t = D.H t - D.score t u) ∧
    D.slope.mass = len u ∧ D.slope.moment = D.deg u := by
  have cp (t) : 0 ≤ D.H t :=
    le_of_tendsto ct ((eventually_ge_atTop t).mono fun _ le => h.antitone_H le)
  have e (t : ℝ) : D.H t - (D.H t - D.score t u) = D.deg u - len u * t := by
    unfold score; ring
  obtain ⟨a, hc, hp, hm, hm'⟩ :=
    SLaw.exists_law (P := fun t => D.H t - D.score t u)
      (LenZero.nonneg u) cp
      (fun t => sub_nonneg.mpr (h.score_le_H t hu))
      h.antitone_H (h.monotone_sub (fun _ hx => len_mono (le hx)))
      e h.convexOn_H ct pt
  rw [slope_eq (fun t => congrFun hc.symm t)]
  exact ⟨congrFun hc, congrFun hp, hm, hm'⟩

variable [PseudoMetricSpace L] [DistRank L]

lemma RelativeLaw.slope_data (h : D.RelativeLaw) (hb : D.Reg ⊥)
    (db : D.deg ⊥ = 0) (hu : D.Reg u) (le : ∀ ⦃x⦄, D.Reg x → x ≤ u) :
    (∀ t, D.slope.call t = D.H t) ∧
    (∀ t, D.slope.put t = D.H t - D.score t u) ∧
    D.slope.mass = len u ∧ D.slope.moment = D.deg u := by
  apply h.slope_law hu le _ (h.H_tail_atBot hu le)
  simpa [score, db, LenZero.len_bot] using h.H_tail_atTop hb (fun _ _ => bot_le)

namespace FullOn
variable (h : D.FullOn u)
include h

private lemma data :
    (∀ t, D.slope.call t = D.H t) ∧
    (∀ t, D.slope.put t = D.H t - D.score t u) ∧
    D.slope.mass = len u ∧ D.slope.moment = D.deg u :=
  h.relativeLaw.slope_data h.bot h.deg_bot h.top (fun _ => h.le)

lemma call (t) : D.slope.call t = D.H t := h.data.1 t

lemma put (t) : D.slope.put t = D.H t - D.score t u := h.data.2.1 t

lemma mass : D.slope.mass = len u := h.data.2.2.1

lemma moment : D.slope.moment = D.deg u := h.data.2.2.2

lemma lower_iff_opt : D.slope.Lower t ↔ D.Opt t u := by
  rw [SLaw.lower_iff, h.put, sub_eq_zero, eq_comm, Opt, and_iff_right h.top]

lemma upper_iff_opt : D.slope.Upper t ↔ D.Opt t ⊥ := by
  rw [SLaw.upper_iff, h.call, Opt, and_iff_right h.bot, score, LenZero.len_bot,
    h.deg_bot, mul_zero, sub_zero, eq_comm]

lemma lower_iff :
    D.slope.Lower t ↔
      ∀ ⦃x⦄, D.Reg x → t * (len u - len x) ≤ D.deg u - D.deg x := by
  rw [SLaw.lower_iff, eq_comm, ← (D.slope.put_nonneg t).ge_iff_eq, h.put, sub_nonpos,
    h.feasible.H_le_iff]
  refine forall_congr' fun _ => imp_congr_right fun _ => ?_
  unfold score
  constructor <;> intro k <;> linarith

lemma upper_iff :
    D.slope.Upper t ↔ ∀ ⦃x⦄, D.Reg x → D.deg x ≤ t * len x := by
  rw [SLaw.upper_iff, h.call, eq_comm, ← (h.H_nonneg t).ge_iff_eq, h.feasible.H_le_iff]
  simp [score]

end FullOn
end Conjectures.Bsd.SeedC03.Deg

end
