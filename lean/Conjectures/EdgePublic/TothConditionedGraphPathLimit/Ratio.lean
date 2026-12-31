import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Mixture
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Delay

noncomputable section
namespace GPath
open GPathBridge MeasureTheory Topology Filter TothPTL

variable {d r m : ℕ}

private lemma scaled_error (hd : 3 ≤ d) (m r : ℕ) (C : ℝ) :
    Tendsto (fun β : ℝ => multiplier d r β * (C * β^(-((r:ℝ)*((d:ℝ)/2))-saving d m)))
      atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (saving_pos hd m)).const_mul C
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
  rw [multiplier,mul_left_comm, ← Real.rpow_add hβ, ← add_sub_assoc, add_neg_cancel,
    zero_sub]

theorem scaled_argument (hd : 3 ≤ d) (R : RWData d)
    {κ : Measure (W d)} [IsProbabilityMeasure κ] (hκ : IsBridge κ)
    {s : ℕ → Scene d r} (hv : ∀ n, (s n).Valid)
    (hb : Tendsto (fun n => (s n).β) atTop atTop)
    (hh : ∀ n, (s n).h = delay d m (s n).β)
    {z : Fin r → Y d} (hz : ∀ i a, Tendsto (fun n => (s n).off i a) atTop (𝓝 (z i a)))
    (T : ℕ → Finset (Lat d)) (hT : ∀ n, (T n).card = m)
    (ha : ∀ n, Function.Injective (s n).a) (he : ∀ n, Function.Injective (s n).b)
    (hab : ∀ n i, (s n).a i ∈ T n ∧ (s n).b i ∈ T n)
    {F : J r → U d r → ℝ} (hF : ∀ j, Test (F j)) :
    Tendsto (fun n => multiplier d r (s n).β * (s n).arg (T n) F)
      atTop (𝓝 (normal d r * target (Multi.joint r κ) z F)) := by
  have hh' : Tendsto (fun n => (s n).h/(s n).β) atTop (𝓝 0) := by
    simp_rw [hh]
    exact (delay_ratio hd m).comp hb
  have hm := mixture_limit hd R hκ hF hv hb hh' hz
  obtain ⟨C,b,_,_,ht⟩ := tv hd m
  have hdiff : Tendsto (fun n => multiplier d r (s n).β *
      ((s n).arg (T n) F - mean (s n) R F)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((scaled_error hd m r C).comp hb)
    filter_upwards [hb.eventually (eventually_ge_atTop b)] with n hn
    have hp : 0 < (s n).β := zero_lt_one.trans_le (hv n).1
    have hn' : 0 ≤ multiplier d r (s n).β := by unfold multiplier; positivity
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hn']
    exact mul_le_mul_of_nonneg_left
      (ht (s n) (hv n) hn (hh n) (T n) (hT n) (ha n) (he n) (hab n) R F hF) hn'
  simpa only [Pi.add_apply,mul_sub,sub_add_cancel,zero_add] using hdiff.add hm

def result (κ : Measure (U d r)) (z : Fin r → Y d) (F : J r → U d r → ℝ) :=
  target κ z F / ∑' j, weight z j

theorem ratio (hd : 3 ≤ d) {κ : Measure (W d)} [IsProbabilityMeasure κ] (hκ : IsBridge κ)
    {s : ℕ → Scene d r} (hv : ∀ n, (s n).Valid)
    (hb : Tendsto (fun n => (s n).β) atTop atTop)
    (hh : ∀ n, (s n).h = delay d m (s n).β)
    {z : Fin r → Y d} (hz : ∀ i a, Tendsto (fun n => (s n).off i a) atTop (𝓝 (z i a)))
    (T : ℕ → Finset (Lat d)) (hT : ∀ n, (T n).card = m)
    (ha : ∀ n, Function.Injective (s n).a) (he : ∀ n, Function.Injective (s n).b)
    (hab : ∀ n i, (s n).a i ∈ T n ∧ (s n).b i ∈ T n)
    {F : J r → U d r → ℝ} (hF : ∀ j, Test (F j)) :
    (∀ᶠ n in atTop, 0 < (s n).mass (T n)) ∧
    Tendsto (fun n => (s n).arg (T n) F / (s n).mass (T n))
      atTop (𝓝 (result (Multi.joint r κ) z F)) := by
  obtain ⟨R⟩ := rw_exists hd (hv 0).1 (s 0).I
  have hn := scaled_argument hd R hκ hv hb hh hz T hT ha he hab hF
  have h1 : ∀ _j : J r, Test (fun _ : U d r => 1) :=
    fun _ => ⟨measurable_const,fun _ => by simp,fun _ _ _ h _ => by simpa using h⟩
  have hm := scaled_argument hd R hκ hv hb hh hz T hT ha he hab h1
  have hm' (n) := (s n).mass_one (T n) (fun i => (hab n i).2)
  have hc : target (Multi.joint r κ) z (fun _ _ => 1) = ∑' j, weight z j := by
    simp [target,expected]
  simp_rw [hm',hc] at hm
  have hp (n) : 0 < multiplier d r (s n).β := by
    have := zero_lt_one.trans_le (hv n).1
    unfold multiplier
    positivity
  have hN : 0 < normal d r := by unfold normal; positivity
  have hD := mul_pos hN (denom_pos hd z)
  constructor
  · filter_upwards [hm.eventually (lt_mem_nhds hD)] with n h
    exact pos_of_mul_pos_right h (hp n).le
  · have hl := hn.div hm hD.ne'
    rw [mul_div_mul_left _ _ hN.ne'] at hl
    exact hl.congr' (Eventually.of_forall fun n => mul_div_mul_left _ _ (hp n).ne')

end GPath
end
