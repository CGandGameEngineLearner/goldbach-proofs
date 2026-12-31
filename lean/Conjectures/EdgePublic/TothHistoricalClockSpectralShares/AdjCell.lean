import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.AdjLimit
import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.SplitFlat

noncomputable section
namespace HC10.Adj
open MeasureTheory ProbabilityTheory Filter Topology Finset Air495
open scoped Classical ENNReal
variable {A : Type} [MeasurableSpace A] {m : ℕ}

lemma empty_meas : MeasurableSet ({[]} : Set (List A)) := by
  simpa [Set.preimage] using (lawLengthM (A:=A)) (measurableSet_singleton 0)

lemma pzero (ν : Measure A) [IsProbabilityMeasure ν] {v : ℝ} (hv : 0 ≤ v) :
    (∫ w, flag ([] : List A) w ∂law ν v) = 1 - Real.exp (-v) := by
  let _ := law_prob_all ν v
  have hc : (law ν v).real {[]} = Real.exp (-v) := by
    have h := congrArg (fun μ : Measure ℕ => μ.real {0}) (lawLength ν v)
    rw [map_measureReal_apply lawLengthM (measurableSet_singleton 0),
      poissonMeasure_real_singleton, Real.coe_toNNReal _ hv] at h
    simpa [Set.preimage] using h
  rw [show flag ([] : List A) = fun w => 1 - ({[]} : Set (List A)).indicator
      (fun _ => (1:ℝ)) w from by
        funext w; by_cases h : w=[] <;> simp [flag,h],
      integral_sub (integrable_const _) ((integrable_const _).indicator empty_meas),
      integral_indicator_const _ empty_meas, integral_const,probReal_univ,hc]
  simp

lemma p_le {v : ℝ} (hv : 0 ≤ v) :
    1-Real.exp (-v) ≤ v ∧ v-(1-Real.exp (-v)) ≤ v^2 := by
  have h₁ : 1-Real.exp (-v) ≤ v := by linarith only [Real.add_one_le_exp (-v)]
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp v) (Real.exp_pos (-v)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h₂
  exact ⟨h₁,by nlinarith only [h₂,mul_le_mul_of_nonneg_left h₁ hv]⟩

def single (F : List A → ℝ) (w : List A) := if w.length=1 then F w else 0

lemma single_bd {F : List A → ℝ} (hf : Bd F) : Bd (single F) := by
  obtain ⟨M,hM⟩ := hf.bdd
  have hp := (abs_nonneg _).trans (hM [])
  refine ⟨Measurable.ite (lawLengthM (measurableSet_singleton 1)) hf.meas measurable_const,
    M,fun w => ?_⟩
  unfold single
  split
  · exact hM _
  · simpa using hp

lemma one_int (ν : Measure A) [IsProbabilityMeasure ν] {v : ℝ} (hv : 0 ≤ v)
    {F : List A → ℝ} (hf : Bd F) :
    (∫ w, single F w ∂law ν v) = Real.exp (-v)*v*(∫ y, F [y] ∂ν) := by
  let _ := law_prob_all ν v
  have hi := (single_bd hf).it (law ν v)
  rw [lawSum] at hi ⊢
  rw [← (hasSum_integral_measure hi).tsum_eq, tsum_eq_single 1]
  · rw [integral_smul_measure, ← measureReal_def, poissonMeasure_real_singleton,
      Real.coe_toNNReal _ hv, iid, integral_map ofFnM.aemeasurable
        (single_bd hf).meas.aestronglyMeasurable, smul_eq_mul]
    have hm : Measurable (fun y => F [y]) :=
      hf.meas.comp (consMeas.comp (measurable_id.prodMk measurable_const))
    have h := integral_comp_eval (μ:=fun _ : Fin 1 => ν) (i:=0)
      (f:=fun y => F [y]) hm.aestronglyMeasurable
    simp only [single,List.length_ofFn,ite_true, Nat.factorial_one,Nat.cast_one,div_one,pow_one]
    simp only [List.ofFn_succ,List.ofFn_zero]
    rw [h]
  · intro n hn
    rw [integral_smul_measure,iid, integral_map ofFnM.aemeasurable
      (single_bd hf).meas.aestronglyMeasurable]
    simp [single,hn]

lemma cell_approx (ν : Measure A) [IsProbabilityMeasure ν] {v : ℝ} (hv : 0 ≤ v)
    {F : List A → ℝ} (hf : Measurable F) (bf : ∀ w, |F w| ≤ 1) :
    |(∫ w, flag [] w * F w ∂law ν v) - v*(∫ y, F [y] ∂ν)| ≤ 2*v^2 := by
  let _ := law_prob_all ν v
  have hf' : Bd F := ⟨hf,1,bf⟩
  have h := flag_bd (A:=List A) empty_meas
  have hi := one_int ν hv hf'
  have hc := one_int ν hv (Bd.const 1)
  simp only [integral_const, probReal_univ,one_smul,mul_one] at hc
  have hz := integral_mono (((h.mul hf').sub (single_bd hf')).ab.it (law ν v))
    ((h.sub (single_bd (Bd.const 1))).it _)
    (fun w => by
      by_cases hw : w=[]
      · simp [hw,flag,single]
      · by_cases hk : w.length=1 <;> simp [flag,single,hw,hk,bf])
  rw [integral_sub (h.it _) ((single_bd (Bd.const 1)).it _),hc,pzero ν hv] at hz
  have ha := (abs_integral_le_integral_abs).trans hz
  rw [integral_sub ((h.mul hf').it _) ((single_bd hf').it _),hi] at ha
  refine (abs_sub_le _ (Real.exp (-v)*v*(∫ y, F [y] ∂ν)) _).trans ?_
  have hb : |∫ y, F [y] ∂ν| ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ:=ν) (f:=fun y => F [y]) (C:=1)
      (ae_of_all _ fun y => by simpa using bf [y])
  rw [← sub_mul,abs_mul]
  have he := (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv))
  have hx : Real.exp (-v)*v ≤ v := mul_le_of_le_one_left hv he
  rw [abs_of_nonpos (sub_nonpos.mpr hx)]
  have hl := mul_le_of_le_one_right (neg_nonneg.mpr (sub_nonpos.mpr hx)) hb
  nlinarith only [ha,hl,mul_le_mul_of_nonneg_right (p_le hv).1 hv,(p_le hv).1]

end HC10.Adj
end
