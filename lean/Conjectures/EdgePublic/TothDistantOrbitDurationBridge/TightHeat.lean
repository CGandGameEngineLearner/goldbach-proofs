import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.TightLaw

open MeasureTheory ProbabilityTheory TothFarBridge TothHeatLine
open scoped NNReal ENNReal Real

namespace DistantBridge.RW
noncomputable section

variable {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {N : Dir d → ℝ → Ξ → ℕ}

def two (N : Dir d → ℝ → Ξ → ℕ) (a b : ℝ) (j : Dir d) (ξ : Ξ) :=
  (tab N a b ξ (j.1,!j.2), tab N a b ξ j)

def diff (p : ℕ × ℕ) := (p.2 : ℤ) - p.1

def rate (t : ℝ) (h : 0 ≤ t) : ℝ≥0 := ⟨t,h⟩

lemma rate_coe {t : ℝ} (h : 0 ≤ t) : (rate t h : ℝ) = t := rfl

def twins (t u : ℝ≥0) := (poissonMeasure t).prod (poissonMeasure u)

instance (t u : ℝ≥0) : IsProbabilityMeasure (twins t u) := by
  unfold twins
  infer_instance

omit [MeasurableSpace Ξ] in
lemma signed_eq (hm : ∀ i ξ, Monotone (fun t => N i t ξ)) {a b : ℝ} (hab : a ≤ b)
    (j : Dir d) (ξ : Ξ) : signed N a b ξ j = (diff (two N a b j ξ) : ℝ) := by
  rcases j with ⟨i,c⟩
  cases c <;> simp [signed,delta_tab hm hab,diff,two]

lemma two_meas (hN : ∀ i t, Measurable (N i t)) (a b : ℝ) (j : Dir d) :
    Measurable (two N a b j) := by
  unfold two tab
  fun_prop

lemma pair_law (hN : ∀ i t, Measurable (N i t)) (hL : JointLaw ν N)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) (j : Dir d) :
    ν.map (two N a b j) = twins (rate (b-a) (sub_nonneg.mpr hb.le)) (rate (b-a) (sub_nonneg.mpr hb.le)) := by
  apply Measure.ext_of_singleton
  intro w
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.map_apply (two_meas hN _ _ _) (measurableSet_singleton _), twins, prod_atom]
  let e := fun c : Bool => if c then j else (j.1,!j.2)
  let u := fun c : Bool => if c then w.2 else w.1
  have hl := hL.finite e (fun _ => a) (fun _ => b) u (fun _ => ⟨ha,hb⟩)
    (by
      intro i k h he
      rcases j with ⟨j,c⟩
      cases i <;> cases k <;> cases c <;> simp_all [e])
  have heq : two N a b j ⁻¹' {w} = {ξ | ∀ i, N (e i) b ξ - N (e i) a ξ = u i} := by
    ext ξ
    simp [two,tab,e,u,Prod.ext_iff]
  rw [heq, hl, Fintype.prod_bool]
  simp [u,weight,mul_comm,rate_coe]

lemma all_law (hN : ∀ i t, Measurable (N i t)) (hL : JointLaw ν N)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    ν.map (fun ξ i => two N a b (i,true) ξ) =
      Measure.pi (fun _ : Fin d => twins (rate (b-a) (sub_nonneg.mpr hb.le))
        (rate (b-a) (sub_nonneg.mpr hb.le))) := by
  apply Measure.ext_of_singleton
  intro w
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.map_apply (measurable_pi_iff.mpr fun _ => two_meas hN _ _ _) (measurableSet_singleton _),
    Measure.pi_singleton, ENNReal.toReal_prod]
  let u := fun j : Dir d => if j.2 then (w j.1).2 else (w j.1).1
  have heq : (fun ξ i => two N a b (i,true) ξ) ⁻¹' {w} =
      {ξ | ∀ j, N j b ξ - N j a ξ = u j} := by
    ext ξ
    simp [funext_iff,two,tab,u,Prod.ext_iff]
  rw [heq, hL.finite (fun j : Dir d => j) (fun _ => a) (fun _ => b) u (fun _ => ⟨ha,hb⟩)
    (fun _ _ h he => (h he).elim), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool,twins,prod_atom]
  simp [u,weight,mul_comm,rate_coe]

lemma diff_prob (a b : ℝ≥0) (m : ℕ) :
    (twins b a).real {w | diff w = (m:ℤ)} = mass a b m := by
  let D := {w | diff w = (m:ℤ)}
  have hD : MeasurableSet D := (Set.to_countable _).measurableSet
  apply Complex.ofReal_inj.mp
  have hi := integral_indicator_const (μ:=twins b a) (1:ℂ) hD
  rw [Complex.real_smul,mul_one] at hi
  rw [← hi, ← mass_event]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp [Set.indicator,D,diff,sub_eq_zero]
  split <;> simp_all

lemma atom_bound {t : ℝ≥0} (ht : 1 ≤ (t:ℝ)) (m : ℤ) :
    (twins t t).real {w | diff w = m} ≤ (t:ℝ)^(-(1:ℝ)/2) := by
  have pos (j : ℕ) : (twins t t).real {w | diff w = (j:ℤ)} ≤ (t:ℝ)^(-(1:ℝ)/2) := by
    rw [diff_prob]
    have h := q_le ht j
    rw [self_rates t.coe_nonneg] at h
    exact h
  rcases le_total 0 m with hm|hm
  · simpa [Int.toNat_of_nonneg hm] using pos m.toNat
  let D := {w | diff w = ((-m).toNat : ℤ)}
  have he : Prod.swap ⁻¹' D = {w | diff w = m} := by
    ext w
    simp only [D,Set.mem_preimage,Set.mem_ofPred_eq,diff,Prod.snd_swap,Prod.fst_swap,
      Int.toNat_of_nonneg (neg_nonneg.mpr hm)]
    omega
  rw [← he, measureReal_def, ← Measure.map_apply measurable_swap (Set.to_countable D).measurableSet,
    twins, Measure.prod_swap]
  exact pos _

lemma delta_bound (hN : ∀ i t, Measurable (N i t)) (hm : ∀ i ξ, Monotone (fun t => N i t ξ))
    (hL : JointLaw ν N) {a b : ℝ} (ha : 0 ≤ a) (hab : 1 ≤ b-a)
    (x : Fin d → ℤ) : ν.real {ξ | delta N a b ξ = x} ≤ ((b-a)^(-(1:ℝ)/2))^d := by
  have hb : a < b := by linarith
  let D := fun i => {w | diff w = x i}
  have he : {ξ | delta N a b ξ = x} =
      (fun ξ i => two N a b (i,true) ξ) ⁻¹' Set.univ.pi D := by
    ext ξ
    simp [Set.mem_pi,D,funext_iff,delta_tab hm hb.le,diff,two]
  rw [he,measureReal_def, ← Measure.map_apply (measurable_pi_iff.mpr fun _ => two_meas hN _ _ _)
    (Set.to_countable _).measurableSet, all_law hN hL ha hb, Measure.pi_pi, ENNReal.toReal_prod]
  calc
    _ ≤ ∏ _ : Fin d, (b-a)^(-(1:ℝ)/2) := by
      apply Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
      intro i _
      exact atom_bound (t:=rate (b-a) (sub_nonneg.mpr hb.le)) hab (x i)
    _ = _ := by simp

end
end DistantBridge.RW
