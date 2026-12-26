import Conjectures.TriangleLogSaving.Is2.Z18FirstOrder

section PartLink
noncomputable section
namespace Extend
open Shape BH04 Set MeasureTheory Filter
open scoped Classical Topology
variable {R : ℕ → Bool} {C : ℝ}

def errorTerm (P : ℕ → Bool) (x : ℝ) := (A P x-x)*x^(-beta-1)
def realF (P : ℕ → Bool) := beta + beta*(beta-1)*(∫ x in Ici 1, errorTerm P x)

lemma complex_power {x : ℝ} (hx : 0 ≤ x) :
    ((x^(-beta-1) : ℝ):ℂ) = (x:ℂ)^(-(beta:ℂ)-1) := by
  rw [Complex.ofReal_cpow hx,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_one]

lemma cast_F (P : ℕ → Bool) : (realF P:ℂ) = F P beta := by
  simp only [realF,F,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
    ←integral_complex_ofReal]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ici
  intro x hx
  change (↑(errorTerm P x):ℂ) = J P beta x
  rw [J,errorTerm,Complex.ofReal_mul,complex_power (zero_le_one.trans hx)]

lemma ext_value (R : ℕ → Bool) : extension R beta = (↑(beta * value (quotient R)):ℂ) := by
  rw [extension,mellin,Complex.ofReal_mul,value_set,integral_Ici_eq_integral_Ioi,
    ←integral_complex_ofReal]
  have e : (fun x : ℝ => (x:ℂ)^(-(beta:ℂ)-1) • cutQ R x) = (Ioi (1:ℝ)).indicator
      (fun x => partialQ R x * (x:ℂ) ^ (-(beta:ℂ)-1)) := by
    funext x
    by_cases hx : x ∈ Ioi (1:ℝ) <;> simp [cutQ,hx,mul_comm]
  rw [e,setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right zero_le_one]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change partialQ R x * (x:ℂ) ^ (-(beta:ℂ)-1) = (↑(weightAF (quotient R) x):ℂ)
  rw [weightAF,scan_prefix,Complex.ofReal_mul,complex_power (zero_le_one.trans (le_of_lt hx)),
    Complex.ofReal_sum]
  rfl

lemma relate (h : Law R C) :
    (realF (generators R):ℂ) = Z beta * (↑(beta * value (quotient R)):ℂ) := by
  rw [cast_F,h.identity (show (beta:ℂ) ∈ strip from beta_theta),Pi.mul_apply,ext_value]
end Extend
end
end PartLink

section PartPositive
noncomputable section
namespace Extend
open Shape BH04 Set MeasureTheory Filter
open scoped Classical Topology
variable {R : ℕ → Bool} {C : ℝ}

def emptyR : ℕ → Bool := fun _ => false
lemma empty_quotient : quotient emptyR = 1 := by
  ext n
  rw [←local_quotient emptyR n n le_rfl]
  simp [sectionAt,emptyR,changes]
lemma sum_one (m : ℕ) : floorAF 1 m = m := by
  rcases m with _|m
  · simp [floorAF]
  rw [floorAF,Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl,Nat.succ_pos _⟩)]
  · simp
  · intro n _ hn;rw [ArithmeticFunction.one_apply,ite_eq_right hn,zero_mul]
lemma empty_law : Law emptyR 1 := by
  refine ⟨zero_lt_one,?_⟩
  intro b x hx
  rw [empty_quotient]
  rcases lt_or_ge x 1 with hu|hu
  · exact small_dev zero_le_one le_rfl _ _ hx hu
  have hm : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hu)
  have hw := Real.one_le_rpow hu thetaB_pos.le
  cases b
  · simpa [devAF,valueAF,sum_one,abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx))]
      using (show -((⌊x⌋₊:ℝ)-x) ≤ x^thetaB by linarith [Nat.lt_floor_add_one x])
  · simpa [devAF,valueAF,scan_one,answer_true hm] using hw

lemma empty_value : beta * value (quotient emptyR) = 1 := by
  have hh : (∫ x in Ici 1, weightAF 1 x) = ∫ x in Ici (1:ℝ), x^(-beta-1) := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro x hx
    have hm : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using (show 1 ≤ x from hx))
    rw [weightAF,scan_one,answer_true hm,one_mul]
  rw [empty_quotient,value_set,hh,integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by linarith [beta_pos]) (by norm_num),sub_add_cancel,Real.one_rpow]
  have := beta_pos
  field_simp

lemma zeta_positive : ∃ z : ℝ, 0 < z ∧ Z beta = ↑z := by
  refine ⟨realF (generators emptyR),?_,?_⟩
  · have hh : (∫ x in Ici 1, errorTerm (generators emptyR) x) ≤ 0 := by
      apply setIntegral_nonpos measurableSet_Ici
      intro x hx
      have hx0 := zero_le_one.trans (show 1 ≤ x from hx)
      rw [errorTerm,count_generators,empty_quotient,sum_one]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.floor_le hx0))
        (Real.rpow_nonneg hx0 _)
    exact add_pos_of_pos_of_nonneg beta_pos (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos beta_pos.le (sub_nonpos.mpr beta_one.le)) hh)
  · simpa only [empty_value,Complex.ofReal_one,mul_one] using (relate empty_law).symm

lemma negative_F (h : Law R C) (hf : value (quotient R) < 0) : realF (generators R) < 0 := by
  obtain ⟨z,hz,he⟩ := zeta_positive
  have hr := relate h
  rw [he,←Complex.ofReal_mul] at hr
  rw [Complex.ofReal_injective hr]
  exact mul_neg_of_pos_of_neg hz (mul_neg_of_pos_of_neg beta_pos hf)
end Extend
end
end PartPositive

section PartTruncate
noncomputable section
namespace Extend
open Shape BH04 Set MeasureTheory Filter
open scoped Classical Topology
variable {R : ℕ → Bool} {C : ℝ}

lemma error_meas (R : ℕ → Bool) : Measurable (errorTerm (generators R)) := by
  have hm : Measurable (A (generators R)) := by
    simp_rw [funext (count_generators R)]
    exact (measurable_of_countable (f:=floorAF (quotient R))).comp
      (measurable_id'.nat_floor : Measurable fun t : ℝ => ⌊t⌋₊)
  exact (hm.sub measurable_id').mul (by fun_prop : Measurable fun x : ℝ => x^(-beta-1))

lemma error_int (h : Law R C) : IntegrableOn (errorTerm (generators R)) (Ici 1) := by
  refine (tail_int C).mono' (error_meas R).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  have hp := zero_lt_one.trans_le (show 1 ≤ x from hx)
  rw [errorTerm,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _),tail,
    Real.rpow_add hp,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.count _ hx) (by positivity)

lemma error_lim (h : Law R C) :
    Tendsto (fun m : ℕ => ∫ x in Icc 1 (m:ℝ), errorTerm (generators R) x)
      atTop (𝓝 (∫ x in Ici 1, errorTerm (generators R) x)) := by
  have hu : (⋃ m : ℕ, Icc 1 (m:ℝ)) = Ici 1 := by
    ext x
    simp only [mem_iUnion,mem_Icc,mem_Ici]
    exact ⟨fun ⟨_,hx,_⟩ => hx,fun hx => ⟨⌈x⌉₊,hx,Nat.le_ceil x⟩⟩
  rw [←hu]
  exact tendsto_setIntegral_of_monotone (s:=fun m : ℕ => Icc 1 (m:ℝ))
    (fun _ => measurableSet_Icc) (fun i j hij => Icc_subset_Icc_right (Nat.cast_le.mpr hij))
    (by rw [hu];exact error_int h)

lemma cutoff (h : Law R C) (hf : realF (generators R) < 0) (D : ℝ) :
    ∃ m : ℕ, 2 ≤ m ∧ beta + beta*(beta-1)*
      (∫ x in Icc 1 (m:ℝ), errorTerm (generators R) x) +
      beta*(1-beta)*D*(m:ℝ)^(thetaB-beta)/(beta-thetaB) < 0 := by
  have hl : Tendsto (fun m : ℕ => (m:ℝ)^(thetaB-beta)) atTop (𝓝 0) := by
    simpa only [neg_sub,Function.comp_def] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr beta_theta)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh := ((error_lim h).const_mul (beta*(beta-1)) |>.const_add beta).add
    ((hl.const_mul (beta*(1-beta)*D)).div_const (beta-thetaB))
  simp only [mul_zero,zero_div,add_zero] at hh
  exact ((eventually_ge_atTop 2).and (hh.eventually (gt_mem_nhds hf))).exists
end Extend
end
end PartTruncate
