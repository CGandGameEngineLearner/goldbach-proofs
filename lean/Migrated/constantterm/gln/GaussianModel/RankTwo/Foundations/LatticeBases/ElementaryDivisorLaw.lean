-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Foundations.LatticeBases.LeadingTerms

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology MeasureTheory
open Set (Iic Iio Ioi Ioc Icc Ico univ)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {M N P : K.Mod ι} {s t u : ℝ}

def leadFunction (M N : K.Mod ι) : StieltjesFunction ℝ :=
  ⟨(rkLead M · N), monotone_rkLead M N, fun s => continuousWithinAt_Ioi_iff_Ici.1 (tendsto_rkLead M N s)⟩

def relLaw (M N : K.Mod ι) : Measure ℝ := (leadFunction M N).measure

instance : IsFiniteMeasure (relLaw M N) := (leadFunction M N).isFiniteMeasure (tendsto_rkLead_atBot M N) (tendsto_rkLead_atTop M N)

theorem relLaw_Ioc (M N : K.Mod ι) (s t) : relLaw M N (Ioc s t) = .ofReal (rkLead M t N - rkLead M s N) := (leadFunction M N).measure_Ioc s t

theorem tendsto_rkLead_zero (c : core N ≤ core M) : Tendsto (rkLead M · N) atBot (𝓝 0) := by
  simpa only [excess_eq_zero₂.2 (inf_le_left.trans c)] using tendsto_rkLead_atBot M N

theorem relLaw_Iic (M N : K.Mod ι) (t) (w : N ≲ M := by within) : relLaw M N (Iic t) = .ofReal (rkLead M t N) :=
  ((leadFunction M N).measure_Iic (tendsto_rkLead_zero w.core_le) t).trans (by rw [sub_zero]; rfl)

theorem real_relLaw_Iic (M N : K.Mod ι) (t) (w : N ≲ M := by within) : (relLaw M N).real (Iic t) = rkLead M t N := by
  simp [Measure.real, relLaw_Iic M N t w]

theorem ae_relLaw_ge (l : N ≤ twist s M) : ∀ᵐ e ∂relLaw M N, s ≤ e := by
  have h (q : ℚ) : ∀ᵐ e : ℝ ∂relLaw M N, q < s → q < e := eventually_imp_distrib_left.2 fun h => by
    simpa [ae_iff, rkLead_eq_zero l h, Iic] using relLaw_Iic M N q
  exact (ae_all_iff.2 h).mono fun e h => le_of_forall_rat_lt_imp_le fun q l => (h q l).le

theorem relLaw_swap (M N : K.Mod ι) : relLaw N M = (relLaw M N).map Neg.neg := Measure.ext_of_Ico _ _ fun a b _ => by
  have h s : Function.leftLim (leadFunction N M) s = _ := leftLim_eq_of_tendsto (tendsto_rkLead_left N M s)
  rw [Measure.map_apply measurable_neg measurableSet_Ico, Set.neg_preimage, Set.neg_Ico, relLaw_Ioc, relLaw, StieltjesFunction.measure_Ico, h, h,
    sub_sub_sub_cancel_left]

theorem integral_relLaw_swap (M N : K.Mod ι) (f : ℝ → ℝ) : ∫ e, f e ∂relLaw N M = ∫ e, f (-e) ∂relLaw M N := by
  rw [relLaw_swap, measurableEmbedding_neg.integral_map]

theorem ae_relLaw_le (l : twist t M ≤ N) : ∀ᵐ e ∂relLaw M N, e ≤ t := by
  have h := ae_relLaw_ge (twist_le_iff.1 l)
  rw [relLaw_swap] at h; simpa using ae_of_ae_map measurable_neg.aemeasurable h

theorem exists_ae_relLaw (M N : K.Mod ι) (w : M ≋ N := by within) : ∃ t, ∀ᵐ e ∂relLaw M N, e ∈ Icc (-t) t :=
  w.exists_pos.imp fun _ h => (ae_relLaw_ge (twist_le_iff.1 h.2.2)).and (ae_relLaw_le h.2.1)

theorem integrable_relLaw {f : ℝ → ℝ} (c : Continuous f) (w : M ≋ N := by within) : Integrable f (relLaw M N) := by
  obtain ⟨t, h⟩ := exists_ae_relLaw M N
  rw [← Measure.restrict_eq_self_of_ae_mem h]; exact c.integrableOn_Icc

@[simp] theorem relLaw_move (g) (M N : K.Mod ι) : relLaw (move g M) (move g N) = relLaw M N := by simp [relLaw, leadFunction]

theorem relLaw_twist_right (t) (M N : K.Mod ι) : relLaw M (twist t N) = (relLaw M N).map (· + t) := Measure.ext_of_Ioc _ _ fun a b _ => by
  simp [Measure.map_apply (measurable_add_const t), relLaw_Ioc]

@[simp] theorem relLaw_twist (t) (M N : K.Mod ι) : relLaw (twist t M) (twist t N) = relLaw M N := by simp [relLaw, leadFunction]

@[simp] theorem relLaw_self (M : K.Mod ι) : relLaw M M = ENNReal.ofReal (freeRk M) • .dirac 0 := Measure.ext_of_Iic _ _ fun t => by
  rw [relLaw_Iic M M t]
  obtain h | h := le_or_gt 0 t
  · simp [h, rkLead_eq_freeRk (twist_le M h)]
  · simp [h, rkLead_eq_zero (twist_zero M).ge h]

theorem relLaw_prod (M N : K.Mod ι) (P Q : K.Mod κ) : relLaw (M.prod P) (N.prod Q) = relLaw M N + relLaw P Q := Measure.ext_of_Ioc _ _ fun a b h => by
  simp only [Measure.add_apply, relLaw_Ioc, rkLead_prod, add_sub_add_comm]
  exact ENNReal.ofReal_add (sub_nonneg.2 (monotone_rkLead M N h.le)) (sub_nonneg.2 (monotone_rkLead P Q h.le))

@[simp] theorem Basis.relLaw_down {E : K.Sub κ} (b : Basis M E) (N : K.Mod ι) : relLaw (ball 0) (b.down N) = relLaw M N := by simp [relLaw, leadFunction]

theorem relLaw_inf_twist (t) (M N : K.Mod ι) (w : N ≲ M := by within) : relLaw M (N ⊓ twist t M) = (relLaw M N).map (max · t) := by
  refine Measure.ext_of_Iic _ _ fun s => ?_
  rw [relLaw_Iic M _ s, Measure.map_apply (by fun_prop) measurableSet_Iic]
  obtain h | h := le_or_gt t s
  · simp [h, ← relLaw_Iic M N s w, Iic]
  · simp [h.not_ge, rkLead_eq_zero (M := M) (inf_le_right (a := N)) h, Iic]

theorem len_twist_right_eq_law (t) (M N : K.Mod ι) (w : N ≲ M := by within) : len N (twist t M) = ∫ e, max (t - e) 0 ∂relLaw M N := by
  obtain ⟨c, p, l⟩ := (w.trans (within_twist t M)).exists_pos
  rw [twist_le_iff, twist_twist, neg_add_eq_sub] at l
  have b : ∀ᵐ e ∂relLaw M N, max (t - e) 0 ≤ c := (ae_relLaw_ge l).mono fun e h => max_le (by linarith) p.le
  have i : Integrable (fun e => max (t - e) 0) (relLaw M N) := .of_mem_Icc 0 c (by fun_prop) (b.mono fun _ h => ⟨le_max_right .., h⟩)
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := c) (rkLead M · N) t
  rw [sub_zero, intervalIntegral.integral_of_le p.le] at e
  rw [i.integral_eq_integral_Ioc_meas_le (.of_forall fun _ => le_max_right ..) b, len_twist_eq_integral l (by linarith), ← e]
  refine setIntegral_congr_fun measurableSet_Ioc fun u m => ?_
  rw [← real_relLaw_Iic M N _]; congr 1; grind

theorem len_twist_left_eq_law (t) (M N : K.Mod ι) (w : M ≲ N := by within) : len (twist t M) N = ∫ e, max (e - t) 0 ∂relLaw M N := by
  rw [len_twist_left t M N, len_twist_right_eq_law _ N M, integral_relLaw_swap]; simp only [neg_sub_neg]

theorem len_eq_law (M N : K.Mod ι) (w : M ≲ N := by within) : len M N = ∫ e, max e 0 ∂relLaw M N := by simpa using len_twist_left_eq_law 0 M N
theorem len_eq_law' (M N : K.Mod ι) (w : N ≲ M := by within) : len N M = ∫ e, max (-e) 0 ∂relLaw M N := by simpa using len_twist_right_eq_law 0 M N

theorem vol_eq_law (M N : K.Mod ι) (w : M ≋ N := by within) : vol M N = ∫ e, e ∂relLaw M N := by
  rw [vol, len_eq_law M N, len_eq_law' M N, ← integral_sub (integrable_relLaw (by fun_prop)) (integrable_relLaw (by fun_prop))]; simp

end RankTwoForms.ValuedField
