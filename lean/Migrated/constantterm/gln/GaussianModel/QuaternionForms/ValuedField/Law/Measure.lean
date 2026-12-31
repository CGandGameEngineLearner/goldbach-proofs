-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.ValuedField.Law.Length

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Valued.LengthLaw
open scoped ENNReal

variable {E E' R : Type} [VField E] [VField E'] [NRing R] {a b e f : E} {a' : E'} {s s' r ε : ℝ} {n : ℕ} {ι : Type*}

namespace Valued.LengthLaw

theorem law_spec (a : E) : IsProbabilityMeasure (law a) ∧ ∀ s : ℝ, law a (Iic (s : EReal)) = .ofReal (rks s a) := by
  let F : StieltjesFunction ℝ := ⟨(rks · a), monotone_rks a, (tendsto_rks_right · a)⟩
  refine Classical.epsilon_spec (p := fun μ : Measure EReal => IsProbabilityMeasure μ ∧ ∀ s : ℝ, μ (Iic (s : EReal)) = .ofReal (rks s a))
    ⟨F.measure.map (↑) + ENNReal.ofReal (1 - ‖a‖) • .dirac ⊤, ⟨?_⟩, fun s => ?_⟩
  · simp [Measure.map_apply measurable_coe_real_ereal, F.measure_univ (tendsto_rks_atBot a) (tendsto_rks_atTop a),
      ← ENNReal.ofReal_add (norm_nonneg a) (sub_nonneg.2 (rank_le_one a)), -ofReal_norm]
  · simp [Measure.map_apply measurable_coe_real_ereal, F.measure_Iic (tendsto_rks_atBot a), F]

theorem lintegral_measure (μ : Measure EReal) [SFinite μ] {P : ℝ → EReal → Prop} (m : MeasurableSet {p : ℝ × EReal | P p.1 p.2}) {S : Set ℝ}
    (k : MeasurableSet S) : ∫⁻ r in S, μ {e | P r e} = ∫⁻ e, volume ({r | P r e} ∩ S) ∂μ := by
  simp only [← Measure.restrict_apply' k]
  exact (Measure.prod_apply m).symm.trans (Measure.prod_apply_symm m)

end Valued.LengthLaw

instance law.prob : IsProbabilityMeasure (law a) := (law_spec a).1
theorem law_Iic (a : E) (s : ℝ) : law a (Iic (s : EReal)) = .ofReal (rks s a) := (law_spec a).2 s

theorem Valued.LengthLaw.law_Ioi (a : E) (s : ℝ) : law a (Ioi (s : EReal)) = .ofReal (1 - rks s a) := by
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, law_Iic, ENNReal.ofReal_sub _ (rks_nonneg ..), ENNReal.ofReal_one]

theorem le_v_iff_law {t : EReal} : t ≤ v a ↔ ∀ᵐ e ∂law a, t ≤ e := by
  refine ⟨fun h => ?_, fun h => EReal.ge_of_forall_gt_iff_ge.1 fun s l => le_v_of_rks (le_antisymm ?_ (rks_nonneg ..))⟩
  · have k : ∀ᵐ e ∂law a, ∀ q : ℚ, (q : ℝ) < t → e ∉ Iic ((q : ℝ) : EReal) :=
      ae_all_iff.2 fun q => eventually_imp_distrib_left.2 fun l => measure_eq_zero_iff_ae_notMem.1 (by simp [law_Iic, rks_eq_zero (l.trans_le h)])
    exact k.mono fun e k => not_lt.1 fun l => let ⟨q, x, y⟩ := EReal.exists_rat_btwn_of_lt l; k q y x.le
  · rw [← ENNReal.ofReal_eq_zero, ← law_Iic, measure_eq_zero_iff_ae_notMem]
    exact h.mono fun e k => (l.trans_le k).not_ge

theorem within_iff_law : Within s s' a ↔ ∀ᵐ e ∂law a, e ∈ Icc (s : EReal) s' := by
  simp only [within_iff_rks, mem_Icc, eventually_and, le_v_iff_law]
  refine and_congr_right' (Iff.trans ?_ (mem_ae_iff_prob_eq_one (s := Iic (s' : EReal)) measurableSet_Iic).symm)
  simp [law_Iic]

theorem law_eq_iff : law a = law a' ↔ ∀ s, rks s a = rks s a' :=
  ⟨fun h s => by simpa [h, law_Iic, eq_comm] using law_Iic a s, fun h => by simp only [law, h]⟩

theorem poleAt_eq_lintegral (s : ℝ) (a : E) : poleAt s a = ∫⁻ e, ((s : EReal) - e).toENNReal ∂law a := by
  simp only [poleAt, ← law_Iic]
  refine (lintegral_measure (law a) (P := fun r e => e ≤ r) (measurableSet_le (by fun_prop) (by fun_prop)) measurableSet_Iio).trans
    (lintegral_congr fun e => ?_)
  induction e <;> simp [Ici_def, Ici_inter_Iio, ← EReal.coe_sub]

@[simp] theorem law_smul (g : 𝔖) : law (g • a) = law a := by simp [law_eq_iff]
@[simp] theorem ValuedFieldHom.law_map (φ : E →ᵥ E') : law (φ a) = law a := by simp [law_eq_iff]

end QuaternionForms
