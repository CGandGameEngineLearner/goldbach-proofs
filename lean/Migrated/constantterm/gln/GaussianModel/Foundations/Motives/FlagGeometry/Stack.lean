-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.FlagGeometry.StackDefs
import GaussianModel.Foundations.Motives.FlagGeometry.Symmetry
import GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology ENNReal ProbabilityTheory
variable {I : Type*} {ε : ℝ}

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {P R : α → Prop} {y y' z : Flag α} {Q : I → α}

theorem rk_sup_of_supIndep {s : Finset I} (h : s.SupIndep Q) : rk (s.sup Q) = ∑ i ∈ s, rk (Q i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    simpa [(h (Finset.subset_cons n) (Finset.mem_cons_self ..) n).eq_bot, ih (h.subset (Finset.subset_cons n))] using rk_sup_add_inf (Q i) (s.sup Q)

variable [CompleteSpace α]

theorem inf_le_stack (z y : Flag α) (t) : y t ⊓ z (-t) ≤ stack z y := inf_le_add _ _ (by simp)
theorem stack_le_sup (z y : Flag α) (t) : stack z y ≤ y t ⊔ z (-t) := add_le_sup _ _ (by simp)
theorem stack_mono (z : Flag α) : Monotone (stack z) := fun _ _ l => add_le_add_left l z 0

theorem Factors.rk_stack (h : Factors P R) (a : y.In P) (b : z.In R) : rk (stack z y) = ∫ t, rk (y (-t)) ∂z.law := by
  have m : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 + p.2} := measurableSet_le (by fun_prop) (by fun_prop)
  rw [stack, rk_add, h.joint_eq a b, measureReal_def, Measure.prod_apply_symm m,
    ← integral_toReal (measurable_measure_prodMk_right m).aemeasurable (.of_forall fun _ => by finiteness)]
  simp only [← law_Ici, measureReal_def, Ici, neg_le_iff_add_nonneg]; rfl

theorem Factors.dist_stack_le (h : Factors P R) (a : y.In P) (a' : y'.In P) (b : z.In R) (l : z.law ≤ volume) :
    dist (stack z y) (stack z y') ≤ dist y y' := by
  have i (y : Flag α) : Integrable (fun t => rk (y (-t))) z.law :=
    .of_bound ((rk_strictMono.monotone.comp_antitone y.antitone).measurable.comp measurable_neg).aestronglyMeasurable (rk (⊤ : α))
      (.of_forall fun _ => by simpa [abs_of_nonneg] using rk_le_top _)
  rw [dist_eq_rk]; grw [(stack_mono z).le_map_sup, ← (stack_mono z).map_inf_le]
  rw [h.rk_stack (a.sup a' h.left) b, h.rk_stack (a.inf a' h.left) b, ← integral_sub (i _) (i _), ← (integrates_dist y y').2, ← integral_neg_eq_self _ volume]
  simp only [Flag.sup_apply, Flag.inf_apply, ← dist_eq_rk]
  exact integral_mono_measure l (.of_forall (by simp)) (integrates_dist y y').1.comp_neg

end

variable {L : Lin} [World L] {S T : Set Site} {y y' z : L.SubspaceFlag}

theorem Simple.eheight_stack_le (h : y.Simple) (i : ∀ s t, Indep (y s) (z t)) (n : ∀ t, Neutral (z t)) (l : z.law ≤ volume) : extendedHeight (stack z y) ≤ y.height := by
  obtain ⟨b, e⟩ := h.isFinite.exists_bot
  rw [← inf_eq_left.2 (show stack z y ≤ z (-b) by simpa [e] using stack_le_sup z y b)]
  refine le_trans ?_ (setLIntegral_le_lintegral (Iic b) _)
  refine h.isFinite.climb (p := fun b => extendedHeight (stack z y ⊓ z (-b)) ≤ ∫⁻ t in Iic b, extendedHeight (y t)) (fun b e => ?_) (fun a b k e ih => ?_) b
  · rw [inf_eq_right.2 (by simpa [e] using inf_le_stack z y b), eheight_eq_zero.2 (n _)]; simp
  have up : stack z y ≤ y b ⊔ z (-a) := ge_of_tendsto (tendsto_const_nhds.sup_nhds (z.tendsto_lt _)) <| by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_neg k)] with t m
    simpa [e (-t) (by grind)] using stack_le_sup z y (-t)
  have down := inf_le_stack z y b; have m := z.step_le (neg_le_neg k.le)
  have sum : stack z y ⊓ z (-a) ⊔ y b ⊓ z (-b) = stack z y ⊓ z (-b) := by
    rw [inf_sup_assoc_of_le _ down, ← sup_inf_assoc_of_le _ m]; order
  have key := eheight_inf_add_sup (stack z y ⊓ z (-a)) (y b ⊓ z (-b))
  have q t : extendedHeight (y b ⊓ z t) = z.law (Ici t) * extendedHeight (y b) := by
    rw [eht_eq_ofReal_of_finiteHeight (Bdl.inf (h.bdl b) (n t).1), (i b t).ht_inf (h.bdl b) (n t).1, (n t).2, eht_eq_ofReal_of_finiteHeight (h.bdl b), ← ofReal_measureReal]; simp [ofReal_mul]
  have r : z.law (Ici (-b)) ≤ z.law (Ici (-a)) + .ofReal (b - a) := by
    rw [← Ico_union_Ici_eq_Ici (neg_le_neg k.le), add_comm]
    exact (measure_union_le ..).trans (add_le_add ((l _).trans (by simp [neg_add_eq_sub])) le_rfl)
  rw [sum, show stack z y ⊓ z (-a) ⊓ (y b ⊓ z (-b)) = y b ⊓ z (-a) by order, q, q] at key
  rw [← Iic_union_Ioc_eq_Iic k.le, lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl),
    setLIntegral_congr_fun measurableSet_Ioc fun t m => congrArg extendedHeight (e t m), setLIntegral_const, Real.volume_Ioc]
  grw [ih, r] at key
  exact ENNReal.le_of_add_le_add_left (mul_ne_top (by finiteness) (eheight_ne_top.2 (h.bdl b))) (key.trans_eq (by ring))

namespace IndependentSpectators
variable (K : IndependentSpectators L S I)

theorem law_le : K.gauss.law ≤ volume := by
  rw [K.law_gauss, gaussianReal_of_var_ne_zero _ one_ne_zero]
  refine (withDensity_mono (g := 1) (.of_forall fun x => ofReal_le_one.2 ?_)).trans_eq withDensity_one
  exact mul_le_one₀ (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by simp; linarith [Real.two_le_pi]))) (by positivity) (by simp; nlinarith)

theorem dist_stack_le (a : y.In fun X => On S X) (a' : y'.In fun X => On S X) : dist (stack K.gauss y) (stack K.gauss y') ≤ dist y y' :=
  (factors_on K.disjoint).dist_stack_le a a' K.on_gauss K.law_le

theorem eheight_stack_le (a : y.In fun X => On S X) : extendedHeight (stack K.gauss y) ≤ y.height := by
  obtain e | n := eq_or_ne y.height ∞
  · simp [e]
  refine (lowerSemicontinuous_eheight.isClosed_preimage _).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨w, f, d, -, l, b⟩ := y.exists_isFinite (half_pos p)
  replace b := b _ (isLat_class _) a
  have : dist w y ≤ d2 w y := by simpa using dist_le_d2 w y
  exact ⟨_, ((f.simple_of_height (ne_top_of_le_ne_top n l)).eheight_stack_le (fun s t => On.indep (b s) (K.on_gauss t) K.disjoint) K.neutral_gauss K.law_le).trans l,
    by linarith [K.dist_stack_le a b, dist_comm w y]⟩

end IndependentSpectators
end GaussianFoundations.Flag
