import Conjectures.EdgePublic.TothPoissonTableOfLoops.GridCoupling

noncomputable section
open MeasureTheory TothPTL Filter Topology
open scoped Classical
namespace GPathTV

variable {d : ℕ} {β : ℝ}

def nextRat (t : ℝ) (n : ℕ) : ℚ :=
  (exists_rat_btwn (show t < t + 1/((n:ℝ)+1) by
    exact lt_add_of_pos_right _ (by positivity))).choose

lemma nextRat_bounds (t : ℝ) (n : ℕ) :
    t < (nextRat t n:ℝ) ∧ (nextRat t n:ℝ) < t + 1/((n:ℝ)+1) :=
  (exists_rat_btwn (show t < t + 1/((n:ℝ)+1) by
    exact lt_add_of_pos_right _ (by positivity))).choose_spec

lemma nextRat_lim (t : ℝ) : Tendsto (fun n => (nextRat t n:ℝ)) atTop (𝓝 t) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hh : Tendsto (fun n : ℕ => t + 1/((n:ℝ)+1)) atTop (𝓝 t) := by
    simpa using (h.const_div_atTop 1).const_add t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun n => (nextRat_bounds t n).1.le) (fun n => (nextRat_bounds t n).2.le)

private def valid (I : InterchangeData d β) (t : ℝ) (ω : I.Ω) : Prop :=
  ∀ x y, I.π t ω x = y ↔ ∃ a : ℝ, a ≤ t ∧
    Relation.ReflTransGen (interchangeStep I.bells ω) (0,x) (a,y) ∧
    ∀ e, edgeTouches e y → ∀ u ∈ I.bells e ω, u ≤ t → u ≤ a

private lemma valid_ae (I : InterchangeData d β) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ β) :
    ∀ᵐ ω ∂I.μ, valid I t ω := ae_iff.mpr (I.hπ_path t ht ht')

lemma right_pi (I : InterchangeData d β) {t : ℝ} {s : ℕ → ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ β) (h : Tendsto s atTop (𝓝 t))
    (hlo : ∀ᶠ n in atTop, t ≤ s n) (hhi : ∀ᶠ n in atTop, s n ≤ β) :
    ∀ᵐ ω ∂I.μ, ∀ x, ∀ᶠ n in atTop, I.π (s n) ω x = I.π t ω x := by
  have hvalid : ∀ᵐ ω ∂I.μ, ∀ n, t ≤ s n → s n ≤ β → valid I (s n) ω := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases h₀ : t ≤ s n ∧ s n ≤ β
    · filter_upwards [valid_ae I _ (ht.trans h₀.1) h₀.2] with _ hw
      exact fun _ _ => hw
    · exact ae_of_all _ fun _ hn hn' => (h₀ ⟨hn,hn'⟩).elim
  filter_upwards [hvalid,valid_ae I t ht ht'] with ω hg hv
  intro x
  let y := I.π t ω x
  obtain ⟨a,ha,hpath,hlast⟩ := (hv x y).mp rfl
  have he : ∀ᶠ n in atTop, ∀ e ∈ incidentEdges y, ∀ u ∈ I.bells e ω, t < u → s n < u := by
    refine (eventually_all_finite (incidentEdges y).finite_toSet).mpr fun e _ =>
      (eventually_all_finite (I.bells e ω).finite_toSet).mpr fun u _ => ?_
    by_cases hu : t < u
    · exact (h.eventually (gt_mem_nhds hu)).mono fun _ hn _ => hn
    exact Eventually.of_forall fun _ hn => (hu hn).elim
  filter_upwards [hlo,hhi,he] with n hn hn' he'
  refine (hg n hn hn' x y).mpr ⟨a,ha.trans hn,hpath,?_⟩
  intro e hy u hu hs
  exact hlast e hy u hu (le_of_not_gt fun hlt =>
    (he' e (mem_incidentEdges_iff.mpr hy) u hu hlt).not_ge hs)

end GPathTV
end
