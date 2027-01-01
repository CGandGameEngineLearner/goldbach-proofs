import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.Defs
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.HomogDefs
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2InteriorMain
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2FermiCover
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2FermiPDE

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy

/-- Full global `MP2` gradient bound `‖∇_A P‖ ≤ C_g K` on `closure Ω` for all `K ≥ K₀`,
    combining `mp2_interior_bound` with the finite Fermi cover and `mp2_fermi_chart_bound`. -/
lemma mp2_grad_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ (K₀ C_g : ℝ), 1 ≤ K₀ ∧ 0 < C_g ∧
      ∀ {K h : ℝ}, K₀ ≤ K → 0 < h → h ≤ C₀ * K ^ 2 →
        ∀ {U : Field}, hMin Ω K h U →
          ∀ z₀ ∈ closure Ω, ‖covX U z₀‖ ^ 2 + ‖covY U z₀‖ ^ 2 ≤ (C_g * K) ^ 2 := by
  obtain ⟨C_int, hCint_pos, hint⟩ := mp2_interior_bound hΩ hC₀
  obtain ⟨charts, r_min, ρ_min, δ_min, M_max, hr_min, hρ_min, hδ_min, hM_max, hch_bd, hcov⟩ :=
    exists_fermi_cover hΩ
  classical
  have hchart_ex : ∀ c : GoodFermiChart Ω, ∃ (K₀ C_b : ℝ), 1 ≤ K₀ ∧ 0 < C_b ∧
      ∀ {K h s₀ : ℝ} {U : Field}, K₀ ≤ K → 0 < h → h ≤ C₀ * K ^ 2 → hMin Ω K h U →
        s₀ ∈ Set.Icc (-c.ρ / 2) (c.ρ / 2) →
        ∀ τ ∈ Set.Icc (0 : ℝ) 9,
          ‖covX U (c.Psi (s₀, τ / K))‖ ^ 2 + ‖covY U (c.Psi (s₀, τ / K))‖ ^ 2 ≤ (C_b * K) ^ 2 :=
    fun c => mp2_fermi_chart_bound hΩ c hC₀
  let Kf : GoodFermiChart Ω → ℝ := fun c => (hchart_ex c).choose
  let Cf : GoodFermiChart Ω → ℝ := fun c => (hchart_ex c).choose_spec.choose
  have hK_ge1 : ∀ c, 1 ≤ Kf c := fun c => (hchart_ex c).choose_spec.choose_spec.1
  have hC_pos : ∀ c, 0 < Cf c := fun c => (hchart_ex c).choose_spec.choose_spec.2.1
  have hspec : ∀ c {K h s₀ : ℝ} {U : Field}, Kf c ≤ K → 0 < h → h ≤ C₀ * K ^ 2 → hMin Ω K h U →
      s₀ ∈ Set.Icc (-c.ρ / 2) (c.ρ / 2) → ∀ τ ∈ Set.Icc (0 : ℝ) 9,
      ‖covX U (c.Psi (s₀, τ / K))‖ ^ 2 + ‖covY U (c.Psi (s₀, τ / K))‖ ^ 2 ≤ (Cf c * K) ^ 2 :=
    fun c => (hchart_ex c).choose_spec.choose_spec.2.2
  let K_charts : ℝ := charts.fold max 1 Kf
  let C_charts : ℝ := charts.fold max C_int Cf
  have hK_ch : ∀ c ∈ charts, Kf c ≤ K_charts := fun c hc => by
    have : ∀ s : Finset (GoodFermiChart Ω), c ∈ s → Kf c ≤ s.fold max 1 Kf := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        intro hmem; simp only [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hmem with rfl | hm
        · exact le_max_left _ _
        · exact (ih hm).trans (le_max_right _ _)
    exact this charts hc
  have hC_ch : ∀ c ∈ charts, Cf c ≤ C_charts := fun c hc => by
    have : ∀ s : Finset (GoodFermiChart Ω), c ∈ s → Cf c ≤ s.fold max C_int Cf := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        intro hmem; simp only [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hmem with rfl | hm
        · exact le_max_left _ _
        · exact (ih hm).trans (le_max_right _ _)
    exact this charts hc
  have hC_int_le : C_int ≤ C_charts := by
    have : ∀ s : Finset (GoodFermiChart Ω), C_int ≤ s.fold max C_int Cf := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp only [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)
    exact this charts
  let K₀ : ℝ := max 1 (max (4 / r_min) K_charts)
  refine ⟨K₀, C_charts, le_max_left _ _, lt_of_lt_of_le hCint_pos hC_int_le, ?_⟩
  intro K h hK hh hh_le U hm z₀ hz₀
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  have hK_pos : 0 < K := by linarith only [hK1]
  have h4K : 4 / K ≤ r_min := by
    have h1 : 4 / r_min ≤ K := ((le_max_right 1 _).trans hK).trans' (le_max_left _ _)
    rw [div_le_iff₀ hK_pos]; have := (div_le_iff₀ hr_min).mp h1; linarith only [this]
  by_cases h_int : Metric.closedBall z₀ (4 / K) ⊆ Ω
  · have h1 := hint hK1 hh hh_le hm z₀ hz₀ h_int
    exact h1.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hC_int_le hK_pos.le) 2)
  · have hnot_rmin : ¬ Metric.closedBall z₀ r_min ⊆ Ω := fun hsub =>
      h_int ((Metric.closedBall_subset_closedBall h4K).trans hsub)
    obtain ⟨c, hc, hz_b⟩ := (hcov z₀ hz₀).resolve_left hnot_rmin
    -- Find `q ∈ frontier Ω` with `‖z₀ - q‖ ≤ 4 / K`, then use `c.htau_dist`!
    obtain ⟨w, hw_b, hw_not⟩ := Set.not_subset.mp h_int
    let A : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | z₀ + (t : ℂ) * (w - z₀) ∉ Ω}
    have hA_ne : A.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, by simpa using hw_not⟩
    have hA_bdd : BddBelow A := ⟨0, fun _ ht => ht.1.1⟩
    let t₀ := sInf A
    have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_csInf hA_ne fun _ ht => ht.1.1, csInf_le hA_bdd ⟨⟨by norm_num, le_rfl⟩, by simpa using hw_not⟩⟩
    have hA_cl : IsClosed A :=
      isClosed_Icc.inter (hΩ.1.isClosed_compl.preimage
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
    have hq_fr : z₀ + (t₀ : ℂ) * (w - z₀) ∈ frontier Ω := by
      refine ⟨?_, by rw [hΩ.1.interior_eq]; exact (hA_cl.csInf_mem hA_ne hA_bdd).2⟩
      rcases ht₀_mem.1.eq_or_lt with h0 | hpos
      · simpa [← h0] using hz₀
      · rw [Metric.mem_closure_iff]; intro ε hε
        have hct : ContinuousAt (fun t : ℝ => z₀ + (t : ℂ) * (w - z₀)) t₀ :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        obtain ⟨η, hη, hη_p⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hct.tendsto ε hε)
        let s := max 0 (t₀ - η / 2)
        have hs_lt : s < t₀ := max_lt hpos (by linarith only [hη])
        have hs_Ω : z₀ + (s : ℂ) * (w - z₀) ∈ Ω := by
          by_contra hnot
          exact not_lt_of_ge (csInf_le hA_bdd ⟨⟨le_max_left _ _, hs_lt.le.trans ht₀_mem.2⟩, hnot⟩) hs_lt
        refine ⟨z₀ + (s : ℂ) * (w - z₀), hs_Ω, ?_⟩
        have hd : dist s t₀ < η := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]; linarith only [le_max_right 0 (t₀ - η / 2), hη]
        simpa [dist_comm] using hη_p hd
    have hdz_q : ‖z₀ - (z₀ + (t₀ : ℂ) * (w - z₀))‖ ≤ 4 / K := by
      have hw_d : ‖w - z₀‖ ≤ 4 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw_b
      rw [show z₀ - (z₀ + (t₀ : ℂ) * (w - z₀)) = -(t₀ : ℂ) * (w - z₀) by ring,
          norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀_mem.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht₀_mem.2).trans hw_d
    have hz_in : z₀ ∈ Metric.ball c.p₀ c.r_cov ∩ closure Ω :=
      ⟨Metric.ball_subset_ball (by linarith only [c.hr_cov]) hz_b, hz₀⟩
    obtain ⟨p, hp, hpeq⟩ := c.hcov z₀ hz_in
    have htau_le : p.2 ≤ 8 / K := by
      have htd := c.htau_dist z₀ hz_in p hp hpeq _ hq_fr
      have h8 : 2 * (4 / K) = 8 / K := by ring
      linarith only [htd, hdz_q, h8]
    have hτ_mem : K * p.2 ∈ Set.Icc (0 : ℝ) 9 :=
      ⟨mul_nonneg hK_pos.le hp.2.1, by have := (le_div_iff₀ hK_pos).mp htau_le; linarith only [this]⟩
    have hKc : Kf c ≤ K := (hK_ch c hc).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hK))
    have h1 := hspec c hKc hh hh_le hm hp.1 (K * p.2) hτ_mem
    have hpeq' : c.Psi (p.1, K * p.2 / K) = z₀ := by
      rw [mul_div_cancel_left₀ _ hK_pos.ne', Prod.mk.eta, hpeq]
    rw [hpeq'] at h1
    exact h1.trans (pow_le_pow_left₀ (mul_nonneg (hC_pos c).le hK_pos.le) (mul_le_mul_of_nonneg_right (hC_ch c hc) hK_pos.le) 2)

end GeoMovingDisc
