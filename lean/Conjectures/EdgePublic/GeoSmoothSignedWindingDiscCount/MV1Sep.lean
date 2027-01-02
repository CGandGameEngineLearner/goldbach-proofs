import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1SepA

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

private lemma mv1_cont_pair {g : ℝ → ℝ} {s : Set ℝ} (hg : ContinuousOn g s) :
    ContinuousOn (fun x => (⟨x, g x⟩ : ℂ)) s := by
  have h1 : ContinuousOn (fun x : ℝ => (x : ℂ) + (g x : ℂ) * Complex.I) s :=
    (Complex.continuous_ofReal.comp_continuousOn continuousOn_id).add
      ((Complex.continuous_ofReal.comp_continuousOn hg).mul continuousOn_const)
  have heq : (fun x : ℝ => (⟨x, g x⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (g x : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp
  rwa [heq]

private lemma mv1_contAt_pair {g : ℝ → ℝ} {x : ℝ} (hg : ContinuousAt g x) :
    ContinuousAt (fun t => (⟨t, g t⟩ : ℂ)) x := by
  have h1 : ContinuousAt (fun t : ℝ => (t : ℂ) + (g t : ℂ) * Complex.I) x :=
    (Complex.continuous_ofReal.continuousAt.comp continuousAt_id).add
      ((Complex.continuous_ofReal.continuousAt.comp hg).mul continuousAt_const)
  have heq : (fun t : ℝ => (⟨t, g t⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (g t : ℂ) * Complex.I := by
    funext t; apply Complex.ext <;> simp
  rwa [heq]

private noncomputable def mv1RotBox (w : ℂ) (θ a b : ℝ) : Set ℂ :=
  let e := Complex.exp (Complex.I * (θ : ℂ))
  {y | (e⁻¹ * (y - w)).re ∈ Set.Ioo (-a) a ∧ (e⁻¹ * (y - w)).im ∈ Set.Ioo (-b) b}

private lemma mv1RotBox_open (w : ℂ) (θ a b : ℝ) : IsOpen (mv1RotBox w θ a b) :=
  (isOpen_Ioo.preimage (Complex.continuous_re.comp (continuous_const.mul (continuous_id.sub continuous_const)))).inter
    (isOpen_Ioo.preimage (Complex.continuous_im.comp (continuous_const.mul (continuous_id.sub continuous_const))))

private lemma mv1RotBox_cl (w : ℂ) (θ a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) :
    closure (mv1RotBox w θ a b) ⊆
      {y | ((Complex.exp (Complex.I * (θ : ℂ)))⁻¹ * (y - w)).re ∈ Set.Icc (-a) a ∧
           ((Complex.exp (Complex.I * (θ : ℂ)))⁻¹ * (y - w)).im ∈ Set.Icc (-b) b} :=
  closure_minimal (fun _ h => ⟨Set.Ioo_subset_Icc_self h.1, Set.Ioo_subset_Icc_self h.2⟩)
    ((isClosed_Icc.preimage (Complex.continuous_re.comp (continuous_const.mul (continuous_id.sub continuous_const)))).inter
     (isClosed_Icc.preimage (Complex.continuous_im.comp (continuous_const.mul (continuous_id.sub continuous_const)))))

private lemma mv1_inj_endpoint_contra {α : ℝ → ℝ} {a c d : ℝ}
    (ha : 0 < a) (hα_cont : ContinuousOn α (Set.Icc (-a) a))
    (hα_oo : ∀ t ∈ Set.Icc (-a) a, t ≠ 0 → α t ∈ Set.Ioo c d)
    (hα_inj : Set.InjOn α (Set.Icc (-a) a))
    (h0 : α 0 = c ∨ α 0 = d) : False := by
  have hL_oo := hα_oo (-a) ⟨le_rfl, by linarith⟩ (by linarith)
  have hR_oo := hα_oo a ⟨by linarith, le_rfl⟩ (by linarith)
  rcases h0 with h0c | h0d
  · set m := min (α (-a)) (α a)
    have hcm : c < m := lt_min hL_oo.1 hR_oo.1
    obtain ⟨t₁, ht₁, h1⟩ := intermediate_value_Icc' (a := -a) (b := 0) (by linarith)
      (hα_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
      (show m ∈ Set.Icc (α 0) (α (-a)) from ⟨h0c.symm ▸ hcm.le, min_le_left _ _⟩)
    obtain ⟨t₂, ht₂, h2⟩ := intermediate_value_Icc (a := 0) (b := a) (by linarith)
      (hα_cont.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
      (show m ∈ Set.Icc (α 0) (α a) from ⟨h0c.symm ▸ hcm.le, min_le_right _ _⟩)
    have ht₁_neg : t₁ < 0 := lt_of_le_of_ne ht₁.2 fun h => by rw [h, h0c] at h1; linarith
    have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂.1 fun h => by rw [← h, h0c] at h2; linarith
    have := hα_inj ⟨ht₁.1, by linarith⟩ ⟨by linarith, ht₂.2⟩ (h1.trans h2.symm)
    linarith
  · set m := max (α (-a)) (α a)
    have hmd : m < d := max_lt hL_oo.2 hR_oo.2
    obtain ⟨t₁, ht₁, h1⟩ := intermediate_value_Icc (a := -a) (b := 0) (by linarith)
      (hα_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
      (show m ∈ Set.Icc (α (-a)) (α 0) from ⟨le_max_left _ _, h0d.symm ▸ hmd.le⟩)
    obtain ⟨t₂, ht₂, h2⟩ := intermediate_value_Icc' (a := 0) (b := a) (by linarith)
      (hα_cont.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
      (show m ∈ Set.Icc (α a) (α 0) from ⟨le_max_right _ _, h0d.symm ▸ hmd.le⟩)
    have ht₁_neg : t₁ < 0 := lt_of_le_of_ne ht₁.2 fun h => by rw [h, h0d] at h1; linarith
    have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂.1 fun h => by rw [← h, h0d] at h2; linarith
    have := hα_inj ⟨ht₁.1, by linarith⟩ ⟨by linarith, ht₂.2⟩ (h1.trans h2.symm)
    linarith

private lemma mv1_good_box {K_odd : Set ℂ} {B_finset : Finset ℂ} {ε : ℝ}
    (hε_pos : 0 < ε)
    (hB_disj : ∀ b₁ ∈ B_finset, ∀ b₂ ∈ B_finset, b₁ ≠ b₂ → 2 * ε < dist b₁ b₂)
    (hreg_out : ∀ w ∈ K_odd, w ∉ B_finset → IsRegGraph K_odd w)
    (hcross_b : ∀ b ∈ B_finset, ∀ w ∈ K_odd ∩ Metric.sphere b ε,
      ∀ (γ : ℝ → ℂ) (x_s a_l a_r : ℝ), x_s ∈ Set.Ioo a_l a_r →
        ContinuousOn γ (Set.Ioo a_l a_r) → Set.InjOn γ (Set.Ioo a_l a_r) →
        γ x_s = w → (∀ x ∈ Set.Ioo a_l a_r, γ x ∈ K_odd) →
        ∃ δ : ℝ, 0 < δ ∧ x_s - δ ∈ Set.Ioo a_l a_r ∧ x_s + δ ∈ Set.Ioo a_l a_r ∧
          (((∀ x ∈ Set.Ioo x_s (x_s + δ), dist (γ x) b < ε) ∧
            (∀ x ∈ Set.Ioo (x_s - δ) x_s, ε < dist (γ x) b)) ∨
           ((∀ x ∈ Set.Ioo x_s (x_s + δ), ε < dist (γ x) b) ∧
            (∀ x ∈ Set.Ioo (x_s - δ) x_s, dist (γ x) b < ε))))
    {w : ℂ} (hwKrem : w ∈ K_odd \ ⋃ b ∈ B_finset, Metric.ball b ε) :
    let K_rem : Set ℂ := K_odd \ ⋃ b ∈ B_finset, Metric.ball b ε
    let M_set : Set ℂ := K_odd \ ⋃ b ∈ B_finset, Metric.closedBall b ε
    let S_sph_set : Set ℂ := ⋃ b ∈ B_finset, (K_odd ∩ Metric.sphere b ε)
    ∃ (θ a b : ℝ) (f : ℝ → ℝ) (L : ℝ),
      0 < a ∧ 0 < b ∧ (w ∈ S_sph_set → L = 0) ∧ (w ∈ M_set → L = -a) ∧
      ContDiffOn ℝ sm f (Set.Icc (-a) a) ∧ f 0 = 0 ∧ (∀ x ∈ Set.Icc (-a) a, |f x| < b) ∧
      let e := Complex.exp (Complex.I * (θ : ℂ))
      let φ : ℝ → ℂ := fun x => w + e * ⟨x, f x⟩
      (∀ y ∈ mv1RotBox w θ a b, y ∈ M_set ↔ ∃ x ∈ Set.Ioo L a, y = φ x) ∧
      (∀ y ∈ closure (mv1RotBox w θ a b), y ∈ K_rem ↔ ∃ x ∈ Set.Icc L a, y = φ x) ∧
      (∀ x ∈ Set.Icc L a, φ x ∈ K_rem) ∧
      (∀ x ∈ Set.Ioo L a, φ x ∈ M_set) := by
  dsimp only
  let K_rem : Set ℂ := K_odd \ ⋃ b ∈ B_finset, Metric.ball b ε
  let M_set : Set ℂ := K_odd \ ⋃ b ∈ B_finset, Metric.closedBall b ε
  let S_sph_set : Set ℂ := ⋃ b ∈ B_finset, (K_odd ∩ Metric.sphere b ε)
  have hM_sub_Krem : M_set ⊆ K_rem := fun z ⟨hzK, hz⟩ =>
    ⟨hzK, fun hm => hz (by
      obtain ⟨b, hb, hzb⟩ := Set.mem_iUnion₂.mp hm
      exact Set.mem_iUnion₂.mpr ⟨b, hb, Metric.ball_subset_closedBall hzb⟩)⟩
  have hM_disj_S : Disjoint M_set S_sph_set := Set.disjoint_left.mpr fun z hM hS => by
    obtain ⟨b, hb, _, hzs⟩ := Set.mem_iUnion₂.mp hS
    exact hM.2 (Set.mem_iUnion₂.mpr ⟨b, hb, Metric.sphere_subset_closedBall hzs⟩)
  have hnotB : w ∉ B_finset := fun hB =>
    hwKrem.2 (Set.mem_iUnion₂.mpr ⟨w, hB, Metric.mem_ball_self hε_pos⟩)
  obtain ⟨θ₀, a₀, b₀, f₀, ha₀, hb₀, hf₀_cd, hf₀_0, hf₀_bd, hiff_oo, hiff_cc⟩ := hreg_out w hwKrem.1 hnotB
  set e₀ : ℂ := Complex.exp (Complex.I * (θ₀ : ℂ))
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [show Complex.I * (θ₀ : ℂ) = (θ₀ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  have he₀_ne : e₀ ≠ 0 := Complex.exp_ne_zero _
  by_cases hwS : w ∈ S_sph_set
  · have hw_nM : w ∉ M_set := Set.disjoint_right.mp hM_disj_S hwS
    obtain ⟨bz, hbz, _, hw_sph⟩ := Set.mem_iUnion₂.mp hwS
    let γ₀ : ℝ → ℂ := fun x => w + e₀ * ⟨x, f₀ x⟩
    have hγ₀_c : ContinuousOn γ₀ (Set.Ioo (-a₀) a₀) :=
      continuousOn_const.add (continuousOn_const.mul
        (mv1_cont_pair (hf₀_cd.continuousOn.mono Set.Ioo_subset_Icc_self)))
    have hγ₀_inj : Set.InjOn γ₀ (Set.Ioo (-a₀) a₀) := fun x _ y _ hxy =>
      congrArg Complex.re (mul_left_cancel₀ he₀_ne (add_left_cancel hxy))
    have hγ₀_rot : ∀ x : ℝ, e₀⁻¹ * (γ₀ x - w) = ⟨x, f₀ x⟩ := fun x => by
      dsimp [γ₀]; rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he₀_ne, one_mul]
    have hγ₀_K : ∀ x ∈ Set.Ioo (-a₀) a₀, γ₀ x ∈ K_odd := fun x hx =>
      (hiff_oo (γ₀ x)
        (by rw [hγ₀_rot x]; exact hx)
        (by rw [hγ₀_rot x]; exact abs_lt.mp (hf₀_bd x (Set.Ioo_subset_Icc_self hx)))).mpr
        (by rw [hγ₀_rot x])
    obtain ⟨δ_c, hδc_pos, hδc_l, hδc_r, hsign⟩ := hcross_b bz hbz w ⟨hwKrem.1, hw_sph⟩ γ₀ 0 (-a₀) a₀
      ⟨by linarith, ha₀⟩ hγ₀_c hγ₀_inj (by simp [γ₀, hf₀_0, show (⟨0, 0⟩ : ℂ) = 0 from rfl]) hγ₀_K
    have hflip_ex : ∃ (θ : ℝ) (f : ℝ → ℝ),
        ContDiffOn ℝ sm f (Set.Icc (-δ_c) δ_c) ∧ f 0 = 0 ∧ (∀ x ∈ Set.Icc (-δ_c) δ_c, |f x| < b₀) ∧
        let e := Complex.exp (Complex.I * (θ : ℂ))
        (∀ y : ℂ, (e⁻¹ * (y - w)).re ∈ Set.Icc (-δ_c) δ_c → (e⁻¹ * (y - w)).im ∈ Set.Icc (-b₀) b₀ →
          (y ∈ K_odd ↔ (e⁻¹ * (y - w)).im = f (e⁻¹ * (y - w)).re)) ∧
        (∀ x ∈ Set.Ioo (-δ_c) 0, dist (w + e * ⟨x, f x⟩) bz < ε) ∧
        (∀ x ∈ Set.Ioo 0 δ_c, ε < dist (w + e * ⟨x, f x⟩) bz) := by
      have hsub_cc : Set.Icc (-δ_c) δ_c ⊆ Set.Icc (-a₀) a₀ := fun x hx =>
        ⟨by linarith [hx.1, hδc_l.1], by linarith [hx.2, hδc_r.2]⟩
      rcases hsign with ⟨hR_in, hL_out⟩ | ⟨hR_out, hL_in⟩
      · have he_eq : Complex.exp (Complex.I * ((θ₀ + Real.pi : ℝ) : ℂ)) = -e₀ := by
          dsimp only [e₀]
          push_cast; rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]; ring
        refine ⟨θ₀ + Real.pi, fun x => -f₀ (-x), ?_, by simp [hf₀_0],
          fun x hx => by rw [abs_neg]; exact hf₀_bd (-x) (hsub_cc ⟨by linarith [hx.2], by linarith [hx.1]⟩),
          ?_, ?_, ?_⟩
        · exact ((hf₀_cd.mono hsub_cc).comp contDiffOn_id.neg (fun x hx => ⟨by dsimp [id]; linarith [hx.2], by dsimp [id]; linarith [hx.1]⟩)).neg
        · intro y h1 h2
          have hu_eq : (Complex.exp (Complex.I * ((θ₀ + Real.pi : ℝ) : ℂ)))⁻¹ * (y - w) = -(e₀⁻¹ * (y - w)) := by
            rw [he_eq, inv_neg, neg_mul]
          have h1' : (e₀⁻¹ * (y - w)).re ∈ Set.Icc (-a₀) a₀ :=
            hsub_cc ⟨by rw [hu_eq, Complex.neg_re] at h1; linarith [h1.2], by rw [hu_eq, Complex.neg_re] at h1; linarith [h1.1]⟩
          have h2' : (e₀⁻¹ * (y - w)).im ∈ Set.Icc (-b₀) b₀ :=
            ⟨by rw [hu_eq, Complex.neg_im] at h2; linarith [h2.2], by rw [hu_eq, Complex.neg_im] at h2; linarith [h2.1]⟩
          rw [hiff_cc y h1' h2', hu_eq, Complex.neg_re, Complex.neg_im]; dsimp only; rw [neg_neg]
          constructor <;> intro h <;> linarith
        · intro x hx
          rw [he_eq, show w + -e₀ * ⟨x, -f₀ (-x)⟩ = γ₀ (-x) by
            dsimp [γ₀]; rw [neg_mul, ← mul_neg]; congr 2; apply Complex.ext <;> simp]
          exact hR_in (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        · intro x hx
          rw [he_eq, show w + -e₀ * ⟨x, -f₀ (-x)⟩ = γ₀ (-x) by
            dsimp [γ₀]; rw [neg_mul, ← mul_neg]; congr 2; apply Complex.ext <;> simp]
          exact hL_out (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      · refine ⟨θ₀, f₀, hf₀_cd.mono hsub_cc, hf₀_0, fun x hx => hf₀_bd x (hsub_cc hx),
          fun y h1 h2 => hiff_cc y (hsub_cc h1) h2,
          fun x hx => hL_in x ⟨by linarith [hx.1], hx.2⟩,
          fun x hx => hR_out x ⟨hx.1, by linarith [hx.2]⟩⟩
    obtain ⟨θ, f, hf_cd, hf0, hf_bd, hiff_f, hL_in, hR_out⟩ := hflip_ex
    set e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have he_norm : ‖e‖ = 1 := by
      dsimp only [e]
      rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
    have he_ne : e ≠ 0 := Complex.exp_ne_zero _
    have hgap : ∀ b' ∈ B_finset, b' ≠ bz → 0 < dist w b' - ε := fun b' hb' hne => by
      have htri := dist_triangle bz w b'; rw [dist_comm bz w] at htri
      have hbd := hB_disj bz hbz b' hb' hne.symm
      rw [Metric.mem_sphere] at hw_sph; linarith
    have hro_ex : ∃ r_oth : ℝ, 0 < r_oth ∧ r_oth ≤ δ_c / 2 ∧ r_oth ≤ b₀ / 2 ∧
        ∀ b' ∈ B_finset, b' ≠ bz → r_oth ≤ (dist w b' - ε) / 4 := by
      by_cases h : (B_finset.erase bz).Nonempty
      · refine ⟨min (δ_c / 2) (min (b₀ / 2) ((B_finset.erase bz).inf' h (fun b' => (dist w b' - ε) / 4))),
          lt_min (half_pos hδc_pos) (lt_min (half_pos hb₀) ((Finset.lt_inf'_iff h).mpr fun b' hb' =>
            div_pos (hgap b' (Finset.mem_erase.mp hb').2 (Finset.mem_erase.mp hb').1) (by norm_num))),
          min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), fun b' hb' hne =>
            (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hne, hb'⟩)))⟩
      · exact ⟨min (δ_c / 2) (b₀ / 2), lt_min (half_pos hδc_pos) (half_pos hb₀),
          min_le_left _ _, min_le_right _ _, fun b' hb' hne =>
            absurd ⟨b', Finset.mem_erase.mpr ⟨hne, hb'⟩⟩ h⟩
    obtain ⟨r_oth, hro_pos, hro_δ, hro_b0, hro_oth⟩ := hro_ex
    set a := r_oth / 2
    have ha_def : a = r_oth / 2 := rfl
    have ha_pos : 0 < a := half_pos hro_pos
    have ha_lt_δ : a < δ_c := by linarith
    have ha_lt_b0 : a < b₀ := by linarith
    have hcl_miss_oth : ∀ y : ℂ, (e⁻¹ * (y - w)).re ∈ Set.Icc (-a) a →
        (e⁻¹ * (y - w)).im ∈ Set.Icc (-a) a →
        ∀ b' ∈ B_finset, b' ≠ bz → y ∉ Metric.closedBall b' ε := fun y h1 h2 b' hb' hne hyb => by
      have hd_yw : dist y w ≤ 2 * a := by
        rw [dist_eq_norm, show ‖y - w‖ = ‖e⁻¹ * (y - w)‖ by
          rw [norm_mul, norm_inv, he_norm, inv_one, one_mul]]
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [abs_le.mpr h1, abs_le.mpr h2])
      have htri := dist_triangle w y b'; rw [dist_comm w y] at htri
      have hg := hgap b' hb' hne; have hle := hro_oth b' hb' hne
      rw [Metric.mem_closedBall] at hyb; linarith
    obtain ⟨a₁, ha₁_pos, ha₁⟩ := Metric.eventually_nhds_iff.mp
      ((continuous_abs.continuousAt.comp
        (((hf_cd.mono Set.Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-δ_c) δ_c from ⟨by linarith, hδc_pos⟩))).continuousAt)).tendsto.eventually
        (isOpen_Iio.mem_nhds (show |f 0| < a by rw [hf0, abs_zero]; exact ha_pos)))
    set a' := min a (a₁ / 2)
    have ha'_pos : 0 < a' := lt_min ha_pos (half_pos ha₁_pos)
    have ha'_le : a' ≤ a := min_le_left _ _
    have ha'_a1 : a' ≤ a₁ / 2 := min_le_right _ _
    have hf_bd' : ∀ x ∈ Set.Icc (-a') a', |f x| < a := fun x hx =>
      ha₁ (y := x) (by rw [Real.dist_eq, sub_zero]; linarith [abs_le.mpr hx])
    have hrot_id : ∀ x : ℝ, e⁻¹ * (w + e * ⟨x, f x⟩ - w) = ⟨x, f x⟩ := fun x => by
      rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]
    have hφ_mem_Krem : ∀ x ∈ Set.Icc 0 a', w + e * ⟨x, f x⟩ ∈ K_rem := fun x hx => by
      let pt : ℂ := w + e * ⟨x, f x⟩
      have hrot_pt : e⁻¹ * (pt - w) = ⟨x, f x⟩ := hrot_id x
      have hx_rot : (e⁻¹ * (pt - w)).re ∈ Set.Icc (-a) a := by
        rw [hrot_pt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hxr : (e⁻¹ * (pt - w)).re ∈ Set.Icc (-δ_c) δ_c :=
        ⟨by linarith [hx_rot.1], by linarith [hx_rot.2]⟩
      have hfb := abs_lt.mp (hf_bd' x ⟨by linarith [hx.1], hx.2⟩)
      have hy_rot : (e⁻¹ * (pt - w)).im ∈ Set.Icc (-a) a := by
        rw [hrot_pt]; exact ⟨hfb.1.le, hfb.2.le⟩
      have hxi : (e⁻¹ * (pt - w)).im ∈ Set.Icc (-b₀) b₀ :=
        ⟨by linarith [hy_rot.1], by linarith [hy_rot.2]⟩
      have hK : pt ∈ K_odd := (hiff_f pt hxr hxi).mpr (by rw [hrot_pt])
      refine ⟨hK, fun hm => ?_⟩
      obtain ⟨b', hb', hyb'⟩ := Set.mem_iUnion₂.mp hm
      by_cases heq : b' = bz
      · rw [heq, Metric.mem_ball] at hyb'
        rcases hx.1.eq_or_lt with rfl | hxp
        · rw [hf0, show (⟨0, 0⟩ : ℂ) = 0 from rfl, mul_zero, add_zero] at hyb'
          rw [Metric.mem_sphere] at hw_sph; linarith
        · linarith [hR_out x ⟨hxp, by linarith [hx.2]⟩]
      · have hcb : pt ∈ Metric.closedBall b' ε := Metric.ball_subset_closedBall hyb'
        exact hcl_miss_oth pt hx_rot hy_rot b' hb' heq hcb
    have hφ_mem_M : ∀ x ∈ Set.Ioo 0 a', w + e * ⟨x, f x⟩ ∈ M_set := fun x hx => by
      let pt : ℂ := w + e * ⟨x, f x⟩
      refine ⟨(hφ_mem_Krem x ⟨hx.1.le, hx.2.le⟩).1, fun hm => ?_⟩
      obtain ⟨b', hb', hyb'⟩ := Set.mem_iUnion₂.mp hm
      have hfb := abs_lt.mp (hf_bd' x ⟨by linarith [hx.1], hx.2.le⟩)
      have hx_rot : (e⁻¹ * (pt - w)).re ∈ Set.Icc (-a) a := by
        have hrot_pt : e⁻¹ * (pt - w) = ⟨x, f x⟩ := hrot_id x
        rw [hrot_pt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hy_rot : (e⁻¹ * (pt - w)).im ∈ Set.Icc (-a) a := by
        have hrot_pt : e⁻¹ * (pt - w) = ⟨x, f x⟩ := hrot_id x
        rw [hrot_pt]; exact ⟨hfb.1.le, hfb.2.le⟩
      by_cases heq : b' = bz
      · rw [heq, Metric.mem_closedBall] at hyb'
        linarith [hR_out x ⟨hx.1, by linarith [hx.2]⟩]
      · exact hcl_miss_oth pt hx_rot hy_rot b' hb' heq hyb'
    refine ⟨θ, a', a, f, 0, ha'_pos, ha_pos, fun _ => rfl, fun hM => absurd hM hw_nM,
      hf_cd.mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩), hf0, hf_bd', ?_, ?_, hφ_mem_Krem, hφ_mem_M⟩
    · intro y hy; constructor
      · intro hyM
        set u := e⁻¹ * (y - w)
        have h1 : u.re ∈ Set.Icc (-δ_c) δ_c := ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
        have h2 : u.im ∈ Set.Icc (-b₀) b₀ := ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
        have him : u.im = f u.re := (hiff_f y h1 h2).mp hyM.1
        have hyeq : y = w + e * ⟨u.re, f u.re⟩ := by
          have : u = ⟨u.re, f u.re⟩ := Complex.ext rfl him
          rw [← this]; dsimp [u]; rw [← mul_assoc, mul_inv_cancel₀ he_ne, one_mul]; ring
        have hpos : 0 < u.re := by
          by_contra hle; push Not at hle
          rcases hle.eq_or_lt with h0 | hlt
          · have hyw : y = w := by rw [hyeq, h0, hf0, show (⟨0, 0⟩ : ℂ) = 0 from rfl, mul_zero, add_zero]
            exact hyM.2 (Set.mem_iUnion₂.mpr ⟨bz, hbz, hyw ▸ Metric.sphere_subset_closedBall hw_sph⟩)
          · have hd := hL_in u.re ⟨by linarith [hy.1.1], hlt⟩
            rw [← hyeq] at hd
            exact hyM.2 (Set.mem_iUnion₂.mpr ⟨bz, hbz, Metric.ball_subset_closedBall (Metric.mem_ball.mpr hd)⟩)
        exact ⟨u.re, ⟨hpos, hy.1.2⟩, hyeq⟩
      · rintro ⟨x, hx, rfl⟩; exact hφ_mem_M x hx
    · intro y hy; constructor
      · intro hyK
        have hbc := mv1RotBox_cl w θ a' a ha'_pos ha_pos hy
        set u := e⁻¹ * (y - w)
        have h1 : u.re ∈ Set.Icc (-δ_c) δ_c := ⟨by linarith [hbc.1.1], by linarith [hbc.1.2]⟩
        have h2 : u.im ∈ Set.Icc (-b₀) b₀ := ⟨by linarith [hbc.2.1], by linarith [hbc.2.2]⟩
        have him : u.im = f u.re := (hiff_f y h1 h2).mp hyK.1
        have hyeq : y = w + e * ⟨u.re, f u.re⟩ := by
          have : u = ⟨u.re, f u.re⟩ := Complex.ext rfl him
          rw [← this]; dsimp [u]; rw [← mul_assoc, mul_inv_cancel₀ he_ne, one_mul]; ring
        have hnn : 0 ≤ u.re := by
          by_contra hlt; push Not at hlt
          have hd := hL_in u.re ⟨by linarith [hbc.1.1], hlt⟩
          rw [← hyeq] at hd
          exact hyK.2 (Set.mem_iUnion₂.mpr ⟨bz, hbz, Metric.mem_ball.mpr hd⟩)
        exact ⟨u.re, ⟨hnn, hbc.1.2⟩, hyeq⟩
      · rintro ⟨x, hx, rfl⟩; exact hφ_mem_Krem x hx
  · have hwM : w ∈ M_set := ⟨hwKrem.1, fun hcb => by
      obtain ⟨b, hb, hwb⟩ := Set.mem_iUnion₂.mp hcb
      have hnb : ¬(w ∈ Metric.ball b ε) := fun h => hwKrem.2 (Set.mem_iUnion₂.mpr ⟨b, hb, h⟩)
      exact hwS (Set.mem_iUnion₂.mpr ⟨b, hb, hwKrem.1, Metric.mem_sphere.mpr (le_antisymm hwb (not_lt.mp hnb))⟩)⟩
    have hmin_gap : ∃ ρ : ℝ, 0 < ρ ∧ ∀ b' ∈ B_finset, Metric.closedBall w ρ ∩ Metric.closedBall b' ε = ∅ := by
      by_cases hneB : B_finset.Nonempty
      · have hpos_b : ∀ b' ∈ B_finset, 0 < dist w b' - ε := fun b' hb' => by
          have : ¬(dist w b' ≤ ε) := fun h => hwM.2 (Set.mem_iUnion₂.mpr ⟨b', hb', h⟩)
          linarith
        refine ⟨B_finset.inf' hneB (fun b' => (dist w b' - ε) / 2),
          (Finset.lt_inf'_iff hneB).mpr fun b' hb' => half_pos (hpos_b b' hb'),
          fun b' hb' => Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hy1, hy2⟩ => ?_⟩
        have hle := Finset.inf'_le (fun b' => (dist w b' - ε) / 2) hb'
        have := dist_triangle w y b'; rw [dist_comm w y] at this
        have hpg := hpos_b b' hb'
        rw [Metric.mem_closedBall] at hy1 hy2; linarith
      · exact ⟨1, one_pos, fun b' hb' => absurd ⟨b', hb'⟩ hneB⟩
    obtain ⟨ρ, hρ_pos, hρ_miss⟩ := hmin_gap
    set b := min (b₀ / 2) (ρ / 4)
    have hb_pos : 0 < b := lt_min (half_pos hb₀) (by positivity)
    obtain ⟨a₁, ha₁_pos, ha₁⟩ := Metric.eventually_nhds_iff.mp
      ((continuous_abs.continuousAt.comp
        (((hf₀_cd.mono Set.Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-a₀) a₀ from ⟨by linarith, ha₀⟩))).continuousAt)).tendsto.eventually
        (isOpen_Iio.mem_nhds (show |f₀ 0| < b by rw [hf₀_0, abs_zero]; exact hb_pos)))
    set a := min (min (a₀ / 2) (ρ / 4)) (a₁ / 2)
    have ha_pos : 0 < a := lt_min (lt_min (half_pos ha₀) (by positivity)) (half_pos ha₁_pos)
    have ha_a1 : a ≤ a₁ / 2 := min_le_right _ _
    have ha_a0 : a ≤ a₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hb_b0 : b ≤ b₀ / 2 := min_le_left _ _
    have hf_bd' : ∀ x ∈ Set.Icc (-a) a, |f₀ x| < b := fun x hx =>
      ha₁ (y := x) (by rw [Real.dist_eq, sub_zero]; linarith [abs_le.mpr hx])
    have hmiss_cc : ∀ y : ℂ, (e₀⁻¹ * (y - w)).re ∈ Set.Icc (-a) a →
        (e₀⁻¹ * (y - w)).im ∈ Set.Icc (-b) b → y ∉ ⋃ b' ∈ B_finset, Metric.closedBall b' ε :=
      fun y h1 h2 hm => by
        obtain ⟨b', hb', hyb'⟩ := Set.mem_iUnion₂.mp hm
        have hd : dist y w ≤ ρ := by
          rw [dist_eq_norm, show ‖y - w‖ = ‖e₀⁻¹ * (y - w)‖ by
            rw [norm_mul, norm_inv, he₀_norm, inv_one, one_mul]]
          have h1a : a ≤ ρ / 4 := (min_le_left _ _).trans (min_le_right _ _)
          have h2b : b ≤ ρ / 4 := min_le_right _ _
          exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [abs_le.mpr h1, abs_le.mpr h2])
        have : y ∈ Metric.closedBall w ρ ∩ Metric.closedBall b' ε := ⟨hd, hyb'⟩
        rw [hρ_miss b' hb'] at this; exact this
    have hrot_id : ∀ x : ℝ, e₀⁻¹ * (w + e₀ * ⟨x, f₀ x⟩ - w) = ⟨x, f₀ x⟩ := fun x => by
      rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he₀_ne, one_mul]
    have hφ_M : ∀ x ∈ Set.Icc (-a) a, w + e₀ * ⟨x, f₀ x⟩ ∈ M_set := fun x hx => by
      have h1 : x ∈ Set.Icc (-a₀) a₀ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h2 : f₀ x ∈ Set.Icc (-b₀) b₀ :=
        ⟨by linarith [(abs_lt.mp (hf_bd' x hx)).1], by linarith [(abs_lt.mp (hf_bd' x hx)).2]⟩
      have hK : w + e₀ * ⟨x, f₀ x⟩ ∈ K_odd :=
        (hiff_cc _ (by rw [hrot_id x]; exact h1) (by rw [hrot_id x]; exact h2)).mpr (by rw [hrot_id x])
      exact ⟨hK, hmiss_cc _ (by rw [hrot_id x]; exact hx) (by rw [hrot_id x]; exact abs_le.mp (hf_bd' x hx).le)⟩
    refine ⟨θ₀, a, b, f₀, -a, ha_pos, hb_pos, fun h => absurd h hwS, fun _ => rfl,
      hf₀_cd.mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩),
      hf₀_0, hf_bd', ?_, ?_, fun x hx => hM_sub_Krem (hφ_M x hx), fun x hx => hφ_M x ⟨hx.1.le, hx.2.le⟩⟩
    · intro y hy; constructor
      · intro hyK
        set u := e₀⁻¹ * (y - w)
        have him : u.im = f₀ u.re := (hiff_oo y ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
          ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩).mp hyK.1
        refine ⟨u.re, hy.1, ?_⟩
        have hu : u = ⟨u.re, f₀ u.re⟩ := Complex.ext rfl him
        rw [← hu]; dsimp [u]; rw [← mul_assoc, mul_inv_cancel₀ he₀_ne, one_mul]; ring
      · rintro ⟨x, hx, rfl⟩; exact hφ_M x ⟨hx.1.le, hx.2.le⟩
    · intro y hy; constructor
      · intro hyK
        have hbc := mv1RotBox_cl w θ₀ a b ha_pos hb_pos hy
        set u := e₀⁻¹ * (y - w)
        have him : u.im = f₀ u.re := (hiff_cc y ⟨by linarith [hbc.1.1], by linarith [hbc.1.2]⟩
          ⟨by linarith [hbc.2.1], by linarith [hbc.2.2]⟩).mp hyK.1
        refine ⟨u.re, hbc.1, ?_⟩
        have hu : u = ⟨u.re, f₀ u.re⟩ := Complex.ext rfl him
        rw [← hu]; dsimp [u]; rw [← mul_assoc, mul_inv_cancel₀ he₀_ne, one_mul]; ring
      · rintro ⟨x, hx, rfl⟩; exact hM_sub_Krem (hφ_M x hx)

private lemma mv1_two_sides_contra {U_rem : Set ℂ} {q w₀ : ℂ} {θv θg av bv c d t_end : ℝ}
    {fv fg : ℝ → ℝ} {C : Set ℂ} {p_false p_true : ℂ}
    (hav : 0 < av) (hfv_cd : ContDiffOn ℝ sm fv (Set.Icc (-av) av)) (hfv_0 : fv 0 = 0)
    (hfv_bd : ∀ x ∈ Set.Icc (-av) av, |fv x| < bv)
    (hv_iff_M : ∀ y ∈ mv1RotBox q θv av bv, y ∈ U_rem ↔ ∃ x ∈ Set.Ioo (-av) av, x ≠ 0 ∧ y = q + Complex.exp (Complex.I * (θv : ℂ)) * ⟨x, fv x⟩)
    (hC_eq : C = (fun x => w₀ + Complex.exp (Complex.I * (θg : ℂ)) * ⟨x, fg x⟩) '' Set.Ioo c d)
    (hφ_end : w₀ + Complex.exp (Complex.I * (θg : ℂ)) * ⟨t_end, fg t_end⟩ = q)
    (ht_end : t_end = c ∨ t_end = d)
    (hpf : p_false = q + Complex.exp (Complex.I * (θv : ℂ)) * ⟨-(av / 2), fv (-(av / 2))⟩)
    (hpt : p_true = q + Complex.exp (Complex.I * (θv : ℂ)) * ⟨av / 2, fv (av / 2)⟩)
    (hcf : connectedComponentIn U_rem p_false = C)
    (hct : connectedComponentIn U_rem p_true = C) : False := by
  let φv : ℝ → ℂ := fun x => q + Complex.exp (Complex.I * (θv : ℂ)) * ⟨x, fv x⟩
  let φg : ℝ → ℂ := fun x => w₀ + Complex.exp (Complex.I * (θg : ℂ)) * ⟨x, fg x⟩
  have hrot_v : ∀ x : ℝ, (Complex.exp (Complex.I * (θv : ℂ)))⁻¹ * (φv x - q) = ⟨x, fv x⟩ := fun x => by
    dsimp [φv]; rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
  have hsub_u : ∀ (L' R' x₀ t : ℝ) (p₀ : ℂ),
      (∀ x ∈ Set.Ioo L' R', x ∈ Set.Ioo (-av) av ∧ x ≠ 0) →
      x₀ ∈ Set.Ioo L' R' → t ∈ Set.Ioo L' R' →
      p₀ = φv x₀ → connectedComponentIn U_rem p₀ = C → φv t ∈ C := fun L' R' x₀ t p₀ hLR h1 h2 hp0 hc => by
    have hsub_U : ∀ x ∈ Set.Ioo L' R', φv x ∈ U_rem := fun x hx => by
      have ⟨hxo, hxne⟩ := hLR x hx
      have hfb := abs_lt.mp (hfv_bd x (Set.Ioo_subset_Icc_self hxo))
      have hb : φv x ∈ mv1RotBox q θv av bv := by
        change ((Complex.exp (Complex.I * (θv : ℂ)))⁻¹ * (φv x - q)).re ∈ Set.Ioo (-av) av ∧
          ((Complex.exp (Complex.I * (θv : ℂ)))⁻¹ * (φv x - q)).im ∈ Set.Ioo (-bv) bv
        rw [hrot_v x]; exact ⟨hxo, hfb⟩
      exact (hv_iff_M (φv x) hb).mpr ⟨x, hxo, hxne, rfl⟩
    have hcont : ContinuousOn φv (Set.Ioo L' R') :=
      continuousOn_const.add (continuousOn_const.mul (mv1_cont_pair
        (hfv_cd.continuousOn.mono fun x hx => Set.Ioo_subset_Icc_self (hLR x hx).1)))
    have hmem := (isPreconnected_Ioo.image φv hcont).subset_connectedComponentIn
      ⟨x₀, h1, hp0.symm⟩ (fun _ ⟨u, hu, hqu⟩ => hqu ▸ hsub_U u hu) ⟨t, h2, rfl⟩
    rwa [hc] at hmem
  have hboth_in : ∀ t ∈ Set.Ioo (-av) av, t ≠ 0 → φv t ∈ C := fun t ht htne => by
    rcases lt_or_gt_of_ne htne with htn | htp
    · exact hsub_u (-av) 0 (-(av / 2)) t p_false (fun x hx => ⟨⟨hx.1, by linarith [hx.2]⟩, hx.2.ne⟩)
        ⟨by linarith, by linarith⟩ ⟨ht.1, htn⟩ hpf hcf
    · exact hsub_u 0 av (av / 2) t p_true (fun x hx => ⟨⟨by linarith [hx.1], hx.2⟩, hx.1.ne'⟩)
        ⟨by linarith, by linarith⟩ ⟨htp, ht.2⟩ hpt hct
  let ψ_map : ℂ → ℝ := fun z => ((Complex.exp (Complex.I * (θg : ℂ)))⁻¹ * (z - w₀)).re
  have hψ_φ : ∀ x : ℝ, ψ_map (φg x) = x := fun x => by
    dsimp [ψ_map, φg]; rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
  let α : ℝ → ℝ := fun t => ψ_map (φv t)
  have hα_cont : ContinuousOn α (Set.Icc (-(av / 2)) (av / 2)) :=
    (Complex.continuous_re.comp (continuous_const.mul (continuous_id.sub continuous_const))).comp_continuousOn
      (continuousOn_const.add (continuousOn_const.mul (mv1_cont_pair
        (hfv_cd.continuousOn.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))))
  have hφv0 : φv 0 = q := by simp [φv, hfv_0, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  have hα_0 : α 0 = t_end := by dsimp [α]; rw [hφv0, ← hφ_end, hψ_φ]
  have hα_oo : ∀ t ∈ Set.Icc (-(av / 2)) (av / 2), t ≠ 0 → α t ∈ Set.Ioo c d := fun t ht ht0 => by
    have hm : φv t ∈ φg '' Set.Ioo c d := by
      rw [← hC_eq]; exact hboth_in t ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht0
    obtain ⟨x, hx, hxt⟩ := hm
    have : α t = x := by dsimp [α]; rw [← hxt, hψ_φ]
    rwa [this]
  have hα_inj : Set.InjOn α (Set.Icc (-(av / 2)) (av / 2)) := fun t₁ ht₁ t₂ ht₂ heq => by
    have hφ_t : ∀ t ∈ Set.Icc (-(av / 2)) (av / 2), φg (α t) = φv t := fun t ht => by
      by_cases ht0 : t = 0
      · subst ht0; rw [hα_0]; dsimp only [φg]; rw [hφ_end, hφv0]
      · have hm : φv t ∈ φg '' Set.Ioo c d := by
          rw [← hC_eq]; exact hboth_in t ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht0
        obtain ⟨x, _, hxt⟩ := hm
        have : α t = x := by dsimp [α]; rw [← hxt, hψ_φ]
        rw [this, hxt]
    have heq_v : φv t₁ = φv t₂ := by rw [← hφ_t t₁ ht₁, ← hφ_t t₂ ht₂, heq]
    exact congrArg Complex.re (mul_left_cancel₀ (Complex.exp_ne_zero _) (add_left_cancel heq_v))
  exact mv1_inj_endpoint_contra (half_pos hav) hα_cont hα_oo hα_inj (ht_end.imp (hα_0.trans ·) (hα_0.trans ·))

private lemma mv1_v_box {K_rem M_set S_sph_set : Set ℂ} {S_cut S_sph : Finset ℂ}
    (hKrem_eq_union : K_rem = M_set ∪ S_sph_set)
    (hM_sub_Krem : M_set ⊆ K_rem)
    (hScut_sub : (S_cut : Set ℂ) ⊆ K_rem)
    (hSsph_iff : ∀ w : ℂ, w ∈ S_sph ↔ w ∈ S_sph_set)
    (hSsph_sub_Scut : S_sph ⊆ S_cut)
    (hgood_box : ∀ w ∈ K_rem, ∃ (θ a b : ℝ) (f : ℝ → ℝ) (L : ℝ),
      0 < a ∧ 0 < b ∧ (w ∈ S_sph_set → L = 0) ∧ (w ∈ M_set → L = -a) ∧
      ContDiffOn ℝ sm f (Set.Icc (-a) a) ∧ f 0 = 0 ∧ (∀ x ∈ Set.Icc (-a) a, |f x| < b) ∧
      let e := Complex.exp (Complex.I * (θ : ℂ))
      let φ : ℝ → ℂ := fun x => w + e * ⟨x, f x⟩
      (∀ y ∈ mv1RotBox w θ a b, y ∈ M_set ↔ ∃ x ∈ Set.Ioo L a, y = φ x) ∧
      (∀ y ∈ closure (mv1RotBox w θ a b), y ∈ K_rem ↔ ∃ x ∈ Set.Icc L a, y = φ x) ∧
      (∀ x ∈ Set.Icc L a, φ x ∈ K_rem) ∧
      (∀ x ∈ Set.Ioo L a, φ x ∈ M_set))
    {v : ℂ} (hvS : v ∈ S_cut) :
    ∃ (θ a b : ℝ) (f : ℝ → ℝ) (L : ℝ),
      0 < a ∧ 0 < b ∧ (v ∈ S_sph → L = 0) ∧ (v ∉ S_sph → L = -a) ∧
      ContDiffOn ℝ sm f (Set.Icc (-a) a) ∧ f 0 = 0 ∧ (∀ x ∈ Set.Icc (-a) a, |f x| < b) ∧
      let e := Complex.exp (Complex.I * (θ : ℂ))
      let φ : ℝ → ℂ := fun x => v + e * ⟨x, f x⟩
      (∀ y ∈ mv1RotBox v θ a b, y ∈ K_rem \ (S_cut : Set ℂ) ↔ ∃ x ∈ Set.Ioo L a, x ≠ 0 ∧ y = φ x) := by
  let U_rem : Set ℂ := K_rem \ (S_cut : Set ℂ)
  have hUrem_sub_M : U_rem ⊆ M_set := fun y ⟨hyK, hyS⟩ =>
    (show y ∈ M_set ∪ S_sph_set by rw [← hKrem_eq_union]; exact hyK).resolve_right fun h =>
      hyS (hSsph_sub_Scut ((hSsph_iff y).mpr h))
  obtain ⟨θ, a₀, b₀, f, L₀, ha₀, hb₀, hLS, hLM, hf_cd, hf0, _, hiff_oo, _, _, hφ_M⟩ :=
    hgood_box v (hScut_sub hvS)
  set e := Complex.exp (Complex.I * (θ : ℂ))
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have hρ_ex : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ a₀ ∧ ρ ≤ b₀ ∧ ∀ z ∈ S_cut.erase v, ρ ≤ dist z v / 4 := by
    by_cases h : (S_cut.erase v).Nonempty
    · exact ⟨min (min a₀ b₀) ((S_cut.erase v).inf' h (fun z => dist z v / 4)),
        lt_min (lt_min ha₀ hb₀) ((Finset.lt_inf'_iff h).mpr fun z hz =>
          div_pos (dist_pos.mpr (Finset.mem_erase.mp hz).1) (by norm_num)),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        fun z hz => (min_le_right _ _).trans (Finset.inf'_le _ hz)⟩
    · exact ⟨min a₀ b₀, lt_min ha₀ hb₀, min_le_left _ _, min_le_right _ _,
        fun z hz => absurd ⟨z, hz⟩ h⟩
  obtain ⟨ρ, hρ_pos, hρ_a0, hρ_b0, hρ_oth⟩ := hρ_ex
  set a₁ : ℝ := ρ / 2
  have ha₁_def : a₁ = ρ / 2 := rfl
  have ha₁_pos : 0 < a₁ := half_pos hρ_pos
  have ha₁_le_a0 : a₁ ≤ a₀ := by linarith
  have ha₁_le_b0 : a₁ ≤ b₀ := by linarith
  obtain ⟨a₂, ha₂_pos, ha₂⟩ := Metric.eventually_nhds_iff.mp
    ((continuous_abs.continuousAt.comp
      (((hf_cd.mono Set.Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-a₀) a₀ from ⟨by linarith, ha₀⟩))).continuousAt)).tendsto.eventually
      (isOpen_Iio.mem_nhds (show |f 0| < a₁ by rw [hf0, abs_zero]; exact ha₁_pos)))
  set a := min a₁ (a₂ / 2)
  have ha_pos : 0 < a := lt_min ha₁_pos (half_pos ha₂_pos)
  have ha_le_a1 : a ≤ a₁ := min_le_left _ _
  have ha_le_a2 : a ≤ a₂ / 2 := min_le_right _ _
  set L := if v ∈ S_sph then (0 : ℝ) else -a
  have hmiss : ∀ y ∈ mv1RotBox v θ a a₁, y ∈ S_cut → y = v := fun y hy hyS => by
    by_contra hne
    have hle := hρ_oth y (Finset.mem_erase.mpr ⟨hne, hyS⟩)
    have hd : dist y v < a + a₁ := by
      rw [dist_eq_norm, show ‖y - v‖ = ‖e⁻¹ * (y - v)‖ by rw [norm_mul, norm_inv, he_norm, inv_one, one_mul]]
      have h1 := abs_lt.mpr hy.1; have h2 := abs_lt.mpr hy.2
      exact lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) (by linarith)
    linarith
  refine ⟨θ, a, a₁, f, L, ha_pos, ha₁_pos, fun h => by simp [L, h], fun h => by simp [L, h],
    hf_cd.mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩),
    hf0, fun x hx => ha₂ (y := x) (by rw [Real.dist_eq, sub_zero]; linarith [abs_le.mpr hx]), ?_⟩
  dsimp only
  intro y hy
  obtain ⟨hy1, hy2⟩ : (e⁻¹ * (y - v)).re ∈ Set.Ioo (-a) a ∧ (e⁻¹ * (y - v)).im ∈ Set.Ioo (-a₁) a₁ := hy
  have hy0 : y ∈ mv1RotBox v θ a₀ b₀ := by
    change (e⁻¹ * (y - v)).re ∈ Set.Ioo (-a₀) a₀ ∧ (e⁻¹ * (y - v)).im ∈ Set.Ioo (-b₀) b₀
    exact ⟨⟨by linarith [hy1.1], by linarith [hy1.2]⟩, ⟨by linarith [hy2.1], by linarith [hy2.2]⟩⟩
  constructor
  · rintro ⟨hyK, hyS⟩
    obtain ⟨x, hx, hy_eq⟩ := (hiff_oo y hy0).mp (hUrem_sub_M ⟨hyK, hyS⟩)
    have hre : (e⁻¹ * (y - v)).re = x := by
      rw [hy_eq]; dsimp; rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]
    have hx_ne : x ≠ 0 := fun h => hyS (by rw [hy_eq, h]; simp [hf0, show (⟨0, 0⟩ : ℂ) = 0 from rfl]; exact hvS)
    have hx_lo : L < x := by
      by_cases hvs : v ∈ S_sph
      · rw [show L = 0 by simp [L, hvs]]; rw [hLS ((hSsph_iff v).mp hvs)] at hx; exact hx.1
      · rw [show L = -a by simp [L, hvs]]; rw [← hre]; exact hy1.1
    exact ⟨x, ⟨hx_lo, hre ▸ hy1.2⟩, hx_ne, hy_eq⟩
  · rintro ⟨x, hx, hx_ne, hyeq⟩
    have hx0 : x ∈ Set.Ioo L₀ a₀ := by
      by_cases hvs : v ∈ S_sph
      · rw [hLS ((hSsph_iff v).mp hvs)]; simp only [L, hvs, ↓reduceIte] at hx
        exact ⟨hx.1, by linarith [hx.2]⟩
      · have hvM : v ∈ M_set := (show v ∈ M_set ∪ S_sph_set by rw [← hKrem_eq_union]; exact hScut_sub hvS).resolve_right
          fun h => hvs ((hSsph_iff v).mpr h)
        rw [hLM hvM]; simp only [L, hvs, ↓reduceIte] at hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hM : y ∈ M_set := hyeq ▸ hφ_M x hx0
    exact ⟨hM_sub_Krem hM, fun hm => hx_ne (by
      have heq : y = v := hmiss y ⟨hy1, hy2⟩ hm
      have h0 : e * (⟨x, f x⟩ : ℂ) = 0 := by linear_combination hyeq.symm.trans heq
      exact congrArg Complex.re ((mul_eq_zero.mp h0).resolve_left he_ne))⟩

private lemma mv1_not_odd_compact_branch_set {p : ℂ} {K_odd : Set ℂ}
    (hp_K : p ∈ K_odd) (hK_cl : IsClosed K_odd) (hK_cpt : IsCompact K_odd)
    (hball_prop :
      (∀ z ∈ K_odd, ∃ r_max : ℝ, 0 < r_max ∧
          (∀ w ∈ Metric.ball z r_max, w ∈ K_odd → w ≠ z → IsRegGraph K_odd w) ∧
          (∀ r ∈ Set.Ioo (0 : ℝ) r_max,
            (∃ (F : Finset ℂ), (∀ w, w ∈ F ↔ w ∈ K_odd ∩ Metric.sphere z r) ∧
              (if z = p then Odd F.card else Even F.card)) ∧
            (∀ w ∈ K_odd ∩ Metric.sphere z r,
              ∀ (γ : ℝ → ℂ) (x_s a_l a_r : ℝ), x_s ∈ Set.Ioo a_l a_r →
                ContinuousOn γ (Set.Ioo a_l a_r) → Set.InjOn γ (Set.Ioo a_l a_r) →
                γ x_s = w → (∀ x ∈ Set.Ioo a_l a_r, γ x ∈ K_odd) →
                ∃ δ : ℝ, 0 < δ ∧ x_s - δ ∈ Set.Ioo a_l a_r ∧ x_s + δ ∈ Set.Ioo a_l a_r ∧
                  (((∀ x ∈ Set.Ioo x_s (x_s + δ), dist (γ x) z < r) ∧
                    (∀ x ∈ Set.Ioo (x_s - δ) x_s, r < dist (γ x) z)) ∨
                   ((∀ x ∈ Set.Ioo x_s (x_s + δ), r < dist (γ x) z) ∧
                    (∀ x ∈ Set.Ioo (x_s - δ) x_s, dist (γ x) z < r))))))) : False := by
  classical
  -- Extract the finite branch-point set `B` (including `p`)!
  choose r_b hrb_pos hrb_reg hrb_card using fun z : K_odd => hball_prop z.1 z.2
  let B_set : Set ℂ := {z ∈ K_odd | z = p ∨ ¬IsRegGraph K_odd z}
  have hB_cl : IsClosed B_set := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro w hw
    by_cases hwK : w ∈ K_odd
    · have hwp : w ≠ p := fun h => hw ⟨hwK, Or.inl h⟩
      have hreg : IsRegGraph K_odd w := by
        by_contra hno; exact hw ⟨hwK, Or.inr hno⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
        (Metric.isOpen_ball.inter isClosed_singleton.isOpen_compl) w
        ⟨Metric.mem_ball_self (hrb_pos ⟨w, hwK⟩), hwp⟩
      refine ⟨r, hr, fun y hy hyB => ?_⟩
      by_cases hyw : y = w
      · exact hyB.2.elim (fun h => hwp (hyw ▸ h)) (fun hno => hno (hyw ▸ hreg))
      · exact hyB.2.elim (fun h => (hball hy).2 h)
          (fun hno => hno (hrb_reg ⟨w, hwK⟩ y (hball hy).1 hyB.1 hyw))
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hK_cl.isOpen_compl w hwK
      exact ⟨r, hr, fun y hy hyB => hball hy hyB.1⟩
  have hB_cpt : IsCompact B_set := hK_cpt.of_isClosed_subset hB_cl fun _ h => h.1
  have hB_fin : B_set.Finite := by
    let rad : B_set → ℝ := fun z =>
      if z.1 = p then r_b ⟨z.1, z.2.1⟩ else min (r_b ⟨z.1, z.2.1⟩) (dist z.1 p / 2)
    have hrad_pos : ∀ z : B_set, 0 < rad z := fun z => by
      dsimp [rad]; split_ifs with h
      · exact hrb_pos ⟨z.1, z.2.1⟩
      · exact lt_min (hrb_pos ⟨z.1, z.2.1⟩) (half_pos (dist_pos.mpr h))
    have hcov : B_set ⊆ ⋃ z : B_set, Metric.ball z.1 (rad z) :=
      fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hrad_pos ⟨z, hz⟩)⟩
    obtain ⟨T, hT⟩ := hB_cpt.elim_finite_subcover (fun z : B_set => Metric.ball z.1 (rad z))
      (fun _ => Metric.isOpen_ball) hcov
    refine (T.image Subtype.val).finite_toSet.subset fun w hw => ?_
    obtain ⟨i, hiT, hwi⟩ := Set.mem_iUnion₂.mp (hT hw)
    have hweq : w = i.1 := by
      by_contra hne_wi
      have hwi_rb : w ∈ Metric.ball i.1 (r_b ⟨i.1, i.2.1⟩) :=
        Metric.ball_subset_ball (by dsimp [rad]; split_ifs; exact le_rfl; exact min_le_left _ _) hwi
      have hreg := hrb_reg ⟨i.1, i.2.1⟩ w hwi_rb hw.1 hne_wi
      have hwp : w ≠ p := fun h => by
        by_cases hip : i.1 = p
        · exact hne_wi (h.trans hip.symm)
        · rw [Metric.mem_ball] at hwi; dsimp [rad] at hwi; rw [ite_eq_right hip] at hwi
          have h1 : dist w i.1 < dist i.1 p / 2 := lt_of_lt_of_le hwi (min_le_right _ _)
          rw [h, dist_comm] at h1; linarith [dist_pos.mpr hip]
      exact (hw.2.resolve_left hwp) hreg
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hiT, hweq.symm⟩)
  -- Choose pairwise-disjoint radius `ε` inside every `r_b z` (`z ∈ B_set`).
  let B_finset : Finset ℂ := hB_fin.toFinset
  have hp_Bf : p ∈ B_finset := hB_fin.mem_toFinset.mpr ⟨hp_K, Or.inl rfl⟩
  have hB_ne : B_finset.Nonempty := ⟨p, hp_Bf⟩
  let r_lim : B_finset → ℝ := fun b =>
    let others := B_finset.erase b.1
    if h : others.Nonempty then
      min (r_b ⟨b.1, (hB_fin.mem_toFinset.mp b.2).1⟩ / 2)
        (others.inf' h (fun b' => dist b.1 b' / 4))
    else r_b ⟨b.1, (hB_fin.mem_toFinset.mp b.2).1⟩ / 2
  have hrl_pos : ∀ b : B_finset, 0 < r_lim b := fun b => by
    dsimp [r_lim]; split_ifs with h
    · refine lt_min (half_pos (hrb_pos ⟨b.1, (hB_fin.mem_toFinset.mp b.2).1⟩))
        ((Finset.lt_inf'_iff h).mpr fun b' hb' => ?_)
      have hne' : b.1 ≠ b' := (Finset.mem_erase.mp hb').1.symm
      exact div_pos (dist_pos.mpr hne') (by norm_num)
    · exact half_pos (hrb_pos ⟨b.1, (hB_fin.mem_toFinset.mp b.2).1⟩)
  set ε : ℝ := (Finset.univ : Finset B_finset).inf'
    ⟨⟨p, hp_Bf⟩, Finset.mem_univ _⟩ r_lim
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff _).mpr fun b _ => hrl_pos b
  have hε_lt_rb : ∀ (b : ℂ) (hb : b ∈ B_finset), ε < r_b ⟨b, (hB_fin.mem_toFinset.mp hb).1⟩ := fun b hb => by
    have h1 := Finset.inf'_le r_lim (Finset.mem_univ ⟨b, hb⟩)
    have h2 : r_lim ⟨b, hb⟩ ≤ r_b ⟨b, (hB_fin.mem_toFinset.mp hb).1⟩ / 2 := by
      dsimp [r_lim]; split_ifs; exact min_le_left _ _; exact le_rfl
    linarith [hrb_pos ⟨b, (hB_fin.mem_toFinset.mp hb).1⟩]
  have hB_disj : ∀ b₁ ∈ B_finset, ∀ b₂ ∈ B_finset, b₁ ≠ b₂ → 2 * ε < dist b₁ b₂ := fun b₁ h1 b₂ h2 hne => by
    have hm : b₂ ∈ B_finset.erase b₁ := Finset.mem_erase.mpr ⟨hne.symm, h2⟩
    have hne_er : (B_finset.erase b₁).Nonempty := ⟨b₂, hm⟩
    have hle1 : ε ≤ r_lim ⟨b₁, h1⟩ := Finset.inf'_le r_lim (Finset.mem_univ ⟨b₁, h1⟩)
    have hle2 : r_lim ⟨b₁, h1⟩ ≤ dist b₁ b₂ / 4 := by
      dsimp [r_lim]; rw [dite_eq_left hne_er]
      exact (min_le_right _ _).trans (Finset.inf'_le _ hm)
    linarith [dist_pos.mpr hne]
  have hcl_disj : ∀ b₁ ∈ B_finset, ∀ b₂ ∈ B_finset, b₁ ≠ b₂ →
      Disjoint (Metric.closedBall b₁ ε) (Metric.closedBall b₂ ε) := fun b₁ h1 b₂ h2 hne =>
    Set.disjoint_left.mpr fun w hw1 hw2 => by
      have := dist_triangle b₁ w b₂; rw [dist_comm b₁ w] at this
      have := hB_disj b₁ h1 b₂ h2 hne
      rw [Metric.mem_closedBall] at hw1 hw2; linarith
  -- Define `K_rem = K_odd \ ⋃ ball b ε`, `M = K_odd \ ⋃ closedBall b ε`, and `S_sph = ⋃ (K_odd ∩ sphere b ε)`.
  let K_rem : Set ℂ := K_odd \ ⋃ b ∈ B_finset, Metric.ball b ε
  let M_set : Set ℂ := K_odd \ ⋃ b ∈ B_finset, Metric.closedBall b ε
  let S_sph_set : Set ℂ := ⋃ b ∈ B_finset, (K_odd ∩ Metric.sphere b ε)
  have hKrem_cl : IsClosed K_rem := hK_cl.sdiff (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have hKrem_cpt : IsCompact K_rem := hK_cpt.of_isClosed_subset hKrem_cl Set.sdiff_subset
  have hM_sub_Krem : M_set ⊆ K_rem := fun w ⟨hwK, hw⟩ =>
    ⟨hwK, fun hm => hw (by
      obtain ⟨b, hb, hwb⟩ := Set.mem_iUnion₂.mp hm
      exact Set.mem_iUnion₂.mpr ⟨b, hb, Metric.ball_subset_closedBall hwb⟩)⟩
  have hSsph_sub_Krem : S_sph_set ⊆ K_rem := fun w hw => by
    obtain ⟨b, hb, hwK, hws⟩ := Set.mem_iUnion₂.mp hw
    refine ⟨hwK, fun hm => ?_⟩
    obtain ⟨b', hb', hwb'⟩ := Set.mem_iUnion₂.mp hm
    by_cases heq : b = b'
    · subst heq; rw [Metric.mem_sphere] at hws; rw [Metric.mem_ball] at hwb'; linarith
    · have := dist_triangle b w b'; rw [dist_comm b w] at this
      rw [Metric.mem_sphere] at hws; rw [Metric.mem_ball] at hwb'
      linarith [hB_disj b hb b' hb' heq]
  have hKrem_eq_union : K_rem = M_set ∪ S_sph_set := by
    ext w; constructor
    · rintro ⟨hwK, hw⟩
      by_cases hcb : w ∈ ⋃ b ∈ B_finset, Metric.closedBall b ε
      · obtain ⟨b, hb, hwb⟩ := Set.mem_iUnion₂.mp hcb
        have hnb : ¬(w ∈ Metric.ball b ε) := fun h => hw (Set.mem_iUnion₂.mpr ⟨b, hb, h⟩)
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨b, hb, hwK,
          Metric.mem_sphere.mpr (le_antisymm hwb (not_lt.mp hnb))⟩)
      · exact Or.inl ⟨hwK, hcb⟩
    · rintro (hM | hS); exact hM_sub_Krem hM; exact hSsph_sub_Krem hS
  have hM_disj_S : Disjoint M_set S_sph_set := Set.disjoint_left.mpr fun w hM hS => by
    obtain ⟨b, hb, _, hws⟩ := Set.mem_iUnion₂.mp hS
    exact hM.2 (Set.mem_iUnion₂.mpr ⟨b, hb, Metric.sphere_subset_closedBall hws⟩)
  -- `S_sph` is finite and has ODD cardinality!
  have hcard_b : ∀ b ∈ B_finset,
      ∃ F : Finset ℂ, (∀ w, w ∈ F ↔ w ∈ K_odd ∩ Metric.sphere b ε) ∧
        (if b = p then Odd F.card else Even F.card) := fun b hb =>
    (hrb_card ⟨b, (hB_fin.mem_toFinset.mp hb).1⟩ ε ⟨hε_pos, hε_lt_rb b hb⟩).1
  choose F_sph hFsph_iff hFsph_par using fun b : B_finset => hcard_b b.1 b.2
  let S_sph : Finset ℂ := Finset.univ.biUnion F_sph
  have hSsph_iff : ∀ w : ℂ, w ∈ S_sph ↔ w ∈ S_sph_set := fun w => by
    simp only [S_sph, S_sph_set, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_iUnion,
      hFsph_iff]
    exact ⟨fun ⟨b, hw⟩ => ⟨b.1, b.2, hw⟩, fun ⟨b, hb, hw⟩ => ⟨⟨b, hb⟩, hw⟩⟩
  have hSsph_odd : Odd S_sph.card := by
    have hpd : ((Finset.univ : Finset B_finset) : Set B_finset).PairwiseDisjoint F_sph := fun b₁ _ b₂ _ hne =>
      Finset.disjoint_left.mpr fun w h1 h2 => by
        have m1 := ((hFsph_iff b₁ w).mp h1).2
        have m2 := ((hFsph_iff b₂ w).mp h2).2
        exact Set.disjoint_left.mp (hcl_disj b₁.1 b₁.2 b₂.1 b₂.2 (fun h => hne (Subtype.ext h)))
          (Metric.sphere_subset_closedBall m1) (Metric.sphere_subset_closedBall m2)
    rw [show S_sph.card = ∑ b : B_finset, (F_sph b).card from Finset.card_biUnion hpd]
    let bp : B_finset := ⟨p, hp_Bf⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ bp)]
    have h1 : Odd (F_sph bp).card := by simpa [bp] using hFsph_par bp
    have h2 : Even (∑ b ∈ Finset.univ.erase bp, (F_sph b).card) := by
      refine Finset.sum_induction _ Even (fun _ _ ha hb => ha.add hb) ⟨0, rfl⟩ fun b hb => ?_
      have hne : b.1 ≠ p := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h)
      have := hFsph_par b; rwa [ite_eq_right hne] at this
    exact h1.add_even h2
  -- Helper: standard open/closed rotated box around `w` and chart map `φ`.
  let rotBox : ℂ → ℝ → ℝ → ℝ → Set ℂ := mv1RotBox
  have hrotBox_open : ∀ w θ a b, IsOpen (rotBox w θ a b) := mv1RotBox_open
  have hrotBox_cl := mv1RotBox_cl
  -- Every `w ∈ K_rem` has a good box: `Icc (-a) a` if `w ∈ M_set`, `Icc 0 a` if `w ∈ S_sph_set`!
  have hgood_box : ∀ w ∈ K_rem, ∃ (θ a b : ℝ) (f : ℝ → ℝ) (L : ℝ),
      0 < a ∧ 0 < b ∧ (w ∈ S_sph_set → L = 0) ∧ (w ∈ M_set → L = -a) ∧
      ContDiffOn ℝ sm f (Set.Icc (-a) a) ∧ f 0 = 0 ∧ (∀ x ∈ Set.Icc (-a) a, |f x| < b) ∧
      let e := Complex.exp (Complex.I * (θ : ℂ))
      let φ : ℝ → ℂ := fun x => w + e * ⟨x, f x⟩
      (∀ y ∈ rotBox w θ a b, y ∈ M_set ↔ ∃ x ∈ Set.Ioo L a, y = φ x) ∧
      (∀ y ∈ closure (rotBox w θ a b), y ∈ K_rem ↔ ∃ x ∈ Set.Icc L a, y = φ x) ∧
      (∀ x ∈ Set.Icc L a, φ x ∈ K_rem) ∧
      (∀ x ∈ Set.Ioo L a, φ x ∈ M_set) := fun w hw =>
    mv1_good_box hε_pos hB_disj
      (fun z hzK hzB => by
        by_contra hno
        exact hzB (hB_fin.mem_toFinset.mpr ⟨hzK, Or.inr hno⟩))
      (fun b hb => (hrb_card ⟨b, (hB_fin.mem_toFinset.mp hb).1⟩ ε ⟨hε_pos, hε_lt_rb b hb⟩).2)
      hw
  -- Cover compact `K_rem` by finitely many good open boxes, and define `S_cut`!
  choose θg ag bg fg Lg hag_pos hbg_pos hLg_S hLg_M hfg_cd hfg_0 hfg_bd hbox_oo hbox_cl hφ_Krem hφ_M using
    fun w : K_rem => hgood_box w.1 w.2
  have hcov_rem : K_rem ⊆ ⋃ w : K_rem, rotBox w.1 (θg w) (ag w) (bg w) := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, by
      simp only [rotBox, mv1RotBox, Set.mem_ofPred_eq, sub_self, mul_zero, Complex.zero_re, Complex.zero_im,
        Set.mem_Ioo]
      exact ⟨⟨by linarith [hag_pos ⟨y, hy⟩], hag_pos ⟨y, hy⟩⟩,
             ⟨by linarith [hbg_pos ⟨y, hy⟩], hbg_pos ⟨y, hy⟩⟩⟩⟩
  obtain ⟨T_cov, hT_cov⟩ := hKrem_cpt.elim_finite_subcover (fun w : K_rem => rotBox w.1 (θg w) (ag w) (bg w))
    (fun w => hrotBox_open _ _ _ _) hcov_rem
  let φg : K_rem → ℝ → ℂ := fun w x => w.1 + Complex.exp (Complex.I * (θg w : ℂ)) * ⟨x, fg w x⟩
  let S_cut : Finset ℂ := S_sph ∪ T_cov.biUnion (fun w => {φg w (Lg w), φg w (ag w)})
  have hScut_sub : (S_cut : Set ℂ) ⊆ K_rem := fun y hy => by
    rcases Finset.mem_union.mp hy with hS | hT
    · exact hSsph_sub_Krem ((hSsph_iff y).mp hS)
    · obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hφ_Krem w (Lg w) ⟨le_rfl, by by_cases h : w.1 ∈ S_sph_set
                                           · rw [hLg_S w h]; exact (hag_pos w).le
                                           · have hwM : w.1 ∈ M_set := (show w.1 ∈ M_set ∪ S_sph_set by rw [← hKrem_eq_union]; exact w.2).resolve_right h
                                             rw [hLg_M w hwM]; linarith [hag_pos w]⟩
      · exact hφ_Krem w (ag w) ⟨by by_cases h : w.1 ∈ S_sph_set
                                   · rw [hLg_S w h]; exact (hag_pos w).le
                                   · have hwM : w.1 ∈ M_set := (show w.1 ∈ M_set ∪ S_sph_set by rw [← hKrem_eq_union]; exact w.2).resolve_right h
                                     rw [hLg_M w hwM]; linarith [hag_pos w], le_rfl⟩
  have hSsph_sub_Scut : S_sph ⊆ S_cut := Finset.subset_union_left
  let U_rem : Set ℂ := K_rem \ (S_cut : Set ℂ)
  have hUrem_sub_M : U_rem ⊆ M_set := fun y ⟨hyK, hyS⟩ =>
    (show y ∈ M_set ∪ S_sph_set by rw [← hKrem_eq_union]; exact hyK).resolve_right fun h =>
      hyS (hSsph_sub_Scut ((hSsph_iff y).mpr h))
  -- Every connected component `C` of `U_rem` is an embedded open arc `φg w '' Ioo c d` with `φg w c ≠ φg w d` in `S_cut`!
  classical
  have hcomp_arc : ∀ y ∈ U_rem,
      ∃ (w : K_rem) (c d : ℝ), Lg w ≤ c ∧ c < d ∧ d ≤ ag w ∧
        φg w c ∈ S_cut ∧ φg w d ∈ S_cut ∧ φg w c ≠ φg w d ∧
        connectedComponentIn U_rem y = φg w '' Set.Ioo c d ∧
        closure (connectedComponentIn U_rem y) = φg w '' Set.Icc c d ∧
        closure (connectedComponentIn U_rem y) \ connectedComponentIn U_rem y = {φg w c, φg w d} ∧
        (∀ x ∈ Set.Ioo c d, φg w x ∈ U_rem) ∧
        (∀ z ∈ closure (connectedComponentIn U_rem y) \ connectedComponentIn U_rem y, True) := by
    intro y hyU
    obtain ⟨w, hwT, hyB⟩ := Set.mem_iUnion₂.mp (hT_cov hyU.1)
    set e := Complex.exp (Complex.I * (θg w : ℂ))
    have he_ne : e ≠ 0 := Complex.exp_ne_zero _
    have hL_lt_a : Lg w < ag w := by
      by_cases h : w.1 ∈ S_sph_set
      · rw [hLg_S w h]; exact hag_pos w
      · have hwM : w.1 ∈ M_set := (show w.1 ∈ M_set ∪ S_sph_set by rw [← hKrem_eq_union]; exact w.2).resolve_right h
        rw [hLg_M w hwM]; linarith [hag_pos w]
    have hL_ge : -ag w ≤ Lg w := by
      by_cases h : w.1 ∈ S_sph_set
      · rw [hLg_S w h]; linarith [hag_pos w]
      · have hwM : w.1 ∈ M_set := (show w.1 ∈ M_set ∪ S_sph_set by rw [← hKrem_eq_union]; exact w.2).resolve_right h
        rw [hLg_M w hwM]
    have hφ_inj : Set.InjOn (φg w) (Set.Icc (Lg w) (ag w)) := fun x _ x' _ hxx =>
      congrArg Complex.re (mul_left_cancel₀ he_ne (add_left_cancel hxx))
    have hφ_cont : ContinuousOn (φg w) (Set.Icc (Lg w) (ag w)) :=
      continuousOn_const.add (continuousOn_const.mul
        (mv1_cont_pair ((hfg_cd w).continuousOn.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩)))
    obtain ⟨t₀, ht₀_oo, hy_eq⟩ := (hbox_oo w y hyB).mp (hUrem_sub_M hyU)
    let F_pre : Finset ℝ := (S_cut.filter (fun z => z ∈ closure (rotBox w.1 (θg w) (ag w) (bg w)))).image
      (fun z => (e⁻¹ * (z - w.1)).re)
    have hF_to_S : ∀ x ∈ F_pre, Lg w ≤ x → x ≤ ag w → φg w x ∈ S_cut := fun x hx h1 h2 => by
      obtain ⟨z, hzF, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hzS, hzb⟩ := Finset.mem_filter.mp hzF
      obtain ⟨x', hx', hzx'⟩ := (hbox_cl w z hzb).mp (hScut_sub hzS)
      have hre : (e⁻¹ * (z - w.1)).re = x' := by
        rw [hzx']; dsimp [φg]; rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
      change z = φg w x' at hzx'
      change φg w (e⁻¹ * (z - w.1)).re ∈ S_cut
      rw [hre, ← hzx']; exact hzS
    let F_left : Finset ℝ := insert (Lg w) (F_pre.filter fun x => Lg w ≤ x ∧ x < t₀)
    let F_right : Finset ℝ := insert (ag w) (F_pre.filter fun x => t₀ < x ∧ x ≤ ag w)
    set c : ℝ := F_left.max' ⟨Lg w, Finset.mem_insert_self _ _⟩
    set d : ℝ := F_right.min' ⟨ag w, Finset.mem_insert_self _ _⟩
    have hc_ge : Lg w ≤ c := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have hc_lt : c < t₀ := (Finset.max'_lt_iff _ _).mpr fun x hx => by
      simp only [F_left, Finset.mem_insert, Finset.mem_filter] at hx
      exact hx.elim (fun h => h ▸ ht₀_oo.1) (fun h => h.2.2)
    have hd_le : d ≤ ag w := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have ht₀_lt : t₀ < d := (Finset.lt_min'_iff _ _).mpr fun x hx => by
      simp only [F_right, Finset.mem_insert, Finset.mem_filter] at hx
      exact hx.elim (fun h => h ▸ ht₀_oo.2) (fun h => h.2.1)
    have hφ_mem_cl : ∀ x ∈ Set.Icc (Lg w) (ag w), φg w x ∈ closure (rotBox w.1 (θg w) (ag w) (bg w)) := by
      intro x hx
      let xn : ℕ → ℝ := fun n =>
        if x = Lg w then Lg w + (ag w - Lg w) / ((n : ℝ) + 2)
        else if x = ag w then ag w - (ag w - Lg w) / ((n : ℝ) + 2)
        else x
      have hxn_oo : ∀ n, xn n ∈ Set.Ioo (Lg w) (ag w) := fun n => by
        dsimp [xn]; split_ifs with h1 h2
        · exact ⟨by linarith [div_pos (sub_pos.mpr hL_lt_a) (by positivity : (0 : ℝ) < n + 2)],
                 by have : (ag w - Lg w) / ((n : ℝ) + 2) < ag w - Lg w := div_lt_self (sub_pos.mpr hL_lt_a) (by linarith [Nat.cast_nonneg (α := ℝ) n])
                    linarith⟩
        · have : (ag w - Lg w) / ((n : ℝ) + 2) < ag w - Lg w := div_lt_self (sub_pos.mpr hL_lt_a) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact ⟨by linarith, by linarith [div_pos (sub_pos.mpr hL_lt_a) (by positivity : (0 : ℝ) < n + 2)]⟩
        · exact ⟨lt_of_le_of_ne hx.1 (Ne.symm h1), lt_of_le_of_ne hx.2 h2⟩
      have hxn_lim : Tendsto xn atTop (𝓝 x) := by
        dsimp [xn]; split_ifs with h1 h2
        · subst h1
          have h0 : Tendsto (fun n : ℕ => (ag w - Lg w) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.add h0
        · subst h2
          have h0 : Tendsto (fun n : ℕ => (ag w - Lg w) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.sub h0
        · exact tendsto_const_nhds
      have hφn_in : ∀ n, φg w (xn n) ∈ rotBox w.1 (θg w) (ag w) (bg w) := fun n => by
        have hxo := hxn_oo n
        simp only [rotBox, mv1RotBox, Set.mem_ofPred_eq, φg, add_sub_cancel_left, ← mul_assoc,
          inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul, Set.mem_Ioo]
        exact ⟨⟨by linarith [hxo.1], hxo.2⟩,
               abs_lt.mp (hfg_bd w (xn n) ⟨by linarith [hxo.1], hxo.2.le⟩)⟩
      exact mem_closure_of_tendsto
        ((hφ_cont.continuousWithinAt hx).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxn_lim
            (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hxn_oo n))))
        (Eventually.of_forall hφn_in)
    have hcd_miss : ∀ x ∈ Set.Ioo c d, φg w x ∉ S_cut := fun x hx hm => by
      have hx_in : x ∈ Set.Icc (Lg w) (ag w) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hre : (e⁻¹ * (φg w x - w.1)).re = x := by
        dsimp [φg]; rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
      have hxF : x ∈ F_pre := Finset.mem_image.mpr ⟨φg w x, Finset.mem_filter.mpr ⟨hm, hφ_mem_cl x hx_in⟩, hre⟩
      rcases lt_trichotomy x t₀ with hlt | rfl | hgt
      · have hle := Finset.le_max' F_left x (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxF, hx_in.1, hlt⟩))
        linarith [hx.1]
      · exact hyU.2 (hy_eq ▸ hm)
      · have hle := Finset.min'_le F_right x (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxF, hgt, hx_in.2⟩))
        linarith [hx.2]
    have hφ_c_in : φg w c ∈ S_cut := by
      have hmem := Finset.max'_mem F_left ⟨Lg w, Finset.mem_insert_self _ _⟩
      simp only [F_left, Finset.mem_insert, Finset.mem_filter] at hmem
      rcases hmem with hc_eq | ⟨hF, h1, h2⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hwT, ?_⟩)
        rw [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (congrArg (φg w) hc_eq)
      · exact hF_to_S c hF h1 (by linarith)
    have hφ_d_in : φg w d ∈ S_cut := by
      have hmem := Finset.min'_mem F_right ⟨ag w, Finset.mem_insert_self _ _⟩
      simp only [F_right, Finset.mem_insert, Finset.mem_filter] at hmem
      rcases hmem with hd_eq | ⟨hF, h1, h2⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hwT, ?_⟩)
        rw [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (congrArg (φg w) hd_eq)
      · exact hF_to_S d hF (by linarith) h2
    have hφ_oo_U : ∀ x ∈ Set.Ioo c d, φg w x ∈ U_rem := fun x hx =>
      ⟨hφ_Krem w x ⟨by linarith [hx.1], by linarith [hx.2]⟩, hcd_miss x hx⟩
    have hC_eq : connectedComponentIn U_rem y = φg w '' Set.Ioo c d := by
      apply Set.Subset.antisymm
      · let V₁ : Set ℂ := {z ∈ rotBox w.1 (θg w) (ag w) (bg w) | (e⁻¹ * (z - w.1)).re ∈ Set.Ioo c d}
        let V₂ : Set ℂ := (closure (rotBox w.1 (θg w) (ag w) (bg w)))ᶜ ∪
          {z ∈ rotBox w.1 (θg w) (ag w) (bg w) | (e⁻¹ * (z - w.1)).re < c ∨ d < (e⁻¹ * (z - w.1)).re}
        have hV₁_o : IsOpen V₁ := (hrotBox_open _ _ _ _).inter
          (isOpen_Ioo.preimage (Complex.continuous_re.comp (continuous_const.mul (continuous_id.sub continuous_const))))
        have hV₂_o : IsOpen V₂ := isClosed_closure.isOpen_compl.union
          ((hrotBox_open _ _ _ _).inter ((isOpen_Iio.union isOpen_Ioi).preimage
            (Complex.continuous_re.comp (continuous_const.mul (continuous_id.sub continuous_const)))))
        have hcov : connectedComponentIn U_rem y ⊆ V₁ ∪ V₂ := fun z hzC => by
          have hzU : z ∈ U_rem := connectedComponentIn_subset U_rem y hzC
          by_cases hzb : z ∈ rotBox w.1 (θg w) (ag w) (bg w)
          · obtain ⟨x, hx_oo, hzx⟩ := (hbox_oo w z hzb).mp (hUrem_sub_M hzU)
            have hre : (e⁻¹ * (z - w.1)).re = x := by
              rw [hzx]; dsimp [φg]; rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]
            by_cases hxc : x < c; exact Or.inr (Or.inr ⟨hzb, Or.inl (by rwa [hre])⟩)
            by_cases hxd : d < x; exact Or.inr (Or.inr ⟨hzb, Or.inr (by rwa [hre])⟩)
            have hx_eq_c : x ≠ c := fun h => hzU.2 (by rw [hzx, h]; exact hφ_c_in)
            have hx_eq_d : x ≠ d := fun h => hzU.2 (by rw [hzx, h]; exact hφ_d_in)
            exact Or.inl ⟨hzb, by rw [hre]; exact ⟨lt_of_le_of_ne (not_lt.mp hxc) hx_eq_c.symm, lt_of_le_of_ne (not_lt.mp hxd) hx_eq_d⟩⟩
          · by_cases hzcl : z ∈ closure (rotBox w.1 (θg w) (ag w) (bg w))
            · exfalso
              obtain ⟨x, hx_cc, hzx⟩ := (hbox_cl w z hzcl).mp hzU.1
              have hre_fr : x = Lg w ∨ x = ag w := by
                by_contra hno; push Not at hno
                have hxo : x ∈ Set.Ioo (Lg w) (ag w) := ⟨lt_of_le_of_ne hx_cc.1 hno.1.symm, lt_of_le_of_ne hx_cc.2 hno.2⟩
                apply hzb; rw [hzx]
                simp only [rotBox, mv1RotBox, Set.mem_ofPred_eq, add_sub_cancel_left, ← mul_assoc,
                  inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul, Set.mem_Ioo]
                exact ⟨⟨by linarith [hxo.1], hxo.2⟩, abs_lt.mp (hfg_bd w x ⟨by linarith [hxo.1], hxo.2.le⟩)⟩
              exact hzU.2 (by
                rw [hzx]
                exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hwT, by
                  rcases hre_fr with rfl | rfl <;> simp [φg]⟩))
            · exact Or.inr (Or.inl hzcl)
        have hdisj_V : ∀ z, z ∈ V₁ → z ∈ V₂ → False := fun z h1 h2 =>
          h2.elim (fun hc => hc (subset_closure h1.1)) (fun h => h.2.elim (fun hl => by linarith [h1.2.1]) (fun hr => by linarith [h1.2.2]))
        have hy_V1 : y ∈ V₁ := ⟨hyB, by
          rw [hy_eq]; dsimp [φg]; rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]
          exact ⟨hc_lt, ht₀_lt⟩⟩
        have hsub_V1 : connectedComponentIn U_rem y ⊆ V₁ := fun z hzC => by
          by_contra hz_not
          have hz_V2 : z ∈ V₂ := (hcov hzC).resolve_left hz_not
          obtain ⟨q, _, hq1, hq2⟩ := isPreconnected_connectedComponentIn V₁ V₂ hV₁_o hV₂_o hcov
            ⟨y, mem_connectedComponentIn hyU, hy_V1⟩ ⟨z, hzC, hz_V2⟩
          exact hdisj_V q hq1 hq2
        intro z hzC
        have ⟨hzb, hzr⟩ := hsub_V1 hzC
        obtain ⟨x, _, hzx⟩ := (hbox_oo w z hzb).mp (hUrem_sub_M (connectedComponentIn_subset U_rem y hzC))
        have hre : (e⁻¹ * (z - w.1)).re = x := by
          rw [hzx]; dsimp [φg]; rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]
        exact ⟨x, hre ▸ hzr, hzx.symm⟩
      · have hconn_im : IsPreconnected (φg w '' Set.Ioo c d) :=
          isPreconnected_Ioo.image (φg w) (hφ_cont.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        exact hconn_im.subset_connectedComponentIn ⟨t₀, ⟨hc_lt, ht₀_lt⟩, hy_eq.symm⟩
          (fun _ ⟨x, hx, hzx⟩ => hzx ▸ hφ_oo_U x hx)
    have hcl_eq : closure (connectedComponentIn U_rem y) = φg w '' Set.Icc c d := by
      rw [hC_eq]
      apply Set.Subset.antisymm
      · exact closure_minimal (Set.image_mono Set.Ioo_subset_Icc_self)
          ((isCompact_Icc.image_of_continuousOn (hφ_cont.mono (Set.Icc_subset_Icc hc_ge hd_le))).isClosed)
      · intro z ⟨x, hx, hzx⟩; subst hzx
        let xn : ℕ → ℝ := fun n =>
          if x = c then c + (d - c) / ((n : ℝ) + 2)
          else if x = d then d - (d - c) / ((n : ℝ) + 2)
          else x
        have hxn_oo : ∀ n, xn n ∈ Set.Ioo c d := fun n => by
          have hdc : 0 < d - c := by linarith
          dsimp [xn]; split_ifs with h1 h2
          · have hlt : (d - c) / ((n : ℝ) + 2) < d - c := div_lt_self hdc (by linarith [Nat.cast_nonneg (α := ℝ) n])
            exact ⟨by linarith [div_pos hdc (by positivity : (0 : ℝ) < n + 2)], by linarith⟩
          · have hlt : (d - c) / ((n : ℝ) + 2) < d - c := div_lt_self hdc (by linarith [Nat.cast_nonneg (α := ℝ) n])
            exact ⟨by linarith, by linarith [div_pos hdc (by positivity : (0 : ℝ) < n + 2)]⟩
          · exact ⟨lt_of_le_of_ne hx.1 (Ne.symm h1), lt_of_le_of_ne hx.2 h2⟩
        have hxn_lim : Tendsto xn atTop (𝓝 x) := by
          dsimp [xn]; split_ifs with h1 h2
          · subst h1
            simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := d - c)).div_atTop
              (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
          · subst h2
            simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := d - c)).div_atTop
              (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
          · exact tendsto_const_nhds
        exact mem_closure_of_tendsto
          ((hφ_cont.continuousWithinAt (Set.Icc_subset_Icc hc_ge hd_le hx)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxn_lim
              (Eventually.of_forall fun n => Set.Icc_subset_Icc hc_ge hd_le (Set.Ioo_subset_Icc_self (hxn_oo n)))))
          (Eventually.of_forall fun n => ⟨xn n, hxn_oo n, rfl⟩)
    refine ⟨w, c, d, hc_ge, by linarith, hd_le, hφ_c_in, hφ_d_in,
      fun h => (by linarith : c ≠ d) (hφ_inj ⟨hc_ge, by linarith⟩ ⟨by linarith, hd_le⟩ h),
      hC_eq, hcl_eq, ?_, hφ_oo_U, fun _ _ => trivial⟩
    rw [hcl_eq, hC_eq]; ext z; constructor
    · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
      rcases hx.1.eq_or_lt with rfl | h1; exact Or.inl rfl
      rcases hx.2.eq_or_lt with rfl | h2; exact Or.inr rfl
      exact absurd ⟨x, ⟨h1, h2⟩, rfl⟩ hnot
    · rintro (rfl | rfl)
      · exact ⟨⟨c, ⟨le_rfl, by linarith⟩, rfl⟩, fun ⟨x, hx, h⟩ =>
          (by linarith [hx.1] : x ≠ c) (hφ_inj ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨hc_ge, by linarith⟩ h)⟩
      · exact ⟨⟨d, ⟨by linarith, le_rfl⟩, rfl⟩, fun ⟨x, hx, h⟩ =>
          (by linarith [hx.2] : x ≠ d) (hφ_inj ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith, hd_le⟩ h)⟩
  -- For every `v ∈ S_cut`, shrink a good box around `v` so it misses `S_cut \ {v}`!
  have hv_box : ∀ v ∈ S_cut,
      ∃ (θ a b : ℝ) (f : ℝ → ℝ) (L : ℝ),
        0 < a ∧ 0 < b ∧ (v ∈ S_sph → L = 0) ∧ (v ∉ S_sph → L = -a) ∧
        ContDiffOn ℝ sm f (Set.Icc (-a) a) ∧ f 0 = 0 ∧ (∀ x ∈ Set.Icc (-a) a, |f x| < b) ∧
        let e := Complex.exp (Complex.I * (θ : ℂ))
        let φ : ℝ → ℂ := fun x => v + e * ⟨x, f x⟩
        (∀ y ∈ rotBox v θ a b, y ∈ U_rem ↔ ∃ x ∈ Set.Ioo L a, x ≠ 0 ∧ y = φ x) := fun _ hvS =>
    mv1_v_box hKrem_eq_union hM_sub_Krem hScut_sub hSsph_iff hSsph_sub_Scut hgood_box hvS
  -- Build the half-edge incidence set `H_set := S_cut × Bool` minus `(v, false)` for `v ∈ S_sph`,
  -- with an explicit fixed-point-free involution `τ` pairing the two endpoints of each component!
  let H_fin : Finset (ℂ × Bool) :=
    S_cut.biUnion fun v => if v ∈ S_sph then {(v, true)} else {(v, false), (v, true)}
  have hH_odd : Odd H_fin.card := by
    have hpd : (S_cut : Set ℂ).PairwiseDisjoint (fun v => if v ∈ S_sph then {(v, true)} else {(v, false), (v, true)}) :=
      fun v₁ _ v₂ _ hne => Finset.disjoint_left.mpr fun q h1 h2 => by
        have e1 : q.1 = v₁ := by
          by_cases hs : v₁ ∈ S_sph <;> simp only [hs, ↓reduceIte, Finset.mem_singleton, Finset.mem_insert, Prod.ext_iff] at h1
          · exact h1.1
          · exact h1.elim (fun h => h.1) (fun h => h.1)
        have e2 : q.1 = v₂ := by
          by_cases hs : v₂ ∈ S_sph <;> simp only [hs, ↓reduceIte, Finset.mem_singleton, Finset.mem_insert, Prod.ext_iff] at h2
          · exact h2.1
          · exact h2.elim (fun h => h.1) (fun h => h.1)
        exact hne (e1.symm.trans e2)
    rw [show H_fin.card = ∑ v ∈ S_cut, (if v ∈ S_sph then ({(v, true)} : Finset (ℂ × Bool)) else {(v, false), (v, true)}).card from
      Finset.card_biUnion hpd]
    have hsum : ∑ v ∈ S_cut, (if v ∈ S_sph then ({(v, true)} : Finset (ℂ × Bool)) else {(v, false), (v, true)}).card =
        S_sph.card + 2 * (S_cut \ S_sph).card := by
      have h1 : ∀ v ∈ S_cut, (if v ∈ S_sph then ({(v, true)} : Finset (ℂ × Bool)) else {(v, false), (v, true)}).card =
          if v ∈ S_sph then 1 else 2 := fun v _ => by split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, ← Finset.sum_sdiff hSsph_sub_Scut]
      have hs1 : ∑ v ∈ S_sph, (if v ∈ S_sph then (1 : ℕ) else 2) = S_sph.card := by
        rw [Finset.sum_congr rfl fun v hv => show (if v ∈ S_sph then (1 : ℕ) else 2) = 1 from ite_eq_left hv]; simp
      have hs2 : ∑ v ∈ S_cut \ S_sph, (if v ∈ S_sph then (1 : ℕ) else 2) = 2 * (S_cut \ S_sph).card := by
        rw [Finset.sum_congr rfl fun v hv => show (if v ∈ S_sph then (1 : ℕ) else 2) = 2 from ite_eq_right (Finset.mem_sdiff.mp hv).2]; simp [mul_comm]
      omega
    rw [hsum]; exact hSsph_odd.add_even ⟨(S_cut \ S_sph).card, by ring⟩
  -- Map each half-edge `h ∈ H_fin` to its connected component `compOf h` of `U_rem`!
  choose θv av bv fv Lv hav_pos hbv_pos hLv_S hLv_M hfv_cd hfv_0 hfv_bd hv_iff using
    fun v : S_cut => hv_box v.1 v.2
  let φv : S_cut → ℝ → ℂ := fun v x => v.1 + Complex.exp (Complex.I * (θv v : ℂ)) * ⟨x, fv v x⟩
  let halfPt : ℂ × Bool → ℂ := fun h =>
    if hv : h.1 ∈ S_cut then φv ⟨h.1, hv⟩ (if h.2 then av ⟨h.1, hv⟩ / 2 else -(av ⟨h.1, hv⟩ / 2)) else 0
  let compOf : ℂ × Bool → Set ℂ := fun h => connectedComponentIn U_rem (halfPt h)
  have hhalf_U : ∀ h ∈ H_fin, halfPt h ∈ U_rem := fun h hh => by
    obtain ⟨v, hvS, hv_mem⟩ := Finset.mem_biUnion.mp hh
    have hvh : h.1 = v ∧ (v ∈ S_sph → h.2 = true) := by
      split_ifs at hv_mem with hs <;> simp at hv_mem
      · exact ⟨congrArg Prod.fst hv_mem, fun _ => congrArg Prod.snd hv_mem⟩
      · rcases hv_mem with rfl | rfl <;> exact ⟨rfl, fun h' => absurd h' hs⟩
    have hv1 : h.1 ∈ S_cut := hvh.1 ▸ hvS
    dsimp [halfPt]; rw [dite_eq_left hv1]
    set vs : S_cut := ⟨h.1, hv1⟩
    set xs : ℝ := if h.2 then av vs / 2 else -(av vs / 2)
    have hxs_oo : xs ∈ Set.Ioo (Lv vs) (av vs) ∧ xs ≠ 0 := by
      cases hb : h.2 <;> simp only [xs, hb, Bool.false_eq_true, ↓reduceIte]
      · have hns : vs.1 ∉ S_sph := fun h' => by have := hvh.2 (hvh.1 ▸ h'); simp [hb] at this
        rw [hLv_M vs hns]; exact ⟨⟨by linarith [hav_pos vs], by linarith [hav_pos vs]⟩, by linarith [hav_pos vs]⟩
      · have hL_le : Lv vs ≤ 0 := by
          by_cases hs : vs.1 ∈ S_sph
          · rw [hLv_S vs hs]
          · rw [hLv_M vs hs]; linarith [hav_pos vs]
        exact ⟨⟨by linarith [hav_pos vs], by linarith [hav_pos vs]⟩, by linarith [hav_pos vs]⟩
    have he_ne : Complex.exp (Complex.I * (θv vs : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hbox_pt : φv vs xs ∈ rotBox vs.1 (θv vs) (av vs) (bv vs) := by
      simp only [rotBox, mv1RotBox, Set.mem_ofPred_eq, φv, add_sub_cancel_left, ← mul_assoc,
        inv_mul_cancel₀ he_ne, one_mul, Set.mem_Ioo]
      have hx_ab : |xs| < av vs := by
        by_cases h2 : h.2 = true <;> simp only [xs, h2, Bool.false_eq_true, ↓reduceIte, abs_neg,
          abs_of_pos (half_pos (hav_pos vs))] <;> linarith [hav_pos vs]
      exact ⟨abs_lt.mp hx_ab, abs_lt.mp (hfv_bd vs xs (abs_le.mp hx_ab.le))⟩
    exact (hv_iff vs (φv vs xs) hbox_pt).mpr ⟨xs, hxs_oo.1, hxs_oo.2, rfl⟩
  -- For each `h ∈ H_fin`, `h.1 ∈ closure (compOf h) \ compOf h`, and `compOf h = compOf h'` for a UNIQUE `h' ≠ h`!
  have hmem_fr_h : ∀ h ∈ H_fin, h.1 ∈ closure (compOf h) \ compOf h := fun h hh => by
    obtain ⟨v, hvS, hv_mem⟩ := Finset.mem_biUnion.mp hh
    have hvh : h.1 = v ∧ (v ∈ S_sph → h.2 = true) := by
      split_ifs at hv_mem with hs <;> simp at hv_mem
      · exact ⟨congrArg Prod.fst hv_mem, fun _ => congrArg Prod.snd hv_mem⟩
      · rcases hv_mem with rfl | rfl <;> exact ⟨rfl, fun h' => absurd h' hs⟩
    have hv1 : h.1 ∈ S_cut := hvh.1 ▸ hvS
    set vs : S_cut := ⟨h.1, hv1⟩
    have hnot : h.1 ∉ compOf h := fun hm => (connectedComponentIn_subset U_rem _ hm).2 hv1
    let xn : ℕ → ℝ := fun n => if h.2 then av vs / ((n : ℝ) + 2) else -(av vs / ((n : ℝ) + 2))
    have hxn_in : ∀ n, φv vs (xn n) ∈ compOf h := fun n => by
      have he_ne : Complex.exp (Complex.I * (θv vs : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      have : φv vs (xn n) ∈ compOf h := by
        cases hb : h.2 <;> simp only [xn, hb, Bool.false_eq_true, ↓reduceIte]
        · have hns : vs.1 ∉ S_sph := fun h' => by have := hvh.2 (hvh.1 ▸ h'); simp [hb] at this
          have hsub : ∀ x ∈ Set.Ioo (-av vs) 0, φv vs x ∈ U_rem := fun x hx =>
            (hv_iff vs (φv vs x) (by
              simp only [rotBox, mv1RotBox, Set.mem_ofPred_eq, φv, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul, Set.mem_Ioo]
              exact ⟨⟨hx.1, by linarith [hx.2, hav_pos vs]⟩, abs_lt.mp (hfv_bd vs x ⟨hx.1.le, by linarith [hx.2, hav_pos vs]⟩)⟩)).mpr
              ⟨x, by rw [hLv_M vs hns]; exact ⟨hx.1, by linarith [hx.2, hav_pos vs]⟩, hx.2.ne, rfl⟩
          exact (isPreconnected_Ioo.image (φv vs)
            (continuousOn_const.add (continuousOn_const.mul (mv1_cont_pair
              ((hfv_cd vs).continuousOn.mono fun t ht => ⟨ht.1.le, by linarith [ht.2, hav_pos vs]⟩))))).subset_connectedComponentIn
            ⟨-(av vs / 2), ⟨by linarith [hav_pos vs], by linarith [hav_pos vs]⟩, by dsimp [halfPt]; rw [dite_eq_left hv1, hb]; rfl⟩
            (fun _ ⟨t, ht, hqt⟩ => hqt ▸ hsub t ht)
            ⟨-(av vs / ((n : ℝ) + 2)), ⟨by
              have : av vs / ((n : ℝ) + 2) < av vs := div_lt_self (hav_pos vs) (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)
              linarith, by linarith [div_pos (hav_pos vs) (by positivity : (0 : ℝ) < n + 2)]⟩, rfl⟩
        · have hsub : ∀ x ∈ Set.Ioo 0 (av vs), φv vs x ∈ U_rem := fun x hx =>
            (hv_iff vs (φv vs x) (by
              simp only [rotBox, mv1RotBox, Set.mem_ofPred_eq, φv, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul, Set.mem_Ioo]
              exact ⟨⟨by linarith [hx.1, hav_pos vs], hx.2⟩, abs_lt.mp (hfv_bd vs x ⟨by linarith [hx.1, hav_pos vs], hx.2.le⟩)⟩)).mpr
              ⟨x, ⟨by by_cases hs : vs.1 ∈ S_sph
                      · rw [hLv_S vs hs]; exact hx.1
                      · rw [hLv_M vs hs]; linarith [hx.1, hav_pos vs], hx.2⟩, hx.1.ne', rfl⟩
          exact (isPreconnected_Ioo.image (φv vs)
            (continuousOn_const.add (continuousOn_const.mul (mv1_cont_pair
              ((hfv_cd vs).continuousOn.mono fun t ht => ⟨by linarith [ht.1, hav_pos vs], ht.2.le⟩))))).subset_connectedComponentIn
            ⟨av vs / 2, ⟨half_pos (hav_pos vs), by linarith [hav_pos vs]⟩, by dsimp [halfPt]; rw [dite_eq_left hv1, hb]; rfl⟩
            (fun _ ⟨t, ht, hqt⟩ => hqt ▸ hsub t ht)
            ⟨av vs / ((n : ℝ) + 2), ⟨div_pos (hav_pos vs) (by positivity : (0 : ℝ) < n + 2),
              div_lt_self (hav_pos vs) (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)⟩, rfl⟩
      exact this
    have hxn_lim : Tendsto xn atTop (𝓝 0) := by
      dsimp [xn]; by_cases h2 : h.2 = true
      · simp only [h2]
        exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have h0 : Tendsto (fun n : ℕ => av vs / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        simpa [neg_zero] using h0.neg
    have hφv_c : ContinuousAt (φv vs) 0 :=
      continuousAt_const.add (continuousAt_const.mul (mv1_contAt_pair
        (((hfv_cd vs).mono Set.Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-av vs) (av vs) from ⟨by linarith [hav_pos vs], hav_pos vs⟩))).continuousAt))
    have hφv_0 : φv vs 0 = h.1 := by simp [φv, hfv_0 vs, vs, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
    exact ⟨mem_closure_of_tendsto (hφv_0 ▸ hφv_c.tendsto.comp hxn_lim) (Eventually.of_forall hxn_in), hnot⟩
  -- Key bijection: every `C = connectedComponentIn U_rem y` hits `H_fin` in EXACTLY 2 distinct elements!
  have hcomp_two : ∀ h ∈ H_fin, ∃! h' : ℂ × Bool, h' ∈ H_fin ∧ h' ≠ h ∧ compOf h' = compOf h := by
    intro h hh
    obtain ⟨w, c, d, hc_ge, hcd, hd_le, hφc_S, hφd_S, hφ_ne, hC_eq, hcl_eq, hfr_eq, hφ_oo_U, _⟩ :=
      hcomp_arc (halfPt h) (hhalf_U h hh)
    have h1_fr : h.1 ∈ ({φg w c, φg w d} : Set ℂ) := hfr_eq ▸ hmem_fr_h h hh
    have hside_of_pt : ∀ (q : ℂ), q ∈ ({φg w c, φg w d} : Set ℂ) →
        ∃! s : Bool, (q, s) ∈ H_fin ∧ compOf (q, s) = compOf h := by
      intro q hq
      have hqS : q ∈ S_cut := hq.elim (fun h1 => h1 ▸ hφc_S) (fun h2 => h2 ▸ hφd_S)
      set qs : S_cut := ⟨q, hqS⟩
      set e_q := Complex.exp (Complex.I * (θv qs : ℂ))
      have heq_ne : e_q ≠ 0 := Complex.exp_ne_zero _
      -- Pull `φg w x` (for `x ∈ Ioo c d` close to `c` or `d`) into `rotBox q (θv qs) (av qs) (bv qs)`!
      let t_end : ℝ := if q = φg w c then c else d
      have hφ_end : φg w t_end = q := by
        dsimp [t_end]; split_ifs with he; exact he.symm; exact (hq.resolve_left he).symm
      let tn : ℕ → ℝ := fun n =>
        if q = φg w c then c + (d - c) / ((n : ℝ) + 2) else d - (d - c) / ((n : ℝ) + 2)
      have htn_oo : ∀ n, tn n ∈ Set.Ioo c d := fun n => by
        have hdc : 0 < d - c := by linarith
        have hlt1 : (d - c) / ((n : ℝ) + 2) < d - c := div_lt_self hdc (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)
        have hpos1 : 0 < (d - c) / ((n : ℝ) + 2) := div_pos hdc (by positivity)
        dsimp [tn]; split_ifs <;> exact ⟨by linarith, by linarith⟩
      have htn_lim : Tendsto tn atTop (𝓝 t_end) := by
        dsimp [tn, t_end]; split_ifs
        · simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := d - c)).div_atTop
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
        · simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := d - c)).div_atTop
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
      have hL_ge : -ag w ≤ Lg w := by
        by_cases h' : w.1 ∈ S_sph_set
        · rw [hLg_S w h']; linarith [hag_pos w]
        · have hwM : w.1 ∈ M_set := (show w.1 ∈ M_set ∪ S_sph_set by rw [← hKrem_eq_union]; exact w.2).resolve_right h'
          rw [hLg_M w hwM]
      have hφw_cont : ContinuousOn (φg w) (Set.Icc c d) :=
        continuousOn_const.add (continuousOn_const.mul (mv1_cont_pair
          (((hfg_cd w).mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousOn)))
      have htn_end_in : t_end ∈ Set.Icc c d := by dsimp [t_end]; split_ifs <;> exact ⟨by linarith, by linarith⟩
      have hφtn_lim : Tendsto (fun n => φg w (tn n)) atTop (𝓝 q) :=
        hφ_end ▸ (hφw_cont.continuousWithinAt htn_end_in).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htn_lim
            (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (htn_oo n)))
      have hq_box : q ∈ rotBox q (θv qs) (av qs) (bv qs) := by
        simp only [rotBox, mv1RotBox, Set.mem_ofPred_eq, sub_self, mul_zero, Complex.zero_re, Complex.zero_im, Set.mem_Ioo]
        exact ⟨⟨by linarith [hav_pos qs], hav_pos qs⟩, ⟨by linarith [hbv_pos qs], hbv_pos qs⟩⟩
      obtain ⟨N, hN⟩ := (hφtn_lim.eventually ((hrotBox_open _ _ _ _).mem_nhds hq_box)).exists_forall_of_atTop
      have hN_in := hN N le_rfl
      obtain ⟨xN, hxN_oo, hxN_ne, hxN_eq⟩ := (hv_iff qs (φg w (tn N)) hN_in).mp (hφ_oo_U (tn N) (htn_oo N))
      have hN_comp : φg w (tn N) ∈ compOf h := by
        change φg w (tn N) ∈ connectedComponentIn U_rem (halfPt h)
        rw [hC_eq]; exact ⟨tn N, htn_oo N, rfl⟩
      -- Let `s := decide (0 < xN)`. Then `halfPt (q, s)` is connected to `φv qs xN = φg w (tn N)` inside `U_rem`!
      let s0 : Bool := decide (0 < xN)
      have hs0_H : (q, s0) ∈ H_fin := by
        refine Finset.mem_biUnion.mpr ⟨q, hqS, ?_⟩
        split_ifs with hsp
        · have hx_pos : 0 < xN := by rw [hLv_S qs hsp] at hxN_oo; exact hxN_oo.1
          simp [s0, hx_pos]
        · cases s0 <;> simp
      have hs0_eq : compOf (q, s0) = compOf h := by
        have hconn_pt : halfPt (q, s0) ∈ compOf h := by
          dsimp [halfPt]; rw [dite_eq_left hqS]
          have hsub_u : ∀ (L' R' x₀ : ℝ), (∀ x ∈ Set.Ioo L' R', x ∈ Set.Ioo (Lv qs) (av qs) ∧ x ≠ 0) →
              x₀ ∈ Set.Ioo L' R' → xN ∈ Set.Ioo L' R' → φv qs x₀ ∈ compOf h := by
            intro L' R' x₀ hLR h1 h2
            have hsub_U : ∀ x ∈ Set.Ioo L' R', φv qs x ∈ U_rem := fun x hx =>
              (hv_iff qs (φv qs x) (by
                have ⟨hxo, _⟩ := hLR x hx
                have hL_ge' : -av qs ≤ Lv qs := by
                  by_cases hs : qs.1 ∈ S_sph
                  · rw [hLv_S qs hs]; linarith [hav_pos qs]
                  · rw [hLv_M qs hs]
                simp only [rotBox, mv1RotBox, Set.mem_ofPred_eq, φv, add_sub_cancel_left, ← mul_assoc,
                  inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul, Set.mem_Ioo]
                exact ⟨⟨by linarith [hxo.1], hxo.2⟩, abs_lt.mp (hfv_bd qs x ⟨by linarith [hxo.1], hxo.2.le⟩)⟩)).mpr
                ⟨x, (hLR x hx).1, (hLR x hx).2, rfl⟩
            have hL_ge' : -av qs ≤ Lv qs := by
              by_cases hs : qs.1 ∈ S_sph
              · rw [hLv_S qs hs]; linarith [hav_pos qs]
              · rw [hLv_M qs hs]
            have hcont_seg : ContinuousOn (φv qs) (Set.Ioo L' R') :=
              continuousOn_const.add (continuousOn_const.mul (mv1_cont_pair
                ((hfv_cd qs).continuousOn.mono fun x hx =>
                  ⟨by linarith [(hLR x hx).1.1], (hLR x hx).1.2.le⟩)))
            have h1_in := (isPreconnected_Ioo.image (φv qs) hcont_seg).subset_connectedComponentIn
              ⟨xN, h2, hxN_eq.symm⟩ (fun _ ⟨t, ht, hqt⟩ => hqt ▸ hsub_U t ht)
              ⟨x₀, h1, rfl⟩
            rw [← connectedComponentIn_eq hN_comp] at h1_in; exact h1_in
          rcases lt_or_gt_of_ne hxN_ne with hxn | hxp
          · have hs_f : s0 = false := by simp [s0, not_lt.mpr hxn.le]
            have hns : qs.1 ∉ S_sph := fun hsp => by rw [hLv_S qs hsp] at hxN_oo; linarith [hxN_oo.1]
            have hif : (if s0 = true then av qs / 2 else -(av qs / 2)) = -(av qs / 2) := by rw [hs_f]; rfl
            rw [hif]
            exact hsub_u (-av qs) 0 (-(av qs / 2)) (fun x hx => ⟨by rw [hLv_M qs hns]; exact ⟨hx.1, by linarith [hx.2, hav_pos qs]⟩, hx.2.ne⟩)
              ⟨by linarith [hav_pos qs], by linarith [hav_pos qs]⟩
              ⟨by rw [hLv_M qs hns] at hxN_oo; exact hxN_oo.1, hxn⟩
          · have hs_t : s0 = true := by simp [s0, hxp]
            have hif : (if s0 = true then av qs / 2 else -(av qs / 2)) = av qs / 2 := by rw [hs_t]; rfl
            rw [hif]
            exact hsub_u 0 (av qs) (av qs / 2) (fun x hx => ⟨⟨by
              by_cases hs : qs.1 ∈ S_sph
              · rw [hLv_S qs hs]; exact hx.1
              · rw [hLv_M qs hs]; linarith [hx.1, hav_pos qs], hx.2⟩, hx.1.ne'⟩)
              ⟨half_pos (hav_pos qs), by linarith [hav_pos qs]⟩ ⟨hxp, hxN_oo.2⟩
        exact (connectedComponentIn_eq hconn_pt).symm
      -- Uniqueness: `compOf (q, false) ≠ compOf (q, true)` when `q ∉ S_sph`!
      refine ⟨s0, ⟨hs0_H, hs0_eq⟩, fun s ⟨hsH, hs_comp⟩ => ?_⟩
      by_cases hsp : q ∈ S_sph
      · have h1 : s = true := by
          obtain ⟨v, _, hv_mem⟩ := Finset.mem_biUnion.mp hsH
          by_cases hvs : v ∈ S_sph
          · rw [ite_eq_left hvs] at hv_mem; simp only [Finset.mem_singleton, Prod.mk.injEq] at hv_mem; exact hv_mem.2
          · rw [ite_eq_right hvs] at hv_mem; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hv_mem
            exact absurd (hv_mem.elim (fun h => h.1 ▸ hsp) (fun h => h.1 ▸ hsp)) hvs
        have h2 : s0 = true := by
          obtain ⟨v, _, hv_mem⟩ := Finset.mem_biUnion.mp hs0_H
          by_cases hvs : v ∈ S_sph
          · rw [ite_eq_left hvs] at hv_mem; simp only [Finset.mem_singleton, Prod.mk.injEq] at hv_mem; exact hv_mem.2
          · rw [ite_eq_right hvs] at hv_mem; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hv_mem
            exact absurd (hv_mem.elim (fun h => h.1 ▸ hsp) (fun h => h.1 ▸ hsp)) hvs
        rw [h1, h2]
      · -- If `s ≠ s0`, then BOTH `φv qs (-δ)` and `φv qs (+δ)` lie in `compOf h = φg w '' Ioo c d`!
        by_contra hne_s
        have hcomp_b : ∀ sb : Bool, compOf (q, sb) = compOf h := fun sb => by
          by_cases h1 : sb = s
          · rw [h1]; exact hs_comp
          · have h2 : sb = s0 := by
              revert h1 hne_s; cases sb <;> cases s <;> cases s0 <;> decide
            rw [h2]; exact hs0_eq
        have ht_end_or : t_end = c ∨ t_end = d := by
          dsimp [t_end]; split_ifs
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hv_q : ∀ y ∈ mv1RotBox q (θv qs) (av qs) (bv qs),
            y ∈ U_rem ↔ ∃ x ∈ Set.Ioo (-av qs) (av qs), x ≠ 0 ∧
              y = q + Complex.exp (Complex.I * (θv qs : ℂ)) * ⟨x, fv qs x⟩ := by
          intro y hy; have := hv_iff qs y hy; rwa [hLv_M qs hsp] at this
        have hpf_eq : halfPt (q, false) = q + Complex.exp (Complex.I * (θv qs : ℂ)) * ⟨-(av qs / 2), fv qs (-(av qs / 2))⟩ := by
          dsimp [halfPt]; rw [dite_eq_left hqS]
        have hpt_eq : halfPt (q, true) = q + Complex.exp (Complex.I * (θv qs : ℂ)) * ⟨av qs / 2, fv qs (av qs / 2)⟩ := by
          dsimp [halfPt]; rw [dite_eq_left hqS]
        exact mv1_two_sides_contra (θv := θv qs) (θg := θg w)
          (hav_pos qs) (hfv_cd qs) (hfv_0 qs) (hfv_bd qs) hv_q
          hC_eq hφ_end ht_end_or hpf_eq hpt_eq (hcomp_b false) (hcomp_b true)
    -- Now pick the unique other endpoint `q' ∈ {φg w c, φg w d} \ {h.1}` and its unique side `s'`!
    have hother : ∃ q' : ℂ, q' ∈ ({φg w c, φg w d} : Set ℂ) ∧ q' ≠ h.1 := by
      rcases h1_fr with he | he
      · exact ⟨φg w d, Or.inr rfl, fun h' => hφ_ne (he.symm.trans h'.symm)⟩
      · exact ⟨φg w c, Or.inl rfl, fun h' => hφ_ne (h'.trans he)⟩
    obtain ⟨q', hq', hq'_ne⟩ := hother
    obtain ⟨s', ⟨hs'H, hs'_eq⟩, hs'_uniq⟩ := hside_of_pt q' hq'
    refine ⟨(q', s'), ⟨hs'H, fun heq => hq'_ne (congrArg Prod.fst heq), hs'_eq⟩, ?_⟩
    rintro ⟨q'', s''⟩ ⟨h''H, h''ne, h''eq⟩
    have hq''_fr : q'' ∈ ({φg w c, φg w d} : Set ℂ) := by
      have hm := hmem_fr_h (q'', s'') h''H; rwa [h''eq, hfr_eq] at hm
    have hq''_eq : q'' = q' := by
      by_contra hnq
      have hq''_h : q'' = h.1 := by
        rcases h1_fr with h1 | h1 <;> rcases hq' with h2 | h2 <;> rcases hq''_fr with h3 | h3
        · exact absurd (h2.trans h1.symm) hq'_ne
        · exact absurd (h2.trans h1.symm) hq'_ne
        · exact h3.trans h1.symm
        · exact absurd (h3.trans h2.symm) hnq
        · exact absurd (h3.trans h2.symm) hnq
        · exact h3.trans h1.symm
        · exact absurd (h2.trans h1.symm) hq'_ne
        · exact absurd (h2.trans h1.symm) hq'_ne
      subst hq''_h
      obtain ⟨s0, _, hs0_u⟩ := hside_of_pt h.1 h1_fr
      have hs1 := hs0_u s'' ⟨h''H, h''eq⟩
      have hs2 := hs0_u h.2 ⟨hh, rfl⟩
      exact h''ne (Prod.ext rfl (hs1.trans hs2.symm))
    subst hq''_eq
    exact Prod.ext rfl (hs'_uniq s'' ⟨h''H, h''eq⟩)
  -- Build the fixed-point-free involution `τ` on `H_fin` and contradict `even_card_of_invol`!
  let τ : ℂ × Bool → ℂ × Bool := fun h =>
    if hh : h ∈ H_fin then (hcomp_two h hh).choose else h
  have hτ_mem : ∀ h ∈ H_fin, τ h ∈ H_fin := fun h hh => by
    dsimp [τ]; rw [dite_eq_left hh]; exact (hcomp_two h hh).choose_spec.1.1
  have hτ_ne : ∀ h ∈ H_fin, τ h ≠ h := fun h hh => by
    dsimp [τ]; rw [dite_eq_left hh]; exact (hcomp_two h hh).choose_spec.1.2.1
  have hτ_inv : ∀ h ∈ H_fin, τ (τ h) = h := fun h hh => by
    have h1 := hτ_mem h hh
    have h2 : compOf (τ h) = compOf h := by
      dsimp [τ]; rw [dite_eq_left hh]; exact (hcomp_two h hh).choose_spec.1.2.2
    dsimp [τ]; rw [dite_eq_left h1]
    exact ((hcomp_two (τ h) h1).choose_spec.2 h ⟨hh, (hτ_ne h hh).symm, h2.symm⟩).symm
  have hH_even : Even H_fin.card := even_card_of_invol H_fin τ hτ_mem hτ_inv hτ_ne
  obtain ⟨k₁, hk₁⟩ := hH_odd
  obtain ⟨k₂, hk₂⟩ := hH_even
  omega

theorem exists_separated_side_points {c_pot : ℝ} (hc_pos : 0 < c_pot) {u : ℂ → ℂ}
    (hgl : SatisfiesEntireGL c_pot u) (hne : ¬(∀ z : ℂ, u z = 0))
    {z₀ : ℂ} (hz₀ : z₀ ∈ accumZeros u) :
    ∃ (p₁ p₂ : ℂ), p₁ ∉ accumZeros u ∧ p₂ ∉ accumZeros u ∧ u p₁ ≠ 0 ∧ u p₂ ≠ 0 ∧
      p₂ ∉ connectedComponentIn (accumZeros u)ᶜ p₁ := by
  obtain ⟨p₁, p₂, hp₁_not, hp₂_not, hp₁_nz, hp₂_nz, hodd⟩ :=
    mv1_exists_odd_compact_branch_set hc_pos hgl hne hz₀
  exact ⟨p₁, p₂, hp₁_not, hp₂_not, hp₁_nz, hp₂_nz, fun hconn => by
    obtain ⟨p, K_odd, hp_K, hK_cl, hK_cpt, hball_prop⟩ := hodd hconn
    exact mv1_not_odd_compact_branch_set hp_K hK_cl hK_cpt hball_prop⟩

end GeoMV1
