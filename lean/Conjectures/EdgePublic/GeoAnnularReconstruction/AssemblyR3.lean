import Conjectures.EdgePublic.GeoAnnularReconstruction.SecondDeriv
import Conjectures.EdgePublic.GeoAnnularReconstruction.UniquenessR2

noncomputable section
open scoped BigOperators

namespace GeoAnnular

/-! ### 1. Basic Projection, Gradient, and Covering Helpers -/

lemma proj_eq_formula (R : ℝ) (z : X) :
    proj R z = (R : ℂ) * ((z 0 : ℂ) + Complex.I * (z 1 : ℂ)) := by
  apply Complex.ext <;> simp [proj]

private lemma proj_injOn_upper {n : ℕ} {x : Fin n → X} (hx : good n x) {R : ℝ} (hR : 0 < R)
    {i j : Fin n} (hi2 : 0 < x i 2) (hj2 : 0 < x j 2) (heq : proj R (x i) = proj R (x j)) :
    i = j := by
  apply hx.2
  rw [← lift_proj hR (hx.1 i) hi2.le, ← lift_proj hR (hx.1 j) hj2.le, heq]

private lemma R_chord_north_ge_of_tail {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (hTR : T ≤ R / 10)
    {w : X} (hw : sphere w) (htail : ¬(0 < w 2) ∨ T < ‖proj R w‖) :
    T ≤ R * chord (lift R 0) w := by
  rcases htail with hle0 | hgt
  · push Not at hle0
    have hsq : chord (lift R 0) w ^ 2 = 2 - 2 * w 2 := by
      rw [chord_sq, Fin.sum_univ_three]
      have h0 : lift R 0 0 = 0 := by simp [lift]
      have h1 : lift R 0 1 = 0 := by simp [lift]
      have h2 : lift R 0 2 = 1 := by simp [lift]
      have hws : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
        simpa [Fin.sum_univ_three] using (sphere_iff_sq w).mp hw
      rw [h0, h1, h2]
      linarith
    have hch1 : 1 ≤ chord (lift R 0) w := by
      nlinarith [chord_nonneg (lift R 0) w]
    nlinarith
  · have h1 := proj_dist_le_R_chord hR.le (lift R 0) w
    rw [proj_lift hR 0, zero_sub, norm_neg] at h1
    linarith

private lemma gradC_scaledPot_eq_sum {s R : ℝ} (hR : 0 < R) {n : ℕ} {x : Fin n → X}
    (hxs : ∀ j, sphere (x j)) (k : Fin n) {z : ℂ} (hzR : ‖z‖ ≤ R / 4)
    (havoid : ∀ j ∈ Finset.univ.erase k, lift R z ≠ x j) :
    gradC (scaledPot s R x k) z = ∑ j ∈ Finset.univ.erase k, pairGrad s R (x j) z := by
  obtain ⟨_, _, hbd1⟩ := norm_iteratedFDeriv_pairPot_le s 1 (by norm_num)
  have hdiff : ∀ j ∈ Finset.univ.erase k, DifferentiableAt ℝ (pairPot s R (x j)) z := by
    intro j hj
    have hch_pos : 0 < R * chord (lift R z) (x j) :=
      mul_pos hR (chord_pos_of_ne (havoid j hj))
    have hcd := (hbd1 hR hzR (hxs j) hch_pos (z := z) (by simp; positivity) (by simp; positivity)).1
    exact hcd.differentiableAt (by simp)
  unfold pairGrad gradC
  have heq : scaledPot s R x k = fun w => ∑ j ∈ Finset.univ.erase k, pairPot s R (x j) w := rfl
  rw [heq, fderiv_fun_sum hdiff, map_sum]

private lemma upper_covering_Y {n : ℕ} {x : Fin n → X} {R b H C_cov : ℝ}
    (hR : 0 < R) (hC : 0 < C_cov) (hHR : H ≤ R / 4) (hRC : 4 * C_cov + 4 ≤ R)
    (hcov_sph : ∀ w, sphere w → ∃ i : Fin n, R * chord w (x i) ≤ C_cov) :
    ∀ z : ℂ, 2 * b + 2 + C_cov < ‖z‖ → ‖z‖ < H - C_cov →
      ∃ y ∈ {z : ℂ | ∃ k : Fin n, 0 < x k 2 ∧ 2 * b + 2 < ‖proj R (x k)‖ ∧ ‖proj R (x k)‖ < H ∧
        z = proj R (x k)}, ‖y - z‖ ≤ C_cov := by
  intro z hz1 hz2
  have hzR : ‖z‖ ≤ R / 4 := by linarith
  have hsph : sphere (lift R z) := lift_sphere hR (by linarith)
  obtain ⟨k, hk⟩ := hcov_sph (lift R z) hsph
  have hk_dist : ‖proj R (x k) - z‖ ≤ C_cov := by
    have h1 := proj_dist_le_R_chord hR.le (x k) (lift R z)
    rw [proj_lift hR z, chord_symm] at h1
    exact h1.trans hk
  have hk2 : 0 < x k 2 := by
    have hlz2 : 1 / 2 < lift R z 2 := by
      have hsq : (lift R z 2) ^ 2 = 1 - (‖z‖ / R) ^ 2 := by
        have h1 : lift R z 2 = Real.sqrt (1 - (‖z‖ / R) ^ 2) := by
          unfold lift; simp [div_pow, Complex.sq_norm, Complex.normSq_apply]
        rw [h1, Real.sq_sqrt]
        have hdiv : ‖z‖ / R ≤ 1 / 4 := (div_le_iff₀ hR).mpr (by linarith)
        have hdiv0 : 0 ≤ ‖z‖ / R := div_nonneg (norm_nonneg z) hR.le
        nlinarith
      have hdiv : ‖z‖ / R ≤ 1 / 4 := (div_le_iff₀ hR).mpr (by linarith)
      have hdiv0 : 0 ≤ ‖z‖ / R := div_nonneg (norm_nonneg z) hR.le
      have hpos := lift_z2_pos hR (z := z) (by linarith)
      nlinarith
    have hdiff2 : |lift R z 2 - x k 2| ≤ C_cov / R := by
      have hle_ch : |lift R z 2 - x k 2| ≤ chord (lift R z) (x k) := by
        have hsq := chord_sq (lift R z) (x k)
        rw [Fin.sum_univ_three] at hsq
        have hnn : 0 ≤ chord (lift R z) (x k) := chord_nonneg _ _
        have hsq_le : (lift R z 2 - x k 2) ^ 2 ≤ chord (lift R z) (x k) ^ 2 := by
          nlinarith [sq_nonneg (lift R z 0 - x k 0), sq_nonneg (lift R z 1 - x k 1)]
        nlinarith [sq_abs (lift R z 2 - x k 2), abs_nonneg (lift R z 2 - x k 2)]
      have hch_le : chord (lift R z) (x k) ≤ C_cov / R := (le_div_iff₀ hR).mpr (by linarith)
      exact hle_ch.trans hch_le
    have hCR : C_cov / R < 1 / 2 := (div_lt_iff₀ hR).mpr (by linarith)
    linarith [(abs_le.mp hdiff2).2]
  have hk_lo : 2 * b + 2 < ‖proj R (x k)‖ := by
    have := norm_sub_norm_le z (proj R (x k)); rw [norm_sub_rev] at this; linarith
  have hk_hi : ‖proj R (x k)‖ < H := by
    have htri := norm_add_le z (proj R (x k) - z); rw [add_sub_cancel] at htri; linarith
  exact ⟨proj R (x k), ⟨k, hk2, hk_lo, hk_hi, rfl⟩, hk_dist⟩

/-! ### 2. Modular Bounds for Near, Far, and Tail Parts of the Field Difference -/

private lemma near_diff_bound {s R H H_cut c_sep η : ℝ}
    (hR : 0 < R) (hH : 4 ≤ H) (hHcut : 5 * H ≤ H_cut) (hc : 0 < c_sep)
    (hHR : 10 * H_cut ≤ R) (hη_nn : 0 ≤ η) (hη_le : η ≤ min (c_sep / 4) 1)
    {C_near0 : ℝ} (hCn0 : 0 ≤ C_near0)
    (hnear0 : ∀ {R' : ℝ}, 10 * H_cut ≤ R' → ∀ {z u u' : ℂ},
      ‖z‖ ≤ H_cut → ‖u‖ ≤ 4 * H_cut → ‖u'‖ ≤ 4 * H_cut →
      c_sep / 2 ≤ ‖z - u‖ → ‖u - u'‖ ≤ (c_sep / 2) / 2 →
      ‖pairGrad s R' (lift R' u) z - pairGrad s R' (lift R' u') z‖ ≤ C_near0 * ‖u - u'‖)
    {n : ℕ} {x y : Fin n → X} (hxs : ∀ j, sphere (x j)) (hys : ∀ j, sphere (y j))
    (hx_sep : ∀ i j, i ≠ j → c_sep ≤ R * chord (x i) (x j))
    (N_x : Finset (Fin n)) (k : Fin n) (hk2 : 0 < x k 2) (hkH : ‖proj R (x k)‖ < H)
    (e_idx : Fin n → Fin n)
    (hNx_mem : ∀ j ∈ N_x, j ≠ k ∧ 0 < x j 2 ∧ ‖proj R (x j)‖ ≤ H_cut ∧
      0 < y (e_idx j) 2 ∧ ‖proj R (x j) - proj R (y (e_idx j))‖ ≤ η) :
    ‖∑ j ∈ N_x, (pairGrad s R (x j) (proj R (x k)) - pairGrad s R (y (e_idx j)) (proj R (x k)))‖ ≤
      (6 * (12 * (2 * H_cut) / c_sep + 1) ^ 2 * C_near0) * η := by
  have hH_pos : 0 < H := by linarith
  have hHcut_pos : 0 < H_cut := by linarith
  have hcard : (N_x.card : ℝ) ≤ 6 * (12 * (2 * H_cut) / c_sep + 1) ^ 2 := by
    have hsub : N_x ⊆ Finset.univ.filter (fun j : Fin n => R * chord (lift R 0) (x j) ≤ 2 * H_cut) := by
      intro j hj
      obtain ⟨_, hj2, hjH, _, _⟩ := hNx_mem j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h0 : ‖(0 : ℂ)‖ < R := by rw [norm_zero]; linarith
      have h1 := R_chord_le_two_proj_dist hR (lift_sphere hR h0.le) (hxs j)
        (lift_z2_pos hR h0) hj2
        (by rw [proj_lift hR 0, norm_zero]; linarith) (by linarith)
      rw [proj_lift hR 0, zero_sub, norm_neg] at h1
      linarith
    have hle_c : (N_x.card : ℝ) ≤ ((Finset.univ.filter fun j => R * chord (lift R 0) (x j) ≤ 2 * H_cut).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hle_c.trans (card_ball_sphere_le hxs hR hc hx_sep (lift R 0) (by positivity))
  have hterm : ∀ j ∈ N_x,
      ‖pairGrad s R (x j) (proj R (x k)) - pairGrad s R (y (e_idx j)) (proj R (x k))‖ ≤ C_near0 * η := by
    intro j hj
    obtain ⟨hne, hj2, hjH, hej2, hdist⟩ := hNx_mem j hj
    rw [← lift_proj hR (hxs j) hj2.le, ← lift_proj hR (hys (e_idx j)) hej2.le]
    have hsep_p : c_sep / 2 ≤ ‖proj R (x k) - proj R (x j)‖ := by
      have h1 := R_chord_le_two_proj_dist hR (hxs k) (hxs j) hk2 hj2 (by linarith) (by linarith)
      linarith [hx_sep k j hne.symm]
    have hu'_le : ‖proj R (y (e_idx j))‖ ≤ 4 * H_cut := by
      have htri := norm_add_le (proj R (x j)) (proj R (y (e_idx j)) - proj R (x j))
      rw [add_sub_cancel, norm_sub_rev] at htri
      linarith [hη_le.trans (min_le_right _ _)]
    have h1 := hnear0 hHR (by linarith) (by linarith) hu'_le hsep_p
      (hdist.trans (by linarith [hη_le.trans (min_le_left _ _)]))
    exact h1.trans (mul_le_mul_of_nonneg_left hdist hCn0)
  calc ‖∑ j ∈ N_x, (pairGrad s R (x j) (proj R (x k)) - pairGrad s R (y (e_idx j)) (proj R (x k)))‖
      ≤ ∑ j ∈ N_x, ‖pairGrad s R (x j) (proj R (x k)) - pairGrad s R (y (e_idx j)) (proj R (x k))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ N_x, C_near0 * η := Finset.sum_le_sum hterm
    _ = (N_x.card : ℝ) * (C_near0 * η) := by simp
    _ ≤ (6 * (12 * (2 * H_cut) / c_sep + 1) ^ 2) * (C_near0 * η) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hCn0 hη_nn)
    _ = (6 * (12 * (2 * H_cut) / c_sep + 1) ^ 2 * C_near0) * η := by ring

private lemma iteratedFDeriv_finset_sum_r3 {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Finset ι} {f : ι → E → F} {z : E} (k : ℕ)
    (hf : ∀ j ∈ S, ContDiffAt ℝ (k : ℕ) (f j) z) :
    iteratedFDeriv ℝ k (fun w => ∑ j ∈ S, f j w) z = ∑ j ∈ S, iteratedFDeriv ℝ k (f j) z := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rcases k with _ | k
    · ext m; simp
    · exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) (Nat.succ_ne_zero k) (0 : F)) z
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : ContDiffAt ℝ (k : ℕ) (fun w => ∑ j ∈ s, f j w) z :=
      ContDiffAt.sum fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun w => ∑ j ∈ insert a s, f j w) = fun w => f a w + ∑ j ∈ s, f j w := by
      ext w; exact Finset.sum_insert ha
    rw [heq, show (fun w => f a w + ∑ j ∈ s, f j w) = f a + (fun w => ∑ j ∈ s, f j w) from rfl,
      iteratedFDeriv_add_apply h1 h2, Finset.sum_insert ha,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma far_matched_taylor_bound {s R H H_cut c_sep η : ℝ} (hs : -2 < s) (m : ℕ) (hm1 : 1 ≤ m)
    (hR : 0 < R) (hH : 4 ≤ H) (hHcut : max (5 * H) (c_sep + 1) ≤ H_cut) (hc : 0 < c_sep)
    (_hHR : 10 * H_cut ≤ R) (hη_nn : 0 ≤ η) (hη_le : η ≤ 1)
    {C_far0 : ℝ} (hCf0 : 0 ≤ C_far0)
    (hfar0 : ∀ {R' : ℝ}, 0 < R' → ∀ {u u' : ℂ},
      0 < ‖u‖ → ‖u‖ ≤ R' / 3 → ‖u'‖ ≤ R' / 3 →
      ‖u - u'‖ ≤ ‖u‖ / 4 → ∀ {z : ℂ}, ‖z‖ ≤ ‖u‖ / 4 →
      ‖iteratedFDeriv ℝ (m + 1) (fun w => pairGrad s R' (lift R' u) w - pairGrad s R' (lift R' u') w) z‖ ≤
        C_far0 * ‖u - u'‖ * ‖u‖ ^ (-s - ((m + 1 : ℕ) : ℝ) - 2))
    {n : ℕ} {x y : Fin n → X} (hxs : ∀ j, sphere (x j)) (hys : ∀ j, sphere (y j))
    (hx_sep : ∀ i j, i ≠ j → c_sep ≤ R * chord (x i) (x j))
    (F_x : Finset (Fin n)) (e_idx : Fin n → Fin n)
    (hFx_mem : ∀ j ∈ F_x, 0 < x j 2 ∧ H_cut < ‖proj R (x j)‖ ∧ ‖proj R (x j)‖ ≤ R / 10 ∧
      0 < y (e_idx j) 2 ∧ ‖proj R (y (e_idx j))‖ ≤ R / 10 ∧
      ‖proj R (x j) - proj R (y (e_idx j))‖ ≤ η) :
    let f_far : ℂ → ℂ := fun w => ∑ j ∈ F_x, (pairGrad s R (x j) w - pairGrad s R (y (e_idx j)) w)
    ContDiffAt ℝ (⊤ : ℕ∞) f_far 0 ∧
    ∀ z : ℂ, ‖z‖ < H →
      ‖f_far z - taylorPoly m f_far z‖ ≤
        (C_far0 * (2 : ℝ) ^ (s + (m : ℝ) + 3) *
          (6 * (25 / c_sep) ^ 2 / (1 - (2 : ℝ) ^ (2 - (s + (m : ℝ) + 3)))) *
          H_cut ^ (2 - (s + (m : ℝ) + 3)) * H ^ (m + 1) / (m.factorial : ℝ)) * η := by
  intro f_far
  have hH_pos : 0 < H := by linarith
  have hHcut_5H : 5 * H ≤ H_cut := (le_max_left _ _).trans hHcut
  have hHcut_c : c_sep + 1 ≤ H_cut := (le_max_right _ _).trans hHcut
  obtain ⟨_, _, hcd_pg⟩ := norm_iteratedFDeriv_pairGrad_le s 0
  have hcd_j : ∀ j ∈ F_x, ∀ w : ℂ, ‖w‖ ≤ H →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z => pairGrad s R (x j) z - pairGrad s R (y (e_idx j)) z) w := by
    intro j hj w hw
    obtain ⟨hj2, hgt, _, hej2, _, hdist⟩ := hFx_mem j hj
    have hch_x : H_cut < R * chord (lift R 0) (x j) := by
      have h1 := proj_dist_le_R_chord hR.le (lift R 0) (x j)
      rw [proj_lift hR 0, zero_sub, norm_neg] at h1; linarith
    have hch_y : 4 * H ≤ R * chord (lift R 0) (y (e_idx j)) := by
      have h1 := proj_dist_le_R_chord hR.le (lift R 0) (y (e_idx j))
      rw [proj_lift hR 0, zero_sub, norm_neg] at h1
      have htri := norm_sub_norm_le (proj R (x j)) (proj R (y (e_idx j)))
      linarith
    have hcd1 := (hcd_pg hR (y' := 0) (by simp; linarith) (hxs j) (by linarith) (z := w)
      (by simp; linarith) (by simp; linarith)).1
    have hcd2 := (hcd_pg hR (y' := 0) (by simp; linarith) (hys (e_idx j)) (by linarith) (z := w)
      (by simp; linarith) (by simp; linarith)).1
    exact hcd1.sub hcd2
  refine ⟨ContDiffAt.sum fun j hj => hcd_j j hj 0 (by simp; linarith), fun z hz => ?_⟩
  have hcd_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1 : ℕ) f_far (t • z) := fun t ht => by
    have htz : ‖t • z‖ ≤ H := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hz.le
    exact (ContDiffAt.sum fun j hj => hcd_j j hj (t • z) htz).of_le
      (WithTop.coe_le_coe.mpr (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ ⊤))
  set p : ℝ := s + (m : ℝ) + 3
  have hp_gt2 : 2 < p := by
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    dsimp [p]; linarith
  set M_far : ℝ :=
    C_far0 * (2 : ℝ) ^ p * (6 * (25 / c_sep) ^ 2 / (1 - (2 : ℝ) ^ (2 - p))) * H_cut ^ (2 - p) * η
  have hM_nn : 0 ≤ M_far := by
    have h1 : (2 : ℝ) ^ (2 - p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hden : 0 < 1 - (2 : ℝ) ^ (2 - p) := by linarith
    have hHcut_pos : 0 < H_cut := by linarith
    dsimp [M_far]; positivity
  have hbd_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (m + 1) f_far (t • z)‖ ≤ M_far := by
    intro t ht
    have htz : ‖t • z‖ ≤ H := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hz.le
    have hsum_it : iteratedFDeriv ℝ (m + 1) f_far (t • z) =
        ∑ j ∈ F_x, iteratedFDeriv ℝ (m + 1) (fun w => pairGrad s R (x j) w - pairGrad s R (y (e_idx j)) w) (t • z) :=
      iteratedFDeriv_finset_sum_r3 (m + 1) (fun j hj => (hcd_j j hj (t • z) htz).of_le
        (WithTop.coe_le_coe.mpr (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ ⊤)))
    rw [hsum_it]
    have hsub_sh : F_x ⊆ Finset.univ.filter (fun j : Fin n => H_cut ≤ R * chord (lift R 0) (x j)) := by
      intro j hj
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := proj_dist_le_R_chord hR.le (lift R 0) (x j)
      rw [proj_lift hR 0, zero_sub, norm_neg] at h1
      linarith [(hFx_mem j hj).2.1]
    have hterm_j : ∀ j ∈ F_x,
        ‖iteratedFDeriv ℝ (m + 1) (fun w => pairGrad s R (x j) w - pairGrad s R (y (e_idx j)) w) (t • z)‖ ≤
          (C_far0 * (2 : ℝ) ^ p * η) * (R * chord (lift R 0) (x j)) ^ (-p) := by
      intro j hj
      obtain ⟨hj2, hgt, hleR, hej2, heleR, hdist⟩ := hFx_mem j hj
      have hfn_eq : (fun w => pairGrad s R (x j) w - pairGrad s R (y (e_idx j)) w) =
          fun w => pairGrad s R (lift R (proj R (x j))) w - pairGrad s R (lift R (proj R (y (e_idx j)))) w := by
        rw [lift_proj hR (hxs j) hj2.le, lift_proj hR (hys (e_idx j)) hej2.le]
      rw [hfn_eq]
      have h1 := hfar0 hR (u := proj R (x j)) (u' := proj R (y (e_idx j)))
        (by linarith) (by linarith) (by linarith) (by linarith) (z := t • z) (by linarith)
      have hexp : -s - ((m + 1 : ℕ) : ℝ) - 2 = -p := by dsimp [p]; push_cast; ring
      rw [hexp] at h1
      have hch_le : R * chord (lift R 0) (x j) ≤ 2 * ‖proj R (x j)‖ := by
        have h0 : ‖(0 : ℂ)‖ < R := by rw [norm_zero]; linarith
        have hc2 := R_chord_le_two_proj_dist hR (lift_sphere hR h0.le) (hxs j)
          (lift_z2_pos hR h0) hj2
          (by rw [proj_lift hR 0, norm_zero]; linarith) (by linarith)
        rw [proj_lift hR 0, zero_sub, norm_neg] at hc2; exact hc2
      have hch_pos : 0 < R * chord (lift R 0) (x j) := by
        have hc1 := proj_dist_le_R_chord hR.le (lift R 0) (x j)
        rw [proj_lift hR 0, zero_sub, norm_neg] at hc1; linarith
      have hrpow_le : ‖proj R (x j)‖ ^ (-p) ≤ (2 : ℝ) ^ p * (R * chord (lift R 0) (x j)) ^ (-p) := by
        have hdiv : (R * chord (lift R 0) (x j)) / 2 ≤ ‖proj R (x j)‖ := by linarith
        have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hdiv (by linarith : -p ≤ 0)
        rw [Real.div_rpow hch_pos.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, mul_comm] at h2
        exact h2
      have h2 : C_far0 * ‖proj R (x j) - proj R (y (e_idx j))‖ * ‖proj R (x j)‖ ^ (-p) ≤
          C_far0 * η * ((2 : ℝ) ^ p * (R * chord (lift R 0) (x j)) ^ (-p)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdist hCf0) hrpow_le (Real.rpow_nonneg (norm_nonneg _) _)
          (mul_nonneg hCf0 hη_nn)
      exact h1.trans (h2.trans (by ring_nf; exact le_rfl))
    have hsh := dyadic_shell_sum hxs hR hc hp_gt2 (by linarith : c_sep ≤ H_cut) hx_sep (lift R 0)
    calc ‖∑ j ∈ F_x, iteratedFDeriv ℝ (m + 1) (fun w => pairGrad s R (x j) w - pairGrad s R (y (e_idx j)) w) (t • z)‖
        ≤ ∑ j ∈ F_x, ‖iteratedFDeriv ℝ (m + 1) (fun w => pairGrad s R (x j) w - pairGrad s R (y (e_idx j)) w) (t • z)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ F_x, (C_far0 * (2 : ℝ) ^ p * η) * (R * chord (lift R 0) (x j)) ^ (-p) := Finset.sum_le_sum hterm_j
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => H_cut ≤ R * chord (lift R 0) (x j)),
            (C_far0 * (2 : ℝ) ^ p * η) * (R * chord (lift R 0) (x j)) ^ (-p) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_sh fun j _ _ =>
            mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg hR.le (chord_nonneg _ _)) _)
      _ = (C_far0 * (2 : ℝ) ^ p * η) * ∑ j ∈ Finset.univ.filter (fun j : Fin n => H_cut ≤ R * chord (lift R 0) (x j)),
            (R * chord (lift R 0) (x j)) ^ (-p) := by rw [← Finset.mul_sum]
      _ ≤ (C_far0 * (2 : ℝ) ^ p * η) * ((6 * (25 / c_sep) ^ 2 / (1 - (2 : ℝ) ^ (2 - p))) * H_cut ^ (2 - p)) :=
          mul_le_mul_of_nonneg_left hsh (by positivity)
      _ = M_far := by dsimp [M_far]; ring
  have hrem := norm_sub_taylorPoly_le m hM_nn hcd_seg hbd_seg
  have hpow_z : ‖z‖ ^ (m + 1) ≤ H ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg z) hz.le _
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  calc ‖f_far z - taylorPoly m f_far z‖
      ≤ M_far * ‖z‖ ^ (m + 1) / (m.factorial : ℝ) := hrem
    _ ≤ M_far * H ^ (m + 1) / (m.factorial : ℝ) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_z hM_nn) hfact_pos.le
    _ = (C_far0 * (2 : ℝ) ^ p * (6 * (25 / c_sep) ^ 2 / (1 - (2 : ℝ) ^ (2 - p))) *
          H_cut ^ (2 - p) * H ^ (m + 1) / (m.factorial : ℝ)) * η := by dsimp [M_far]; ring

private lemma tail_taylor_bound {s R H T l c_sep : ℝ} (_hs : -2 < s) (m : ℕ)
    (hm_ge : l ≤ s + (m : ℝ)) (hml : 0 < l)
    (hR : 0 < R) (hH : 4 ≤ H) (hc : 0 < c_sep)
    (hT_ge : max (max (4 * H + 1) (c_sep + 1)) 1 ≤ T) (hTR : T ≤ R / 10)
    {C_g : ℝ} (hCg : 0 ≤ C_g)
    (hg : ∀ {R' : ℝ}, 0 < R' → ∀ {y' : ℂ}, ‖y'‖ ≤ R' / 4 →
      ∀ {w : X}, sphere w → 0 < R' * chord (lift R' y') w →
      ∀ {z : ℂ}, ‖z - y'‖ ≤ (R' * chord (lift R' y') w) / 4 → ‖z - y'‖ ≤ R' / 4 →
      ContDiffAt ℝ (⊤ : ℕ∞) (pairGrad s R' w) z ∧
      ‖iteratedFDeriv ℝ (m + 1) (pairGrad s R' w) z‖ ≤
        C_g * (R' * chord (lift R' y') w) ^ (-s - ((m + 1 : ℕ) : ℝ) - 1))
    {n : ℕ} {x : Fin n → X} (hxs : ∀ j, sphere (x j))
    (hx_sep : ∀ i j, i ≠ j → c_sep ≤ R * chord (x i) (x j))
    (T_x : Finset (Fin n)) (hTx : ∀ j ∈ T_x, ¬(0 < x j 2) ∨ T < ‖proj R (x j)‖) :
    let f_t : ℂ → ℂ := fun w => ∑ j ∈ T_x, pairGrad s R (x j) w
    ContDiffAt ℝ (⊤ : ℕ∞) f_t 0 ∧
    ∀ z : ℂ, ‖z‖ < H →
      ‖f_t z - taylorPoly m f_t z‖ ≤
        (C_g * (6 * (25 / c_sep) ^ 2 / (1 - (2 : ℝ) ^ (2 - (s + (m : ℝ) + 2)))) *
          H ^ (m + 1) / (m.factorial : ℝ)) * T ^ (-l) := by
  intro f_t
  have hH_pos : 0 < H := by linarith
  have hT_4H : 4 * H + 1 ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT_ge)
  have hT_c : c_sep + 1 ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT_ge)
  have hT_1 : 1 ≤ T := (le_max_right _ _).trans hT_ge
  have hT_pos : 0 < T := by linarith
  have hch_ge : ∀ j ∈ T_x, T ≤ R * chord (lift R 0) (x j) := fun j hj =>
    R_chord_north_ge_of_tail hR hT_pos hTR (hxs j) (hTx j hj)
  have hcd_j : ∀ j ∈ T_x, ∀ w : ℂ, ‖w‖ ≤ H → ContDiffAt ℝ (⊤ : ℕ∞) (pairGrad s R (x j)) w := by
    intro j hj w hw
    have hch := hch_ge j hj
    exact (hg hR (y' := 0) (by simp; linarith) (hxs j) (by linarith) (z := w)
      (by simp; linarith) (by simp; linarith)).1
  refine ⟨ContDiffAt.sum fun j hj => hcd_j j hj 0 (by simp; linarith), fun z hz => ?_⟩
  have hcd_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1 : ℕ) f_t (t • z) := fun t ht => by
    have htz : ‖t • z‖ ≤ H := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hz.le
    exact (ContDiffAt.sum fun j hj => hcd_j j hj (t • z) htz).of_le
      (WithTop.coe_le_coe.mpr (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ ⊤))
  set p : ℝ := s + (m : ℝ) + 2
  have hp_gt2 : 2 < p := by dsimp [p]; linarith
  set M_t : ℝ := C_g * (6 * (25 / c_sep) ^ 2 / (1 - (2 : ℝ) ^ (2 - p))) * T ^ (-l)
  have hM_nn : 0 ≤ M_t := by
    have h1 : (2 : ℝ) ^ (2 - p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hden : 0 < 1 - (2 : ℝ) ^ (2 - p) := by linarith
    dsimp [M_t]; positivity
  have hbd_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (m + 1) f_t (t • z)‖ ≤ M_t := by
    intro t ht
    have htz : ‖t • z‖ ≤ H := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hz.le
    have hsum_it : iteratedFDeriv ℝ (m + 1) f_t (t • z) =
        ∑ j ∈ T_x, iteratedFDeriv ℝ (m + 1) (pairGrad s R (x j)) (t • z) :=
      iteratedFDeriv_finset_sum_r3 (m + 1) (fun j hj => (hcd_j j hj (t • z) htz).of_le
        (WithTop.coe_le_coe.mpr (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ ⊤)))
    rw [hsum_it]
    have hsub_sh : T_x ⊆ Finset.univ.filter (fun j : Fin n => T ≤ R * chord (lift R 0) (x j)) :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch_ge j hj⟩
    have hterm_j : ∀ j ∈ T_x,
        ‖iteratedFDeriv ℝ (m + 1) (pairGrad s R (x j)) (t • z)‖ ≤
          C_g * (R * chord (lift R 0) (x j)) ^ (-p) := by
      intro j hj
      have hch := hch_ge j hj
      have h1 := (hg hR (y' := 0) (by simp only [norm_zero]; linarith) (hxs j) (by linarith) (z := t • z)
        (by rw [sub_zero]; linarith) (by rw [sub_zero]; linarith)).2
      have hexp : -s - ((m + 1 : ℕ) : ℝ) - 1 = -p := by dsimp [p]; push_cast; ring
      rwa [hexp] at h1
    have hsh := dyadic_shell_sum hxs hR hc hp_gt2 (by linarith : c_sep ≤ T) hx_sep (lift R 0)
    have hpow_T : T ^ (2 - p) ≤ T ^ (-l) := by
      refine Real.rpow_le_rpow_of_exponent_le hT_1 ?_
      dsimp [p]; linarith
    have hCsh_nn : 0 ≤ 6 * (25 / c_sep) ^ 2 / (1 - (2 : ℝ) ^ (2 - p)) := by
      have h1 : (2 : ℝ) ^ (2 - p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hden : 0 < 1 - (2 : ℝ) ^ (2 - p) := by linarith
      positivity
    calc ‖∑ j ∈ T_x, iteratedFDeriv ℝ (m + 1) (pairGrad s R (x j)) (t • z)‖
        ≤ ∑ j ∈ T_x, ‖iteratedFDeriv ℝ (m + 1) (pairGrad s R (x j)) (t • z)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ T_x, C_g * (R * chord (lift R 0) (x j)) ^ (-p) := Finset.sum_le_sum hterm_j
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => T ≤ R * chord (lift R 0) (x j)),
            C_g * (R * chord (lift R 0) (x j)) ^ (-p) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_sh fun j _ _ =>
            mul_nonneg hCg (Real.rpow_nonneg (mul_nonneg hR.le (chord_nonneg _ _)) _)
      _ = C_g * ∑ j ∈ Finset.univ.filter (fun j : Fin n => T ≤ R * chord (lift R 0) (x j)),
            (R * chord (lift R 0) (x j)) ^ (-p) := by rw [← Finset.mul_sum]
      _ ≤ C_g * ((6 * (25 / c_sep) ^ 2 / (1 - (2 : ℝ) ^ (2 - p))) * T ^ (2 - p)) :=
          mul_le_mul_of_nonneg_left hsh hCg
      _ ≤ C_g * ((6 * (25 / c_sep) ^ 2 / (1 - (2 : ℝ) ^ (2 - p))) * T ^ (-l)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_T hCsh_nn) hCg
      _ = M_t := by dsimp [M_t]; ring
  have hrem := norm_sub_taylorPoly_le m hM_nn hcd_seg hbd_seg
  have hpow_z : ‖z‖ ^ (m + 1) ≤ H ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg z) hz.le _
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  calc ‖f_t z - taylorPoly m f_t z‖
      ≤ M_t * ‖z‖ ^ (m + 1) / (m.factorial : ℝ) := hrem
    _ ≤ M_t * H ^ (m + 1) / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_z hM_nn) hfact_pos.le
    _ = (C_g * (6 * (25 / c_sep) ^ 2 / (1 - (2 : ℝ) ^ (2 - p))) * H ^ (m + 1) / (m.factorial : ℝ)) * T ^ (-l) := by
        dsimp [M_t]; ring

/-! ### 3. Main Assembly (Paper C2 Theorem R3) -/

/-- Pointwise sample bound at a single annular point `x k` (extracted to keep heartbeat usage tiny). -/
private lemma r3_sample_point_bound {s b l c_sep H H_cut R r T η C_lip C_near0 C_near C_far C_tail C_R3 : ℝ}
    (m : ℕ) {n : ℕ} {x y : Fin n → X}
    (hx : opt s n x) (hy : opt s n y)
    (hR_pos : 0 < R) (hb : 0 < b) (hH_ge4 : 4 ≤ H) (hH5 : 5 * H ≤ H_cut) (hc : 0 < c_sep)
    (hrb : r ≤ b) (hH_lo : 2 * b + 4 ≤ H) (hT_Hcut : H_cut + 1 ≤ T) (hTR : T ≤ R / 10)
    (hη0 : 0 ≤ η) (hη_c : η ≤ c_sep / 16) (hη_1 : η ≤ 1)
    (hClip : 0 ≤ C_lip) (hCn0 : 0 ≤ C_near0)
    (hCnear_nn : 0 ≤ C_near) (hCfar_nn : 0 ≤ C_far) (hCtail_nn : 0 ≤ C_tail)
    (hCnear_eq : C_near = 6 * (12 * (2 * H_cut) / c_sep + 1) ^ 2 * C_near0)
    (hCR3_ge : C_lip + C_near + C_far + 2 * C_tail ≤ C_R3)
    (hnear0 : ∀ {R' : ℝ}, 10 * H_cut ≤ R' →
      ∀ {z u u' : ℂ}, ‖z‖ ≤ H_cut → ‖u‖ ≤ 4 * H_cut → ‖u'‖ ≤ 4 * H_cut →
      c_sep / 2 ≤ ‖z - u‖ → ‖u - u'‖ ≤ c_sep / 2 / 2 →
      ‖pairGrad s R' (lift R' u) z - pairGrad s R' (lift R' u') z‖ ≤ C_near0 * ‖u - u'‖)
    (hlip_y : ∀ k' : Fin n, 0 < y k' 2 → ‖proj R (y k')‖ ≤ R / 8 →
      ∀ z : ℂ, ‖z - proj R (y k')‖ ≤ c_sep / 8 → ‖gradC (scaledPot s R y k') z‖ ≤ C_lip * ‖z - proj R (y k')‖)
    (hx_sep : ∀ i j, i ≠ j → c_sep ≤ R * chord (x i) (x j))
    (hy_sep : ∀ i j, i ≠ j → c_sep ≤ R * chord (y i) (y j))
    (I_x I_y A_x A_y N_x0 F_x T_x T_y : Finset (Fin n))
    (hIx : I_x = Finset.univ.filter fun j => 0 < x j 2 ∧ ‖proj R (x j)‖ ≤ r)
    (hIy : I_y = Finset.univ.filter fun j => 0 < y j 2 ∧ ‖proj R (y j)‖ ≤ r)
    (hAx : A_x = Finset.univ.filter fun j => 0 < x j 2 ∧ r < ‖proj R (x j)‖ ∧ ‖proj R (x j)‖ ≤ T)
    (hAy : A_y = Finset.univ.filter fun j => 0 < y j 2 ∧ r < ‖proj R (y j)‖ ∧ ‖proj R (y j)‖ ≤ T)
    (hNx : N_x0 = A_x.filter fun j => ‖proj R (x j)‖ ≤ H_cut)
    (hFx : F_x = A_x.filter fun j => H_cut < ‖proj R (x j)‖)
    (hTx : T_x = Finset.univ.filter fun j => ¬(0 < x j 2) ∨ T < ‖proj R (x j)‖)
    (hTy : T_y = Finset.univ.filter fun j => ¬(0 < y j 2) ∨ T < ‖proj R (y j)‖)
    (e_idx : Fin n → Fin n)
    (he_idx_spec : ∀ j ∈ A_x, 0 < y (e_idx j) 2 ∧ r < ‖proj R (y (e_idx j))‖ ∧
      ‖proj R (y (e_idx j))‖ ≤ T ∧ ‖proj R (x j) - proj R (y (e_idx j))‖ ≤ η)
    (he_idx_bij : ∀ (g : Fin n → ℂ), ∑ j ∈ A_y, g j = ∑ j ∈ A_x, g (e_idx j))
    (π : Poly2D m)
    (hfar_bd : ∀ z : ℂ, ‖z‖ < H →
      ‖(∑ j ∈ F_x, (pairGrad s R (x j) z - pairGrad s R (y (e_idx j)) z)) -
        taylorPoly m (fun w => ∑ j ∈ F_x, (pairGrad s R (x j) w - pairGrad s R (y (e_idx j)) w)) z‖ ≤ C_far * η)
    (htx_bd : ∀ z : ℂ, ‖z‖ < H →
      ‖(∑ j ∈ T_x, pairGrad s R (x j) z) -
        taylorPoly m (fun w => ∑ j ∈ T_x, pairGrad s R (x j) w) z‖ ≤ C_tail * T ^ (-l))
    (hty_bd : ∀ z : ℂ, ‖z‖ < H →
      ‖(∑ j ∈ T_y, pairGrad s R (y j) z) -
        taylorPoly m (fun w => ∑ j ∈ T_y, pairGrad s R (y j) w) z‖ ≤ C_tail * T ^ (-l))
    (hπ_split : ∀ z : ℂ, polyEval π z =
      taylorPoly m (fun w => ∑ j ∈ F_x, (pairGrad s R (x j) w - pairGrad s R (y (e_idx j)) w)) z +
      (taylorPoly m (fun w => ∑ j ∈ T_x, pairGrad s R (x j) w) z -
        taylorPoly m (fun w => ∑ j ∈ T_y, pairGrad s R (y j) w) z))
    (k : Fin n) (hk2 : 0 < x k 2) (hk_lo : 2 * b + 2 < ‖proj R (x k)‖) (hk_hi : ‖proj R (x k)‖ < H) :
    ‖innerField s R (I_x.image fun j => proj R (x j)) (proj R (x k)) -
      innerField s R (I_y.image fun j => proj R (y j)) (proj R (x k)) + polyEval π (proj R (x k))‖ ≤
      C_R3 * (η + T ^ (-l)) := by
  classical
  let f_far : ℂ → ℂ := fun w => ∑ j ∈ F_x, (pairGrad s R (x j) w - pairGrad s R (y (e_idx j)) w)
  let f_tx : ℂ → ℂ := fun w => ∑ j ∈ T_x, pairGrad s R (x j) w
  let f_ty : ℂ → ℂ := fun w => ∑ j ∈ T_y, pairGrad s R (y j) w
  have h10Hcut : 10 * H_cut ≤ R := by linarith only [hT_Hcut, hTR]
  have hk_R4 : ‖proj R (x k)‖ ≤ R / 4 := by linarith only [hk_hi, hH5, h10Hcut, hH_ge4]
  have hk_R2 : ‖proj R (x k)‖ ≤ R / 2 := by linarith only [hk_R4, hR_pos]
  have hk_ltR : ‖proj R (x k)‖ < R := by linarith only [hk_R4, hR_pos]
  have hkA : k ∈ A_x := by
    rw [hAx, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hk2, by linarith only [hk_lo, hrb, hb],
      by linarith only [hk_hi, hH5, hT_Hcut, hH_ge4]⟩
  have hkN : k ∈ N_x0 := by
    rw [hNx, Finset.mem_filter]
    exact ⟨hkA, by linarith only [hk_hi, hH5, hH_ge4]⟩
  obtain ⟨hk'2, hk'_lo, hk'_hi, hk_dist⟩ := he_idx_spec k hkA
  set k' := e_idx k
  have hyk'_R8 : ‖proj R (y k')‖ ≤ R / 8 := by linarith only [hk'_hi, hTR, hR_pos]
  have hgx0 : gradC (scaledPot s R x k) (proj R (x k)) = 0 := by
    unfold gradC
    rw [fderiv_scaledPot_eq_zero hR_pos hx k hk2 hk_ltR, map_zero]
  have hgy_lip : ‖gradC (scaledPot s R y k') (proj R (x k))‖ ≤ C_lip * η := by
    have h1 := hlip_y k' hk'2 hyk'_R8 (proj R (x k))
      (hk_dist.trans (by linarith only [hη_c, hc]))
    exact h1.trans (mul_le_mul_of_nonneg_left hk_dist hClip)
  have hgx_sum : gradC (scaledPot s R x k) (proj R (x k)) =
      ∑ j ∈ Finset.univ.erase k, pairGrad s R (x j) (proj R (x k)) := by
    refine gradC_scaledPot_eq_sum hR_pos hx.1.1 k hk_R4 fun j hj hEq => ?_
    rw [lift_proj hR_pos (hx.1.1 k) hk2.le] at hEq
    exact (Finset.mem_erase.mp hj).1 (hx.1.2 hEq.symm)
  have hgy_sum : gradC (scaledPot s R y k') (proj R (x k)) =
      ∑ j ∈ Finset.univ.erase k', pairGrad s R (y j) (proj R (x k)) := by
    refine gradC_scaledPot_eq_sum hR_pos hy.1.1 k' hk_R4 fun j hj hEq => ?_
    have hne : j ≠ k' := (Finset.mem_erase.mp hj).1
    have hsep_jk := hy_sep k' j hne.symm
    have hch_kk' : R * chord (y k') (lift R (proj R (x k))) ≤ 2 * η := by
      have h1 := R_chord_le_two_proj_dist hR_pos (hy.1.1 k') (lift_sphere hR_pos hk_ltR.le) hk'2
        (lift_z2_pos hR_pos hk_ltR) (by linarith only [hyk'_R8, hR_pos])
        (by rw [proj_lift hR_pos]; exact hk_R2)
      rw [proj_lift hR_pos, norm_sub_rev] at h1
      linarith only [h1, hk_dist]
    rw [hEq] at hch_kk'
    linarith only [hsep_jk, hch_kk', hη_c, hc]
  have hpart_x : ∑ j ∈ Finset.univ.erase k, pairGrad s R (x j) (proj R (x k)) =
      innerField s R (I_x.image fun j => proj R (x j)) (proj R (x k)) +
      (∑ j ∈ N_x0.erase k, pairGrad s R (x j) (proj R (x k))) +
      (∑ j ∈ F_x, pairGrad s R (x j) (proj R (x k))) +
      f_tx (proj R (x k)) := by
    have hP_sum : ∑ j ∈ I_x, pairGrad s R (x j) (proj R (x k)) =
        innerField s R (I_x.image fun j => proj R (x j)) (proj R (x k)) := by
      unfold innerField
      rw [Finset.sum_image fun i hi j hj hEq => by
        rw [hIx] at hi hj
        exact proj_injOn_upper hx.1 hR_pos (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hj).2.1 hEq]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hIx] at hj
      rw [lift_proj hR_pos (hx.1.1 j) (Finset.mem_filter.mp hj).2.1.le]
    have hA_split : ∑ j ∈ A_x, pairGrad s R (x j) (proj R (x k)) =
        (∑ j ∈ N_x0, pairGrad s R (x j) (proj R (x k))) +
        (∑ j ∈ F_x, pairGrad s R (x j) (proj R (x k))) := by
      rw [hNx, hFx, show A_x.filter (fun j => H_cut < ‖proj R (x j)‖) =
          A_x.filter (fun j => ¬(‖proj R (x j)‖ ≤ H_cut)) by
        ext j; simp only [Finset.mem_filter, not_le]]
      exact (Finset.sum_filter_add_sum_filter_not A_x (fun j => ‖proj R (x j)‖ ≤ H_cut) _).symm
    have htot_x : ∑ j : Fin n, pairGrad s R (x j) (proj R (x k)) =
        (∑ j ∈ I_x, pairGrad s R (x j) (proj R (x k))) +
        (∑ j ∈ A_x, pairGrad s R (x j) (proj R (x k))) +
        f_tx (proj R (x k)) := by
      have h1 : Finset.univ = (I_x ∪ A_x) ∪ T_x := by
        ext j; rw [hIx, hAx, hTx]
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        by_cases h2 : 0 < x j 2
        · rcases le_or_gt ‖proj R (x j)‖ r with hr1 | hr2
          · exact Or.inl (Or.inl ⟨h2, hr1⟩)
          · rcases le_or_gt ‖proj R (x j)‖ T with hT1 | hT2
            · exact Or.inl (Or.inr ⟨h2, hr2, hT1⟩)
            · exact Or.inr (Or.inr hT2)
        · exact Or.inr (Or.inl h2)
      have hd1 : Disjoint I_x A_x := Finset.disjoint_left.mpr fun j h1 h2 => by
        rw [hIx, Finset.mem_filter] at h1; rw [hAx, Finset.mem_filter] at h2
        linarith only [h1.2.2, h2.2.2.1]
      have hd2 : Disjoint (I_x ∪ A_x) T_x := Finset.disjoint_left.mpr fun j h1 h2 => by
        rw [hTx, Finset.mem_filter] at h2
        rcases Finset.mem_union.mp h1 with hI | hA
        · rw [hIx, Finset.mem_filter] at hI
          rcases h2.2 with h2' | hT'
          · exact h2' hI.2.1
          · linarith only [hI.2.2, hrb, hb, hH_lo, hH5, hH_ge4, hT_Hcut, hT']
        · rw [hAx, Finset.mem_filter] at hA
          rcases h2.2 with h2' | hT'
          · exact h2' hA.2.1
          · linarith only [hA.2.2.2, hT']
      conv_lhs => rw [h1]
      rw [Finset.sum_union hd2, Finset.sum_union hd1]
    have hk_er1 := Finset.add_sum_erase Finset.univ (fun j => pairGrad s R (x j) (proj R (x k))) (Finset.mem_univ k)
    have hk_er2 := Finset.add_sum_erase N_x0 (fun j => pairGrad s R (x j) (proj R (x k))) hkN
    linear_combination hk_er1 + htot_x + hA_split - hk_er2 + hP_sum
  have hpart_y : ∑ j ∈ Finset.univ.erase k', pairGrad s R (y j) (proj R (x k)) =
      innerField s R (I_y.image fun j => proj R (y j)) (proj R (x k)) +
      (∑ j ∈ N_x0.erase k, pairGrad s R (y (e_idx j)) (proj R (x k))) +
      (∑ j ∈ F_x, pairGrad s R (y (e_idx j)) (proj R (x k))) +
      f_ty (proj R (x k)) := by
    have hQ_sum : ∑ j ∈ I_y, pairGrad s R (y j) (proj R (x k)) =
        innerField s R (I_y.image fun j => proj R (y j)) (proj R (x k)) := by
      unfold innerField
      rw [Finset.sum_image fun i hi j hj hEq => by
        rw [hIy] at hi hj
        exact proj_injOn_upper hy.1 hR_pos (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hj).2.1 hEq]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hIy] at hj
      rw [lift_proj hR_pos (hy.1.1 j) (Finset.mem_filter.mp hj).2.1.le]
    have hAy_split : ∑ j ∈ A_y, pairGrad s R (y j) (proj R (x k)) =
        (∑ j ∈ N_x0, pairGrad s R (y (e_idx j)) (proj R (x k))) +
        (∑ j ∈ F_x, pairGrad s R (y (e_idx j)) (proj R (x k))) := by
      rw [he_idx_bij (fun j => pairGrad s R (y j) (proj R (x k))), hNx, hFx,
        show A_x.filter (fun j => H_cut < ‖proj R (x j)‖) =
          A_x.filter (fun j => ¬(‖proj R (x j)‖ ≤ H_cut)) by
        ext j; simp only [Finset.mem_filter, not_le]]
      exact (Finset.sum_filter_add_sum_filter_not A_x (fun j => ‖proj R (x j)‖ ≤ H_cut) _).symm
    have htot_y : ∑ j : Fin n, pairGrad s R (y j) (proj R (x k)) =
        (∑ j ∈ I_y, pairGrad s R (y j) (proj R (x k))) +
        (∑ j ∈ A_y, pairGrad s R (y j) (proj R (x k))) +
        f_ty (proj R (x k)) := by
      have h1 : Finset.univ = (I_y ∪ A_y) ∪ T_y := by
        ext j; rw [hIy, hAy, hTy]
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        by_cases h2 : 0 < y j 2
        · rcases le_or_gt ‖proj R (y j)‖ r with hr1 | hr2
          · exact Or.inl (Or.inl ⟨h2, hr1⟩)
          · rcases le_or_gt ‖proj R (y j)‖ T with hT1 | hT2
            · exact Or.inl (Or.inr ⟨h2, hr2, hT1⟩)
            · exact Or.inr (Or.inr hT2)
        · exact Or.inr (Or.inl h2)
      have hd1 : Disjoint I_y A_y := Finset.disjoint_left.mpr fun j h1 h2 => by
        rw [hIy, Finset.mem_filter] at h1; rw [hAy, Finset.mem_filter] at h2
        linarith only [h1.2.2, h2.2.2.1]
      have hd2 : Disjoint (I_y ∪ A_y) T_y := Finset.disjoint_left.mpr fun j h1 h2 => by
        rw [hTy, Finset.mem_filter] at h2
        rcases Finset.mem_union.mp h1 with hI | hA
        · rw [hIy, Finset.mem_filter] at hI
          rcases h2.2 with h2' | hT'
          · exact h2' hI.2.1
          · linarith only [hI.2.2, hrb, hb, hH_lo, hH5, hH_ge4, hT_Hcut, hT']
        · rw [hAy, Finset.mem_filter] at hA
          rcases h2.2 with h2' | hT'
          · exact h2' hA.2.1
          · linarith only [hA.2.2.2, hT']
      conv_lhs => rw [h1]
      rw [Finset.sum_union hd2, Finset.sum_union hd1]
    have hk_er1 := Finset.add_sum_erase Finset.univ (fun j => pairGrad s R (y j) (proj R (x k))) (Finset.mem_univ k')
    have hk_er2 := Finset.add_sum_erase N_x0 (fun j => pairGrad s R (y (e_idx j)) (proj R (x k))) hkN
    linear_combination hk_er1 + htot_y + hAy_split - hk_er2 + hQ_sum
  have halg : innerField s R (I_x.image fun j => proj R (x j)) (proj R (x k)) -
      innerField s R (I_y.image fun j => proj R (y j)) (proj R (x k)) + polyEval π (proj R (x k)) =
      -gradC (scaledPot s R y k') (proj R (x k)) -
      (∑ j ∈ N_x0.erase k, (pairGrad s R (x j) (proj R (x k)) - pairGrad s R (y (e_idx j)) (proj R (x k)))) -
      (f_far (proj R (x k)) - taylorPoly m f_far (proj R (x k))) -
      (f_tx (proj R (x k)) - taylorPoly m f_tx (proj R (x k))) +
      (f_ty (proj R (x k)) - taylorPoly m f_ty (proj R (x k))) := by
    have hff : f_far (proj R (x k)) =
        (∑ j ∈ F_x, pairGrad s R (x j) (proj R (x k))) -
        (∑ j ∈ F_x, pairGrad s R (y (e_idx j)) (proj R (x k))) := Finset.sum_sub_distrib _ _
    have hnear_sub : ∑ j ∈ N_x0.erase k,
          (pairGrad s R (x j) (proj R (x k)) - pairGrad s R (y (e_idx j)) (proj R (x k))) =
        (∑ j ∈ N_x0.erase k, pairGrad s R (x j) (proj R (x k))) -
        (∑ j ∈ N_x0.erase k, pairGrad s R (y (e_idx j)) (proj R (x k))) := Finset.sum_sub_distrib _ _
    have hπk := hπ_split (proj R (x k))
    linear_combination hgx0 - hgx_sum - hpart_x + hgy_sum + hpart_y + hπk + hnear_sub + hff
  have hnear_bd : ‖∑ j ∈ N_x0.erase k,
      (pairGrad s R (x j) (proj R (x k)) - pairGrad s R (y (e_idx j)) (proj R (x k)))‖ ≤ C_near * η := by
    rw [hCnear_eq]
    exact near_diff_bound hR_pos hH_ge4 hH5 hc h10Hcut hη0
      (le_min (by linarith only [hη_c, hc]) hη_1) hCn0 hnear0 hx.1.1 hy.1.1 hx_sep (N_x0.erase k)
      k hk2 hk_hi e_idx fun j hj => by
        have hne := (Finset.mem_erase.mp hj).1
        have hjN := (Finset.mem_erase.mp hj).2
        rw [hNx, Finset.mem_filter] at hjN
        have hjA := hjN.1
        have hjH := hjN.2
        have hA := (Finset.mem_filter.mp (hAx ▸ hjA)).2
        obtain ⟨he1, _, _, hed⟩ := he_idx_spec j hjA
        exact ⟨hne, hA.1, hjH, he1, hed⟩
  have h1 := hfar_bd (proj R (x k)) hk_hi
  have h2 := htx_bd (proj R (x k)) hk_hi
  have h3 := hty_bd (proj R (x k)) hk_hi
  rw [halg]
  have htri : ‖-gradC (scaledPot s R y k') (proj R (x k)) -
      (∑ j ∈ N_x0.erase k, (pairGrad s R (x j) (proj R (x k)) - pairGrad s R (y (e_idx j)) (proj R (x k)))) -
      (f_far (proj R (x k)) - taylorPoly m f_far (proj R (x k))) -
      (f_tx (proj R (x k)) - taylorPoly m f_tx (proj R (x k))) +
      (f_ty (proj R (x k)) - taylorPoly m f_ty (proj R (x k)))‖ ≤
      ‖gradC (scaledPot s R y k') (proj R (x k))‖ +
      ‖∑ j ∈ N_x0.erase k, (pairGrad s R (x j) (proj R (x k)) - pairGrad s R (y (e_idx j)) (proj R (x k)))‖ +
      ‖f_far (proj R (x k)) - taylorPoly m f_far (proj R (x k))‖ +
      ‖f_tx (proj R (x k)) - taylorPoly m f_tx (proj R (x k))‖ +
      ‖f_ty (proj R (x k)) - taylorPoly m f_ty (proj R (x k))‖ := by
    have t1 := norm_add_le
      (-gradC (scaledPot s R y k') (proj R (x k)) -
        (∑ j ∈ N_x0.erase k, (pairGrad s R (x j) (proj R (x k)) - pairGrad s R (y (e_idx j)) (proj R (x k)))) -
        (f_far (proj R (x k)) - taylorPoly m f_far (proj R (x k))) -
        (f_tx (proj R (x k)) - taylorPoly m f_tx (proj R (x k))))
      (f_ty (proj R (x k)) - taylorPoly m f_ty (proj R (x k)))
    have t2 := norm_sub_le
      (-gradC (scaledPot s R y k') (proj R (x k)) -
        (∑ j ∈ N_x0.erase k, (pairGrad s R (x j) (proj R (x k)) - pairGrad s R (y (e_idx j)) (proj R (x k)))) -
        (f_far (proj R (x k)) - taylorPoly m f_far (proj R (x k))))
      (f_tx (proj R (x k)) - taylorPoly m f_tx (proj R (x k)))
    have t3 := norm_sub_le
      (-gradC (scaledPot s R y k') (proj R (x k)) -
        (∑ j ∈ N_x0.erase k, (pairGrad s R (x j) (proj R (x k)) - pairGrad s R (y (e_idx j)) (proj R (x k)))))
      (f_far (proj R (x k)) - taylorPoly m f_far (proj R (x k)))
    have t4 := norm_sub_le
      (-gradC (scaledPot s R y k') (proj R (x k)))
      (∑ j ∈ N_x0.erase k, (pairGrad s R (x j) (proj R (x k)) - pairGrad s R (y (e_idx j)) (proj R (x k))))
    rw [norm_neg] at t4
    linarith only [t1, t2, t3, t4]
  have hTpow_nn : 0 ≤ T ^ (-l) := Real.rpow_nonneg (by linarith only [hT_Hcut, hH5, hH_ge4]) _
  have hCsum : C_lip * η + C_near * η + C_far * η + C_tail * T ^ (-l) + C_tail * T ^ (-l) ≤
      C_R3 * (η + T ^ (-l)) := by
    have hA : (C_lip + C_near + C_far) * η ≤ C_R3 * η :=
      mul_le_mul_of_nonneg_right (by linarith only [hCR3_ge, hCtail_nn]) hη0
    have hB : (2 * C_tail) * T ^ (-l) ≤ C_R3 * T ^ (-l) :=
      mul_le_mul_of_nonneg_right (by linarith only [hCR3_ge, hClip, hCnear_nn, hCfar_nn]) hTpow_nn
    linarith only [hA, hB]
  linarith only [htri, hgy_lip, hnear_bd, h1, h2, h3, hCsum]

/-- Core annular reconstruction theorem parameterized by the uniform separation/covering oracle.
Uses ONLY standard axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem geo_annular_reconstruction_from_sep_cover
    {s a b l c_sep C_cov : ℝ} (hs : -2 < s) (ha : 0 < a) (hab : a < b) (hl : 0 < l)
    (hc : 0 < c_sep) (hC : 0 < C_cov)
    (hsep_cov : ∀ (n : ℕ), 2 ≤ n → ∀ x : Fin n → X, opt s n x →
      (∀ i j, i ≠ j → c_sep / Real.sqrt (n : ℝ) ≤ chord (x i) (x j)) ∧
      (∀ w, sphere w → ∃ i, chord w (x i) ≤ C_cov / Real.sqrt (n : ℝ))) :
    ∃ C T₀ η₀ : ℝ, 0 < C ∧ b ≤ T₀ ∧ 0 < η₀ ∧
      ∀ (n : ℕ) (x y : Fin n → X), opt s n x → opt s n y →
        let R := Real.sqrt (n : ℝ)
        ∀ r T η : ℝ, a ≤ r → r ≤ b → T₀ ≤ T → T ≤ R / 10 → 0 ≤ η → η ≤ η₀ →
          (∃ e : {i // 0 < x i 2 ∧ ‖proj R (x i)‖ ∈ Set.Ioc r T} ≃
                 {i // 0 < y i 2 ∧ ‖proj R (y i)‖ ∈ Set.Ioc r T},
            ∀ i, ‖proj R (x i.val) - proj R (y (e i).val)‖ ≤ η) →
          (∃ e : {i // 0 < x i 2 ∧ ‖proj R (x i)‖ ∈ Set.Iic r} ≃
                 {i // 0 < y i 2 ∧ ‖proj R (y i)‖ ∈ Set.Iic r},
            ∀ i, ‖proj R (x i.val) - proj R (y (e i).val)‖ ≤ C * (η + T ^ (-l))) := by
  classical
  have hb : 0 < b := lt_trans ha hab
  obtain ⟨C_lip, R₀_sec, hClip, hR0_sec, hlip⟩ := grad_scaledPot_lip_at_min hs hc hC
  set m : ℕ := Nat.ceil (max (l - s) 0) + 2
  have hm_ge : l ≤ s + (m : ℝ) := by
    have h1 : l - s ≤ max (l - s) 0 := le_max_left _ _
    have h2 : max (l - s) 0 ≤ (Nat.ceil (max (l - s) 0) : ℝ) := Nat.le_ceil _
    have h3 : (m : ℝ) = (Nat.ceil (max (l - s) 0) : ℝ) + 2 := by dsimp [m]; push_cast; ring
    linarith
  obtain ⟨H, c_R2, hH_lo, hc_R2, hR2⟩ := uniqueness_R2 hs hb (by positivity : 0 < c_sep / 2) hC m
  have hH_ge4 : 4 ≤ H := by linarith
  set H_cut : ℝ := max (5 * H) (c_sep + 1)
  have hHcut_pos : 0 < H_cut := by
    have : 5 * H ≤ H_cut := le_max_left _ _
    linarith
  obtain ⟨C_near0, hCn0, hnear0⟩ := norm_pairGrad_sub_near_le s hHcut_pos (by positivity : 0 < c_sep / 2)
  obtain ⟨C_far0, hCf0, hfar0⟩ := norm_pairGrad_sub_matched_iteratedFDeriv_le s (m + 1)
  obtain ⟨C_g, hCg, hg⟩ := norm_iteratedFDeriv_pairGrad_le s (m + 1)
  set C_near : ℝ := 6 * (12 * (2 * H_cut) / c_sep + 1) ^ 2 * C_near0
  set C_far : ℝ := C_far0 * (2 : ℝ) ^ (s + (m : ℝ) + 3) *
    (6 * (25 / c_sep) ^ 2 / (1 - (2 : ℝ) ^ (2 - (s + (m : ℝ) + 3)))) *
    H_cut ^ (2 - (s + (m : ℝ) + 3)) * H ^ (m + 1) / (m.factorial : ℝ)
  set C_tail : ℝ := C_g * (6 * (25 / c_sep) ^ 2 / (1 - (2 : ℝ) ^ (2 - (s + (m : ℝ) + 2)))) *
    H ^ (m + 1) / (m.factorial : ℝ)
  have hCnear_nn : 0 ≤ C_near := by dsimp [C_near]; positivity
  have hCfar_nn : 0 ≤ C_far := by
    have hp : 2 < s + (m : ℝ) + 3 := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
    have h1 : (2 : ℝ) ^ (2 - (s + (m : ℝ) + 3)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hden : 0 < 1 - (2 : ℝ) ^ (2 - (s + (m : ℝ) + 3)) := by linarith
    dsimp [C_far]; positivity
  have hCtail_nn : 0 ≤ C_tail := by
    have hp : 2 < s + (m : ℝ) + 2 := by linarith
    have h1 : (2 : ℝ) ^ (2 - (s + (m : ℝ) + 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hden : 0 < 1 - (2 : ℝ) ^ (2 - (s + (m : ℝ) + 2)) := by linarith
    dsimp [C_tail]; positivity
  set C_R3 : ℝ := C_lip + C_near + C_far + 2 * C_tail + 1
  have hCR3_pos : 0 < C_R3 := by dsimp [C_R3]; linarith
  set C_final : ℝ := C_R3 / c_R2
  have hCfin_pos : 0 < C_final := div_pos hCR3_pos hc_R2
  set T_small : ℝ := (4 * C_final) ^ (l⁻¹)
  set T₀ : ℝ := max (max (max b (H_cut + 1)) (max (R₀_sec / 10 + 1) (C_cov + 2))) (max T_small 2)
  set η₀ : ℝ := min (min (c_sep / 16) 1) (1 / (4 * C_final))
  have hT0_b : b ≤ T₀ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hη0_pos : 0 < η₀ := by positivity
  refine ⟨C_final, T₀, η₀, hCfin_pos, hT0_b, hη0_pos, ?_⟩
  intro n x y hx hy R r T η har hrb hT0T hTR hη0 hη_le ⟨e, he⟩
  have hT_Hcut : H_cut + 1 ≤ T :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hT0T
  have hT_R0sec : R₀_sec / 10 + 1 ≤ T :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hT0T
  have hT_Ccov : C_cov + 2 ≤ T :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hT0T
  have hT_small : T_small ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT0T
  have hT_2 : 2 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT0T
  have hR_ge_10T : 10 * T ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hn2 : 2 ≤ n := by
    have hR20 : 20 ≤ R := by linarith
    have hnsq : (20 : ℝ) ^ 2 ≤ (n : ℝ) := by
      have h1 := Real.sq_sqrt (Nat.cast_nonneg n)
      have h2 : (20 : ℝ) ^ 2 ≤ R ^ 2 := by nlinarith
      dsimp [R] at h2; linarith
    have hnat : (2 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hnat
  obtain ⟨hx_sep0, hx_cov0⟩ := hsep_cov n hn2 x hx
  obtain ⟨hy_sep0, hy_cov0⟩ := hsep_cov n hn2 y hy
  have hx_sep : ∀ i j, i ≠ j → c_sep ≤ R * chord (x i) (x j) := fun i j hij => by
    have h1 := hx_sep0 i j hij
    have h2 := (div_le_iff₀ hR_pos).mp h1
    linarith
  have hy_sep : ∀ i j, i ≠ j → c_sep ≤ R * chord (y i) (y j) := fun i j hij => by
    have h1 := hy_sep0 i j hij
    have h2 := (div_le_iff₀ hR_pos).mp h1
    linarith
  have hx_cov : ∀ w, sphere w → ∃ i, R * chord w (x i) ≤ C_cov := fun w hw => by
    obtain ⟨i, hi⟩ := hx_cov0 w hw
    exact ⟨i, by linarith [(le_div_iff₀ hR_pos).mp hi]⟩
  have hy_cov : ∀ w, sphere w → ∃ i, R * chord w (y i) ≤ C_cov := fun w hw => by
    obtain ⟨i, hi⟩ := hy_cov0 w hw
    exact ⟨i, by linarith [(le_div_iff₀ hR_pos).mp hi]⟩
  -- Define inner disk Finsets `I_x`, `I_y` and their projected images `P`, `Q`.
  let I_x : Finset (Fin n) := Finset.univ.filter fun j => 0 < x j 2 ∧ ‖proj R (x j)‖ ≤ r
  let I_y : Finset (Fin n) := Finset.univ.filter fun j => 0 < y j 2 ∧ ‖proj R (y j)‖ ≤ r
  let P : Finset ℂ := I_x.image (fun j => proj R (x j))
  let Q : Finset ℂ := I_y.image (fun j => proj R (y j))
  -- Define annulus `A_x`, `A_y`, its near/far split `N_x0` / `F_x`, and tail `T_x`, `T_y`.
  let A_x : Finset (Fin n) := Finset.univ.filter fun j => 0 < x j 2 ∧ r < ‖proj R (x j)‖ ∧ ‖proj R (x j)‖ ≤ T
  let A_y : Finset (Fin n) := Finset.univ.filter fun j => 0 < y j 2 ∧ r < ‖proj R (y j)‖ ∧ ‖proj R (y j)‖ ≤ T
  let N_x0 : Finset (Fin n) := A_x.filter fun j => ‖proj R (x j)‖ ≤ H_cut
  let F_x : Finset (Fin n) := A_x.filter fun j => H_cut < ‖proj R (x j)‖
  let T_x : Finset (Fin n) := Finset.univ.filter fun j => ¬(0 < x j 2) ∨ T < ‖proj R (x j)‖
  let T_y : Finset (Fin n) := Finset.univ.filter fun j => ¬(0 < y j 2) ∨ T < ‖proj R (y j)‖
  -- Extend `e` to a total map `e_idx : Fin n → Fin n` on `Fin n` agreeing with `e` on `A_x`.
  let e_idx : Fin n → Fin n := fun j =>
    if hj : 0 < x j 2 ∧ ‖proj R (x j)‖ ∈ Set.Ioc r T then (e ⟨j, hj⟩).val else j
  have he_idx_spec : ∀ j ∈ A_x, 0 < y (e_idx j) 2 ∧ r < ‖proj R (y (e_idx j))‖ ∧
      ‖proj R (y (e_idx j))‖ ≤ T ∧ ‖proj R (x j) - proj R (y (e_idx j))‖ ≤ η := by
    intro j hj
    have hj' : 0 < x j 2 ∧ ‖proj R (x j)‖ ∈ Set.Ioc r T := by
      have h := (Finset.mem_filter.mp hj).2
      exact ⟨h.1, h.2.1, h.2.2⟩
    dsimp only [e_idx]
    split_ifs
    have hp := (e ⟨j, hj'⟩).property
    exact ⟨hp.1, hp.2.1, hp.2.2, he ⟨j, hj'⟩⟩
  have he_idx_bij : ∀ (g : Fin n → ℂ), ∑ j ∈ A_y, g j = ∑ j ∈ A_x, g (e_idx j) := by
    intro g
    refine (Finset.sum_bij (fun j (hj : j ∈ A_x) => e_idx j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      obtain ⟨h1, h2, h3, _⟩ := he_idx_spec j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1' : 0 < x j₁ 2 ∧ ‖proj R (x j₁)‖ ∈ Set.Ioc r T := by
        have h := (Finset.mem_filter.mp hj₁).2; exact ⟨h.1, h.2.1, h.2.2⟩
      have h2' : 0 < x j₂ 2 ∧ ‖proj R (x j₂)‖ ∈ Set.Ioc r T := by
        have h := (Finset.mem_filter.mp hj₂).2; exact ⟨h.1, h.2.1, h.2.2⟩
      have hEq' : (e ⟨j₁, h1'⟩).val = (e ⟨j₂, h2'⟩).val := by
        dsimp only [e_idx] at hEq
        split_ifs at hEq
        exact hEq
      exact congrArg Subtype.val (e.injective (Subtype.ext hEq'))
    · intro j hj
      have hj' : 0 < y j 2 ∧ ‖proj R (y j)‖ ∈ Set.Ioc r T := by
        have h := (Finset.mem_filter.mp hj).2; exact ⟨h.1, h.2.1, h.2.2⟩
      set i := e.symm ⟨j, hj'⟩
      refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property.1, i.property.2.1, i.property.2.2⟩, ?_⟩
      dsimp only [e_idx]
      have hip : 0 < x i.val 2 ∧ ‖proj R (x i.val)‖ ∈ Set.Ioc r T := i.property
      split_ifs
      exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hj'⟩)
    · intro _ _; rfl
  -- Smooth far + tail function (INDEPENDENT of sample `k`!) and its degree-`m` Taylor polynomial `π`!
  let f_far : ℂ → ℂ := fun w => ∑ j ∈ F_x, (pairGrad s R (x j) w - pairGrad s R (y (e_idx j)) w)
  let f_tx : ℂ → ℂ := fun w => ∑ j ∈ T_x, pairGrad s R (x j) w
  let f_ty : ℂ → ℂ := fun w => ∑ j ∈ T_y, pairGrad s R (y j) w
  let f_smooth : ℂ → ℂ := fun w => f_far w + (f_tx w - f_ty w)
  obtain ⟨hfar_cd0, hfar_bd⟩ := far_matched_taylor_bound hs m (by dsimp [m]; omega) hR_pos hH_ge4 le_rfl hc
    (by linarith) hη0 (hη_le.trans ((min_le_left _ _).trans (min_le_right _ _))) hCf0.le hfar0
    hx.1.1 hy.1.1 hx_sep F_x e_idx fun j hj => by
      have hjA := (Finset.mem_filter.mp hj).1
      have hjgt := (Finset.mem_filter.mp hj).2
      have hA := (Finset.mem_filter.mp hjA).2
      obtain ⟨he1, _, he3, hed⟩ := he_idx_spec j hjA
      exact ⟨hA.1, hjgt, hA.2.2.trans hTR, he1, he3.trans hTR, hed⟩
  obtain ⟨htx_cd0, htx_bd⟩ := tail_taylor_bound hs m hm_ge hl hR_pos hH_ge4 hc
    (by
      have h1 : 4 * H + 1 ≤ H_cut + 1 := by have : 5 * H ≤ H_cut := le_max_left _ _; linarith
      have h2 : c_sep + 1 ≤ H_cut := le_max_right _ _
      exact max_le (max_le (by linarith) (by linarith)) (by linarith))
    hTR hCg.le hg hx.1.1 hx_sep T_x fun j hj => (Finset.mem_filter.mp hj).2
  obtain ⟨hty_cd0, hty_bd⟩ := tail_taylor_bound hs m hm_ge hl hR_pos hH_ge4 hc
    (by
      have h1 : 4 * H + 1 ≤ H_cut + 1 := by have : 5 * H ≤ H_cut := le_max_left _ _; linarith
      have h2 : c_sep + 1 ≤ H_cut := le_max_right _ _
      exact max_le (max_le (by linarith) (by linarith)) (by linarith))
    hTR hCg.le hg hy.1.1 hy_sep T_y fun j hj => (Finset.mem_filter.mp hj).2
  obtain ⟨π, hπ_eq⟩ := taylorPoly_is_poly2D m f_smooth
  have hπ_split : ∀ z : ℂ, polyEval π z =
      taylorPoly m f_far z + (taylorPoly m f_tx z - taylorPoly m f_ty z) := fun z => by
    rw [← hπ_eq z]
    have hcd1 : ContDiffAt ℝ (m : ℕ) f_far 0 := hfar_cd0.of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))
    have hcd2 : ContDiffAt ℝ (m : ℕ) f_tx 0 := htx_cd0.of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))
    have hcd3 : ContDiffAt ℝ (m : ℕ) f_ty 0 := hty_cd0.of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))
    change taylorPoly m (fun w => f_far w + (f_tx w - f_ty w)) z = _
    rw [taylorPoly_add m hcd1 (hcd2.sub hcd3) z, taylorPoly_sub m hcd2 hcd3 z]
  -- Pointwise sample bound on `Y` via `r3_sample_point_bound`!
  let Y : Set ℂ := {z : ℂ | ∃ k : Fin n, 0 < x k 2 ∧ 2 * b + 2 < ‖proj R (x k)‖ ∧
    ‖proj R (x k)‖ < H ∧ z = proj R (x k)}
  have hsample : ∀ z ∈ Y, ‖innerField s R P z - innerField s R Q z + polyEval π z‖ ≤
      C_R3 * (η + T ^ (-l)) := by
    rintro z ⟨k, hk2, hk_lo, hk_hi, rfl⟩
    exact r3_sample_point_bound m hx hy hR_pos hb hH_ge4 (le_max_left _ _) hc hrb
      (by linarith only [hH_lo, hC]) hT_Hcut hTR hη0
      (hη_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hη_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
      hClip.le hCn0.le hCnear_nn hCfar_nn hCtail_nn rfl (by dsimp [C_R3]; linarith only [hCnear_nn, hCfar_nn, hCtail_nn])
      hnear0 (fun k' hk'2 hk'8 z' hz' => hlip hn2 hy (by linarith only [hT_R0sec, hR_ge_10T]) hy_sep hy_cov k' hk'2 hk'8 z' hz')
      hx_sep hy_sep I_x I_y A_x A_y N_x0 F_x T_x T_y rfl rfl rfl rfl rfl rfl rfl rfl
      e_idx he_idx_spec he_idx_bij π hfar_bd htx_bd hty_bd hπ_split k hk2 hk_lo hk_hi
  -- Apply Theorem R2 (`uniqueness_R2`)!
  have hPb : ∀ u ∈ P, ‖u‖ ≤ b := by
    intro u hu; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp hj).2.2.trans hrb
  have hQb : ∀ u ∈ Q, ‖u‖ ≤ b := by
    intro u hu; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp hj).2.2.trans hrb
  have hPsep : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → c_sep / 2 ≤ ‖u - v‖ := by
    intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    have hij : i ≠ j := fun h => huv (by rw [h])
    have hi2 := (Finset.mem_filter.mp hi).2.1
    have hj2 := (Finset.mem_filter.mp hj).2.1
    have h1 := R_chord_le_two_proj_dist hR_pos (hx.1.1 i) (hx.1.1 j) hi2 hj2
      (by linarith [(Finset.mem_filter.mp hi).2.2]) (by linarith [(Finset.mem_filter.mp hj).2.2])
    linarith [hx_sep i j hij]
  have hQsep : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → c_sep / 2 ≤ ‖u - v‖ := by
    intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    have hij : i ≠ j := fun h => huv (by rw [h])
    have hi2 := (Finset.mem_filter.mp hi).2.1
    have hj2 := (Finset.mem_filter.mp hj).2.1
    have h1 := R_chord_le_two_proj_dist hR_pos (hy.1.1 i) (hy.1.1 j) hi2 hj2
      (by linarith [(Finset.mem_filter.mp hi).2.2]) (by linarith [(Finset.mem_filter.mp hj).2.2])
    linarith [hy_sep i j hij]
  have hYcov : ∀ z : ℂ, 2 * b + 2 + C_cov < ‖z‖ → ‖z‖ < H - C_cov → ∃ y ∈ Y, ‖y - z‖ ≤ C_cov :=
    upper_covering_Y hR_pos hC (by have : 5 * H ≤ H_cut := le_max_left _ _; linarith) (by linarith) hx_cov
  have hR2_app := hR2 R (by have : 5 * H ≤ H_cut := le_max_left _ _; linarith) P Q hPb hPsep hQb hQsep Y hYcov π
  have hsup_le : sSup {val : ℝ | val = 0 ∨ ∃ y ∈ Y, 2 * b + 2 < ‖y‖ ∧ ‖y‖ < H ∧
      val = ‖innerField s R P y - innerField s R Q y + polyEval π y‖} ≤ C_R3 * (η + T ^ (-l)) := by
    refine csSup_le ⟨0, Or.inl rfl⟩ fun val hval => ?_
    rcases hval with rfl | ⟨z, hzY, _, _, rfl⟩
    · have : 0 ≤ T ^ (-l) := Real.rpow_nonneg (by linarith) _
      positivity
    · exact hsample z hzY
  have hmd_le : matchDist P Q ≤ C_final * (η + T ^ (-l)) := by
    have h1 : c_R2 * matchDist P Q ≤ C_R3 * (η + T ^ (-l)) := by
      have := hR2_app.trans hsup_le
      nlinarith [polyNorm_nonneg π]
    dsimp [C_final]
    have := (le_div_iff₀ hc_R2).mpr (by linarith : matchDist P Q * c_R2 ≤ C_R3 * (η + T ^ (-l)))
    calc matchDist P Q ≤ C_R3 * (η + T ^ (-l)) / c_R2 := this
      _ = C_R3 / c_R2 * (η + T ^ (-l)) := by ring
  have hmd_lt1 : matchDist P Q < 1 := by
    have h1 : C_final * η ≤ 1 / 4 := by
      have hη_b : η ≤ 1 / (4 * C_final) := hη_le.trans (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_left hη_b hCfin_pos.le
      calc C_final * η ≤ C_final * (1 / (4 * C_final)) := hmul
        _ = 1 / 4 := by field_simp [hCfin_pos.ne']
    have h2 : C_final * T ^ (-l) ≤ 1 / 4 := by
      have hT_pow : T ^ (-l) ≤ T_small ^ (-l) :=
        Real.rpow_le_rpow_of_nonpos (by dsimp [T_small]; positivity) hT_small (by linarith)
      have hT_eq : T_small ^ (-l) = (4 * C_final)⁻¹ := by
        dsimp [T_small]
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 * C_final),
          show l⁻¹ * -l = -1 by field_simp [hl.ne'], Real.rpow_neg_one]
      rw [hT_eq] at hT_pow
      calc C_final * T ^ (-l) ≤ C_final * (4 * C_final)⁻¹ := mul_le_mul_of_nonneg_left hT_pow hCfin_pos.le
        _ = 1 / 4 := by field_simp [hCfin_pos.ne']
    linarith
  obtain ⟨_, e_PQ, he_PQ⟩ := exists_equiv_of_matchDist_lt_one hmd_lt1
  -- Lift `e_PQ : {u // u ∈ P} ≃ {v // v ∈ Q}` back to `{i // 0 < x i 2 ∧ ‖proj R (x i)‖ ∈ Set.Iic r}`!
  let e_xP : {i // 0 < x i 2 ∧ ‖proj R (x i)‖ ∈ Set.Iic r} ≃ {u // u ∈ P} :=
    Equiv.ofBijective
      (fun i => ⟨proj R (x i.val), Finset.mem_image.mpr
        ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property.1, i.property.2⟩, rfl⟩⟩)
      ⟨fun i₁ i₂ hEq => Subtype.ext (proj_injOn_upper hx.1 hR_pos i₁.property.1 i₂.property.1 (congrArg Subtype.val hEq)),
       fun ⟨u, hu⟩ => by
         obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
         have hfi := (Finset.mem_filter.mp hi).2
         exact ⟨⟨i, hfi.1, hfi.2⟩, rfl⟩⟩
  let e_yQ : {j // 0 < y j 2 ∧ ‖proj R (y j)‖ ∈ Set.Iic r} ≃ {v // v ∈ Q} :=
    Equiv.ofBijective
      (fun j => ⟨proj R (y j.val), Finset.mem_image.mpr
        ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property.1, j.property.2⟩, rfl⟩⟩)
      ⟨fun j₁ j₂ hEq => Subtype.ext (proj_injOn_upper hy.1 hR_pos j₁.property.1 j₂.property.1 (congrArg Subtype.val hEq)),
       fun ⟨v, hv⟩ => by
         obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
         have hfj := (Finset.mem_filter.mp hj).2
         exact ⟨⟨j, hfj.1, hfj.2⟩, rfl⟩⟩
  let e_in : {i // 0 < x i 2 ∧ ‖proj R (x i)‖ ∈ Set.Iic r} ≃
      {j // 0 < y j 2 ∧ ‖proj R (y j)‖ ∈ Set.Iic r} :=
    (e_xP.trans e_PQ).trans e_yQ.symm
  refine ⟨e_in, fun i => ?_⟩
  have h1 := he_PQ (e_xP i)
  have h2 : (e_PQ (e_xP i)).val = proj R (y (e_in i).val) := by
    have hinv : e_yQ (e_in i) = e_PQ (e_xP i) := Equiv.apply_symm_apply e_yQ (e_PQ (e_xP i))
    exact (congrArg Subtype.val hinv).symm
  change ‖(e_xP i).val - proj R (y (e_in i).val)‖ ≤ _
  rw [← h2]
  exact h1.trans hmd_le

/-- Complete Paper C2 Theorem R3 using `sep_cover_all_s`. -/
theorem geo_annular_reconstruction_main :
    ∀ s a b l : ℝ, -2 < s → 0 < a → a < b → 0 < l →
      ∃ C T₀ η₀ : ℝ, 0 < C ∧ b ≤ T₀ ∧ 0 < η₀ ∧
        ∀ (n : ℕ) (x y : Fin n → X), opt s n x → opt s n y →
          let R := Real.sqrt (n : ℝ)
          let p := fun z : X => (R : ℂ) * ((z 0 : ℂ) + Complex.I * (z 1 : ℂ))
          let pair := fun (D : Set ℝ) (u : ℝ) =>
            ∃ e : {i // 0 < x i 2 ∧ ‖p (x i)‖ ∈ D} ≃ {i // 0 < y i 2 ∧ ‖p (y i)‖ ∈ D},
              ∀ i, ‖p (x i.val) - p (y (e i).val)‖ ≤ u
          ∀ r T η : ℝ, a ≤ r → r ≤ b → T₀ ≤ T → T ≤ R / 10 → 0 ≤ η → η ≤ η₀ →
            pair (Set.Ioc r T) η → pair (Set.Iic r) (C * (η + T ^ (-l))) := by
  intro s a b l hs ha hab hl
  obtain ⟨c_sep, C_cov, hc, hC, hsep_cov⟩ := sep_cover_all_s hs
  obtain ⟨C, T₀, η₀, hCpos, hT0, hη0, hmain⟩ :=
    geo_annular_reconstruction_from_sep_cover hs ha hab hl hc hC hsep_cov
  refine ⟨C, T₀, η₀, hCpos, hT0, hη0, fun n x y hx hy => ?_⟩
  dsimp only
  intro r T η har hrb hT0T hTR hη0 hη_le hpair
  simp only [← proj_eq_formula] at hpair ⊢
  exact hmain n x y hx hy r T η har hrb hT0T hTR hη0 hη_le hpair

end GeoAnnular
end
