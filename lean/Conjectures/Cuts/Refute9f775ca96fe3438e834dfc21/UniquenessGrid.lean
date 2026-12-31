import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.GridCycle
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.UniquenessGridBase

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff Classical

private lemma line_sum_le_Icc {f : ℝ → ℝ} {p : ℤ → ℝ} {c : ℤ → ℤ} {n : ℕ}
    (hf_nn : ∀ x : ℝ, 0 ≤ f x)
    (hf_int : ∀ a b : ℝ, IntegrableOn f (Ioo a b) volume)
    (hf_zero : ∀ x : ℝ, x ∉ Icc (-2 : ℝ) 2 → f x = 0)
    (hp_le : ∀ a b : ℤ, 0 ≤ a → a ≤ b → b < (n : ℤ) → p a ≤ p b) :
    ∑ i ∈ Finset.Ico (0 : ℤ) ((n : ℤ) - 1), (if c i ≠ 0 then ∫ x in Ioo (p i) (p (i + 1)), f x else 0) ≤
    ∫ x in Icc (-2 : ℝ) 2, f x := by
  have hsum_eq : ∑ i ∈ Finset.Ico (0 : ℤ) ((n : ℤ) - 1), (if c i ≠ 0 then ∫ x in Ioo (p i) (p (i + 1)), f x else 0) =
      ∑ i ∈ (Finset.Ico (0 : ℤ) ((n : ℤ) - 1)).filter (fun i => c i ≠ 0), ∫ x in Ioo (p i) (p (i + 1)), f x :=
    (Finset.sum_filter _ _).symm
  rw [hsum_eq]
  have hdisj : Set.Pairwise (↑((Finset.Ico (0 : ℤ) ((n : ℤ) - 1)).filter (fun i => c i ≠ 0)) : Set ℤ) fun i1 i2 =>
      Disjoint (Ioo (p i1) (p (i1 + 1))) (Ioo (p i2) (p (i2 + 1))) := by
    intro i1 h1 i2 h2 hne
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at h1 h2
    refine Set.disjoint_left.2 fun x hx1 hx2 => hne ?_
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [hp_le (i1 + 1) i2 (by omega) (by omega) (by omega), hx1.2, hx2.1]
    · linarith [hp_le (i2 + 1) i1 (by omega) (by omega) (by omega), hx2.2, hx1.1]
  have hbi : ∑ i ∈ (Finset.Ico (0 : ℤ) ((n : ℤ) - 1)).filter (fun i => c i ≠ 0), ∫ x in Ioo (p i) (p (i + 1)), f x =
      ∫ x in ⋃ i ∈ (Finset.Ico (0 : ℤ) ((n : ℤ) - 1)).filter (fun i => c i ≠ 0), Ioo (p i) (p (i + 1)), f x :=
    (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioo) hdisj (fun i _ => hf_int _ _)).symm
  rw [hbi]
  set U := ⋃ i ∈ (Finset.Ico (0 : ℤ) ((n : ℤ) - 1)).filter (fun i => c i ≠ 0), Ioo (p i) (p (i + 1))
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioo
  have hIcc_int : IntegrableOn f (Icc (-2 : ℝ) 2) volume :=
    (hf_int (-2) 2).congr_set_ae Ioo_ae_eq_Icc.symm
  have heq : ∫ x in U, f x = ∫ x in U ∩ Icc (-2 : ℝ) 2, f x := by
    rw [← integral_indicator hUm, ← integral_indicator (hUm.inter measurableSet_Icc)]
    congr 1; funext x
    by_cases hx : x ∈ Icc (-2 : ℝ) 2
    · by_cases hu : x ∈ U <;> simp [hu, hx]
    · simp [hx, hf_zero x hx]
  rw [heq]
  exact setIntegral_mono_set hIcc_int (Eventually.of_forall hf_nn) (Eventually.of_forall fun _ hx => hx.2)

private lemma edge_ftc_h {φ : ℂ → ℝ} {a b y : ℝ} (hlt : a < b)
    (hφ : ContDiffOn ℝ 2 φ unitDisk) (hφ_c : ContinuousOn φ (closure unitDisk))
    (hdxφ_c : ContinuousOn (dx φ) (closure unitDisk))
    (hms : ∀ x ∈ Icc a b, (x : ℂ) + (y : ℂ) * Complex.I ∈ closure unitDisk)
    (hmo : ∀ x ∈ Ioo a b, (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk) :
    ∫ x in Ioo a b, (if ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1 then dx φ ((x : ℂ) + (y : ℂ) * Complex.I) else 0) =
    φ ((b : ℂ) + (y : ℂ) * Complex.I) - φ ((a : ℂ) + (y : ℂ) * Complex.I) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le]
  have hci : IntervalIntegrable (fun x : ℝ => dx φ ((x : ℂ) + (y : ℂ) * Complex.I)) volume a b :=
    (hdxφ_c.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hms).intervalIntegrable_of_Icc hlt.le
  have hce : ∫ x in a..b, (if ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1 then dx φ ((x : ℂ) + (y : ℂ) * Complex.I) else 0) =
      ∫ x in a..b, dx φ ((x : ℂ) + (y : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun x hx' => by
      rw [uIcc_of_le hlt.le] at hx'
      exact ite_eq_left (by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hms x hx')
  rw [hce, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
    (f := fun x : ℝ => φ ((x : ℂ) + (y : ℂ) * Complex.I))
    (hφ_c.comp (f := fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) (Complex.continuous_ofReal.add continuous_const).continuousOn hms)
    (fun x hx' => by
      have hd := (hφ.contDiffAt (unitDisk_isOpen.mem_nhds (hmo x hx'))).differentiableAt (by norm_num)
      have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) + (y : ℂ) * Complex.I) 1 x := by
        simpa using (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * Complex.I)
      simpa [Function.comp_def, ← dx_eq_fderiv hd] using hd.hasFDerivAt.comp_hasDerivAt x hlin) hci]

private lemma edge_ftc_v {φ : ℂ → ℝ} {a b x : ℝ} (hlt : a < b)
    (hφ : ContDiffOn ℝ 2 φ unitDisk) (hφ_c : ContinuousOn φ (closure unitDisk))
    (hdyφ_c : ContinuousOn (dy φ) (closure unitDisk))
    (hms : ∀ y ∈ Icc a b, (x : ℂ) + (y : ℂ) * Complex.I ∈ closure unitDisk)
    (hmo : ∀ y ∈ Ioo a b, (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk) :
    ∫ y in Ioo a b, (if ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1 then dy φ ((x : ℂ) + (y : ℂ) * Complex.I) else 0) =
    φ ((x : ℂ) + (b : ℂ) * Complex.I) - φ ((x : ℂ) + (a : ℂ) * Complex.I) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le]
  have hci : IntervalIntegrable (fun y : ℝ => dy φ ((x : ℂ) + (y : ℂ) * Complex.I)) volume a b :=
    (hdyφ_c.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn hms).intervalIntegrable_of_Icc hlt.le
  have hce : ∫ y in a..b, (if ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1 then dy φ ((x : ℂ) + (y : ℂ) * Complex.I) else 0) =
      ∫ y in a..b, dy φ ((x : ℂ) + (y : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun y hy' => by
      rw [uIcc_of_le hlt.le] at hy'
      exact ite_eq_left (by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hms y hy')
  rw [hce, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
    (f := fun y : ℝ => φ ((x : ℂ) + (y : ℂ) * Complex.I))
    (hφ_c.comp (f := fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn hms)
    (fun y hy' => by
      have hd := (hφ.contDiffAt (unitDisk_isOpen.mem_nhds (hmo y hy'))).differentiableAt (by norm_num)
      have hlin : HasDerivAt (fun u : ℝ => (x : ℂ) + (u : ℂ) * Complex.I) Complex.I y := by
        simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
      simpa [Function.comp_def, ← dy_eq_fderiv hd] using hd.hasFDerivAt.comp_hasDerivAt y hlin) hci]

private lemma edge_seg_in_and_oo {p1 p2 : ℂ} (hne_p : p1 ≠ p2) (h1in : ‖p1‖ ≤ 1) (h2in : ‖p2‖ ≤ 1) :
    (∀ s ∈ Icc (0 : ℝ) 1, ‖(1 - s) • p1 + s • p2‖ ≤ 1) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, ‖(1 - s) • p1 + s • p2‖ < 1) := by
  have hseg_in : ∀ s ∈ Icc (0 : ℝ) 1, ‖(1 - s) • p1 + s • p2‖ ≤ 1 := fun s hs => by
    calc ‖(1 - s) • p1 + s • p2‖
        ≤ (1 - s) * ‖p1‖ + s * ‖p2‖ := (norm_add_le _ _).trans (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1])
      _ ≤ (1 - s) * 1 + s * 1 := add_le_add (mul_le_mul_of_nonneg_left h1in (by linarith [hs.2])) (mul_le_mul_of_nonneg_left h2in hs.1)
      _ = 1 := by ring
  refine ⟨hseg_in, fun s hs => ?_⟩
  by_contra hge; push Not at hge
  have heq_n := le_antisymm (hseg_in s ⟨hs.1.le, hs.2.le⟩) hge
  have hpar : ‖(1 - s) • p1 + s • p2‖ ^ 2 + s * (1 - s) * ‖p1 - p2‖ ^ 2 =
      (1 - s) * ‖p1‖ ^ 2 + s * ‖p2‖ ^ 2 := by
    simp only [norm_sq_eq_re_im, Complex.real_smul, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hdp : 0 < ‖p1 - p2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne_p))
  have hp1 : ‖p1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p1, h1in]
  have hp2 : ‖p2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p2, h2in]
  have hpos_t : 0 < s * (1 - s) * ‖p1 - p2‖ ^ 2 := mul_pos (mul_pos hs.1 (sub_pos.2 hs.2)) hdp
  rw [heq_n, one_pow] at hpar
  nlinarith [hs.1, hs.2, hp1, hp2, hpos_t]

private lemma seg_pt_h (a b y x : ℝ) (hne : a ≠ b) :
    (1 - (x - a) / (b - a)) • ((a : ℂ) + (y : ℂ) * Complex.I) + ((x - a) / (b - a)) • ((b : ℂ) + (y : ℂ) * Complex.I) =
    (x : ℂ) + (y : ℂ) * Complex.I := by
  have hne' : (b : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hne.symm
  rw [Complex.real_smul, Complex.real_smul]; push_cast; field_simp [hne']; ring

private lemma seg_pt_v (a b x y : ℝ) (hne : a ≠ b) :
    (1 - (y - a) / (b - a)) • ((x : ℂ) + (a : ℂ) * Complex.I) + ((y - a) / (b - a)) • ((x : ℂ) + (b : ℂ) * Complex.I) =
    (x : ℂ) + (y : ℂ) * Complex.I := by
  have hne' : (b : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hne.symm
  rw [Complex.real_smul, Complex.real_smul]; push_cast; field_simp [hne']; ring

private lemma edge_dphi_ftc {nx ny : ℕ} {xPos yPos : ℤ → ℝ} {φ : ℂ → ℝ} {e : DEdge}
    (hmono_x : ∀ i : ℤ, 0 ≤ i → i + 1 < (nx : ℤ) → xPos i < xPos (i + 1))
    (hmono_y : ∀ j : ℤ, 0 ≤ j → j + 1 < (ny : ℤ) → yPos j < yPos (j + 1))
    (hval : 0 ≤ e.1.1 ∧ e.1.1 < (nx : ℤ) ∧ 0 ≤ e.1.2 ∧ e.1.2 < (ny : ℤ) ∧
            0 ≤ e.2.1 ∧ e.2.1 < (nx : ℤ) ∧ 0 ≤ e.2.2 ∧ e.2.2 < (ny : ℤ) ∧
            (e.1.2 = e.2.2 ∧ (e.2.1 = e.1.1 + 1 ∨ e.1.1 = e.2.1 + 1) ∨
             e.1.1 = e.2.1 ∧ (e.2.2 = e.1.2 + 1 ∨ e.1.2 = e.2.2 + 1)))
    (hφ : ContDiffOn ℝ 2 φ unitDisk) (hφ_c : ContinuousOn φ (closure unitDisk))
    (hdxφ_c : ContinuousOn (dx φ) (closure unitDisk))
    (hdyφ_c : ContinuousOn (dy φ) (closure unitDisk))
    (h1in : ‖(xPos e.1.1 : ℂ) + (yPos e.1.2 : ℂ) * Complex.I‖ ≤ 1)
    (h2in : ‖(xPos e.2.1 : ℂ) + (yPos e.2.2 : ℂ) * Complex.I‖ ≤ 1) :
    let dxφe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then dx φ z else 0
    let dyφe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then dy φ z else 0
    (if e.1.2 = e.2.2 ∧ e.1.1 < e.2.1 then ∫ x in Ioo (xPos e.1.1) (xPos e.2.1), dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I)
     else if e.1.2 = e.2.2 ∧ e.2.1 < e.1.1 then -(∫ x in Ioo (xPos e.2.1) (xPos e.1.1), dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I))
     else if e.1.1 = e.2.1 ∧ e.1.2 < e.2.2 then ∫ y in Ioo (yPos e.1.2) (yPos e.2.2), dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I)
     else if e.1.1 = e.2.1 ∧ e.2.2 < e.1.2 then -(∫ y in Ioo (yPos e.2.2) (yPos e.1.2), dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I))
     else 0) =
    φ ((xPos e.2.1 : ℂ) + (yPos e.2.2 : ℂ) * Complex.I) - φ ((xPos e.1.1 : ℂ) + (yPos e.1.2 : ℂ) * Complex.I) := by
  intro dxφe dyφe
  set p1 : ℂ := (xPos e.1.1 : ℂ) + (yPos e.1.2 : ℂ) * Complex.I
  set p2 : ℂ := (xPos e.2.1 : ℂ) + (yPos e.2.2 : ℂ) * Complex.I
  obtain ⟨h1x0, h1x1, h1y0, h1y1, h2x0, h2x1, h2y0, h2y1, hor⟩ := hval
  have hne_p : p1 ≠ p2 := by
    intro heq
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [p1, p2, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add] at hre him
    rcases hor with ⟨_, hx1 | hx2⟩ | ⟨_, hy1 | hy2⟩
    · linarith [hx1 ▸ hmono_x e.1.1 h1x0 (by omega)]
    · linarith [hx2 ▸ hmono_x e.2.1 h2x0 (by omega)]
    · linarith [hy1 ▸ hmono_y e.1.2 h1y0 (by omega)]
    · linarith [hy2 ▸ hmono_y e.2.2 h2y0 (by omega)]
  have ⟨hseg_in, hseg_oo⟩ := edge_seg_in_and_oo hne_p h1in h2in
  rcases hor with ⟨hy, hx1 | hx2⟩ | ⟨hx, hy1 | hy2⟩
  · have hlt : xPos e.1.1 < xPos e.2.1 := hx1 ▸ hmono_x e.1.1 h1x0 (by omega)
    rw [ite_eq_left ⟨hy, by omega⟩]
    have hftc := edge_ftc_h hlt hφ hφ_c hdxφ_c (y := yPos e.1.2)
      (fun x hx' => by
        rw [unitDisk_closure, mem_closedBall_zero_iff, ← show (1 - (x - xPos e.1.1) / (xPos e.2.1 - xPos e.1.1)) • p1 +
            ((x - xPos e.1.1) / (xPos e.2.1 - xPos e.1.1)) • p2 = (x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I by
          dsimp only [p1, p2]; rw [← hy]; exact seg_pt_h _ _ _ _ hlt.ne]
        exact hseg_in _ ⟨div_nonneg (by linarith [hx'.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hx'.2])⟩)
      (fun x hx' => by
        rw [unitDisk, mem_ball_zero_iff, ← show (1 - (x - xPos e.1.1) / (xPos e.2.1 - xPos e.1.1)) • p1 +
            ((x - xPos e.1.1) / (xPos e.2.1 - xPos e.1.1)) • p2 = (x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I by
          dsimp only [p1, p2]; rw [← hy]; exact seg_pt_h _ _ _ _ hlt.ne]
        exact hseg_oo _ ⟨div_pos (by linarith [hx'.1]) (by linarith), (div_lt_one (by linarith)).2 (by linarith [hx'.2])⟩)
    rw [hftc]; dsimp only [p1, p2]; rw [hy]
  · have hlt : xPos e.2.1 < xPos e.1.1 := hx2 ▸ hmono_x e.2.1 h2x0 (by omega)
    have hseg_in' := (edge_seg_in_and_oo hne_p.symm h2in h1in).1
    have hseg_oo' := (edge_seg_in_and_oo hne_p.symm h2in h1in).2
    rw [ite_eq_right (fun h => by omega), ite_eq_left ⟨hy, by omega⟩]
    have hftc := edge_ftc_h hlt hφ hφ_c hdxφ_c (y := yPos e.1.2)
      (fun x hx' => by
        rw [unitDisk_closure, mem_closedBall_zero_iff, ← show (1 - (x - xPos e.2.1) / (xPos e.1.1 - xPos e.2.1)) • p2 +
            ((x - xPos e.2.1) / (xPos e.1.1 - xPos e.2.1)) • p1 = (x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I by
          dsimp only [p1, p2]; rw [← hy]; exact seg_pt_h _ _ _ _ hlt.ne]
        exact hseg_in' _ ⟨div_nonneg (by linarith [hx'.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hx'.2])⟩)
      (fun x hx' => by
        rw [unitDisk, mem_ball_zero_iff, ← show (1 - (x - xPos e.2.1) / (xPos e.1.1 - xPos e.2.1)) • p2 +
            ((x - xPos e.2.1) / (xPos e.1.1 - xPos e.2.1)) • p1 = (x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I by
          dsimp only [p1, p2]; rw [← hy]; exact seg_pt_h _ _ _ _ hlt.ne]
        exact hseg_oo' _ ⟨div_pos (by linarith [hx'.1]) (by linarith), (div_lt_one (by linarith)).2 (by linarith [hx'.2])⟩)
    rw [hftc]; dsimp only [p1, p2]; rw [hy]; ring
  · have hney : e.1.2 ≠ e.2.2 := by omega
    have hlt : yPos e.1.2 < yPos e.2.2 := hy1 ▸ hmono_y e.1.2 h1y0 (by omega)
    rw [ite_eq_right (fun h => hney h.1), ite_eq_right (fun h => hney h.1), ite_eq_left ⟨hx, by omega⟩]
    have hftc := edge_ftc_v hlt hφ hφ_c hdyφ_c (x := xPos e.1.1)
      (fun y hy' => by
        rw [unitDisk_closure, mem_closedBall_zero_iff, ← show (1 - (y - yPos e.1.2) / (yPos e.2.2 - yPos e.1.2)) • p1 +
            ((y - yPos e.1.2) / (yPos e.2.2 - yPos e.1.2)) • p2 = (xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I by
          dsimp only [p1, p2]; rw [← hx]; exact seg_pt_v _ _ _ _ hlt.ne]
        exact hseg_in _ ⟨div_nonneg (by linarith [hy'.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hy'.2])⟩)
      (fun y hy' => by
        rw [unitDisk, mem_ball_zero_iff, ← show (1 - (y - yPos e.1.2) / (yPos e.2.2 - yPos e.1.2)) • p1 +
            ((y - yPos e.1.2) / (yPos e.2.2 - yPos e.1.2)) • p2 = (xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I by
          dsimp only [p1, p2]; rw [← hx]; exact seg_pt_v _ _ _ _ hlt.ne]
        exact hseg_oo _ ⟨div_pos (by linarith [hy'.1]) (by linarith), (div_lt_one (by linarith)).2 (by linarith [hy'.2])⟩)
    rw [hftc]; dsimp only [p1, p2]; rw [hx]
  · have hney : e.1.2 ≠ e.2.2 := by omega
    have hlt : yPos e.2.2 < yPos e.1.2 := hy2 ▸ hmono_y e.2.2 h2y0 (by omega)
    have hseg_in' := (edge_seg_in_and_oo hne_p.symm h2in h1in).1
    have hseg_oo' := (edge_seg_in_and_oo hne_p.symm h2in h1in).2
    rw [ite_eq_right (fun h => hney h.1), ite_eq_right (fun h => hney h.1), ite_eq_right (fun h => by omega), ite_eq_left ⟨hx, by omega⟩]
    have hftc := edge_ftc_v hlt hφ hφ_c hdyφ_c (x := xPos e.1.1)
      (fun y hy' => by
        rw [unitDisk_closure, mem_closedBall_zero_iff, ← show (1 - (y - yPos e.2.2) / (yPos e.1.2 - yPos e.2.2)) • p2 +
            ((y - yPos e.2.2) / (yPos e.1.2 - yPos e.2.2)) • p1 = (xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I by
          dsimp only [p1, p2]; rw [← hx]; exact seg_pt_v _ _ _ _ hlt.ne]
        exact hseg_in' _ ⟨div_nonneg (by linarith [hy'.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hy'.2])⟩)
      (fun y hy' => by
        rw [unitDisk, mem_ball_zero_iff, ← show (1 - (y - yPos e.2.2) / (yPos e.1.2 - yPos e.2.2)) • p2 +
            ((y - yPos e.2.2) / (yPos e.1.2 - yPos e.2.2)) • p1 = (xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I by
          dsimp only [p1, p2]; rw [← hx]; exact seg_pt_v _ _ _ _ hlt.ne]
        exact hseg_oo' _ ⟨div_pos (by linarith [hy'.1]) (by linarith), (div_lt_one (by linarith)).2 (by linarith [hy'.2])⟩)
    rw [hftc]; dsimp only [p1, p2]; rw [hx]; ring

private lemma edge_int_sub_bound {nx ny : ℕ} {xPos yPos : ℤ → ℝ} {L_F Lγ c : ℝ}
    {F φ : ℂ → ℝ} {ge_xy : ℝ → ℝ → ℝ} {v₀ : GVert} {e : DEdge}
    (hL : 0 ≤ L_F) (hLγ_nn : 0 ≤ Lγ)
    (hmono_x : ∀ i : ℤ, 0 ≤ i → i + 1 < (nx : ℤ) → xPos i < xPos (i + 1))
    (hmono_y : ∀ j : ℤ, 0 ≤ j → j + 1 < (ny : ℤ) → yPos j < yPos (j + 1))
    (hval : 0 ≤ e.1.1 ∧ e.1.1 < (nx : ℤ) ∧ 0 ≤ e.1.2 ∧ e.1.2 < (ny : ℤ) ∧
            0 ≤ e.2.1 ∧ e.2.1 < (nx : ℤ) ∧ 0 ≤ e.2.2 ∧ e.2.2 < (ny : ℤ) ∧
            (e.1.2 = e.2.2 ∧ (e.2.1 = e.1.1 + 1 ∨ e.1.1 = e.2.1 + 1) ∨
             e.1.1 = e.2.1 ∧ (e.2.2 = e.1.2 + 1 ∨ e.1.2 = e.2.2 + 1)))
    (h1d : ‖((xPos e.1.1 : ℂ) + (yPos e.1.2 : ℂ) * Complex.I) - ((xPos v₀.1 : ℂ) + (yPos v₀.2 : ℂ) * Complex.I)‖ ≤ Lγ)
    (h2d : ‖((xPos e.2.1 : ℂ) + (yPos e.2.2 : ℂ) * Complex.I) - ((xPos v₀.1 : ℂ) + (yPos v₀.2 : ℂ) * Complex.I)‖ ≤ Lγ)
    (hF_lip : ∀ z₁ z₂ : ℂ, |(if ‖z₁‖ ≤ 1 then F z₁ else 0) - (if ‖z₂‖ ≤ 1 then F z₂ else 0)| ≤ L_F * ‖z₁ - z₂‖)
    (hc : c = if ‖(xPos v₀.1 : ℂ) + (yPos v₀.2 : ℂ) * Complex.I‖ ≤ 1 then F ((xPos v₀.1 : ℂ) + (yPos v₀.2 : ℂ) * Complex.I) else 0)
    (hF_c : ContinuousOn F (closure unitDisk))
    (hdxφ_c : ContinuousOn (dx φ) (closure unitDisk))
    (hdyφ_c : ContinuousOn (dy φ) (closure unitDisk))
    {MF_c Mdx Mdy : ℝ} (hMF_c0 : 0 ≤ MF_c) (hMdx0 : 0 ≤ Mdx) (hMdy0 : 0 ≤ Mdy)
    (hMF_c : ∀ x ∈ closure unitDisk, ‖F x‖ ≤ MF_c)
    (hMdx : ∀ x ∈ closure unitDisk, ‖dx φ x‖ ≤ Mdx)
    (hMdy : ∀ x ∈ closure unitDisk, ‖dy φ x‖ ≤ Mdy)
    (hsq_hi : ∀ a b y : ℝ, IntegrableOn (fun x => Real.sqrt (ge_xy x y)) (Ioo a b) volume)
    (hsq_vi : ∀ a b x : ℝ, IntegrableOn (fun y => Real.sqrt (ge_xy x y)) (Ioo a b) volume)
    (hdom_e : ∀ z ∈ unitDisk,
      (e.1.2 = e.2.2 ∧ z.im = yPos e.1.2 ∧ min (xPos e.1.1) (xPos e.2.1) < z.re ∧ z.re < max (xPos e.1.1) (xPos e.2.1)) ∨
      (e.1.1 = e.2.1 ∧ z.re = xPos e.1.1 ∧ min (yPos e.1.2) (yPos e.2.2) < z.im ∧ z.im < max (yPos e.1.2) (yPos e.2.2)) →
      dx φ z ^ 2 + dy φ z ^ 2 ≤ ge_xy z.re z.im)
    (hge_nn_D : ∀ z ∈ unitDisk, 0 ≤ ge_xy z.re z.im) :
    let Fe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then F z else 0
    let dxφe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then dx φ z else 0
    let dyφe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then dy φ z else 0
    let edgeInt :=
      if e.1.2 = e.2.2 ∧ e.1.1 < e.2.1 then ∫ x in Ioo (xPos e.1.1) (xPos e.2.1), Fe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I) * dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I)
      else if e.1.2 = e.2.2 ∧ e.2.1 < e.1.1 then -(∫ x in Ioo (xPos e.2.1) (xPos e.1.1), Fe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I) * dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I))
      else if e.1.1 = e.2.1 ∧ e.1.2 < e.2.2 then ∫ y in Ioo (yPos e.1.2) (yPos e.2.2), Fe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I) * dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I)
      else if e.1.1 = e.2.1 ∧ e.2.2 < e.1.2 then -(∫ y in Ioo (yPos e.2.2) (yPos e.1.2), Fe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I) * dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I))
      else 0
    let edgeDφ :=
      if e.1.2 = e.2.2 ∧ e.1.1 < e.2.1 then ∫ x in Ioo (xPos e.1.1) (xPos e.2.1), dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I)
      else if e.1.2 = e.2.2 ∧ e.2.1 < e.1.1 then -(∫ x in Ioo (xPos e.2.1) (xPos e.1.1), dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I))
      else if e.1.1 = e.2.1 ∧ e.1.2 < e.2.2 then ∫ y in Ioo (yPos e.1.2) (yPos e.2.2), dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I)
      else if e.1.1 = e.2.1 ∧ e.2.2 < e.1.2 then -(∫ y in Ioo (yPos e.2.2) (yPos e.1.2), dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I))
      else 0
    let edgeS :=
      if e.1.2 = e.2.2 ∧ e.1.1 < e.2.1 then ∫ x in Ioo (xPos e.1.1) (xPos e.2.1), Real.sqrt (ge_xy x (yPos e.1.2))
      else if e.1.2 = e.2.2 ∧ e.2.1 < e.1.1 then ∫ x in Ioo (xPos e.2.1) (xPos e.1.1), Real.sqrt (ge_xy x (yPos e.1.2))
      else if e.1.1 = e.2.1 ∧ e.1.2 < e.2.2 then ∫ y in Ioo (yPos e.1.2) (yPos e.2.2), Real.sqrt (ge_xy (xPos e.1.1) y)
      else if e.1.1 = e.2.1 ∧ e.2.2 < e.1.2 then ∫ y in Ioo (yPos e.2.2) (yPos e.1.2), Real.sqrt (ge_xy (xPos e.1.1) y)
      else 0
    |edgeInt - c * edgeDφ| ≤ L_F * Lγ * edgeS := by
  intro Fe dxφe dyφe edgeInt edgeDφ edgeS
  set p1 : ℂ := (xPos e.1.1 : ℂ) + (yPos e.1.2 : ℂ) * Complex.I
  set p2 : ℂ := (xPos e.2.1 : ℂ) + (yPos e.2.2 : ℂ) * Complex.I
  set pv : ℂ := (xPos v₀.1 : ℂ) + (yPos v₀.2 : ℂ) * Complex.I
  obtain ⟨h1x0, h1x1, h1y0, h1y1, h2x0, h2x1, h2y0, h2y1, hor⟩ := hval
  have hconv_seg : ∀ (u w : ℂ) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ‖u - pv‖ ≤ Lγ → ‖w - pv‖ ≤ Lγ →
      ‖(1 - s) • u + s • w - pv‖ ≤ Lγ := fun u w s hs hu hw => by
    have heq : (1 - s) • u + s • w - pv = (1 - s) • (u - pv) + s • (w - pv) := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [heq]
    calc ‖(1 - s) • (u - pv) + s • (w - pv)‖
        ≤ (1 - s) * ‖u - pv‖ + s * ‖w - pv‖ := (norm_add_le _ _).trans (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1])
      _ ≤ (1 - s) * Lγ + s * Lγ := add_le_add (mul_le_mul_of_nonneg_left hu (by linarith [hs.2])) (mul_le_mul_of_nonneg_left hw hs.1)
      _ = Lγ := by ring
  have hpt_bd : ∀ z : ℂ, ‖z - pv‖ ≤ Lγ → |Fe z - c| ≤ L_F * Lγ := fun z hz => by
    rw [hc]; exact (hF_lip z pv).trans (mul_le_mul_of_nonneg_left hz hL)
  have hdx_bd : ∀ (x y : ℝ), ((e.1.2 = e.2.2 ∧ y = yPos e.1.2 ∧ min (xPos e.1.1) (xPos e.2.1) < x ∧ x < max (xPos e.1.1) (xPos e.2.1)) ∨
      (e.1.1 = e.2.1 ∧ x = xPos e.1.1 ∧ min (yPos e.1.2) (yPos e.2.2) < y ∧ y < max (yPos e.1.2) (yPos e.2.2))) →
      ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≠ 1 →
      |dxφe ((x : ℂ) + (y : ℂ) * Complex.I)| ≤ Real.sqrt (ge_xy x y) ∧
      |dyφe ((x : ℂ) + (y : ℂ) * Complex.I)| ≤ Real.sqrt (ge_xy x y) := fun x y hpos hne1 => by
    dsimp only [dxφe, dyφe]
    by_cases hD : (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk
    · have hle : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1 :=
        (by simpa [unitDisk, mem_ball_zero_iff] using hD : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ < 1).le
      rw [ite_eq_left hle, ite_eq_left hle]
      have hd' := hdom_e _ hD (by
        rcases hpos with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact Or.inl ⟨h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
        · exact Or.inr ⟨h1, by simpa using h2, by simpa using h3, by simpa using h4⟩)
      have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
      have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      have hgnn : 0 ≤ ge_xy x y := by simpa [hre, him] using hge_nn_D _ hD
      rw [hre, him] at hd'
      exact ⟨(Real.le_sqrt (abs_nonneg _) hgnn).2 (by rw [sq_abs]; linarith [sq_nonneg (dy φ ((x : ℂ) + (y : ℂ) * Complex.I))]),
        (Real.le_sqrt (abs_nonneg _) hgnn).2 (by rw [sq_abs]; linarith [sq_nonneg (dx φ ((x : ℂ) + (y : ℂ) * Complex.I))])⟩
    · have hgt1 : ¬ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1 := fun hle =>
        hne1 (le_antisymm hle (by simpa [unitDisk, mem_ball_zero_iff, not_lt] using hD))
      rw [ite_eq_right hgt1, ite_eq_right hgt1, abs_zero]; exact ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩
  have hpx_int : ∀ a b y : ℝ,
      IntegrableOn (fun x : ℝ => Fe ((x : ℂ) + (y : ℂ) * Complex.I) * dxφe ((x : ℂ) + (y : ℂ) * Complex.I)) (Ioo a b) volume := fun a b y =>
    (integrableOn_ext_disk_horiz (a := a) (b := b) (y := y) (f := fun z => F z * dx φ z)
      (hF_c.mul hdxφ_c) (mul_nonneg hMF_c0 hMdx0) fun z hz => by
        rw [norm_mul]; exact mul_le_mul (hMF_c z hz) (hMdx z hz) (norm_nonneg _) hMF_c0).congr_fun
      (fun x _ => by dsimp only [Fe, dxφe]; by_cases h : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1 <;> simp [h]) measurableSet_Ioo
  have hpy_int : ∀ a b x : ℝ,
      IntegrableOn (fun y : ℝ => Fe ((x : ℂ) + (y : ℂ) * Complex.I) * dyφe ((x : ℂ) + (y : ℂ) * Complex.I)) (Ioo a b) volume := fun a b x =>
    (integrableOn_ext_disk_vert (a := a) (b := b) (x := x) (f := fun z => F z * dy φ z)
      (hF_c.mul hdyφ_c) (mul_nonneg hMF_c0 hMdy0) fun z hz => by
        rw [norm_mul]; exact mul_le_mul (hMF_c z hz) (hMdy z hz) (norm_nonneg _) hMF_c0).congr_fun
      (fun y _ => by dsimp only [Fe, dyφe]; by_cases h : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1 <;> simp [h]) measurableSet_Ioo
  have hdx_int : ∀ a b y : ℝ, IntegrableOn (fun x : ℝ => dxφe ((x : ℂ) + (y : ℂ) * Complex.I)) (Ioo a b) volume :=
    fun a b y => integrableOn_ext_disk_horiz hdxφ_c hMdx0 hMdx
  have hdy_int : ∀ a b x : ℝ, IntegrableOn (fun y : ℝ => dyφe ((x : ℂ) + (y : ℂ) * Complex.I)) (Ioo a b) volume :=
    fun a b x => integrableOn_ext_disk_vert hdyφ_c hMdy0 hMdy
  rcases hor with ⟨hy, hx1 | hx2⟩ | ⟨hx, hy1 | hy2⟩
  · have hlt : xPos e.1.1 < xPos e.2.1 := hx1 ▸ hmono_x e.1.1 h1x0 (by omega)
    dsimp only [edgeInt, edgeDφ, edgeS]
    rw [ite_eq_left ⟨hy, by omega⟩, ite_eq_left ⟨hy, by omega⟩, ite_eq_left ⟨hy, by omega⟩]
    exact edge_diff_bound_horiz hlt.le (mul_nonneg hL hLγ_nn) (hpx_int _ _ _) (hdx_int _ _ _) (hsq_hi _ _ _)
      (fun x hx' => hpt_bd _ (by
        set s := (x - xPos e.1.1) / (xPos e.2.1 - xPos e.1.1)
        have hs : s ∈ Icc 0 1 := ⟨div_nonneg (by linarith [hx'.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hx'.2])⟩
        have hpt : (1 - s) • p1 + s • p2 = (x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I := by
          dsimp only [p1, p2]; rw [← hy]; exact seg_pt_h _ _ _ _ hlt.ne
        rw [← hpt]; exact hconv_seg _ _ s hs h1d h2d))
      (fun x hx' hne1 => (hdx_bd x (yPos e.1.2) (Or.inl ⟨hy, rfl, by rw [min_eq_left hlt.le]; exact hx'.1, by rw [max_eq_right hlt.le]; exact hx'.2⟩) hne1).1)
  · have hlt : xPos e.2.1 < xPos e.1.1 := hx2 ▸ hmono_x e.2.1 h2x0 (by omega)
    dsimp only [edgeInt, edgeDφ, edgeS]
    rw [ite_eq_right (fun h => by omega), ite_eq_left ⟨hy, by omega⟩,
        ite_eq_right (fun h => by omega), ite_eq_left ⟨hy, by omega⟩,
        ite_eq_right (fun h => by omega), ite_eq_left ⟨hy, by omega⟩]
    rw [show -_ - c * -_ = -((∫ x in Ioo (xPos e.2.1) (xPos e.1.1), Fe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I) * dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I)) -
        c * ∫ x in Ioo (xPos e.2.1) (xPos e.1.1), dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I)) by ring, abs_neg]
    exact edge_diff_bound_horiz hlt.le (mul_nonneg hL hLγ_nn) (hpx_int _ _ _) (hdx_int _ _ _) (hsq_hi _ _ _)
      (fun x hx' => hpt_bd _ (by
        set s := (x - xPos e.2.1) / (xPos e.1.1 - xPos e.2.1)
        have hs : s ∈ Icc 0 1 := ⟨div_nonneg (by linarith [hx'.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hx'.2])⟩
        have hpt : (1 - s) • p2 + s • p1 = (x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I := by
          dsimp only [p1, p2]; rw [← hy]; exact seg_pt_h _ _ _ _ hlt.ne
        rw [← hpt]; exact hconv_seg _ _ s hs h2d h1d))
      (fun x hx' hne1 => (hdx_bd x (yPos e.1.2) (Or.inl ⟨hy, rfl, by rw [min_eq_right hlt.le]; exact hx'.1, by rw [max_eq_left hlt.le]; exact hx'.2⟩) hne1).1)
  · have hney : e.1.2 ≠ e.2.2 := by omega
    have hlt : yPos e.1.2 < yPos e.2.2 := hy1 ▸ hmono_y e.1.2 h1y0 (by omega)
    dsimp only [edgeInt, edgeDφ, edgeS]
    rw [ite_eq_right (fun h => hney h.1), ite_eq_right (fun h => hney h.1), ite_eq_left ⟨hx, by omega⟩,
        ite_eq_right (fun h => hney h.1), ite_eq_right (fun h => hney h.1), ite_eq_left ⟨hx, by omega⟩,
        ite_eq_right (fun h => hney h.1), ite_eq_right (fun h => hney h.1), ite_eq_left ⟨hx, by omega⟩]
    exact edge_diff_bound_vert hlt.le (mul_nonneg hL hLγ_nn) (hpy_int _ _ _) (hdy_int _ _ _) (hsq_vi _ _ _)
      (fun y hy' => hpt_bd _ (by
        set s := (y - yPos e.1.2) / (yPos e.2.2 - yPos e.1.2)
        have hs : s ∈ Icc 0 1 := ⟨div_nonneg (by linarith [hy'.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hy'.2])⟩
        have hpt : (1 - s) • p1 + s • p2 = (xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I := by
          dsimp only [p1, p2]; rw [← hx]; exact seg_pt_v _ _ _ _ hlt.ne
        rw [← hpt]; exact hconv_seg _ _ s hs h1d h2d))
      (fun y hy' hne1 => (hdx_bd (xPos e.1.1) y (Or.inr ⟨hx, rfl, by rw [min_eq_left hlt.le]; exact hy'.1, by rw [max_eq_right hlt.le]; exact hy'.2⟩) hne1).2)
  · have hney : e.1.2 ≠ e.2.2 := by omega
    have hlt : yPos e.2.2 < yPos e.1.2 := hy2 ▸ hmono_y e.2.2 h2y0 (by omega)
    dsimp only [edgeInt, edgeDφ, edgeS]
    rw [ite_eq_right (fun h => hney h.1), ite_eq_right (fun h => hney h.1), ite_eq_right (fun h => by omega), ite_eq_left ⟨hx, by omega⟩,
        ite_eq_right (fun h => hney h.1), ite_eq_right (fun h => hney h.1), ite_eq_right (fun h => by omega), ite_eq_left ⟨hx, by omega⟩,
        ite_eq_right (fun h => hney h.1), ite_eq_right (fun h => hney h.1), ite_eq_right (fun h => by omega), ite_eq_left ⟨hx, by omega⟩]
    rw [show -_ - c * -_ = -((∫ y in Ioo (yPos e.2.2) (yPos e.1.2), Fe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I) * dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I)) -
        c * ∫ y in Ioo (yPos e.2.2) (yPos e.1.2), dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I)) by ring, abs_neg]
    exact edge_diff_bound_vert hlt.le (mul_nonneg hL hLγ_nn) (hpy_int _ _ _) (hdy_int _ _ _) (hsq_vi _ _ _)
      (fun y hy' => hpt_bd _ (by
        set s := (y - yPos e.2.2) / (yPos e.1.2 - yPos e.2.2)
        have hs : s ∈ Icc 0 1 := ⟨div_nonneg (by linarith [hy'.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hy'.2])⟩
        have hpt : (1 - s) • p2 + s • p1 = (xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I := by
          dsimp only [p1, p2]; rw [← hx]; exact seg_pt_v _ _ _ _ hlt.ne
        rw [← hpt]; exact hconv_seg _ _ s hs h2d h1d))
      (fun y hy' hne1 => (hdx_bd (xPos e.1.1) y (Or.inr ⟨hx, rfl, by rw [min_eq_right hlt.le]; exact hy'.1, by rw [max_eq_left hlt.le]; exact hy'.2⟩) hne1).2)

private lemma list_sum_map_sub (l : List DEdge) (f g : DEdge → ℝ) :
    (l.map f).sum - (l.map g).sum = (l.map fun e => f e - g e).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons]; linarith

private lemma list_abs_sum_le (l : List DEdge) (f : DEdge → ℝ) :
    |(l.map f).sum| ≤ (l.map fun e => |f e|).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons]; exact (abs_add_le _ _).trans (add_le_add_right ih _)

private lemma list_abs_sum_le_outer (l : List (List DEdge)) (f : List DEdge → ℝ) :
    |(l.map f).sum| ≤ (l.map fun γ => |f γ|).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons]; exact (abs_add_le _ _).trans (add_le_add_right ih _)

private lemma boxUnion_cyc_bound {nx ny : ℕ} {xPos yPos : ℤ → ℝ} {L_F : ℝ}
    {F φ : ℂ → ℝ} {ge_xy : ℝ → ℝ → ℝ} {γ : List DEdge}
    (hL : 0 ≤ L_F) (hcyc : IsDirCycle γ)
    (hmono_x : ∀ i : ℤ, 0 ≤ i → i + 1 < (nx : ℤ) → xPos i < xPos (i + 1))
    (hmono_y : ∀ j : ℤ, 0 ≤ j → j + 1 < (ny : ℤ) → yPos j < yPos (j + 1))
    (hval_γ : ∀ e ∈ γ, 0 ≤ e.1.1 ∧ e.1.1 < (nx : ℤ) ∧ 0 ≤ e.1.2 ∧ e.1.2 < (ny : ℤ) ∧
            0 ≤ e.2.1 ∧ e.2.1 < (nx : ℤ) ∧ 0 ≤ e.2.2 ∧ e.2.2 < (ny : ℤ) ∧
            (e.1.2 = e.2.2 ∧ (e.2.1 = e.1.1 + 1 ∨ e.1.1 = e.2.1 + 1) ∨
             e.1.1 = e.2.1 ∧ (e.2.2 = e.1.2 + 1 ∨ e.1.2 = e.2.2 + 1)))
    (hF_lip : ∀ z₁ z₂ : ℂ, |(if ‖z₁‖ ≤ 1 then F z₁ else 0) - (if ‖z₂‖ ≤ 1 then F z₂ else 0)| ≤ L_F * ‖z₁ - z₂‖)
    (hF_c : ContinuousOn F (closure unitDisk))
    (hφ : ContDiffOn ℝ 2 φ unitDisk) (hφ_c : ContinuousOn φ (closure unitDisk))
    (hdxφ_c : ContinuousOn (dx φ) (closure unitDisk)) (hdyφ_c : ContinuousOn (dy φ) (closure unitDisk))
    {MF_c Mdx Mdy : ℝ} (hMF_c0 : 0 ≤ MF_c) (hMdx0 : 0 ≤ Mdx) (hMdy0 : 0 ≤ Mdy)
    (hMF_c : ∀ x ∈ closure unitDisk, ‖F x‖ ≤ MF_c)
    (hMdx : ∀ x ∈ closure unitDisk, ‖dx φ x‖ ≤ Mdx)
    (hMdy : ∀ x ∈ closure unitDisk, ‖dy φ x‖ ≤ Mdy)
    (hsq_hi : ∀ a b y : ℝ, IntegrableOn (fun x => Real.sqrt (ge_xy x y)) (Ioo a b) volume)
    (hsq_vi : ∀ a b x : ℝ, IntegrableOn (fun y => Real.sqrt (ge_xy x y)) (Ioo a b) volume)
    (hdom_γ : ∀ e ∈ γ, ∀ z ∈ unitDisk,
      (e.1.2 = e.2.2 ∧ z.im = yPos e.1.2 ∧ min (xPos e.1.1) (xPos e.2.1) < z.re ∧ z.re < max (xPos e.1.1) (xPos e.2.1)) ∨
      (e.1.1 = e.2.1 ∧ z.re = xPos e.1.1 ∧ min (yPos e.1.2) (yPos e.2.2) < z.im ∧ z.im < max (yPos e.1.2) (yPos e.2.2)) →
      dx φ z ^ 2 + dy φ z ^ 2 ≤ ge_xy z.re z.im)
    (hge_nn_D : ∀ z ∈ unitDisk, 0 ≤ ge_xy z.re z.im) :
    let pos : GVert → ℂ := fun v => (xPos v.1 : ℂ) + (yPos v.2 : ℂ) * Complex.I
    let Fe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then F z else 0
    let dxφe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then dx φ z else 0
    let dyφe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then dy φ z else 0
    let edgeLen : DEdge → ℝ := fun e => ‖pos e.2 - pos e.1‖
    let edgeInt : DEdge → ℝ := fun e =>
      if e.1.2 = e.2.2 ∧ e.1.1 < e.2.1 then ∫ x in Ioo (xPos e.1.1) (xPos e.2.1), Fe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I) * dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I)
      else if e.1.2 = e.2.2 ∧ e.2.1 < e.1.1 then -(∫ x in Ioo (xPos e.2.1) (xPos e.1.1), Fe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I) * dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I))
      else if e.1.1 = e.2.1 ∧ e.1.2 < e.2.2 then ∫ y in Ioo (yPos e.1.2) (yPos e.2.2), Fe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I) * dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I)
      else if e.1.1 = e.2.1 ∧ e.2.2 < e.1.2 then -(∫ y in Ioo (yPos e.2.2) (yPos e.1.2), Fe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I) * dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I))
      else 0
    let edgeS : DEdge → ℝ := fun e =>
      if e.1.2 = e.2.2 ∧ e.1.1 < e.2.1 then ∫ x in Ioo (xPos e.1.1) (xPos e.2.1), Real.sqrt (ge_xy x (yPos e.1.2))
      else if e.1.2 = e.2.2 ∧ e.2.1 < e.1.1 then ∫ x in Ioo (xPos e.2.1) (xPos e.1.1), Real.sqrt (ge_xy x (yPos e.1.2))
      else if e.1.1 = e.2.1 ∧ e.1.2 < e.2.2 then ∫ y in Ioo (yPos e.1.2) (yPos e.2.2), Real.sqrt (ge_xy (xPos e.1.1) y)
      else if e.1.1 = e.2.1 ∧ e.2.2 < e.1.2 then ∫ y in Ioo (yPos e.2.2) (yPos e.1.2), Real.sqrt (ge_xy (xPos e.1.1) y)
      else 0
    |(γ.map edgeInt).sum| ≤ L_F * (γ.map edgeLen).sum * (γ.map edgeS).sum := by
  intro pos Fe dxφe dyφe edgeLen edgeInt edgeS
  let edgeDφ : DEdge → ℝ := fun e =>
    if e.1.2 = e.2.2 ∧ e.1.1 < e.2.1 then ∫ x in Ioo (xPos e.1.1) (xPos e.2.1), dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I)
    else if e.1.2 = e.2.2 ∧ e.2.1 < e.1.1 then -(∫ x in Ioo (xPos e.2.1) (xPos e.1.1), dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I))
    else if e.1.1 = e.2.1 ∧ e.1.2 < e.2.2 then ∫ y in Ioo (yPos e.1.2) (yPos e.2.2), dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I)
    else if e.1.1 = e.2.1 ∧ e.2.2 < e.1.2 then -(∫ y in Ioo (yPos e.2.2) (yPos e.1.2), dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I))
    else 0
  have hγ_ne : γ ≠ [] := by intro h; subst h; exact hcyc
  set Lγ := (γ.map edgeLen).sum
  have hLγ_nn : 0 ≤ Lγ := List.sum_nonneg fun r hr => by obtain ⟨e, _, rfl⟩ := List.mem_map.1 hr; exact norm_nonneg _
  have hcase : (∃ v₀ : GVert, (∃ e ∈ γ, e.1 = v₀ ∨ e.2 = v₀) ∧ 1 < ‖pos v₀‖) ∨
      (∀ e ∈ γ, ‖pos e.1‖ ≤ 1 ∧ ‖pos e.2‖ ≤ 1) := by
    by_cases h : ∀ e ∈ γ, ‖pos e.1‖ ≤ 1 ∧ ‖pos e.2‖ ≤ 1
    · exact Or.inr h
    · push Not at h; obtain ⟨e, he, hgt⟩ := h
      by_cases h1 : ‖pos e.1‖ ≤ 1
      · exact Or.inl ⟨e.2, ⟨e, he, Or.inr rfl⟩, hgt h1⟩
      · exact Or.inl ⟨e.1, ⟨e, he, Or.inl rfl⟩, lt_of_not_ge h1⟩
  have hbd_with_c : ∀ (v₀ : GVert) (hv₀ : ∃ e ∈ γ, e.1 = v₀ ∨ e.2 = v₀),
      (Fe (pos v₀) = 0 ∨ (∀ e ∈ γ, ‖pos e.1‖ ≤ 1 ∧ ‖pos e.2‖ ≤ 1)) →
      |(γ.map edgeInt).sum| ≤ L_F * Lγ * (γ.map edgeS).sum := by
    intro v₀ hv₀ hc_ok
    set c := Fe (pos v₀)
    have hsub_sum : (γ.map edgeInt).sum = (γ.map fun e => edgeInt e - c * edgeDφ e).sum := by
      have h0 : (γ.map fun e => c * edgeDφ e).sum = 0 := by
        rcases hc_ok with hc0 | hall_in
        · simp [c, hc0]
        · have hftc_e : ∀ e ∈ γ, edgeDφ e = φ (pos e.2) - φ (pos e.1) := fun e he =>
            edge_dphi_ftc hmono_x hmono_y (hval_γ e he) hφ hφ_c hdxφ_c hdyφ_c
              (hall_in e he).1 (hall_in e he).2
          rw [show (γ.map fun e => c * edgeDφ e) = γ.map fun e => c * (φ (pos e.2) - φ (pos e.1)) from
                List.map_congr_left fun e he => by rw [hftc_e e he],
              List.sum_map_mul_left, cycle_telescope hcyc (fun v => φ (pos v)), mul_zero]
      have hsub_map := list_sum_map_sub γ edgeInt (fun e => c * edgeDφ e)
      rw [h0, sub_zero] at hsub_map; exact hsub_map
    rw [hsub_sum]
    have hedge_bd : ∀ e ∈ γ, |edgeInt e - c * edgeDφ e| ≤ L_F * Lγ * edgeS e := fun e he =>
      edge_int_sub_bound hL hLγ_nn hmono_x hmono_y (hval_γ e he)
        (cycle_dist_le_len hcyc pos ⟨e, he, Or.inl rfl⟩ hv₀)
        (cycle_dist_le_len hcyc pos ⟨e, he, Or.inr rfl⟩ hv₀)
        hF_lip rfl hF_c hdxφ_c hdyφ_c hMF_c0 hMdx0 hMdy0 hMF_c hMdx hMdy hsq_hi hsq_vi
        (hdom_γ e he) hge_nn_D
    calc |(γ.map fun e => edgeInt e - c * edgeDφ e).sum|
        ≤ (γ.map fun e => |edgeInt e - c * edgeDφ e|).sum := list_abs_sum_le γ _
      _ ≤ (γ.map fun e => L_F * Lγ * edgeS e).sum := by
            refine List.Forall₂.sum_le_sum (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 ?_))
            exact List.forall₂_same.2 fun e he => hedge_bd e he
      _ = L_F * Lγ * (γ.map edgeS).sum := List.sum_map_mul_left γ edgeS (L_F * Lγ)
  rcases hcase with ⟨v₀, hv₀, hgt⟩ | hall_in
  · exact hbd_with_c v₀ hv₀ (Or.inl (by dsimp only [Fe]; rw [ite_eq_right (not_le.2 hgt)]))
  · obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil γ hγ_ne
    exact hbd_with_c e0.1 ⟨e0, he0, Or.inl rfl⟩ (Or.inr hall_in)

private lemma sum_eq_cycles_sum {E : Finset DEdge} {cycles : List (List DEdge)} (f : DEdge → ℝ)
    (hnd : cycles.flatten.Nodup) (heq : cycles.flatten.toFinset = E) :
    (cycles.map fun γ => (γ.map f).sum).sum = ∑ e ∈ E, f e := by
  rw [← heq, List.sum_toFinset f hnd, List.map_flatten, List.sum_flatten, List.map_map]
  rfl

private lemma boxUnion_final_cs {E : Finset DEdge} {cycles : List (List DEdge)} {L_F B_L B_G : ℝ}
    {edgeInt edgeLen edgeS edgeG : DEdge → ℝ}
    (hL : 0 ≤ L_F) (hBL : 0 ≤ B_L)
    (hflat_nd : cycles.flatten.Nodup) (hflat_eq : cycles.flatten.toFinset = E)
    (hlen_nn : ∀ e, 0 ≤ edgeLen e) (hG_nn : ∀ e, 0 ≤ edgeG e) (hS_nn : ∀ e, 0 ≤ edgeS e)
    (hS_cs : ∀ e ∈ E, edgeS e ≤ Real.sqrt (edgeLen e) * Real.sqrt (edgeG e))
    (hcyc_bound : ∀ γ ∈ cycles, |(γ.map edgeInt).sum| ≤ L_F * (γ.map edgeLen).sum * (γ.map edgeS).sum)
    (hsum_len : ∑ e ∈ E, edgeLen e ≤ B_L) (hsum_G : ∑ e ∈ E, edgeG e ≤ B_G) :
    |∑ e ∈ E, edgeInt e| ≤ L_F * B_L * Real.sqrt B_L * Real.sqrt B_G := by
  have hE_eq_fl : ∑ e ∈ E, edgeInt e = (cycles.map fun γ => (γ.map edgeInt).sum).sum :=
    (sum_eq_cycles_sum edgeInt hflat_nd hflat_eq).symm
  have hL_tot : (cycles.map fun γ => (γ.map edgeLen).sum).sum = ∑ e ∈ E, edgeLen e :=
    sum_eq_cycles_sum edgeLen hflat_nd hflat_eq
  have hG_tot : (cycles.map fun γ => (γ.map edgeG).sum).sum = ∑ e ∈ E, edgeG e :=
    sum_eq_cycles_sum edgeG hflat_nd hflat_eq
  have hsum_L_nn : 0 ≤ ∑ e ∈ E, edgeLen e := Finset.sum_nonneg fun e _ => hlen_nn e
  have hsum_G_nn : 0 ≤ ∑ e ∈ E, edgeG e := Finset.sum_nonneg fun e _ => hG_nn e
  have hcyc_cs : ∀ γ ∈ cycles, (γ.map edgeS).sum ≤
      Real.sqrt (γ.map edgeLen).sum * Real.sqrt (γ.map edgeG).sum := fun γ hγ => by
    have hγ_sub : ∀ e ∈ γ, e ∈ E := fun e he => by
      rw [← hflat_eq]; exact List.mem_toFinset.2 (List.mem_flatten.2 ⟨γ, hγ, he⟩)
    have hle_sum : (γ.map edgeS).sum ≤ (γ.map fun e => Real.sqrt (edgeLen e) * Real.sqrt (edgeG e)).sum :=
      List.Forall₂.sum_le_sum (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        (List.forall₂_same.2 fun e he => hS_cs e (hγ_sub e he))))
    have hcs := list_cauchy_schwarz γ (fun e => Real.sqrt (edgeLen e)) (fun e => Real.sqrt (edgeG e))
      (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    have hsq1 : (γ.map fun e => Real.sqrt (edgeLen e) ^ 2).sum = (γ.map edgeLen).sum := by
      congr 1; exact List.map_congr_left fun e _ => Real.sq_sqrt (hlen_nn e)
    have hsq2 : (γ.map fun e => Real.sqrt (edgeG e) ^ 2).sum = (γ.map edgeG).sum := by
      congr 1; exact List.map_congr_left fun e _ => Real.sq_sqrt (hG_nn e)
    rw [hsq1, hsq2] at hcs
    have hnn_L : 0 ≤ (γ.map edgeLen).sum := List.sum_nonneg fun r hr => by obtain ⟨e, _, rfl⟩ := List.mem_map.1 hr; exact hlen_nn e
    have hnn_G : 0 ≤ (γ.map edgeG).sum := List.sum_nonneg fun r hr => by obtain ⟨e, _, rfl⟩ := List.mem_map.1 hr; exact hG_nn e
    have hnn_m : 0 ≤ (γ.map fun e => Real.sqrt (edgeLen e) * Real.sqrt (edgeG e)).sum :=
      List.sum_nonneg fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr; positivity
    exact hle_sum.trans ((Real.le_sqrt hnn_m (mul_nonneg hnn_L hnn_G)).2 hcs |> fun h => by rwa [Real.sqrt_mul hnn_L] at h)
  have houter_cs := list_cauchy_schwarz cycles (fun γ => Real.sqrt (γ.map edgeLen).sum) (fun γ => Real.sqrt (γ.map edgeG).sum)
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
  have ho_sq1 : (cycles.map fun γ => Real.sqrt (γ.map edgeLen).sum ^ 2).sum = ∑ e ∈ E, edgeLen e := by
    rw [← hL_tot]; congr 1; exact List.map_congr_left fun γ _ => Real.sq_sqrt
      (List.sum_nonneg fun r hr => by obtain ⟨e, _, rfl⟩ := List.mem_map.1 hr; exact hlen_nn e)
  have ho_sq2 : (cycles.map fun γ => Real.sqrt (γ.map edgeG).sum ^ 2).sum = ∑ e ∈ E, edgeG e := by
    rw [← hG_tot]; congr 1; exact List.map_congr_left fun γ _ => Real.sq_sqrt
      (List.sum_nonneg fun r hr => by obtain ⟨e, _, rfl⟩ := List.mem_map.1 hr; exact hG_nn e)
  rw [ho_sq1, ho_sq2] at houter_cs
  have houter_rt : (cycles.map fun γ => Real.sqrt (γ.map edgeLen).sum * Real.sqrt (γ.map edgeG).sum).sum ≤
      Real.sqrt (∑ e ∈ E, edgeLen e) * Real.sqrt (∑ e ∈ E, edgeG e) := by
    have hnn_m : 0 ≤ (cycles.map fun γ => Real.sqrt (γ.map edgeLen).sum * Real.sqrt (γ.map edgeG).sum).sum :=
      List.sum_nonneg fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr; positivity
    rw [← Real.sqrt_mul hsum_L_nn]
    exact (Real.le_sqrt hnn_m (mul_nonneg hsum_L_nn hsum_G_nn)).2 houter_cs
  rw [hE_eq_fl]
  calc |(cycles.map fun γ => (γ.map edgeInt).sum).sum|
      ≤ (cycles.map fun γ => |(γ.map edgeInt).sum|).sum := list_abs_sum_le_outer cycles _
    _ ≤ (cycles.map fun γ => L_F * (∑ e ∈ E, edgeLen e) * (Real.sqrt (γ.map edgeLen).sum * Real.sqrt (γ.map edgeG).sum)).sum := by
          refine List.Forall₂.sum_le_sum (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
            (List.forall₂_same.2 fun γ hγ => ?_)))
          have hLγ_le : (γ.map edgeLen).sum ≤ ∑ e ∈ E, edgeLen e := by
            rw [← hL_tot]
            exact List.single_le_sum (fun r hr => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr
              exact List.sum_nonneg fun s hs => by obtain ⟨e, _, rfl⟩ := List.mem_map.1 hs; exact hlen_nn e)
              _ (List.mem_map_of_mem hγ)
          have hSγ_nn : 0 ≤ (γ.map edgeS).sum := List.sum_nonneg fun r hr => by
            obtain ⟨e, _, rfl⟩ := List.mem_map.1 hr; exact hS_nn e
          calc |(γ.map edgeInt).sum|
              ≤ L_F * (γ.map edgeLen).sum * (γ.map edgeS).sum := hcyc_bound γ hγ
            _ ≤ L_F * (∑ e ∈ E, edgeLen e) * (Real.sqrt (γ.map edgeLen).sum * Real.sqrt (γ.map edgeG).sum) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hLγ_le hL) (hcyc_cs γ hγ) hSγ_nn (mul_nonneg hL hsum_L_nn)
    _ = L_F * (∑ e ∈ E, edgeLen e) * (cycles.map fun γ => Real.sqrt (γ.map edgeLen).sum * Real.sqrt (γ.map edgeG).sum).sum :=
          List.sum_map_mul_left cycles _ _
    _ ≤ L_F * (∑ e ∈ E, edgeLen e) * (Real.sqrt (∑ e ∈ E, edgeLen e) * Real.sqrt (∑ e ∈ E, edgeG e)) :=
          mul_le_mul_of_nonneg_left houter_rt (mul_nonneg hL hsum_L_nn)
    _ = L_F * (∑ e ∈ E, edgeLen e) * Real.sqrt (∑ e ∈ E, edgeLen e) * Real.sqrt (∑ e ∈ E, edgeG e) := by ring
    _ ≤ L_F * B_L * Real.sqrt B_L * Real.sqrt B_G := by gcongr

theorem boxUnion_bound {S : Finset (ℤ × ℤ)} {d L_F : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hL : 0 ≤ L_F)
    (hS_bd : ∀ p ∈ S, |(p.1 : ℝ) * d| ≤ 2 ∧ |(p.2 : ℝ) * d| ≤ 2)
    {F φ g : ℂ → ℝ} (hF : ContDiffOn ℝ 1 F unitDisk) (hF_c : ContinuousOn F (closure unitDisk))
    (hF_rad : ∃ G : ℝ → ℝ, ContinuousOn G (Icc 0 1) ∧ ∀ z ∈ closure unitDisk, F z = G (‖z‖ ^ 2))
    (hF_zero : ∀ z : ℂ, ‖z‖ = 1 → F z = 0)
    (hF_lip : ∀ z₁ z₂ : ℂ, |(if ‖z₁‖ ≤ 1 then F z₁ else 0) - (if ‖z₂‖ ≤ 1 then F z₂ else 0)| ≤ L_F * ‖z₁ - z₂‖)
    (hφ : ContDiffOn ℝ 2 φ unitDisk)
    (hφ_c : ContinuousOn φ (closure unitDisk))
    (hdxφ_c : ContinuousOn (dx φ) (closure unitDisk))
    (hdyφ_c : ContinuousOn (dy φ) (closure unitDisk))
    (hdxF_bd : ∃ M : ℝ, ∀ z ∈ unitDisk, ‖dx F z‖ ≤ M ∧ ‖dy F z‖ ≤ M)
    (hg_c : ContinuousOn g (closure unitDisk)) (hg_nn : ∀ z ∈ unitDisk, 0 ≤ g z)
    (hg_dom : ∀ z ∈ unitDisk,
      (∀ p ∈ S, ¬ ((p.1 : ℝ) * d ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d ∧
                    (p.2 : ℝ) * d ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d)) →
      dx φ z ^ 2 + dy φ z ^ 2 ≤ g z) :
    ∃ t ∈ Ioo (0 : ℝ) (d / 2),
      let T : Set ℂ := {z : ℂ | ∃ p ∈ S,
        (p.1 : ℝ) * d - t ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d + t ∧
        (p.2 : ℝ) * d - t ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d + t}
      |∫ z in T ∩ unitDisk, (dx F z * dy φ z - dy F z * dx φ z)| ≤
        L_F * (8 * (S.card : ℝ) * d) *
          Real.sqrt (8 * (S.card : ℝ) * d) *
          Real.sqrt ((4 / d) * ∫ z in unitDisk, g z) := by
  set M_int : ℕ := Nat.ceil (4 / d) + 4
  obtain ⟨t, ht, hline_bd⟩ := fubini_line_pigeonhole hd M_int hg_c hg_nn
  refine ⟨t, ht, ?_⟩
  intro T
  by_cases hSne : S.Nonempty
  · let xSet : Finset ℝ := gXSet S d t
    let ySet : Finset ℝ := gYSet S d t
    let xs : List ℝ := gXs S d t
    let ys : List ℝ := gYs S d t
    let nx : ℕ := gNx S d t
    let ny : ℕ := gNy S d t
    let xPos : ℤ → ℝ := gXPos S d t
    let yPos : ℤ → ℝ := gYPos S d t
    let pos : GVert → ℂ := gPos S d t
    let isIn : ℤ → ℤ → Bool := gIsIn S d t
    let cH : ℤ → ℤ → ℤ := gCH S d t
    let cV : ℤ → ℤ → ℤ := gCV S d t
    let cells : Finset GVert := gCells S d t
    let E : Finset DEdge := gEdges S d t
    have hxs_nd : xs.Nodup := xSet.sort_nodup _
    have hys_nd : ys.Nodup := ySet.sort_nodup _
    have hxs_s : xs.Pairwise (· ≤ ·) := xSet.pairwise_sort _
    have hys_s : ys.Pairwise (· ≤ ·) := ySet.pairwise_sort _
    have hxs_lt : xs.Pairwise (· < ·) :=
      hxs_s.imp₂ (fun a b hle hne => lt_of_le_of_ne hle hne) hxs_nd
    have hys_lt : ys.Pairwise (· < ·) :=
      hys_s.imp₂ (fun a b hle hne => lt_of_le_of_ne hle hne) hys_nd
    have hxs_mem : ∀ x : ℝ, x ∈ xs ↔ x ∈ xSet := fun x => xSet.mem_sort _
    have hys_mem : ∀ y : ℝ, y ∈ ys ↔ y ∈ ySet := fun y => ySet.mem_sort _
    have hnx_eq : nx = xs.length := rfl
    have hny_eq : ny = ys.length := rfl
    have hisIn_iff : ∀ i j : ℤ, isIn i j = true ↔
        0 ≤ i ∧ i + 1 < (nx : ℤ) ∧ 0 ≤ j ∧ j + 1 < (ny : ℤ) ∧
        ∃ p ∈ S, (p.1 : ℝ) * d - t ≤ xPos i ∧ xPos (i + 1) ≤ ((p.1 : ℝ) + 1) * d + t ∧
                  (p.2 : ℝ) * d - t ≤ yPos j ∧ yPos (j + 1) ≤ ((p.2 : ℝ) + 1) * d + t := fun i j => by
      dsimp only [isIn, gIsIn, nx, ny, xPos, yPos]
      simp only [decide_eq_true_eq, Prod.exists]
    have hmono_x : ∀ i : ℤ, 0 ≤ i → i + 1 < (nx : ℤ) → xPos i < xPos (i + 1) := fun i hi0 hi1 => by
      have h1 : i.toNat < xs.length := by omega
      have h2 : (i + 1).toNat < xs.length := by omega
      have hlt : i.toNat < (i + 1).toNat := by omega
      have hpw := List.pairwise_iff_getElem.1 hxs_lt i.toNat (i + 1).toNat h1 h2 hlt
      change xs.getD i.toNat 0 < xs.getD (i + 1).toNat 0
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]; exact hpw
    have hmono_y : ∀ j : ℤ, 0 ≤ j → j + 1 < (ny : ℤ) → yPos j < yPos (j + 1) := fun j hj0 hj1 => by
      have h1 : j.toNat < ys.length := by omega
      have h2 : (j + 1).toNat < ys.length := by omega
      have hlt : j.toNat < (j + 1).toNat := by omega
      have hpw := List.pairwise_iff_getElem.1 hys_lt j.toNat (j + 1).toNat h1 h2 hlt
      change ys.getD j.toNat 0 < ys.getD (j + 1).toNat 0
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]; exact hpw
    let Fe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then F z else 0
    let dxφe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then dx φ z else 0
    let dyφe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then dy φ z else 0
    let ge_xy : ℝ → ℝ → ℝ := fun x y => if (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk then g ((x : ℂ) + (y : ℂ) * Complex.I) else 0
    let edgeInt : DEdge → ℝ := fun e =>
      if e.1.2 = e.2.2 ∧ e.1.1 < e.2.1 then
        ∫ x in Ioo (xPos e.1.1) (xPos e.2.1), Fe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I) * dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I)
      else if e.1.2 = e.2.2 ∧ e.2.1 < e.1.1 then
        -(∫ x in Ioo (xPos e.2.1) (xPos e.1.1), Fe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I) * dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I))
      else if e.1.1 = e.2.1 ∧ e.1.2 < e.2.2 then
        ∫ y in Ioo (yPos e.1.2) (yPos e.2.2), Fe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I) * dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I)
      else if e.1.1 = e.2.1 ∧ e.2.2 < e.1.2 then
        -(∫ y in Ioo (yPos e.2.2) (yPos e.1.2), Fe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I) * dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I))
      else 0
    let edgeLen : DEdge → ℝ := fun e => ‖pos e.2 - pos e.1‖
    let edgeG : DEdge → ℝ := fun e =>
      if e.1.2 = e.2.2 ∧ e.1.1 < e.2.1 then ∫ x in Ioo (xPos e.1.1) (xPos e.2.1), ge_xy x (yPos e.1.2)
      else if e.1.2 = e.2.2 ∧ e.2.1 < e.1.1 then ∫ x in Ioo (xPos e.2.1) (xPos e.1.1), ge_xy x (yPos e.1.2)
      else if e.1.1 = e.2.1 ∧ e.1.2 < e.2.2 then ∫ y in Ioo (yPos e.1.2) (yPos e.2.2), ge_xy (xPos e.1.1) y
      else if e.1.1 = e.2.1 ∧ e.2.2 < e.1.2 then ∫ y in Ioo (yPos e.2.2) (yPos e.1.2), ge_xy (xPos e.1.1) y
      else 0
    let edgeS : DEdge → ℝ := fun e =>
      if e.1.2 = e.2.2 ∧ e.1.1 < e.2.1 then ∫ x in Ioo (xPos e.1.1) (xPos e.2.1), Real.sqrt (ge_xy x (yPos e.1.2))
      else if e.1.2 = e.2.2 ∧ e.2.1 < e.1.1 then ∫ x in Ioo (xPos e.2.1) (xPos e.1.1), Real.sqrt (ge_xy x (yPos e.1.2))
      else if e.1.1 = e.2.1 ∧ e.1.2 < e.2.2 then ∫ y in Ioo (yPos e.1.2) (yPos e.2.2), Real.sqrt (ge_xy (xPos e.1.1) y)
      else if e.1.1 = e.2.1 ∧ e.2.2 < e.1.2 then ∫ y in Ioo (yPos e.2.2) (yPos e.1.2), Real.sqrt (ge_xy (xPos e.1.1) y)
      else 0
    let edgeDφ : DEdge → ℝ := fun e =>
      if e.1.2 = e.2.2 ∧ e.1.1 < e.2.1 then ∫ x in Ioo (xPos e.1.1) (xPos e.2.1), dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I)
      else if e.1.2 = e.2.2 ∧ e.2.1 < e.1.1 then -(∫ x in Ioo (xPos e.2.1) (xPos e.1.1), dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I))
      else if e.1.1 = e.2.1 ∧ e.1.2 < e.2.2 then ∫ y in Ioo (yPos e.1.2) (yPos e.2.2), dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I)
      else if e.1.1 = e.2.1 ∧ e.2.2 < e.1.2 then -(∫ y in Ioo (yPos e.2.2) (yPos e.1.2), dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I))
      else 0
    obtain ⟨hbal, hE_sum, hge_hi, hge_vi, hsq_hi, hsq_vi, hdom_edge, hgreen_eq, hE_valid⟩ :=
      grid_green_and_valid hd ht hSne hF hF_c hF_rad hF_zero hφ hdxφ_c hdyφ_c hdxF_bd hg_c hg_nn hg_dom
    obtain ⟨cycles, hcyc_all, hflat_nd, hflat_eq⟩ := cycle_decomp E hbal
    have hge_nn : ∀ x y : ℝ, 0 ≤ ge_xy x y := fun x y => by dsimp only [ge_xy]; split_ifs with h; exact hg_nn _ h; exact le_rfl
    obtain ⟨MF_c, hMF_c⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hF_c
    obtain ⟨Mdx, hMdx⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hdxφ_c
    obtain ⟨Mdy, hMdy⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hdyφ_c
    have hMF_c0 : 0 ≤ MF_c := le_trans (norm_nonneg _) (hMF_c 0 (subset_closure (by simp [unitDisk])))
    have hMdx0 : 0 ≤ Mdx := le_trans (norm_nonneg _) (hMdx 0 (subset_closure (by simp [unitDisk])))
    have hMdy0 : 0 ≤ Mdy := le_trans (norm_nonneg _) (hMdy 0 (subset_closure (by simp [unitDisk])))
    -- Bounds on grid coordinates: all xPos i, yPos j ∈ [-2, 2]
    have hxPos_mem : ∀ i : ℤ, 0 ≤ i → i < nx → xPos i ∈ xSet := fun i hi0 hi1 =>
      (hxs_mem _).1 (by
        have hlt : i.toNat < xs.length := by omega
        change xs.getD i.toNat 0 ∈ xs; rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt)
    have hyPos_mem : ∀ j : ℤ, 0 ≤ j → j < ny → yPos j ∈ ySet := fun j hj0 hj1 =>
      (hys_mem _).1 (by
        have hlt : j.toNat < ys.length := by omega
        change ys.getD j.toNat 0 ∈ ys; rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt)
    -- Helper: length of a single edge equals coordinate difference
    have hlen_eq : ∀ e ∈ E, edgeLen e =
        if e.1.2 = e.2.2 then |xPos e.2.1 - xPos e.1.1| else |yPos e.2.2 - yPos e.1.2| := fun e he => by
      obtain ⟨_, _, _, _, _, _, _, _, hor⟩ := hE_valid e he
      rcases hor with ⟨hy, _⟩ | ⟨hx, _⟩
      · simp only [edgeLen, pos, gPos, hy, ite_true]
        have : (xPos e.2.1 : ℂ) + (yPos e.2.2 : ℂ) * Complex.I - ((xPos e.1.1 : ℂ) + (yPos e.2.2 : ℂ) * Complex.I) =
            ((xPos e.2.1 - xPos e.1.1 : ℝ) : ℂ) := by push_cast; ring
        rw [show gXPos S d t = xPos from rfl, show gYPos S d t = yPos from rfl, this, Complex.norm_real, Real.norm_eq_abs]
      · have hne : e.1.2 ≠ e.2.2 := by rcases ‹_› with h | h <;> omega
        simp only [edgeLen, pos, gPos, hx, hne, ite_false]
        have : (xPos e.2.1 : ℂ) + (yPos e.2.2 : ℂ) * Complex.I - ((xPos e.2.1 : ℂ) + (yPos e.1.2 : ℂ) * Complex.I) =
            ((yPos e.2.2 - yPos e.1.2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [show gXPos S d t = xPos from rfl, show gYPos S d t = yPos from rfl, this, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    -- Monotone helpers for xPos / yPos
    have hxPos_le : ∀ a b : ℤ, 0 ≤ a → a ≤ b → b < nx → xPos a ≤ xPos b := fun a b ha hab hb => by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have h1 : a.toNat < xs.length := by omega
        have h2 : b.toNat < xs.length := by omega
        have hpw := (List.pairwise_iff_getElem.1 hxs_lt a.toNat b.toNat h1 h2 (by omega)).le
        change xs.getD a.toNat 0 ≤ xs.getD b.toNat 0
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]; exact hpw
    have hyPos_le : ∀ a b : ℤ, 0 ≤ a → a ≤ b → b < ny → yPos a ≤ yPos b := fun a b ha hab hb => by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have h1 : a.toNat < ys.length := by omega
        have h2 : b.toNat < ys.length := by omega
        have hpw := (List.pairwise_iff_getElem.1 hys_lt a.toNat b.toNat h1 h2 (by omega)).le
        change ys.getD a.toNat 0 ≤ ys.getD b.toNat 0
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]; exact hpw
    have hxPos_get : ∀ (i : ℤ) (hi0 : 0 ≤ i) (hi1 : i < nx), xPos i = xs[i.toNat]'(by omega) := fun i hi0 hi1 => by
      change xs.getD i.toNat 0 = _; exact List.getD_eq_getElem _ _ (by omega)
    have hyPos_get : ∀ (j : ℤ) (hj0 : 0 ≤ j) (hj1 : j < ny), yPos j = ys[j.toNat]'(by omega) := fun j hj0 hj1 => by
      change ys.getD j.toNat 0 = _; exact List.getD_eq_getElem _ _ (by omega)
    have hinj_x_idx : ∀ a b : ℤ, 0 ≤ a → a < nx → 0 ≤ b → b < nx → xPos a = xPos b → a = b := fun a b ha0 ha1 hb0 hb1 he => by
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
      · have hlt := List.pairwise_iff_getElem.1 hxs_lt a.toNat b.toNat (by omega) (by omega) (by omega)
        rw [← hxPos_get a ha0 ha1, ← hxPos_get b hb0 hb1] at hlt; linarith
      · have hlt := List.pairwise_iff_getElem.1 hxs_lt b.toNat a.toNat (by omega) (by omega) (by omega)
        rw [← hxPos_get b hb0 hb1, ← hxPos_get a ha0 ha1] at hlt; linarith
    have hinj_y_idx : ∀ a b : ℤ, 0 ≤ a → a < ny → 0 ≤ b → b < ny → yPos a = yPos b → a = b := fun a b ha0 ha1 hb0 hb1 he => by
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
      · have hlt := List.pairwise_iff_getElem.1 hys_lt a.toNat b.toNat (by omega) (by omega) (by omega)
        rw [← hyPos_get a ha0 ha1, ← hyPos_get b hb0 hb1] at hlt; linarith
      · have hlt := List.pairwise_iff_getElem.1 hys_lt b.toNat a.toNat (by omega) (by omega) (by omega)
        rw [← hyPos_get b hb0 hb1, ← hyPos_get a ha0 ha1] at hlt; linarith
    -- Helper: sum of edgeLen over all e ∈ E ≤ 8 * S.card * d
    have hsum_len : ∑ e ∈ E, edgeLen e ≤ 8 * (S.card : ℝ) * d := by
      have hcard_line_x : ∀ j : ℤ, 0 ≤ j → j < ny →
          ∑ i ∈ Finset.Ico (0 : ℤ) (nx - 1), (if cH i j ≠ 0 then xPos (i + 1) - xPos i else 0) ≤
          ∑ p ∈ S.filter (fun p => (p.2 : ℝ) * d - t = yPos j ∨ ((p.2 : ℝ) + 1) * d + t = yPos j), 2 * d := by
        intro j hj0 hj1
        have hseg_sub : ∀ i ∈ Finset.Ico (0 : ℤ) (nx - 1), cH i j ≠ 0 →
            ∃ p ∈ S.filter (fun p => (p.2 : ℝ) * d - t = yPos j ∨ ((p.2 : ℝ) + 1) * d + t = yPos j),
              (p.1 : ℝ) * d - t ≤ xPos i ∧ xPos (i + 1) ≤ ((p.1 : ℝ) + 1) * d + t := by
          intro i hi hc
          rw [Finset.mem_Ico] at hi
          have hor : isIn i j = true ∨ isIn i (j - 1) = true := by
            by_cases h1 : isIn i j = true
            · exact Or.inl h1
            · by_cases h2 : isIn i (j - 1) = true
              · exact Or.inr h2
              · exfalso; dsimp only [cH, gCH] at hc
                rw [show gIsIn S d t i j = isIn i j from rfl, show gIsIn S d t i (j - 1) = isIn i (j - 1) from rfl,
                    ite_eq_right h1, ite_eq_right h2] at hc; norm_num at hc
          have hpick : ∀ j' : ℤ, isIn i j' = true → (j' = j ∨ j' = j - 1) →
              isIn i (if j' = j then j - 1 else j) = false →
              ∃ p ∈ S, ((p.2 : ℝ) * d - t = yPos j ∨ ((p.2 : ℝ) + 1) * d + t = yPos j) ∧
                (p.1 : ℝ) * d - t ≤ xPos i ∧ xPos (i + 1) ≤ ((p.1 : ℝ) + 1) * d + t := by
            intro j' hin' hj' hother
            obtain ⟨hi0, hi1, hj'0, hj'1, p, hp, hx1, hx2, hy1, hy2⟩ := (hisIn_iff i j').1 hin'
            refine ⟨p, hp, ?_, hx1, hx2⟩
            rcases hj' with hjj | hjj
            · rw [hjj] at hin' hj'0 hj'1 hy1 hy2 hother
              left; by_contra hne
              have hlt : (p.2 : ℝ) * d - t < yPos j := lt_of_le_of_ne hy1 hne
              have hylo : (p.2 : ℝ) * d - t ∈ ySet := by
                dsimp only [ySet, gYSet]; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨p, hp, Or.inl rfl⟩
              obtain ⟨ka, hka, hkeq⟩ := List.mem_iff_getElem.1 ((hys_mem _).2 hylo)
              have hka_eq : yPos ka = (p.2 : ℝ) * d - t := by rw [hyPos_get ka (by omega) (by omega)]; simpa using hkeq
              have hka_lt : (ka : ℤ) < j := by
                by_contra hge; push Not at hge
                linarith [hyPos_le j ka hj0 hge (by omega)]
              have hprev : (p.2 : ℝ) * d - t ≤ yPos (j - 1) := by
                rw [← hka_eq]; exact hyPos_le ka (j - 1) (by omega) (by omega) (by omega)
              have hmem_p : isIn i (j - 1) = true := (hisIn_iff i (j - 1)).2
                ⟨hi0, hi1, by omega, by omega, p, hp, hx1, hx2, hprev,
                  by rw [show j - 1 + 1 = j by omega]; linarith [hmono_y j hj0 hj'1]⟩
              simp [hmem_p] at hother
            · rw [hjj] at hin' hj'0 hj'1 hy1 hy2 hother
              right; by_contra hne
              have hlt : yPos j < ((p.2 : ℝ) + 1) * d + t :=
                lt_of_le_of_ne (by rw [show j - 1 + 1 = j by omega] at hy2; exact hy2) (Ne.symm hne)
              have hyhi : ((p.2 : ℝ) + 1) * d + t ∈ ySet := by
                dsimp only [ySet, gYSet]; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨p, hp, Or.inr rfl⟩
              obtain ⟨kb, hkb, hkeq⟩ := List.mem_iff_getElem.1 ((hys_mem _).2 hyhi)
              have hkb_eq : yPos kb = ((p.2 : ℝ) + 1) * d + t := by rw [hyPos_get kb (by omega) (by omega)]; simpa using hkeq
              have hkb_gt : j < (kb : ℤ) := by
                by_contra hle; push Not at hle
                linarith [hyPos_le kb j (by omega) hle hj1]
              have hnext : yPos (j + 1) ≤ ((p.2 : ℝ) + 1) * d + t := by
                rw [← hkb_eq]; exact hyPos_le (j + 1) kb (by omega) (by omega) (by omega)
              have hmem_p : isIn i j = true := (hisIn_iff i j).2
                ⟨hi0, hi1, hj0, by omega, p, hp, hx1, hx2,
                  by have hm := hmono_y (j - 1) hj'0 hj'1; rw [show j - 1 + 1 = j by omega] at hm; linarith [hy1], hnext⟩
              simp [hmem_p, show ¬ j - 1 = j by omega] at hother
          rcases hor with h1 | h2
          · have h2f : isIn i (j - 1) = false := by
              by_cases ht' : isIn i (j - 1) = true
              · exfalso; dsimp only [cH, gCH] at hc
                rw [show gIsIn S d t i j = isIn i j from rfl, show gIsIn S d t i (j - 1) = isIn i (j - 1) from rfl,
                    ite_eq_left h1, ite_eq_left ht'] at hc; norm_num at hc
              · exact Bool.eq_false_iff.2 ht'
            obtain ⟨p, hp, hy, hx1, hx2⟩ := hpick j h1 (Or.inl rfl) (by simpa using h2f)
            exact ⟨p, Finset.mem_filter.2 ⟨hp, hy⟩, hx1, hx2⟩
          · have h1f : isIn i j = false := by
              by_cases ht' : isIn i j = true
              · exfalso; dsimp only [cH, gCH] at hc
                rw [show gIsIn S d t i j = isIn i j from rfl, show gIsIn S d t i (j - 1) = isIn i (j - 1) from rfl,
                    ite_eq_left ht', ite_eq_left h2] at hc; norm_num at hc
              · exact Bool.eq_false_iff.2 ht'
            obtain ⟨p, hp, hy, hx1, hx2⟩ := hpick (j - 1) h2 (Or.inr rfl) (by simp [show ¬ j - 1 = j by omega]; exact h1f)
            exact ⟨p, Finset.mem_filter.2 ⟨hp, hy⟩, hx1, hx2⟩
        -- Bound sum of disjoint subintervals of ⋃_{p ∈ Sp} [(p.1)d - t, (p.1 + 1)d + t] by ∑_{p ∈ Sp} 2d
        set Sp := S.filter (fun p => (p.2 : ℝ) * d - t = yPos j ∨ ((p.2 : ℝ) + 1) * d + t = yPos j)
        have hdisj_i : Set.Pairwise (↑(Finset.Ico (0 : ℤ) (nx - 1)) : Set ℤ) fun i1 i2 =>
            Disjoint (Ioo (xPos i1) (xPos (i1 + 1))) (Ioo (xPos i2) (xPos (i2 + 1))) := by
          intro i1 h1 i2 h2 hne
          rw [Finset.mem_coe, Finset.mem_Ico] at h1 h2
          refine Set.disjoint_left.2 fun x hx1 hx2 => hne ?_
          rcases lt_or_gt_of_ne hne with h | h
          · linarith [hxPos_le (i1 + 1) i2 (by omega) (by omega) (by omega), hx1.2, hx2.1]
          · linarith [hxPos_le (i2 + 1) i1 (by omega) (by omega) (by omega), hx2.2, hx1.1]
        have hvol_L : ∑ i ∈ Finset.Ico (0 : ℤ) (nx - 1), (if cH i j ≠ 0 then xPos (i + 1) - xPos i else 0) =
            volume.real (⋃ i ∈ (Finset.Ico (0 : ℤ) (nx - 1)).filter (fun i => cH i j ≠ 0), Ioo (xPos i) (xPos (i + 1))) := by
          rw [← Finset.sum_filter, measureReal_biUnion_finset
            (hdisj_i.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) (fun _ _ => measurableSet_Ioo)
            (fun _ _ => by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_filter, Finset.mem_Ico] at hi
          rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 (hmono_x i hi.1.1 (by omega)).le)]
        rw [hvol_L]
        have hsub_U : (⋃ i ∈ (Finset.Ico (0 : ℤ) (nx - 1)).filter (fun i => cH i j ≠ 0), Ioo (xPos i) (xPos (i + 1))) ⊆
            ⋃ p ∈ Sp, Icc ((p.1 : ℝ) * d - t) (((p.1 : ℝ) + 1) * d + t) := by
          intro x hx; simp only [mem_iUnion, Finset.mem_filter] at hx ⊢
          obtain ⟨i, ⟨hi, hc⟩, hx1, hx2⟩ := hx
          obtain ⟨p, hp, h1, h2⟩ := hseg_sub i hi hc
          exact ⟨p, hp, by linarith, by linarith⟩
        have hfin_U : volume (⋃ p ∈ Sp, Icc ((p.1 : ℝ) * d - t) (((p.1 : ℝ) + 1) * d + t)) ≠ ⊤ := by
          have hlt : ∑ p ∈ Sp, volume (Icc ((p.1 : ℝ) * d - t) (((p.1 : ℝ) + 1) * d + t)) < ⊤ :=
            ENNReal.sum_lt_top.2 fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
          exact ((measure_biUnion_finset_le _ _).trans_lt hlt).ne
        calc volume.real (⋃ i ∈ (Finset.Ico (0 : ℤ) (nx - 1)).filter (fun i => cH i j ≠ 0), Ioo (xPos i) (xPos (i + 1)))
            ≤ volume.real (⋃ p ∈ Sp, Icc ((p.1 : ℝ) * d - t) (((p.1 : ℝ) + 1) * d + t)) :=
                measureReal_mono hsub_U hfin_U
          _ ≤ ∑ p ∈ Sp, volume.real (Icc ((p.1 : ℝ) * d - t) (((p.1 : ℝ) + 1) * d + t)) :=
                measureReal_biUnion_finset_le _ _
          _ ≤ ∑ _p ∈ Sp, (2 * d) := Finset.sum_le_sum fun p _ => by
                rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [ht.1])]; linarith [ht.2]
      have hcard_line_y : ∀ i : ℤ, 0 ≤ i → i < nx →
          ∑ j ∈ Finset.Ico (0 : ℤ) (ny - 1), (if cV i j ≠ 0 then yPos (j + 1) - yPos j else 0) ≤
          ∑ p ∈ S.filter (fun p => (p.1 : ℝ) * d - t = xPos i ∨ ((p.1 : ℝ) + 1) * d + t = xPos i), 2 * d := by
        intro i hi0 hi1
        have hseg_sub : ∀ j ∈ Finset.Ico (0 : ℤ) (ny - 1), cV i j ≠ 0 →
            ∃ p ∈ S.filter (fun p => (p.1 : ℝ) * d - t = xPos i ∨ ((p.1 : ℝ) + 1) * d + t = xPos i),
              (p.2 : ℝ) * d - t ≤ yPos j ∧ yPos (j + 1) ≤ ((p.2 : ℝ) + 1) * d + t := by
          intro j hj hc
          rw [Finset.mem_Ico] at hj
          have hor : isIn i j = true ∨ isIn (i - 1) j = true := by
            by_cases h1 : isIn i j = true
            · exact Or.inl h1
            · by_cases h2 : isIn (i - 1) j = true
              · exact Or.inr h2
              · exfalso; dsimp only [cV, gCV] at hc
                rw [show gIsIn S d t (i - 1) j = isIn (i - 1) j from rfl, show gIsIn S d t i j = isIn i j from rfl,
                    ite_eq_right h2, ite_eq_right h1] at hc; norm_num at hc
          have hpick : ∀ i' : ℤ, isIn i' j = true → (i' = i ∨ i' = i - 1) →
              isIn (if i' = i then i - 1 else i) j = false →
              ∃ p ∈ S, ((p.1 : ℝ) * d - t = xPos i ∨ ((p.1 : ℝ) + 1) * d + t = xPos i) ∧
                (p.2 : ℝ) * d - t ≤ yPos j ∧ yPos (j + 1) ≤ ((p.2 : ℝ) + 1) * d + t := by
            intro i' hin' hi' hother
            obtain ⟨hi'0, hi'1, hj0, hj1, p, hp, hx1, hx2, hy1, hy2⟩ := (hisIn_iff i' j).1 hin'
            refine ⟨p, hp, ?_, hy1, hy2⟩
            rcases hi' with hii | hii
            · rw [hii] at hin' hi'0 hi'1 hx1 hx2 hother
              left; by_contra hne
              have hlt : (p.1 : ℝ) * d - t < xPos i := lt_of_le_of_ne hx1 hne
              have hxlo : (p.1 : ℝ) * d - t ∈ xSet := by
                dsimp only [xSet, gXSet]; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨p, hp, Or.inl rfl⟩
              obtain ⟨ka, hka, hkeq⟩ := List.mem_iff_getElem.1 ((hxs_mem _).2 hxlo)
              have hka_eq : xPos ka = (p.1 : ℝ) * d - t := by rw [hxPos_get ka (by omega) (by omega)]; simpa using hkeq
              have hka_lt : (ka : ℤ) < i := by
                by_contra hge; push Not at hge
                linarith [hxPos_le i ka hi0 hge (by omega)]
              have hprev : (p.1 : ℝ) * d - t ≤ xPos (i - 1) := by
                rw [← hka_eq]; exact hxPos_le ka (i - 1) (by omega) (by omega) (by omega)
              have hmem_p : isIn (i - 1) j = true := (hisIn_iff (i - 1) j).2
                ⟨by omega, by omega, hj0, hj1, p, hp, hprev,
                  by rw [show i - 1 + 1 = i by omega]; linarith [hmono_x i hi0 hi'1], hy1, hy2⟩
              simp [hmem_p] at hother
            · rw [hii] at hin' hi'0 hi'1 hx1 hx2 hother
              right; by_contra hne
              have hlt : xPos i < ((p.1 : ℝ) + 1) * d + t :=
                lt_of_le_of_ne (by rw [show i - 1 + 1 = i by omega] at hx2; exact hx2) (Ne.symm hne)
              have hxhi : ((p.1 : ℝ) + 1) * d + t ∈ xSet := by
                dsimp only [xSet, gXSet]; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨p, hp, Or.inr rfl⟩
              obtain ⟨kb, hkb, hkeq⟩ := List.mem_iff_getElem.1 ((hxs_mem _).2 hxhi)
              have hkb_eq : xPos kb = ((p.1 : ℝ) + 1) * d + t := by rw [hxPos_get kb (by omega) (by omega)]; simpa using hkeq
              have hkb_gt : i < (kb : ℤ) := by
                by_contra hle; push Not at hle
                linarith [hxPos_le kb i (by omega) hle hi1]
              have hnext : xPos (i + 1) ≤ ((p.1 : ℝ) + 1) * d + t := by
                rw [← hkb_eq]; exact hxPos_le (i + 1) kb (by omega) (by omega) (by omega)
              have hmem_p : isIn i j = true := (hisIn_iff i j).2
                ⟨hi0, by omega, hj0, hj1, p, hp,
                  by have hm := hmono_x (i - 1) hi'0 hi'1; rw [show i - 1 + 1 = i by omega] at hm; linarith [hx1], hnext, hy1, hy2⟩
              simp [hmem_p, show ¬ i - 1 = i by omega] at hother
          rcases hor with h1 | h2
          · have h2f : isIn (i - 1) j = false := by
              by_cases ht' : isIn (i - 1) j = true
              · exfalso; dsimp only [cV, gCV] at hc
                rw [show gIsIn S d t (i - 1) j = isIn (i - 1) j from rfl, show gIsIn S d t i j = isIn i j from rfl,
                    ite_eq_left ht', ite_eq_left h1] at hc; norm_num at hc
              · exact Bool.eq_false_iff.2 ht'
            obtain ⟨p, hp, hx, hy1, hy2⟩ := hpick i h1 (Or.inl rfl) (by simpa using h2f)
            exact ⟨p, Finset.mem_filter.2 ⟨hp, hx⟩, hy1, hy2⟩
          · have h1f : isIn i j = false := by
              by_cases ht' : isIn i j = true
              · exfalso; dsimp only [cV, gCV] at hc
                rw [show gIsIn S d t (i - 1) j = isIn (i - 1) j from rfl, show gIsIn S d t i j = isIn i j from rfl,
                    ite_eq_left h2, ite_eq_left ht'] at hc; norm_num at hc
              · exact Bool.eq_false_iff.2 ht'
            obtain ⟨p, hp, hx, hy1, hy2⟩ := hpick (i - 1) h2 (Or.inr rfl) (by simp [show ¬ i - 1 = i by omega]; exact h1f)
            exact ⟨p, Finset.mem_filter.2 ⟨hp, hx⟩, hy1, hy2⟩
        set Sp := S.filter (fun p => (p.1 : ℝ) * d - t = xPos i ∨ ((p.1 : ℝ) + 1) * d + t = xPos i)
        have hdisj_j : Set.Pairwise (↑(Finset.Ico (0 : ℤ) (ny - 1)) : Set ℤ) fun j1 j2 =>
            Disjoint (Ioo (yPos j1) (yPos (j1 + 1))) (Ioo (yPos j2) (yPos (j2 + 1))) := by
          intro j1 h1 j2 h2 hne
          rw [Finset.mem_coe, Finset.mem_Ico] at h1 h2
          refine Set.disjoint_left.2 fun y hy1 hy2 => hne ?_
          rcases lt_or_gt_of_ne hne with h | h
          · linarith [hyPos_le (j1 + 1) j2 (by omega) (by omega) (by omega), hy1.2, hy2.1]
          · linarith [hyPos_le (j2 + 1) j1 (by omega) (by omega) (by omega), hy2.2, hy1.1]
        have hvol_L : ∑ j ∈ Finset.Ico (0 : ℤ) (ny - 1), (if cV i j ≠ 0 then yPos (j + 1) - yPos j else 0) =
            volume.real (⋃ j ∈ (Finset.Ico (0 : ℤ) (ny - 1)).filter (fun j => cV i j ≠ 0), Ioo (yPos j) (yPos (j + 1))) := by
          rw [← Finset.sum_filter, measureReal_biUnion_finset
            (hdisj_j.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) (fun _ _ => measurableSet_Ioo)
            (fun _ _ => by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_filter, Finset.mem_Ico] at hj
          rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 (hmono_y j hj.1.1 (by omega)).le)]
        rw [hvol_L]
        have hsub_U : (⋃ j ∈ (Finset.Ico (0 : ℤ) (ny - 1)).filter (fun j => cV i j ≠ 0), Ioo (yPos j) (yPos (j + 1))) ⊆
            ⋃ p ∈ Sp, Icc ((p.2 : ℝ) * d - t) (((p.2 : ℝ) + 1) * d + t) := by
          intro y hy; simp only [mem_iUnion, Finset.mem_filter] at hy ⊢
          obtain ⟨j, ⟨hj, hc⟩, hy1, hy2⟩ := hy
          obtain ⟨p, hp, h1, h2⟩ := hseg_sub j hj hc
          exact ⟨p, hp, by linarith, by linarith⟩
        have hfin_U : volume (⋃ p ∈ Sp, Icc ((p.2 : ℝ) * d - t) (((p.2 : ℝ) + 1) * d + t)) ≠ ⊤ := by
          have hlt : ∑ p ∈ Sp, volume (Icc ((p.2 : ℝ) * d - t) (((p.2 : ℝ) + 1) * d + t)) < ⊤ :=
            ENNReal.sum_lt_top.2 fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
          exact ((measure_biUnion_finset_le _ _).trans_lt hlt).ne
        calc volume.real (⋃ j ∈ (Finset.Ico (0 : ℤ) (ny - 1)).filter (fun j => cV i j ≠ 0), Ioo (yPos j) (yPos (j + 1)))
            ≤ volume.real (⋃ p ∈ Sp, Icc ((p.2 : ℝ) * d - t) (((p.2 : ℝ) + 1) * d + t)) :=
                measureReal_mono hsub_U hfin_U
          _ ≤ ∑ p ∈ Sp, volume.real (Icc ((p.2 : ℝ) * d - t) (((p.2 : ℝ) + 1) * d + t)) :=
                measureReal_biUnion_finset_le _ _
          _ ≤ ∑ _p ∈ Sp, (2 * d) := Finset.sum_le_sum fun p _ => by
                rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [ht.1])]; linarith [ht.2]
      rw [hE_sum edgeLen]
      have hH_le : ∑ q ∈ cells, (if cH q.1 q.2 = 1 then edgeLen (q, (q.1 + 1, q.2))
          else if cH q.1 q.2 = -1 then edgeLen ((q.1 + 1, q.2), q) else 0) ≤ 4 * (S.card : ℝ) * d := by
        have hrew : ∑ q ∈ cells, (if cH q.1 q.2 = 1 then edgeLen (q, (q.1 + 1, q.2))
            else if cH q.1 q.2 = -1 then edgeLen ((q.1 + 1, q.2), q) else 0) =
            ∑ j ∈ Finset.Ico (0 : ℤ) ny, ∑ i ∈ Finset.Ico (0 : ℤ) (nx - 1),
              (if cH i j ≠ 0 then xPos (i + 1) - xPos i else 0) := by
          rw [show cells = Finset.Ico (0 : ℤ) nx ×ˢ Finset.Ico (0 : ℤ) ny from rfl, Finset.sum_product_right]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          dsimp only
          have hsub : ∑ i ∈ Finset.Ico (0 : ℤ) (nx - 1),
              (if cH i j = 1 then edgeLen ((i, j), (i + 1, j))
               else if cH i j = -1 then edgeLen ((i + 1, j), (i, j)) else 0) =
              ∑ i ∈ Finset.Ico (0 : ℤ) nx,
              (if cH i j = 1 then edgeLen ((i, j), (i + 1, j))
               else if cH i j = -1 then edgeLen ((i + 1, j), (i, j)) else 0) :=
            Finset.sum_subset (Finset.Ico_subset_Ico_right (show (nx : ℤ) - 1 ≤ nx by omega)) fun i hi hni => by
              rw [Finset.mem_Ico] at hi hni
              have h1 : isIn i j = false := Bool.eq_false_iff.2 fun h => by have := (hisIn_iff i j).1 h; omega
              have h2 : isIn i (j - 1) = false := Bool.eq_false_iff.2 fun h => by have := (hisIn_iff i (j - 1)).1 h; omega
              simp only [cH, gCH, show gIsIn S d t = isIn from rfl, h1, h2]; norm_num
          rw [← hsub]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Ico] at hi
          have hm := hmono_x i hi.1 (by omega)
          have h1 : edgeLen ((i, j), (i + 1, j)) = xPos (i + 1) - xPos i := by
            have : (xPos (i + 1) : ℂ) + (yPos j : ℂ) * Complex.I - ((xPos i : ℂ) + (yPos j : ℂ) * Complex.I) =
                ((xPos (i + 1) - xPos i : ℝ) : ℂ) := by push_cast; ring
            simp only [edgeLen, pos, gPos, show gXPos S d t = xPos from rfl, show gYPos S d t = yPos from rfl,
              this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hm)]
          have h2 : edgeLen ((i + 1, j), (i, j)) = xPos (i + 1) - xPos i := by
            have : (xPos i : ℂ) + (yPos j : ℂ) * Complex.I - ((xPos (i + 1) : ℂ) + (yPos j : ℂ) * Complex.I) =
                ((xPos i - xPos (i + 1) : ℝ) : ℂ) := by push_cast; ring
            simp only [edgeLen, pos, gPos, show gXPos S d t = xPos from rfl, show gYPos S d t = yPos from rfl,
              this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.2 hm)]; ring
          have hbd : cH i j = 1 ∨ cH i j = -1 ∨ cH i j = 0 := by
            simp only [cH, gCH, show gIsIn S d t = isIn from rfl]; cases isIn i j <;> cases isIn i (j - 1) <;> norm_num
          rcases hbd with hc | hc | hc <;> simp [hc, h1, h2]
        rw [hrew]
        calc ∑ j ∈ Finset.Ico (0 : ℤ) ny, ∑ i ∈ Finset.Ico (0 : ℤ) (nx - 1), (if cH i j ≠ 0 then xPos (i + 1) - xPos i else 0)
            ≤ ∑ j ∈ Finset.Ico (0 : ℤ) ny, ∑ p ∈ S.filter (fun p => (p.2 : ℝ) * d - t = yPos j ∨ ((p.2 : ℝ) + 1) * d + t = yPos j), 2 * d :=
                Finset.sum_le_sum fun j hj => hcard_line_x j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
          _ = ∑ p ∈ S, ∑ j ∈ (Finset.Ico (0 : ℤ) ny).filter (fun j => (p.2 : ℝ) * d - t = yPos j ∨ ((p.2 : ℝ) + 1) * d + t = yPos j), 2 * d := by
                simp_rw [Finset.sum_filter]; exact Finset.sum_comm
          _ ≤ ∑ _p ∈ S, (4 * d) := Finset.sum_le_sum fun p _ => by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hcard2 : ((Finset.Ico (0 : ℤ) ny).filter (fun j => (p.2 : ℝ) * d - t = yPos j ∨ ((p.2 : ℝ) + 1) * d + t = yPos j)).card ≤ 2 := by
                  have hf : (Finset.Ico (0 : ℤ) ny).filter (fun j => (p.2 : ℝ) * d - t = yPos j ∨ ((p.2 : ℝ) + 1) * d + t = yPos j) ⊆
                      ((Finset.Ico (0 : ℤ) ny).filter fun j => (p.2 : ℝ) * d - t = yPos j) ∪
                      ((Finset.Ico (0 : ℤ) ny).filter fun j => ((p.2 : ℝ) + 1) * d + t = yPos j) := by
                    intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
                    exact hj.2.elim (fun h => Or.inl ⟨hj.1, h⟩) (fun h => Or.inr ⟨hj.1, h⟩)
                  have hc1 : ((Finset.Ico (0 : ℤ) ny).filter fun j => (p.2 : ℝ) * d - t = yPos j).card ≤ 1 :=
                    Finset.card_le_one.2 fun a ha b hb => hinj_y_idx a b (Finset.mem_Ico.1 (Finset.mem_filter.1 ha).1).1 (Finset.mem_Ico.1 (Finset.mem_filter.1 ha).1).2
                      (Finset.mem_Ico.1 (Finset.mem_filter.1 hb).1).1 (Finset.mem_Ico.1 (Finset.mem_filter.1 hb).1).2
                      ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
                  have hc2 : ((Finset.Ico (0 : ℤ) ny).filter fun j => ((p.2 : ℝ) + 1) * d + t = yPos j).card ≤ 1 :=
                    Finset.card_le_one.2 fun a ha b hb => hinj_y_idx a b (Finset.mem_Ico.1 (Finset.mem_filter.1 ha).1).1 (Finset.mem_Ico.1 (Finset.mem_filter.1 ha).1).2
                      (Finset.mem_Ico.1 (Finset.mem_filter.1 hb).1).1 (Finset.mem_Ico.1 (Finset.mem_filter.1 hb).1).2
                      ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
                  exact (Finset.card_le_card hf).trans ((Finset.card_union_le _ _).trans (by omega))
                have hcr : (((Finset.Ico (0 : ℤ) ny).filter (fun j => (p.2 : ℝ) * d - t = yPos j ∨ ((p.2 : ℝ) + 1) * d + t = yPos j)).card : ℝ) ≤ 2 := by
                  exact_mod_cast hcard2
                nlinarith [hcr, hd.le]
          _ = 4 * (S.card : ℝ) * d := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hV_le : ∑ q ∈ cells, (if cV q.1 q.2 = 1 then edgeLen (q, (q.1, q.2 + 1))
          else if cV q.1 q.2 = -1 then edgeLen ((q.1, q.2 + 1), q) else 0) ≤ 4 * (S.card : ℝ) * d := by
        have hrew : ∑ q ∈ cells, (if cV q.1 q.2 = 1 then edgeLen (q, (q.1, q.2 + 1))
            else if cV q.1 q.2 = -1 then edgeLen ((q.1, q.2 + 1), q) else 0) =
            ∑ i ∈ Finset.Ico (0 : ℤ) nx, ∑ j ∈ Finset.Ico (0 : ℤ) (ny - 1),
              (if cV i j ≠ 0 then yPos (j + 1) - yPos j else 0) := by
          rw [show cells = Finset.Ico (0 : ℤ) nx ×ˢ Finset.Ico (0 : ℤ) ny from rfl, Finset.sum_product]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Ico] at hi
          dsimp only
          have hsub : ∑ j ∈ Finset.Ico (0 : ℤ) (ny - 1),
              (if cV i j = 1 then edgeLen ((i, j), (i, j + 1))
               else if cV i j = -1 then edgeLen ((i, j + 1), (i, j)) else 0) =
              ∑ j ∈ Finset.Ico (0 : ℤ) ny,
              (if cV i j = 1 then edgeLen ((i, j), (i, j + 1))
               else if cV i j = -1 then edgeLen ((i, j + 1), (i, j)) else 0) :=
            Finset.sum_subset (Finset.Ico_subset_Ico_right (show (ny : ℤ) - 1 ≤ ny by omega)) fun j hj hnj => by
              rw [Finset.mem_Ico] at hj hnj
              have h1 : isIn (i - 1) j = false := Bool.eq_false_iff.2 fun h => by have := (hisIn_iff (i - 1) j).1 h; omega
              have h2 : isIn i j = false := Bool.eq_false_iff.2 fun h => by have := (hisIn_iff i j).1 h; omega
              simp only [cV, gCV, show gIsIn S d t = isIn from rfl, h1, h2]; norm_num
          rw [← hsub]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          have hm := hmono_y j hj.1 (by omega)
          have h1 : edgeLen ((i, j), (i, j + 1)) = yPos (j + 1) - yPos j := by
            have : (xPos i : ℂ) + (yPos (j + 1) : ℂ) * Complex.I - ((xPos i : ℂ) + (yPos j : ℂ) * Complex.I) =
                ((yPos (j + 1) - yPos j : ℝ) : ℂ) * Complex.I := by push_cast; ring
            simp only [edgeLen, pos, gPos, show gXPos S d t = xPos from rfl, show gYPos S d t = yPos from rfl,
              this, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos (sub_pos.2 hm)]
          have h2 : edgeLen ((i, j + 1), (i, j)) = yPos (j + 1) - yPos j := by
            have : (xPos i : ℂ) + (yPos j : ℂ) * Complex.I - ((xPos i : ℂ) + (yPos (j + 1) : ℂ) * Complex.I) =
                ((yPos j - yPos (j + 1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            simp only [edgeLen, pos, gPos, show gXPos S d t = xPos from rfl, show gYPos S d t = yPos from rfl,
              this, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_neg (sub_neg.2 hm)]; ring
          have hbd : cV i j = 1 ∨ cV i j = -1 ∨ cV i j = 0 := by
            simp only [cV, gCV, show gIsIn S d t = isIn from rfl]; cases isIn (i - 1) j <;> cases isIn i j <;> norm_num
          rcases hbd with hc | hc | hc <;> simp [hc, h1, h2]
        rw [hrew]
        calc ∑ i ∈ Finset.Ico (0 : ℤ) nx, ∑ j ∈ Finset.Ico (0 : ℤ) (ny - 1), (if cV i j ≠ 0 then yPos (j + 1) - yPos j else 0)
            ≤ ∑ i ∈ Finset.Ico (0 : ℤ) nx, ∑ p ∈ S.filter (fun p => (p.1 : ℝ) * d - t = xPos i ∨ ((p.1 : ℝ) + 1) * d + t = xPos i), 2 * d :=
                Finset.sum_le_sum fun i hi => hcard_line_y i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2
          _ = ∑ p ∈ S, ∑ i ∈ (Finset.Ico (0 : ℤ) nx).filter (fun i => (p.1 : ℝ) * d - t = xPos i ∨ ((p.1 : ℝ) + 1) * d + t = xPos i), 2 * d := by
                simp_rw [Finset.sum_filter]; exact Finset.sum_comm
          _ ≤ ∑ _p ∈ S, (4 * d) := Finset.sum_le_sum fun p _ => by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hf : (Finset.Ico (0 : ℤ) nx).filter (fun i => (p.1 : ℝ) * d - t = xPos i ∨ ((p.1 : ℝ) + 1) * d + t = xPos i) ⊆
                    ((Finset.Ico (0 : ℤ) nx).filter fun i => (p.1 : ℝ) * d - t = xPos i) ∪
                    ((Finset.Ico (0 : ℤ) nx).filter fun i => ((p.1 : ℝ) + 1) * d + t = xPos i) := by
                  intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
                  exact hi.2.elim (fun h => Or.inl ⟨hi.1, h⟩) (fun h => Or.inr ⟨hi.1, h⟩)
                have hc1 : ((Finset.Ico (0 : ℤ) nx).filter fun i => (p.1 : ℝ) * d - t = xPos i).card ≤ 1 :=
                  Finset.card_le_one.2 fun a ha b hb => hinj_x_idx a b (Finset.mem_Ico.1 (Finset.mem_filter.1 ha).1).1 (Finset.mem_Ico.1 (Finset.mem_filter.1 ha).1).2
                    (Finset.mem_Ico.1 (Finset.mem_filter.1 hb).1).1 (Finset.mem_Ico.1 (Finset.mem_filter.1 hb).1).2
                    ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
                have hc2 : ((Finset.Ico (0 : ℤ) nx).filter fun i => ((p.1 : ℝ) + 1) * d + t = xPos i).card ≤ 1 :=
                  Finset.card_le_one.2 fun a ha b hb => hinj_x_idx a b (Finset.mem_Ico.1 (Finset.mem_filter.1 ha).1).1 (Finset.mem_Ico.1 (Finset.mem_filter.1 ha).1).2
                    (Finset.mem_Ico.1 (Finset.mem_filter.1 hb).1).1 (Finset.mem_Ico.1 (Finset.mem_filter.1 hb).1).2
                    ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
                have hcard2 : ((Finset.Ico (0 : ℤ) nx).filter (fun i => (p.1 : ℝ) * d - t = xPos i ∨ ((p.1 : ℝ) + 1) * d + t = xPos i)).card ≤ 2 := by
                  have hcu := Finset.card_union_le
                    ((Finset.Ico (0 : ℤ) nx).filter fun i => (p.1 : ℝ) * d - t = xPos i)
                    ((Finset.Ico (0 : ℤ) nx).filter fun i => ((p.1 : ℝ) + 1) * d + t = xPos i)
                  exact (Finset.card_le_card hf).trans (hcu.trans (by omega))
                have hcr : (((Finset.Ico (0 : ℤ) nx).filter (fun i => (p.1 : ℝ) * d - t = xPos i ∨ ((p.1 : ℝ) + 1) * d + t = xPos i)).card : ℝ) ≤ 2 := by
                  exact_mod_cast hcard2
                nlinarith [hcr, hd.le]
          _ = 4 * (S.card : ℝ) * d := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      linarith
    -- Helper: sum of edgeG over all e ∈ E ≤ (4 / d) * ∫_D g
    have hsum_G : ∑ e ∈ E, edgeG e ≤ (4 / d) * ∫ z in unitDisk, g z := by
      have hsub_line_x : ∀ j : ℤ, 0 ≤ j → j < ny →
          ∃ k ∈ Finset.Icc (-(M_int : ℤ)) M_int,
            yPos j = (k : ℝ) * d - t ∨ yPos j = (k : ℝ) * d + t := fun j hj0 hj1 => by
        have hm := hyPos_mem j hj0 hj1
        dsimp only [ySet, gYSet] at hm
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with ⟨p, hp, he | he⟩
        · have hbd := (hS_bd p hp).2
          have habs : |(p.2 : ℝ)| ≤ 2 / d := by rw [abs_mul, abs_of_pos hd] at hbd; exact (le_div_iff₀ hd).2 hbd
          have hM : |p.2| ≤ (M_int : ℤ) := by
            have : ((|p.2| : ℤ) : ℝ) ≤ (M_int : ℝ) := by
              rw [Int.cast_abs]; calc |(p.2 : ℝ)| ≤ 2 / d := habs
                _ ≤ 4 / d := div_le_div_of_nonneg_right (by norm_num) hd.le
                _ ≤ Nat.ceil (4 / d) := Nat.le_ceil _
                _ ≤ M_int := by exact_mod_cast (by dsimp only [M_int]; omega)
            exact_mod_cast this
          exact ⟨p.2, Finset.mem_Icc.2 (abs_le.1 hM), Or.inl he⟩
        · have hbd := (hS_bd p hp).2
          have habs : |(p.2 : ℝ)| ≤ 2 / d := by rw [abs_mul, abs_of_pos hd] at hbd; exact (le_div_iff₀ hd).2 hbd
          have hM : |p.2 + 1| ≤ (M_int : ℤ) := by
            have : ((|p.2 + 1| : ℤ) : ℝ) ≤ (M_int : ℝ) := by
              rw [Int.cast_abs, Int.cast_add, Int.cast_one]
              calc |(p.2 : ℝ) + 1| ≤ |(p.2 : ℝ)| + 1 := abs_add_le _ _
                _ ≤ 2 / d + 1 := by linarith
                _ ≤ 4 / d + 4 := by linarith [div_le_div_of_nonneg_right (show (2 : ℝ) ≤ 4 by norm_num) hd.le]
                _ ≤ Nat.ceil (4 / d) + 4 := by linarith [Nat.le_ceil (4 / d)]
                _ = M_int := by push_cast [M_int]; ring
            exact_mod_cast this
          exact ⟨p.2 + 1, Finset.mem_Icc.2 (abs_le.1 hM), Or.inr (by rw [he]; push_cast; ring)⟩
      have hsub_line_y : ∀ i : ℤ, 0 ≤ i → i < nx →
          ∃ k ∈ Finset.Icc (-(M_int : ℤ)) M_int,
            xPos i = (k : ℝ) * d - t ∨ xPos i = (k : ℝ) * d + t := fun i hi0 hi1 => by
        have hm := hxPos_mem i hi0 hi1
        dsimp only [xSet, gXSet] at hm
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with ⟨p, hp, he | he⟩
        · have hbd := (hS_bd p hp).1
          have habs : |(p.1 : ℝ)| ≤ 2 / d := by rw [abs_mul, abs_of_pos hd] at hbd; exact (le_div_iff₀ hd).2 hbd
          have hM : |p.1| ≤ (M_int : ℤ) := by
            have : ((|p.1| : ℤ) : ℝ) ≤ (M_int : ℝ) := by
              rw [Int.cast_abs]; calc |(p.1 : ℝ)| ≤ 2 / d := habs
                _ ≤ 4 / d := div_le_div_of_nonneg_right (by norm_num) hd.le
                _ ≤ Nat.ceil (4 / d) := Nat.le_ceil _
                _ ≤ M_int := by exact_mod_cast (by dsimp only [M_int]; omega)
            exact_mod_cast this
          exact ⟨p.1, Finset.mem_Icc.2 (abs_le.1 hM), Or.inl he⟩
        · have hbd := (hS_bd p hp).1
          have habs : |(p.1 : ℝ)| ≤ 2 / d := by rw [abs_mul, abs_of_pos hd] at hbd; exact (le_div_iff₀ hd).2 hbd
          have hM : |p.1 + 1| ≤ (M_int : ℤ) := by
            have : ((|p.1 + 1| : ℤ) : ℝ) ≤ (M_int : ℝ) := by
              rw [Int.cast_abs, Int.cast_add, Int.cast_one]
              calc |(p.1 : ℝ) + 1| ≤ |(p.1 : ℝ)| + 1 := abs_add_le _ _
                _ ≤ 2 / d + 1 := by linarith
                _ ≤ 4 / d + 4 := by linarith [div_le_div_of_nonneg_right (show (2 : ℝ) ≤ 4 by norm_num) hd.le]
                _ ≤ Nat.ceil (4 / d) + 4 := by linarith [Nat.le_ceil (4 / d)]
                _ = M_int := by push_cast [M_int]; ring
            exact_mod_cast this
          exact ⟨p.1 + 1, Finset.mem_Icc.2 (abs_le.1 hM), Or.inr (by rw [he]; push_cast; ring)⟩
      have hrow_le : ∀ j : ℤ, 0 ≤ j → j < ny →
          ∑ i ∈ Finset.Ico (0 : ℤ) (nx - 1), (if cH i j ≠ 0 then ∫ x in Ioo (xPos i) (xPos (i + 1)), ge_xy x (yPos j) else 0) ≤
          ∫ x in Icc (-2 : ℝ) 2, ge_xy x (yPos j) := fun j _ _ =>
        line_sum_le_Icc (f := fun x => ge_xy x (yPos j)) (p := xPos) (c := fun i => cH i j) (n := nx)
          (fun x => hge_nn x (yPos j))
          (fun a b => hge_hi a b (yPos j))
          (fun x hx => by
            dsimp only [ge_xy]; rw [ite_eq_right fun hm => by
              rw [unitDisk, mem_ball_zero_iff] at hm
              have := Complex.abs_re_le_norm ((x : ℂ) + (yPos j : ℂ) * Complex.I)
              simp at this; exact hx (abs_le.1 (by linarith))])
          hxPos_le
      have hcol_le : ∀ i : ℤ, 0 ≤ i → i < nx →
          ∑ j ∈ Finset.Ico (0 : ℤ) (ny - 1), (if cV i j ≠ 0 then ∫ y in Ioo (yPos j) (yPos (j + 1)), ge_xy (xPos i) y else 0) ≤
          ∫ y in Icc (-2 : ℝ) 2, ge_xy (xPos i) y := fun i _ _ =>
        line_sum_le_Icc (f := fun y => ge_xy (xPos i) y) (p := yPos) (c := fun j => cV i j) (n := ny)
          (fun y => hge_nn (xPos i) y)
          (fun a b => hge_vi a b (xPos i))
          (fun y hy => by
            dsimp only [ge_xy]; rw [ite_eq_right fun hm => by
              rw [unitDisk, mem_ball_zero_iff] at hm
              have := Complex.abs_im_le_norm ((xPos i : ℂ) + (y : ℂ) * Complex.I)
              simp at this; exact hy (abs_le.1 (by linarith))])
          hyPos_le
      -- Map distinct yPos j into the disjoint set of line values {(k, false/true)} bounded by hline_bd!
      have hinj_y : Set.InjOn yPos (Finset.Ico (0 : ℤ) ny) := fun a ha b hb he => by
        rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; exact hinj_y_idx a b ha.1 ha.2 hb.1 hb.2 he
      have hinj_x : Set.InjOn xPos (Finset.Ico (0 : ℤ) nx) := fun a ha b hb he => by
        rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; exact hinj_x_idx a b ha.1 ha.2 hb.1 hb.2 he
      set yVals : Finset ℝ := (Finset.Icc (-(M_int : ℤ)) M_int).biUnion fun k => {(k : ℝ) * d - t, (k : ℝ) * d + t}
      have hsub_yV : (Finset.Ico (0 : ℤ) ny).image yPos ⊆ yVals := fun r hr => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨k, hk, h1 | h2⟩ := hsub_line_x j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
        · exact Finset.mem_biUnion.2 ⟨k, hk, by simp [h1]⟩
        · exact Finset.mem_biUnion.2 ⟨k, hk, by simp [h2]⟩
      have hsub_xV : (Finset.Ico (0 : ℤ) nx).image xPos ⊆ yVals := fun r hr => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨k, hk, h1 | h2⟩ := hsub_line_y i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2
        · exact Finset.mem_biUnion.2 ⟨k, hk, by simp [h1]⟩
        · exact Finset.mem_biUnion.2 ⟨k, hk, by simp [h2]⟩
      have hdisj_lines : Set.Pairwise (↑(Finset.Icc (-(M_int : ℤ)) M_int) : Set ℤ) fun k1 k2 =>
          Disjoint ({(k1 : ℝ) * d - t, (k1 : ℝ) * d + t} : Finset ℝ) {(k2 : ℝ) * d - t, (k2 : ℝ) * d + t} := by
        intro k1 _ k2 _ hne
        refine Finset.disjoint_left.2 fun r h1 h2 => hne ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with he | he
        · exact_mod_cast (mul_right_cancel₀ hd.ne' (by linarith : (k1 : ℝ) * d = (k2 : ℝ) * d))
        · have : ((k1 - k2 : ℤ) : ℝ) * d = 2 * t := by push_cast; linarith
          have h1 : 0 < (k1 - k2 : ℤ) := by
            have : (0 : ℝ) < ((k1 - k2 : ℤ) : ℝ) := by nlinarith [ht.1]
            exact_mod_cast this
          have : (1 : ℝ) ≤ ((k1 - k2 : ℤ) : ℝ) := by exact_mod_cast h1
          nlinarith [ht.2]
        · have : ((k2 - k1 : ℤ) : ℝ) * d = 2 * t := by push_cast; linarith
          have h1 : 0 < (k2 - k1 : ℤ) := by
            have : (0 : ℝ) < ((k2 - k1 : ℤ) : ℝ) := by nlinarith [ht.1]
            exact_mod_cast this
          have : (1 : ℝ) ≤ ((k2 - k1 : ℤ) : ℝ) := by exact_mod_cast h1
          nlinarith [ht.2]
        · exact_mod_cast (mul_right_cancel₀ hd.ne' (by linarith : (k1 : ℝ) * d = (k2 : ℝ) * d))
      rw [hE_sum edgeG]
      have hH_rew : ∑ q ∈ cells, (if cH q.1 q.2 = 1 then edgeG (q, (q.1 + 1, q.2))
          else if cH q.1 q.2 = -1 then edgeG ((q.1 + 1, q.2), q) else 0) =
          ∑ j ∈ Finset.Ico (0 : ℤ) ny, ∑ i ∈ Finset.Ico (0 : ℤ) (nx - 1),
            (if cH i j ≠ 0 then ∫ x in Ioo (xPos i) (xPos (i + 1)), ge_xy x (yPos j) else 0) := by
        rw [show cells = Finset.Ico (0 : ℤ) nx ×ˢ Finset.Ico (0 : ℤ) ny from rfl, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        dsimp only
        have hsub : ∑ i ∈ Finset.Ico (0 : ℤ) (nx - 1),
            (if cH i j = 1 then edgeG ((i, j), (i + 1, j))
             else if cH i j = -1 then edgeG ((i + 1, j), (i, j)) else 0) =
            ∑ i ∈ Finset.Ico (0 : ℤ) nx,
            (if cH i j = 1 then edgeG ((i, j), (i + 1, j))
             else if cH i j = -1 then edgeG ((i + 1, j), (i, j)) else 0) :=
          Finset.sum_subset (Finset.Ico_subset_Ico_right (show (nx : ℤ) - 1 ≤ nx by omega)) fun i hi hni => by
            rw [Finset.mem_Ico] at hi hni
            have h1 : isIn i j = false := Bool.eq_false_iff.2 fun h => by have := (hisIn_iff i j).1 h; omega
            have h2 : isIn i (j - 1) = false := Bool.eq_false_iff.2 fun h => by have := (hisIn_iff i (j - 1)).1 h; omega
            simp only [cH, gCH, show gIsIn S d t = isIn from rfl, h1, h2]; norm_num
        rw [← hsub]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hbd : cH i j = 1 ∨ cH i j = -1 ∨ cH i j = 0 := by
          simp only [cH, gCH, show gIsIn S d t = isIn from rfl]; cases isIn i j <;> cases isIn i (j - 1) <;> norm_num
        rcases hbd with hc | hc | hc <;> simp [hc, edgeG, show i < i + 1 by omega, show ¬ i + 1 < i by omega]
      have hV_rew : ∑ q ∈ cells, (if cV q.1 q.2 = 1 then edgeG (q, (q.1, q.2 + 1))
          else if cV q.1 q.2 = -1 then edgeG ((q.1, q.2 + 1), q) else 0) =
          ∑ i ∈ Finset.Ico (0 : ℤ) nx, ∑ j ∈ Finset.Ico (0 : ℤ) (ny - 1),
            (if cV i j ≠ 0 then ∫ y in Ioo (yPos j) (yPos (j + 1)), ge_xy (xPos i) y else 0) := by
        rw [show cells = Finset.Ico (0 : ℤ) nx ×ˢ Finset.Ico (0 : ℤ) ny from rfl, Finset.sum_product]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        dsimp only
        have hsub : ∑ j ∈ Finset.Ico (0 : ℤ) (ny - 1),
            (if cV i j = 1 then edgeG ((i, j), (i, j + 1))
             else if cV i j = -1 then edgeG ((i, j + 1), (i, j)) else 0) =
            ∑ j ∈ Finset.Ico (0 : ℤ) ny,
            (if cV i j = 1 then edgeG ((i, j), (i, j + 1))
             else if cV i j = -1 then edgeG ((i, j + 1), (i, j)) else 0) :=
          Finset.sum_subset (Finset.Ico_subset_Ico_right (show (ny : ℤ) - 1 ≤ ny by omega)) fun j hj hnj => by
            rw [Finset.mem_Ico] at hj hnj
            have h1 : isIn (i - 1) j = false := Bool.eq_false_iff.2 fun h => by have := (hisIn_iff (i - 1) j).1 h; omega
            have h2 : isIn i j = false := Bool.eq_false_iff.2 fun h => by have := (hisIn_iff i j).1 h; omega
            simp only [cV, gCV, show gIsIn S d t = isIn from rfl, h1, h2]; norm_num
        rw [← hsub]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hbd : cV i j = 1 ∨ cV i j = -1 ∨ cV i j = 0 := by
          simp only [cV, gCV, show gIsIn S d t = isIn from rfl]; cases isIn (i - 1) j <;> cases isIn i j <;> norm_num
        rcases hbd with hc | hc | hc <;> simp [hc, edgeG, show j < j + 1 by omega, show ¬ j + 1 < j by omega]
      have hH_tot : ∑ j ∈ Finset.Ico (0 : ℤ) ny, ∫ x in Icc (-2 : ℝ) 2, ge_xy x (yPos j) ≤
          ∑ k ∈ Finset.Icc (-(M_int : ℤ)) M_int,
            ((∫ x in Icc (-2 : ℝ) 2, ge_xy x ((k : ℝ) * d - t)) + (∫ x in Icc (-2 : ℝ) 2, ge_xy x ((k : ℝ) * d + t))) := by
        rw [← Finset.sum_image (f := fun y => ∫ x in Icc (-2 : ℝ) 2, ge_xy x y) hinj_y]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_yV fun y _ _ => setIntegral_nonneg measurableSet_Icc fun x _ => hge_nn x y).trans ?_
        rw [Finset.sum_biUnion hdisj_lines]
        exact Finset.sum_le_sum fun k _ => by
          rw [Finset.sum_pair (show (k : ℝ) * d - t ≠ (k : ℝ) * d + t by linarith [ht.1])]
      have hV_tot : ∑ i ∈ Finset.Ico (0 : ℤ) nx, ∫ y in Icc (-2 : ℝ) 2, ge_xy (xPos i) y ≤
          ∑ k ∈ Finset.Icc (-(M_int : ℤ)) M_int,
            ((∫ y in Icc (-2 : ℝ) 2, ge_xy ((k : ℝ) * d - t) y) + (∫ y in Icc (-2 : ℝ) 2, ge_xy ((k : ℝ) * d + t) y)) := by
        rw [← Finset.sum_image (f := fun x => ∫ y in Icc (-2 : ℝ) 2, ge_xy x y) hinj_x]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_xV fun x _ _ => setIntegral_nonneg measurableSet_Icc fun y _ => hge_nn x y).trans ?_
        rw [Finset.sum_biUnion hdisj_lines]
        exact Finset.sum_le_sum fun k _ => by
          rw [Finset.sum_pair (show (k : ℝ) * d - t ≠ (k : ℝ) * d + t by linarith [ht.1])]
      rw [hH_rew, hV_rew]
      linarith [Finset.sum_le_sum fun j hj => hrow_le j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2,
        Finset.sum_le_sum fun i hi => hcol_le i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2, hH_tot, hV_tot, hline_bd]
    -- Edge Cauchy-Schwarz: edgeS e ≤ √(edgeLen e) * √(edgeG e)
    have hS_cs : ∀ e ∈ E, edgeS e ≤ Real.sqrt (edgeLen e) * Real.sqrt (edgeG e) := fun e he => by
      have hrt : ∀ {a b : ℝ} {q : ℝ → ℝ}, a < b →
          IntegrableOn q (Ioo a b) volume → (∀ s : ℝ, 0 ≤ q s) →
          IntegrableOn (fun s => Real.sqrt (q s)) (Ioo a b) volume →
          ∫ s in Ioo a b, Real.sqrt (q s) ≤ Real.sqrt (b - a) * Real.sqrt (∫ s in Ioo a b, q s) :=
        fun {a b q} hlt hqi hqnn hsqi => by
          have hsq := sq_integral_sqrt_le hlt.le hqi (fun s _ => hqnn s) hsqi
          have hnn : 0 ≤ ∫ s in Ioo a b, Real.sqrt (q s) :=
            setIntegral_nonneg measurableSet_Ioo fun _ _ => Real.sqrt_nonneg _
          have hgnn : 0 ≤ ∫ s in Ioo a b, q s :=
            setIntegral_nonneg measurableSet_Ioo fun s _ => hqnn s
          rw [← Real.sqrt_mul (sub_nonneg.2 hlt.le)]
          exact (Real.le_sqrt hnn (mul_nonneg (sub_nonneg.2 hlt.le) hgnn)).2 hsq
      obtain ⟨_, _, _, _, _, _, _, _, hor⟩ := hE_valid e he
      have hle := hlen_eq e he
      rcases hor with ⟨hy, hx1 | hx2⟩ | ⟨hx, hy1 | hy2⟩
      · have hlt : xPos e.1.1 < xPos e.2.1 := hx1 ▸ hmono_x e.1.1 (hE_valid e he).1 (by have := (hE_valid e he).2.2.2.2.2.1; omega)
        have hlen' : edgeLen e = xPos e.2.1 - xPos e.1.1 := by rw [hle, ite_eq_left hy, abs_of_pos (sub_pos.2 hlt)]
        simp only [edgeS, edgeG, hy, show e.1.1 < e.2.1 by omega, true_and, ite_true, hlen']
        exact hrt hlt (hge_hi _ _ _) (fun x => hge_nn x _) (hsq_hi _ _ _)
      · have hlt : xPos e.2.1 < xPos e.1.1 := hx2 ▸ hmono_x e.2.1 (hE_valid e he).2.2.2.2.1 (by have := (hE_valid e he).2.1; omega)
        have hlen' : edgeLen e = xPos e.1.1 - xPos e.2.1 := by rw [hle, ite_eq_left hy, abs_of_neg (sub_neg.2 hlt)]; ring
        simp only [edgeS, edgeG, hy, show ¬ e.1.1 < e.2.1 by omega, show e.2.1 < e.1.1 by omega, true_and, ite_true, ite_false, hlen']
        exact hrt hlt (hge_hi _ _ _) (fun x => hge_nn x _) (hsq_hi _ _ _)
      · have hne : e.1.2 ≠ e.2.2 := by omega
        have hlt : yPos e.1.2 < yPos e.2.2 := hy1 ▸ hmono_y e.1.2 (hE_valid e he).2.2.1 (by have := (hE_valid e he).2.2.2.2.2.2.2.1; omega)
        have hlen' : edgeLen e = yPos e.2.2 - yPos e.1.2 := by rw [hle, ite_eq_right hne, abs_of_pos (sub_pos.2 hlt)]
        simp only [edgeS, edgeG, hx, hne, show e.1.2 < e.2.2 by omega, true_and, false_and, ite_true, ite_false, hlen']
        exact hrt hlt (hge_vi _ _ _) (fun y => hge_nn _ y) (hsq_vi _ _ _)
      · have hne : e.1.2 ≠ e.2.2 := by omega
        have hlt : yPos e.2.2 < yPos e.1.2 := hy2 ▸ hmono_y e.2.2 (hE_valid e he).2.2.2.2.2.2.1 (by have := (hE_valid e he).2.2.2.1; omega)
        have hlen' : edgeLen e = yPos e.1.2 - yPos e.2.2 := by rw [hle, ite_eq_right hne, abs_of_neg (sub_neg.2 hlt)]; ring
        simp only [edgeS, edgeG, hx, hne, show ¬ e.1.2 < e.2.2 by omega, show e.2.2 < e.1.2 by omega, true_and, false_and, ite_true, ite_false, hlen']
        exact hrt hlt (hge_vi _ _ _) (fun y => hge_nn _ y) (hsq_vi _ _ _)
    -- Cycle bound: for each γ ∈ cycles, |(γ.map edgeInt).sum| ≤ L_F * (γ.map edgeLen).sum * (γ.map edgeS).sum
    have hcyc_bound : ∀ γ ∈ cycles, |(γ.map edgeInt).sum| ≤ L_F * (γ.map edgeLen).sum * (γ.map edgeS).sum :=
      fun γ hγ =>
        boxUnion_cyc_bound hL (hcyc_all γ hγ).1 hmono_x hmono_y
          (fun e he => hE_valid e (show e ∈ E by rw [← hflat_eq]; exact List.mem_toFinset.2 (List.mem_flatten.2 ⟨γ, hγ, he⟩)))
          hF_lip hF_c hφ hφ_c hdxφ_c hdyφ_c hMF_c0 hMdx0 hMdy0 hMF_c hMdx hMdy hsq_hi hsq_vi
          (fun e he z hz hcond => by
            have hd' := hdom_edge e (show e ∈ E by rw [← hflat_eq]; exact List.mem_toFinset.2 (List.mem_flatten.2 ⟨γ, hγ, he⟩)) z hz hcond
            dsimp only [ge_xy]; rw [Complex.re_add_im z, ite_eq_left hz]; exact hd')
          (fun z hz => by dsimp only [ge_xy]; rw [Complex.re_add_im z, ite_eq_left hz]; exact hg_nn z hz)
    -- Final assembly across cycles via boxUnion_final_cs!
    rw [hgreen_eq]
    exact boxUnion_final_cs (edgeInt := edgeInt) (edgeLen := edgeLen) (edgeS := edgeS) (edgeG := edgeG)
      (B_L := 8 * (S.card : ℝ) * d) (B_G := (4 / d) * ∫ z in unitDisk, g z)
      hL (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hd.le) hflat_nd hflat_eq
      (fun _ => norm_nonneg _)
      (fun e => by
        dsimp only [edgeG]
        by_cases h1 : e.1.2 = e.2.2 ∧ e.1.1 < e.2.1
        · rw [ite_eq_left h1]; exact setIntegral_nonneg measurableSet_Ioo fun x _ => hge_nn x _
        · rw [ite_eq_right h1]; by_cases h2 : e.1.2 = e.2.2 ∧ e.2.1 < e.1.1
          · rw [ite_eq_left h2]; exact setIntegral_nonneg measurableSet_Ioo fun x _ => hge_nn x _
          · rw [ite_eq_right h2]; by_cases h3 : e.1.1 = e.2.1 ∧ e.1.2 < e.2.2
            · rw [ite_eq_left h3]; exact setIntegral_nonneg measurableSet_Ioo fun y _ => hge_nn _ y
            · rw [ite_eq_right h3]; by_cases h4 : e.1.1 = e.2.1 ∧ e.2.2 < e.1.2
              · rw [ite_eq_left h4]; exact setIntegral_nonneg measurableSet_Ioo fun y _ => hge_nn _ y
              · rw [ite_eq_right h4])
      (fun e => by
        dsimp only [edgeS]
        by_cases h1 : e.1.2 = e.2.2 ∧ e.1.1 < e.2.1
        · rw [ite_eq_left h1]; exact setIntegral_nonneg measurableSet_Ioo fun _ _ => Real.sqrt_nonneg _
        · rw [ite_eq_right h1]; by_cases h2 : e.1.2 = e.2.2 ∧ e.2.1 < e.1.1
          · rw [ite_eq_left h2]; exact setIntegral_nonneg measurableSet_Ioo fun _ _ => Real.sqrt_nonneg _
          · rw [ite_eq_right h2]; by_cases h3 : e.1.1 = e.2.1 ∧ e.1.2 < e.2.2
            · rw [ite_eq_left h3]; exact setIntegral_nonneg measurableSet_Ioo fun _ _ => Real.sqrt_nonneg _
            · rw [ite_eq_right h3]; by_cases h4 : e.1.1 = e.2.1 ∧ e.2.2 < e.1.2
              · rw [ite_eq_left h4]; exact setIntegral_nonneg measurableSet_Ioo fun _ _ => Real.sqrt_nonneg _
              · rw [ite_eq_right h4])
      hS_cs hcyc_bound hsum_len hsum_G
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne
    have hT0 : T = ∅ := Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, hp, _⟩ => by cases hp
    rw [hT0, empty_inter, setIntegral_empty, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hL (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hd.le)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end SingleWellRefute
