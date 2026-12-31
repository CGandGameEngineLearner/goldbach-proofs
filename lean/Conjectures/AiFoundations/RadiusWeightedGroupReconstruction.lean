import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity



theorem Conjectures.AiFoundations.RadiusWeightedGroupReconstruction :
  (by
  classical
  exact ∀ (E I K : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype K]
    (y : I → E) (x : K → E) (t v : I → ℝ) (g : K → ℝ) (m : I → K → ℝ) (a : ℝ),
    0 ≤ a → (∀ i, 1 ≤ t i) → (∀ i, 0 ≤ v i) → (∀ k, 0 ≤ g k) →
    (∀ i, ‖y i‖ ≤ 1 + t i) → (∀ i j, ‖y i - y j‖ ≤ t i + t j) →
    (∀ k, ‖x k‖ ≤ 1) → (∀ j k, 0 ≤ m j k ∧ m j k ≤ g k) →
    (∀ j k, g k = m j k ∨ ‖x k - y j‖ ≤ t j) →
    let B := ∑ i, v i * t i
    let W := ∑ i, v i
    let C := ∑ k, g k
    let V := 2*a + B + W + C
    let z := (∑ i, v i • y i) + ∑ k, g k • x k
    4 ≤ V → (∀ j, a + B - v j * t j + (∑ k, m j k) ≤ 1 + t j) →
    ‖z‖ ≤ V ∧ ∀ j, ‖z - (V - 2) • y j‖ ≤ V * t j) := by
  classical
  intro E I K _ _ _ _ y x t v g m a ha ht hv hg hy hd hx hm hxy B W C V z hV hb
  have wb : W ≤ B := by
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht i) (hv i)
  have c0 : 0 ≤ C := Finset.sum_nonneg (fun k _ => hg k)
  constructor
  · have Y : ‖∑ i, v i • y i‖ ≤ W + B := by
      refine (norm_sum_le _ _).trans ?_
      dsimp only [W,B]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_of_nonneg (hv i)]
      simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left (hy i) (hv i)
    have X : ‖∑ k, g k • x k‖ ≤ C := by
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul,Real.norm_of_nonneg (hg k)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx k) (hg k)
    exact (norm_add_le _ _).trans ((add_le_add Y X).trans (by dsimp only [V]; linarith))
  intro j
  by_cases hz : z - (V - 2) • y j = 0
  · rw [hz,norm_zero]
    exact mul_nonneg (by linarith) (by linarith [ht j])
  obtain ⟨f,fn,fe⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr hz)
  change f (z - (V - 2) • y j) = ‖z - (V - 2) • y j‖ at fe
  have fc (p : E) : f p ≤ ‖p‖ := by
    have h := f.le_opNorm p
    rw [Real.norm_eq_abs,fn,one_mul] at h
    exact (le_abs_self _).trans h
  let s := f (y j) + t j
  have h1 : (∑ i, v i * f (y i)) ≤ B + W * s - 2*v j*t j := by
    have aux (i : I) : v i * f (y i) ≤ v i*t i + v i*s -
        (if i = j then 2*v j*t j else 0) := by
      by_cases h : i = j
      · subst i
        rw [ite_eq_left rfl]
        dsimp only [s]
        exact le_of_eq (by ring)
      rw [ite_eq_right h, sub_zero, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hv i)
      have D := (fc _).trans (hd i j)
      rw [map_sub] at D
      dsimp only [s]
      linarith only [D]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => aux i)
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul] at h
    simpa [B,W] using h
  let e := ∑ k, m j k
  let u := max e (2-2*a-B)
  have eu : e ≤ u := le_max_left _ _
  have uc : u ≤ C := by
    apply max_le
    · exact Finset.sum_le_sum (fun k _ => (hm j k).2)
    dsimp only [V] at hV
    linarith only [c0,ha,wb,hV]
  have ub : a + B - v j * t j + u ≤ 1 + t j := by
    have h := hb j
    change a + B - v j * t j + e ≤ 1 + t j at h
    rcases max_choice e (2-2*a-B) with he|he
    · exact (show u = e from he).symm ▸ h
    rw [show u = _ from he]
    have tj := ht j
    linarith only [ha,tj,mul_nonneg (hv j) (show 0 ≤ t j by linarith)]
  have h2 : (∑ k, g k * f (x k)) ≤ u + (C-u)*s := by
    have fx (k : K) : f (x k) ≤ 1 := (fc _).trans (hx k)
    by_cases hs : 1 ≤ s
    · have g1 : (∑ k, g k * f (x k)) ≤ C := by
        apply Finset.sum_le_sum
        intro k _
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (fx k) (hg k)
      linarith only [g1,mul_nonneg (sub_nonneg.mpr uc) (sub_nonneg.mpr hs)]
    have aux (k : K) : g k * f (x k) ≤ m j k + (g k - m j k) * s := by
      have h := mul_le_mul_of_nonneg_left (fx k) (hm j k).1
      rcases hxy j k with he|hdist
      · rw [he,sub_self,zero_mul,add_zero]
        simpa only [mul_one] using h
      have D := (fc _).trans hdist
      rw [map_sub] at D
      have d : f (x k) ≤ s := by dsimp only [s]; linarith only [D]
      linarith only [h,mul_le_mul_of_nonneg_left d (sub_nonneg.mpr (hm j k).2)]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => aux k)
    rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib] at h
    change (∑ k, g k * f (x k)) ≤ e + (C-e)*s at h
    linarith only [h,mul_nonneg (sub_nonneg.mpr eu) (sub_nonneg.mpr (le_of_not_ge hs))]
  have fl : -(1+t j) ≤ f (y j) := by
    have h := fc (-y j)
    rw [map_neg,norm_neg] at h
    linarith only [h,hy j]
  have hu : 0 ≤ 2*a+B-2+u := by
    have hh : 2-2*a-B ≤ u := le_max_right _ _
    linarith only [hh]
  rw [← fe]
  simp only [z,map_sub,map_add,map_sum,map_smul,smul_eq_mul]
  dsimp only [s] at h1 h2
  dsimp only [V]
  linarith only [h1,h2,ub,mul_le_mul_of_nonneg_left fl hu]
