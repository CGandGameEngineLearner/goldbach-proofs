import Conjectures.EdgePublic.GeoGreenMinimizerProfile.Separation

/- Only the nearest factor can be inside the small test circle. All other factors contribute at most their log distance from the center. -/
noncomputable section
namespace GM
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n : ℕ} {p : ℝ} {x : Fin n → Y}

lemma term_le {z y : Y} {w : ℝ} (hw : 0 ≤ w) (hw' : w < 1) (hd : dot z y ≤ w) :
    term w z y ≤ Real.log (dist z y) := by
  have h : z ≠ y := fun e => by rw [e,dot_self] at hd; linarith
  rw [term_eq (by linarith) hd h]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (Real.log_nonpos (by linarith) (by linarith)))

lemma term_one (hn : 1 ≤ n) {z y : Y} (hp : 0 < scaled n z y)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w < 1) (hr : 2*(n:ℝ)*(1-w) ≤ 1) :
    term w z y ≤ Real.log (dist z y) - Real.log (min 1 (scaled n z y)) := by
  have hd := pos_of_mul_pos_right hp (Real.sqrt_nonneg _)
  have hn0 := np hn
  rcases le_total (dot z y) w with h|h
  · exact (term_le hw hw' h).trans (by
      linarith [Real.log_nonpos (le_min zero_le_one hp.le) (min_le_left _ _)])
  have he : scaled n z y ≤ 1 := by
    nlinarith [scaled_sq n z y]
  have hq : q w (dot z y) ≤ (Real.sqrt n)⁻¹^2 := by
    rw [q,max_eq_right (by linarith),inv_pow,Real.sq_sqrt hn0.le,← one_div,
      le_div_iff₀ hn0]
    have ht := mul_le_mul_of_nonneg_left (dot_range z y).2 (sub_nonneg.mpr hw'.le)
    nlinarith only [hr,mul_le_mul_of_nonneg_left ht hn0.le]
  have h1 := Real.log_le_log (q_pos (dot_range z y) ⟨by linarith,hw'⟩) hq
  rw [Real.log_pow,Real.log_inv] at h1
  push_cast at h1
  rw [min_eq_right he,scaled,Real.log_mul (rootp hn).ne' hd.ne']
  unfold term
  linarith

lemma profile_lower (hp : 0 < p) (hn : 1 ≤ n) (hx : Min p x) {M : ℝ} (hM : 1 ≤ M)
    (hu : ∀ y, F x y ≤ M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hsep : ∀ i j, i ≠ j → 2*r ≤ scaled n (x i) (x j)) (z : Y) (i : Fin n)
    (hi : ∀ j, scaled n z (x i) ≤ scaled n z (x j)) :
    Real.exp (lowC p M r)*min 1 (scaled n z (x i)) ≤ F x z := by
  by_cases hd : 0 < scaled n z (x i)
  · have hz (j) : z ≠ x j := dist_pos.mp (pos_of_mul_pos_right
      (hd.trans_le (hi j)) (Real.sqrt_nonneg _))
    have h0 := fpos hz
    have hd' : 0 < min 1 (scaled n z (x i)) := lt_min zero_lt_one hd
    rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) hd') h0,
      Real.log_mul (Real.exp_pos _).ne' hd'.ne',Real.log_exp, ← le_sub_iff_add_le]
    refine use_band hp hn hx hM hu z hr hr1 ?_
    intro w hw hw' h
    have ht (j) (hj : j ≠ i) : term w z (x j) ≤ Real.log (dist z (x j)) := by
      have hs : r ≤ scaled n z (x j) := by
        linarith [hsep i j hj.symm, st n (x i) z (x j), sc n (x i) z, hi j]
      apply term_le hw hw'
      have he := pow_le_pow_left₀ hr.le hs 2
      rw [scaled_sq] at he
      nlinarith [np hn]
    have hi' := term_one hn hd hw hw' (by nlinarith)
    rw [log_F x z hz]
    change Real.log (A n) + ∑ j, term w z (x j) ≤ _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => Real.log (dist z (x j))) (Finset.mem_univ i)]
    linarith only [hi', Finset.sum_le_sum (s := Finset.univ.erase i)
      (fun j hj => ht j (Finset.mem_erase.mp hj).1)]
  have he := le_antisymm (le_of_not_gt hd) (scaled_nn n z (x i))
  rw [he,min_eq_right zero_le_one,mul_zero]
  exact Fnn x z

theorem result (hp : 0 < p) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ x : Fin n → Y, Min p x →
    (∀ i j, i ≠ j → c ≤ scaled n (x i) (x j)) ∧ ∀ z : Y,
      let d := Real.sqrt n * sInf (Set.range (fun i => dist z (x i)))
      d ≤ C ∧ c * min 1 d ≤ F x z ∧ F x z ≤ C * min 1 d := by
  obtain ⟨M,hM,h⟩ := uniform hp
  obtain ⟨s,hs,hs1,hsep⟩ := separation hp hM
  let c := min s (Real.exp (lowC p M (s/2)))
  let C := max (coverC p M) (max M (2*Real.exp 1*M))
  have hc : 0 < c := lt_min hs (Real.exp_pos _)
  have hCM : M ≤ C := le_max_of_le_right (le_max_left _ _)
  refine ⟨c,C,hc,by linarith,?_⟩
  intro n hn x hx
  have hn' : 1 ≤ n := by omega
  have hu := h x ⟨hn',hx⟩
  have hS := hsep x ⟨hn',hx⟩ hu
  refine ⟨fun i j hij => (min_le_left _ _).trans (hS i j hij),fun z => ?_⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => dist z (x i))
    (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨⟨0,by omega⟩,Finset.mem_univ _⟩)
  have hmin : IsLeast (Set.range (fun i => dist z (x i))) (dist z (x i)) := by
    refine ⟨⟨i,rfl⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    exact hi j (Finset.mem_univ _)
  have hi' (j) : scaled n z (x i) ≤ scaled n z (x j) :=
    mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (Real.sqrt_nonneg _)
  dsimp only
  rw [hmin.csInf_eq]
  have hL := profile_lower hp hn' hx hM hu (show 0 < s/2 by positivity) (by linarith)
    (fun j k hjk => by linarith [hS j k hjk]) z i hi'
  refine ⟨(covering hp hn' hx hM hu z i hi').trans (le_max_left _ _),
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_min zero_le_one (scaled_nn _ _ _))).trans hL,?_⟩
  change F x z ≤ C * min 1 (scaled n z (x i))
  rcases le_total 1 (scaled n z (x i)) with hd|hd
  · rw [min_eq_left hd,mul_one]
    exact (hu z).trans hCM
  rw [min_eq_right hd]
  exact (linear hn' hu z i).trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_right _ _)) (scaled_nn _ _ _))
end GM
end
