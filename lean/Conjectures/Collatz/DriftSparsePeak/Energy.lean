import Conjectures.Collatz.DriftSparsePeak.Count
import Conjectures.Collatz.DriftWeightedBoundary

noncomputable section
open Finset CollatzDriftPairs DWB
namespace DSP

theorem boundary_one (S : Finset ℕ) :
    boundary S (fun _ => 1) = ((S \ S.image T).card : ℝ) := by
  calc
    _ = ∑ y ∈ S, if y ∉ S.image T then (1:ℝ) else 0 := by
      refine sum_congr rfl (fun y _ => ?_)
      by_cases hy : y ∈ S.image T
      · obtain ⟨x,hx,he⟩ := mem_image.mp hy
        have hp : 1 ≤ ((S.filter (fun x => T x = y)).card : ℝ) := by
          exact_mod_cast card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
        rw [ite_eq_right (not_not.mpr hy),sum_const,nsmul_eq_mul,mul_one]
        exact max_eq_left (by linarith)
      · have hz : S.filter (fun x => T x = y) = ∅ :=
          eq_empty_iff_forall_notMem.mpr (fun x hx => hy (mem_image.mpr ⟨x,mem_filter.mp hx⟩))
        simp [hz,hy]
    _ = _ := by rw [← sum_filter,filter_notMem_eq_sdiff,sum_const,nsmul_eq_mul,mul_one]

theorem unweighted :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) →
      ∀ H : ℕ, 0 < H →
      (∑ h ∈ Icc 1 (2*H), D h ^ 2 * ‖P (S.filter (fun x => x % 2 = 1)) h‖^2) ≤
      C * ((H:ℝ)^(39/20:ℝ) + (H:ℝ) * ((S \ S.image T).card : ℝ)^2) := by
  obtain ⟨C,hC,he⟩ := Conjectures.Collatz.DriftWeightedBoundary
  refine ⟨C,hC,?_⟩
  intro S hs H hH
  have hh : (∑ h ∈ Icc 1 (2*H), D h^2 *
      ‖∑ x ∈ S.filter (fun x => x % 2 = 1), ((1:ℝ):ℂ) * atom x ^ h‖^2) ≤
      C * ((H:ℝ)^(39/20:ℝ) + (H:ℝ) * boundary S (fun _ => 1)^2) :=
    he S (fun _ => 1) (fun x hx => ⟨hs x hx,zero_le_one,le_rfl⟩) H hH
  simpa only [boundary_one,Complex.ofReal_one,one_mul,P] using hh

private theorem deficit {n q : ℕ} (hn : 0 < n) (hq : q ^ 40 ≤ n ^ 19) :
    (n:ℝ) * (q:ℝ)^2 ≤ (n:ℝ)^(39/20:ℝ) := by
  have h : (q:ℝ)^2 ≤ (n:ℝ)^(19/20:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=20) (by decide) (by positivity)
    rw [← pow_mul,← Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ))]
    rw [show (19/20:ℝ) * ((20:ℕ):ℝ) = ((19:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hq
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ))).trans
  rw [show (39/20:ℝ) = 1 + (19/20:ℝ) by norm_num,
    Real.rpow_add (by positivity : 0 < (n:ℝ)),Real.rpow_one]

set_option maxRecDepth 8000 in
private theorem off_scale {n h : ℕ} (hbad : ¬ (n:ℝ) * D h ^ 100 ≤ 1) :
    1 ≤ (n:ℝ)^(1/50:ℝ) * D h ^ 2 := by
  apply le_of_pow_le_pow_left₀ (n:=50) (by decide) (by positivity)
  rw [one_pow,mul_pow,← pow_mul,← Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)),
    show (1/50:ℝ) * ((50:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  rw [show 2 * (50:ℕ) = 100 by decide]
  apply le_of_not_gt
  intro ha
  exact hbad ha.le

theorem tail_bound {O : Finset ℕ} {n q : ℕ} {C : ℝ}
    (hn : 0 < n) (hq : q ^ 40 ≤ n ^ 19) (hc : 0 < C)
    (hlarge : 8 * C ≤ (n:ℝ)^(3/100:ℝ))
    (hE : (∑ h ∈ Icc 1 (2*n), D h ^ 2 * ‖P O h‖^2) ≤
      C * ((n:ℝ)^(39/20:ℝ) + n * (q:ℝ)^2)) :
    (∑ h ∈ (Icc 1 (2*n)).filter (fun h => ¬ (n:ℝ) * D h ^ 100 ≤ 1), ‖P O h‖^2)
      ≤ (n:ℝ)^2 / 4 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hE' : (∑ h ∈ Icc 1 (2*n), D h ^ 2 * ‖P O h‖^2) ≤
      C * (2 * (n:ℝ)^(39/20:ℝ)) := by
    apply hE.trans
    apply mul_le_mul_of_nonneg_left _ hc.le
    linarith only [deficit hn hq]
  calc
    _ ≤ ∑ h ∈ (Icc 1 (2*n)).filter (fun h => ¬ (n:ℝ) * D h ^ 100 ≤ 1),
          (n:ℝ)^(1/50:ℝ) * (D h ^ 2 * ‖P O h‖^2) := by
      refine sum_le_sum (fun h hh => ?_)
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) (off_scale (mem_filter.mp hh).2)
    _ ≤ ∑ h ∈ Icc 1 (2*n), (n:ℝ)^(1/50:ℝ) * (D h ^ 2 * ‖P O h‖^2) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ (n:ℝ)^(1/50:ℝ) * (C * (2 * (n:ℝ)^(39/20:ℝ))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hE' (by positivity)
    _ = 8*C * (n:ℝ)^(197/100:ℝ) / 4 := by
      rw [show (197/100:ℝ) = 1/50 + 39/20 by norm_num,Real.rpow_add hn']
      ring
    _ ≤ (n:ℝ)^(3/100:ℝ) * (n:ℝ)^(197/100:ℝ) / 4 := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hn',show (3/100:ℝ)+197/100 = ((2:ℕ):ℝ) by norm_num,
        Real.rpow_natCast]

end DSP
end
