import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z08Bins
import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Tent

section PartMangPrime
noncomputable section
namespace Endpoint
open Finset Quarter
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK_norm)
open scoped ArithmeticFunction.vonMangoldt

def pm (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

lemma pm_bounds {B : ℝ} {s : Finset ℕ} (w : Window B s) (n : ℕ) (hn : n ∈ s) :
    0 ≤ pm n ∧ pm n ≤ 5001 * B := by
  have hb := w.pos
  unfold pm;split
  · exact ⟨Real.log_natCast_nonneg _, log_scale w.two (w.bounds n hn).2⟩
  · exact ⟨le_rfl, by positivity⟩

lemma prime_mode :
    ∃ C : ℝ, 0 < C ∧ ∀ {B X : ℝ} {s : Finset ℕ}, Window B s → Frequency B X →
      ‖∑ n ∈ s, (pm n:ℂ) * phase X n‖ ≤ C * B^4901 := by
  obtain ⟨C,hC,hc⟩ := mang_mode
  obtain ⟨D,hd⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨C + |D|, by positivity,?_⟩
  intro B X s w f
  have hb := w.pos
  have hn := hd (B^5001)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime] at hn
  have h1 : Real.sqrt (B^5001) ≤ B^4901 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [←pow_mul]; exact pow_le_pow_right₀ w.one (by decide)⟩
  have he : (∑ n ∈ s, (pm n:ℂ)*phase X n) =
      (∑ n ∈ s, (Λ n:ℂ) * phase X n) -
      ∑ n ∈ s.filter (fun n => ¬ n.Prime), (Λ n:ℂ) * phase X n := by
    rw [sum_filter,←sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases hp : n.Prime
    · simp [hp, pm,ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp,pm]
  rw [he,add_mul]
  refine (norm_sub_le ..).trans (add_le_add (hc w f) ?_)
  refine (norm_sum_le ..).trans ?_
  simp only [phase,norm_mul, eK_norm, mul_one,Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
    (hn.trans ((mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))))
  intro n he
  obtain ⟨ha,hb⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨w.npos ha,Nat.le_floor (w.bounds n ha).2⟩, hb⟩

lemma win_hills {B : ℝ} {s : Finset ℕ} (w : Window B s) (L : ℝ) :
    Hills s (fun n => win (Real.log n - L)) := by
  intro a ha b hb i hi hai hib
  have ha' : Real.log a ≤ Real.log i :=
    Real.log_le_log (by exact_mod_cast w.npos ha) (by exact_mod_cast hai)
  have hb' : Real.log i ≤ Real.log b :=
    Real.log_le_log (by exact_mod_cast w.npos hi) (by exact_mod_cast hib)
  unfold win tent
  rcases le_total (Real.log i - L - 1/4) 0 with h|h
  · refine (min_le_left ..).trans (div_le_div_of_nonneg_right
      (max_le_max le_rfl (sub_le_sub le_rfl ?_)) normal_pos.le)
    rw [abs_of_nonpos h,abs_of_nonpos (by linarith : Real.log a - L - 1/4 ≤ 0)]
    linarith
  · refine (min_le_right ..).trans (div_le_div_of_nonneg_right
      (max_le_max le_rfl (sub_le_sub le_rfl ?_)) normal_pos.le)
    rw [abs_of_nonneg h,abs_of_nonneg (by linarith : 0 ≤ Real.log b - L - 1/4)]
    linarith

def pweight (L : ℝ) (n : ℕ) := pm n * win (Real.log n - L)

theorem pweight_mode :
    ∃ C : ℝ, 0 < C ∧ ∀ {B X : ℝ} {s : Finset ℕ}, Window B s → Frequency B X →
      ∀ L : ℝ, ‖∑ n ∈ s, (pweight L n:ℂ) * phase X n‖ ≤ C * B^4901 := by
  obtain ⟨C,hC,h⟩ := prime_mode
  refine ⟨4*C,by positivity,?_⟩
  intro B X s w f L
  have hb := w.pos
  have h1 := abelC (C:=C*B^4901) (by positivity) (fun _ w => h w f) s w
    (fun n => win (Real.log n - L)) 4 (by norm_num) (fun _ _ => win_bound _) (win_hills w L)
  rw [mul_assoc]
  refine le_trans (le_of_eq ?_) h1
  congr 1
  refine sum_congr rfl fun n _ => ?_
  unfold pweight;push_cast;ring
end Endpoint
end
end PartMangPrime
