import Mathlib
import Conjectures.TriangleLogSaving.Dy17.Pairing

open Finset ArithmeticFunction Filter
open scoped BigOperators
noncomputable section
namespace DYSeparation

abbrev box (X : ℕ) := Finset.Icc 1 X
abbrev invN (n : ℕ) := (n:ℝ)⁻¹

lemma box_pos {n X : ℕ} (h : n ∈ box X) : 0 < n := (mem_Icc.mp h).1
lemma box_le {n X : ℕ} (h : n ∈ box X) : n ≤ X := (mem_Icc.mp h).2

lemma box_sub {X n : ℕ} (hn : n ≤ X) : n.divisors ⊆ box X :=
  fun _ h => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,(Nat.divisor_le h).trans hn⟩

lemma harmonic_box (X : ℕ) : ∑ d ∈ box X, invN d = (harmonic X : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast, box, invN]

def rough (X : ℕ) (v : ℝ) := (box X).filter (fun d => v < lg d.minFac)

lemma rough_bound {X : ℕ} {v : ℝ} (hv : v ≤ lg X) :
    (∑ n ∈ rough X v, invN n) * v ≤ 1 + 2*lg X := by
  let Y := ⌊Real.exp v⌋₊
  have hY (j : ℕ) (hj : j ∈ box Y) : (j:ℝ) ≤ Real.exp v :=
    (Nat.cast_le.mpr (box_le hj)).trans (Nat.floor_le (Real.exp_pos v).le)
  have hcop (n j : ℕ) (hn : n ∈ rough X v) (hj : j ∈ box Y) : n.Coprime j := by
    apply Nat.coprime_of_lt_minFac (box_pos hj).ne'
    apply Nat.cast_lt (α := ℝ) |>.mp
    have h := Real.exp_lt_exp.mpr (mem_filter.mp hn).2
    rw [Real.exp_log (by exact_mod_cast Nat.minFac_pos n)] at h
    exact (hY j hj).trans_lt h
  have hv' : v ≤ ∑ j ∈ box Y, invN j := by
    rw [harmonic_box]
    simpa [Y] using log_le_harmonic_floor _ (Real.exp_pos v).le
  have hsum : (∑ n ∈ rough X v, invN n) * (∑ j ∈ box Y, invN j) ≤
      ∑ d ∈ box (X^2), invN d := by
    rw [sum_mul_sum, ← sum_product _ _ (fun p => invN p.1 * invN p.2)]
    refine sum_le_sum_of_injOn (fun p : ℕ × ℕ => p.1 * p.2) ?_ ?_ ?_ ?_
    · rintro ⟨n,j⟩ hx ⟨m,i⟩ hy h
      obtain ⟨hn,hj⟩ := mem_product.mp hx
      obtain ⟨hm,hi⟩ := mem_product.mp hy
      change n*j = m*i at h
      have hnm : n = m := Nat.dvd_antisymm
        ((hcop n i hn hi).dvd_of_dvd_mul_right (h ▸ dvd_mul_right n j))
        ((hcop m j hm hj).dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right m i))
      subst m
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (box_pos (mem_filter.mp hn).1) h)
    · apply image_subset_iff.mpr
      rintro ⟨n,j⟩ hx
      obtain ⟨hn,hj⟩ := mem_product.mp hx
      have hxn : n ∈ box X := (mem_filter.mp hn).1
      have hX := (box_pos hxn).trans_le (box_le hxn)
      have he := Real.exp_le_exp.mpr hv
      rw [Real.exp_log (by exact_mod_cast hX)] at he
      exact mem_Icc.mpr ⟨Nat.mul_pos (box_pos hxn) (box_pos hj), by
        rw [sq]; exact Nat.mul_le_mul (box_le hxn) (Nat.cast_le.mp ((hY j hj).trans he))⟩
    · intro i _
      simp [invN,mul_comm]
    · intro i _ _
      unfold invN; positivity
  refine (mul_le_mul_of_nonneg_left hv' (sum_nonneg fun i _ => by
    unfold invN; positivity)).trans (hsum.trans ?_)
  rw [harmonic_box]
  refine (harmonic_le_one_add_log _).trans ?_
  rw [← show lg (X^2) = Real.log ((X^2 : ℕ) : ℝ) from rfl, lg_pow]
  norm_num

lemma weight_rough {X : ℕ} {u : ℝ} (hu : 1 ≤ u) (hL : lg X = u^3) :
    ∑ n ∈ box X, charge (lg X) n * invN n ≤ 8*u := by
  have hup : 0 < u := by linarith
  have huu : u ≤ u^2 := by nlinarith
  have hu2 : u^2 ≤ lg X := by rw [hL]; nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu)]
  have hu1 := huu.trans hu2
  have hl := hup.trans_le hu1
  have h0 (v : ℝ) (hv : v ≤ lg X) :
      (∑ n ∈ box X, if v < lg n.minFac then invN n else 0) * v ≤ 1 + 2*lg X := by
    rw [← sum_filter]
    exact rough_bound hv
  have hb (n : ℕ) (hn : n ∈ box X) :
      charge (lg X) n * invN n * lg X ≤ u * invN n +
        u^2 * (if u < lg n.minFac then invN n else 0) +
        u^3 * (if u^2 < lg n.minFac then invN n else 0) := by
    unfold charge normL
    rw [mul_right_comm, div_mul_cancel₀ _ hl.ne']
    have hi : 0 ≤ invN n := by unfold invN; positivity
    have hn' := lg_mono (Nat.minFac_pos n) ((Nat.minFac_le (box_pos hn)).trans (box_le hn))
    by_cases h1 : u < lg n.minFac
    · rw [ite_eq_left h1]; split
      · linarith [mul_le_mul_of_nonneg_right (show lg n.minFac ≤ u + u^2 + u^3 by linarith) hi]
      · linarith [mul_le_mul_of_nonneg_right (show lg n.minFac ≤ u + u^2 by linarith) hi]
    · rw [ite_eq_right h1,ite_eq_right (not_lt.mpr ((le_of_not_gt h1).trans huu))]
      simpa only [mul_zero,add_zero] using mul_le_mul_of_nonneg_right (le_of_not_gt h1) hi
  apply le_of_mul_le_mul_right _ hl
  rw [Finset.sum_mul]
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    harmonic_box]
  have hq := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log X) hup.le
  have hr := mul_le_mul_of_nonneg_left (h0 _ hu1) hup.le
  have hs := mul_le_mul_of_nonneg_left (h0 _ hu2) hup.le
  change u * (harmonic X : ℝ) ≤ u * (1 + lg X) at hq
  have ht : 1 ≤ lg X := hu.trans hu1
  linarith [mul_le_mul_of_nonneg_left ht hup.le]

end DYSeparation

