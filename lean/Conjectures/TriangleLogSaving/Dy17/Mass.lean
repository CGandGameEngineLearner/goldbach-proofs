import Mathlib
import Conjectures.TriangleLogSaving.Dy17.Rough

open Finset ArithmeticFunction Filter
open scoped BigOperators
noncomputable section
namespace DYSeparation

lemma box_card (X : ℕ) : (box X).card = X := by simp [box,Nat.card_Icc]

lemma multiple_card {X d : ℕ} {I : Finset ℕ} (hi : I ⊆ box X) (hd : 0 < d) :
    ((I.filter (fun m => d ∣ m)).card : ℝ) ≤ (X:ℝ) * invN d := by
  have hb : (I.filter (fun m => d ∣ m)).card ≤ (box (X/d)).card := by
    refine card_le_card_of_injOn (fun m => m/d) ?_ ?_
    · intro m hm
      obtain ⟨hmi,hmd⟩ := mem_filter.mp hm
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (box_pos (hi hmi)) hmd) hd,
        Nat.div_le_div_right (box_le (hi hmi))⟩
    · intro m hm n hn he
      have h := congrArg (d * ·) he
      rwa [Nat.mul_div_cancel' (mem_filter.mp hm).2, Nat.mul_div_cancel' (mem_filter.mp hn).2] at h
  rw [box_card] at hb
  rw [invN, ← div_eq_mul_inv]
  exact (Nat.cast_le.mpr hb).trans Nat.cast_div_le

lemma interchange {X : ℕ} {I : Finset ℕ} (hi : I ⊆ box X) (h f : ℕ → ℝ) :
    (∑ m ∈ I, h m * ∑ d ∈ m.divisors, f d) =
      ∑ d ∈ box X, (∑ m ∈ I.filter (fun m => d ∣ m), h m) * f d := by
  have hf (m : ℕ) (hm : m ∈ I) : m.divisors = (box X).filter (fun d => d ∣ m) := by
    ext d
    rw [mem_filter, Nat.mem_divisors]
    have hmi := hi hm
    exact ⟨fun g => ⟨box_sub (box_le hmi) (Nat.mem_divisors.mpr g),g.1⟩,
      fun g => ⟨g.2,(box_pos hmi).ne'⟩⟩
  symm
  simp_rw [sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [hf m hm, sum_filter, Finset.mul_sum]
  simp only [mul_ite, mul_zero]

lemma mean_le {X : ℕ} {I : Finset ℕ} (hi : I ⊆ box X) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) :
    ∑ m ∈ I, ∑ d ∈ m.divisors, f d ≤ (X:ℝ) * ∑ d ∈ box X, f d * invN d := by
  have he := interchange hi (fun _ => 1) f
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at he
  rw [he, Finset.mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [mul_left_comm (X:ℝ) (f d), mul_comm _ (f d)]
  exact mul_le_mul_of_nonneg_left (multiple_card hi (box_pos hd)) (hf d)

lemma pairs_split {X : ℕ} {L : ℝ} (hl : 0 < L) :
    ∑ n ∈ box X, pairs L n * invN n ≤ (∑ n ∈ box X, charge L n * invN n)^2 := by
  unfold pairs
  simp_rw [Finset.sum_mul]
  rw [sum_sigma',sq, sum_mul_sum, ← sum_product _ _
    (fun p => charge L p.1 * invN p.1 * (charge L p.2 * invN p.2))]
  refine sum_le_sum_of_injOn (fun x => (x.2, x.1/x.2)) ?_ ?_ ?_ ?_
  · rintro ⟨n,d⟩ hn ⟨m,e⟩ hm he
    obtain ⟨hd,hd'⟩ := Prod.mk.inj he
    dsimp only at hd hd'
    subst e
    have hh := congrArg (d * ·) hd'
    change d * (n/d) = d * (m/d) at hh
    have hdn : d ∈ n.divisors := (mem_sigma.mp hn).2
    have hdm : d ∈ m.divisors := (mem_sigma.mp hm).2
    rw [dmem hdn,dmem hdm] at hh
    subst m; rfl
  · apply image_subset_iff.mpr
    rintro ⟨n,d⟩ h
    obtain ⟨hn,hd⟩ := mem_sigma.mp h
    exact mem_product.mpr ⟨box_sub (box_le hn) hd, box_sub (box_le hn) (div_mem hd)⟩
  · rintro ⟨n,d⟩ h
    have hd : d ∈ n.divisors := (mem_sigma.mp h).2
    have hh : invN n = invN d * invN (n/d) := by
      calc invN n = invN (d*(n/d)) := congrArg invN (dmem hd).symm
           _ = _ := by simp [invN, mul_comm]
    dsimp only
    rw [hh]; exact le_of_eq (by ring)
  · intro i _ _
    exact mul_nonneg (mul_nonneg (charge_nn hl _) (by unfold invN; positivity))
      (mul_nonneg (charge_nn hl _) (by unfold invN; positivity))

lemma total_G {X : ℕ} {θ u : ℝ} {I : Finset ℕ} (w : Window θ) (ht : θ ≤ 1)
    (hi : I ⊆ box X) (hu : 1 ≤ u) (hL : lg X = u^3) :
    ∑ m ∈ I, ∑ d ∈ m.divisors, |G (lg X) w.f d| ≤
      (X:ℝ)*(1 + w.C * (1 + (8*u)^2)) := by
  have hl : 0 < lg X := by rw [hL]; exact pow_pos (by linarith) _
  have hp := w.reg.pos
  have hpairs : ∑ m ∈ I, ∑ d ∈ m.divisors, pairs (lg X) d ≤
      (X:ℝ)*(8*u)^2 := by
    refine (mean_le hi _ (pairs_nn hl)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (pairs_split hl).trans (pow_le_pow_left₀ ?_ (weight_rough hu hL) 2)
    exact sum_nonneg fun _ _ => mul_nonneg (charge_nn hl _) (by unfold invN; positivity)
  have h (m : ℕ) (hm : m ∈ I) :
      ∑ d ∈ m.divisors, |G (lg X) w.f d| ≤ 1 + w.C * (1 + ∑ d ∈ m.divisors, pairs (lg X) d) := by
    refine (sum_le_sum fun d hd => G_cost w ht hl (Nat.pos_of_mem_divisors hd)).trans ?_
    rw [sum_add_distrib, ← Finset.mul_sum, sum_add_distrib, ← Finset.sum_div, lm_sum]
    have he : (∑ d ∈ m.divisors, (1:AF) d) = 1 := by
      rw [← coe_zeta_mul_apply, mul_one]
      exact zpos (box_pos (hi hm))
    rw [he]
    have hx := (div_le_one hl).mpr (lg_mono (box_pos (hi hm)) (box_le (hi hm)))
    exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left hx _) hp) _
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, sum_add_distrib]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  have hc : (I.card : ℝ) ≤ X := Nat.cast_le.mpr ((card_le_card hi).trans_eq (box_card X))
  calc
    _ ≤ (X:ℝ) + w.C * ((X:ℝ) + (X:ℝ)*(8*u)^2) := by gcongr
    _ = _ := by ring

end DYSeparation

