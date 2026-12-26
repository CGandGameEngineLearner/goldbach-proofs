import Mathlib
import Conjectures.TriangleLogSaving.Dy17.Squares

open Finset ArithmeticFunction Filter
open scoped BigOperators
noncomputable section
namespace DYSeparation

structure Tests (X : ℕ) (θ : ℝ) (I : Finset ℕ) (h : ℕ → ℝ) : Prop where
  lt : 2/3 < θ
  le : θ ≤ 1
  pos : 0 < lg X
  sub : I ⊆ box X
  low : ∀ m ∈ I, X ≤ 4*m
  bdd : ∀ m ∈ I, |h m| ≤ 1
  vanish : ∀ d : ℕ, 0 < d → normL (lg X) d ≤ θ →
    (∑ m ∈ I.filter (fun m => d ∣ m), h m) = 0 ∧
    (∑ m ∈ I.filter (fun m => d ∣ m), h m * li m) = 0

variable {X : ℕ} {θ : ℝ} {I : Finset ℕ} {h : ℕ → ℝ}

lemma Tests.near (s : Tests X θ I h) {m : ℕ} (hm : m ∈ I) :
    |1 - normL (lg X) m| ≤ 4/lg X := by
  have hl := s.pos
  have hmi := s.sub hm
  have he := lg_mono (box_pos hmi) (box_le hmi)
  rw [normL, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hl).mpr he))]
  have hx : 0 < X := (box_pos hmi).trans_le (box_le hmi)
  have hp := lg_mono hx (s.low m hm)
  rw [lg_mul (by decide) (box_pos hmi)] at hp
  have hh : lg 4 ≤ 4 := by simpa [lg] using Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)
  field_simp
  linarith

lemma Tests.cancel (s : Tests X θ I h) (f : ℕ → ℝ)
    (hf : ∀ d, 0 < d → θ < normL (lg X) d → f d = 0) :
    (∑ m ∈ I, h m * ∑ d ∈ m.divisors, f d) = 0 := by
  rw [interchange s.sub]
  refine sum_eq_zero fun d hd => ?_
  rcases le_or_gt (normL (lg X) d) θ with he|he
  · rw [(s.vanish d (box_pos hd) he).1, zero_mul]
  · rw [hf d (box_pos hd) he, mul_zero]

lemma Tests.cancel_li (s : Tests X θ I h) (f : AF)
    (hf : ∀ d, 0 < d → θ < normL (lg X) d → f d = 0) :
    (∑ m ∈ I, h m * (f * li) m) = 0 := by
  have hh (m : ℕ) :
      h m * (f * li) m = h m * li m * ∑ d ∈ m.divisors, f d * li d := by
    rw [mulDiv, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [li_pair hd]; ring
  simp_rw [hh]
  rw [interchange s.sub]
  refine sum_eq_zero fun d hd => ?_
  rcases le_or_gt (normL (lg X) d) θ with he|he
  · rw [(s.vanish d (box_pos hd) he).2, zero_mul]
  · rw [hf d (box_pos hd) he, zero_mul, mul_zero]

def negHalf (L θ : ℝ) : AF := ⟨fun d => Z d * min (normL L d - (1-θ)) 0, by simp⟩

def model (L θ : ℝ) (f : ℝ → ℝ) (m : ℕ) :=
  ∑ z ∈ m.divisors, G L f z * (normL L (m/z) - (1-θ))

def frozen (L θ : ℝ) (f : ℝ → ℝ) (m : ℕ) :=
  ∑ z ∈ m.divisors, G L f z * max (θ - normL L z) 0

lemma negative_zero (s : Tests X θ I h) (w : Window θ) :
    (∑ m ∈ I, h m * (G (lg X) w.f * negHalf (lg X) θ) m) = 0 := by
  unfold G
  rw [mul_right_comm]
  apply s.cancel_li
  intro d _ hd
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun x hx => ?_
  obtain ⟨ha,hb,he⟩ := ad_product hx
  rw [← he, normL_mul _ ha hb] at hd
  change sf x.1 * liftW (lg X) w.f x.1 * (Z x.2 * min _ 0) = 0
  rcases le_or_gt (1-normL (lg X) x.1) (2 - 2*θ) with hr | hr
  · rw [liftW, w.bottom _ (hr.trans (le_max_right ..)), mul_zero, zero_mul]
  · rw [min_eq_right (by linarith),mul_zero,mul_zero]

lemma frozen_zero (s : Tests X θ I h) (w : Window θ) :
    (∑ m ∈ I, h m * frozen (lg X) θ w.f m) = 0 := by
  unfold frozen
  apply s.cancel
  intro d _ hd
  rw [max_eq_right (by linarith),mul_zero]

lemma freeze_cost (s : Tests X θ I h) (w : Window θ) {m : ℕ} (hm : m ∈ I) :
    |model (lg X) θ w.f m - (G (lg X) w.f * negHalf (lg X) θ) m -
      frozen (lg X) θ w.f m| ≤ (4/lg X) * ∑ z ∈ m.divisors, |G (lg X) w.f z| := by
  unfold model frozen
  rw [mulDiv, ← sum_sub_distrib, ← sum_sub_distrib, Finset.mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z hz => ?_)
  have hd := Nat.pos_of_mem_divisors (div_mem hz)
  have hneg : negHalf (lg X) θ (m/z) = min (normL (lg X) (m/z) - (1-θ)) 0 := by
    change Z _ * _ = _
    rw [zpos hd,one_mul]
  have he := normL_mul (lg X) (Nat.pos_of_mem_divisors hz) hd
  rw [dmem hz] at he
  rw [hneg, ← mul_sub, ← mul_sub, abs_mul, mul_comm (4/lg X)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hmax (x : ℝ) : x - min x 0 = max x 0 := by
    rcases le_total x 0 with h1|h1
    · rw [min_eq_left h1, max_eq_right h1, sub_self]
    · rw [min_eq_right h1, max_eq_left h1, sub_zero]
  rw [hmax]
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [show normL (lg X) (m/z) - (1-θ) - (θ-normL (lg X) z) = normL (lg X) m - 1
      by linarith, abs_sub_comm]
  exact s.near hm

lemma model_bound (s : Tests X θ I h) (w : Window θ) {u : ℝ} (hu : 1 ≤ u)
    (hL : lg X = u^3) :
    |∑ m ∈ I, h m * model (lg X) θ w.f m| ≤
      4/lg X * ((X:ℝ)*(1 + w.C * (1+(8*u)^2))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_G w s.le s.sub hu hL)
    (div_nonneg (by norm_num) s.pos.le))
  rw [← sub_zero (∑ m ∈ I, h m * _), ← negative_zero s w,
      ← sub_zero ((∑ m ∈ I, h m * _) - _), ← frozen_zero s w,
      ← sum_sub_distrib, ← sum_sub_distrib, Finset.mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => ?_)
  rw [← mul_sub, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (s.bdd m hm)).trans (freeze_cost s w hm)

end DYSeparation

