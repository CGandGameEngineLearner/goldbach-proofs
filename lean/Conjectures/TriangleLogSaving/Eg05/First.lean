import Conjectures.TriangleLogSaving.Eg05.PickCap

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05
open EG05.Local EG05.Uniform

variable {M P W K C C' A F D E k : ℕ} {B : Oct Segment} {m : Menu}
  {J : Finset ℕ} {c : ℝ}

def chosen (m : Menu) (M : ℕ) (B : Oct Segment) (J : Finset ℕ) :=
  (J ×ˢ (color B).points).filter fun w => m.val M w.1 w.2 ≠ 0

lemma chosen_mem {w : Walk} (hw : w ∈ chosen m M B J) :
    w.1 ∈ J ∧ w.2 ∈ (color B).points ∧ m.works w := by
  obtain ⟨hv,hi⟩ := mem_filter.mp hw
  exact ⟨(mem_product.mp hv).1,(mem_product.mp hv).2,m.yields hi⟩

lemma Menu.nonneg (m : Menu) (M k : ℕ) (B : Oct Segment) : 0 ≤ m.sum M k B := by
  exact sum_nonneg fun _ _ => mul_nonneg (weight_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (Choice.value_nonneg ..)
      (Choice.value_nonneg ..)) (Choice.value_nonneg ..)) (Choice.value_nonneg ..))

lemma MenuBound.total (h : MenuBound M C' m) (r : Span M W) (J : Finset ℕ)
    (B : Oct Segment) :
    (∑ k ∈ J, m.sum M k B) ≤ EG05.cap C'^4 * ∑ w ∈ chosen m M B J, worth w := by
  rw [chosen,sum_filter,mul_sum,sum_product]
  refine sum_le_sum fun k _ => sum_le_sum fun x _ => ?_
  change weight x * m.val M k x ≤ EG05.cap C'^4 * (if m.val M k x ≠ 0 then weight x else 0)
  split_ifs with hx
  · exact (mul_le_mul_of_nonneg_left (h.cap r k x) (weight_nonneg _)).trans_eq (mul_comm ..)
  · simp [not_ne_iff.mp hx]

lemma Shape.error_cost (g : Shape B M W A F D E) (r : Span M W) (hk : K ≤ W)
    (hc : 1 ≤ (W:ℝ)*c) :
    (K:ℝ)^2 * height M^2 *((M:ℝ)^8 / (W:ℝ)^70) ≤ c*volume A F D E^2 := by
  have hp : 1 ≤ (W:ℝ) := by exact_mod_cast r.pos
  have hw : 0 < (W:ℝ) := by linarith
  have hm : (M:ℝ)^8 ≤ (W:ℝ)^8*volume A F D E^2 := by
    rw [show (M:ℝ)^8=((M:ℝ)^4)^2 by ring]
    exact (pow_le_pow_left₀ (by positivity) g.volume_low 2).trans_eq (by ring)
  have ht : (K:ℝ)^2 ≤ (W:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hk 2
  have hh : height M^2 ≤ (W:ℝ)^4 :=
    (pow_le_pow_left₀ (pos_height _).le (height_upper r) 2).trans_eq (by ring)
  apply (mul_le_mul (mul_le_mul ht hh (sq_nonneg _) (by positivity))
    (div_le_div_of_nonneg_right hm (by positivity)) (by positivity) (by positivity)).trans
  have hi : (W:ℝ)⁻¹ ≤ c := (inv_le_iff_one_le_mul₀ hw).mpr (hc.trans_eq (mul_comm ..))
  apply le_trans _ (mul_le_mul_of_nonneg_right hi (sq_nonneg _))
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (show 14 ≤ 69 by decide))
    (sq_nonneg (volume A F D E))
  exact le_trans (le_of_eq (by ring)) (hu.trans_eq (by field_simp))

lemma Setup.profit (s : Setup m M P W C k) (tr : Transfers C)
    (r : Level M P W) (hw : C ≤ W) (hm : W^C ≤ M)
    (g : Shape B M W A F D E) (hv : Fits (color B) M)
    (hi : ∀ x ∈ (color B).points, immersed M x)
    (hs : K ≤ W) (hk : k ≤ 2*K)
    (hc : 1 ≤ (W:ℝ)*c) (hp : 8*c ≤ localConstant * (height M^2*m.factor)) :
    c*volume A F D E^2 ≤ (K:ℝ)^2*height M^2*m.sum M k B := by
  have h₀ := s.first tr r hw hm g hv hi
  have hk₀ := s.p.kp
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h₀
  have h₁ := mul_le_mul_of_nonneg_left h₀ (sq_nonneg (height M))
  have h₂ : (k:ℝ)^2 ≤ 4*(K:ℝ)^2 :=
    (pow_le_pow_left₀ (by positivity) (show (k:ℝ) ≤ 2*K by exact_mod_cast hk) 2).trans_eq (by ring)
  have hu := m.nonneg M k B
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ height M^2 *
      (m.sum M k B + (M:ℝ)^8/(W:ℝ)^70) by positivity)
  linarith only [h₁,h₃,g.error_cost r.toSpan hs hc,
    mul_le_mul_of_nonneg_right hp (sq_nonneg (volume A F D E))]

def price (c : ℝ) (C' : ℕ) := c/(2*cap C'^4)
lemma price_pos (hc : 0 < c) (C' : ℕ) : 0 < price c C' :=
  div_pos hc (mul_pos (by norm_num) (pow_pos (cap_pos _) _))

theorem Shape.first (g : Shape B M W A F D E) (h : MenuBound M C' m) (tr : Transfers C)
    (r : Level M P W) (hw : C ≤ W) (hm : W^C ≤ M)
    (hv : Fits (color B) M) (hi : ∀ x ∈ (color B).points, immersed M x)
    (setup : ∀ k ∈ J, Setup m M P W C k)
    (hk : ∀ k ∈ J, k ≤ 2*K) (hs : K ≤ W)
    (hj : (K:ℝ) ≤ 2*J.card*height M) (hK : 0 < K)
    (hc₀ : 0 < c) (hc : 1 ≤ (W:ℝ)*c) (hp : 8*c ≤ localConstant * (height M^2*m.factor)) :
    price c C'*volume A F D E^2 ≤ (K:ℝ)*height M^3 * ∑ w ∈ chosen m M B J, worth w := by
  have he := sum_le_sum fun k hₖ =>
    (setup k hₖ).profit tr r hw hm g hv hi hs (hk _ hₖ) hc hp
  rw [sum_const,nsmul_eq_mul,←mul_sum] at he
  have hu := he.trans (mul_le_mul_of_nonneg_left (h.total r.toSpan J B) (by positivity))
  have hl := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ c*volume A F D E^2)
  have hh := pos_height M
  have hn := cap_pos C'
  rw [price,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (K:ℝ))
  have hf := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*height M)
  exact hl.trans (le_trans (le_of_eq (by ring)) (hf.trans_eq (by ring)))

end EG05
end
