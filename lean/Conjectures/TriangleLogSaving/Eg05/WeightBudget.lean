import Conjectures.TriangleLogSaving.Eg05.CloudSide

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {A : Side} {x : Twin} {M W α β : ℕ} {H : ℤ}

structure Budget (A : Side) (M W : ℕ) (w : ℤ → Twin → ℂ) (u : Twin → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ u x
  cap : ∀ H, ∀ x ∈ A.twins, ‖w H x‖ ≤ u x
  total : ∑ x ∈ A.twins, u x ≤ (W:ℝ)^20*M^4
  energy : ∑ H ∈ heights M W, ∑ x ∈ A.good, ‖w H x‖^2 ≤ (W:ℝ)^30*M^6
  repeated : ∀ H ∈ heights M W, H ≠ 0 →
    ∑ x ∈ A.bad, ‖w H x‖ ≤ (W:ℝ)^20*M^3

def fullCap (M W : ℕ) (x : Twin) := 5*(W:ℝ)^9*loss M x

def cutCap (W : ℕ) (_ : Twin) := (W:ℝ)^12

lemma Span.absorb (r : Span M W) {k m : ℕ} (h : k < m) {a : ℝ} (ha : a ≤ 100) :
    a*(W:ℝ)^k ≤ (W:ℝ)^m := by
  have hh : (100:ℝ) ≤ W := by exact_mod_cast r.wide
  calc
    _ ≤ W*(W:ℝ)^k := mul_le_mul_of_nonneg_right (ha.trans hh) (by positivity)
    _ = (W:ℝ)^(k+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h

lemma Span.absorb_two (r : Span M W) {k m : ℕ} (h : k+1 < m) {a : ℝ} (ha : a ≤ 10000) :
    a*(W:ℝ)^k ≤ (W:ℝ)^m := by
  have hh : (100:ℝ) ≤ W := by exact_mod_cast r.wide
  calc
    _ ≤ (W:ℝ)^2*(W:ℝ)^k := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = (W:ℝ)^(2+k) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

lemma Span.power (r : Span M W) {k m : ℕ} (h : k ≤ m) : (W:ℝ)^k ≤ (W:ℝ)^m :=
  pow_le_pow_right₀ (by exact_mod_cast r.pos) h

lemma Span.positive (r : Span M W) : (0 : ℝ) < W := by exact_mod_cast r.pos
lemma Span.Mpositive (r : Span M W) : (0 : ℝ) < M := by exact_mod_cast r.mpos

lemma bad_subset (A : Side) : A.bad ⊆ A.twins := filter_subset _ _
lemma good_subset (A : Side) : A.good ⊆ A.twins := filter_subset _ _

lemma Valid.bad_size (h : Valid A M W) : A.bad.card ≤ M^3 := by
  let f (x : Twin) : Vec := (x.1.1,x.1.2,x.2.2)
  have hb : A.bad.card ≤ (range M ×ˢ range M ×ˢ range M).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      have ht := bad_subset A hx
      exact mem_product.mpr ⟨mem_range.mpr (h.Dmem ht).hi,mem_product.mpr
        ⟨mem_range.mpr (h.Gmem ht).hi,mem_range.mpr (h.Gmem' ht).hi⟩⟩
    · intro x hx y hy he
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      obtain ⟨h3,h4⟩ := Prod.mk.inj h2
      have e := (mem_filter.mp hx).2.symm.trans (h1.trans (mem_filter.mp hy).2)
      exact Prod.ext (Prod.ext h1 h3) (Prod.ext e h4)
  simpa [card_product,pow_succ,mul_assoc] using hb

namespace Valid

variable (h : Valid A M W) (r : Span M W) (l : PairSize W α β)
include h r

lemma bad_cap (H : ℤ) (hne : H ≠ 0) (hh : H.natAbs ≤ M^6) :
    ∑ x ∈ A.bad, (if (x.1.1:ℤ) ∣ H then fullCap M W x else 0) ≤ (W:ℝ)^20*M^3 := by
  have h0 : (∑ x ∈ A.twins,
        if x.1.1=x.2.1 ∧ (x.1.1:ℤ) ∣ H then (loss M x : ℝ) else 0) ≤ 2*(W:ℝ)*M^3 :=
    by exact_mod_cast h.loss_bad r H hne hh
  calc
    _ = 5*(W:ℝ)^9*(∑ x ∈ A.twins,
        if x.1.1=x.2.1 ∧ (x.1.1:ℤ) ∣ H then (loss M x : ℝ) else 0) := by
      rw [Side.bad,sum_filter,mul_sum]
      exact sum_congr rfl fun i _ => by simp [fullCap,ite_and,mul_ite]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left h0 (by positivity)).trans ?_
      exact le_trans (le_of_eq (by ring : 5*(W:ℝ)^9*(2*W*M^3) = 10*W^10*(M:ℝ)^3))
        (mul_le_mul_of_nonneg_right (r.absorb (by decide) (by norm_num)) (by positivity))

lemma pointwise_budget {w : ℤ → Twin → ℂ} (hw : ∀ H, ∀ x ∈ A.twins, ‖w H x‖ ≤ (W:ℝ)^12) :
    Budget A M W w (cutCap W) := by
  refine ⟨fun _ => by unfold cutCap; positivity, hw, ?_, ?_, ?_⟩
  · unfold cutCap
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul (r.power (by decide)) (by exact_mod_cast h.twinCard)
      (by positivity) (by positivity)
  · have hc : (A.good.card:ℝ) ≤ (M:ℝ)^4 :=
      by exact_mod_cast (card_le_card (good_subset A)).trans h.twinCard
    have ht : ((heights M W).card:ℝ) ≤ 3*(W:ℝ)^2*M^2 := by exact_mod_cast height_card r
    refine (sum_le_sum fun H _ => sum_le_sum fun x hx =>
      pow_le_pow_left₀ (norm_nonneg _) (hw H x (good_subset A hx)) 2).trans ?_
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    refine (mul_le_mul ht (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity) (by positivity)).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (r.absorb (show 26 < 30 by decide) (le_of_lt (show (3:ℝ)<100 by norm_num))) (by positivity))
    exact le_of_eq (by ring)
  · intro H _ _
    refine (sum_le_sum fun x hx => hw H x (bad_subset A hx)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul (r.power (by decide)) (by exact_mod_cast h.bad_size)
      (by positivity) (by positivity)

include l

lemma full_energy :
    ∑ H ∈ heights M W, ∑ x ∈ A.good, ‖A.full α β H x‖^2 ≤ (W:ℝ)^30*M^6 := by
  let F (H : ℤ) (x : Twin) := if x.1.2 = x.2.2 → (x.1.2:ℤ) ∣ H then
    (dup M x.1.2 x.2.2 : ℝ)^2 else 0
  have hp (H) (x) : 0 ≤ F H x := by unfold F; split <;> positivity
  have he : (∑ H ∈ heights M W, ∑ x ∈ A.twins, F H x) ≤ 6*(W:ℝ)^3*M^6 := by
    unfold F
    exact_mod_cast h.loss_good r
  have hd (H) (x) (hx : x ∈ A.good) :
      ‖A.full α β H x‖^2 ≤ 25*(W:ℝ)^18*F H x := by
    by_cases hz : A.full α β H x = 0
    · rw [hz,norm_zero,zero_pow (by decide)]
      exact mul_nonneg (by positivity) (hp _ _)
    obtain ⟨v,hv⟩ := Side.full_support hz
    obtain ⟨ht,hn⟩ := mem_filter.mp hx
    have hs := h.full_point r l H ht
    rw [loss,dup,ite_eq_right hn,one_mul] at hs
    unfold F
    rw [ite_eq_left (h.second_dvd ht hv)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans_eq (by ring)
  refine (sum_le_sum fun H _ => sum_le_sum fun x hx => hd H x hx).trans ?_
  simp only [← mul_sum]
  have hh := (sum_le_sum (s:=heights M W) (fun H _ =>
    sum_le_sum_of_subset_of_nonneg (good_subset A) (fun x _ _ => hp H x))).trans he
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (r.absorb_two (show 21+1 < 30 by decide) (show (150:ℝ) ≤ 10000 by norm_num)) (by positivity))
  exact le_of_eq (by ring)

lemma full_budget : Budget A M W (A.full α β) (fullCap M W) := by
  refine ⟨fun _ => by unfold fullCap; positivity,fun H _ hx => h.full_point r l H hx,?_,h.full_energy r l,?_⟩
  · unfold fullCap
    rw [← mul_sum]
    have h0 : ∑ x ∈ A.twins, (loss M x : ℝ) ≤ 4*(M:ℝ)^4 := by exact_mod_cast h.loss_sum
    refine (mul_le_mul_of_nonneg_left h0 (by positivity)).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (r.absorb (show 9 < 20 by decide) (show (20:ℝ) ≤ 100 by norm_num)) (by positivity))
    exact le_of_eq (by ring)
  · intro H hh hn
    refine le_trans (sum_le_sum ?_) (h.bad_cap r H hn ((mem_heights.mp hh).trans r.height_size))
    intro x hx
    by_cases h0 : A.full α β H x = 0
    · rw [h0,norm_zero]; unfold fullCap; split <;> positivity
    obtain ⟨v,hv⟩ := Side.full_support h0
    obtain ⟨ht,he⟩ := mem_filter.mp hx
    rw [ite_eq_left (h.first_dvd ht hv he)]
    exact h.full_point r l _ ht

end Valid
end EG05
end
