import Conjectures.Collatz.InverseSublinearBias.Tick

noncomputable section
open Finset
namespace SubBias

def unitGap (r : ℕ) : ℝ := (1/4)/3^(2*r)
def smallWin (r : ℕ) := (1/100)*(unitGap r)^2
def largeGap : ℝ := 1/64

variable {r t s w i : ℕ} {x p v e : ℝ}

lemma unitGap_pos (r : ℕ) : 0 < unitGap r := by unfold unitGap; positivity
lemma smallWin_pos (r : ℕ) : 0 < smallWin r := by unfold smallWin unitGap; positivity
lemma largeGap_pos : 0 < largeGap := by norm_num [largeGap]

lemma unitGap_le (hi : i < r-1) : unitGap r ≤ (1/4)/denom r i := by
  unfold unitGap denom
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

lemma tick_far (ht : Tick v t) (hi : i < r-1) (b : ℤ) :
    Far (unitGap r) (2^t*((v+b)/denom r i)) := by
  have h : Far (1/4) (2^t*v) := far_small (ht.mono le_rfl) (by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^t)]; exact ht.1)
  have u := ((h.addZ (2^t*b)).div (r+2+i)).weaken (unitGap_le hi)
  push_cast at u
  rw [← mul_div_assoc,mul_add]
  exact u

lemma tick_rebate (ht : Tick v t) (r : ℕ) :
    Rebate r t 2 v (fun _ => (unitGap r)^2) := by
  refine ⟨fun _ => sq_nonneg _,fun i hi b => ?_⟩
  simp only [amp_one,sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one,Nat.cast_ofNat]
  exact pair_gap (unitGap_pos _).le (tick_far ht hi b)

lemma previous_mass (hr : 1024 ≤ r) (hp : 0 < p) (hq : p ≤ 1/2) (ht : (t:ℝ)*p ≤ r) :
    1/100 ≤ rest p t (r-1) := by
  have hr' : (1024:ℝ) ≤ r := by exact_mod_cast hr
  have hq' : p ≤ 1 := by linarith
  by_cases h : t*p ≤ (r:ℝ)/2
  · have e := rest_markov hp.le hq' t (r-1)
    rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at e
    by_contra! he
    nlinarith
  · apply rest_lower hp.le hq' (by norm_num : (1:ℝ) ≤ 2)
    · unfold varB; nlinarith
    · rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]; linarith

theorem tick_pay (hr : 1024 ≤ r) (ht : Tick (residual x) t) (hp : 0 < p)
    (hq : p ≤ 1/4) (hm : (t:ℝ)*p ≤ r) (n : ℕ) :
    U p r n 1 x + (p/200)*smallWin r ≤ 1 + windowToll r 2 * (price r * p^6) := by
  have hq' : p ≤ 1/2 := by linarith
  refine le_trans ?_ (u1_total (by omega : 29 ≤ r) (by decide) (z:=round (2*x)) rfl
    (tick_rebate ht r) hp hq' (by push_cast; linarith) n)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [winning,← sum_mul]
  exact mul_le_mul_of_nonneg_right (previous_mass hr hp hq' hm) (sq_nonneg _)

/-- 每个相邻对损失的模。重叠的对在总和中至多计费两次。 -/
def debit (x : ℝ) (i : ℕ) := 2 - ‖ep (x*2^i)+ep (x*2^(i+1))‖

lemma debit_nonneg (x : ℝ) (i : ℕ) : 0 ≤ debit x i := by
  unfold debit
  refine sub_nonneg.mpr ((norm_add_le ..).trans ?_)
  rw [ep_norm,ep_norm]; norm_num

lemma debit_of_far (he : 0 ≤ e) (h : Far e (x*2^i)) : e^2 ≤ debit x i := by
  unfold debit
  rw [pow_succ (2:ℝ) i,← mul_assoc]
  linarith only [pair_gap he h]

lemma pairs_total (x : ℝ) (w : ℕ) :
    ∑ i ∈ range w, debit x i ≤ 2*((↑(w+1:ℕ):ℝ)-‖amp 1 (w+1) x‖) := by
  let f := fun i : ℕ => ep (x*2^i)
  have g : (2:ℂ) * amp 1 (w+1) x =
      (∑ i ∈ range w, (f i+f (i+1))) + (f w+f 0) := by
    rw [amp_one,two_mul,sum_add_distrib]
    change (∑ i ∈ range (w+1), f i) + (∑ i ∈ range (w+1), f i) = _
    conv_lhs => lhs; rw [sum_range_succ]
    conv_lhs => rhs; rw [sum_range_succ']
    ring
  have e := norm_add_le (∑ i ∈ range w, (f i+f (i+1))) (f w+f 0)
  rw [← g,norm_mul,Complex.norm_ofNat] at e
  have h := e.trans (add_le_add (norm_sum_le ..) (norm_add_le ..))
  unfold f at h
  rw [ep_norm,ep_norm] at h
  unfold debit
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_succ]
  linarith only [h]

lemma debit_from_hits {α : Type} {T : Finset α} {g : α → ℕ}
    (hw : 0 < w) (he : 0 ≤ e) (hg : Set.InjOn g (↑T)) (hb : ∀ j ∈ T, g j+1 < w)
    (hf : ∀ j ∈ T, Far e (x*2^(g j))) :
    ‖amp 1 w x‖ ≤ w - (T.card:ℝ)*(e^2/2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  have hs : T.image g ⊆ range m := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by have := hb j hj; omega)
  have h : (∑ _ ∈ T, e^2) ≤ ∑ i ∈ range m, debit x i := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => debit_nonneg ..))
    rw [sum_image hg]
    exact sum_le_sum fun j hj => debit_of_far he (hf j hj)
  rw [sum_const,nsmul_eq_mul] at h
  linarith only [h,pairs_total x m]

end SubBias
