import Conjectures.Collatz.InverseSublinearBias.Regime

noncomputable section
open Finset
namespace SubBias

def rate (r : ℕ) : ℝ := 2*Real.pi * (2*(3^r*r)) + 1
def growth (r : ℕ) := (3:ℝ)^r * 4^r * (rate r + 1)
def Close (s : ℕ) (x y : ℝ) := (2:ℝ)^s * |x-y| ≤ 1

variable {r h i j n s t : ℕ} {x y p : ℝ}

lemma rate_ge (r : ℕ) : 1 ≤ rate r := le_add_of_nonneg_left (by positivity)
lemma rate_nonneg (r : ℕ) : 0 ≤ rate r := zero_le_one.trans (rate_ge r)

lemma growth_ge (r : ℕ) : 1 ≤ growth r := by
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
    (le_add_of_nonneg_left (rate_nonneg _))

lemma digits_bound {S : Finset ℕ} (hs : S ∈ (range h).powersetCard r) :
    (digits S:ℝ) ≤ 3^(r+1)*(r+1:ℝ)*2^(h+1) := by
  obtain ⟨he,hc⟩ := mem_powersetCard.mp hs
  have u : digits S ≤ ∑ _ ∈ S, 3^(r+1)*2^(h+1) := by
    apply sum_le_sum
    intro i hi
    have ht : later S i ≤ S.card := card_filter_le ..
    have hu := mem_range.mp (he hi)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [sum_const,smul_eq_mul,hc] at u
  have v : digits S ≤ 3^(r+1)*(r+1)*2^(h+1) := by
    rw [Nat.mul_assoc,Nat.mul_left_comm]
    exact u.trans (Nat.mul_le_mul_right _ (by omega))
  exact_mod_cast v

lemma freq_dist (r i j : ℕ) (x y : ℝ) :
    |freq r x i j - freq r y i j| ≤ 2*|x-y| := by
  rw [show freq r x i j - freq r y i j = -2*(x-y)/3^r/3^r by unfold freq root; ring,
    abs_div,abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by positivity : (0:ℝ)<3^r)]
  have h := one_le_pow₀ (n:=r) (by norm_num : (1:ℝ) ≤ 3)
  exact (div_le_self (by positivity) h).trans (div_le_self (by positivity) h)

lemma amp_dist (k n i j : ℕ) (x y : ℝ) :
    ‖amp k n (freq (k+1) x i j)‖ - ‖amp k n (freq (k+1) y i j)‖ ≤
      ways (k+1) (n+1)*(rate (k+1)*(2^(n+1)*|x-y|)) := by
  refine (norm_sub_norm_le ..).trans ?_
  simp only [amp,amplitude,Nat.add_sub_cancel,← sum_sub_distrib]
  let b := rate (k+1)*(2^(n+1)*|x-y|)
  calc
    _ ≤ ∑ _S ∈ (range n).powersetCard k, b := by
      refine (norm_sum_le ..).trans ?_
      apply sum_le_sum
      intro S hs
      refine (ep_dist ..).trans ?_
      rw [← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (digits S))]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (freq_dist ..) (digits_bound hs)
        (by positivity) (by positivity)) (by positivity : (0:ℝ) ≤ 2*Real.pi)).trans ?_
      unfold b rate
      push_cast
      linarith only [mul_nonneg (show 0 ≤ (2:ℝ)^(n+1) by positivity) (abs_nonneg (x-y))]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_powersetCard,card_range,ways,ite_eq_right (by omega),
        Nat.add_sub_cancel,Nat.add_sub_cancel]

lemma cap_dist (hr : 0 < r) (h i : ℕ) (x y : ℝ) :
    cap r h (root r x i) - cap r h (root r y i) ≤ ways r h * (rate r*(2^h*|x-y|)) := by
  cases h with
  | zero => simp [cap_small hr hr,ways]
  | succ n =>
    cases r with
    | zero => omega
    | succ k =>
      obtain ⟨j,hj,ej⟩ := cap_attain (k+1) (n+1) (root (k+1) x i)
      rw [ej]
      refine (sub_le_sub_left (cap_ge _ _ (root _ y i) hj) _).trans ?_
      rw [coeff_amp,coeff_amp,Nat.succ_sub_one]
      exact amp_dist k n i j x y

lemma branch_dist (r h i : ℕ) (x y : ℝ) :
    |branch r h x i - branch r h y i| ≤ 2^h*|x-y| := by
  rw [branch,branch,root,root,← mul_sub,← sub_div,add_sub_add_right_eq_sub,abs_mul,
    abs_div,abs_of_pos (by positivity : (0:ℝ)<2^h),abs_of_pos (by positivity : (0:ℝ)<3^r)]
  exact mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num)))
    (by positivity)

lemma Close.step (he : Close s x y) (hh : h ≤ s) (r i : ℕ) :
    Close (s-h) (branch r h x i) (branch r h y i) := by
  refine le_trans (mul_le_mul_of_nonneg_left (branch_dist ..) (by positivity : (0:ℝ) ≤ 2^(s-h))) ?_
  rwa [← mul_assoc,← pow_add,Nat.sub_add_cancel hh]

lemma off_near (hr : 14 ≤ r) (hi : ¬Primary r (round (2*x)) i) (h : ℕ) :
    cap r h (root r x i) ≤ smallToll r * minor r h +
      ways r h * (rate r*(2^h*|residual x|)) := by
  have hu : |x-(round (2*x):ℝ)/2| ≤ |residual x| := by
    rw [show x-(round (2*x):ℝ)/2 = -residual x/2 by unfold residual; ring,
      abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg (residual x)]
  apply le_trans (sub_le_iff_le_add'.mp (cap_dist (by omega : 0 < r) h i x (round (2*x)/2)))
  exact add_le_add (cap_off hr hi h)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (by positivity)) (rate_nonneg _)) (ways_nonneg ..))

lemma off_point (ht : Tick (residual x) t) (hi : ¬Primary r (round (2*x)) i)
    (hh : h ≤ t) : ∃ y, Level r y ∧ Close (t-h) (branch r h x i) y := by
  let z := round (2*x)
  let y := branch r h (z/2) i
  have e : 2*y*3^r = (↑(2^h*(z+2*i):ℤ):ℝ) := by
    unfold y branch root; push_cast; field_simp
  refine ⟨y,⟨⟨_,e⟩,fun b hb => hi ((cop32 r h).dvd_of_dvd_mul_left
    ((integral_iff _ _ _ e).mp ⟨b,hb⟩))⟩,?_⟩
  apply Close.step _ hh
  unfold Close
  rw [show x-(z:ℝ)/2 = -residual x/2 by unfold z residual; ring,abs_div,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [ht.2]

lemma amplify (hp : 0 < p) (hq : p < 1) (hr : 0 < r) (n j : ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ h i, f h i ≤ ways r h * (1+p/2)^h * ((rate r + 1)*growth r^j)) :
    (∑ h ∈ range (n+1), wt p r h * (∑ i ∈ range (3^r), f h i)) ≤ growth r^(j+1) := by
  let C := (3:ℝ)^r*((rate r+1)*growth r^j)
  have hg := zero_le_one.trans (growth_ge r)
  have ht := rate_nonneg r
  have hc : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ (∑ h ∈ range (n+1), prob p r h * (1+p/2)^h)*C := by
      rw [sum_mul]
      apply sum_le_sum
      intro h _
      refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hf h i)) (wt_nonneg hp.le hq.le ..)).trans_eq ?_
      rw [sum_const,nsmul_eq_mul,card_range,prob]
      unfold C
      push_cast
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (prob_tilt hp hq hr n) hc).trans_eq ?_
      unfold C
      rw [pow_succ (growth r),growth]
      ring

lemma basic_charge {f : ℝ} (hf : f ≤ growth r^j)
    (h : ℕ) (z : ℝ) :
    cap r h z*f ≤ ways r h*((rate r+1)*growth r^j) := by
  have ht := zero_le_one.trans (growth_ge r)
  exact (mul_le_mul_of_nonneg_left hf (cap_nonneg ..)).trans
    (mul_le_mul (cap_le ..) (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (rate_nonneg _))) (by positivity) (ways_nonneg ..))

lemma U_upper (hp : 0 < p) (hq : p < 1) (hr : 0 < r) (n j : ℕ) (x : ℝ) :
    U p r n j x ≤ growth r^j := by
  induction j generalizing x with
  | zero => simp [U]
  | succ j ih =>
    rw [U,kernel]
    unfold row
    apply amplify hp hq hr
    intro h i
    rw [mul_right_comm]
    exact (basic_charge (ih _) h _).trans (le_mul_of_one_le_right
      (mul_nonneg (ways_nonneg ..) (mul_nonneg (by linarith [rate_ge r])
        (pow_nonneg (zero_le_one.trans (growth_ge r)) _))) (one_le_pow₀ (by linarith)))

lemma scaled_gap (hp : 0 < p) (hq : p < 1) (hr : 0 < r) (hc : Close s x y) (hh : h ≤ s)
    (i : ℕ) :
    (cap r h (root r x i)-cap r h (root r y i)) * (1+p/2)^(s-h) ≤ ways r h * rate r := by
  refine (mul_le_mul_of_nonneg_right (cap_dist hr h i x y) (by positivity)).trans ?_
  rw [mul_assoc, mul_assoc (rate r)]
  apply mul_le_mul_of_nonneg_left _ (ways_nonneg ..)
  apply mul_le_of_le_one_right (rate_nonneg ..)
  have hv := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+p/2) (by linarith : 1+p/2 ≤ 2) (s-h)
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (2:ℝ)^h*|x-y|)).trans ?_
  rwa [mul_right_comm,← pow_add,Nat.add_sub_of_le hh]

lemma smooth (hp : 0 < p) (hq : p < 1) (hr : 0 < r) (n j : ℕ)
    (hc : Close s x y) : (U p r n j x-U p r n j y)*(1+p/2)^s ≤ growth r^j := by
  induction j generalizing x y s with
  | zero => simp [U]
  | succ j ih =>
    rw [U,kernel,kernel,← sum_sub_distrib,sum_mul]
    simp only [row,← mul_sub,← sum_sub_distrib,mul_assoc (wt p r _),sum_mul]
    apply amplify hp hq hr
    intro h i
    let a := cap r h (root r x i)
    let b := cap r h (root r y i)
    let f := U p r n j (branch r h x i)
    let g := U p r n j (branch r h y i)
    let α := 1+p/2
    have hα : 1 ≤ α := by unfold α; linarith
    have h0 : 0 ≤ α := zero_le_one.trans hα
    have hf : 0 ≤ f := U_nonneg hp.le hq.le ..
    have hg : 0 ≤ g := U_nonneg hp.le hq.le ..
    have hb : 0 ≤ b := cap_nonneg ..
    have hh' := zero_le_one.trans (growth_ge r)
    change (a*f-b*g)*α^s ≤ ways r h*α^h*((rate r+1)*growth r^j)
    rw [mul_right_comm (ways r h)]
    rcases le_total s h with hh | hh
    · exact mul_le_mul ((sub_le_self _ (mul_nonneg hb hg)).trans
        (basic_charge (U_upper hp hq hr n j _) h _))
        (pow_le_pow_right₀ hα hh) (by positivity)
        (mul_nonneg (ways_nonneg ..) (mul_nonneg (by linarith [rate_ge r]) (by positivity)))
    rw [show α^s=α^(s-h)*α^h by rw [← pow_add,Nat.sub_add_cancel hh],← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h1 : (a-b)*α^(s-h)*f ≤ ways r h*rate r*growth r^j :=
      mul_le_mul (scaled_gap hp hq hr hc hh i) (U_upper hp hq hr n j _) hf
        (mul_nonneg (ways_nonneg ..) (rate_nonneg ..))
    have h2 : b*((f-g)*α^(s-h)) ≤ ways r h*growth r^j :=
      (mul_le_mul_of_nonneg_left (ih (hc.step hh r i)) hb).trans
        (mul_le_mul_of_nonneg_right (cap_le ..) (by positivity))
    linarith only [h1,h2]

end SubBias
