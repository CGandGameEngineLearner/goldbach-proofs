import Conjectures.Collatz.BasinAnchor.Magnitude

open Finset
noncomputable section
namespace AnchorFusion

/-- A single path of length at most b suffices, with the unused bits free. -/
def can (b : ℕ) (x : St) := ∀ n : ℕ, b ≤ n → tail n x + (1/2:ℝ)^n ≤ 1

lemma can_more {b a : ℕ} (h : b ≤ a) {x : St} (p : can b x) : can a x :=
  fun n hn => p n (h.trans hn)

lemma can_left {b : ℕ} {x : St} (p : can b (left x)) : can (b+1) x := by
  rintro (_|n) hn
  · omega
  have e := p n (by omega)
  rw [pow_succ]
  change (tail n (left x) + tail n (right x)) / 2 + _ ≤ 1
  linarith only [e,(tail_bounds n (right x)).2]

lemma can_right {b : ℕ} {x : St} (p : can b (right x)) : can (b+1) x := by
  rintro (_|n) hn
  · omega
  have e := p n (by omega)
  rw [pow_succ]
  change (tail n (left x) + tail n (right x)) / 2 + _ ≤ 1
  linarith only [e,(tail_bounds n (left x)).2]

lemma can_zero (b : ℕ) : can b ⟨0,0⟩ := by
  intro n _
  have h : tail n ⟨0,0⟩ ≤ 0 := by
    apply le_trans (tail_mono _ (Nat.zero_le _))
    simp [tail,ev,live]
  linarith only [h,pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := n)]

lemma can_small (b : ℕ) (c : ℤ) (h : c.natAbs ≤ b) : can (3*b) ⟨0,c⟩ := by
  induction b generalizing c with
  | zero =>
    rw [show c = 0 by omega]
    exact can_zero _
  | succ b ih =>
    by_cases he : c % 2 = 0
    · apply can_more (b := 3*b+1) (by omega)
      apply can_left
      simp only [left,he,ite_true]
      exact ih _ (by omega)
    by_cases h1 : c = 1 ∨ c = -1
    · apply can_more (b := 3) (by omega)
      rcases h1 with rfl|rfl
      · apply can_left
        apply can_left
        apply can_right
        exact can_zero _
      · apply can_right
        apply can_left
        apply can_right
        exact can_zero _
    have finish (d : ℤ) (hd : d % 2 ≠ 0) (hd' : ((d-1)/2).natAbs ≤ b) :
        can (3*b+1) ⟨1,d⟩ := by
      apply can_right
      have e : right ⟨1,d⟩ = ⟨0, |(d-1)/2|⟩ := by simp [right,hd,pack]
      rw [e]
      apply ih
      simp only [abs_eq_max_neg]
      omega
    apply can_more (b := 3*b+1+1) (by omega)
    by_cases ho : ((3*c+1)/2) % 2 = 0
    · apply can_right
      simp only [right,he,ite_false,ite_true]
      exact finish _ (by omega) (by omega)
    · apply can_left
      simp only [left,he,ite_false]
      exact finish _ ho (by omega)

lemma tail_cost_shift (n m : ℕ) (x : St) :
    cost n live x ≤ cost n (tail m) x + m := by
  have h := cost_add n m live x
  rw [Nat.add_comm n m,cost_add] at h
  have h' : cost m live x ≤ (m:ℝ) := by
    calc
      _ ≤ ∑ _ ∈ range m, (1:ℝ) := sum_le_sum fun i _ => (tail_bounds i x).2
      _ = _ := by simp
  have hn : 0 ≤ cost m (ev n live) x := cost_nn (fun y => (tail_bounds n y).1) _ _
  unfold tail
  linarith only [h,h',hn]

lemma pay_zero :
    ∃ (m : ℕ) (A : ℝ), 0 < A ∧ ∀ x,
      200000000 * layer 0 x + A * tail m x ≤ A * live x + potential x := by
  obtain ⟨b,hb⟩ := exists_nat_gt ((200000000:ℝ)^2)
  let m := 3*b
  let A := (200000000:ℝ) / (1/2:ℝ)^m
  have ha : 0 < A := by unfold A; positivity
  refine ⟨m,A,ha,fun x => ?_⟩
  have htl : tail m x ≤ live x := tail_mono x (Nat.zero_le _)
  have hmul := mul_le_mul_of_nonneg_left htl ha.le
  have hp := potential_nn x
  by_cases h : x.k = 0 ∧ x.c ≠ 0
  · have e : layer 0 x = 1 := by simp [layer,h.1,live,h.2]
    rw [e]
    by_cases hs : x.c.natAbs ≤ b
    · have e' : live x = 1 := by simp [live,h.1,h.2]
      have hx : x = (⟨0,x.c⟩ : St) := by cases x; simp_all
      have u : can m x := hx.symm ▸ can_small b x.c hs
      have v := mul_le_mul_of_nonneg_left (u m le_rfl) ha.le
      have iden : A * (1/2:ℝ)^m = 200000000 := div_mul_cancel₀ _ (by positivity)
      rw [e']
      linarith only [v,iden,hp]
    · have h1 : (b:ℝ) ≤ ((|x.c| : ℤ):ℝ) := by
        have hh : (b:ℤ) ≤ |x.c| := by simp only [abs_eq_max_neg]; omega
        exact_mod_cast hh
      have big : 200000000 ≤ potential x := by
        simp only [potential,h.1,pow_zero,one_mul,size,mag,div_one]
        exact (Real.le_sqrt_of_sq_le (hb.le.trans h1))
      linarith only [big,hmul]
  · have hh : layer 0 x = 0 := by
      by_cases hz : x.k = 0
      · have hc : x.c = 0 := by tauto
        simp [layer,hz,hc,live]
      · simp [layer,hz]
    rw [hh]
    linarith only [hmul,hp]

lemma budget_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ n x, budget n x ≤ C * (1 + height x + size x) := by
  obtain ⟨m,A,ha,h⟩ := pay_zero
  refine ⟨A * m + 3, by positivity, fun n x => ?_⟩
  have hh := cost_mono h n x
  rw [cost_plus,cost_scale,cost_scale,cost_plus,cost_scale] at hh
  have e := mul_le_mul_of_nonneg_left (tail_cost_shift n m x) ha.le
  have v := potential_cost n x
  have w : potential x ≤ size x := mul_le_of_le_one_left (size_nn x)
    (pow_le_one₀ rho_pos.le rho_le)
  have a : 0 ≤ A * m := by positivity
  have y := height_nn x
  have s := size_nn x
  have z : budget n x = 1 + height x + cost n (layer 0) x := rfl
  linarith only [hh,e,v,w,z,a,y,s,mul_nonneg a y,mul_nonneg a s]

theorem scalar_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n x, tail n x * Real.sqrt n ≤ C * (1 + height x + size x) := by
  obtain ⟨A,hA,h⟩ := budget_uniform
  refine ⟨125*A,by positivity,fun n x => ?_⟩
  linarith only [tail_of_budget n x,h n x]

end AnchorFusion
end
