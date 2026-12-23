import Conjectures.TriangleLogSaving.Bn03.KernelOps

/-! The displacement n(log n − log m) stays at least one half from zero
off the diagonal. Near the diagonal its distance to the integer n−m
is at most a constant times its square divided by n. -/

noncomputable section
namespace WindowBN
open VariationBI
namespace Detect

variable {n m Q : ℕ} {a : ℝ}

lemma arg_bracket (hn : 0 < n) (hm : 0 < m) :
    (n:ℝ)-m ≤ arg n m ∧ (m:ℝ)*arg n m ≤ n*((n:ℝ)-m) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hm' hn')
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hn' hm')
  rw [Real.log_div hm'.ne' hn'.ne'] at h₁
  rw [Real.log_div hn'.ne' hm'.ne'] at h₂
  have h₃ := (le_div_iff₀ hn').mp (le_sub_iff_add_le.mp h₁)
  have h₄ := (le_div_iff₀ hm').mp (le_sub_iff_add_le.mp h₂)
  unfold arg
  constructor
  · linarith only [h₃]
  · linarith only [mul_le_mul_of_nonneg_left h₄ hn'.le]

lemma arg_gap (hn : 0 < n) (hm : 0 < m) (hne : m ≠ n) : 1/2 ≤ |arg n m| := by
  obtain ⟨hl,hu⟩ := arg_bracket hn hm
  rcases lt_or_gt_of_ne hne with h|h
  · have hm' : (m : ℝ)+1 ≤ n := by exact_mod_cast h
    linarith only [hm',hl,le_abs_self (arg n m)]
  · have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hnm : (n : ℝ)+1 ≤ m := by exact_mod_cast h
    have hs : 1/2 ≤ -arg n m := by
      apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
      have hh := mul_nonneg (sub_nonneg.mpr hn')
        (sub_nonneg.mpr (show 1 ≤ (m:ℝ)-n by linarith))
      linarith only [hn',hnm,hu,hh]
    exact hs.trans (neg_le_abs _)

lemma far (hn : 0 < n) (hm : 0 < m) (h : n > 2*m ∨ m > 2*n) :
    (n:ℝ) ≤ 2 * |arg n m| := by
  obtain ⟨hl,hu⟩ := arg_bracket hn hm
  rcases h with h|h
  · have h' : 2*(m:ℝ) < n := by exact_mod_cast h
    linarith only [h', hl, le_abs_self (arg n m)]
  · have h' : 2*(n:ℝ) < m := by exact_mod_cast h
    have hh : (n:ℝ) ≤ 2 * -arg n m := by
      apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
      linarith only [mul_le_mul_of_nonneg_left h'.le (Nat.cast_nonneg (α:=ℝ) n),hu]
    linarith only [hh, neg_le_abs (arg n m)]

lemma near (hn : 0 < n) (hm : 0 < m) (h₁ : n ≤ 2*m) (h₂ : m ≤ 2*n) :
    (n:ℝ) * |arg n m - ((n:ℝ)-m)| ≤ 8 * |arg n m|^2 := by
  obtain ⟨hl,hu⟩ := arg_bracket hn hm
  have h₁' : (n:ℝ) ≤ 2*m := by exact_mod_cast h₁
  have h₂' : (m:ℝ) ≤ 2*n := by exact_mod_cast h₂
  have h₃ : |(n:ℝ)-m| ≤ 2 * |arg n m| := by
    refine abs_le.mpr ⟨?_,?_⟩
    · apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
      linarith only [mul_le_mul_of_nonneg_right h₂' (abs_nonneg (arg n m)),hu,
        mul_le_mul_of_nonneg_left (neg_le_abs (arg n m)) (Nat.cast_nonneg (α:=ℝ) m)]
    · linarith only [hl,le_abs_self (arg n m),abs_nonneg (arg n m)]
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  rw [sq_abs] at h₄
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [mul_le_mul_of_nonneg_right h₁' (sub_nonneg.mpr hl),hu,h₄]

lemma osc_bounds (a d y : ℝ) : 0 ≤ osc a d y ∧ osc a d y ≤ 1 := by
  unfold osc
  refine ⟨sq_nonneg _,?_⟩
  rw [← sq_abs]
  simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (a*(y-d))) 2

lemma sieve_bounds (a : ℝ) (r : ℕ) (S : Finset ℕ) (y : ℝ) :
    0 ≤ sieve a r S y ∧ sieve a r S y ≤ 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => (osc_bounds ..).1),
    Finset.prod_le_one₀ (fun _ _ => (osc_bounds ..).1) (fun _ _ => (osc_bounds ..).2)⟩

lemma sieve_pos (hQ : 0 < Q) (ha : a = Real.pi/Q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range Q) {r : ℕ} (hr : r < Q) : 0 < sieve a r (A.erase r) 0 := by
  subst a
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hp : 0 < Real.pi / (Q:ℝ) := by positivity
  have hπ : (Real.pi / (Q:ℝ)) * Q = Real.pi := div_mul_cancel₀ _ hQ'.ne'
  have hr' : (r:ℝ) < Q := by exact_mod_cast hr
  apply Finset.prod_pos
  intro j hj
  obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
  have hu : (j:ℝ) < Q := by exact_mod_cast Finset.mem_range.mp (hA hj')
  have hl : -Real.pi < Real.pi / (Q:ℝ) * (0 - ((r:ℝ)-j)) := by
    linarith only [hπ,mul_lt_mul_of_pos_left
      (show -(Q:ℝ) < 0 - ((r:ℝ)-j) by linarith [Nat.cast_nonneg (α:=ℝ) j]) hp]
  have hh : Real.pi / (Q:ℝ) * (0 - ((r:ℝ)-j)) < Real.pi :=
    (mul_lt_mul_of_pos_left (by linarith [Nat.cast_nonneg (α:=ℝ) r]) hp).trans_eq hπ
  apply sq_pos_of_ne_zero
  rw [ne_eq, Real.sin_eq_zero_iff_of_lt_of_lt hl hh]
  exact mul_ne_zero hp.ne' (sub_ne_zero.mpr (by
    have h : (j:ℝ) ≠ r := by exact_mod_cast hne
    exact fun h' => h (by linarith)))

lemma residue_sin (hQ : 0 < Q) (ha : a = Real.pi/Q) (n m : ℕ) (y : ℝ) :
    |Real.sin (a*(y - (((n % Q:ℕ):ℝ) - ((m % Q:ℕ):ℝ))))| ≤
       a * |y - ((n:ℝ)-m)| := by
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have h₁ : ((n % Q:ℕ):ℝ) + Q * ((n/Q:ℕ):ℝ) = n := by exact_mod_cast Nat.mod_add_div n Q
  have h₂ : ((m % Q:ℕ):ℝ) + Q * ((m/Q:ℕ):ℝ) = m := by exact_mod_cast Nat.mod_add_div m Q
  have he : Real.sin (a*(((n:ℝ)-m) - (((n % Q:ℕ):ℝ) - ((m % Q:ℕ):ℝ)))) = 0 := by
    apply Real.sin_eq_zero_iff.mpr
    refine ⟨((n/Q:ℕ):ℤ) - ((m/Q:ℕ):ℤ), ?_⟩
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ha]
    field_simp
    linarith only [h₁,h₂]
  have ht := Real.abs_sin_sub_sin_le (a*(y - (((n % Q:ℕ):ℝ) - ((m % Q:ℕ):ℝ))))
    (a*(((n:ℝ)-m) - (((n % Q:ℕ):ℝ) - ((m % Q:ℕ):ℝ))))
  rw [he, sub_zero, ← mul_sub, sub_sub_sub_cancel_right, abs_mul,
    abs_of_pos (show 0 < a by rw [ha]; positivity)] at ht
  exact ht

end Detect
end WindowBN
end
