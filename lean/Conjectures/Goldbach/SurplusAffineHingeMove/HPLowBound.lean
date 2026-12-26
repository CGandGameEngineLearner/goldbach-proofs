import Conjectures.Goldbach.SurplusAffineHingeMove.HPeelReflect
namespace NianAffineMove.Peel
open Finset
noncomputable section
variable {N p : ℕ} {P T : Finset ℕ} {h z : ℝ}

lemma left_small (hL : 0 < Real.log N) (hc : P.card ≤ 2) (hp : p ∈ P) (z : ℝ) :
    |left N P z| ≤ 2 * u N p := by
  have hc' : (P.erase p).card ≤ 1 := by rw [card_erase_of_mem hp]; omega
  have h2 : (2:ℝ)^(P.erase p).card ≤ 2 := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc'
  have hl := left_lip N (P.erase p) z (z-u N p)
  rw [sub_sub_cancel,abs_of_nonneg (u_nn hL p)] at hl
  rw [← insert_erase hp,left_insert _ (notMem_erase _ _)]
  exact hl.trans (mul_le_mul_of_nonneg_right h2 (u_nn hL p))

lemma swing_small (hL : 0 < Real.log N) (hc : P.card ≤ 2) (hp : p ∈ P)
    (b : Bool) (h z : ℝ) :
    swing b h (left N P) z ≤ 4 * u N p := by
  cases b
  · simp only [swing,Bool.false_eq_true,ite_false]
    linarith only [left_small hL hc hp z, u_nn hL p]
  · simp only [swing,ite_true]
    exact (abs_sub _ _).trans ((add_le_add (left_small hL hc hp z)
      (left_small hL hc hp (z+h))).trans_eq (by ring))

lemma gain_nn (b : Bool) (h : ℝ) : 0 ≤ gain b h := by
  unfold gain
  split <;> positivity

lemma low_product (b : Bool) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hth : b = true → t ≤ |h|) (hc : T.card ≤ 2) (hp : ∀ p ∈ T, t ≤ u N p) :
    t ≤ gain b h * (∏ p ∈ T, (u N p)^(1/3:ℝ)) := by
  have hg : t^(1/40:ℝ) ≤ gain b h := by
    cases b
    · exact Real.rpow_le_one ht ht1 (by norm_num)
    · exact Real.rpow_le_rpow ht (hth rfl) (by norm_num)
  have he : (1/40:ℝ) + (1/3:ℝ) * T.card ≤ 1 := by
    have ht' : (T.card:ℝ) ≤ 2 := by exact_mod_cast hc
    linarith
  calc
    t = t^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ t^((1/40:ℝ) + (1/3:ℝ) * T.card) :=
      Real.rpow_le_rpow_of_exponent_ge' ht ht1 (by positivity) he
    _ = t^(1/40:ℝ) * ∏ _p ∈ T, t^(1/3:ℝ) := by
      rw [Real.rpow_add_of_nonneg ht (by norm_num) (by positivity),
        Real.rpow_mul_natCast ht,prod_const]
    _ ≤ _ := mul_le_mul hg (prod_le_prod₀ (fun _ _ => by positivity)
        (fun p hpt => Real.rpow_le_rpow ht (hp p hpt) (by norm_num)))
      (prod_nonneg (fun _ _ => by positivity)) (gain_nn b h)

lemma low_bound (hL : 0 < Real.log N) (hc : P.card ≤ 2) (hT : T ⊆ P)
    (hn : ∀ p ∈ P, 1 ≤ p ∧ p ≤ N) (hz : -4 ≤ z) (hh : |h| ≤ 1) (b : Bool) :
    swing b h (left N P) z ≤ 4 * gain b h * (∏ p ∈ T, (u N p)^(1/3:ℝ)) := by
  have hmove : swing true h (left N P) z ≤ 4*|h| := by
    have hl := left_lip N P z (z+h)
    rw [sub_add_cancel_left,abs_neg] at hl
    have h2 : (2:ℝ)^P.card ≤ 4 := by
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc).trans_eq (by norm_num)
    exact hl.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  have h1 : swing b h (left N P) z / 4 ≤ 1 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
    cases b
    · rcases P.eq_empty_or_nonempty with he|⟨p,hp⟩
      · subst P
        simp only [swing,Bool.false_eq_true,ite_false,left_empty,
          abs_of_nonneg (le_max_left (0:ℝ) (-z)),one_mul]
        exact max_le (by norm_num) (by linarith)
      · exact (swing_small hL hc hp false h z).trans
          (by linarith [u_top hL (hn p hp).1 (hn p hp).2])
    · linarith only [hmove,hh]
  rw [mul_assoc, ← div_le_iff₀' (by norm_num : (0:ℝ) < 4)]
  refine low_product b (div_nonneg (swing_nonneg _ _ _ _) (by norm_num)) h1 ?_
    ((card_le_card hT).trans hc) ?_
  · rintro rfl
    exact (div_le_iff₀' (by norm_num : (0:ℝ) < 4)).mpr hmove
  · exact fun _ hp => (div_le_iff₀' (by norm_num : (0:ℝ) < 4)).mpr (swing_small hL hc (hT hp) _ _ _)

end
end NianAffineMove.Peel
