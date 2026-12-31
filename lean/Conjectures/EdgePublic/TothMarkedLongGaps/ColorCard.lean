import Conjectures.EdgePublic.TothMarkedLongGaps.ColorVar
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open SymRankBasics SegmentSwapRanks Finset MeasureTheory
open scoped Classical
noncomputable section
variable {m : ℕ}
variable {ι : Type} [Fintype ι]

lemma card_ordin (c : ι → Fin (m+1)) :
    Fintype.card (BOrd c) = ∏ i, (BLen c i).factorial := by
  unfold BOrd
  rw [Fintype.card_pi]
  refine prod_congr rfl fun i _ => ?_
  unfold BLen
  rw [Fintype.card_equiv ((Fintype.equivFin (A c i.castSucc)).symm), Fintype.card_fin]

lemma pos_ordin (c : ι → Fin (m+1)) : 0 < (Fintype.card (BOrd c) : ℝ) := by
  rw [card_ordin]
  exact_mod_cast prod_pos (fun i _ => Nat.factorial_pos (BLen c i))

variable {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
    {q : W → Fin (m+1) → ℝ}

lemma int_pw (hq : Measurable q)
    (hs : ∀ w, (∀ i, 0 ≤ q w i) ∧ ∑ i, q w i = 1) (c : ι → Fin (m+1)) :
    Integrable (fun w => pw (q w) c) κ := by
  have h : Measurable fun w => pw (q w) c := by
    unfold pw
    exact Finset.measurable_prod _ (fun i _ => (measurable_pi_apply (c i)).comp hq)
  refine Integrable.of_bound h.aestronglyMeasurable 1 (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pw_nonneg (hs w).1 c)]
  exact pw_le (hs w).1 (hs w).2 c

omit [IsProbabilityMeasure κ] in
lemma integral_pw
    (hM : ∀ k : Fin (m+1) → ℕ, (∫ w, ∏ i, (q w i)^(k i) ∂κ) =
      (m.factorial:ℝ)*(∏ i, ((k i).factorial:ℝ))/((m+∑ i, k i).factorial:ℝ))
    (c : ι → Fin (m+1)) :
    (∫ w, pw (q w) c ∂κ) = (m.factorial:ℝ) *
      ((Fintype.card (BOrd c) : ℝ) * (N c).factorial) /
        ((m + Fintype.card ι).factorial:ℝ) := by
  let k := fun j => Fintype.card (A c j)
  have he (w : W) : pw (q w) c = ∏ j, (q w j)^(k j) := by
    simpa only [pw, k, A, prod_const, card_univ] using (Fintype.prod_fiberwise' c (q w)).symm
  have hc : ∑ j, k j = Fintype.card ι := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv c)
    rw [Fintype.card_sigma] at h
    exact h
  simp_rw [he]
  rw [hM k, hc, Fin.prod_univ_castSucc, card_ordin, Nat.cast_prod]
  rfl

theorem colorCard (ι : Type) [Fintype ι]
    {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
    {q : W → Fin (m+1) → ℝ} (hq : Measurable q)
    (hs : ∀ w, (∀ i, 0 ≤ q w i) ∧ ∑ i, q w i = 1)
    (hM : ∀ k : Fin (m+1) → ℕ, (∫ w, ∏ i, (q w i)^(k i) ∂κ) =
      (m.factorial:ℝ)*(∏ i, ((k i).factorial:ℝ))/((m+∑ i, k i).factorial:ℝ)) :
    Fintype.card (BData ι m) = (m+Fintype.card ι).factorial := by
  have hn : (∑ c : ι → Fin (m+1), ∫ w, pw (q w) c ∂κ) = 1 := by
    rw [← integral_finsetSum _ (fun c _ => int_pw hq hs c)]
    simp [pw_sum ι (hs _).2]
  simp_rw [integral_pw hM] at hn
  rw [← sum_div, div_eq_iff (by positivity), one_mul] at hn
  unfold BData
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  exact_mod_cast hn

def orderAvg (Z : ∀ c : ι → Fin (m+1), BOrd c → Equiv.Perm (Fin (N c)) → ℝ)
    (c : ι → Fin (m+1)) :=
  (1 / (Fintype.card (BOrd c) : ℝ)) * ∑ o, unifK (N c) (Z c o)

lemma colorReweight (hq : Measurable q)
    (hs : ∀ w, (∀ i, 0 ≤ q w i) ∧ ∑ i, q w i = 1)
    (hM : ∀ k : Fin (m+1) → ℕ, (∫ w, ∏ i, (q w i)^(k i) ∂κ) =
      (m.factorial:ℝ)*(∏ i, ((k i).factorial:ℝ))/((m+∑ i, k i).factorial:ℝ))
    (Z : ∀ c : ι → Fin (m+1), BOrd c → Equiv.Perm (Fin (N c)) → ℝ) :
    (1 / ((m+Fintype.card ι).factorial:ℝ)) *
      (∑ c : ι → Fin (m+1), ∑ o : BOrd c, ∑ ρ : Equiv.Perm (Fin (N c)), Z c o ρ) =
     (∫ w, ∑ c, pw (q w) c * orderAvg Z c ∂κ) / (m.factorial:ℝ) := by
  rw [integral_finsetSum _ (fun c _ => (int_pw hq hs c).mul_const (orderAvg Z c)),
    mul_sum, sum_div]
  refine sum_congr rfl fun c _ => ?_
  rw [integral_mul_const, integral_pw hM, orderAvg]
  simp only [unifK, ← mul_sum]
  have ht := pos_ordin c
  have hf : 0 < (m.factorial:ℝ) := by positivity
  have hn : 0 < ((N c).factorial:ℝ) := by positivity
  field_simp

end
end Mark783
