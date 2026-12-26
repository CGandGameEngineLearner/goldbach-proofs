import Conjectures.TriangleLogSaving.Ra01.BoardScore

/-!
Use row supports for the first sixteen differentiations, and the
remaining homogeneous degree for each subsequent differentiation.
-/
namespace RAOne.LB
noncomputable section
open Finset Real LatinAsymptotics

def tailFac (q : ℕ) := (q.factorial:ℝ) / (q:ℝ)^q
lemma tailFac_pos (q : ℕ) : 0 < tailFac q := by
  cases q with
  | zero => simp [tailFac]
  | succ q => unfold tailFac; positivity

lemma tail_product (q : ℕ) : (∏ j ∈ range q, gurvitsG (q-j)) = tailFac q := by
  induction q with
  | zero => simp [tailFac]
  | succ q ih =>
    rw [prod_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, ih, Nat.sub_zero]
    have eg : gurvitsG (q+1) = ((q:ℝ)/(q+1))^q := by simp [gurvitsG]
    rw [eg, tailFac,tailFac,Nat.factorial_succ]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    have hqr : (0:ℝ) < q := by positivity
    push_cast
    rw [div_pow, pow_succ ((q:ℝ)+1)]
    field_simp

lemma tail_gain (m : ℕ) (hm : 16 ≤ m) :
    (∑ i : Fin m, if i.val < 16 then 0 else log (gurvitsG (m-i.val))) =
    log (tailFac (m-16)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < 16 then 0 else log (gurvitsG (m-i))) m]
  conv_lhs => arg 1; arg 1; rw [← Nat.add_sub_of_le hm]
  rw [sum_range_add]
  have h0 : (∑ i ∈ range 16, if i < 16 then (0:ℝ) else log (gurvitsG (m-i))) = 0 := by
    exact sum_eq_zero fun i hi => ite_eq_left (mem_range.mp hi)
  rw [h0,zero_add,← tail_product,Real.log_prod (fun i _ => (gurvitsG_pos _).ne')]
  refine sum_congr rfl fun i _ => ?_
  rw [ite_eq_right (by omega : ¬16+i<16), Nat.sub_add_eq]

variable {k m s : ℕ}
def order (h : k+(k+s) = m) : Ports k s ≃ Fin m :=
  ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans (finCongr h)

lemma left_val (h : k+(k+s) = m) (a : Fin k) : (left (order h) a).val = a.val := rfl
lemma right_val (h : k+(k+s) = m) (a : Fin k) : (right (order h) a).val = k+a.val := rfl
lemma free_val (h : k+(k+s) = m) (i : Fin s) : (free (order h) i).val = k+(k+i.val) := rfl

def copies (k : ℕ) : ℕ := if k = 16 then 1 else 2

lemma active_gain (E : Fin k → Fin m → Bool) (h : k+(k+s) = m) (hk : k = 16 ∨ k = 8)
    (U V : ℝ) :
    (∑ i, if i.val < 16 then U + V * width (board (order h) E) i else 0) =
    16*U + V * copies k * (∑ j, (colDeg E j : ℝ)) := by
  rw [sum_rows (order h), ← Nat.cast_sum, ← degree_col, Nat.cast_sum]
  have h1 (a : Fin k) : a.val < 16 := by omega
  have h3 (i : Fin s) : ¬k+(k+i.val)<16 := by omega
  simp only [left_val, right_val, free_val, width_left, width_right, h1, h3, ↓reduceIte]
  rcases hk with h16|h8
  · simp [h16,copies,sum_add_distrib,← mul_sum]
  · have h2 (a : Fin k) : k+a.val<16 := by omega
    simp only [h2,↓reduceIte,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,← mul_sum,
      nsmul_eq_mul, mul_zero, add_zero]
    norm_num [h8,copies]
    ring

lemma gain_lower (E : Fin k → Fin m → Bool) (h : k+(k+s) = m) (hk : k = 16 ∨ k = 8)
    {U V : ℝ} (hu : ∀ v : ℕ, v ≤ m → U+V*v ≤ log (gurvitsG v)) :
    16*U + V * copies k * (∑ j, (colDeg E j : ℝ)) + log (tailFac (m-16)) ≤
      gain (board (order h) E) := by
  let A := board (order h) E
  rw [← active_gain E h hk, ← tail_gain m (by omega), ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hw : width A i ≤ m := by
    refine (sum_le_sum (g := fun _ => (1:ℕ)) (fun j _ => ?_)).trans_eq (by simp)
    split <;> simp
  split
  · rw [add_zero]
    exact (hu _ hw).trans (log_le_log (gurvitsG_pos _) (gurvitsG_antitone (min_le_right _ _)))
  · rw [zero_add]
    exact log_le_log (gurvitsG_pos _) (gurvitsG_antitone (min_le_left _ _))

end
end RAOne.LB
