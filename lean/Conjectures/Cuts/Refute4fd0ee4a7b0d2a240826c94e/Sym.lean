import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Maximal

/- Symmetrization. The two independent samples can be interchanged on any
   subset of coordinates. Their differences then form a Walsh polynomial
   on just those coordinates at which the samples disagree. -/

noncomputable section
namespace Quarter
open Finset BH04
open scoped Classical

variable {E : Type} [Fintype E]

lemma average_comm {D : Type} [Fintype D] (p : D → ℝ) (q : E → ℝ)
    (f : (D → Bool) → (E → Bool) → ℝ) :
    probE p (fun x => probE q (f x)) = probE q (fun y => probE p (fun x => f x y)) := by
  simp only [probE,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma average_prod_on (q : E → ℝ) (J : Finset E) (g : E → Bool → ℝ) :
    probE q (fun x => ∏ i ∈ J, g i (x i)) =
      ∏ i ∈ J, (q i * g i true + (1-q i) * g i false) := by
  let h : E → Bool → ℝ := fun i b => if i ∈ J then g i b else 1
  have hJ : univ.filter (fun i => i ∈ J) = J := by ext; simp
  have he (x : E → Bool) : (∏ i ∈ J, g i (x i)) = ∏ i, h i (x i) := by
    unfold h; rw [←prod_filter,hJ]
  simp only [he,probE_prod_indep]
  rw [←hJ]
  conv_rhs => rw [prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ J <;> simp [h,hi]

def pairAvg (q : E → ℝ) (F : (E → Bool) → (E → Bool) → ℝ) :=
  probE q (fun x => probE q (F x))

def switched (w x y : E → Bool) (i : E) := if w i then x i else y i

lemma pair_switch (q : E → ℝ) (F : (E → Bool) → (E → Bool) → ℝ) (w : E → Bool) :
    pairAvg q (fun x y => F (switched w x y) (switched w y x)) = pairAvg q F := by
  let R := (E → Bool) × (E → Bool)
  let h : R → R := fun z => (switched w z.1 z.2,switched w z.2 z.1)
  have hm : Function.Involutive h := by
    intro z; apply Prod.ext <;> funext i <;> cases hw : w i <;> simp [h,switched,hw]
  let wt := fun x : E → Bool => ∏ i, if x i then q i else 1-q i
  have hw (z : R) : wt (h z).1 * wt (h z).2 = wt z.1 * wt z.2 := by
    unfold wt
    rw [←prod_mul_distrib, ←prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    cases hb : w i <;> simp [h,switched,hb,mul_comm]
  let H : R → ℝ := fun z => wt z.1 * wt z.2 * F z.1 z.2
  have hh : (∑ z : R, H (h z)) = ∑ z : R, H z := Equiv.sum_comp hm.toPerm H
  unfold H at hh
  simp_rw [hw] at hh
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  simp only [pairAvg,probE,Finset.mul_sum,←mul_assoc]
  exact hh

lemma pair_signs (q : E → ℝ) (F : (E → Bool) → (E → Bool) → ℝ) :
    pairAvg q F =
      pairAvg q (fun x y => probE coin fun w => F (switched w x y) (switched w y x)) := by
  let G := fun w x y : E → Bool => F (switched w x y) (switched w y x)
  calc _ = probE (coin (E:=E)) (fun _ => pairAvg q F) := (average_const ..).symm
    _ = probE coin (fun w => pairAvg q (G w)) :=
      average_congr _ fun w => (pair_switch q F w).symm
    _ = _ := by
      unfold pairAvg
      rw [average_comm coin q (fun w x => probE q (G w x))]
      exact average_congr q fun x => average_comm coin q (fun w y => G w x y)

def gap (x y : E → Bool) (i : E) : ℝ := (if x i then 1 else 0) - (if y i then 1 else 0)
def active (S : Finset (Finset E)) (x y : E → Bool) :=
  S.filter fun J => ∀ i ∈ J, x i ≠ y i

omit [Fintype E] in
lemma gap_abs (x y : E → Bool) (i : E) : |gap x y i| ≤ 1 := by
  cases hx : x i <;> cases hy : y i <;> norm_num [gap,hx,hy]

omit [Fintype E] in
lemma gap_swap (x y w : E → Bool) (i : E) :
    gap (switched w x y) (switched w y x) i = gap x y i * sig w i := by
  cases he : w i <;> simp [sig,switched,gap,he]

lemma gap_mean (q : E → ℝ) (x : E → Bool) (J : Finset E) :
    probE q (fun y => ∏ i ∈ J, gap x y i) = ∏ i ∈ J, etaE q i x := by
  rw [show (fun y => ∏ i ∈ J, gap x y i) = fun y : E → Bool =>
    ∏ i ∈ J, ((if x i then 1 else 0) - (if y i then 1 else 0) : ℝ) from rfl]
  rw [average_prod_on q J (fun i b => (if x i then 1 else 0) - (if b then 1 else 0))]
  refine prod_congr rfl fun i _ => ?_
  simp only [etaE, Bool.false_eq_true,↓reduceIte]
  ring

lemma support_prob (q : E → ℝ) (J : Finset E) :
    pairAvg q (fun x y => if ∀ i ∈ J, x i ≠ y i then 1 else 0) =
    ∏ i ∈ J, 2 * q i * (1-q i) := by
  have he (x y : E → Bool) : (if ∀ i ∈ J, x i ≠ y i then (1:ℝ) else 0) =
      ∏ i ∈ J, if x i ≠ y i then (1:ℝ) else 0 := by
    split
    · rename_i h; exact (prod_eq_one fun i hi => ite_eq_left (h i hi)).symm
    · rename_i h; push Not at h
      obtain ⟨i,hi,h⟩ := h
      exact (prod_eq_zero hi (ite_eq_right (not_not.mpr h))).symm
  let g : E → Bool → ℝ := fun i b => if b then 1 - q i else q i
  have hy (x : E → Bool) : probE q (fun y => if ∀ i ∈ J, x i ≠ y i then 1 else 0) =
      ∏ i ∈ J, g i (x i) := by
    simp_rw [he]
    rw [average_prod_on q J (fun i b => if x i ≠ b then 1 else 0)]
    exact prod_congr rfl fun i _ => by cases hi : x i <;> simp [g]
  unfold pairAvg
  simp_rw [hy]
  rw [average_prod_on]
  exact prod_congr rfl fun i _ => by simp [g]; ring

lemma active_card_mean (q : E → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (l : ℕ) :
    pairAvg q (fun x y => ((active (univ.powersetCard l) x y).card : ℝ)) ≤
      (2 * ∑ i, q i)^l := by
  let S := (univ : Finset E).powersetCard l
  let F := fun (J : Finset E) (x y : E → Bool) => if ∀ i ∈ J, x i ≠ y i then (1:ℝ) else 0
  have he (x y : E → Bool) : ((active S x y).card : ℝ) = ∑ J ∈ S, F J x y := by
    unfold active F
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change pairAvg q (fun x y => ((active S x y).card:ℝ)) ≤ _
  calc _ = ∑ J ∈ S, pairAvg q (F J) := by
          simp only [pairAvg,he]
          simp_rw [probE_sum q S (fun J y => F J _ y)]
          exact probE_sum q S (fun J x => probE q (F J x))
    _ ≤ ∑ J ∈ S, ∏ i ∈ J, 2*q i := by
      refine sum_le_sum fun J _ => ?_
      rw [show pairAvg q (F J) = _ from support_prob q J]
      refine prod_le_prod₀ (fun i _ => mul_nonneg (mul_nonneg (by norm_num) (hq i).1)
        (sub_nonneg.mpr (hq i).2)) ?_
      exact fun i _ => mul_le_of_le_one_right (mul_nonneg (by norm_num) (hq i).1) (by linarith [(hq i).1])
    _ ≤ (∑ i, 2*q i)^l / (l.factorial : ℝ) := sum_prod_le_pow_div_fact univ
      (fun i => 2*q i) (fun i => mul_nonneg (by norm_num) (hq i).1) l
    _ ≤ _ := by
      rw [←mul_sum]
      exact div_le_self (pow_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun i _ => (hq i).1)) _)
        (by exact_mod_cast Nat.factorial_pos l)
end Quarter
