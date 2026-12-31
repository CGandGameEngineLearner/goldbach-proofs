import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.PoisObserve

noncomputable section
open MeasureTheory TothPTL
open Classical
namespace PTLStep

variable {d m : ℕ} {β : ℝ}

def dose (R : RWData d) (β : ℝ) (B : Finset (Lat d)) (F : Mark d → ℝ)
    (x : Lat d) (n : ℕ) (ξ : R.Ξ) : ℝ :=
  if rwPos R x ξ (((n : ℝ) + 1) * β) = x then
    F (recYR R β ξ x (n + 1)) / hitsB B (recYR R β ξ x (n + 1)) else 0

def walk (R : RWData d) (β : ℝ) (B : Finset (Lat d)) (F : Mark d → ℝ) : ℝ :=
  ∑ x ∈ B, ∑' n : ℕ, ∫ ξ, dose R β B F x n ξ ∂R.ν

private lemma dose_nonneg (R : RWData d) (β : ℝ) (B : Finset (Lat d))
    {F : Mark d → ℝ} (hp : ∀ a, 0 ≤ F a) (x : Lat d) (n : ℕ) (ξ : R.Ξ) :
    0 ≤ dose R β B F x n ξ :=
  ite_nonneg (div_nonneg (hp _) (Nat.cast_nonneg _)) le_rfl

lemma walk_nonneg (R : RWData d) (β : ℝ) (B : Finset (Lat d))
    {F : Mark d → ℝ} (hp : ∀ a, 0 ≤ F a) : 0 ≤ walk R β B F :=
  Finset.sum_nonneg fun x _ => tsum_nonneg fun n => integral_nonneg (dose_nonneg R β B hp x n)

private lemma dose_le (R : RWData d) (β : ℝ) (B : Finset (Lat d))
    {F : Mark d → ℝ} (hp : ∀ a, F a ≤ 1) (x : Lat d) (n : ℕ) (ξ : R.Ξ) :
    dose R β B F x n ξ ≤
      ({ξ' | rwPos R x ξ' (((n : ℝ) + 1) * β) = x}).indicator (fun _ => (1:ℝ)) ξ := by
  simp only [dose,Set.indicator,Set.mem_ofPred_eq]
  split_ifs
  · let a := recYR R β ξ x (n+1)
    by_cases h : hitsB B a = 0
    · simp [a] at h
      simp [h]
    have hpos : (1:ℝ) ≤ hitsB B a := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
    exact div_le_one_of_le₀ ((hp _).trans hpos) (Nat.cast_nonneg _)
  · exact le_rfl

private lemma dose_int (R : RWData d) (β : ℝ) (B : Finset (Lat d))
    {F : Mark d → ℝ} (hm : Measurable F) (hp : ∀ a, F a ∈ Set.Icc (0:ℝ) 1)
    (x : Lat d) (n : ℕ) : Integrable (dose R β B F x n) R.ν := by
  have hr : Measurable (fun ξ => recYR R β ξ x (n + 1)) :=
    measurable_const.prodMk (measurable_pi_iff.mpr fun u => measurable_rwPos R x _)
  have hret : MeasurableSet {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x} :=
    measurable_rwPos R x (((n : ℝ) + 1) * β) (MeasurableSet.singleton x)
  have hd : Measurable (dose R β B F x n) :=
    Measurable.ite hret ((hm.comp hr).div
      ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
        ((measurable_hitsB B).comp hr))) measurable_const
  refine Integrable.of_bound hd.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (dose_nonneg R β B (fun a => (hp a).1) x n ξ)]
  exact (dose_le R β B (fun a => (hp a).2) x n ξ).trans (by
    unfold Set.indicator
    split_ifs <;> norm_num)

lemma dose_summ (hd : 3 ≤ d) (hβ : 1 ≤ β) (R : RWData d) (B : Finset (Lat d))
    {F : Mark d → ℝ} (hm : Measurable F) (hp : ∀ a, F a ∈ Set.Icc (0:ℝ) 1) (x : Lat d) :
    Summable (fun n => ∫ ξ, dose R β B F x n ξ ∂R.ν) := by
  obtain ⟨_,_,ht⟩ := rw_tail_sum_bound d hd
  refine (ht R x hβ 1 le_rfl).1.of_nonneg_of_le
    (fun n => integral_nonneg (dose_nonneg R β B (fun a => (hp a).1) x n)) ?_
  intro n
  have hret : MeasurableSet {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x} :=
    measurable_rwPos R x (((n : ℝ) + 1) * β) (MeasurableSet.singleton x)
  have h := integral_mono (dose_int R β B hm hp x n)
    ((integrable_const (1:ℝ)).indicator hret) (dose_le R β B (fun a => (hp a).2) x n)
  rw [integral_indicator_const _ hret,smul_eq_mul,mul_one,Measure.real] at h
  exact h

lemma walk_mono (hd : 3 ≤ d) (hβ : 1 ≤ β) (R : RWData d) (B : Finset (Lat d))
    {F G : Mark d → ℝ} (hm : Measurable F) (hm' : Measurable G)
    (hp : ∀ a, F a ∈ Set.Icc (0:ℝ) 1) (hp' : ∀ a, G a ∈ Set.Icc (0:ℝ) 1)
    (hle : ∀ a, F a ≤ G a) : walk R β B F ≤ walk R β B G := by
  refine Finset.sum_le_sum fun x _ => (dose_summ hd hβ R B hm hp x).tsum_le_tsum
    (fun n => integral_mono (dose_int R β B hm hp x n)
      (dose_int R β B hm' hp' x n) fun ξ => ?_) (dose_summ hd hβ R B hm' hp' x)
  unfold dose
  split_ifs
  · exact div_le_div_of_nonneg_right (hle _) (Nat.cast_nonneg _)
  · exact le_rfl

lemma walk_bins (hd : 3 ≤ d) (hβ : 1 ≤ β) (R : RWData d) (B : Finset (Lat d))
    (c : Mark d → Fin m) (hm : ∀ i, MeasurableSet (bins c i)) (w : Fin m → ℝ) :
    walk R β B (fun a => w (c a)) = ∑ i, rateR R β B (bins c) i * w i := by
  let P (i : Fin m) (a : Mark d) : ℝ := if c a = i then 1 else 0
  have hP (i : Fin m) : Measurable (P i) :=
    Measurable.ite (hm i) measurable_const measurable_const
  have hp (i : Fin m) (a : Mark d) : P i a ∈ Set.Icc (0:ℝ) 1 := by
    unfold P
    split_ifs <;> simp
  have hr (i : Fin m) : rateR R β B (bins c) i = walk R β B (P i) := by
    refine Finset.sum_congr rfl fun x _ => tsum_congr fun n =>
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    by_cases h : rwPos R x ξ (((n:ℝ)+1)*β) = x
    · by_cases h' : c (recYR R β ξ x (n+1)) = i <;> simp [bins,dose,P,h,h']
    · simp [dose,h]
  simp_rw [hr,walk,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun i _ =>
    (dose_summ hd hβ R B (hP i) (hp i) x).mul_right (w i))]
  refine tsum_congr fun n => ?_
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ => (dose_int R β B (hP i) (hp i) x n).mul_const (w i))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  by_cases h : rwPos R x ξ (((n:ℝ)+1)*β) = x
  · dsimp only
    rw [Finset.sum_eq_single (c (recYR R β ξ x (n+1))) (fun i _ hi => by
      simp [P,dose,Ne.symm hi]) (fun hx => absurd (Finset.mem_univ _) hx)]
    simp [dose,P,div_eq_mul_inv,mul_comm]
  · simp [dose,h]

end PTLStep
end
