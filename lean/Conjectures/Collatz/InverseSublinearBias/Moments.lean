import Conjectures.Collatz.InverseSublinearBias.Trials

noncomputable section
open Finset
namespace SubBias

def avg (p : ℝ) (n : ℕ) (f : ℝ → ℝ) := ∑ i ∈ range (n+1), bp p n i * f i

def varB (p : ℝ) (n : ℕ) := (n:ℝ)*p*(1-p)
def zB (p : ℝ) (n : ℕ) (x : ℝ) := x-n*p

variable {p : ℝ} {n : ℕ}

lemma avg_rec (p : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    avg p (n+1) f = avg p n (fun i => p*f (i+1)+(1-p)*f i) := by
  have e : ∑ i ∈ range (n+1), bp p n (i+1)*f (↑(i+1:ℕ)) + bp p n 0 * f 0 =
      ∑ i ∈ range (n+1), bp p n i*f i := by
    have t := sum_range_succ' (fun i => bp p n i * f i) (n+1)
    rw [sum_range_succ,bp_lt _ (by omega : n < n+1),zero_mul,add_zero,Nat.cast_zero] at t
    exact t.symm
  have b : bp p (n+1) 0 = (1-p)*bp p n 0 := by rw [bp_zero,bp_zero,pow_succ']
  unfold avg
  rw [sum_range_succ',b,Nat.cast_zero]
  simp only [mul_add,sum_add_distrib,mul_left_comm (bp p n _) p,
    mul_left_comm (bp p n _) (1-p),← mul_sum,← e]
  rw [mul_sum,mul_sum,← add_assoc,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [bp_rec,Nat.cast_succ]
    ring
  · ring

lemma avg_zero (p : ℝ) (n : ℕ) : avg p n (zB p n) = 0 := by
  unfold avg zB
  simp_rw [mul_sub,mul_comm (bp p n _),sum_sub_distrib,← mul_sum,bp_mean,bp_sum]
  ring

lemma avg_linear (p : ℝ) (n : ℕ) (f g : ℝ → ℝ) (a b : ℝ) :
    avg p n (fun i => f i + a*g i + b) = avg p n f + a*avg p n g + b := by
  unfold avg
  simp_rw [mul_add, mul_left_comm (bp p n _) a,sum_add_distrib,← mul_sum,← sum_mul,bp_sum,one_mul]

lemma varB_succ (p : ℝ) (n : ℕ) : varB p (n+1) = varB p n + p*(1-p) := by
  unfold varB; push_cast; ring

lemma avg_second (p : ℝ) (n : ℕ) : avg p n (fun i => (zB p n i)^2) = varB p n := by
  induction n with
  | zero => simp [avg,zB,varB]
  | succ n ih =>
    rw [avg_rec,varB_succ]
    have e (i : ℝ) :
        p * (zB p (n+1) (i+1))^2 + (1-p)*(zB p (n+1) i)^2 =
          (zB p n i)^2 + 0*zB p n i + p*(1-p) := by
      unfold zB
      push_cast
      ring
    simp_rw [e]
    rw [avg_linear,ih]
    ring

lemma avg_fourth_step (p : ℝ) (n : ℕ) :
    avg p (n+1) (fun i => (zB p (n+1) i)^4) =
      avg p n (fun i => (zB p n i)^4) + 6*p*(1-p)*varB p n + p*(1-p)*(1-3*p*(1-p)) := by
  rw [avg_rec]
  have e (i : ℝ) :
      p * (zB p (n+1) (i+1))^4 + (1-p)*(zB p (n+1) i)^4 =
        ((zB p n i)^4 + 6*p*(1-p)*(zB p n i)^2 + 0) +
          4*p*(1-p)*(1-2*p)*zB p n i + p*(1-p)*(1-3*p*(1-p)) := by
    have e₁ : zB p (n+1) (i+1) = zB p n i + (1-p) := by unfold zB; push_cast; ring
    have e₂ : zB p (n+1) i = zB p n i - p := by unfold zB; push_cast; ring
    rw [e₁,e₂]
    ring
  simp_rw [e]
  rw [avg_linear,avg_linear,avg_zero,avg_second]
  ring

lemma avg_fourth (p : ℝ) (n : ℕ) :
    avg p n (fun i => (zB p n i)^4) ≤ varB p n + 3*(varB p n)^2 := by
  induction n with
  | zero => simp [avg,zB,varB]
  | succ n ih =>
    rw [avg_fourth_step,varB_succ]
    linarith only [ih,sq_nonneg (p*(1-p))]

/-- 在均值一侧截取概率的四次多项式。 -/
def testPoly (s y : ℝ) := (y-s/8)*(31*s/8-y)*(y+2*s)^2

lemma testPoly_le {s y : ℝ} (hs : 0 ≤ s) :
    testPoly s y ≤ if s/8 ≤ y then 144*s^4 else 0 := by
  unfold testPoly
  split
  next h =>
    by_cases he : y ≤ 31*s/8
    · calc
        _ ≤ (4*s^2)*((6*s)^2) := by
          apply mul_le_mul _ _ (sq_nonneg _) (by positivity)
          · nlinarith [sq_nonneg (y-2*s)]
          · gcongr <;> linarith
        _ = _ := by ring
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by linarith) (by linarith)) (sq_nonneg _)).trans (by positivity)
  next h =>
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by linarith) (by linarith)) (sq_nonneg _)

lemma test_expected (p : ℝ) (n : ℕ) {s a : ℝ} (he : s^2 = varB p n)
    (hs : 1 ≤ s^2) (ha : a = 1 ∨ a = -1) :
    2*s^4 ≤ avg p n (fun i => testPoly s (a*zB p n i)) := by
  let f := fun i => -(zB p n i)^4
  have hf : avg p n f = -avg p n (fun i => (zB p n i)^4) := by
    simp only [avg,f,mul_neg,sum_neg_distrib]
  have ht (i : ℝ) : testPoly s (a*zB p n i) =
      (f i + (12-31/64)*s^2*(zB p n i)^2 + 0)
        + ((16-31/16)*s^3*a)*zB p n i + -(31/16)*s^4 := by
    unfold f testPoly
    rcases ha with rfl | rfl <;> ring
  simp_rw [ht]
  rw [avg_linear,avg_linear,avg_zero,avg_second,hf,← he]
  have h := avg_fourth p n
  rw [← he] at h
  linarith only [h,mul_le_mul_of_nonneg_right hs (sq_nonneg s),sq_nonneg (s^2)]

lemma test_mass (hp : 0 ≤ p) (hq : p ≤ 1) (n : ℕ) {s a : ℝ} (hs : 0 < s)
    (he : s^2 = varB p n) (hu : 1 ≤ s^2) (ha : a = 1 ∨ a = -1) :
    1/100 ≤ ∑ i ∈ range (n+1), if s/8 ≤ a*zB p n i then bp p n i else 0 := by
  have h := test_expected p n he hu ha
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 144*s^4)
  refine le_trans (b:=2*s^4) (by linarith [sq_nonneg (s^2)]) (h.trans ?_)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  refine (mul_le_mul_of_nonneg_left (testPoly_le hs.le) (bp_nonneg hp hq n i)).trans_eq ?_
  split <;> ring

def pool (p : ℝ) (n : ℕ) (b : ℝ) := (range (n+1)).filter (fun i : ℕ => (i:ℝ)+b ≤ n*p)

variable {b : ℝ}

lemma sigma_exists (hb : 1 ≤ b) (hv : 64*b^2 ≤ varB p n) :
    ∃ s : ℝ, 0 < s ∧ s^2 = varB p n ∧ 1 ≤ s^2 ∧ 8*b ≤ s := by
  have h0 := Real.sqrt_nonneg (varB p n)
  have h1 := Real.sq_sqrt (show 0 ≤ varB p n by nlinarith)
  exact ⟨_, by nlinarith,h1,by nlinarith,by nlinarith⟩

lemma bp_left (hp : 0 ≤ p) (hq : p ≤ 1) (hb : 1 ≤ b) (hv : 64*b^2 ≤ varB p n) :
    1/100 ≤ ∑ i ∈ pool p n b, bp p n i := by
  obtain ⟨s,hs,he,hu,ht⟩ := sigma_exists hb hv
  refine (test_mass hp hq n hs he hu (.inr (rfl : (-1:ℝ) = -1))).trans ?_
  rw [pool,sum_filter]
  apply sum_le_sum
  intro i _
  have hi := bp_nonneg hp hq n i
  unfold zB
  split <;> split <;> linarith

lemma rest_lower {r : ℕ} (hp : 0 ≤ p) (hq : p ≤ 1) (hb : 1 ≤ b)
    (hv : 64*b^2 ≤ varB p n) (hm : (n:ℝ)*p < r+b) :
    1/100 ≤ rest p n r := by
  refine (bp_left hp hq hb hv).trans ?_
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => bp_nonneg hp hq ..)
  intro i hi
  exact mem_range.mpr (by exact_mod_cast (show (i:ℝ) < r by linarith [(mem_filter.mp hi).2]))

lemma rest_upper {r : ℕ} (hp : 0 ≤ p) (hq : p ≤ 1) (hb : 1 ≤ b)
    (hv : 64*b^2 ≤ varB p n) (hm : (r:ℝ) ≤ n*p+b) :
    1/100 ≤ 1-rest p n r := by
  obtain ⟨s,hs,he,hu,ht⟩ := sigma_exists hb hv
  have ht' := test_mass hp hq n hs he hu (.inl (rfl : (1:ℝ) = 1))
  have h0 : r ≤ n := by
    by_contra! h
    have ht0 : ∀ i ∈ range (n+1), (if s/8 ≤ 1*zB p n i then bp p n i else 0) = 0 := by
      intro i hi
      rw [ite_eq_right]
      unfold zB
      linarith [show (i:ℝ) < r by exact_mod_cast (show i < r by have := mem_range.mp hi; omega)]
    rw [sum_eq_zero ht0] at ht'
    norm_num at ht'
  rw [show 1 - rest p n r = ∑ i ∈ Ico r (n+1), bp p n i by
    rw [sum_Ico_eq_sub _ (by omega),bp_sum]; rfl]
  rw [← sum_filter] at ht'
  refine ht'.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => bp_nonneg hp hq ..))
  intro i hi
  obtain ⟨ha,hb'⟩ := mem_filter.mp hi
  unfold zB at hb'
  exact mem_Ico.mpr ⟨by exact_mod_cast (show (r:ℝ) ≤ i by linarith),mem_range.mp ha⟩

end SubBias
