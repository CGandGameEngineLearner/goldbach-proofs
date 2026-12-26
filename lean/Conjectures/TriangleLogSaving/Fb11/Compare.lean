import Conjectures.TriangleLogSaving.Fb11.Label
import Conjectures.TriangleLogSaving.Fb11.Model
import Conjectures.TriangleLogSaving.Fb11.Edge
import Conjectures.TriangleLogSaving.Fb11.Cutoff
import Conjectures.TriangleLogSaving.Fb11.Transfer

noncomputable section
namespace FB11
open scoped Classical
open Filter Finset

def toll (Y : ℕ) (b : ℝ) (x : ℕ) : ℝ :=
  (if x ∈ bad Y then 3 * L Y else 0) +
  (if x.Prime then 50 else 0) + |f Y b x|

lemma toll_nonneg {Y : ℕ} (b : ℝ) (hY : 1 ≤ Y) (x : ℕ) : 0 ≤ toll Y b x := by
  have hl : 0 ≤ L Y := Real.log_nonneg (by exact_mod_cast hY)
  unfold toll
  split_ifs <;> positivity

theorem f_bound (b : ℝ) (hb : exponent b) :
    ∀ᶠ Y : ℕ in atTop, ∀ x ∈ box Y, |f Y b x| ≤ 10 := by
  filter_upwards [amp_bound b hb] with Y ha
  intro x hx
  have hu := abs_le.mp (ha x hx)
  have hs := semi_le Y b x
  simp only [f]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem toll_mass (b : ℝ) (hb : exponent b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ Y : ℕ in atTop,
    (∑ x ∈ box Y, toll Y b x) ≤ C * Y / L Y := by
  obtain ⟨C,hC,hT⟩ := thin_bound
  obtain ⟨B,hB,hP⟩ := prime_bound
  obtain ⟨S,hS,hD⟩ := semi_bound b hb
  refine ⟨3*C+52*B+S,by linarith,?_⟩
  filter_upwards [hT,hP,hD,amp_bound b hb,eventually_ge_atTop 2] with Y ht hp hd ha hy
  have hl : 0 < L Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hh : ∀ x ∈ box Y, toll Y b x ≤
      (if x ∈ bad Y then 3 * L Y else 0) + (if x.Prime then 52 else 0) + semi Y b x := by
    intro x hx
    have hu := abs_le.mp (ha x hx)
    have hs := semi_le Y b x
    unfold toll f
    split_ifs <;> rw [abs_eq_max_neg, add_max, max_le_iff] <;> constructor <;> linarith
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hct : (((box Y).filter (fun x => x ∈ bad Y)).card:ℝ) ≤ C * Y / (L Y)^2 := by
    refine le_trans (Nat.cast_le.mpr (show _ ≤ (bad Y).card from card_le_card ?_)) ht
    exact fun _ h => (mem_filter.mp h).2
  have h₁ := mul_le_mul_of_nonneg_right hct (by positivity : 0 ≤ 3 * L Y)
  have h₂ := mul_le_mul_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 52)
  refine (add_le_add (add_le_add h₁ h₂) hd).trans ?_
  field_simp
  linarith

private theorem log_shift {X Y n x : ℕ} (hx : 2 ≤ X) (hY : valid X Y)
    (hn : n ∈ J X Y) (hxbox : x ∈ box Y) (hH : 4 * H X ≤ X) :
    |Real.log ((n-x:ℕ):ℝ) - L Y| ≤ 1 := by
  obtain ⟨hy,_⟩ := hY
  obtain ⟨hyn,hny⟩ := mem_Ico.mp (mem_filter.mp hn).1
  obtain ⟨hxl,hxu⟩ := mem_Ioc.mp hxbox
  have hp : 0 < ((n-x:ℕ):ℝ) := by exact_mod_cast (show 0 < n-x by omega)
  have hq : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have h₁ := Real.log_le_log hq (show (Y:ℝ) ≤ 2*((n-x:ℕ):ℝ) by
    exact_mod_cast (show Y ≤ 2*(n-x) by omega))
  have h₂ := Real.log_le_log hp (show ((n-x:ℕ):ℝ) ≤ Y by
    exact_mod_cast (show n-x ≤ Y by omega))
  rw [Real.log_mul (by norm_num) hp.ne'] at h₁
  have h₃ := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
  unfold L
  rw [abs_le]
  constructor <;> linarith

private lemma toll_point {X Y n x : ℕ} (hx : 2 ≤ X) (hY : valid X Y)
    (hn : n ∈ J X Y) (hxbox : x ∈ box Y) (hH : 4 * H X ≤ X)
    {b : ℝ} (ha : |amp Y b x - rate b| ≤ 50 / L Y)
    (hs : x ∉ bad Y → semi Y b x = if actual b n x then (1:ℝ) else 0) :
    |L Y * ((if (n-x).Prime ∧ actual b n x then (1:ℝ) else 0) -
          rate b * (if (n-x).Prime ∧ x.Prime then 1 else 0)) + theta (n-x) * f Y b x| ≤
        if (n-x).Prime then toll Y b x else 0 := by
  by_cases hp : (n-x).Prime
  case neg => simp [hp,theta]
  have hly : 0 < L Y := by
    apply Real.log_pos
    exact_mod_cast (show 1 < Y from hx.trans hY.1)
  have hthin :
      |L Y * ((if actual b n x then (1:ℝ) else 0) - semi Y b x)| ≤
       (if x ∈ bad Y then 3 * L Y else 0) := by
    rw [abs_mul,abs_of_pos hly]
    by_cases hw : x ∈ bad Y
    · have he := semi_le Y b x
      rw [ite_eq_left hw,mul_comm (3:ℝ) (L Y)]
      apply mul_le_mul_of_nonneg_left _ hly.le
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · rw [hs hw,sub_self,abs_zero,mul_zero,ite_eq_right hw]
  have hprime : |L Y * ((if x.Prime then amp Y b x else 0) -
        rate b * (if x.Prime then 1 else 0))| ≤ (if x.Prime then 50 else 0) := by
    by_cases hpr : x.Prime
    · simp only [ite_eq_left hpr,mul_one,abs_mul,abs_of_pos hly]
      exact (mul_comm _ _).le.trans ((le_div_iff₀ hly).mp ha)
    · simp [hpr]
  have herror :
      |(Real.log ((n-x:ℕ):ℝ) - L Y) * f Y b x| ≤ |f Y b x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (log_shift hx hY hn hxbox hH)
  simp only [hp,true_and,theta,ite_true,toll]
  apply le_trans _ (add_le_add (add_le_add hthin hprime) herror)
  refine le_trans ?_ ((abs_add_le _ _).trans (add_le_add_left
    (abs_add_le _ _) _))
  unfold f
  apply le_of_eq
  congr 1
  ring

theorem compare_one {X Y n : ℕ} (hx : 2 ≤ X) (hY : valid X Y)
    (hn : n ∈ J X Y) (hH : 4 * H X ≤ X)
    {b : ℝ} (ha : ∀ x ∈ box Y, |amp Y b x - rate b| ≤ 50 / L Y)
    (hs : ∀ x ∈ box Y, x ∉ bad Y → semi Y b x = if actual b n x then (1:ℝ) else 0)
    (he : |((obs b n).card:ℝ) -
      (∑ x ∈ box Y, if Nat.Prime (n-x) ∧ actual b n x then (1:ℝ) else 0)| ≤ 8 * H X) :
    |((obs b n).card:ℝ) - rate b * primeRow Y n| * L Y ≤
      8 * H X * L Y +
        (∑ x ∈ box Y, if Nat.Prime (n-x) then toll Y b x else 0) + |conv Y b n| := by
  let trueRow := ∑ x ∈ box Y, if Nat.Prime (n-x) ∧ actual b n x then (1:ℝ) else 0
  have hl : 0 < L Y := Real.log_pos (by exact_mod_cast (show 1 < Y from hx.trans hY.1))
  have ht : |L Y * (trueRow - rate b * primeRow Y n) + conv Y b n| ≤
      (∑ x ∈ box Y, if Nat.Prime (n-x) then toll Y b x else 0) := by
    unfold trueRow primeRow conv
    rw [mul_sum,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx' =>
      toll_point hx hY hn hx' hH (ha x hx') (hs x hx'))
  change |((obs b n).card:ℝ)-trueRow| ≤ _ at he
  have h₂ := abs_le.mp ht
  have h₃ := abs_le.mp he
  have h₄ := mul_le_mul_of_nonneg_right h₃.1 hl.le
  have h₅ := mul_le_mul_of_nonneg_right h₃.2 hl.le
  rw [abs_eq_max_neg, max_mul_of_nonneg _ _ hl.le, max_le_iff]
  constructor <;> linarith only [h₂.1,h₂.2,h₄,h₅,le_abs_self (conv Y b n),
    neg_le_abs (conv Y b n)]

end FB11
end
