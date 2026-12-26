import Conjectures.TriangleLogSaving.Bh03.Common

noncomputable section
open scoped Classical
open Finset Filter
namespace BH26.MassTools

lemma wt_pos (α : ℝ) (n : ℕ) : 0 < wt α n := Real.exp_pos _

lemma window_pos (u v : ℝ) (n : ℕ) : 0 < W u v n := Real.exp_pos _

lemma window_le_one {u : ℝ} (hu : 0 < u) (v : ℝ) (n : ℕ) : W u v n ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) hu.le

lemma wt_antitone {α β : ℝ} (h : α ≤ β) (n : ℕ) : wt β n ≤ wt α n := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (Real.log_natCast_nonneg _)

lemma wt_sq (α : ℝ) (n : ℕ) : wt (α/2) n ^ 2 = wt α n := by
  unfold wt
  rw [sq, ← Real.exp_add]
  congr 1
  ring

lemma X_sq (P : ℕ → Bool) (α u : ℝ) (n : ℕ) :
    (X P α u n)^2 = b P n ^ 2 * (wt α n * W u 0 n ^ 2) := by
  rw [X, mul_pow, mul_pow, wt_sq, mul_assoc]

lemma log_bound {n : ℕ} {u : ℝ} (hn : n ∈ U u) : Real.log n ≤ 3*u := by
  obtain ⟨hn₂, hnN⟩ := mem_Icc.mp hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact (Real.log_le_iff_le_exp hn').mpr ((Nat.le_floor_iff (Real.exp_pos _).le).mp hnN)

lemma log_outside {n : ℕ} {u : ℝ} (hn : n ∉ U u) (hn₂ : 2 ≤ n) :
    3*u < Real.log n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (Real.lt_log_iff_exp_lt hn').mpr
  exact lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨hn₂, Nat.le_floor h⟩)

lemma abs_b_sq (P : ℕ → Bool) (n : ℕ) : b P n ^ 2 = |b P n| * Real.log n := by
  unfold b gen
  split <;> split <;> simp [abs_of_nonneg (Real.log_natCast_nonneg n), sq]

lemma nonprime_b_nonneg (P : ℕ → Bool) {n : ℕ} (hn : ¬ n.Prime) : 0 ≤ b P n := by
  simp [b, gen, primes, hn]
  split <;> positivity

lemma a_zero (P : ℕ → Bool) {n : ℕ} (hn : n < 2) : a P n = 0 := by
  simp [a, primePowers, Icc_eq_empty_of_lt hn]

lemma shift_small (v : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ u : ℝ in atTop, |v| ≤ d*u/2 := by
  filter_upwards [eventually_ge_atTop (2 * |v| / d)] with u hu
  have h := (div_le_iff₀ hd).mp hu
  linarith

lemma far_weight {u x v : ℝ} (hu : 0 < u) (hx : 3*u < x) (hv : |v| ≤ u/2) :
    -2*(x-u-v)^2/u ≤ -(3/2)*x := by
  have hx0 : 0 < x := by linarith
  have hv' : v ≤ u/2 := le_trans (le_abs_self _) hv
  have hs : (x/2)^2 ≤ (x-u-v)^2 := sq_le_sq' (by linarith) (by linarith)
  apply (div_le_iff₀ hu).mpr
  nlinarith only [hs, mul_lt_mul_of_pos_right hx hx0]

lemma far_window {α u v : ℝ} {n : ℕ} (hα : 0 ≤ α) (hu : 0 < u)
    (hx : 3*u < Real.log n) (hv : |v| ≤ u/2) :
    wt (α/2) n * W u v n ≤ Real.exp (-(1/2)*u) * wt (5/4) n := by
  unfold wt W
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [far_weight hu hx hv, hx, hu, mul_nonneg hα (Real.log_natCast_nonneg n)]

lemma window_sq_out {u v d : ℝ} {n : ℕ} (hu : 0 < u) (hd : 0 < d)
    (hx : d*u ≤ |Real.log n-u|) (hv : |v| ≤ d*u/2) :
    W u v n ^ 2 ≤ Real.exp (-(d^2)*u) := by
  have h : d*u/2 ≤ |Real.log n-u-v| := by
    linarith only [abs_sub_abs_le_abs_sub (Real.log n-u) v, hx, hv]
  have hs : (d*u/2)^2 ≤ (Real.log n-u-v)^2 := by
    rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ d*u/2)]
    exact h
  unfold W
  rw [sq, ← Real.exp_add, ← add_div]
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ hu).mpr
  linarith only [hs]

lemma square_out {u v d : ℝ} {n : ℕ} (α : ℝ) (hu : 0 < u) (hd : 0 < d)
    (hn : n ∈ U u) (hx : d*u ≤ |Real.log n-u|) (hv : |v| ≤ d*u/2) :
    wt α n * W u v n ^ 2 ≤ Real.exp (-(d^2/4)*u) * wt (α+d^2/4) n := by
  apply (mul_le_mul_of_nonneg_left (window_sq_out hu hd hx hv) (wt_pos α n).le).trans
  unfold wt
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (log_bound hn) (sq_nonneg d)]

lemma square_power {u v α : ℝ} (n : ℕ) (hu : 0 < u) (hα : 0 < α)
    (hα₁ : α ≤ 1) (hv : |v| ≤ (1/2)*u/2) :
    wt α n * W u v n ^ 2 ≤ Real.exp (-(α/8)*u) * wt (3*α/4) n := by
  by_cases hx : u/2 ≤ Real.log n
  · have h₁ : W u v n ^ 2 ≤ 1 := by
      nlinarith only [window_le_one hu v n, window_pos u v n]
    apply (mul_le_of_le_one_right (wt_pos α n).le h₁).trans
    unfold wt
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hx hα.le]
  · have h : (1/2)*u ≤ |Real.log n-u| := by linarith [neg_le_abs (Real.log n-u)]
    apply (mul_le_mul_of_nonneg_left (window_sq_out hu (by norm_num) h hv) (wt_pos α n).le).trans
    unfold wt
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hα₁ hu.le,
      mul_nonneg hα.le (Real.log_natCast_nonneg n), hu]

end BH26.MassTools

end

noncomputable section
open scoped Classical
open Finset Filter
namespace BH26
namespace MassTools

lemma tail_majorant {P : ℕ → Bool} {α u v : ℝ} (hα : 0 < α)
    (hu : 0 < u) (hv : |v| ≤ u/2) (n : ℕ) :
    (if n ∈ U u then 0 else |Y P α u v n|) ≤
      Real.exp (-(1/2)*u) * (|a P n| * wt (5/4) n) := by
  by_cases hn : n ∈ U u
  · rw [ite_eq_left hn]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (wt_pos _ _).le)
  rw [ite_eq_right hn, Y]
  by_cases h₂ : 2 ≤ n
  · rw [abs_mul, abs_mul, abs_of_pos (window_pos _ _ _), abs_of_pos (wt_pos _ _),
        mul_assoc, mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left
      (far_window hα.le hu (log_outside hn h₂) hv) (abs_nonneg _)
  · simp [MassTools.a_zero P (lt_of_not_ge h₂)]

lemma signed_majorant {P : ℕ → Bool} {α u : ℝ} (hα : 0 < α) (hu : 0 < u) (n : ℕ) :
    |a P n * wt α n * W u 0 n ^ 2| ≤ |Y P α u 0 n| := by
  rw [Y, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (wt_pos _ _),
    abs_of_pos (wt_pos _ _), abs_of_nonneg (sq_nonneg (W u 0 n)), abs_of_pos (window_pos _ _ _)]
  have hW := window_pos u 0 n
  refine mul_le_mul
    (mul_le_mul_of_nonneg_left (wt_antitone (by linarith : α/2 ≤ α) n) (abs_nonneg _))
    ?_ (sq_nonneg _) (mul_nonneg (abs_nonneg _) (wt_pos _ _).le)
  rw [sq]
  exact mul_le_of_le_one_left hW.le (window_le_one hu 0 n)

lemma fin_signed_sub_le {f g : ℕ → ℝ} (s : Finset ℕ) (hg : Summable g)
    (h : ∀ i, |f i| ≤ |g i|) :
    (∑ i ∈ s, f i) - (∑' i, f i) ≤ ∑' i, if i ∈ s then 0 else |g i| := by
  have hf : Summable f :=
    hg.abs.of_norm_bounded fun i => by rw [Real.norm_eq_abs]; exact h i
  let r (i : ℕ) := if i ∈ s then f i else 0
  have hr : Summable r := summable_of_ne_finset_zero (s := s) (fun i hi => by simp [r, hi])
  have he : ∑' i, r i = ∑ i ∈ s, f i := by
    rw [tsum_eq_sum (s := s) (fun i hi => by simp [r, hi])]
    exact sum_congr rfl fun i hi => by simp [r, hi]
  have ht : Summable (fun i => if i ∈ s then 0 else |g i|) := by
    apply Summable.of_nonneg_of_le _ _ hg.abs
    · intro i
      split <;> positivity
    · intro i
      split <;> simp
  rw [← he, ← hr.tsum_sub hf]
  apply (hr.sub hf).tsum_le_tsum _ ht
  intro i
  by_cases hi : i ∈ s
  · simp [r, hi]
  · simpa [r, hi] using (neg_le_abs (f i)).trans (h i)

end MassTools
open MassTools

theorem shift_summable {P : ℕ → Bool} {α : ℝ} (edge : Edge P α) (hα : 0 < α)
    (v : ℝ) : ∀ᶠ u : ℝ in atTop, Summable (Y P α u v) := by
  have ha : Summable (fun n => |a P n| * wt (5/4) n) :=
    (edge.right _ (by linarith [edge.le_one] : α < 5/4)).2.2.1
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (2*|v|)] with u hu hv
  apply (ha.mul_left (Real.exp (-(1/2)*u))).of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop (N u)] with n hn
  have h : n ∉ U u := fun hm => (not_le.mpr hn) (mem_Icc.mp hm).2
  rw [Real.norm_eq_abs]
  simpa only [ite_eq_right h] using tail_majorant (P := P) hα hu (by linarith : |v| ≤ u/2) n

theorem shift_tail {P : ℕ → Bool} {α : ℝ} (edge : Edge P α) (hα : 0 < α)
    (v : ℝ) : ExpSmall (fun u => ∑' n : ℕ, if n ∈ U u then 0 else |Y P α u v n|) := by
  have ha : Summable (fun n => |a P n| * wt (5/4) n) :=
    (edge.right _ (by linarith [edge.le_one] : α < 5/4)).2.2.1
  have hs : 0 ≤ ∑' n, |a P n| * wt (5/4) n :=
    tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (wt_pos _ _).le
  apply ((expSmall_exp (by norm_num : (0:ℝ) < 1/2)).const_mul hs).mono
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (2*|v|)] with u hu hv
  have h := tail_majorant (P := P) hα hu (by linarith : |v| ≤ u/2)
  have hm := ha.mul_left (Real.exp (-(1/2)*u))
  rw [mul_comm, ← ha.tsum_mul_left]
  exact (Summable.of_nonneg_of_le (fun n => by split <;> positivity) h hm).tsum_le_tsum h hm

namespace MassTools

lemma finite_signed_small {P : ℕ → Bool} {α : ℝ} (edge : Edge P α) (hα : 0 < α)
    (ha : ExpSmall (signedMass P α)) :
    ExpSmall (fun u => ∑ n ∈ U u, a P n * wt α n * W u 0 n ^ 2) := by
  apply (ha.add (shift_tail edge hα 0)).mono
  filter_upwards [eventually_gt_atTop (0:ℝ), shift_summable edge hα 0] with u hu hs
  exact sub_le_iff_le_add'.mp (fin_signed_sub_le (U u) hs (signed_majorant hα hu))

end MassTools
end BH26

end

noncomputable section
open scoped Classical
open Finset Filter
namespace BH26.MassTools

def off (α d u v : ℝ) (n : ℕ) : ℝ :=
  if d*u ≤ |Real.log n-u| then wt α n * W u v n ^ 2 else 0

lemma weighted_small {κ s : ℝ} (hk : 0 < κ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (hs : Summable fun n => g n * wt s n) (f : ℝ → ℕ → ℝ)
    (h : ∀ᶠ u : ℝ in atTop, ∀ n ∈ U u, f u n ≤ Real.exp (-κ*u) * wt s n) :
    ExpSmall (fun u => ∑ n ∈ U u, g n * f u n) := by
  have hpos : 0 ≤ ∑' n, g n * wt s n :=
    tsum_nonneg (fun n => mul_nonneg (hg n) (wt_pos s n).le)
  apply ((expSmall_exp hk).const_mul hpos).mono
  filter_upwards [h] with u hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (hs.sum_le_tsum (U u) (fun n _ => mul_nonneg (hg n) (wt_pos s n).le)) (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  rw [mul_assoc, mul_comm (wt s n)]
  exact mul_le_mul_of_nonneg_left (hu n hn) (hg n)

lemma off_small {d : ℝ} (α v : ℝ) (hd : 0 < d) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (hs : Summable fun n => g n * wt (α+d^2/4) n) :
    ExpSmall (fun u => ∑ n ∈ U u, g n * off α d u v n) := by
  apply weighted_small (by positivity : 0 < d^2/4) g hg hs (fun u => off α d u v)
  filter_upwards [shift_small v hd, eventually_gt_atTop (0:ℝ)] with u hv hu
  intro n hn
  unfold off
  split
  · exact square_out α hu hd hn (by assumption) hv
  · exact mul_nonneg (Real.exp_pos _).le (wt_pos _ _).le

lemma powers_small {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (v : ℝ)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (hs : Summable fun n => g n * wt (3*α/4) n) :
    ExpSmall (fun u => ∑ n ∈ U u, g n * (wt α n * W u v n ^ 2)) := by
  apply weighted_small (by positivity : 0 < α/8) g hg hs (fun u n => wt α n * W u v n ^ 2)
  filter_upwards [shift_small v (by norm_num : (0:ℝ) < 1/2), eventually_gt_atTop (0:ℝ)]
    with u hv hu
  exact fun n _ => square_power n hu hα hα₁ hv

end BH26.MassTools

end

noncomputable section
open scoped Classical
open Finset Filter
namespace BH26

open MassTools

private lemma central_coeff (P : ℕ → Bool) {u : ℝ} (hu : 0 ≤ u) (n : ℕ)
    (h : |Real.log n - u| < (1/2)*u) :
    b P n ^ 2 - 8*(if n.Prime then b P n ^ 2 else 0) ≤ 2*(u*b P n) := by
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  by_cases hn : n.Prime
  · rw [ite_eq_left hn, abs_b_sq]
    have hl' : u ≤ 2*Real.log n := by linarith
    have h1 := mul_le_mul_of_nonneg_left hl' (abs_nonneg (b P n))
    have h2 := mul_le_mul_of_nonneg_right (neg_le_abs (b P n)) hu
    nlinarith only [h1,h2, mul_nonneg (abs_nonneg (b P n)) (Real.log_natCast_nonneg n)]
  · rw [ite_eq_right hn, abs_b_sq, abs_of_nonneg (nonprime_b_nonneg P hn)]
    have hr' : Real.log n ≤ 2*u := by linarith
    linarith only [mul_le_mul_of_nonneg_left hr' (nonprime_b_nonneg P hn)]

private lemma mass_compare (P : ℕ → Bool) (α : ℝ) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    let z := wt α n * W u 0 n ^ 2
    let o := if (1/2)*u ≤ |Real.log n-u| then z else 0
    (X P α u n)^2 - 8*(if n.Prime then (X P α u n)^2 else 0) ≤
      2*(u*(b P n * wt α n * W u 0 n ^ 2)) + b P n ^ 2 * o + 2*(u*(|b P n| * o)) := by
  intro z o
  have hz : 0 ≤ z := mul_nonneg (wt_pos _ _).le (sq_nonneg _)
  by_cases h : (1/2)*u ≤ |Real.log n-u|
  · have he : o = z := ite_eq_left h
    have h0 : 0 ≤ (if n.Prime then (X P α u n)^2 else 0) := by
      split <;> positivity
    have h₁ : (X P α u n)^2 = b P n ^ 2 * z := X_sq _ _ _ _
    have h₂ : b P n * wt α n * W u 0 n ^ 2 = b P n * z := mul_assoc _ _ _
    have h₃ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (neg_le_abs (b P n)) hz) hu
    rw [he,h₂]
    linarith only [h0,h₁,h₃]
  · have he : o = 0 := ite_eq_right h
    have h₁ := mul_le_mul_of_nonneg_right (central_coeff P hu n (lt_of_not_ge h)) hz
    have h₂ : (X P α u n)^2 = b P n ^ 2 * z := X_sq _ _ _ _
    have h₃ : b P n * wt α n * W u 0 n ^ 2 = b P n * z := mul_assoc _ _ _
    rw [he,h₂,h₃]
    by_cases hn : n.Prime <;>
      simp only [hn, ite_true, ite_false, mul_zero, add_zero] at h₁ ⊢ <;>
      linarith only [h₁]

private lemma b_signed_small {P : ℕ → Bool} {α : ℝ} (edge : Edge P α) (hα : 0 < α)
    (ha : ExpSmall (signedMass P α)) :
    ExpSmall (fun u => ∑ n ∈ U u, b P n * wt α n * W u 0 n ^ 2) := by
  have he := powers_small hα edge.le_one 0 (fun n => |e P n|) (fun _ => abs_nonneg _)
    (edge.powers (3*α/4) (by linarith)).1
  apply ((finite_signed_small edge hα ha).add he).mono
  refine Eventually.of_forall fun u => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  have h₁ : b P n - a P n ≤ |e P n| := by
    simpa only [e, neg_sub] using neg_le_abs (a P n - b P n)
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (mul_nonneg (wt_pos α n).le (sq_nonneg (W u 0 n)))
  linarith only [h₂]

/-- On the central window every negative primitive coefficient is supported
on a prime. The proper powers and the two outer tails have exponentially
small contribution. -/
theorem mass_prime {P : ℕ → Bool} {α : ℝ} (edge : Edge P α) (hα : 0 < α)
    (ha : ExpSmall (signedMass P α)) :
    ExpSmall (fun u => mass P α u - 8 * primeMass P α u) := by
  have h := edge.right (α+(1/2)^2/4) (by linarith)
  have h₁ := (b_signed_small edge hα ha).id_mul.const_mul (by norm_num : (0:ℝ) ≤ 2)
  have h₂ := off_small α 0 (by norm_num : (0:ℝ) < 1/2)
    (fun n => b P n ^ 2) (fun _ => sq_nonneg _) h.2.1
  have h₃ := (off_small α 0 (by norm_num : (0:ℝ) < 1/2)
    (fun n => |b P n|) (fun _ => abs_nonneg _) h.1).id_mul.const_mul
    (by norm_num : (0:ℝ) ≤ 2)
  apply ((h₁.add h₂).add h₃).mono
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  rw [mass, primeMass, sum_filter]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_le_sum fun n _ => mass_compare P α hu n

end BH26

end

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace BH26
namespace MassTools

/-- In a sufficiently thin fixed relative window the translated Gaussian
is uniformly close to the original one in relative error. -/
lemma window_close (v : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ (u : ℝ), 0 < u → |v| ≤ d*u/2 →
      ∀ n : ℕ, |Real.log n-u| < d*u →
      2 * (W u v n - W u 0 n)^2 ≤ η * W u 0 n^2 := by
  let f (p : ℝ × ℝ) := 2 * (Real.exp (4*v*p.1 - 2*v*p.2) - 1)^2
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f (0,0) < η := by simpa [f] using hη
  have ht : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), f p < η :=
    (hc.tendsto (0,0)).eventually (gt_mem_nhds h0)
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨d, hd, ?_⟩
  intro u hu hv n hx
  have hdist : dist ((Real.log n-u)/u, v/u) ((0,0) : ℝ × ℝ) < d := by
    rw [Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, sub_zero, abs_div, abs_of_pos hu, div_lt_iff₀ hu]
    exact ⟨hx, lt_of_le_of_lt hv (by linarith [mul_pos hd hu])⟩
  let z := 4*v*((Real.log n-u)/u) - 2*v*(v/u)
  have hz : 2 * (Real.exp z - 1)^2 ≤ η := (h hdist).le
  have hw : W u v n = W u 0 n * Real.exp z := by
    unfold W z
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = 2 * (Real.exp z - 1)^2 * W u 0 n ^ 2 := by rw [hw]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hz (sq_nonneg _)

lemma weighted_shift {u v d η : ℝ} (α : ℝ) (n : ℕ) (hη : 0 < η)
    (hc : |Real.log n-u| < d*u → 2 * (W u v n - W u 0 n)^2 ≤ η * W u 0 n^2) :
    2 * (wt α n * (W u v n - W u 0 n)^2) ≤
      η * (wt α n * W u 0 n ^ 2) + 2 * off α d u v n + 2 * off α d u 0 n := by
  unfold off
  split
  · have hs : (W u v n - W u 0 n)^2 ≤ W u v n ^ 2 + W u 0 n ^ 2 := by
      nlinarith only [mul_pos (window_pos u v n) (window_pos u 0 n)]
    linarith only [mul_le_mul_of_nonneg_left hs (wt_pos α n).le,
      mul_nonneg hη.le (mul_nonneg (wt_pos α n).le (sq_nonneg (W u 0 n)))]
  · rename_i h
    linarith only [mul_le_mul_of_nonneg_left (hc (lt_of_not_ge h)) (wt_pos α n).le]

lemma shift_term {u v d η : ℝ} (P : ℕ → Bool) (α : ℝ) (n : ℕ) (hη : 0 < η)
    (hc : |Real.log n-u| < d*u → 2 * (W u v n - W u 0 n)^2 ≤ η * W u 0 n^2) :
    (Y P α u v n - X P α u n)^2 ≤
      η * (X P α u n)^2 + (2 * (e P n ^ 2 * (wt α n * W u v n ^ 2)) +
      2 * (b P n ^ 2 * off α d u v n) + 2 * (b P n ^ 2 * off α d u 0 n)) := by
  let r := e P n * wt (α/2) n * W u v n
  let s := b P n * wt (α/2) n * (W u v n - W u 0 n)
  have he : Y P α u v n - X P α u n = r + s := by unfold Y X r s e; ring
  rw [he, X_sq]
  refine le_trans (show (r+s)^2 ≤ 2*r^2+2*s^2 by nlinarith only [sq_nonneg (r-s)]) ?_
  unfold r s
  simp only [mul_pow, wt_sq]
  linarith only [mul_le_mul_of_nonneg_left
    (weighted_shift (d := d) α n hη hc) (sq_nonneg (b P n))]

end MassTools
open MassTools

/-- All finitely many fixed shifts can be treated with the same cutoff. -/
theorem shift_sq {P : ℕ → Bool} {α : ℝ} (edge : Edge P α) (hα : 0 < α)
    (v η : ℝ) (hη : 0 < η) :
    ExpSmall (fun u => (∑ n ∈ U u, (Y P α u v n - X P α u n)^2) - η * mass P α u) := by
  obtain ⟨d, hd, h⟩ := window_close v hη
  have hs := (edge.powers (3*α/4) (by linarith)).2
  have ht := (edge.right (α+d^2/4) (by linarith [sq_pos_of_pos hd])).2.1
  have hp := powers_small hα edge.le_one v (fun n => e P n ^ 2) (fun _ => sq_nonneg _) hs
  have hv := off_small α v hd (fun n => b P n ^ 2) (fun _ => sq_nonneg _) ht
  have h0 := off_small α 0 hd (fun n => b P n ^ 2) (fun _ => sq_nonneg _) ht
  have h₂ : (0:ℝ) ≤ 2 := by norm_num
  apply (((hp.const_mul h₂).add (hv.const_mul h₂)).add (h0.const_mul h₂)).mono
  filter_upwards [eventually_gt_atTop (0:ℝ), shift_small v hd] with u hu hvs
  apply sub_le_iff_le_add'.mpr
  simp only [mass, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun n _ => shift_term P α n hη (h u hu hvs n)

end BH26

end

noncomputable section
open scoped Classical
open Finset Filter
namespace BH26
namespace MassTools

/-- A log interval of width one fits in the cutoff and the Gaussian is bounded below. -/
lemma window_block {x : ℝ} {n : ℕ} (hx : 1 ≤ x) (h₁ : x ≤ Real.log n)
    (h₂ : Real.log n < x + 1) :
    Real.exp (-4) ≤ W x 0 n ^ 2 := by
  have hsq : (Real.log n - x - 0)^2 ≤ (1 : ℝ)^2 := sq_le_sq' (by linarith) (by linarith)
  unfold W
  rw [sq, ← Real.exp_add, ← add_div]
  apply Real.exp_le_exp.mpr
  apply (le_div_iff₀ (by linarith : 0 < x)).mpr
  linarith only [hx, hsq]

lemma block_majorant (P : ℕ → Bool) (α : ℝ) {x τ : ℝ} {n : ℕ} (hτ : 0 < τ)
    (hx : 1 ≤ x) (h₁ : x ≤ Real.log n) (h₂ : Real.log n < x+1) :
    |b P n| * wt (α-τ) n ≤ Real.exp (4+τ+τ*x) * X P α x n ^ 2 := by
  have hb : |b P n| ≤ b P n ^ 2 := by
    rw [abs_b_sq]
    exact le_mul_of_one_le_right (abs_nonneg _) (le_trans hx h₁)
  have hw : wt (α-τ) n ≤ Real.exp (4+τ+τ*x) * (wt α n * W x 0 n ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (window_block hx h₁ h₂) (wt_pos α n).le) (Real.exp_pos _).le)
    unfold wt
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_lt_mul_of_pos_left h₂ hτ]
  rw [X_sq, mul_left_comm (Real.exp _)]
  exact mul_le_mul hb hw (wt_pos _ _).le (sq_nonneg _)

def blockTerm (P : ℕ → Bool) (α τ : ℝ) (ij : ℕ × ℕ) : ℝ :=
  if ij.2 ∈ U ij.1 then
    Real.exp (4+τ+τ*(ij.1:ℝ)) * X P α ij.1 ij.2 ^ 2
  else 0

lemma block_sum (P : ℕ → Bool) (α τ : ℝ) (i : ℕ) :
    ∑' n : ℕ, blockTerm P α τ (i,n) = Real.exp (4+τ+τ*(i:ℝ)) * mass P α i := by
  rw [tsum_eq_sum (s := U i) (fun n hn => by simp [blockTerm, hn]), mass, mul_sum]
  exact sum_congr rfl fun n hn => by simp [blockTerm, hn]

lemma summable_blocks {P : ℕ → Bool} {α κ τ : ℝ} (h : τ < κ)
    (hm : ∀ᶠ u : ℝ in atTop, mass P α u ≤ Real.exp (-κ*u)) :
    Summable (blockTerm P α τ) := by
  have hp : 0 ≤ blockTerm P α τ := by
    intro p
    change (0 : ℝ) ≤ blockTerm P α τ p
    unfold blockTerm
    split <;> positivity
  refine (summable_prod_of_nonneg hp).2 ⟨?_, ?_⟩
  · intro i
    apply summable_of_ne_finset_zero (s := U i)
    intro n hn
    simp [blockTerm, hn]
  · have hr : Real.exp (τ-κ) < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr h)
    have hgeo := (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left (Real.exp (4+τ))
    apply hgeo.of_norm_bounded_eventually_nat
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hm] with i hi
    rw [block_sum, Real.norm_eq_abs, abs_of_nonneg (by unfold mass; positivity)]
    calc
      _ ≤ Real.exp (4+τ+τ*(i:ℝ)) * Real.exp (-κ*(i:ℝ)) :=
        mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

end MassTools

open MassTools in
theorem mass_not_small {P : ℕ → Bool} {α : ℝ} (edge : Edge P α) (hα : 0 < α) :
    ¬ ExpSmall (mass P α) := by
  rintro ⟨κ,hκ,hm⟩
  obtain ⟨τ,hτ,hτ'⟩ := exists_between (lt_min hα hκ)
  obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp hτ'
  apply edge.left (α-τ) (sub_pos.mpr ht₁) (sub_lt_self α hτ)
  have hh := summable_blocks ht₂ hm
  let f : ℕ → ℕ × ℕ := fun n => (⌊Real.log n⌋₊, n)
  have inj : Function.Injective f := fun _ _ heq => congrArg Prod.snd heq
  apply (hh.comp_injective inj).of_norm_bounded_eventually_nat
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2] with n hn h₂
  let i : ℕ := ⌊Real.log n⌋₊
  have hi : 1 ≤ i := Nat.le_floor (by simpa)
  have hi' : 1 ≤ (i : ℝ) := by exact_mod_cast hi
  have hx : (i : ℝ) ≤ Real.log n := Nat.floor_le (Real.log_natCast_nonneg _)
  have hxx : Real.log n < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu : n ∈ U i := by
    refine mem_Icc.mpr ⟨h₂, Nat.le_floor ?_⟩
    have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact (Real.log_le_iff_le_exp hpos).mp (by linarith)
  change ‖|b P n| * wt (α-τ) n‖ ≤ blockTerm P α τ (i,n)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (wt_pos _ _).le)]
  simpa [blockTerm, hu] using block_majorant P α hτ hi' hx hxx

end BH26

end
