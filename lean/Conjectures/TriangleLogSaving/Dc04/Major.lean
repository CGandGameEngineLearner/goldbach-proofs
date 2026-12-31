import Conjectures.TriangleLogSaving.Dc04.Cancel
import Conjectures.TriangleLogSaving.Dc04.Fourier
import Conjectures.TriangleLogSaving.Dc04.AP

open Finset
open scoped Classical
noncomputable section
namespace DR
private theorem powMono {x y t : ℝ} (d : ℕ) (ht : 0 < t) (h : x ≤ y) : x*t^d ≤ y*t^d :=
  mul_le_mul_of_nonneg_right h (pow_pos ht d).le

private theorem absorb {x y t : ℝ} {k : ℕ} (d : ℕ) (ht : 0 < t)
    (h : x*t^(k+d) ≤ y*t^d) : x*t^k ≤ y := by
  rw [pow_add, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (pow_pos ht d)


private theorem majorLocal {T M m b a : ℕ} (h : Scale T M) (ap : AP T M)
    (hb : 1 ≤ b) (hb' : b ≤ T^400) (hm : m ≤ M) (ha : a < b) :
    |∑ n ∈ (range m).filter (fun n => n % b = a), res (T^400) n| * (T:ℝ)^3000 ≤ M := by
  have hp := ap b a 0 m hb hb' (Nat.zero_le _) hm
  rw [Nat.Ico_zero_eq_range, Nat.mod_eq_of_lt ha, Nat.sub_zero] at hp
  have hz := res_zero (m := m) (hb.trans hb') hb hb' ha
  rw [Nat.cast_pow, ← pow_mul] at hz
  have ht : (0:ℝ) < T := by exact_mod_cast h.pos
  have h1 : (21:ℝ) ≤ (T:ℝ)^1000 :=
    (show (21:ℝ) ≤ T by linarith [h.huge]).trans (le_self_pow₀ h.one (by decide))
  refine absorb 1000 ht ?_
  unfold res
  rw [sum_sub_distrib]
  have he := powMono 4000 ht hz
  rw [mul_assoc, ← pow_add] at he
  have ht' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (M:ℝ) by positivity)
  have hm' := h.more (show 400*4+4000 ≤ 10000 by decide)
  have hs := abs_sub_le (∑ n ∈ (range m).filter (fun n => n % b = a), wt n)
    (if Nat.Coprime a b then (m:ℝ)/b.totient else 0)
    (∑ n ∈ (range m).filter (fun n => n % b = a), approx (T^400) n)
  rw [abs_sub_comm (if Nat.Coprime a b then (m:ℝ)/b.totient else 0)] at hs
  apply (powMono 4000 ht hs).trans
  rw [add_mul]
  exact (add_le_add hp he).trans (by linarith)

private theorem eResid {b n a : ℕ} (hb : 1 ≤ b) (z : ℤ) (hn : n % b = a) :
    e ((z:ℝ)/b*n) = e ((z:ℝ)/b*a) := by
  have ei (j : ℤ) : e j = 1 := by
    cases j with
    | ofNat k => simpa using e_nat k
    | negSucc k =>
      rw [Int.cast_negSucc, e_neg, e_nat, star_one]
  have eq : (n:ℝ) = a + (b:ℝ)*((n/b:ℕ):ℝ) := by
    exact_mod_cast (show n = a+b*(n/b) by rw [← hn, Nat.mod_add_div])
  rw [eq, mul_add, ← mul_assoc, div_mul_cancel₀ _ (by positivity), e_add,
    show (z:ℝ)*((n/b:ℕ):ℝ) = ((z*(n/b:ℕ):ℤ):ℝ) by push_cast; rfl, ei, mul_one]

private theorem majorPrefix {T M m b : ℕ} (h : Scale T M) (ap : AP T M)
    (hb : 1 ≤ b) (hb' : b ≤ T^400) (hm : m ≤ M) (z : ℤ) :
    ‖FT m (res (T^400)) ((z:ℝ)/b)‖ * (T:ℝ)^2600 ≤ M := by
  have ht : (0:ℝ) < T := by exact_mod_cast h.pos
  have hr : (b:ℝ) ≤ (T:ℝ)^400 := by exact_mod_cast hb'
  have hmap : ∀ i ∈ range m, i % b ∈ range b := fun i _ => mem_range.mpr (Nat.mod_lt i hb)
  refine absorb 400 ht ?_
  rw [FT, ← sum_fiberwise_of_maps_to hmap]
  apply (powMono 3000 ht (norm_sum_le _ _)).trans
  rw [sum_mul]
  apply le_trans _ (show (∑ _i ∈ range b, (M:ℝ)) ≤ M*(T:ℝ)^400 by
    rw [sum_const, card_range, nsmul_eq_mul, mul_comm]; gcongr)
  refine sum_le_sum fun a ha => ?_
  have eq : (∑ n ∈ (range m).filter (fun n => n % b = a),
      (res (T^400) n:ℂ) * e ((z:ℝ)/b*n)) =
      ((∑ n ∈ (range m).filter (fun n => n % b = a), res (T^400) n : ℝ):ℂ) *
      e ((z:ℝ)/b*a) := by
    rw [Complex.ofReal_sum, sum_mul]
    exact sum_congr rfl fun n hn => by rw [eResid hb z (mem_filter.mp hn).2]
  rw [eq, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact majorLocal h ap hb hb' hm (mem_range.mp ha)

private theorem eStep (δ : ℝ) (n : ℕ) :
    ‖e (δ*n) - e (δ*((n+1:ℕ):ℝ))‖ ≤ 8*|δ| := by
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, e_add, norm_sub_rev,
    ← mul_sub_one, norm_mul, norm_e, one_mul]
  have he : e δ = Complex.exp (Complex.I * ((2*Real.pi*δ:ℝ):ℂ)) := by
    rw [e, mul_comm]
  rw [he]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 2*Real.pi by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

private theorem abelStep (f : ℕ → ℂ) (M : ℕ) (δ R : ℝ) (hr : 0 ≤ R)
    (hf : ∀ m ≤ M, ‖∑ i ∈ range m, f i‖ * R ≤ M) :
    ‖∑ i ∈ range M, f i * e (δ*i)‖ * R ≤ M * (1 + M*(8*|δ|)) := by
  let F := fun n => ∑ i ∈ range n, f i
  let g := fun n : ℕ => e (δ*n)
  have he (m : ℕ) : ∑ i ∈ range m, f i * g i =
      F m * g m + ∑ i ∈ range m, F (i+1)*(g i-g (i+1)) := by
    induction m with
    | zero => simp [F]
    | succ m ih =>
      rw [sum_range_succ, ih, sum_range_succ, show F (m+1) = F m + f m from sum_range_succ _ _]
      ring
  rw [he]
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) hr).trans
  rw [add_mul, norm_mul, show ‖g M‖ = 1 from norm_e _, mul_one]
  have hs : ‖∑ i ∈ range M, F (i+1)*(g i-g (i+1))‖ * R ≤ ∑ _i ∈ range M, (M:ℝ)*(8*|δ|) := by
    apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hr).trans
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [norm_mul, mul_right_comm]
    exact mul_le_mul (hf (i+1) (mem_range.mp hi)) (eStep δ i) (norm_nonneg _) (by positivity)
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  apply (add_le_add (hf M le_rfl) hs).trans
  exact le_of_eq (by ring)

theorem major {T M : ℕ} (h : Scale T M) (ap : AP T M)
    {a : ℝ} (ha : near M a (T^400)) :
    ‖FT M (res (T^400)) a‖ * (T:ℝ)^2000 ≤ M := by
  obtain ⟨b,hb,hb',z,hz⟩ := ha
  let δ := a - (z:ℝ)/b
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hδ : (M:ℝ)*|δ| ≤ (T:ℝ)^400 := by
    rw [Nat.cast_pow] at hz
    have he : a*b-z = δ*b := by rw [show δ = a - (z:ℝ)/b by rfl, sub_mul,
      div_mul_cancel₀ _ (by positivity)]
    rw [he, abs_mul, abs_of_pos (show (0:ℝ) < b by linarith), mul_comm _ (M:ℝ)] at hz
    exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (abs_nonneg δ) hb1)
      (by positivity)).trans hz
  let f := fun n : ℕ => (res (T^400) n:ℂ) * e ((z:ℝ)/b*n)
  have he : FT M (res (T^400)) a = ∑ n ∈ range M, f n * e (δ*n) := by
    refine sum_congr rfl fun n _ => ?_
    unfold f
    rw [mul_assoc, ← e_add, ← add_mul, show (z:ℝ)/b + δ = a by unfold δ; ring]
  rw [he]
  have ht : (0:ℝ) < T := by exact_mod_cast h.pos
  refine absorb 600 ht ?_
  have hr : 0 ≤ (T:ℝ)^2600 := zero_le_one.trans (one_le_pow₀ h.one)
  apply (abelStep f M δ _ hr (fun _ hm => majorPrefix h ap hb hb' hm z)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ 9*(T:ℝ)^400 := by linarith [show 1 ≤ (T:ℝ)^400 from one_le_pow₀ h.one]
    _ ≤ (T:ℝ)^200 * (T:ℝ)^400 :=
      mul_le_mul_of_nonneg_right ((show (9:ℝ) ≤ T by linarith [h.huge]).trans
        (le_self_pow₀ h.one (by decide))) (by positivity)
    _ = _ := by rw [← pow_add]

end DR
