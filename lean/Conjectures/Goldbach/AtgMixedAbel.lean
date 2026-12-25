import Mathlib
open Finset MeasureTheory Filter
private lemma quarter (k : ℤ) :
    (∫ t in (0:ℝ)..1/4, Real.cos (2*Real.pi*(2*k)*t)) = if k = 0 then 1/4 else 0 := by
  by_cases h : k = 0
  · simp [h]
  let a : ℝ := 2*Real.pi*(2*k)
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr h))
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (0:ℝ) (1/4)) :
      HasDerivAt (fun x => Real.sin (a*x)/a) (Real.cos (a*t)) t := by
    simpa [ha] using (((hasDerivAt_id' t).const_mul a).sin.div_const a)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((show Continuous (fun t => Real.cos (a*t)) by fun_prop).intervalIntegrable _ _)]
  rw [show a*(1/4) = k*Real.pi by unfold a; ring, Real.sin_int_mul_pi]
  simp [h]

private lemma appendI (f : ℕ → ℂ) (u : ℕ) (hu : 2 ≤ u) :
    ∑ x ∈ Icc 3 (u+1), f x = (∑ x ∈ Icc 3 u, f x) + f (u+1) := by
  rw [show Icc 3 (u+1) = insert (u+1) (Icc 3 u) by ext; simp only [mem_insert, mem_Icc]; omega,
    sum_insert (by simp), add_comm]

private lemma ab (f : ℕ → ℝ) (z : ℕ → ℂ) (B D : ℝ) (u : ℕ) (hu : 2 ≤ u)
    (hb : 0 ≤ B) (hd : 0 ≤ D) (hz : ∀ i, ‖z i - z (i+1)‖ ≤ D)
    (hf : ∀ v ≤ u, |∑ i ∈ Icc 3 v, f i| ≤ B) :
    ‖(∑ i ∈ Icc 3 u, (f i:ℂ)*z i) - ((∑ i ∈ Icc 3 u, f i : ℝ):ℂ)*z u‖ ≤ u*B*D := by
  induction u, hu using Nat.le_induction with
  | base => simp [show Icc 3 (2:ℕ) = ∅ by decide]; positivity
  | succ u hu ih =>
    specialize ih (fun v hv => hf v (by omega))
    have e : ((∑ i ∈ Icc 3 (u+1), f i : ℝ):ℂ) = ((∑ i ∈ Icc 3 u, f i : ℝ):ℂ) + f (u+1) := by
      simp only [Complex.ofReal_sum]; exact appendI _ _ hu
    rw [e, appendI _ u hu, (show ∀ a b c d e : ℂ, a + b*c - (d+b)*c = (a-d*e)+d*(e-c) by intros; ring) _ _ _ _ (z u)]
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Nat.cast_add, Nat.cast_one]
    exact (add_le_add ih (mul_le_mul (hf u (by omega)) (hz u) (norm_nonneg _) hb)).trans_eq (by ring)

theorem Conjectures.Goldbach.AtgMixedAbel : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let Q23 : Prop := Ev fun n => ∀ u ≤ n, ∀ b ∈ Finset.range 30, |∑ x ∈ (Finset.Icc 3 u).filter (fun x => x % 30 = b), err x| ≤ n / l n ^ 4
  exact Q23 → Ev fun n => |arc n model err| ≤ (n:ℝ)/200) := by
  classical
  dsimp only
  rintro ⟨N,hN,H⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop 100))
  refine ⟨max N M, by omega, ?_⟩
  intro n hn he
  specialize H n (by omega) he
  let m (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let f (x : ℕ) := (if x.Prime then Real.log x else 0) - m x
  let S := Icc 3 (n-3)
  let A := (n:ℝ)/(Real.log n)^4
  have hA : 0 ≤ A := by unfold A; positivity
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm (x) : |m x| ≤ 4 := by unfold m; split <;> norm_num
  have grouped (g : ℕ → ℝ) (hg : ∀ x, |g x| ≤ 4) (u : ℕ) (hu : u ≤ n) :
      |∑ x ∈ Icc 3 u, f x * g (x % 30)| ≤ 120*A := by
    have maps : ∀ x ∈ Icc 3 u, x % 30 ∈ range 30 := fun x _ => mem_range.mpr (by omega)
    rw [← sum_fiberwise_of_maps_to maps (fun x => f x * g (x % 30))]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _b ∈ range 30, A*4 := by
        apply sum_le_sum
        intro b hb
        rw [show (∑ x ∈ (Icc 3 u).filter (fun x => x % 30 = b), f x*g (x % 30)) =
            (∑ x ∈ (Icc 3 u).filter (fun x => x % 30 = b), f x)*g b by
              rw [sum_mul]; exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], abs_mul]
        exact mul_le_mul (H u hu b hb) (hg b) (abs_nonneg _) hA
      _ = _ := by simp; ring
  let z (t : ℝ) (x : ℕ) := Complex.exp (2*Real.pi*Complex.I*x*t)
  let W (g : ℕ → ℝ) (t : ℝ) := ∑ x ∈ S, (g x:ℂ)*z t x
  let p (t : ℝ) := Complex.exp (-2*Real.pi*Complex.I*n*t)
  let F (t : ℝ) := (W m t * W f t * p t).re
  have cf : Continuous F := by unfold F W z p; fun_prop
  let T (y x : ℕ) (t : ℝ) := f y*m x*Real.cos (2*Real.pi*((x:ℝ)+y-n)*t)
  have ct (y x) : Continuous (T y x) := by unfold T; fun_prop
  have expand (t) : F t = ∑ y ∈ S, ∑ x ∈ S, T y x t := by
    unfold F W
    rw [mul_comm (∑ x ∈ S, (m x:ℂ)*z t x), sum_mul_sum, sum_mul, Complex.re_sum]
    apply sum_congr rfl; intro y _
    rw [sum_mul, Complex.re_sum]
    apply sum_congr rfl; intro x _
    have e : (f y:ℂ)*z t y*((m x:ℂ)*z t x)*p t = ((f y*m x:ℝ):ℂ)*
        Complex.exp (((2*Real.pi*((x:ℝ)+y-n)*t:ℝ):ℂ)*Complex.I) := by
      rw [show (f y:ℂ)*z t y*((m x:ℂ)*z t x)*p t = ((f y*m x:ℝ):ℂ)*(z t y*z t x*p t) by push_cast; ring]
      unfold z p
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [e]; simp [Complex.mul_re, Complex.exp_re, T]
  have oddm (x) (hx : m x ≠ 0) : x % 2 = 1 := by
    have h : Nat.Coprime x 30 := by by_contra h; simp [m,h] at hx
    by_contra h'
    have d : 2 ∣ Nat.gcd x 30 := Nat.dvd_gcd (by omega) (by decide)
    rw [h.gcd_eq_one] at d; omega
  have oddf (y) (hy : y ∈ S) (h : f y ≠ 0) : y % 2 = 1 := by
    by_cases hy' : y.Prime
    · obtain ⟨k,hk⟩ := hy'.odd_of_ne_two (by have := (mem_Icc.mp hy).1; omega)
      omega
    · exact oddm y (by intro e; simp [f,hy',e] at h)
  have row (y) (hy : y ∈ S) : (∫ t in (0:ℝ)..1/4, ∑ x ∈ S, T y x t) = f y*m (n-y)*(1/4) := by
    rw [intervalIntegral.integral_finsetSum (fun x _ => (ct y x).intervalIntegrable _ _), sum_eq_single (n-y)]
    · have h : y ≤ n := le_trans (mem_Icc.mp hy).2 (Nat.sub_le _ _)
      simp [T, Nat.cast_sub h, sub_add_cancel, intervalIntegral.integral_const, smul_eq_mul] <;> ring
    · intro x hx hxy
      by_cases a : f y = 0
      · simp [T,a]
      by_cases b : m x = 0
      · simp [T,b]
      have := oddm x b
      have oy := oddf y hy a
      obtain ⟨j,hj⟩ := he
      have yl := mem_Icc.mp hy
      let k : ℤ := ((x:ℤ)+y-n)/2
      have ek : (x:ℤ)+y-n = 2*k := by unfold k; omega
      have nk : k ≠ 0 := by omega
      have er : (x:ℝ)+y-n = 2*k := by exact_mod_cast ek
      unfold T; rw [intervalIntegral.integral_const_mul, er, quarter, if_neg nk, mul_zero]
    · intro h; exact (h (mem_Icc.mpr (by have := mem_Icc.mp hy; constructor <;> omega))).elim
  have full : |∫ t in (0:ℝ)..1/4, F t| ≤ 30*A := by
    simp_rw [expand]
    rw [intervalIntegral.integral_finsetSum (fun y _ => (continuous_finsetSum S (fun x _ => ct y x)).intervalIntegrable _ _),
      sum_congr rfl row, ← sum_mul, abs_mul]
    have eq : (∑ y ∈ S, f y*m (n-y)) = ∑ y ∈ S, f y*m (n-y % 30) := by
      apply sum_congr rfl; intro y hy
      have := mem_Icc.mp hy
      have e : (n-y) % 30 = (n-y % 30) % 30 := by omega
      have g : Nat.gcd (n-y) 30 = Nat.gcd (n-y % 30) 30 := by
        rw [Nat.gcd_comm, Nat.gcd_rec, e, ← Nat.gcd_rec, Nat.gcd_comm]
      simp only [m,Nat.Coprime,g]
    rw [eq, abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
    have h := grouped (fun b => m (n-b)) (fun _ => hm _) (n-3) (by omega)
    change |∑ y ∈ S, f y*m (n-y % 30)| ≤ 120*A at h
    linarith
  let r := 1/(6*(n:ℝ))
  have hr : 0 ≤ r := by unfold r; positivity
  have nz (t x) : ‖z t x‖ = 1 := by simp [z, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have small (t : ℝ) (ht : t ∈ Set.Ioc 0 r) : ‖F t‖ ≤ (4*n)*(360*A) := by
    have hpre (v) (hv : v ≤ n) : |∑ i ∈ Icc 3 v, f i| ≤ 120*A := by
      simpa using grouped (fun _ => 1) (by intro; norm_num) v hv
    have hd (i : ℕ) : ‖z t i - z t (i+1)‖ ≤ 2/(n:ℝ) := by
      have e : z t (i+1) = Complex.exp (Complex.I*((2*Real.pi*t:ℝ):ℂ))*z t i := by
        unfold z; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [norm_sub_rev,e, ← sub_one_mul,norm_mul,nz,mul_one]
      apply (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*t)).trans
      have tp := ht.1
      simp only [Real.norm_eq_abs, abs_of_pos (show 0 < 2*Real.pi*t by positivity)]
      apply (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2*Real.pi)).trans
      unfold r; field_simp; linarith [Real.pi_lt_four]
    have wf : ‖W f t‖ ≤ 360*A := by
      have h := ab f (z t) (120*A) (2/n) (n-3) (by omega) (by positivity) (by positivity) hd
        (fun v hv => hpre v (by omega))
      let c := ((∑ i ∈ S, f i : ℝ):ℂ)*z t (n-3)
      have hc : ‖c‖ ≤ 120*A := by
        unfold c; rw [norm_mul,nz,mul_one,Complex.norm_real,Real.norm_eq_abs]; exact hpre _ (by omega)
      calc
        _ ≤ ‖W f t - c‖ + ‖c‖ := norm_le_norm_sub_add _ _
        _ ≤ (↑(n-3:ℕ):ℝ)*(120*A)*(2/n)+120*A := add_le_add h hc
        _ ≤ (n:ℝ)*(120*A)*(2/n)+120*A := by gcongr; omega
        _ = _ := by field_simp; ring
    have wm : ‖W m t‖ ≤ 4*n := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _i ∈ S, (4:ℝ) := sum_le_sum fun i _ => by rw [norm_mul,nz,mul_one,Complex.norm_real,Real.norm_eq_abs]; exact hm i
        _ ≤ _ := by simp [S,Nat.card_Icc]; rw [mul_comm]; gcongr; omega
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,norm_mul,show ‖p t‖ = 1 by simp [p,Complex.norm_exp,Complex.mul_re,Complex.mul_im],mul_one]
    exact mul_le_mul wm wf (norm_nonneg _) (by positivity)
  have origin : |∫ t in (0:ℝ)..r, F t| ≤ 240*A := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ _t in (0:ℝ)..r, (4*n)*(360*A) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hr ?_ (continuous_const.intervalIntegrable _ _)
        filter_upwards with t ht using small t ht
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]; unfold r; field_simp; ring
  change |∫ t in r..(1/4:ℝ), F t| ≤ _
  have adj := intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable (μ := volume) 0 r) (cf.intervalIntegrable r (1/4))
  rw [show (∫ t in r..(1/4:ℝ), F t) = (∫ t in (0:ℝ)..1/4, F t) - ∫ t in (0:ℝ)..r, F t by linarith]
  apply (abs_sub _ _).trans
  apply (add_le_add full origin).trans
  have hl : 100 ≤ Real.log n := hM n (by omega)
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hl 4
  unfold A; field_simp; nlinarith [mul_le_mul_of_nonneg_left hp np.le]
