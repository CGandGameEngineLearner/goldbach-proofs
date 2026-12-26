import Mathlib
import Mathlib.NumberTheory.LSeries.WeakPNT
import Conjectures.Goldbach.AtgWheelAssembly
import Conjectures.Goldbach.AtgWheelPrefixes
import Conjectures.Goldbach.AtgWheelTail
import Conjectures.Goldbach.AtgResidualMajor

open Finset Filter Topology AtgWheel

private theorem inline_prime_mass_floor : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  exact Ev fun n => (99/100:ℝ)*n ≤ ∑ x ∈ Finset.Icc 3 (n-3), pr x) := by
  classical
  have hh := Chebyshev.tendsto_theta_div_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hh.eventually (lt_mem_nhds (show (199:ℝ)/200 < 1 by norm_num)))
  refine ⟨N + 40003, by omega, ?_⟩
  intro n hn _
  let m := n - 3
  have hm : 2 ≤ m := by unfold m; omega
  have h₁ : (199:ℝ)/200 < Chebyshev.theta m / m := hN m (by unfold m; omega)
  have h₂ := (lt_div_iff₀ (show (0:ℝ) < m by exact_mod_cast (show 0 < m by omega))).mp h₁
  have e : (Ioc 0 m).filter Nat.Prime = insert 2 ((Icc 3 m).filter Nat.Prime) := by
    ext x
    simp only [mem_filter, mem_Ioc, mem_insert, mem_Icc]
    constructor
    · rintro ⟨⟨_,h⟩,hp⟩
      have := hp.two_le
      exact or_iff_not_imp_left.mpr fun hx => ⟨⟨by omega,h⟩,hp⟩
    · rintro (rfl | ⟨⟨h,k⟩,hp⟩)
      · exact ⟨⟨by decide,hm⟩,Nat.prime_two⟩
      · exact ⟨⟨by omega,k⟩,hp⟩
  rw [Chebyshev.theta, Nat.floor_natCast, e, sum_insert (by simp)] at h₂
  change (99/100:ℝ)*n ≤ ∑ x ∈ Icc 3 m, if x.Prime then Real.log x else 0
  rw [← sum_filter]
  have hm' : (m:ℝ) + 3 = n := by exact_mod_cast (show m+3=n by unfold m; omega)
  have hn' : (40003:ℝ) ≤ n := by exact_mod_cast (show 40003 ≤ n by omega)
  norm_num only [Nat.cast_ofNat] at h₂
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

private lemma inline_qcos (k : ℤ) :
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

private lemma inline_foldQ (n : ℕ) (he : Even n) :
    (∫ t in (0:ℝ)..1/4, J n model err t) =
    (∑ y ∈ Icc 3 (n-3), err y * model (n-y % 30)) * (1/4) := by
  classical
  let S := Icc 3 (n-3)
  have oddm (x) (hx : model x ≠ 0) : x % 2 = 1 := by
    have h : Nat.Coprime x 30 := by by_contra h; simp [model,h] at hx
    by_contra h'
    have d : 2 ∣ Nat.gcd x 30 := Nat.dvd_gcd (by omega) (by decide)
    rw [h.gcd_eq_one] at d; omega
  have oddf (y) (hy : y ∈ S) (h : err y ≠ 0) : y % 2 = 1 := by
    by_cases hy' : y.Prime
    · obtain ⟨k,hk⟩ := hy'.odd_of_ne_two (by have := (mem_Icc.mp hy).1; omega)
      omega
    · exact oddm y (by intro e; simp [err,pr,hy',e] at h)
  rw [show J n model err = J n err model by funext t; unfold J; rw [mul_comm (wave n model t)]]
  simp_rw [AtgWheel.expand]
  have ct (y x : ℕ) : Continuous fun t => err y * model x * Real.cos (freq n y x*t) := by fun_prop
  rw [intervalIntegral.integral_finsetSum (fun y _ => (continuous_finsetSum S (fun x _ => ct y x)).intervalIntegrable _ _), sum_mul]
  apply sum_congr rfl
  intro y hy
  have yl := mem_Icc.mp hy
  rw [intervalIntegral.integral_finsetSum (fun x _ => (ct y x).intervalIntegrable _ _), sum_eq_single (n-y)]
  · have h : y ≤ n := by omega
    have e : (n-y) % 30 = (n-y % 30) % 30 := by omega
    have g : Nat.gcd (n-y) 30 = Nat.gcd (n-y % 30) 30 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, e, ← Nat.gcd_rec, Nat.gcd_comm]
    have hm : model (n-y) = model (n-y % 30) := by simp only [model,Nat.Coprime,g]
    have hz : freq n y (n-y) = 0 := by unfold freq; rw [Nat.cast_sub h]; ring
    simp [hm,hz,intervalIntegral.integral_const,smul_eq_mul] <;> ring
  · intro x hx hxy
    by_cases a : err y = 0
    · simp [a]
    by_cases b : model x = 0
    · simp [b]
    have := oddm x b
    have oy := oddf y hy a
    obtain ⟨j,hj⟩ := he
    let k : ℤ := ((y:ℤ)+x-n)/2
    have ek : (y:ℤ)+x-n = 2*k := by unfold k; omega
    have nk : k ≠ 0 := by omega
    have er : (y:ℝ)+x-n = 2*k := by exact_mod_cast ek
    unfold freq
    rw [intervalIntegral.integral_const_mul, er, inline_qcos, if_neg nk, mul_zero]
  · intro h; exact (h (mem_Icc.mpr (by constructor <;> omega))).elim

private theorem inline_quarter_mixed_saving : (by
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
  let full (n : ℕ) (f g : ℕ → ℝ) := ∫ t in (0:ℝ)..(1/4:ℝ), J n f g t
  exact ∀ ε : ℝ, 0 < ε → Ev fun n => |full n model err| ≤ ε*n) := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨N,hN,H⟩ := Conjectures.Goldbach.AtgWheelPrefixes
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (max 1 (30/ε))))
  refine ⟨max N M, by omega, ?_⟩
  intro n hn he
  change |∫ t in (0:ℝ)..1/4, J n model err t| ≤ ε*n
  rw [inline_foldQ n he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  let A := (n:ℝ)/Real.log n ^ 4
  have hA : 0 ≤ A := by unfold A; positivity
  let S := Icc 3 (n-3)
  have maps : ∀ x ∈ S, x % 30 ∈ range 30 := fun x _ => mem_range.mpr (by omega)
  have bound : |∑ x ∈ S, err x * model (n-x % 30)| ≤ 120*A := by
    rw [← sum_fiberwise_of_maps_to maps (fun x => err x * model (n-x % 30))]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _b ∈ range 30, A*4 := by
        apply sum_le_sum
        intro b hb
        rw [show (∑ x ∈ S.filter (fun x => x % 30 = b), err x*model (n-x % 30)) =
            (∑ x ∈ S.filter (fun x => x % 30 = b), err x)*model (n-b) by
              rw [sum_mul]; exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], abs_mul]
        have hm : |model (n-b)| ≤ 4 := by unfold model; split <;> norm_num
        exact mul_le_mul (H n (by omega) he (n-3) (by omega) b hb) hm (abs_nonneg _) hA
      _ = _ := by simp; ring
  apply (mul_le_mul_of_nonneg_right bound (by norm_num : (0:ℝ) ≤ 1/4)).trans
  have hl : max 1 (30/ε) ≤ Real.log n := hM n (by omega)
  have h1 := (max_le_iff.mp hl).1
  have hp : 0 < Real.log n := by linarith
  have h4 : 30/ε ≤ Real.log n ^ 4 := (max_le_iff.mp hl).2.trans (le_self_pow₀ h1 (by decide))
  have hh := (div_le_iff₀ hε).mp h4
  unfold A
  rw [show 120*((n:ℝ)/Real.log n ^ 4)*(1/4) = 30*n/Real.log n ^ 4 by ring]
  apply (div_le_iff₀ (pow_pos hp 4)).mpr
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) n)]

theorem Conjectures.Goldbach.AtgTailSeventeen : (by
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
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  exact (Ev fun n => -(17/100:ℝ)*n ≤ cutArc n) → Ev fun n => ∃ x ∈ Finset.Icc 3 (n-3), x.Prime ∧ (n-x).Prime) := by
  classical
  intro Ev l pr model err wave J r₀ arc major minor cutArc hcut
  obtain ⟨N1, hN1_40, hN1⟩ := inline_prime_mass_floor
  obtain ⟨N2, _, hN2⟩ := Conjectures.Goldbach.AtgWheelTail
  obtain ⟨N3, _, hN3⟩ := Conjectures.Goldbach.AtgWheelPrefixes
  obtain ⟨N4, _, hN4⟩ := inline_quarter_mixed_saving (1 / 400 : ℝ) (by norm_num)
  obtain ⟨N5, _, hN5⟩ := Conjectures.Goldbach.AtgResidualMajor
  obtain ⟨N6, _, hN6⟩ := hcut
  let N0 : ℕ := max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) ⌈Real.exp 24000⌉₊)
  refine ⟨N0, hN1_40.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), ?_⟩
  intro n hn heven
  have hn1 : N1 ≤ n := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hn
  have hn2 : N2 ≤ n := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hn
  have hn3 : N3 ≤ n := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hn
  have hn4 : N4 ≤ n := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hn
  have hn5 : N5 ≤ n := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hn
  have hn6 : N6 ≤ n := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hn
  have hnExp : Real.exp 24000 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hn40 : 40003 ≤ n := hN1_40.trans hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_ge : (24000 : ℝ) ≤ Real.log n := (Real.le_log_iff_exp_le hn_pos).mpr hnExp
  have hlog_ge1 : (1 : ℝ) ≤ Real.log n := by linarith
  have hlog_pos : 0 < Real.log n := by linarith
  have hlog4_ge : (24000 : ℝ) ≤ (Real.log n) ^ 4 := by
    have h2 : Real.log n ≤ (Real.log n) ^ 4 := by
      simpa using pow_le_pow_right₀ hlog_ge1 (show 1 ≤ 4 by decide)
    linarith
  have hpr_floor : (99 / 100 : ℝ) * (n : ℝ) ≤ ∑ x ∈ Finset.Icc 3 (n - 3), AtgWheel.pr x :=
    hN1 n hn1 heven
  have hbot : (81 / 1000 : ℝ) * (n : ℝ) ≤ ∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.pr AtgWheel.pr t := by
    have hb := AtgWheel.bottom hn40
    have hsq : ((99 / 100 : ℝ) * (n : ℝ)) ^ 2 ≤ (∑ x ∈ Finset.Icc 3 (n - 3), AtgWheel.pr x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpr_floor 2
    have hr0_nn : 0 ≤ AtgWheel.r₀ n / 2 := by unfold AtgWheel.r₀; positivity
    have hstep : AtgWheel.r₀ n / 2 * ((99 / 100 : ℝ) * (n : ℝ)) ^ 2 ≤
        AtgWheel.r₀ n / 2 * (∑ x ∈ Finset.Icc 3 (n - 3), AtgWheel.pr x) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hr0_nn
    have hcalc : (81 / 1000 : ℝ) * (n : ℝ) ≤ AtgWheel.r₀ n / 2 * ((99 / 100 : ℝ) * (n : ℝ)) ^ 2 := by
      unfold AtgWheel.r₀
      field_simp [hn_pos.ne']
      nlinarith [hn_pos]
    exact (hcalc.trans hstep).trans hb
  have hmodel_arc : (18 / 100 : ℝ) * (n : ℝ) ≤ AtgWheel.arc n AtgWheel.model AtgWheel.model :=
    hN2 n hn2 heven
  have hfull_me : |∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.err t| ≤ (1 / 400 : ℝ) * (n : ℝ) :=
    hN4 n hn4 heven
  have hres_maj : -(8 / 100 : ℝ) * (n : ℝ) ≤
      AtgWheel.arc n AtgWheel.err AtgWheel.err - cutArc n :=
    hN5 n hn5 heven
  have hcut_n : -(17 / 100 : ℝ) * (n : ℝ) ≤ cutArc n :=
    hN6 n hn6 heven
  have hS_bd : ∀ u ≤ n, |∑ x ∈ Finset.Icc 3 u, AtgWheel.err x| ≤ 30 * (n : ℝ) / (Real.log n) ^ 4 := by
    intro u hu
    have hpart : ∑ x ∈ Finset.Icc 3 u, AtgWheel.err x =
        ∑ b ∈ Finset.range 30,
          ∑ x ∈ (Finset.Icc 3 u).filter (fun x => x % 30 = b), AtgWheel.err x :=
      (Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 3 u) (t := Finset.range 30)
        (g := fun x => x % 30)
        (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x (by decide))) AtgWheel.err).symm
    rw [hpart]
    calc |∑ b ∈ Finset.range 30,
            ∑ x ∈ (Finset.Icc 3 u).filter (fun x => x % 30 = b), AtgWheel.err x|
        ≤ ∑ b ∈ Finset.range 30,
            |∑ x ∈ (Finset.Icc 3 u).filter (fun x => x % 30 = b), AtgWheel.err x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ Finset.range 30, ((n : ℝ) / (Real.log n) ^ 4) :=
          Finset.sum_le_sum fun b hb => hN3 n hn3 heven u hu b hb
      _ = 30 * (n : ℝ) / (Real.log n) ^ 4 := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  let B : ℝ := 30 * (n : ℝ) / (Real.log n) ^ 4
  have hB_nn : 0 ≤ B := by positivity
  let S : ℕ → ℝ := fun u => ∑ x ∈ Finset.Icc 3 u, AtgWheel.err x
  have habel : ∀ (m : ℕ) (e : ℕ → ℂ),
      ∑ x ∈ Finset.Icc 3 m, (AtgWheel.err x : ℂ) * e x =
        (S m : ℂ) * e m +
          ∑ x ∈ Finset.Ico 3 m, (S x : ℂ) * (e x - e (x + 1)) := by
    intro m e
    induction m with
    | zero => simp [S]
    | succ k ih =>
      by_cases hk : k < 2
      · have h1 : Finset.Icc 3 (k + 1) = ∅ := by ext x; simp; omega
        have h2 : Finset.Ico 3 (k + 1) = ∅ := by ext x; simp; omega
        simp [S, h1, h2]
      · by_cases hk2 : k = 2
        · subst hk2; simp [S]
        · have hk3 : 3 ≤ k := by omega
          have hIcc : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
            ext x; simp; omega
          have hIco : Finset.Ico 3 (k + 1) = insert k (Finset.Ico 3 k) := by
            ext x; simp; omega
          have hSsucc : S (k + 1) = S k + AtgWheel.err (k + 1) := by
            dsimp only [S]
            rw [hIcc, Finset.sum_insert (by simp)]
            ring
          rw [hIcc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp), hSsucc]
          push_cast
          ring
  have hbot_me : |∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.model AtgWheel.err t| ≤
      (1 / 400 : ℝ) * (n : ℝ) := by
    have hr0_nn : (0 : ℝ) ≤ AtgWheel.r₀ n := by unfold AtgWheel.r₀; positivity
    have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) (AtgWheel.r₀ n),
        ‖AtgWheel.J n AtgWheel.model AtgWheel.err t‖ ≤ (4 * (n : ℝ)) * (3 * B) := by
      intro t ht
      rw [Set.uIoc_of_le hr0_nn] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 / (6 * (n : ℝ)) := ht.2
      let e : ℕ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (t : ℂ))
      have hnorm_e : ∀ x : ℕ, ‖e x‖ = 1 := fun x => by
        dsimp only [e]
        rw [show (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) * (t : ℂ) =
            ((2 * Real.pi * (x : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hw_m : ‖AtgWheel.wave n AtgWheel.model t‖ ≤ 4 * (n : ℝ) := by
        calc ‖AtgWheel.wave n AtgWheel.model t‖
            ≤ ∑ x ∈ Finset.Icc 3 (n - 3), ‖(AtgWheel.model x : ℂ) * e x‖ := norm_sum_le _ _
          _ ≤ ∑ _x ∈ Finset.Icc 3 (n - 3), (4 : ℝ) := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_e, mul_one]
              unfold AtgWheel.model
              split_ifs <;> norm_num
          _ = ((Finset.Icc 3 (n - 3)).card : ℝ) * 4 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * 4 := by
              apply mul_le_mul_of_nonneg_right _ (by norm_num)
              rw [Nat.card_Icc]; exact_mod_cast (by omega : n - 3 + 1 - 3 ≤ n)
          _ = 4 * (n : ℝ) := by ring
      have hw_e : ‖AtgWheel.wave n AtgWheel.err t‖ ≤ 3 * B := by
        change ‖∑ x ∈ Finset.Icc 3 (n - 3), (AtgWheel.err x : ℂ) * e x‖ ≤ 3 * B
        rw [habel (n - 3) e]
        have h1 : ‖(S (n - 3) : ℂ) * e (n - 3)‖ ≤ B := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_e, mul_one]
          exact hS_bd (n - 3) (by omega)
        have hdiff_e : ∀ x : ℕ, ‖e x - e (x + 1)‖ ≤ 2 * Real.pi * t := by
          intro x
          dsimp only [e]
          have hfac :
              Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) -
                Complex.exp (2 * Real.pi * Complex.I * ((x + 1 : ℕ) : ℂ) * (t : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) *
                (1 - Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) := by
            push_cast
            rw [show (2 : ℂ) * Real.pi * Complex.I * ((x : ℂ) + 1) * (t : ℂ) =
                2 * Real.pi * Complex.I * (x : ℂ) * (t : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ) by ring,
              Complex.exp_add]
            ring
          rw [hfac, norm_mul, hnorm_e x, one_mul]
          have heq : (1 : ℂ) - Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) =
              -(Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)) *
                (Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) -
                  Complex.exp (-(((Real.pi * t : ℝ) : ℂ) * Complex.I))) := by
            rw [mul_sub, neg_mul, neg_mul, ← Complex.exp_add, ← Complex.exp_add]
            simp only [show (((Real.pi * t : ℝ) : ℂ) * Complex.I) + (((Real.pi * t : ℝ) : ℂ) * Complex.I) =
                ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring, add_neg_cancel, Complex.exp_zero]
            ring
          have hsin : Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) -
              Complex.exp (-(((Real.pi * t : ℝ) : ℂ) * Complex.I)) =
              ((2 * Real.sin (Real.pi * t) : ℝ) : ℂ) * Complex.I := by
            rw [show -(((Real.pi * t : ℝ) : ℂ) * Complex.I) =
                ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
            simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
            push_cast
            ring
          rw [show (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) =
              ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring, heq, hsin]
          rw [norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
            norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |Real.sin (Real.pi * t)|
              ≤ 2 * |Real.pi * t| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
            _ = 2 * Real.pi * t := by
                rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le ht0)]
                ring
        have h2 : ‖∑ x ∈ Finset.Ico 3 (n - 3), (S x : ℂ) * (e x - e (x + 1))‖ ≤ 2 * B := by
          calc ‖∑ x ∈ Finset.Ico 3 (n - 3), (S x : ℂ) * (e x - e (x + 1))‖
              ≤ ∑ x ∈ Finset.Ico 3 (n - 3), ‖(S x : ℂ) * (e x - e (x + 1))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _x ∈ Finset.Ico 3 (n - 3), (B * (2 * Real.pi * t)) := by
                refine Finset.sum_le_sum fun x hx => ?_
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul (hS_bd x (by simp at hx; omega)) (hdiff_e x)
                  (norm_nonneg _) hB_nn
            _ = ((Finset.Ico 3 (n - 3)).card : ℝ) * (B * (2 * Real.pi * t)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℝ) * (B * (2 * Real.pi * (1 / (6 * (n : ℝ))))) := by
                have hcard : ((Finset.Ico 3 (n - 3)).card : ℝ) ≤ (n : ℝ) := by
                  rw [Nat.card_Ico]; exact_mod_cast (by omega : n - 3 - 3 ≤ n)
                have ht_le : 2 * Real.pi * t ≤ 2 * Real.pi * (1 / (6 * (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left ht1 (by positivity)
                exact mul_le_mul hcard (mul_le_mul_of_nonneg_left ht_le hB_nn)
                  (by positivity) hn_pos.le
            _ = (Real.pi / 3) * B := by
                field_simp [hn_pos.ne']
                ring
            _ ≤ 2 * B :=
                mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hB_nn
        exact (norm_add_le _ _).trans (by linarith)
      have hphase : ‖Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))‖ = 1 := by
        rw [show (-2 : ℂ) * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) =
            ((-2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      calc ‖AtgWheel.J n AtgWheel.model AtgWheel.err t‖
          ≤ ‖AtgWheel.wave n AtgWheel.model t * AtgWheel.wave n AtgWheel.err t *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))‖ := by
            rw [Real.norm_eq_abs]
            exact Complex.abs_re_le_norm _
        _ = ‖AtgWheel.wave n AtgWheel.model t‖ * ‖AtgWheel.wave n AtgWheel.err t‖ := by
            rw [norm_mul, norm_mul, hphase, mul_one]
        _ ≤ (4 * (n : ℝ)) * (3 * B) :=
            mul_le_mul hw_m hw_e (norm_nonneg _) (by positivity)
    have hint : |∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.model AtgWheel.err t| ≤
        ((4 * (n : ℝ)) * (3 * B)) * |AtgWheel.r₀ n - 0| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [sub_zero, abs_of_nonneg hr0_nn] at hint
    have hsimp : ((4 * (n : ℝ)) * (3 * B)) * AtgWheel.r₀ n = 60 * (n : ℝ) / (Real.log n) ^ 4 := by
      dsimp only [B, AtgWheel.r₀]
      field_simp [hn_pos.ne', hlog_pos.ne']
      ring
    rw [hsimp] at hint
    have hfrac : 60 * (n : ℝ) / (Real.log n) ^ 4 ≤ (1 / 400 : ℝ) * (n : ℝ) := by
      rw [div_le_iff₀ (pow_pos hlog_pos 4)]
      nlinarith [hn_pos, hlog4_ge]
    exact hint.trans hfrac
  have hme_arc : |AtgWheel.arc n AtgWheel.model AtgWheel.err| ≤ (1 / 200 : ℝ) * (n : ℝ) := by
    have hsplit_me : (∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.model AtgWheel.err t) +
        AtgWheel.arc n AtgWheel.model AtgWheel.err =
        ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.err t :=
      intervalIntegral.integral_add_adjacent_intervals
        ((AtgWheel.cont n AtgWheel.model AtgWheel.err).intervalIntegrable _ _)
        ((AtgWheel.cont n AtgWheel.model AtgWheel.err).intervalIntegrable _ _)
    have heq : AtgWheel.arc n AtgWheel.model AtgWheel.err =
        (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.err t) -
          ∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.model AtgWheel.err t := by
      linarith
    rw [heq]
    calc |(∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.err t) -
            ∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.model AtgWheel.err t|
        ≤ |∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.err t| +
            |∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.model AtgWheel.err t| :=
          abs_sub _ _
      _ ≤ (1 / 400 : ℝ) * (n : ℝ) + (1 / 400 : ℝ) * (n : ℝ) := add_le_add hfull_me hbot_me
      _ = (1 / 200 : ℝ) * (n : ℝ) := by ring
  by_contra hno
  have hzero : (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.pr AtgWheel.pr t) = 0 :=
    AtgWheel.quarter n heven hno
  have hsplit_pr : (∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.pr AtgWheel.pr t) +
      AtgWheel.arc n AtgWheel.pr AtgWheel.pr =
      ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.pr AtgWheel.pr t :=
    intervalIntegral.integral_add_adjacent_intervals
      ((AtgWheel.cont n AtgWheel.pr AtgWheel.pr).intervalIntegrable _ _)
      ((AtgWheel.cont n AtgWheel.pr AtgWheel.pr).intervalIntegrable _ _)
  have hsp := AtgWheel.split n
  have hme_lo : -((1 / 200 : ℝ) * (n : ℝ)) ≤ AtgWheel.arc n AtgWheel.model AtgWheel.err :=
    (abs_le.mp hme_arc).1
  linarith
