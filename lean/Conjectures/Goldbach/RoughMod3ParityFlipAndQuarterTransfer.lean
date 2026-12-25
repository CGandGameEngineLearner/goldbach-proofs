import Mathlib

private theorem easy_mod3_a :
    (let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
      let γ : ℂ := (ω ^ 2 + ω) / 2
      let γt : ℂ := (-ω ^ 2 + ω) / 2
      γ = -(1 / 2 : ℂ) ∧ γt ^ 2 = -(3 / 4 : ℂ) ∧ γ ^ 5 = -(1 / 32 : ℂ) ∧
        γ ^ 5 + γ ^ 3 * γt ^ 2 = (1 / 16 : ℂ)) := by
  dsimp only
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  change (w^2+w)/2 = -(1/2:ℂ) ∧ ((-w^2+w)/2)^2 = -(3/4:ℂ) ∧
    ((w^2+w)/2)^5 = -(1/32:ℂ) ∧
    ((w^2+w)/2)^5 + ((w^2+w)/2)^3 * ((-w^2+w)/2)^2 = (1/16:ℂ)
  have hw3 : w^3=1 := by
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    norm_num
    convert Complex.exp_two_pi_mul_I using 1 <;> ring
  have hwn : w ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have hp : (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hz : (2 * (Real.pi:ℂ) * Complex.I) * (1/3 - (n:ℂ)) = 0 := by
      linear_combination hn
    have h1 : (1/3:ℂ) - (n:ℂ)=0 := (mul_eq_zero.mp hz).resolve_left hp
    have h3 : (3:ℂ)*(n:ℂ)=1 := by linear_combination -3*h1
    have hi : (3:ℤ)*n=1 := by exact_mod_cast h3
    omega
  have hpoly : w^2+w+1=0 := by
    have hz : (w-1)*(w^2+w+1)=0 := by linear_combination hw3
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hwn)
  have hg : (w^2+w)/2 = -(1/2:ℂ) := by linear_combination hpoly/2
  have ht : ((-w^2+w)/2)^2 = -(3/4:ℂ) := by
    calc
      _ = ((w^2+w)/2)^2 - w^3 := by ring
      _ = _ := by rw [hg, hw3]; norm_num
  exact ⟨hg,ht,by rw [hg];norm_num,by rw [hg,ht];norm_num⟩

private theorem easy_mod3_b :
    ((∀ n₁ n₂ : ℕ,
        1 + (-1 : ℤ) ^ (n₁ + n₂) = 0 ∨ 1 + (-1 : ℤ) ^ (n₁ + n₂) = 2) ∧
      (∀ (S : Finset (ℕ × ℕ)) (f : ℕ → ℕ → ℝ), (∀ p ∈ S, 0 ≤ f p.1 p.2) →
        0 ≤ (∑ p ∈ S, (1 + (-1 : ℝ) ^ (p.1 + p.2)) * f p.1 p.2) ∧
        (∑ p ∈ S, (1 + (-1 : ℝ) ^ (p.1 + p.2)) * f p.1 p.2) ≤ 2 * ∑ p ∈ S, f p.1 p.2)) := by
  classical
  constructor
  · intro n₁ n₂
    rcases Nat.even_or_odd (n₁+n₂) with he|ho
    · right; simp [he.neg_one_pow]
    · left; simp [ho.neg_one_pow]
  · intro S f hf
    have hcoeff (p : ℕ×ℕ) : 0 ≤ 1+(-1:ℝ)^(p.1+p.2) ∧ 1+(-1:ℝ)^(p.1+p.2) ≤ 2 := by
      rcases Nat.even_or_odd (p.1+p.2) with he|ho
      · rw [he.neg_one_pow]; norm_num
      · rw [ho.neg_one_pow]; norm_num
    constructor
    · exact Finset.sum_nonneg fun p hp => mul_nonneg (hcoeff p).1 (hf p hp)
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hcoeff p).2 (hf p hp)

private theorem easy_mod3_d :
    ((∀ u : ℝ, Real.cosh u ≤ Real.exp (u ^ 2 / 2)) ∧
      (∀ (n : ℕ) (lam : ℝ) (θ : Fin n → ℝ),
        (∏ k : Fin n,
          (Real.exp (lam * Real.cos (θ k)) + Real.exp (-(lam * Real.cos (θ k)))) / 2) =
          (∏ k : Fin n, Real.cosh (lam * Real.cos (θ k))) ∧
        (∏ k : Fin n, Real.cosh (lam * Real.cos (θ k))) ≤
          Real.exp (∑ k : Fin n, (lam * Real.cos (θ k)) ^ 2 / 2))) := by
  refine ⟨Real.cosh_le_exp_half_sq, ?_⟩
  intro n lam θ
  constructor
  · simp_rw [Real.cosh_eq]
  · rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i hi => (Real.cosh_pos _).le) (fun i hi => Real.cosh_le_exp_half_sq _)


open scoped BigOperators
open MeasureTheory intervalIntegral

private theorem em3_quarter (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in (0:ℝ)..1, f x) =
      (1/4:ℝ) * ∫ y in (0:ℝ)..1, ∑ j ∈ Finset.range 4, f ((y+(j:ℝ))/4) := by
  have hf' (j : ℕ) : Continuous (fun y : ℝ => f ((y+(j:ℝ))/4)) := by fun_prop
  rw [intervalIntegral.integral_finsetSum (fun j hj => (hf' j).intervalIntegrable _ _)]
  have he (j : ℕ) :
      (∫ y in (0:ℝ)..1, f ((y+(j:ℝ))/4)) =
        (4:ℝ)*(∫ x in ((j:ℝ)/4)..(((j+1:ℕ):ℝ)/4), f x) := by
    calc
      _ = ∫ y in (0:ℝ)..1, f (y/4+(j:ℝ)/4) := by
        congr 1
        funext y
        congr 1
        ring
      _ = _ := by
        rw [intervalIntegral.integral_comp_div_add f (by norm_num : (4:ℝ)≠0)]
        simp only [zero_div,zero_add,smul_eq_mul,Nat.cast_add,Nat.cast_one]
        congr 2
        ring
  simp only [he, ← Finset.mul_sum]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (n:=4) (a:=fun j : ℕ => (j:ℝ)/4) (f:=f)
    (μ:=volume) (fun j hj => hf.intervalIntegrable _ _)
  norm_num at hsum
  simp only [Nat.cast_add,Nat.cast_one]
  rw [hsum]
  ring

private theorem em3_step (V h F : ℝ → ℝ) (U : ℝ)
    (hV : Continuous V) (hh : Continuous h) (hF : Continuous F)
    (hper : Function.Periodic F 1) (hFpos : ∀ y, 0 ≤ F y)
    (hTr : ∀ y ∈ Set.Icc (0:ℝ) 1,
       (1/4:ℝ)*∑ j ∈ Finset.range 4, Real.exp (V ((y+(j:ℝ))/4))*h ((y+(j:ℝ))/4) ≤ Real.exp U*h y) :
    (∫ x in (0:ℝ)..1, Real.exp (V x)*h x*F (4*x)) ≤ Real.exp U*(∫ y in (0:ℝ)..1, h y*F y) := by
  let f := fun x : ℝ => Real.exp (V x)*h x*F (4*x)
  have hf : Continuous f := by unfold f; fun_prop
  let g := fun y : ℝ => (1/4:ℝ)*∑ j ∈ Finset.range 4, f ((y+(j:ℝ))/4)
  have hg : Continuous g := by
    unfold g
    apply continuous_const.mul
    exact continuous_finsetSum (f:=fun (j : ℕ) (y : ℝ) => f ((y+(j:ℝ))/4)) (Finset.range 4) (fun j hj => by fun_prop)
  have hg' (y : ℝ) : g y =
      ((1/4:ℝ)*∑ j ∈ Finset.range 4, Real.exp (V ((y+(j:ℝ))/4))*h ((y+(j:ℝ))/4))*F y := by
    unfold g f
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hEq : F (4*((y+(j:ℝ))/4)) = F y := by
      rw [show 4*((y+(j:ℝ))/4)=y+(j:ℝ)*1 by ring]
      exact (hper.nat_mul j) y
    rw [hEq]
  have hPt : ∀ y ∈ Set.Icc (0:ℝ) 1, g y ≤ Real.exp U*(h y*F y) := by
    intro y hy
    rw [hg',← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hTr y hy) (hFpos y)
  have hx : Continuous (fun y => Real.exp U*(h y*F y)) := by fun_prop
  change (∫ x in (0:ℝ)..1, f x) ≤ _
  rw [em3_quarter f hf, ← intervalIntegral.integral_const_mul]
  change (∫ y in (0:ℝ)..1,g y) ≤ _
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (by norm_num) (hg.intervalIntegrable _ _) (hx.intervalIntegrable _ _) hPt

private theorem easy_mod3_transfer (V h : ℝ → ℝ) (m M U : ℝ)
    (hV : Continuous V) (hh : Continuous h)
    (hVp : ∀ x, V (x+1)=V x) (hhp : ∀ x, h (x+1)=h x)
    (hm : 0 < m) (hM : m ≤ M) (hhbounds : ∀ x, m ≤ h x ∧ h x ≤ M)
    (hTr : ∀ y ∈ Set.Icc (0:ℝ) 1,
      (1/4:ℝ)*∑ j ∈ Finset.range 4, Real.exp (V ((y+(j:ℝ))/4))*h ((y+(j:ℝ))/4) ≤ Real.exp U*h y) :
    ∀ k : ℕ, (∫ x in (0:ℝ)..1, Real.exp (∑ r ∈ Finset.range k, V ((4:ℝ)^r*x))) ≤ (M/m)*Real.exp ((k:ℝ)*U) := by
  let F := fun (k : ℕ) (x : ℝ) => Real.exp (∑ r ∈ Finset.range k, V ((4:ℝ)^r*x))
  have hFc (k : ℕ) : Continuous (F k) := by
    unfold F
    apply Real.continuous_exp.comp
    exact continuous_finsetSum (f:=fun r x => V ((4:ℝ)^r*x)) (Finset.range k) (fun r hr => by fun_prop)
  have hFp (k : ℕ) : Function.Periodic (F k) 1 := by
    intro x
    unfold F
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    have hP : Function.Periodic V 1 := hVp
    calc
      V ((4:ℝ)^r*(x+1)) = V ((4:ℝ)^r*x+((4^r:ℕ):ℝ)*1) := by congr 1; push_cast; ring
      _ = _ := (hP.nat_mul (4^r)) ((4:ℝ)^r*x)
  have hFpos (k : ℕ) (x : ℝ) : 0 ≤ F k x := (Real.exp_pos _).le
  have hFs (k : ℕ) (x : ℝ) : F (k+1) x=Real.exp (V x)*F k (4*x) := by
    unfold F
    rw [Finset.sum_range_succ',Real.exp_add, mul_comm]
    simp only [pow_zero,one_mul]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    rw [pow_succ]
    ring_nf
  have hB (k : ℕ) : (∫ x in (0:ℝ)..1, h x*F k x) ≤ M*Real.exp ((k:ℝ)*U) := by
    induction k with
    | zero =>
      simp only [F,Finset.range_zero, Finset.sum_empty, Real.exp_zero, mul_one,Nat.cast_zero,zero_mul]
      have hb := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
        (hh.intervalIntegrable _ _) (continuous_const.intervalIntegrable (μ:=volume) 0 1)
        (fun x _ => (hhbounds x).2)
      simpa using hb
    | succ k ih =>
      have hstep := em3_step V h (F k) U hV hh (hFc k) (hFp k) (hFpos k) hTr
      have he : (∫ x in (0:ℝ)..1, h x*F (k+1) x) =
          ∫ x in (0:ℝ)..1, Real.exp (V x)*h x*F k (4*x) := by
        congr 1
        funext x
        rw [hFs]
        ring
      rw [he]
      calc
        _ ≤ Real.exp U * (∫ x in (0:ℝ)..1, h x*F k x) := hstep
        _ ≤ Real.exp U*(M*Real.exp ((k:ℝ)*U)) := mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = _ := by rw [Nat.cast_succ,add_mul,one_mul, Real.exp_add]; ring
  intro k
  have hA : m*(∫ x in (0:ℝ)..1, F k x) ≤ ∫ x in (0:ℝ)..1, h x*F k x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num) (continuous_const.mul (hFc k) |>.intervalIntegrable _ _)
      (hh.mul (hFc k) |>.intervalIntegrable _ _)
      (fun x hx => mul_le_mul_of_nonneg_right (hhbounds x).1 (hFpos k x))
  have ha := hA.trans (hB k)
  change (∫ x in (0:ℝ)..1, F k x) ≤ _
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hm).2 (by linarith)

theorem Conjectures.Goldbach.RoughMod3ParityFlipAndQuarterTransfer : (by
  classical
  exact
    (let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
      let γ : ℂ := (ω ^ 2 + ω) / 2
      let γt : ℂ := (-ω ^ 2 + ω) / 2
      γ = -(1 / 2 : ℂ) ∧ γt ^ 2 = -(3 / 4 : ℂ) ∧ γ ^ 5 = -(1 / 32 : ℂ) ∧
        γ ^ 5 + γ ^ 3 * γt ^ 2 = (1 / 16 : ℂ)) ∧
    ((∀ n₁ n₂ : ℕ,
        1 + (-1 : ℤ) ^ (n₁ + n₂) = 0 ∨ 1 + (-1 : ℤ) ^ (n₁ + n₂) = 2) ∧
      (∀ (S : Finset (ℕ × ℕ)) (f : ℕ → ℕ → ℝ), (∀ p ∈ S, 0 ≤ f p.1 p.2) →
        0 ≤ (∑ p ∈ S, (1 + (-1 : ℝ) ^ (p.1 + p.2)) * f p.1 p.2) ∧
        (∑ p ∈ S, (1 + (-1 : ℝ) ^ (p.1 + p.2)) * f p.1 p.2) ≤ 2 * ∑ p ∈ S, f p.1 p.2)) ∧
    (∀ (V h : ℝ → ℝ) (m M U : ℝ),
      Continuous V → Continuous h →
      (∀ x, V (x + 1) = V x) → (∀ x, h (x + 1) = h x) →
      0 < m → m ≤ M → (∀ x, m ≤ h x ∧ h x ≤ M) →
      (∀ y ∈ Set.Icc (0 : ℝ) 1,
        (1 / 4 : ℝ) * ∑ j ∈ Finset.range 4,
          Real.exp (V ((y + (j : ℝ)) / 4)) * h ((y + (j : ℝ)) / 4) ≤ Real.exp U * h y) →
      ∀ k : ℕ,
        (∫ x in (0 : ℝ)..1, Real.exp (∑ r ∈ Finset.range k, V ((4 : ℝ) ^ r * x))) ≤
          (M / m) * Real.exp ((k : ℝ) * U)) ∧
    ((∀ u : ℝ, Real.cosh u ≤ Real.exp (u ^ 2 / 2)) ∧
      (∀ (n : ℕ) (lam : ℝ) (θ : Fin n → ℝ),
        (∏ k : Fin n,
          (Real.exp (lam * Real.cos (θ k)) + Real.exp (-(lam * Real.cos (θ k)))) / 2) =
          (∏ k : Fin n, Real.cosh (lam * Real.cos (θ k))) ∧
        (∏ k : Fin n, Real.cosh (lam * Real.cos (θ k))) ≤
          Real.exp (∑ k : Fin n, (lam * Real.cos (θ k)) ^ 2 / 2)))) := by
  exact ⟨easy_mod3_a, easy_mod3_b, easy_mod3_transfer, easy_mod3_d⟩
