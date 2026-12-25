import Mathlib

open Finset Real intervalIntegral

namespace FullBranch

private lemma trig (n : ℕ) (pn : 0 < n) :
    (∫ x in (0:ℝ)..1, cos (2*π*n*x)) = 0 := by
  rw [integral_comp_mul_left Real.cos (by positivity),integral_cos,mul_one,mul_zero,sin_zero,
    mul_comm (2*π) (n:ℝ)]
  have s := Real.sin_add_nat_mul_two_pi 0 n
  rw [zero_add,sin_zero] at s
  simp [s]

private lemma series (x : ℝ) : HasSum (fun n : ℕ => x^n/n.factorial) (exp x) :=
  Real.exp_eq_exp_ℝ.symm ▸ NormedSpace.expSeries_div_hasSum_exp x

/-- A uniform Taylor remainder on the entire real line. -/
private lemma tail {v R : ℝ} (h : |v| ≤ R) (n : ℕ) :
    |exp v - ∑ k ∈ range n, v^k/k.factorial| ≤ exp R * R^n/n.factorial := by
  have u := series v
  have p : 0 ≤ R := (abs_nonneg v).trans h
  let f := fun i : ℕ => v^(i+n)/(i+n).factorial
  have sm : Summable f := (summable_nat_add_iff n).mpr u.summable
  have e : exp v - ∑ k ∈ range n, v^k/k.factorial = ∑' i, f i := by
    have eq := u.summable.sum_add_tsum_nat_add n
    rw [u.tsum_eq] at eq
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact eq.symm)
  rw [e,← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm sm.norm).trans
  have g := (series R).mul_right (R^n/n.factorial)
  rw [mul_div_assoc,←g.tsum_eq]
  apply sm.norm.tsum_le_tsum _ g.summable
  intro i
  unfold f
  rw [Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (by positivity : (0:ℝ) < (i+n).factorial),
    div_mul_div_comm,←pow_add]
  apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity)
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
    (Nat.factorial_mul_factorial_dvd_factorial_add i n)

private lemma partition {b : ℕ} (hb : 0 < b) {F : ℝ → ℝ} (hF : Continuous F) :
    (∫ y in (0:ℝ)..1, ∑ j ∈ range b, F ((y+j)/b)) =
      (b:ℝ)*(∫ x in (0:ℝ)..1, F x) := by
  let a := fun j : ℕ => (j:ℝ)/b
  have pn : (0:ℝ) < b := by positivity
  have part (j : ℕ) :
      (∫ y in (0:ℝ)..1, F ((y+j)/b)) = (b:ℝ)*(∫ x in a j..a (j+1), F x) := by
    rw [integral_comp_add_right (fun t => F (t/b)) (j:ℝ),integral_comp_div F pn.ne']
    simp [a,add_comm]
  rw [integral_finsetSum (s:=range b) (f:=fun (j:ℕ) y => F ((y+(j:ℝ))/b))
    (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [part]
  rw [←mul_sum,sum_integral_adjacent_intervals (a:=a) (n:=b)
    (fun _ _ => hF.intervalIntegrable _ _)]
  simp [a,pn.ne']

private noncomputable def transfer (b : ℕ) (V f : ℝ → ℝ) (y : ℝ) :=
  (1/(b:ℝ))*∑ j ∈ range b, exp (V ((y+j)/b))*f ((y+j)/b)

private lemma dual {b : ℕ} {V f g : ℝ → ℝ} (hb : 0 < b) (hv : Continuous V)
    (hf : Continuous f) (hg : Continuous g) (pg : Function.Periodic g 1) :
    (∫ y in (0:ℝ)..1, g y * transfer b V f y) =
      ∫ x in (0:ℝ)..1, g (b*x) * exp (V x) * f x := by
  let F := fun x : ℝ => g (b*x)*exp (V x)*f x
  have p : (0:ℝ) < b := by positivity
  have eq (y : ℝ) : g y * transfer b V f y =
      1/(b:ℝ)*(∑ j ∈ range b, F ((y+j)/b)) := by
    unfold transfer
    rw [mul_left_comm,mul_sum (range b) _ (g y)]
    congr 1
    apply sum_congr rfl
    intro j _
    have a := pg.nat_mul j y
    rw [mul_one] at a
    unfold F
    rw [mul_div_cancel₀ _ p.ne',a,mul_assoc]
  simp_rw [eq]
  rw [integral_const_mul,partition hb (show Continuous F by unfold F;fun_prop),
    ←mul_assoc,one_div,inv_mul_cancel₀ p.ne',one_mul]

private noncomputable def weight (b n : ℕ) (V : ℝ → ℝ) (x : ℝ) :=
  exp (∑ i ∈ range n, V ((b:ℝ)^i*x))

private lemma cont {V : ℝ → ℝ} (h : Continuous V) (b n : ℕ) : Continuous (weight b n V) := by
  unfold weight
  fun_prop

private lemma period {V : ℝ → ℝ} (h : Function.Periodic V 1) (b n : ℕ) :
    Function.Periodic (weight b n V) 1 := by
  intro x
  unfold weight
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simpa [mul_add] using h.nat_mul (b^i) ((b:ℝ)^i*x)

private lemma step {V W : ℝ → ℝ} {b : ℕ} (hb : 0 < b)
    (hv : Continuous V) (hw : Continuous W) (pv : Function.Periodic V 1) (n : ℕ) :
    (∫ x in (0:ℝ)..1, weight b (n+1) V x * W x) =
      ∫ y in (0:ℝ)..1, weight b n V y * transfer b V W y := by
  rw [dual hb hv hw (cont hv _ _) (period pv _ _)]
  have eq (x : ℝ) : weight b (n+1) V x = weight b n V (b*x)*exp (V x) := by
    unfold weight
    rw [sum_range_succ',pow_zero,one_mul,←exp_add]
    simp_rw [pow_succ,mul_assoc]
  simp_rw [eq]

private lemma squeeze {V W : ℝ → ℝ} {b : ℕ} {l u : ℝ} (hb : 0 < b)
    (hv : Continuous V) (hw : Continuous W) (pv : Function.Periodic V 1)
    (norm : (∫ y in (0:ℝ)..1, W y) = 1) (pl : 0 ≤ l) (pu : 0 ≤ u)
    (compare : ∀ y ∈ Set.Icc (0:ℝ) 1,
      l*W y ≤ transfer b V W y ∧ transfer b V W y ≤ u*W y) (n : ℕ) :
    l^n ≤ (∫ x in (0:ℝ)..1, weight b n V x*W x) ∧
      (∫ x in (0:ℝ)..1, weight b n V x*W x) ≤ u^n := by
  induction n with
  | zero => simp [weight,norm]
  | succ n ih =>
    have c := cont hv b n
    have k := c.mul hw
    have ct : Continuous (transfer b V W) := by unfold transfer;fun_prop
    have mid := (c.mul ct).intervalIntegrable (0:ℝ) 1 (μ:=MeasureTheory.volume)
    rw [step hb hv hw pv,pow_succ,pow_succ]
    constructor
    · apply (mul_le_mul_of_nonneg_right ih.1 pl).trans
      rw [← integral_mul_const]
      apply integral_mono_on zero_le_one ((k.mul continuous_const).intervalIntegrable _ _) mid
      intro y hy
      simp only [Pi.mul_apply]
      rw [mul_assoc,mul_comm _ l]
      exact mul_le_mul_of_nonneg_left (compare y hy).1 (exp_pos _).le
    · apply le_trans _ (mul_le_mul_of_nonneg_right ih.2 pu)
      rw [← integral_mul_const]
      apply integral_mono_on zero_le_one mid ((k.mul continuous_const).intervalIntegrable _ _)
      intro y hy
      simp only [Pi.mul_apply]
      rw [mul_assoc,mul_comm _ u]
      exact mul_le_mul_of_nonneg_left (compare y hy).2 (exp_pos _).le

end FullBranch

theorem Conjectures.Goldbach.RoughCosineTransferTwoSidedWitness : (by
  classical
  exact
    (∀ (N : ℕ) (w : Fin (N + 1) → ℝ), w 0 = 1 →
      let M : ℝ := 1 + 2 * ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => 0 < k.val), |w k|
      let m : ℝ := 2 - M
      let W : ℝ → ℝ := fun x =>
        1 + 2 * ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => 0 < k.val),
          w k * Real.cos (2 * Real.pi * (k.val : ℝ) * x)
      0 < m → (∫ x in (0 : ℝ)..1, W x) = 1 ∧ ∀ x : ℝ, m ≤ W x ∧ W x ≤ M) ∧
    (∀ (R v : ℝ) (p : ℕ), 0 ≤ R → R ≤ 2 → |v| ≤ R →
      |Real.exp v - ∑ k ∈ Finset.range (p + 1), v ^ k / (Nat.factorial k : ℝ)| ≤
        8 * R ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) ∧
    (∀ (b : ℕ) (V f g : ℝ → ℝ), 2 ≤ b → Continuous V → Continuous f → Continuous g →
      (∀ x, V (x + 1) = V x) → (∀ x, f (x + 1) = f x) → (∀ x, g (x + 1) = g x) →
      let T : (ℝ → ℝ) → (ℝ → ℝ) := fun h y =>
        (1 / (b : ℝ)) * ∑ j ∈ Finset.range b,
          Real.exp (V ((y + (j : ℝ)) / (b : ℝ))) * h ((y + (j : ℝ)) / (b : ℝ))
      (∫ y in (0 : ℝ)..1, g y * T f y) =
        ∫ x in (0 : ℝ)..1, g ((b : ℝ) * x) * Real.exp (V x) * f x) ∧
    (∀ (b : ℕ) (V W : ℝ → ℝ) (m M c r : ℝ),
      2 ≤ b → Continuous V → Continuous W →
      (∀ x, V (x + 1) = V x) → (∀ x, W (x + 1) = W x) →
      0 < m → m ≤ M → (∀ x, m ≤ W x ∧ W x ≤ M) → (∫ x in (0 : ℝ)..1, W x) = 1 →
      0 ≤ r → 0 < c - r →
      let T : (ℝ → ℝ) → (ℝ → ℝ) := fun h y =>
        (1 / (b : ℝ)) * ∑ j ∈ Finset.range b,
          Real.exp (V ((y + (j : ℝ)) / (b : ℝ))) * h ((y + (j : ℝ)) / (b : ℝ))
      (∀ y ∈ Set.Icc (0 : ℝ) 1, |T W y - c * W y| ≤ r * m) →
      ∀ L : ℕ,
        (c - r) ^ L / M ≤ (∫ x in (0 : ℝ)..1, Real.exp (∑ i ∈ Finset.range L, V ((b : ℝ) ^ i * x))) ∧
        (∫ x in (0 : ℝ)..1, Real.exp (∑ i ∈ Finset.range L, V ((b : ℝ) ^ i * x))) ≤ (c + r) ^ L / m)) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro N w _ M m W _
    let I := univ.filter fun k : Fin (N+1) => 0 < k.val
    let f := fun k : Fin (N+1) => fun x => w k*cos (2*π*k.val*x)
    have cf (k) : Continuous (f k) := by unfold f;fun_prop
    have h (k) (hk : k ∈ I) : (∫ x in (0:ℝ)..1, f k x) = 0 := by
      unfold f
      rw [integral_const_mul,FullBranch.trig _ (mem_filter.mp hk).2,mul_zero]
    constructor
    · have c : Continuous (fun x => 2*∑ k ∈ I, f k x) :=
        continuous_const.mul (continuous_finsetSum I fun k _ => cf k)
      change (∫ x in (0:ℝ)..1, 1+2*∑ k ∈ I, f k x) = 1
      rw [integral_add (intervalIntegrable_const) (c.intervalIntegrable _ _),integral_const_mul,
        integral_finsetSum (f:=f) (s:=I) (fun k _ => (cf k).intervalIntegrable _ _),
        sum_eq_zero h]
      simp
    intro x
    have v : |∑ k ∈ I, f k x| ≤ ∑ k ∈ I, |w k| := by
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      apply sum_le_sum
      intro k _
      unfold f
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    change 2-(1+2*∑ k ∈ I, |w k|) ≤ 1+2*∑ k ∈ I, f k x ∧
      1+2*∑ k ∈ I, f k x ≤ 1+2*∑ k ∈ I, |w k|
    constructor <;> linarith [(abs_le.mp v).1,(abs_le.mp v).2]
  · intro R v p rp r2 hv
    have w : exp R ≤ 8 := by
      apply le_trans (Real.exp_le_exp.mpr r2)
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      nlinarith only [Real.exp_one_lt_d9,Real.exp_pos 1]
    exact (FullBranch.tail hv (p+1)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right w (by positivity)) (by positivity))
  · intro b V f g h hv hf hg _ _ pg _
    exact FullBranch.dual (by omega : 0 < b) hv hf hg pg
  intro b V W m M c r hb hv hw pv _ pm mm bounds hnorm pr pl T near L
  have hm := pm.trans_le mm
  have band (y) (hy : y ∈ Set.Icc (0:ℝ) 1) :
      (c-r)*W y ≤ T W y ∧ T W y ≤ (c+r)*W y := by
    obtain ⟨a,d⟩ := abs_le.mp (near y hy)
    constructor <;> linarith only [a,d,mul_le_mul_of_nonneg_left (bounds y).1 pr]
  obtain ⟨lo,hi⟩ := FullBranch.squeeze (b:=b) (l:=c-r) (u:=c+r)
    (by omega) hv hw pv hnorm pl.le (by linarith) band L
  have k := FullBranch.cont hv b L
  constructor
  · rw [div_le_iff₀ hm,←integral_mul_const]
    apply lo.trans
    exact integral_mono_on zero_le_one ((k.mul hw).intervalIntegrable _ _)
      ((k.mul continuous_const).intervalIntegrable _ _)
      fun x _ => mul_le_mul_of_nonneg_left (bounds x).2 (exp_pos _).le
  rw [le_div_iff₀ pm,←integral_mul_const]
  apply le_trans _ hi
  exact integral_mono_on zero_le_one ((k.mul continuous_const).intervalIntegrable _ _)
    ((k.mul hw).intervalIntegrable _ _)
    fun x _ => mul_le_mul_of_nonneg_left (bounds x).1 (exp_pos _).le
