import Mathlib

open Finset

private lemma pair_integral {n x y : ℕ} (hn : Even n) (u v : ℝ)
    (hx : u ≠ 0 → Odd x) (hy : v ≠ 0 → Odd y) :
    (∫ t in (0:ℝ)..(1/4:ℝ),
      ((u:ℂ)*Complex.exp (2*Real.pi*Complex.I*x*t) *
       ((v:ℂ)*Complex.exp (2*Real.pi*Complex.I*y*t)) *
       Complex.exp (-2*Real.pi*Complex.I*n*t)).re) =
    if x+y=n then u*v/4 else 0 := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  let c := 2*Real.pi*((x:ℝ)+y-n)
  have e (t : ℝ) : 2*Real.pi*Complex.I*x*t + 2*Real.pi*Complex.I*y*t +
      -2*Real.pi*Complex.I*n*t = ((c*t : ℝ):ℂ)*Complex.I := by
    unfold c;push_cast;ring
  have part (a b : ℝ) : ((a:ℂ)*Complex.exp ((b:ℂ)*Complex.I)).re = a*Real.cos b := by
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re]
  simp_rw [mul_mul_mul_comm (u:ℂ) _ (v:ℂ) _,mul_assoc ((u:ℂ)*v),←Complex.exp_add,
    e,←Complex.ofReal_mul,part]
  rw [intervalIntegral.integral_const_mul]
  split
  next h =>
    have z : c=0 := by unfold c;rw [←h,Nat.cast_add,sub_self,mul_zero]
    simp [z]
    ring
  next h =>
    have ne : c ≠ 0 := mul_ne_zero (by positivity)
      (sub_ne_zero.mpr (by exact_mod_cast h))
    have sd : ∃ m : ℤ, c*(1/4)=(m:ℝ)*Real.pi := by
      obtain ⟨i,hi⟩ := hx hu
      obtain ⟨j,hj⟩ := hy hv
      obtain ⟨k,hk⟩ := hn
      refine ⟨(i:ℤ)+j+1-k,?_⟩
      unfold c
      rw [hi,hj,hk]
      push_cast
      ring
    obtain ⟨m,hm⟩ := sd
    rw [intervalIntegral.integral_comp_mul_left Real.cos ne,integral_cos,hm,Real.sin_int_mul_pi]
    simp

private lemma quarter {n : ℕ} (hn : Even n) (hn' : 6 ≤ n) (f g : ℕ → ℝ)
    (hf : ∀ x ∈ Icc 3 (n-3), f x ≠ 0 → Odd x) (hg : ∀ y ∈ Icc 3 (n-3), g y ≠ 0 → Odd y) :
    (∫ t in (0:ℝ)..(1/4:ℝ),
      ((∑ x ∈ Icc 3 (n-3), (f x:ℂ)*Complex.exp (2*Real.pi*Complex.I*x*t)) *
       (∑ y ∈ Icc 3 (n-3), (g y:ℂ)*Complex.exp (2*Real.pi*Complex.I*y*t)) *
       Complex.exp (-2*Real.pi*Complex.I*n*t)).re) =
    ∑ x ∈ Icc 3 (n-3), f x*g (n-x)/4 := by
  simp_rw [sum_mul,mul_sum,sum_mul,Complex.re_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply sum_congr rfl
  intro x hx
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hx' := mem_Icc.mp hx
  rw [sum_eq_single_of_mem (n-x) (mem_Icc.mpr (by omega))]
  · rw [pair_integral hn _ _ (hf _ hx) (hg _ (mem_Icc.mpr (by omega))),ite_eq_left (by omega)]
  · intro y hy ny
    rw [pair_integral hn _ _ (hf _ hx) (hg _ hy),ite_eq_right (by omega)]

theorem Conjectures.Goldbach.RedMovingMargin : (by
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
  let raw (x : ℕ) := err x / l x
  let flat (n : ℕ) := l n ^ 2 * ∫ t in r₀ n..(1/4:ℝ),
    @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n raw raw t)
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let G (n : ℕ) := ∑ x ∈ S n, l x * l (n-x)
  let F (n : ℕ) (f g : ℕ → ℝ) := ∫ t in (0:ℝ)..(1/4:ℝ), J n f g t
  let O (n : ℕ) := ∫ t in (0:ℝ)..r₀ n, J n err err t
  let K (n : ℕ) := F n model model + 2*F n model err + O n + (arc n err err - cutArc n)
  exact ∀ h : ℕ → ℝ, (Ev fun n => 0 < h n ∧ h n - K n ≤ cutArc n) → Ev fun n => 4*h n ≤ G n ∧ (S n).Nonempty) := by
  intro Ev l pr model err wave J r₀ arc major minor cutArc _ _ S G F O K
  intro h hEv
  obtain ⟨N,hN,hE⟩ := hEv
  refine ⟨N,hN,?_⟩
  intro n hn he
  have hJ (f g : ℕ → ℝ) (x y : ℝ) : IntervalIntegrable (J n f g) MeasureTheory.volume x y := by
    apply Continuous.intervalIntegrable
    unfold J wave
    fun_prop
  have hF : F n pr pr = F n model model + 2 * F n model err + F n err err := by
    have e : J n pr pr = fun t => J n model model t + 2 * J n model err t + J n err err t := by
      funext t
      have hw : wave n pr t = wave n model t + wave n err t := by
        unfold wave
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        unfold err
        push_cast
        ring
      unfold J
      rw [hw]
      generalize wave n model t = x
      generalize wave n err t = y
      generalize Complex.exp _ = z
      simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
      ring
    unfold F
    rw [e, intervalIntegral.integral_add ((hJ model model _ _).add
      ((hJ model err _ _).const_mul 2)) (hJ err err _ _),
      intervalIntegral.integral_add (hJ model model _ _) ((hJ model err _ _).const_mul 2),
      intervalIntegral.integral_const_mul]
  have hO : O n + arc n err err = F n err err :=
    intervalIntegral.integral_add_adjacent_intervals (hJ err err _ _) (hJ err err _ _)
  have hp : ∀ x ∈ Icc 3 (n-3), pr x ≠ 0 → Odd x := by
    intro x hx hh
    have h : x.Prime := by by_contra hx'; exact hh (if_neg hx')
    exact h.odd_of_ne_two (by have := (mem_Icc.mp hx).1; omega)
  have hG : 4 * F n pr pr = G n := by
    unfold F J wave G S
    rw [quarter he (by omega) pr pr hp hp, mul_sum, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    unfold pr
    split_ifs <;> first | ring1 | tauto
  have equal : 4*(K n + cutArc n) = G n := by
    unfold K
    linarith only [hG,hO,hF]
  obtain ⟨hpos,hc⟩ := hE n hn he
  have hlow : 4*h n ≤ G n := by linarith only [hc,equal]
  refine ⟨hlow,?_⟩
  by_contra hem
  rw [Finset.not_nonempty_iff_eq_empty] at hem
  have hg : G n = 0 := by unfold G;rw [hem,sum_empty]
  linarith only [hg,hpos,hlow]
