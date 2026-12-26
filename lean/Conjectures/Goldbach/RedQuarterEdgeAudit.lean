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

theorem Conjectures.Goldbach.RedQuarterEdgeAudit : (by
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
  let F (n : ℕ) (f g : ℕ → ℝ) := ∫ t in (0:ℝ)..(1/4:ℝ), J n f g t
  exact ∀ n : ℕ, 6 ≤ n → Even n → ∀ f g : ℕ → ℝ, (∀ x ∈ Finset.Icc 3 (n-3), Even x → f x = 0 ∧ g x = 0) → 4*F n f g = ∑ x ∈ Finset.Icc 3 (n-3), f x * g (n-x)) := by
  intro _ _ _ _ _ wave J _ _ F n hn he f g h
  unfold F J wave
  rw [quarter he hn f g (fun x hx hfx => Nat.not_even_iff_odd.mp fun h' => hfx (h x hx h').1)
    (fun x hx hgx => Nat.not_even_iff_odd.mp fun h' => hgx (h x hx h').2), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
