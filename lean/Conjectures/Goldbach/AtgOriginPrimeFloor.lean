import Mathlib

open Finset Filter Topology

private lemma primeMass : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  exact Ev fun n => (99/100:ℝ)*n ≤ ∑ x ∈ Finset.Icc 3 (n-3), pr x) := by
  intro Ev l pr
  obtain ⟨N,hN⟩ := (Filter.eventually_atTop.1
    ((Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (lt_mem_nhds (by norm_num : (199:ℝ)/200 < 1))))
  refine ⟨max 40003 (N+3),le_max_left _ _,fun n hn _ => ?_⟩
  have h := hN (n-3) (by omega)
  change (199:ℝ)/200 < Chebyshev.theta (↑(n-3:ℕ)) / ↑(n-3:ℕ) at h
  rw [lt_div_iff₀ (by exact_mod_cast (show 0 < n-3 by omega)),Chebyshev.theta_eq_sum_primesLE,
    Nat.floor_natCast,Nat.cast_sub (by omega : 3 ≤ n)] at h
  have e : (n-3).primesLE = insert 2 ((Icc 3 (n-3)).filter Nat.Prime) := by
    ext p
    simp only [Nat.mem_primesLE,mem_insert,mem_filter,mem_Icc]
    have l : p.Prime → 2 ≤ p := Nat.Prime.two_le
    by_cases a : p = 2
    · subst p;exact iff_of_true ⟨by omega,Nat.prime_two⟩ (Or.inl rfl)
    constructor
    · rintro ⟨lt,hp⟩;exact Or.inr ⟨⟨by have := l hp;omega,lt⟩,hp⟩
    · rintro (rfl|⟨⟨_,hp⟩,prime⟩)
      · contradiction
      exact ⟨hp,prime⟩
  rw [e,sum_insert (by simp)] at h
  simp only [pr,l, ←sum_filter]
  push_cast at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),show 40003 ≤ (n:ℝ) by exact_mod_cast (show 40003 ≤ n by omega)]

private lemma lowerWave {n : ℕ} (hn : 3 ≤ n) (f : ℕ → ℝ)
    (hf : ∀ i ∈ Icc 3 (n-3), 0 ≤ f i) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (1/(6*(n:ℝ)))) :
    (∑ i ∈ Icc 3 (n-3), f i)^2 / 2 ≤
    ((∑ i ∈ Icc 3 (n-3), (f i:ℂ)*Complex.exp (2*Real.pi*Complex.I*i*t)) *
    (∑ i ∈ Icc 3 (n-3), (f i:ℂ)*Complex.exp (2*Real.pi*Complex.I*i*t)) *
    Complex.exp (-2*Real.pi*Complex.I*n*t)).re := by
  simp only [sq,sum_mul,mul_sum,Complex.re_sum,Finset.sum_div]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  let a := 2 * Real.pi * ((i:ℝ)+j-n)*t
  have co : 1/2 ≤ Real.cos a := by
    have b : |(i:ℝ)+j-n| ≤ (n:ℝ) := by
      rw [abs_le]
      obtain ⟨_,v⟩ := mem_Icc.mp hi
      obtain ⟨_,w⟩ := mem_Icc.mp hj
      have v' : (i:ℝ) ≤ n := by exact_mod_cast (show i ≤ n by omega)
      have w' : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
    have lim : |a| ≤ Real.pi / 3 := by
      unfold a
      rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_pos (show 0 < 2*Real.pi by positivity)]
      have e := (le_div_iff₀ (by positivity : (0:ℝ) < 6*n)).mp ht.2
      calc
        _ ≤ 2*Real.pi*n*t := by have := ht.1;gcongr
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left e Real.pi_pos.le]
    rw [← Real.cos_abs,← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) lim
  have e : 2*Real.pi*Complex.I*i*t + 2*Real.pi*Complex.I*j*t + -2*Real.pi*Complex.I*n*t =
      (a:ℂ)*Complex.I := by unfold a;push_cast;ring
  rw [mul_mul_mul_comm, mul_assoc, ← Complex.exp_add,← Complex.exp_add,add_comm (2*Real.pi*Complex.I*j*t) (2*Real.pi*Complex.I*i*t),e,
    ←Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.exp_ofReal_mul_I_re]
  exact (by rw [div_eq_mul_one_div];exact mul_le_mul_of_nonneg_left co (mul_nonneg (hf _ hj) (hf _ hi)))

theorem Conjectures.Goldbach.AtgOriginPrimeFloor : (by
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
  exact Ev fun n => (81/1000:ℝ)*n ≤ (∫ t in (0:ℝ)..r₀ n, J n pr pr t)) := by
  intro Ev l pr model err wave J radius arc
  obtain ⟨N,hN,b⟩ := primeMass
  refine ⟨N,hN,fun n hn he => ?_⟩
  have hn3 : 3 ≤ n := by omega
  have h : (99/100:ℝ)*n ≤ ∑ i ∈ Icc 3 (n-3), pr i := b _ hn he
  have hp : ∀ i ∈ Icc 3 (n-3), 0 ≤ pr i := by
    intro i hi
    unfold pr l
    split
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ i from by rw [mem_Icc] at hi;omega))
    exact le_rfl
  have c : Continuous (J n pr pr) := by unfold J wave;fun_prop
  have nn : (0:ℝ)<n := by positivity
  calc
    _ ≤ ∫ _t in (0:ℝ)..radius n, (∑ i ∈ Icc 3 (n-3), pr i)^2/2 := by
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      unfold radius
      field_simp
      nlinarith [sq_le_sq₀ (by positivity) (show 0 ≤ ∑ i ∈ Icc 3 (n-3),pr i from sum_nonneg hp) |>.mpr h]
    _ ≤ _ := intervalIntegral.integral_mono_on (by unfold radius;positivity)
      intervalIntegrable_const (c.intervalIntegrable _ _) (lowerWave hn3 pr hp)
