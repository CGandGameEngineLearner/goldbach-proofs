import Mathlib
import Conjectures.Goldbach.AtgWheelPrefixes

open Finset MeasureTheory Filter

private lemma originAppend (f : ℕ → ℂ) (u : ℕ) (hu : 2 ≤ u) :
    ∑ x ∈ Icc 3 (u+1), f x = (∑ x ∈ Icc 3 u, f x) + f (u+1) := by
  rw [show Icc 3 (u+1) = insert (u+1) (Icc 3 u) by ext; simp only [mem_insert, mem_Icc]; omega,
    sum_insert (by simp), add_comm]

private lemma originAbel (f : ℕ → ℝ) (z : ℕ → ℂ) (B D : ℝ) (u : ℕ) (hu : 2 ≤ u)
    (hb : 0 ≤ B) (hd : 0 ≤ D) (hz : ∀ i, ‖z i - z (i+1)‖ ≤ D)
    (hf : ∀ v ≤ u, |∑ i ∈ Icc 3 v, f i| ≤ B) :
    ‖(∑ i ∈ Icc 3 u, (f i:ℂ)*z i) - ((∑ i ∈ Icc 3 u, f i : ℝ):ℂ)*z u‖ ≤ u*B*D := by
  induction u, hu using Nat.le_induction with
  | base => simp [show Icc 3 (2:ℕ) = ∅ by decide]; positivity
  | succ u hu ih =>
    specialize ih (fun v hv => hf v (by omega))
    have e : ((∑ i ∈ Icc 3 (u+1), f i : ℝ):ℂ) = ((∑ i ∈ Icc 3 u, f i : ℝ):ℂ) + f (u+1) := by
      simp only [Complex.ofReal_sum]; exact originAppend _ _ hu
    rw [e, originAppend _ u hu, (show ∀ a b c d e : ℂ, a + b*c - (d+b)*c = (a-d*e)+d*(e-c) by intros; ring) _ _ _ _ (z u)]
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Nat.cast_add, Nat.cast_one]
    exact (add_le_add ih (mul_le_mul (hf u (by omega)) (hz u) (norm_nonneg _) hb)).trans_eq (by ring)

theorem Conjectures.Goldbach.AtgOriginResidualSaving : (by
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
  exact ∀ ε : ℝ, 0 < ε → Ev fun n => |(∫ t in (0:ℝ)..r₀ n, J n err err t)| ≤ ε*n) := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨N,hN,H⟩ := Conjectures.Goldbach.AtgWheelPrefixes
  let K : ℝ := max 90 (15/ε)
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop K))
  refine ⟨max N M, by omega, ?_⟩
  intro n hn he
  specialize H n (by omega) he
  let f (x : ℕ) : ℝ := (if x.Prime then Real.log x else 0) - (if Nat.Coprime x 30 then 15/4 else 0)
  let A : ℝ := (n:ℝ)/(Real.log n)^4
  have hA : 0 ≤ A := by unfold A; positivity
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have pre (u : ℕ) (hu : u ≤ n) : |∑ x ∈ Icc 3 u, f x| ≤ 30*A := by
    have maps : ∀ x ∈ Icc 3 u, x % 30 ∈ range 30 := fun x _ => mem_range.mpr (by omega)
    rw [← sum_fiberwise_of_maps_to maps f]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _b ∈ range 30, A := sum_le_sum fun b hb => H u hu b hb
      _ = _ := by simp [nsmul_eq_mul]
  let z (t : ℝ) (x : ℕ) := Complex.exp (2*Real.pi*Complex.I*x*t)
  let S := Icc 3 (n-3)
  let W (t : ℝ) := ∑ x ∈ S, (f x:ℂ)*z t x
  let p (t : ℝ) := Complex.exp (-2*Real.pi*Complex.I*n*t)
  let F (t : ℝ) := (W t * W t * p t).re
  let r : ℝ := 1/(6*(n:ℝ))
  have hr : 0 ≤ r := by unfold r; positivity
  have nz (t x) : ‖z t x‖ = 1 := by simp [z, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have waveBound (t : ℝ) (ht : t ∈ Set.Ioc 0 r) : ‖W t‖ ≤ 90*A := by
    have hd (i : ℕ) : ‖z t i - z t (i+1)‖ ≤ 2/(n:ℝ) := by
      have e : z t (i+1) = Complex.exp (Complex.I*((2*Real.pi*t:ℝ):ℂ))*z t i := by
        unfold z; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [norm_sub_rev,e, ← sub_one_mul,norm_mul,nz,mul_one]
      apply (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*t)).trans
      have tp := ht.1
      simp only [Real.norm_eq_abs, abs_of_pos (show 0 < 2*Real.pi*t by positivity)]
      apply (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2*Real.pi)).trans
      unfold r; field_simp; linarith [Real.pi_lt_four]
    have h := originAbel f (z t) (30*A) (2/n) (n-3) (by omega) (by positivity) (by positivity) hd
      (fun v hv => pre v (by omega))
    let c := ((∑ i ∈ S, f i : ℝ):ℂ)*z t (n-3)
    have hc : ‖c‖ ≤ 30*A := by
      unfold c; rw [norm_mul,nz,mul_one,Complex.norm_real,Real.norm_eq_abs]; exact pre _ (by omega)
    have hsub : (↑(n-3:ℕ):ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
    calc
      _ ≤ ‖W t - c‖ + ‖c‖ := norm_le_norm_sub_add _ _
      _ ≤ (↑(n-3:ℕ):ℝ)*(30*A)*(2/n)+30*A := add_le_add h hc
      _ ≤ (n:ℝ)*(30*A)*(2/n)+30*A := by gcongr
      _ = _ := by field_simp; ring
  have hl : K ≤ Real.log n := hM n (by omega)
  have h90 : (90:ℝ) ≤ Real.log n := (le_max_left _ _).trans hl
  have h15 : 15/ε ≤ Real.log n := (le_max_right _ _).trans hl
  have h1 : 1 ≤ Real.log n := by linarith
  have hpow : Real.log n ≤ Real.log n ^ 4 := by
    exact le_self_pow₀ h1 (by decide)
  have dpos : 0 < Real.log n ^ 4 := by positivity
  have b₁ : 90*A ≤ (n:ℝ) := by
    unfold A
    rw [← mul_div_assoc, div_le_iff₀ dpos]
    calc
      90*(n:ℝ) ≤ Real.log n ^ 4 * n := mul_le_mul_of_nonneg_right (h90.trans hpow) np.le
      _ = _ := by ring
  have b₂ : 90*A ≤ 6*ε*(n:ℝ) := by
    have h : 15 ≤ Real.log n ^ 4 * ε := (div_le_iff₀ hε).mp (h15.trans hpow)
    have h' : 90 ≤ 6*ε*Real.log n ^ 4 := by linarith only [h]
    unfold A
    rw [← mul_div_assoc, div_le_iff₀ dpos]
    calc
      90*(n:ℝ) ≤ (6*ε*Real.log n ^ 4)*n := mul_le_mul_of_nonneg_right h' np.le
      _ = _ := by ring
  have small (t : ℝ) (ht : t ∈ Set.Ioc 0 r) : ‖F t‖ ≤ (n:ℝ)*(6*ε*n) := by
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,norm_mul,show ‖p t‖ = 1 by simp [p,Complex.norm_exp,Complex.mul_re,Complex.mul_im],mul_one]
    exact mul_le_mul ((waveBound t ht).trans b₁) ((waveBound t ht).trans b₂) (norm_nonneg _) np.le
  change |∫ t in (0:ℝ)..r, F t| ≤ _
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ _t in (0:ℝ)..r, (n:ℝ)*(6*ε*n) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hr ?_ (continuous_const.intervalIntegrable _ _)
      filter_upwards with t ht using small t ht
    _ = _ := by
      rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
      unfold r
      field_simp
      <;> ring
