import Mathlib

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace GammaCert

/-- The `j`-th term `1/j - log (1 + 1/j)` of the rapidly convergent series for `γ`. -/
noncomputable def u (j : ℕ) : ℝ := ((j : ℝ))⁻¹ - Real.log (1 + ((j : ℝ))⁻¹)

lemma cont_log_one_add :
    ContinuousOn (fun x : ℝ => Real.log (1 + x)) (Set.Ici (0:ℝ)) := by
  refine ContinuousOn.log ((continuous_const.add continuous_id).continuousOn) ?_
  intro x hx
  have hx0 : (0:ℝ) ≤ x := hx
  positivity

lemma diff_log_one_add (s : Set ℝ) (hs : s ⊆ Set.Ici (0:ℝ)) :
    DifferentiableOn ℝ (fun x : ℝ => Real.log (1 + x)) s := by
  refine DifferentiableOn.log (f := fun x : ℝ => 1 + x) ?_ ?_
  · exact (differentiable_id.const_add 1).differentiableOn
  · intro x hx
    have hx0 : (0:ℝ) ≤ x := hs hx
    positivity

lemma deriv_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
  have h : (1:ℝ) + x ≠ 0 := by linarith
  have hh := (Real.hasDerivAt_log h).comp x ((hasDerivAt_id x).const_add 1)
  simpa [one_div, Function.comp_def] using hh

lemma hasDerivAt_quad {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => y ^ 2 / 2 - y + Real.log (1 + y)) (x ^ 2 / (1 + x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (x) x := by
    have h := (hasDerivAt_pow 2 x).div_const 2
    convert h using 1
    push_cast
    ring
  have h2 : HasDerivAt (fun y : ℝ => y) (1:ℝ) x := hasDerivAt_id x
  have h3 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
    deriv_log_one_add hx
  have hlt : (1:ℝ) + x ≠ 0 := by linarith
  have h4 : HasDerivAt (fun y : ℝ => y ^ 2 / 2 - y + Real.log (1 + y))
      (x - 1 + 1 / (1 + x)) x := (h1.sub h2).add h3
  rw [show x - 1 + 1 / (1 + x) = x ^ 2 / (1 + x) by field_simp; ring] at h4
  exact h4

lemma hasDerivAt_cubic {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => y ^ 2 / 2 - y ^ 3 / 3 - y + Real.log (1 + y))
      (-(x ^ 3 / (1 + x))) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (x) x := by
    have h := (hasDerivAt_pow 2 x).div_const 2
    convert h using 1
    push_cast
    ring
  have h2 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
    have h := (hasDerivAt_pow 3 x).div_const 3
    convert h using 1
    push_cast
    ring
  have h3 : HasDerivAt (fun y : ℝ => y) (1:ℝ) x := hasDerivAt_id x
  have h4 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
    deriv_log_one_add hx
  have hlt : (1:ℝ) + x ≠ 0 := by linarith
  have h5 : HasDerivAt (fun y : ℝ => y ^ 2 / 2 - y ^ 3 / 3 - y + Real.log (1 + y))
      (x - x ^ 2 - 1 + 1 / (1 + x)) x := ((h1.sub h2).sub h3).add h4
  rw [show x - x ^ 2 - 1 + 1 / (1 + x) = -(x ^ 3 / (1 + x)) by field_simp; ring] at h5
  exact h5

/-- `t ↦ t^2 / 2 - t + log (1+t)` is nonnegative for `t ≥ 0`. -/
lemma half_sq_sub_le_log {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t ^ 2 / 2 - t + Real.log (1 + t) := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ 2 / 2 - x + Real.log (1 + x)) (Set.Ici (0:ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (((continuous_id.pow 2).div_const 2).sub continuous_id).continuousOn.add cont_log_one_add
    · exact (DifferentiableOn.sub ((differentiable_id.pow 2).div_const 2).differentiableOn
        differentiableOn_id).add (diff_log_one_add _ (fun x hx => interior_subset hx))
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : (0:ℝ) < x := hx
      rw [(hasDerivAt_quad (le_of_lt hx0)).deriv]
      positivity
  have h : 0 ≤ t ^ 2 / 2 - t + Real.log (1 + t) := by
    simpa using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  exact h

lemma le_log_sub {t : ℝ} (ht : 0 ≤ t) : t - Real.log (1 + t) ≤ t ^ 2 / 2 := by
  have := half_sq_sub_le_log ht
  linarith

/-- `t ↦ t^2/2 - t^3/3 - t + log (1+t)` is nonpositive for `t ≥ 0`. -/
lemma le_log_sub2 {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 2 - t ^ 3 / 3 ≤ t - Real.log (1 + t) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ 2 / 2 - x ^ 3 / 3 - x + Real.log (1 + x))
      (Set.Ici (0:ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (((((continuous_id.pow 2).div_const 2).sub
        ((continuous_id.pow 3).div_const 3)).sub continuous_id).continuousOn).add cont_log_one_add
    · exact (DifferentiableOn.sub (DifferentiableOn.sub
        ((differentiable_id.pow 2).div_const 2).differentiableOn
        ((differentiable_id.pow 3).div_const 3).differentiableOn)
        differentiableOn_id).add (diff_log_one_add _ (fun x hx => interior_subset hx))
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : (0:ℝ) < x := hx
      rw [(hasDerivAt_cubic (le_of_lt hx0)).deriv]
      have hpos : 0 ≤ x ^ 3 / (1 + x) := by positivity
      linarith
  have h : t ^ 2 / 2 - t ^ 3 / 3 - t + Real.log (1 + t) ≤ 0 := by
    simpa using hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  linarith

lemma u_le (j : ℕ) (hj : 1 ≤ j) : u j ≤ ((j : ℝ))⁻¹ ^ 2 / 2 := by
  have ht : (0:ℝ) ≤ ((j:ℝ))⁻¹ := by
    have : (0:ℝ) < (j:ℝ) := by exact_mod_cast hj
    positivity
  have h := le_log_sub ht
  simpa only [u] using h

lemma u_ge (j : ℕ) (hj : 1 ≤ j) :
    ((j : ℝ))⁻¹ ^ 2 / 2 - ((j : ℝ))⁻¹ ^ 3 / 3 ≤ u j := by
  have ht : (0:ℝ) ≤ ((j:ℝ))⁻¹ := by
    have : (0:ℝ) < (j:ℝ) := by exact_mod_cast hj
    positivity
  have h := le_log_sub2 ht
  simpa only [u] using h

lemma u_nonneg (j : ℕ) (hj : 1 ≤ j) : 0 ≤ u j := by
  have hj0 : (0:ℝ) < (j:ℝ) := by exact_mod_cast hj
  have hpos : (0:ℝ) < 1 + ((j:ℝ))⁻¹ := by positivity
  have h := Real.log_le_sub_one_of_pos hpos
  simp only [u]
  linarith

/-! ## Partial sums and the `HasSum` statement -/

lemma harmonic_cast (N : ℕ) : (harmonic N : ℝ) = ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ)⁻¹ := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, harmonic_succ, Rat.cast_add, ih]
    push_cast
    ring

lemma sum_log_shift (N : ℕ) :
    ∑ n ∈ Finset.range N, Real.log (1 + ((n + 1 : ℕ) : ℝ)⁻¹) = Real.log ((N : ℝ) + 1) := by
  set f : ℕ → ℝ := fun i => Real.log (1 + (i:ℝ)) with hf
  have hstep : ∀ n : ℕ, Real.log (1 + ((n + 1 : ℕ) : ℝ)⁻¹) = f (n+1) - f n := by
    intro n
    have h1 : (1:ℝ) + (n:ℝ) ≠ 0 := by positivity
    have h2 : (1:ℝ) + ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    show Real.log (1 + ((n + 1 : ℕ) : ℝ)⁻¹)
      = Real.log (1 + ((n+1:ℕ):ℝ)) - Real.log (1 + (n:ℝ))
    have hn : ((n+1:ℕ):ℝ) = (n:ℝ) + 1 := by push_cast; ring
    have key : (1:ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹ = (1 + ((n+1:ℕ):ℝ)) / (1 + (n:ℝ)) := by
      rw [hn]; field_simp; ring
    rw [key, Real.log_div h2 h1]
  calc ∑ n ∈ Finset.range N, Real.log (1 + ((n + 1 : ℕ) : ℝ)⁻¹)
      = ∑ n ∈ Finset.range N, (f (n+1) - f n) := Finset.sum_congr rfl (fun n _ => hstep n)
    _ = f N - f 0 := Finset.sum_range_sub f N
    _ = Real.log ((N:ℝ) + 1) := by
        simp only [hf, Nat.cast_zero, add_zero, Real.log_one, sub_zero]
        congr 1
        ring

lemma partial_sum_eq (N : ℕ) :
    ∑ n ∈ Finset.range N, u (n + 1) = (harmonic N : ℝ) - Real.log ((N : ℝ) + 1) := by
  simp only [u, Finset.sum_sub_distrib]
  rw [harmonic_cast, sum_log_shift]

lemma hasSum_u : HasSum (fun n : ℕ => u (n + 1)) Real.eulerMascheroniConstant := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => u_nonneg (n+1) (by omega)) _).mpr ?_
  simpa only [partial_sum_eq] using Real.tendsto_harmonic_sub_log_add_one

/-! ## Truncation point, tail sums, and the zeta(2) identity -/

/-- Truncation point: `K + 1 = 8192 = 2 ^ 13`. -/
def K : ℕ := 8191

lemma K_pos : 0 < K := by decide
lemma K_succ : K + 1 = 8192 := rfl
lemma K_cast_pos : (0:ℝ) < (K:ℝ) := by exact_mod_cast K_pos
lemma K_cast_ne : (K:ℝ) ≠ 0 := ne_of_gt K_cast_pos

/-- The tail sum `∑_{j > K} j^{-m}`. -/
noncomputable def T (m : ℕ) : ℝ := ∑' n : ℕ, ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ m

/-- The truncated sum `∑_{k=1}^{K} k^{-2}`. -/
noncomputable def H2 : ℝ := ∑ n ∈ Finset.range K, ((n + 1 : ℕ) : ℝ)⁻¹ ^ 2

lemma inv_pow_eq_rpow_neg (m : ℕ) (n : ℕ) :
    ((n : ℝ))⁻¹ ^ m = ((n : ℝ)) ^ (-(m:ℝ)) := by
  rw [inv_pow]
  have h1 : ((n : ℝ)) ^ (-(m:ℝ)) = ((n : ℝ) ^ (-(m:ℤ))) := Real.rpow_neg_natCast (n:ℝ) m
  rw [h1]
  simp

lemma T_summable {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun n : ℕ => ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ m) := by
  have h1 : Summable (fun n : ℕ => (1:ℝ) / (n:ℝ) ^ m) :=
    Real.summable_one_div_nat_pow.mpr (by exact_mod_cast hm)
  have h2 : Summable (fun n : ℕ => ((n:ℝ))⁻¹ ^ m) :=
    h1.congr (fun n => by rw [inv_pow, one_div])
  have h3 : Summable (fun n : ℕ => ((n + (K + 1) : ℕ) : ℝ)⁻¹ ^ m) :=
    (summable_nat_add_iff (K + 1)).mpr h2
  refine h3.congr (fun n => ?_)
  simp only [Nat.add_assoc]

lemma one_div_sq_eq (n : ℕ) : (1:ℝ) / (n:ℝ)^2 = ((n:ℝ))⁻¹ ^ 2 := by
  rw [one_div, inv_pow]

/-- `T 2 = ζ(2) - H2 = π²/6 - H2`. -/
lemma T2_eq : T 2 = Real.pi ^ 2 / 6 - H2 := by
  have hzeta : ∑' n : ℕ, ((n:ℝ))⁻¹ ^ 2 = Real.pi ^ 2 / 6 := by
    rw [← hasSum_zeta_two.tsum_eq]
    exact tsum_congr (fun n => (one_div_sq_eq n).symm)
  have hsum : Summable (fun n : ℕ => ((n:ℝ))⁻¹ ^ 2) :=
    hasSum_zeta_two.summable.congr (fun n => one_div_sq_eq n)
  have hsp := hsum.sum_add_tsum_nat_add (K + 1)
  have hrange : ∑ i ∈ Finset.range (K + 1), ((i:ℝ))⁻¹ ^ 2 = H2 := by
    rw [Finset.sum_range_succ']
    simp [H2]
  have htail : T 2 = ∑' i : ℕ, ((i + (K + 1) : ℕ) : ℝ)⁻¹ ^ 2 := by
    simp only [T]
    exact tsum_congr (fun n => by simp only [Nat.add_assoc])
  rw [htail, ← hzeta]
  linarith

/-- The tail of `∑ k^{-3}` is at most `1/(2K²)`. -/
lemma T3_le : T 3 ≤ 1 / (2 * (K:ℝ)^2) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(3:ℝ))) (Set.Ici (K:ℝ)) := by
    intro x hx y hy hxy
    have hx0 : (0:ℝ) < x := lt_of_lt_of_le K_cast_pos hx
    exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by norm_num)
  have hinteg : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-(3:ℝ))) (Set.Ioi (K:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (a := -(3:ℝ)) (by norm_num) K_cast_pos
  have hnonneg : ∀ t ∈ Set.Ioi (K:ℝ), 0 ≤ t ^ (-(3:ℝ)) := by
    intro t ht
    have ht0 : (0:ℝ) < t := lt_trans K_cast_pos ht
    positivity
  have h := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-(3:ℝ)))
    K hanti hinteg hnonneg
  have hval : ∫ x in Set.Ioi (K:ℝ), x ^ (-(3:ℝ)) = 1/(2*(K:ℝ)^2) := by
    rw [integral_Ioi_rpow_of_lt (a := -(3:ℝ)) (by norm_num) K_cast_pos]
    have h2 : (K:ℝ) ^ (-(2:ℝ)) = ((K:ℝ)^2)⁻¹ :=
      (inv_pow_eq_rpow_neg 2 K).symm.trans (inv_pow (K:ℝ) 2)
    rw [show -(3:ℝ) + 1 = -(2:ℝ) by norm_num, h2]
    field_simp
  rw [hval] at h
  refine le_trans (le_of_eq ?_) h
  simp only [T]
  exact tsum_congr (fun n => inv_pow_eq_rpow_neg 3 (n + K + 1))

/-! ## Fixed-point evaluation of `harmonic K` and `H2` -/

/-- Scaling factor for fixed point arithmetic. -/
def D : ℕ := 10 ^ 20

/-- `∑_{i=1}^{n} ⌊D / i⌋`, computed by structural recursion (so that `decide` can evaluate it). -/
def sA1 : ℕ → ℕ
  | 0 => 0
  | (n + 1) => sA1 n + D / (n + 1)

/-- `∑_{i=1}^{n} ⌊D / i²⌋`. -/
def sA2 : ℕ → ℕ
  | 0 => 0
  | (n + 1) => sA2 n + D / (n + 1) ^ 2

lemma sA1_succ (n : ℕ) : sA1 (n + 1) = sA1 n + D / (n + 1) := rfl
lemma sA2_succ (n : ℕ) : sA2 (n + 1) = sA2 n + D / (n + 1) ^ 2 := rfl

lemma sA1_eq (n : ℕ) : sA1 n = ∑ i ∈ Finset.range n, D / (i + 1) := by
  induction n with
  | zero => simp [sA1]
  | succ k ih => rw [sA1_succ, ih, Finset.sum_range_succ]

lemma sA2_eq (n : ℕ) : sA2 n = ∑ i ∈ Finset.range n, D / (i + 1) ^ 2 := by
  induction n with
  | zero => simp [sA2]
  | succ k ih => rw [sA2_succ, ih, Finset.sum_range_succ]

/-- `D * harmonic K` truncated downwards, as a natural number. -/
def A1 : ℕ := sA1 K

/-- `D * H2` truncated downwards, as a natural number. -/
def A2 : ℕ := sA2 K

lemma A1_eq : A1 = ∑ n ∈ Finset.range K, D / (n + 1) := sA1_eq K
lemma A2_eq : A2 = ∑ n ∈ Finset.range K, D / (n + 1) ^ 2 := sA2_eq K

set_option maxRecDepth 100000 in
lemma A1_val : A1 = 958806797578280841239 := by decide

set_option maxRecDepth 100000 in
lemma A2_val : A2 = 164481198908484263447 := by decide

lemma D_pos : (0:ℝ) < (D:ℝ) := by norm_num [D]

lemma digit_lt (k : ℕ) (hk : 0 < k) : D < (D / k + 1) * k := by
  have hlt : k * (D / k) + D % k < k * (D / k) + k :=
    Nat.add_lt_add_left (Nat.mod_lt D hk) _
  rw [Nat.div_add_mod D k] at hlt
  calc D < k * (D / k) + k := hlt
    _ = (D / k + 1) * k := by ring

lemma harmonic_bounds :
    (A1 : ℝ) / D ≤ (harmonic K : ℝ) ∧ (harmonic K : ℝ) ≤ ((A1 : ℝ) + K) / D := by
  have hA1 : (A1 : ℝ) = ∑ n ∈ Finset.range K, ((D / (n + 1) : ℕ) : ℝ) := by
    rw [A1_eq]
    push_cast
    rfl
  have hKc : ((K : ℕ) : ℝ) = ∑ n ∈ Finset.range K, (1:ℝ) := by simp
  rw [harmonic_cast]
  constructor
  · rw [hA1, Finset.sum_div]
    refine Finset.sum_le_sum (fun n _ => ?_)
    rw [div_le_iff₀ D_pos]
    refine le_trans (Nat.cast_div_le (α := ℝ) (m := D) (n := n + 1)) (le_of_eq ?_)
    field_simp
  · rw [hA1, hKc, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum (fun n _ => ?_)
    have hk : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    have hnat : D < (D / (n + 1) + 1) * (n + 1) := digit_lt (n+1) (by omega)
    have key : (D:ℝ) ≤ (((D / (n+1) : ℕ) : ℝ) + 1) * ((n+1:ℕ):ℝ) := by
      exact_mod_cast hnat.le
    rw [show ((n+1:ℕ):ℝ)⁻¹ = (1:ℝ) / ((n+1:ℕ):ℝ) by rw [one_div],
      div_le_div_iff₀ hk D_pos]
    simpa using key

lemma H2_bounds : (A2 : ℝ) / D ≤ H2 ∧ H2 ≤ ((A2 : ℝ) + K) / D := by
  have hA2 : (A2 : ℝ) = ∑ n ∈ Finset.range K, ((D / (n + 1) ^ 2 : ℕ) : ℝ) := by
    rw [A2_eq]
    push_cast
    rfl
  have hKc : ((K : ℕ) : ℝ) = ∑ n ∈ Finset.range K, (1:ℝ) := by simp
  rw [H2]
  constructor
  · rw [hA2, Finset.sum_div]
    refine Finset.sum_le_sum (fun n _ => ?_)
    have hk : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    rw [show (((n+1:ℕ)):ℝ)⁻¹ ^ 2 = (1:ℝ) / ((n+1:ℕ):ℝ)^2 by rw [inv_pow, one_div],
      div_le_iff₀ D_pos]
    refine le_trans (Nat.cast_div_le (α := ℝ) (m := D) (n := (n + 1) ^ 2)) (le_of_eq ?_)
    push_cast
    ring
  · rw [hA2, hKc, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum (fun n _ => ?_)
    have hk : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    have hnat : D < (D / (n + 1) ^ 2 + 1) * ((n + 1) ^ 2) :=
      digit_lt ((n+1)^2) (by positivity)
    have hcast : (((n+1)^2 : ℕ) : ℝ) = ((n+1:ℕ):ℝ)^2 := by push_cast; ring
    have key : (D:ℝ) ≤ (((D / (n+1)^2 : ℕ) : ℝ) + 1) * (((n+1:ℕ)):ℝ)^2 := by
      rw [← hcast]
      exact_mod_cast hnat.le
    rw [show (((n+1:ℕ)):ℝ)⁻¹ ^ 2 = (1:ℝ) / (((n+1:ℕ)):ℝ)^2 by rw [inv_pow, one_div],
      div_le_div_iff₀ (by positivity : (0:ℝ) < (((n+1:ℕ)):ℝ)^2) D_pos]
    simpa using key

/-! ## Bounds for `γ` from the truncated series -/

lemma gamma_split :
    Real.eulerMascheroniConstant
      = ((harmonic K : ℝ) - Real.log ((K:ℝ) + 1)) + ∑' n : ℕ, u (n + K + 1) := by
  have hsum : Summable (fun n : ℕ => u (n + 1)) := hasSum_u.summable
  have hsplit := (Summable.sum_add_tsum_nat_add K hsum).symm
  rw [← hasSum_u.tsum_eq, hsplit, partial_sum_eq]

lemma u_tail_summable : Summable (fun n : ℕ => u (n + K + 1)) :=
  (summable_nat_add_iff K).mpr hasSum_u.summable

lemma tail_upper : ∑' n : ℕ, u (n + K + 1) ≤ (1/2) * T 2 := by
  have hcmp : ∀ n : ℕ, u (n + K + 1) ≤ (1/2) * ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
    intro n
    have h := u_le (n + K + 1) (by omega)
    have e : ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ 2 / 2 = (1/2) * ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
      ring
    linarith [h, e]
  have hs2 : Summable (fun n : ℕ => (1/2) * ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ 2) :=
    (T_summable (m := 2) le_rfl).mul_left (1/2)
  have h := Summable.tsum_le_tsum hcmp u_tail_summable hs2
  rw [tsum_mul_left] at h
  simpa only [T] using h

lemma tail_lower : (1/2) * T 2 - (1/3) * T 3 ≤ ∑' n : ℕ, u (n + K + 1) := by
  have hcmp : ∀ n : ℕ, ((1/2) * ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ 2
      - (1/3) * ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ 3) ≤ u (n + K + 1) := by
    intro n
    have h := u_ge (n + K + 1) (by omega)
    have e1 : ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ 2 / 2 = (1/2) * ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
      ring
    have e2 : ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ 3 / 3 = (1/3) * ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ 3 := by
      ring
    linarith [h, e1, e2]
  have hs2 : Summable (fun n : ℕ => (1/2) * ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ 2) :=
    (T_summable (m := 2) le_rfl).mul_left (1/2)
  have hs3 : Summable (fun n : ℕ => (1/3) * ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ 3) :=
    (T_summable (m := 3) (by norm_num)).mul_left (1/3)
  have hsC : Summable (fun n : ℕ => (1/2) * ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ 2
      - (1/3) * ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ 3) := hs2.sub hs3
  have h := Summable.tsum_le_tsum hcmp hsC u_tail_summable
  have hval : ∑' n : ℕ, ((1/2) * ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ 2
      - (1/3) * ((n + K + 1 : ℕ) : ℝ)⁻¹ ^ 3) = (1/2) * T 2 - (1/3) * T 3 := by
    have hsub := hs2.hasSum.sub hs3.hasSum
    rw [hsub.tsum_eq]
    simp only [T, tsum_mul_left]
  rwa [hval] at h

lemma gamma_upper :
    Real.eulerMascheroniConstant
      ≤ ((harmonic K : ℝ) - Real.log ((K:ℝ) + 1)) + (1/2) * (Real.pi ^ 2 / 6 - H2) := by
  rw [gamma_split]
  have h := tail_upper
  rw [T2_eq] at h
  linarith

lemma gamma_lower :
    ((harmonic K : ℝ) - Real.log ((K:ℝ) + 1)) + (1/2) * (Real.pi ^ 2 / 6 - H2)
      - 1/(6*(K:ℝ)^2) ≤ Real.eulerMascheroniConstant := by
  rw [gamma_split]
  have h1 := tail_lower
  have h2 := T3_le
  rw [T2_eq] at h1
  have h4 : (1/3) * (1/(2*(K:ℝ)^2)) = 1/(6*(K:ℝ)^2) := by
    have hK : (K:ℝ) ≠ 0 := K_cast_ne
    field_simp
    ring
  have h3 : (1/3) * T 3 ≤ 1/(6*(K:ℝ)^2) :=
    calc (1/3) * T 3 ≤ (1/3) * (1/(2*(K:ℝ)^2)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 1/3)
      _ = 1/(6*(K:ℝ)^2) := h4
  linarith

/-! ## The final numerical enclosure -/

lemma A1_cast : (A1 : ℝ) = 958806797578280841239 := by
  rw [A1_val]; norm_num

lemma A2_cast : (A2 : ℝ) = 164481198908484263447 := by
  rw [A2_val]; norm_num

lemma D_cast : (D : ℝ) = 10 ^ 20 := by norm_num [D]

lemma K_cast : (K : ℝ) = 8191 := by norm_num [K]

lemma log_8192 : Real.log ((K : ℝ) + 1) = 13 * Real.log 2 := by
  have h : ((K : ℝ) + 1) = 2 ^ 13 := by
    rw [K_cast]; norm_num
  rw [h, Real.log_pow]
  push_cast
  ring

theorem gamma_mem :
    (0.5772156 : ℝ) ≤ Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant ≤ 0.5772157 := by
  obtain ⟨hA1lo, hA1hi⟩ := harmonic_bounds
  obtain ⟨hA2lo, hA2hi⟩ := H2_bounds
  have hpi_lo : (1.64493406684 : ℝ) ≤ Real.pi ^ 2 / 6 := by
    nlinarith [Real.pi_gt_d20, Real.pi_pos]
  have hpi_hi : Real.pi ^ 2 / 6 ≤ 1.64493406686 := by
    nlinarith [Real.pi_lt_d20, Real.pi_pos]
  have hlog_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h1 := gamma_lower
  have h2 := gamma_upper
  rw [log_8192] at h1 h2
  rw [K_cast] at h1 hA1hi hA2hi
  rw [A1_cast] at hA1lo hA1hi
  rw [A2_cast] at hA2lo hA2hi
  rw [D_cast] at hA1lo hA1hi hA2lo hA2hi
  constructor
  · linarith [h1, hA1lo, hA2hi, hpi_lo, hlog_hi]
  · linarith [h2, hA1hi, hA2lo, hpi_hi, hlog_lo]

end GammaCert

/-
Copyright: none.  Reusable toolkit for rigorous rational bounds on `Real.exp` / `Real.log`.
-/

/-!
# Rigorous rational bounds for `Real.exp` and `Real.log`

Self-contained, reusable toolkit: everything is proved from `import Mathlib`, with
no `sorry`, no new axioms, and no numerical evaluation — the only computation
performed is exact rational arithmetic in `norm_num`.

## What is here

**Taylor bounds on `[0,1]`** (from `Real.exp_bound'` and `Real.exp_bound`):

* `exp_upper  : 0 ≤ x → x ≤ 1 → 0 < n → Real.exp x ≤ ∑ m ∈ range n, x^m/m! + x^n (n+1)/(n! n)`
* `exp_lower  : 0 ≤ x → x ≤ 1 → 0 < n → ∑ m ∈ range n, x^m/m! - x^n (n+1)/(n! n) ≤ Real.exp x`
* `exp_bounds : ... → (∑ - err ≤ Real.exp x) ∧ (Real.exp x ≤ ∑ + err)` (two-sided, from `Real.exp_bound`)

**Scaling to any argument** (`Real.exp q = (Real.exp (q/p))^p`):

* `exp_eq_pow : 0 < p → Real.exp q = Real.exp (q/p)^p`
* `exp_le_of_pow_le : 0 < p → Real.exp (q/p) ≤ u → Real.exp q ≤ u^p`
* `le_exp_of_pow_le : 0 < p → 0 ≤ u → u ≤ Real.exp (q/p) → u^p ≤ Real.exp q`

Taking `p = 16` covers all `q ∈ [0,16]`, comfortably including `[0,10]`
(`Real.exp 10 ≤ 22027`, `22026 ≤ Real.exp 10` are proved in the examples).

**From `exp` bounds to `log` bounds**:

* `log_mem_interval : 0 < y → Real.exp lo ≤ y → y ≤ Real.exp hi → lo ≤ Real.log y ∧ Real.log y ≤ hi`

**Rational brackets and their transfer lemmas** (the interface used by the tactics):

* `expTsum q p n = ∑_{m<n} (q/p)^m/m!`, `expErr q p n = (q/p)^n (n+1)/(n! n)`
* `expUp q p n = (expTsum + expErr)^p ≥ Real.exp q`, `expDn q p n = (expTsum - expErr)^p ≤ Real.exp q`
* `exp_le_rat_of_taylor : 0 < p → 0 < n → 0 ≤ q → q ≤ p → expUp q p n ≤ c → Real.exp q ≤ c`
* `le_exp_rat_of_taylor : ... → 0 ≤ expTsum - expErr → c ≤ expDn q p n → c ≤ Real.exp q`
* `exp_le_of_inv_le_exp_neg`, `le_exp_of_le_inv_exp_neg` : the same for `q < 0`, via `exp q = (exp (-q))⁻¹`

**Tactics** (they generate exactly the lemma applications above and leave one
`norm_num`-checkable rational comparison):

* `exp_bound`   : proves `Real.exp q ≤ c` and `c ≤ Real.exp q`
* `log_bound`   : proves `lo ≤ Real.log y`, `Real.log y ≤ hi` and their conjunction
* both accept `n=<num>` (number of Taylor terms) and `p=<num>` (splitting scale);
  by default `p = 16` and `n` is chosen from an exact rational estimate of the
  Taylor error.  `set_option LogBounds.debug true` prints why attempts fail.

## Recipes

Cheapest way to get a new bound on `Real.log y` for a rational literal `y`:

```lean
example : (0.6931471 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.6931472 := by log_bound
```

This is ~0.1 s per call; hundreds of such calls are fine (see
`LogBoundsStress.lean`, 335 generated bounds).  If a bound is too tight to be
resolved at the default precision, raise the number of terms: `log_bound n=20`.
Bounds at machine-ish precision (16 significant digits, e.g.
`0.6931471805599453 ≤ log 2 ≤ 0.6931471805599454`) already work with the defaults.

For a `Real.exp` bound, `exp_bound` is the exact analogue:
`example : Real.exp 10 ≤ 22027 := by exp_bound`.

To produce those decimals mechanically, run `python mkbound.py log 2 7`
(prints outward-rounded, hence *true and tight*, bounds ready to paste).

## Compiling

* this file alone: `lake env lean LogBounds.lean` from `repo/lean` (imports Mathlib);
* to `import LogBounds` from another file, build the olean first and put its
  directory on `LEAN_PATH` (see `build.sh` in this directory).
-/

namespace LogBounds
/-! ## 1.  Taylor bounds for `Real.exp` on `[0,1]` -/

/-- **Upper Taylor bound** for `Real.exp` on `[0,1]`
(this is `Real.exp_bound'`, restated with the sums used by the toolkit). -/
theorem exp_upper {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 0 < n) :
    Real.exp x ≤
      (∑ m ∈ Finset.range n, x ^ m / ((m.factorial : ℕ) : ℝ)) +
        x ^ n * ((n : ℝ) + 1) / (((n.factorial : ℕ) : ℝ) * (n : ℝ)) :=
  Real.exp_bound' hx0 hx1 hn

/-- **Lower Taylor bound** for `Real.exp` on `[0,1]`, from `Real.exp_bound`. -/
theorem exp_lower {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 0 < n) :
    (∑ m ∈ Finset.range n, x ^ m / ((m.factorial : ℕ) : ℝ)) -
        x ^ n * ((n : ℝ) + 1) / (((n.factorial : ℕ) : ℝ) * (n : ℝ)) ≤ Real.exp x := by
  have h1 : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have h := Real.exp_bound h1 hn
  rw [abs_of_nonneg hx0] at h
  have h2 : -(|Real.exp x - (∑ m ∈ Finset.range n, x ^ m / ((m.factorial : ℕ) : ℝ))|) ≤
      Real.exp x - ∑ m ∈ Finset.range n, x ^ m / ((m.factorial : ℕ) : ℝ) := neg_abs_le _
  have h3 : (((n.succ : ℕ)) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [h3, ← mul_div_assoc] at h
  linarith

/-- **Two-sided Taylor bound** for `Real.exp` on `[0,1]`
(the `Real.exp_bound` interval, packaged as a conjunction). -/
theorem exp_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 0 < n) :
    (∑ m ∈ Finset.range n, x ^ m / ((m.factorial : ℕ) : ℝ)) -
          x ^ n * ((n : ℝ) + 1) / (((n.factorial : ℕ) : ℝ) * (n : ℝ)) ≤ Real.exp x ∧
      Real.exp x ≤
        (∑ m ∈ Finset.range n, x ^ m / ((m.factorial : ℕ) : ℝ)) +
          x ^ n * ((n : ℝ) + 1) / (((n.factorial : ℕ) : ℝ) * (n : ℝ)) :=
  ⟨exp_lower hx0 hx1 hn, exp_upper hx0 hx1 hn⟩

/-- The Taylor error term `x^n (n+1) / (n! n)` (nonnegative for `x ≥ 0`). -/
theorem exp_error_nonneg {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    0 ≤ x ^ n * ((n : ℝ) + 1) / (((n.factorial : ℕ) : ℝ) * (n : ℝ)) := by
  have hn' : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hf : (0:ℝ) < ((n.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  positivity

/-! ## 2.  Scaling to arguments larger than `1`  -/

/-- `exp q = (exp (q/p))^p`. -/
theorem exp_eq_pow {q : ℝ} {p : ℕ} (hp : 0 < p) :
    Real.exp q = Real.exp (q / (p : ℝ)) ^ p := by
  rw [← Real.exp_nat_mul]
  congr 1
  have hp' : (p : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Upper transfer**: an upper bound at `q/p` gives an upper bound at `q`. -/
theorem exp_le_of_pow_le {q u : ℝ} {p : ℕ} (hp : 0 < p)
    (h : Real.exp (q / (p : ℝ)) ≤ u) : Real.exp q ≤ u ^ p := by
  rw [exp_eq_pow hp]
  exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h p

/-- **Lower transfer**: a lower bound at `q/p` gives a lower bound at `q`. -/
theorem le_exp_of_pow_le {q u : ℝ} {p : ℕ} (hp : 0 < p) (hu : 0 ≤ u)
    (h : u ≤ Real.exp (q / (p : ℝ))) : u ^ p ≤ Real.exp q := by
  rw [exp_eq_pow hp]
  exact pow_le_pow_left₀ hu h p

/-! ## 3.  From `exp` bounds to `log` bounds -/

/-- **The log/exp bridge.**  If `y` lies between `exp lo` and `exp hi`, then
`Real.log y` lies between `lo` and `hi`. -/
theorem log_mem_interval {y lo hi : ℝ} (hy : 0 < y)
    (h1 : Real.exp lo ≤ y) (h2 : y ≤ Real.exp hi) :
    lo ≤ Real.log y ∧ Real.log y ≤ hi := by
  refine ⟨?_, ?_⟩
  · rw [Real.le_log_iff_exp_le hy]; exact h1
  · rw [Real.log_le_iff_le_exp hy]; exact h2

/-- Converse direction: a two-sided bound on `log y` gives bounds on `y` by exponentials. -/
theorem exp_bounds_of_log_bounds {y lo hi : ℝ} (hy : 0 < y)
    (h : lo ≤ Real.log y ∧ Real.log y ≤ hi) :
    Real.exp lo ≤ y ∧ y ≤ Real.exp hi := by
  have h1 := (Real.le_log_iff_exp_le hy).1 h.1
  have h2 := (Real.log_le_iff_le_exp hy).1 h.2
  exact ⟨h1, h2⟩

/-! ## 4.  Taylor brackets at a fixed scale `p`

`expTsum q p n` is the degree-`n` Taylor polynomial of `exp` at `q/p`, `expErr q p n`
is the Lagrange error term, `expUp q p n = (tsum + err)^p` and
`expDn q p n = (tsum - err)^p` bracket `Real.exp q` from above and below.
The transfer lemmas below are the interface used by the `exp_bound` and
`log_bound` macros: the only side goal `norm_num` has to check is a comparison of
`expUp` / `expDn` with a rational literal. -/

/-- Truncated exponential `∑_{m<n} (q/p)^m / m!`. -/
noncomputable def expTsum (q : ℝ) (p : ℕ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, (q / (p : ℝ)) ^ m / ((m.factorial : ℕ) : ℝ)

/-- The Lagrange error term `(q/p)^n (n+1) / (n! n)`. -/
noncomputable def expErr (q : ℝ) (p : ℕ) (n : ℕ) : ℝ :=
  (q / (p : ℝ)) ^ n * ((n : ℝ) + 1) / (((n.factorial : ℕ) : ℝ) * (n : ℝ))

/-- Taylor **upper** bracket raised to the `p`-th power: it dominates `exp q`. -/
noncomputable def expUp (q : ℝ) (p : ℕ) (n : ℕ) : ℝ := (expTsum q p n + expErr q p n) ^ p

/-- Taylor **lower** bracket raised to the `p`-th power: it is dominated by `exp q`. -/
noncomputable def expDn (q : ℝ) (p : ℕ) (n : ℕ) : ℝ := (expTsum q p n - expErr q p n) ^ p

/-- The bracket `∑ - err` at `x = q/p` is below `exp (q/p)`. -/
theorem expTsum_sub_expErr_le {q : ℝ} {p n : ℕ} (hx0 : 0 ≤ q / (p : ℝ))
    (hx1 : q / (p : ℝ) ≤ 1) (hn : 0 < n) :
    expTsum q p n - expErr q p n ≤ Real.exp (q / (p : ℝ)) := by
  unfold expTsum expErr
  exact exp_lower hx0 hx1 hn

/-- The bracket `∑ + err` at `x = q/p` is above `exp (q/p)`. -/
theorem exp_le_expTsum_add {q : ℝ} {p n : ℕ} (hx0 : 0 ≤ q / (p : ℝ))
    (hx1 : q / (p : ℝ) ≤ 1) (hn : 0 < n) :
    Real.exp (q / (p : ℝ)) ≤ expTsum q p n + expErr q p n := by
  unfold expTsum expErr
  exact exp_upper hx0 hx1 hn

/-- `0 < p`, `0 ≤ q ≤ p` give `0 ≤ q/p ≤ 1`. -/
theorem div_scale_bounds {q : ℝ} {p : ℕ} (hp : 0 < p) (h0 : 0 ≤ q) (h1 : q ≤ (p : ℝ)) :
    0 ≤ q / (p : ℝ) ∧ q / (p : ℝ) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by exact_mod_cast hp)]
  exact h1

/-- **Upper rational bound transfer** (`0 ≤ q` case): `expUp q p n ≤ c` implies
`exp q ≤ c`. -/
theorem exp_le_rat_of_taylor {q c : ℝ} {p n : ℕ}
    (hp : 0 < p) (hn : 0 < n) (h0 : 0 ≤ q) (h1 : q ≤ (p : ℝ))
    (h : expUp q p n ≤ c) : Real.exp q ≤ c := by
  obtain ⟨hx0, hx1⟩ := div_scale_bounds hp h0 h1
  have hb := exp_le_expTsum_add (q := q) (p := p) (n := n) hx0 hx1 hn
  have h2 : Real.exp q ≤ expUp q p n := by
    unfold expUp
    exact exp_le_of_pow_le (q := q) (p := p) hp (u := expTsum q p n + expErr q p n) hb
  exact le_trans h2 h

/-- **Lower rational bound transfer** (`0 ≤ q` case): `c ≤ expDn q p n` implies
`c ≤ exp q`. -/
theorem le_exp_rat_of_taylor {q c : ℝ} {p n : ℕ}
    (hp : 0 < p) (hn : 0 < n) (h0 : 0 ≤ q) (h1 : q ≤ (p : ℝ))
    (hu : 0 ≤ expTsum q p n - expErr q p n)
    (h : c ≤ expDn q p n) : c ≤ Real.exp q := by
  obtain ⟨hx0, hx1⟩ := div_scale_bounds hp h0 h1
  have hb := expTsum_sub_expErr_le (q := q) (p := p) (n := n) hx0 hx1 hn
  have h2 : expDn q p n ≤ Real.exp q := by
    unfold expDn
    exact le_exp_of_pow_le (q := q) (p := p) hp (u := expTsum q p n - expErr q p n) hu hb
  exact le_trans h h2

/-! ### Negative arguments

For `q < 0` we use `exp q = (exp (-q))⁻¹`: an upper bound on `exp q` is the same
as a lower bound on `exp (-q)` after inverting the target.  These two lemmas keep
the same shape (a single `Real.exp` goal with a rational-looking target) so that
the tactic can recurse on `-q > 0`. -/

/-- `exp q ≤ c` for `c > 0` follows from `c⁻¹ ≤ exp (-q)`. -/
theorem exp_le_of_inv_le_exp_neg {q c : ℝ} (hc : 0 < c) (h : c⁻¹ ≤ Real.exp (-q)) :
    Real.exp q ≤ c := by
  have hq : Real.exp q = (Real.exp (-q))⁻¹ := by rw [← Real.exp_neg, neg_neg]
  rw [hq]
  exact (inv_le_comm₀ (Real.exp_pos _) hc).2 h

/-- `c ≤ exp q` for `c > 0` follows from `exp (-q) ≤ c⁻¹`. -/
theorem le_exp_of_le_inv_exp_neg {q c : ℝ} (hc : 0 < c) (h : Real.exp (-q) ≤ c⁻¹) :
    c ≤ Real.exp q := by
  have hq : Real.exp q = (Real.exp (-q))⁻¹ := by rw [← Real.exp_neg, neg_neg]
  rw [hq]
  have hpos' : (0 : ℝ) < c⁻¹ := by positivity
  have := (inv_le_inv₀ hpos' (Real.exp_pos _)).2 h
  simpa using this

end LogBounds

/-! ## 5.  The `exp_bound` and `log_bound` tactics

`exp_bound` and `log_bound` turn a goal mentioning `Real.exp` / `Real.log` at
rational literals into a single exact rational comparison:

* `Real.exp q ≤ c`   is reduced to `expUp q p n ≤ c`
  (`norm_num` then evaluates `expUp` on exact rationals),
* `c ≤ Real.exp q`   to `c ≤ expDn q p n` (plus `0 ≤ expTsum - expErr`),
* `lo ≤ Real.log y`  to `Real.exp lo ≤ y` via `Real.le_log_iff_exp_le`,
* `Real.log y ≤ hi`  to `y ≤ Real.exp hi` via `Real.log_le_iff_le_exp`,
* negative `q`       to `c⁻¹ ≤ Real.exp (-q)` / `Real.exp (-q) ≤ c⁻¹` and recursion.

The number of Taylor terms `n` is chosen so that the exact Taylor error at `q/p`
is below `10⁻¹⁶` (five candidates are tried, so very tight bounds still work),
and the scale is `p = 16` for `|q| ≤ 16`.  Both can be overridden:
`exp_bound n=20`, `log_bound p=32 n=24`. -/

/-- Print the reason why each individual attempt of `exp_bound` fails
(`set_option LogBounds.debug true`). -/
register_option LogBounds.debug : Bool := { defValue := false }
open Lean Meta Elab Tactic in
/-- Nat literal of an expression such as `7`, `(7 : ℕ)` or `OfNat.ofNat 7`. -/
def natLitOf (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal v) => some v
  | _ =>
    (e.getAppArgs.filterMap fun a =>
      match a with
      | .lit (.natVal v) => some v
      | _ => none)[0]?

open Lean Meta Elab Tactic in
/-- Exact rational value of a closed `ℝ`-expression built from numerals, decimal
literals and `+ - * / ^`.  Returns `none` for anything more complicated. -/
partial def ratOfExpr (e : Expr) : Option Rat :=
  match e with
  | .lit (.natVal v) => some (.ofInt (v : Int))
  | _ =>
    let args := e.getAppArgs
    let nth (k : Nat) : Option Expr := if k ≤ args.size then args[args.size - k]? else none
    let nlit : Option Rat := (natLitOf e).map fun v => .ofInt (v : Int)
    let bin (f : Rat → Rat → Option Rat) : Option Rat :=
      match nth 2, nth 1 with
      | some a, some b => do f (← ratOfExpr a) (← ratOfExpr b)
      | _, _ => none
    match e.getAppFn.constName? with
    | some ``OfNat.ofNat => nlit
    | some ``OfScientific.ofScientific =>
      let lits := (args.filterMap fun a =>
        match a with
        | .lit (.natVal v) => some v
        | _ => none).toList
      match lits with
      | [m, k] =>
        let ten : Rat := (10 : Rat) ^ k
        let negative := args.any fun a =>
          match a with
          | .const ``Bool.false _ => true
          | _ => false
        if negative then some ((m : Rat) * ten) else some ((m : Rat) / ten)
      | _ => none
    | some ``Nat.cast => nlit
    | some ``NatCast.natCast => nlit
    | some ``Int.cast => nlit
    | some ``HDiv.hDiv | some ``Div.div => bin fun a b => if b = 0 then none else some (a / b)
    | some ``HMul.hMul | some ``Mul.mul => bin fun a b => some (a * b)
    | some ``HAdd.hAdd | some ``Add.add => bin fun a b => some (a + b)
    | some ``HSub.hSub | some ``Sub.sub => bin fun a b => some (a - b)
    | some ``HPow.hPow | some ``Pow.pow =>
      match nth 2, nth 1 with
      | some a, some b => do some ((← ratOfExpr a) ^ (← natLitOf b))
      | _, _ => none
    | some ``Neg.neg =>
      match nth 1 with
      | some a => do some (-(← ratOfExpr a))
      | none => none
    | _ => none

open Lean Meta Elab Tactic in
/-- The Lagrange error `x^n (n+1)/(n! n)` as an exact rational. -/
def expErrRat (x : Rat) (n : Nat) : Rat :=
  x ^ n * ((n : Rat) + 1) / ((Nat.factorial n : Nat) : Rat) / (n : Rat)

open Lean Meta Elab Tactic in
/-- Smallest `n ≥ 1` (at most `nmax`) making the Taylor error at `x` smaller than
`1/10^16`; `16` if there is none. -/
def pickTerms (x : Rat) (nmax : Nat := 40) : Nat :=
  let tol : Rat := 1 / (10 : Rat) ^ 16
  let cands := (List.range (nmax + 1)).filter fun n =>
    n != 0 && decide (expErrRat x n ≤ tol)
  match cands with
  | [] => 16
  | n :: _ => n

open Lean Meta Elab Tactic in
/-- Splitting scale `p` (so that `|q| / p ≤ 1`): `16` for arguments of modulus at
most `16`, otherwise a little more than the integer part of `|q|`. -/
def pickScale (q : Option Rat) : Nat :=
  match q with
  | none => 16
  | some v => if v ≤ 16 && (-16 : Rat) ≤ v then 16 else max 16 (v.num.natAbs / v.den + 2)

namespace LogBounds

open Lean Meta Elab Tactic

/-- Run a tactic given as a piece of source text. -/
private def runTacText (s : String) : TacticM Unit := do
  let env ← getEnv
  match Lean.Parser.runParserCategory env `tactic s with
  | .ok stx => evalTactic (⟨stx⟩ : TSyntax `tactic)
  | .error e => throwError "LogBounds: could not parse generated tactic ({e})"

/-- A `norm_num` call that evaluates the rational side goal.  The definitions
`expTsum`, `expErr` and (optionally) `expUp`/`expDn` are unfolded first. -/
private def numCall (ds : List String) : String :=
  let defs := String.intercalate ", " ("LogBounds.expTsum" :: "LogBounds.expErr" :: ds)
  s!"norm_num [{defs}, Finset.sum_range_succ, Finset.sum_range_zero]"

/-- The tactic steps that prove the current goal `Real.exp q ≤ c` (`upper = true`)
or `c ≤ Real.exp q` (`upper = false`), for `0 ≤ q ≤ p` and given `p`, `n`.

The hypotheses `0 ≤ q`, `q ≤ p` (and `0 ≤ bracket` in the lower case) must be
proved *after* `q` has been unified with the goal, so they are left as goals
(`?_`) and closed by `norm_num` on the following lines. -/
def expTacSteps (upper : Bool) (p n : Nat) : List String :=
  if upper then
    [ s!"refine LogBounds.exp_le_rat_of_taylor (p := {p}) (n := {n}) (by norm_num) (by norm_num) ?_ ?_ ?_",
      "norm_num", "norm_num", numCall ["LogBounds.expUp"] ]
  else
    [ s!"refine LogBounds.le_exp_rat_of_taylor (p := {p}) (n := {n}) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_",
      "norm_num", "norm_num", numCall [], numCall ["LogBounds.expDn"] ]

/-- Prove the current goal `Real.exp q ≤ c` or `c ≤ Real.exp q`, for a rational
literal `q` (`c` only has to be `norm_num`-evaluable).  Negative arguments are
handled by inverting (`exp q = (exp (-q))⁻¹`). -/
partial def solveExpGoal (nOpt pOpt : Option Nat) : TacticM Unit := do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``LE.le 4 do
    throwError "exp_bound: goal is not of the form `Real.exp q ≤ c` or `c ≤ Real.exp q`\
      \n(strict inequalities `<` are not supported)"
  let args := target.getAppArgs
  let lhs := args[2]!
  let rhs := args[3]!
  let (upper, q) ←
    if lhs.isAppOfArity ``Real.exp 1 then pure (true, lhs.appArg!)
    else if rhs.isAppOfArity ``Real.exp 1 then pure (false, rhs.appArg!)
    else throwError "exp_bound: no `Real.exp` application found in the goal"
  let qr := ratOfExpr q
  if let some v := qr then
    if v < 0 then
      -- `exp q = (exp (-q))⁻¹`: invert the goal and recurse on `-q > 0`
      if upper then
        runTacText "refine LogBounds.exp_le_of_inv_le_exp_neg ?_ ?_"
      else
        runTacText "refine LogBounds.le_exp_of_le_inv_exp_neg ?_ ?_"
      runTacText "norm_num"
      runTacText "simp only [neg_neg]"
      solveExpGoal nOpt pOpt
      return
  let p : Nat := pOpt.getD (pickScale qr)
  let n0 : Nat := nOpt.getD (match qr with
    | some v => pickTerms (v / (p : Rat))
    | none => 16)
  let candidates := if nOpt.isSome then [n0] else [n0, n0 + 4, n0 + 10, 26, 34]
  let initCount := (← getGoals).length
  for n in candidates do
    let s ← saveState
    let ok ← try
      -- the generated `norm_num` calls do arithmetic on big rationals: give them room
      withTheReader Core.Context (fun c => { c with maxHeartbeats := 4000000 * 1000 }) do
        for step in expTacSteps upper p n do
          runTacText step
      pure ((← getGoals).length + 1 == initCount)
    catch e =>
      if (← getOptions).getBool `LogBounds.debug false then
        logInfo m!"exp_bound: attempt with n = {n}, p = {p} failed:{indentD (← e.toMessageData.toString)}"
      pure false
    if ok then return
    s.restore
  throwError "exp_bound: the rational bound could not be verified (scale p = {p}, \
    {candidates.length} choices of the number of Taylor terms, up to {candidates.getLast!}).\
    \nEither the statement is false, or it is too tight: try `exp_bound n=30` (or a larger n),\
    \npossibly with a larger scale `exp_bound p=64 n=30`."

/-- Prove `lo ≤ Real.log y`, `Real.log y ≤ hi`, or their conjunction, for rational
literals, by reducing to `exp` bounds. -/
partial def solveLogGoal (nOpt pOpt : Option Nat) : TacticM Unit := do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if target.isAppOfArity ``And 2 then
    runTacText "refine ⟨?_, ?_⟩"
    solveLogGoal nOpt pOpt
    solveLogGoal nOpt pOpt
    return
  unless target.isAppOfArity ``LE.le 4 do
    throwError "log_bound: goal is not of the form `lo ≤ Real.log y`, `Real.log y ≤ hi`\
      \nor a conjunction of the two"
  let args := target.getAppArgs
  let lhs := args[2]!
  let rhs := args[3]!
  if rhs.isAppOfArity ``Real.log 1 then
    runTacText "refine (Real.le_log_iff_exp_le ?_).2 ?_"
    runTacText "norm_num"
  else if lhs.isAppOfArity ``Real.log 1 then
    runTacText "refine (Real.log_le_iff_le_exp ?_).2 ?_"
    runTacText "norm_num"
  else
    throwError "log_bound: no `Real.log` application found in the goal"
  solveExpGoal nOpt pOpt

end LogBounds
open Lean Elab Tactic in
/-- `exp_bound` proves goals of the form `Real.exp q ≤ c` or `c ≤ Real.exp q`
where `q` and `c` are rational literals, using rigorous Taylor brackets
(`Real.exp_bound'` on `q/p`, raised to the `p`-th power) and only `norm_num`
on concrete rationals.

* `exp_bound`             — choose the number of terms automatically
* `exp_bound n=20`        — use 20 Taylor terms
* `exp_bound p=32`        — split the exponent as `q/32` before exponentiating
* `exp_bound p=8 n=12`    — both -/
syntax (name := expBound) "exp_bound" (" n=" num)? (" p=" num)? : tactic

open Lean Elab Tactic in
/-- `log_bound` proves goals of the form `lo ≤ Real.log y`, `Real.log y ≤ hi` or
`lo ≤ Real.log y ∧ Real.log y ≤ hi` for rational literals, by turning them into
`exp` bounds (via `Real.le_log_iff_exp_le` / `Real.log_le_iff_le_exp`) and
discharging those with `exp_bound`'s machinery.

* `log_bound`             — automatic
* `log_bound n=20`        — use 20 Taylor terms for the `exp` bounds
* `log_bound p=32`        — split the exponent for the `exp` bounds -/
syntax (name := logBound) "log_bound" (" n=" num)? (" p=" num)? : tactic

elab_rules : tactic
  | `(tactic| exp_bound $[n=$nlit]? $[p=$plit]?) => do
    LogBounds.solveExpGoal (nlit.map (·.getNat)) (plit.map (·.getNat))

elab_rules : tactic
  | `(tactic| log_bound $[n=$nlit]? $[p=$plit]?) => do
    LogBounds.solveLogGoal (nlit.map (·.getNat)) (plit.map (·.getNat))
/-! # Worked examples and acceptance tests

These are *inside* `LogBounds.lean`, so `lake env lean LogBounds.lean` checks the
whole toolkit together with its worked examples. -/

namespace LogBounds

/-! ## The acceptance test: `0.6931471 ≤ log 2 ≤ 0.6931472` -/

example : (0.6931471 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.6931472 := by
  log_bound

/-- The same bound with the decimals written as fractions. -/
example : (6931471 : ℝ) / 10 ^ 7 ≤ Real.log 2 ∧
    Real.log 2 ≤ (6931472 : ℝ) / 10 ^ 7 := by
  log_bound

/-- Each half on its own. -/
example : (0.6931471 : ℝ) ≤ Real.log 2 := by log_bound
example : Real.log 2 ≤ (0.6931472 : ℝ) := by log_bound

/-- Tight to 16 significant digits. -/
example : (0.6931471805599453 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ 0.6931471805599454 := by log_bound

/-! ## The same statements at term level (no tactic)

`log_mem_interval` is the only glue needed; the two `exp` side goals are themselves
discharged by `exp_bound`, but they could equally be proved by hand from
`exp_le_rat_of_taylor` / `le_exp_rat_of_taylor`. -/

example : (0.6931471 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.6931472 := by
  have hy : (0 : ℝ) < 2 := by norm_num
  exact log_mem_interval hy (by exp_bound) (by exp_bound)

/-- Fully expanded, exactly the emitted script (`by exp_bound` does the same). -/
example : Real.exp (0.6931471 : ℝ) ≤ 2 := by
  refine exp_le_rat_of_taylor (p := 16) (n := 9) (by norm_num) (by norm_num) ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num [LogBounds.expUp, LogBounds.expTsum, LogBounds.expErr,
      Finset.sum_range_succ, Finset.sum_range_zero]

/-- ... and from the two Taylor lemmas of item 1, at `x = q/16`. -/
example : Real.exp (0.6931471 / 16) ≤
    (∑ m ∈ Finset.range 9, ((0.6931471 : ℝ) / 16) ^ m / ((m.factorial : ℕ) : ℝ)) +
      ((0.6931471 : ℝ) / 16) ^ 9 * ((9 : ℝ) + 1) /
        (((Nat.factorial 9 : ℕ) : ℝ) * (9 : ℝ)) :=
  exp_upper (by norm_num) (by norm_num) (n := 9) (by norm_num)

/-! ## Bounds on `exp` and on `log` of larger arguments -/

example : Real.exp 1 ≤ 2.7182818286 := by exp_bound
example : (2.7182818284 : ℝ) ≤ Real.exp 1 := by exp_bound
example : Real.exp 10 ≤ 22027 := by exp_bound
example : (22026 : ℝ) ≤ Real.exp 10 := by exp_bound

example : (2.3025850929940456 : ℝ) ≤ Real.log 10 ∧
    Real.log 10 ≤ 2.302585092994046 := by log_bound

/-- `log 22026 ≈ 9.99997885`, the largest argument needed for a bound by `exp 10`. -/
example : (9.9 : ℝ) ≤ Real.log 22026 ∧ Real.log 22026 ≤ 10.0000000000001 := by
  log_bound

/-- Negative values: `log y` for `y < 1`. -/
example : (-0.6931472 : ℝ) ≤ Real.log 0.5 ∧ Real.log 0.5 ≤ -0.6931471 := by
  log_bound
example : (-1.204 : ℝ) ≤ Real.log 0.3 ∧ Real.log 0.3 ≤ -1.2039 := by
  log_bound

/-! ## Rigour: the bounds are not numerical approximations

The two-sided Taylor lemma `exp_bounds` gives an interval containing `exp x`, and
`log_mem_interval` transfers such intervals to `Real.log`. -/

example (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (∑ m ∈ Finset.range 8, x ^ m / ((m.factorial : ℕ) : ℝ)) -
        x ^ 8 * ((8 : ℝ) + 1) / (((Nat.factorial 8 : ℕ) : ℝ) * (8 : ℝ)) ≤ Real.exp x ∧
      Real.exp x ≤ (∑ m ∈ Finset.range 8, x ^ m / ((m.factorial : ℕ) : ℝ)) +
        x ^ 8 * ((8 : ℝ) + 1) / (((Nat.factorial 8 : ℕ) : ℝ) * (8 : ℝ)) :=
  exp_bounds h0 h1 (n := 8) (by norm_num)

/-- and the same interval for `x = 1/2`, with the `log` bridge on top. -/
example : (0.6931471 : ℝ) ≤ Real.log 2 := by
  have hy : (0 : ℝ) < 2 := by norm_num
  have h : (0.6931471 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.6931472 :=
    log_mem_interval hy (by exp_bound) (by exp_bound)
  exact h.1

/-- `exp q = (exp (q/p))^p`. -/
example : Real.exp 3 = Real.exp (3 / 16) ^ 16 := exp_eq_pow (by norm_num)

end LogBounds

set_option maxHeartbeats 0

/-!
# Rigorous enclosure of the Meissel–Mertens constant

  `M0 = γ + ∑_p (log (1 - 1/p) + 1/p) ∈ [0.261497, 0.261498]`

With `φ x = -log (1-x) - x = ∑_{j≥2} x^j / j ≥ 0` (`0 ≤ x < 1`) one has

* (per prime)      `φ (1/p) = ∑_{k≥2} p^{-k}/k`
* (Euler product)  `log ζ(k) = ∑_p (p^{-k} + φ (p^{-k}))`
* hence           `∑_p φ(1/p) = ∑_{k≥2} (1/k) log ζ(k) - ∑_p G(1/p)`,
  where `G x = ∑_{k≥2} (1/k) φ (x^k) = ∑_{k,j≥2} x^{kj}/(kj) ≥ 0`.

So `M0 = γ - S - Γ` with `S = ∑_{k≥2} (1/k) log ζ(k)`, `Γ = ∑_p G(1/p)`.
-/

open Nat

set_option maxHeartbeats 0

namespace M0Cert

/-! ## 1. The function `φ` and its power series -/

/-- `φ x = -log (1-x) - x`; for `0 ≤ x < 1` this is `∑_{k≥2} x^k/k ≥ 0`. -/
noncomputable def phi (x : ℝ) : ℝ := -Real.log (1 - x) - x

/-- `ζ(k)` as a real number. -/
noncomputable def zetaR (k : ℕ) : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ k

/-- The power series of `φ`. -/
lemma hasSum_phi_shift {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => x ^ (k + 2) / ((k : ℝ) + 2)) (phi x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hx
  have hsplit := h.summable.sum_add_tsum_nat_add 1
  have hf0 : (∑ i ∈ Finset.range 1, x ^ (i + 1) / ((i : ℝ) + 1)) = x := by
    rw [Finset.sum_range_one]
    norm_num
  have harg : (fun i : ℕ => x ^ ((i + 1) + 1) / (((i + 1 : ℕ) : ℝ) + 1))
      = fun k : ℕ => x ^ (k + 2) / ((k : ℝ) + 2) := by
    funext i
    rw [show (i + 1) + 1 = i + 2 by omega]
    push_cast
    ring
  rw [harg, hf0, h.tsum_eq] at hsplit
  have hval : (∑' k : ℕ, x ^ (k + 2) / ((k : ℝ) + 2)) = phi x := by
    simp only [phi]
    linarith
  have hsumm : Summable (fun k : ℕ => x ^ (k + 2) / ((k : ℝ) + 2)) :=
    Summable.congr ((summable_nat_add_iff 1).mpr h.summable) (fun k => congrFun harg k)
  rw [← hval]
  exact hsumm.hasSum

/-- `φ x ≥ 0` for `0 ≤ x < 1`. -/
lemma phi_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 ≤ phi x := by
  have hpos : (0:ℝ) < 1 - x := by linarith
  have h := Real.log_le_sub_one_of_pos hpos
  simp only [phi]
  linarith

/-- `φ x > 0` for `0 < x < 1`. -/
lemma phi_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < phi x := by
  have h := hasSum_phi_shift (x := x) (by rw [abs_of_nonneg (le_of_lt hx0)]; exact hx1)
  have hnn : ∀ k : ℕ, 0 ≤ x ^ (k + 2) / ((k : ℝ) + 2) := by
    intro k
    have : (0:ℝ) < (k:ℝ) + 2 := by positivity
    positivity
  have hle : x ^ 2 / 2 ≤ phi x := by
    rw [← h.tsum_eq]
    have := h.summable.sum_le_tsum {0} (fun i _ => hnn i)
    simpa using this
  have h1 : 0 < x ^ 2 / 2 := by positivity
  linarith

/-- `φ x ≤ x²/(2(1-x))` for `0 ≤ x < 1`. -/
lemma phi_le_geom {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : phi x ≤ x ^ 2 / (2 * (1 - x)) := by
  have h := hasSum_phi_shift (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  have hxs : Summable (fun k : ℕ => x ^ (k + 2) / ((k : ℝ) + 2)) := h.summable
  have hgeo : Summable (fun k : ℕ => x ^ (k + 2)) := (summable_nat_add_iff 2).mpr
    (summable_geometric_of_lt_one hx0 hx1)
  have hcmp : ∀ k : ℕ, x ^ (k + 2) / ((k : ℝ) + 2) ≤ (1 / 2) * x ^ (k + 2) := by
    intro k
    have hk : (2:ℝ) ≤ (k:ℝ) + 2 := by
      have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      linarith
    have hxp : 0 ≤ x ^ (k + 2) := by positivity
    have h1 := div_le_div_of_nonneg_left hxp (by norm_num : (0:ℝ) < 2) hk
    calc x ^ (k + 2) / ((k : ℝ) + 2) ≤ x ^ (k + 2) / 2 := h1
      _ = (1 / 2) * x ^ (k + 2) := by ring
  have h2 := Summable.tsum_le_tsum hcmp hxs (hgeo.mul_left (1 / 2))
  rw [h.tsum_eq, tsum_mul_left] at h2
  have hval : (∑' k : ℕ, x ^ (k + 2)) = x ^ 2 / (1 - x) := by
    have h1 : (∑' k : ℕ, x ^ (k + 2)) = x ^ 2 * ∑' k : ℕ, x ^ k := by
      rw [← tsum_mul_left]
      exact tsum_congr (fun k => by ring)
    rw [h1, tsum_geometric_of_lt_one hx0 hx1]
    field_simp
  rw [hval] at h2
  calc phi x ≤ (1 / 2) * (x ^ 2 / (1 - x)) := h2
    _ = x ^ 2 / (2 * (1 - x)) := by field_simp

/-- `φ x ≤ x ^ 2` for `0 ≤ x ≤ 1/2`. -/
lemma phi_le_sq {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 1 / 2) : phi x ≤ x ^ 2 := by
  have hx1 : x < 1 := by linarith
  have h := phi_le_geom hx0 hx1
  have hden : (0:ℝ) < 2 * (1 - x) := by linarith
  have h1 : x ^ 2 / (2 * (1 - x)) ≤ x ^ 2 := by
    rw [div_le_iff₀ hden]
    nlinarith
  linarith

/-- `log (1-x) + x = -φ x`. -/
lemma log_one_sub_add (x : ℝ) : Real.log (1 - x) + x = -phi x := by
  simp only [phi]; ring

end M0Cert

/-! ## 2. `p^{-k}` over the primes, and the Euler product step -/

open Nat

namespace M0Cert

/-! ### Elementary bounds for `p^{-k}` -/

lemma one_lt_prime (p : Nat.Primes) : (1:ℝ) < (p:ℝ) := by
  have h : (1:ℕ) < (p:ℕ) := by
    have := p.2.two_le
    omega
  exact_mod_cast h

lemma two_le_prime (p : Nat.Primes) : (2:ℝ) ≤ (p:ℝ) := by
  have h : (2:ℕ) ≤ (p:ℕ) := p.2.two_le
  exact_mod_cast h

lemma prime_rpow_pos {k : ℕ} (p : Nat.Primes) : 0 < (p:ℝ) ^ (-(k:ℝ)) :=
  Real.rpow_pos_of_pos (by linarith [one_lt_prime p]) _

lemma prime_rpow_le_half {k : ℕ} (hk : 1 ≤ k) (p : Nat.Primes) : (p:ℝ) ^ (-(k:ℝ)) ≤ 1 / 2 := by
  have h3 := Real.rpow_le_rpow_left_iff (one_lt_prime p) |>.mpr
    (show (-(k:ℝ)) ≤ (-(1:ℝ)) by
      have : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
      linarith)
  have h4 : (p:ℝ) ^ (-(1:ℝ)) = 1/(p:ℝ) := by
    rw [Real.rpow_neg_one, one_div]
  rw [h4] at h3
  have h5 : 1/(p:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (two_le_prime p)
  linarith

lemma prime_rpow_le_two {k : ℕ} (hk : 2 ≤ k) (p : Nat.Primes) :
    (p:ℝ) ^ (-(k:ℝ)) ≤ (p:ℝ) ^ (-((2:ℕ):ℝ)) := by
  refine Real.rpow_le_rpow_left_iff (one_lt_prime p) |>.mpr ?_
  have h2 : ((2:ℕ):ℝ) = 2 := by norm_num
  rw [h2]
  have hk2 : (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  linarith

/-! ### Summability -/

lemma inv_pow_eq_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : (x ^ n)⁻¹ = x ^ (-(n:ℝ)) := by
  rw [eq_comm, Real.rpow_neg hx, Real.rpow_natCast]

lemma summable_primes_rpow_two : Summable (fun p : Nat.Primes => (p:ℝ) ^ (-((2:ℕ):ℝ))) := by
  have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have h2 : Summable (fun n : ℕ => (n:ℝ) ^ (-((2:ℕ):ℝ))) := by
    refine h.congr (fun n => ?_)
    rw [one_div, inv_pow_eq_rpow (Nat.cast_nonneg n)]
  exact h2.subtype (fun n => n.Prime)

lemma summable_primes_term {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun p : Nat.Primes => ((p:ℝ) ^ (-(k:ℝ)) + phi ((p:ℝ) ^ (-(k:ℝ))))) := by
  have hhalf : ∀ p : Nat.Primes, (p:ℝ) ^ (-(k:ℝ)) ≤ 1 / 2 :=
    fun p => prime_rpow_le_half (k := k) (by omega) p
  have hpos : ∀ p : Nat.Primes, 0 < (p:ℝ) ^ (-(k:ℝ)) := fun p => prime_rpow_pos (k := k) p
  refine Summable.of_nonneg_of_le (fun p => ?_)
    (fun p => ?_) ((summable_primes_rpow_two).mul_left 2)
  · exact add_nonneg (hpos p).le (phi_nonneg (hpos p).le (by have := hhalf p; linarith))
  · have hx := hpos p
    have hp1 : phi ((p:ℝ) ^ (-(k:ℝ))) ≤ ((p:ℝ) ^ (-(k:ℝ))) ^ 2 := phi_le_sq hx.le (hhalf p)
    have h2 : (p:ℝ) ^ (-(k:ℝ)) ≤ 1 := by have := hhalf p; linarith
    have hsq : ((p:ℝ) ^ (-(k:ℝ))) ^ 2 ≤ (p:ℝ) ^ (-(k:ℝ)) := by nlinarith
    have hle := prime_rpow_le_two (k := k) hk p
    linarith

/-! ### `ζ(k)` as a complex number -/

lemma zeta_complex {k : ℕ} (hk : 1 < k) : riemannZeta ((k:ℂ)) = ((zetaR k : ℝ) : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one hk]
  have hterm : ∀ n : ℕ, (1:ℂ) / ((n:ℂ) ^ k) = ↑((1:ℝ) / (n:ℝ) ^ k) := by
    intro n
    push_cast
    ring
  calc ∑' n : ℕ, (1:ℂ) / ((n:ℂ) ^ k) = ∑' n : ℕ, ↑((1:ℝ) / (n:ℝ) ^ k) := tsum_congr hterm
    _ = ↑(∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ k) := (Complex.ofReal_tsum _).symm
    _ = ↑(zetaR k) := by rw [zetaR]

/-! ### The Euler product step -/

lemma term_eq (p : Nat.Primes) {k : ℕ} (hk : 1 ≤ k) :
    -Complex.log (1 - ((p:ℕ):ℂ) ^ (-((k:ℕ):ℂ)))
      = (((p:ℝ) ^ (-(k:ℝ)) + phi ((p:ℝ) ^ (-(k:ℝ))) : ℝ) : ℂ) := by
  have hppos : (0:ℝ) < (p:ℝ) := by linarith [one_lt_prime p]
  have hbase : ((p:ℕ):ℂ) = (((p:ℝ)) : ℂ) := by push_cast; ring
  have hexp : (-((k:ℕ):ℂ)) = (((-(k:ℝ)) : ℝ) : ℂ) := by push_cast; ring
  rw [hbase, hexp, ← Complex.ofReal_cpow hppos.le]
  have hx1 : (0:ℝ) < 1 - (p:ℝ) ^ (-(k:ℝ)) := by
    have := prime_rpow_le_half (k := k) hk p
    linarith
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log hx1.le,
    ← Complex.ofReal_neg]
  congr 1
  simp only [phi]
  ring

theorem euler_step {k : ℕ} (hk : 2 ≤ k) :
    Real.log (zetaR k) = ∑' p : Nat.Primes, ((p:ℝ) ^ (-(k:ℝ)) + phi ((p:ℝ) ^ (-(k:ℝ)))) := by
  have hk1 : (1:ℕ) < k := hk
  have hsumm := summable_primes_term hk
  have hsre : (1:ℝ) < ((k:ℂ)).re := by
    have h : ((k:ℂ)).re = (k:ℝ) := by simp
    rw [h]
    exact_mod_cast hk1
  have hE := riemannZeta_eulerProduct_exp_log (s := (k:ℂ)) hsre
  have htsum : (∑' p : Nat.Primes, -Complex.log (1 - ((p:ℕ):ℂ) ^ (-((k:ℕ):ℂ))))
      = ↑(∑' p : Nat.Primes, ((p:ℝ) ^ (-(k:ℝ)) + phi ((p:ℝ) ^ (-(k:ℝ))))) := by
    calc (∑' p : Nat.Primes, -Complex.log (1 - ((p:ℕ):ℂ) ^ (-((k:ℕ):ℂ))))
        = ∑' p : Nat.Primes, ↑(((p:ℝ) ^ (-(k:ℝ)) + phi ((p:ℝ) ^ (-(k:ℝ)))) : ℝ) :=
          tsum_congr (fun p => term_eq p (by omega))
      _ = ↑(∑' p : Nat.Primes, ((p:ℝ) ^ (-(k:ℝ)) + phi ((p:ℝ) ^ (-(k:ℝ))))) :=
          (Complex.ofReal_tsum _).symm
  rw [htsum, zeta_complex hk1, ← Complex.ofReal_exp] at hE
  have h := Complex.ofReal_injective hE
  rw [← h, Real.log_exp]

end M0Cert

/-! ## 3. The function `G`, and the double-sum identity -/

open Nat

namespace M0Cert

/-- `G x = ∑_{k≥2} (1/k) φ(x^k) = ∑_{k,j≥2} x^{kj}/(kj) ≥ 0`. -/
noncomputable def Gfun (x : ℝ) : ℝ := ∑' k : ℕ, (1/((k:ℝ)+2)) * phi (x^(k+2))

/-- `S = ∑_{k≥2} (1/k) log ζ(k)`. -/
noncomputable def Sfun : ℝ := ∑' k : ℕ, (1/((k:ℝ)+2)) * Real.log (zetaR (k+2))

/-! ### `rpow` vs `pow` of the inverse -/

lemma rpow_neg_eq_inv_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x ^ (-(n:ℝ)) = (1/x) ^ n := by
  rw [Real.rpow_neg hx, Real.rpow_natCast, one_div, inv_pow]

lemma summable_primes_rpow {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun p : Nat.Primes => (p:ℝ)^(-(k:ℝ))) :=
  Summable.of_nonneg_of_le (fun p => by positivity) (fun p => prime_rpow_le_two hk p)
    summable_primes_rpow_two

/-! ### Elementary monotonicity in the exponent -/

lemma pow_add_two_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) : x ^ (k+2) ≤ x ^ k := by
  rw [show x ^ (k+2) = x ^ k * x ^ 2 by ring]
  calc x ^ k * x ^ 2 ≤ x ^ k * 1 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hx0 k)
    _ = x ^ k := mul_one _

lemma pow_add_two_le_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) : x ^ (k+2) ≤ x ^ 2 := by
  rw [show x ^ (k+2) = x ^ 2 * x ^ k by ring]
  calc x ^ 2 * x ^ k ≤ x ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hx0 hx1) (by positivity)
    _ = x ^ 2 := mul_one _

lemma pow_add_two_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 1 / 2) (k : ℕ) :
    x ^ (k+2) ≤ 1 / 2 := by
  have h := pow_add_two_le_sq hx0 (by linarith) k
  nlinarith

/-! ### Summability of the `k`-series -/

lemma summable_k_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun k : ℕ => (1/((k:ℝ)+2)) * x^(k+2)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (summable_geometric_of_lt_one hx0 hx1)
  · have : (0:ℝ) < (k:ℝ) + 2 := by positivity
    positivity
  · have h1 : (1/((k:ℝ)+2)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      linarith
    have h2 : 0 ≤ x ^ (k+2) := by positivity
    calc (1/((k:ℝ)+2)) * x ^ (k+2) ≤ 1 * x ^ (k+2) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = x ^ (k+2) := one_mul _
      _ ≤ x ^ k := pow_add_two_le hx0 hx1.le k

lemma summable_k_phi {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    Summable (fun k : ℕ => (1/((k:ℝ)+2)) * phi (x^(k+2))) := by
  have hx2' : x ^ 2 < 1 := by nlinarith
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (summable_geometric_of_lt_one (by positivity) hx2')
  · have h1 : 0 ≤ x ^ (k+2) := by positivity
    exact mul_nonneg (by positivity) (phi_nonneg h1 (by linarith [pow_add_two_le_half hx0 hx2 k]))
  · have h1 : 0 ≤ x ^ (k+2) := by positivity
    have h2 := pow_add_two_le_half hx0 hx2 k
    have h3 := phi_le_sq h1 h2
    have h4 : (1/((k:ℝ)+2)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      linarith
    have h5 : phi (x^(k+2)) ≤ (x^2)^k := by
      have h6 : (x ^ (k+2))^2 = (x^2)^(k+2) := by ring
      have h7 : (x^2)^(k+2) ≤ (x^2)^k := pow_add_two_le (by positivity) (by nlinarith) k
      rw [h6] at h3
      linarith
    calc (1/((k:ℝ)+2)) * phi (x ^ (k+2)) ≤ 1 * phi (x ^ (k+2)) :=
          mul_le_mul_of_nonneg_right h4 (phi_nonneg h1 (by linarith [h2]))
      _ = phi (x ^ (k+2)) := one_mul _
      _ ≤ (x^2)^k := h5

/-! ### Bounds for `G` -/

lemma Gfun_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 1 / 2) : 0 ≤ Gfun x := by
  refine tsum_nonneg (fun k => ?_)
  have h1 : 0 ≤ x ^ (k+2) := by positivity
  exact mul_nonneg (by positivity)
    (phi_nonneg h1 (by linarith [pow_add_two_le_half hx0 hx2 k]))

lemma Gfun_le {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 1 / 2) : Gfun x ≤ (2/3) * x ^ 4 := by
  have hx2' : x ^ 2 < 1 := by nlinarith
  have hcmp : ∀ k : ℕ, (1/((k:ℝ)+2)) * phi (x^(k+2)) ≤ (1/2) * (x^2)^(k+2) := by
    intro k
    have h1 : 0 ≤ x ^ (k+2) := by positivity
    have h2 := pow_add_two_le_half hx0 hx2 k
    have h3 := phi_le_sq h1 h2
    have h4 : (1/((k:ℝ)+2)) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      linarith
    have h6 : (x ^ (k+2))^2 = (x^2)^(k+2) := by ring
    calc (1/((k:ℝ)+2)) * phi (x ^ (k+2)) ≤ (1/2) * phi (x ^ (k+2)) :=
          mul_le_mul_of_nonneg_right h4 (phi_nonneg h1 (by linarith [h2]))
      _ ≤ (1/2) * (x ^ (k+2))^2 := by linarith
      _ = (1/2) * (x^2)^(k+2) := by rw [h6]
  have hsum : Summable (fun k : ℕ => (1/2) * (x^2)^(k+2)) :=
    ((summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (by positivity) hx2')).mul_left (1/2)
  have h2 := Summable.tsum_le_tsum hcmp (summable_k_phi hx0 hx2) hsum
  have hval : (∑' k : ℕ, (1/2) * (x^2)^(k+2)) = (1/2) * (x^4 / (1 - x^2)) := by
    rw [tsum_mul_left]
    congr 1
    have h4 : (∑' k : ℕ, (x^2)^(k+2)) = (x^2)^2 * ∑' k : ℕ, (x^2)^k := by
      rw [← tsum_mul_left]
      exact tsum_congr (fun k => by ring)
    rw [h4, tsum_geometric_of_lt_one (by positivity) hx2']
    field_simp
  rw [hval] at h2
  have hx24 : x ^ 2 ≤ 1 / 4 := by nlinarith
  have h5 : x ^ 4 / (1 - x^2) ≤ (4/3) * x ^ 4 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [pow_nonneg hx0 4]
  simp only [Gfun]
  linarith

/-! ### The double family -/

/-- The summand `(1/k)(p^{-k} + φ(p^{-k}))`, `k ≥ 2` reindexed as `k + 2`. -/
noncomputable def Df (k : ℕ) (p : Nat.Primes) : ℝ :=
  (1/((k:ℝ)+2)) * (((1/(p:ℝ))^(k+2)) + phi ((1/(p:ℝ))^(k+2)))

lemma inv_prime_le_half (p : Nat.Primes) : (1/(p:ℝ)) ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (two_le_prime p)

lemma Df_nonneg (k : ℕ) (p : Nat.Primes) : 0 ≤ Df k p := by
  have h1 : 0 ≤ (1/(p:ℝ)) ^ (k+2) := by positivity
  have h2 := pow_add_two_le_half (by positivity : (0:ℝ) ≤ 1/(p:ℝ)) (inv_prime_le_half p) k
  simp only [Df]
  exact mul_nonneg (by positivity) (add_nonneg h1 (phi_nonneg h1 (by linarith)))

lemma Df_bound (k : ℕ) (p : Nat.Primes) :
    Df k p ≤ (1/2:ℝ)^k * (2 * (p:ℝ)^(-((2:ℕ):ℝ))) := by
  have hp0 : (0:ℝ) < (p:ℝ) := by linarith [one_lt_prime p]
  have hinv := inv_prime_le_half p
  have hx0 : 0 ≤ (1/(p:ℝ)) ^ (k+2) := by positivity
  have hx2 := pow_add_two_le_half (le_of_lt (by positivity : (0:ℝ) < 1/(p:ℝ))) hinv k
  have hphi := phi_le_sq hx0 hx2
  have hfac : (1/((k:ℝ)+2)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    linarith
  have hsq : ((1/(p:ℝ)) ^ (k+2)) ^ 2 ≤ (1/(p:ℝ)) ^ (k+2) := by nlinarith
  have hsum2 : (1/(p:ℝ)) ^ (k+2) + phi ((1/(p:ℝ)) ^ (k+2)) ≤ 2 * ((1/(p:ℝ)) ^ (k+2)) := by
    linarith
  have e1 : Df k p ≤ (1/((k:ℝ)+2)) * (2 * ((1/(p:ℝ)) ^ (k+2))) := by
    simp only [Df]
    exact mul_le_mul_of_nonneg_left hsum2 (by positivity)
  have e2 : (1/((k:ℝ)+2)) * (2 * ((1/(p:ℝ)) ^ (k+2))) ≤ 2 * ((1/(p:ℝ)) ^ (k+2)) :=
    mul_le_of_le_one_left (by positivity) hfac
  have e3 : ((1/(p:ℝ)) ^ (k+2)) = (1/(p:ℝ))^k * ((1/(p:ℝ))^2) := by ring
  have e4 : ((1/(p:ℝ))^2) = (p:ℝ)^(-((2:ℕ):ℝ)) := by
    have h := rpow_neg_eq_inv_pow (le_of_lt hp0) 2
    exact h.symm
  have e5 : (1/(p:ℝ))^k ≤ (1/2:ℝ)^k := pow_le_pow_left₀ (by positivity) hinv k
  have e7 : 0 ≤ (p:ℝ)^(-((2:ℕ):ℝ)) := by positivity
  rw [e3, e4] at e1 e2
  calc Df k p ≤ 2 * ((1/(p:ℝ))^k * (p:ℝ)^(-((2:ℕ):ℝ))) := by linarith
    _ = (1/(p:ℝ))^k * (2 * (p:ℝ)^(-((2:ℕ):ℝ))) := by ring
    _ ≤ (1/2:ℝ)^k * (2 * (p:ℝ)^(-((2:ℕ):ℝ))) :=
        mul_le_mul_of_nonneg_right e5 (by positivity)

lemma summable_Df : Summable (Function.uncurry Df) := by
  have hdom : Summable (fun x : ℕ × Nat.Primes =>
      (1/2:ℝ)^x.1 * (2 * (x.2:ℝ)^(-((2:ℕ):ℝ)))) :=
    Summable.mul_of_nonneg (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      (summable_primes_rpow_two.mul_left 2) (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun x => Df_nonneg x.1 x.2) (fun x => Df_bound x.1 x.2) hdom

/-! ### The two iterated sums -/

lemma iter_k (k : ℕ) : (∑' p : Nat.Primes, Df k p) = (1/((k:ℝ)+2)) * Real.log (zetaR (k+2)) := by
  have h1 : (∑' p : Nat.Primes, Df k p)
      = (1/((k:ℝ)+2)) * ∑' p : Nat.Primes,
          (((1/(p:ℝ))^(k+2)) + phi ((1/(p:ℝ))^(k+2))) := by
    rw [← tsum_mul_left]
    exact tsum_congr (fun p => by simp only [Df])
  rw [h1]
  congr 1
  rw [euler_step (k := k+2) (by omega)]
  exact tsum_congr (fun p => by
    rw [rpow_neg_eq_inv_pow (by positivity : (0:ℝ) ≤ (p:ℝ))])

lemma iter_p (p : Nat.Primes) :
    (∑' k : ℕ, Df k p) = phi (1/(p:ℝ)) + Gfun (1/(p:ℝ)) := by
  have hp0 : (0:ℝ) < (p:ℝ) := by linarith [one_lt_prime p]
  have hx0 : (0:ℝ) ≤ 1/(p:ℝ) := by positivity
  have hx2 : 1/(p:ℝ) ≤ 1/2 := inv_prime_le_half p
  have h1 := summable_k_pow hx0 (by linarith)
  have h2 := summable_k_phi hx0 hx2
  have h3 : (∑' k : ℕ, Df k p)
      = (∑' k : ℕ, (1/((k:ℝ)+2)) * (1/(p:ℝ))^(k+2))
        + ∑' k : ℕ, (1/((k:ℝ)+2)) * phi ((1/(p:ℝ))^(k+2)) := by
    rw [← Summable.tsum_add h1 h2]
    exact tsum_congr (fun k => by simp only [Df]; ring)
  rw [h3]
  have h4 : (∑' k : ℕ, (1/((k:ℝ)+2)) * (1/(p:ℝ))^(k+2)) = phi (1/(p:ℝ)) := by
    have hs := hasSum_phi_shift (x := 1/(p:ℝ)) (by rw [abs_of_nonneg hx0]; linarith)
    rw [← hs.tsum_eq]
    exact tsum_congr (fun k => by ring)
  rw [h4]
  simp only [Gfun]

lemma inv_prime_sq (p : Nat.Primes) : (1/(p:ℝ))^2 = (p:ℝ)^(-((2:ℕ):ℝ)) :=
  (rpow_neg_eq_inv_pow (le_of_lt (by linarith [one_lt_prime p] : (0:ℝ) < (p:ℝ))) 2).symm

lemma summable_phi_inv : Summable (fun p : Nat.Primes => phi (1/(p:ℝ))) := by
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (summable_primes_rpow (k := 2) le_rfl)
  · exact phi_nonneg (by positivity) (by
      have := inv_prime_le_half p; linarith)
  · have h := phi_le_sq (x := 1/(p:ℝ)) (by positivity) (inv_prime_le_half p)
    rw [inv_prime_sq] at h
    exact h

lemma summable_Gfun_inv : Summable (fun p : Nat.Primes => Gfun (1/(p:ℝ))) := by
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
    ((summable_primes_rpow (k := 4) (by norm_num)).mul_left ((2:ℝ)/3))
  · exact Gfun_nonneg (by positivity) (inv_prime_le_half p)
  · have h := Gfun_le (x := 1/(p:ℝ)) (by positivity) (inv_prime_le_half p)
    have h2 : (1/(p:ℝ))^4 = (p:ℝ)^(-((((4:ℕ))):ℝ)) :=
      (rpow_neg_eq_inv_pow (le_of_lt (by linarith [one_lt_prime p] : (0:ℝ) < (p:ℝ))) 4).symm
    rw [h2] at h
    linarith

/-! ### The identity `S = ∑_p φ(1/p) + ∑_p G(1/p)` -/

theorem Sfun_eq :
    Sfun = (∑' p : Nat.Primes, phi (1/(p:ℝ))) + ∑' p : Nat.Primes, Gfun (1/(p:ℝ)) := by
  have hcomm := Summable.tsum_comm (f := Df) summable_Df
  have hL : (∑' k : ℕ, ∑' p : Nat.Primes, Df k p) = Sfun := by
    rw [Sfun]
    exact tsum_congr (fun k => iter_k k)
  have hR : (∑' p : Nat.Primes, ∑' k : ℕ, Df k p)
      = (∑' p : Nat.Primes, phi (1/(p:ℝ))) + ∑' p : Nat.Primes, Gfun (1/(p:ℝ)) := by
    rw [← Summable.tsum_add summable_phi_inv summable_Gfun_inv]
    exact tsum_congr (fun p => iter_p p)
  linarith [hcomm, hL, hR]

end M0Cert

/-! ## 4. Numerics I: rational enclosures of `ζ(k)`

For `k ≥ 3` we use `ζ(k) = ∑_{n≤N} n^{-k} + tail` where the partial sum is pinned
by fixed point arithmetic (`D = 10^20`, `by decide`) and the tail is bracketed by
the integral test:
`(N+1)^{1-k}/(k-1) ≤ ∑_{n>N} n^{-k} ≤ N^{1-k}/(k-1)`.
-/

open Nat

namespace M0Cert

/-- Fixed point scaling factor. -/
def D : ℕ := 10 ^ 20

/-- `∑_{i<N} ⌊D/(i+1)^k⌋` (structurally recursive, for `decide`). -/
def sAk : ℕ → ℕ → ℕ
  | _, 0 => 0
  | k, (n + 1) => sAk k n + D / (n + 1) ^ k

lemma sAk_succ (k n : ℕ) : sAk k (n+1) = sAk k n + D / (n+1)^k := rfl

lemma sAk_eq (k n : ℕ) : sAk k n = ∑ i ∈ Finset.range n, D / (i+1)^k := by
  induction n with
  | zero => simp [sAk]
  | succ m ih => rw [sAk_succ, ih, Finset.sum_range_succ]

lemma D_pos : (0:ℝ) < (D:ℝ) := by norm_num [D]

lemma digit_lt (k : ℕ) (hk : 0 < k) : D < (D / k + 1) * k := by
  have hlt : k * (D / k) + D % k < k * (D / k) + k :=
    Nat.add_lt_add_left (Nat.mod_lt D hk) _
  rw [Nat.div_add_mod D k] at hlt
  calc D < k * (D / k) + k := hlt
    _ = (D / k + 1) * k := by ring

lemma sAk_cast (k N : ℕ) :
    ((sAk k N : ℝ)) = ∑ i ∈ Finset.range N, Nat.cast (R := ℝ) (D / (i+1)^k) := by
  rw [sAk_eq]
  push_cast
  rfl

lemma fp_lower (k N : ℕ) :
    (sAk k N : ℝ)/D ≤ ∑ i ∈ Finset.range N, (1:ℝ)/(((i+1:ℕ)):ℝ)^k := by
  rw [sAk_cast, Finset.sum_div]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hn : (0:ℝ) < (((i+1:ℕ)):ℝ)^k := by positivity
  rw [div_le_iff₀ D_pos]
  calc Nat.cast (R := ℝ) (D / (i+1)^k) ≤ (D:ℝ)/(((i+1:ℕ)):ℝ)^k := by
        simpa using Nat.cast_div_le (α := ℝ) (m := D) (n := (i+1)^k)
    _ = (1/(((i+1:ℕ)):ℝ)^k) * D := by field_simp

lemma fp_upper (k N : ℕ) :
    (∑ i ∈ Finset.range N, (1:ℝ)/(((i+1:ℕ)):ℝ)^k) ≤ ((sAk k N : ℝ) + N)/D := by
  have hN : ((N:ℝ)) = ∑ i ∈ Finset.range N, (1:ℝ) := by simp
  rw [sAk_cast, hN, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hn : (0:ℝ) < (((i+1:ℕ)):ℝ)^k := by positivity
  have hnat : D < (D / (i+1)^k + 1) * (i+1)^k := digit_lt ((i+1)^k) (by positivity)
  have hcast : ((((i+1)^k : ℕ)) : ℝ) = (((i+1:ℕ)):ℝ)^k := by push_cast; ring
  have key : (D:ℝ) ≤ ((Nat.cast (R := ℝ) (D / (i+1)^k)) + 1) * (((i+1:ℕ)):ℝ)^k := by
    rw [← hcast]
    exact_mod_cast hnat.le
  rw [le_div_iff₀ D_pos]
  rw [show (1:ℝ)/(((i+1:ℕ)):ℝ)^k * (D:ℝ) = (D:ℝ)/(((i+1:ℕ)):ℝ)^k by ring]
  rw [div_le_iff₀ hn]
  exact key

lemma summable_zetaR {k : ℕ} (hk : 2 ≤ k) : Summable (fun n : ℕ => (1:ℝ)/(n:ℝ)^k) :=
  Real.summable_one_div_nat_pow.mpr (by omega)

/-! ### The tail, via the integral test -/

lemma integral_Ioi_pow_neg {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi c, t ^ (-(k:ℝ)) = 1/(((k:ℝ)-1) * c^((k:ℕ)-1)) := by
  have hk2 : ((-(k:ℝ)) < -1) := by
    have : (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    linarith
  rw [integral_Ioi_rpow_of_lt (a := -(k:ℝ)) hk2 hc]
  have h1 : (-(k:ℝ) + 1) = -(((k:ℕ)-1:ℕ):ℝ) := by
    have : (1:ℕ) ≤ k := by omega
    push_cast [Nat.cast_sub this]
    ring
  have h2 : ((k:ℝ)-1) = (((k:ℕ)-1:ℕ):ℝ) := by
    have : (1:ℕ) ≤ k := by omega
    push_cast [Nat.cast_sub this]
    ring
  have h3 : (0:ℝ) < (((k:ℕ)-1:ℕ):ℝ) := by
    have : (0:ℕ) < (k:ℕ)-1 := by omega
    exact_mod_cast this
  rw [h1, Real.rpow_neg (le_of_lt hc), Real.rpow_natCast, h2]
  field_simp

lemma summable_rpow_neg {k : ℕ} (hk : 2 ≤ k) : Summable (fun n : ℕ => (n:ℝ)^(-(k:ℝ))) := by
  refine (summable_zetaR hk).congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [one_div]
    exact inv_pow_eq_rpow (le_of_lt (by exact_mod_cast h : (0:ℝ) < (n:ℝ))) k

/-- The tail of `ζ(k)`, bracketed by the integral test. -/
lemma zeta_tail {k N : ℕ} (hk : 2 ≤ k) (hN : 0 < N) :
    (1:ℝ)/(((k:ℝ)-1) * ((N:ℝ)+1)^(k-1))
        ≤ ∑' n : ℕ, (1:ℝ)/(((n + (N+1):ℕ)):ℝ)^k ∧
    (∑' n : ℕ, (1:ℝ)/(((n + (N+1):ℕ)):ℝ)^k)
        ≤ (1:ℝ)/(((k:ℝ)-1) * (N:ℝ)^(k-1)) := by
  have hposN : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hposN1 : (0:ℝ) < (N:ℝ) + 1 := by linarith
  have hk2 : (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hterm : ∀ n : ℕ, (n:ℝ)^(-(k:ℝ)) = (1:ℝ)/(((n:ℕ)):ℝ)^k := by
    intro n
    rw [one_div]
    exact (inv_pow_eq_rpow (Nat.cast_nonneg n) k).symm
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-(k:ℝ))) (Set.Ici (N:ℝ)) := by
    intro x hx y hy hxy
    have hx0 : (0:ℝ) < x := lt_of_lt_of_le hposN hx
    exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
  have hanti1 : AntitoneOn (fun t : ℝ => t ^ (-(k:ℝ))) (Set.Ici ((N+1:ℕ):ℝ)) := by
    refine hanti.mono ?_
    intro x hx
    have : (N:ℝ) ≤ ((N+1:ℕ):ℝ) := by push_cast; linarith
    exact le_trans this hx
  have hnonneg : ∀ t ∈ Set.Ioi ((N+1:ℕ):ℝ), 0 ≤ t ^ (-(k:ℝ)) := by
    intro t ht
    have ht' : ((N+1:ℕ):ℝ) < t := ht
    have h0 : (0:ℝ) < t := by
      have : (0:ℝ) ≤ ((N+1:ℕ):ℝ) := by positivity
      linarith
    exact (Real.rpow_pos_of_pos h0 _).le
  have hnonneg0 : ∀ t ∈ Set.Ioi (N:ℝ), 0 ≤ t ^ (-(k:ℝ)) := by
    intro t ht
    exact (Real.rpow_pos_of_pos (lt_trans hposN ht) _).le
  constructor
  · have h := AntitoneOn.integral_le_tsum_comp_add (f := fun t : ℝ => t ^ (-(k:ℝ)))
      (N := N+1) hanti1 (summable_rpow_neg hk) hnonneg
    have hcast : (((N+1:ℕ)):ℝ) = (N:ℝ)+1 := by push_cast; ring
    rw [hcast] at h
    rw [integral_Ioi_pow_neg hk hposN1] at h
    refine le_trans h (le_of_eq (tsum_congr (fun n => hterm (n + (N+1)))))
  · have h := AntitoneOn.tsum_comp_add_le_integral (f := fun t : ℝ => t ^ (-(k:ℝ)))
      (N := N) hanti
      (integrableOn_Ioi_rpow_of_lt (a := -(k:ℝ)) (by linarith) hposN) hnonneg0
    rw [integral_Ioi_pow_neg hk hposN] at h
    refine le_trans (le_of_eq (tsum_congr (fun n => (hterm (n + (N+1))).symm))) h

/-- Rational two-sided enclosure of `ζ(k)` for `k ≥ 3`. -/
theorem zeta_enclosure {k N : ℕ} (hk : 3 ≤ k) (hN : 0 < N) :
    (sAk k N : ℝ)/D + 1/(((k:ℝ)-1) * ((N:ℝ)+1)^(k-1)) ≤ zetaR k ∧
    zetaR k ≤ ((sAk k N : ℝ) + N)/D + 1/(((k:ℝ)-1) * (N:ℝ)^(k-1)) := by
  have hk2 : 2 ≤ k := by omega
  have hsum := summable_zetaR hk2
  have hsplit := hsum.sum_add_tsum_nat_add (N+1)
  have hfront : (∑ i ∈ Finset.range (N+1), (1:ℝ)/(i:ℝ)^k)
      = ∑ i ∈ Finset.range N, (1:ℝ)/(((i+1:ℕ)):ℝ)^k := by
    rw [Finset.sum_range_succ']
    have hz : (1:ℝ)/((0:ℕ):ℝ)^k = 0 := by
      have hk0 : k ≠ 0 := by omega
      have h0 : ((0:ℕ):ℝ) = 0 := by norm_num
      rw [h0, zero_pow hk0, div_zero]
    rw [hz, add_zero]
  rw [hfront] at hsplit
  rw [show (∑' i : ℕ, (1:ℝ)/(i:ℝ)^k) = zetaR k from rfl] at hsplit
  obtain ⟨hlo, hhi⟩ := zeta_tail hk2 hN
  constructor
  · have h1 := fp_lower k N
    linarith
  · have h1 := fp_upper k N
    linarith

end M0Cert

/-! ## 5. Numerics II: the relation `M0 = γ - ∑φ`, and decay of `log ζ(k)` -/

open Nat

namespace M0Cert

/-- `M0 = γ + ∑_p (log(1-1/p) + 1/p)`. -/
noncomputable def M0 : ℝ :=
  Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1/(p.1:ℝ)) + 1/(p.1:ℝ))

/-- `M0 = γ - ∑_p φ(1/p)`. -/
theorem M0_eq : M0 = Real.eulerMascheroniConstant - ∑' p : Nat.Primes, phi (1/(p:ℝ)) := by
  simp only [M0]
  congr 1
  rw [← tsum_neg]
  exact tsum_congr (fun p => by
    have h1 : ((p.1 : ℕ) : ℝ) = (p:ℝ) := rfl
    rw [h1, log_one_sub_add])

/-! ### `ζ(2)` and the shift `ζ(m) - 1` -/

lemma zeta_two_upper : zetaR 2 ≤ 1.64493406686 := by
  have h : zetaR 2 = Real.pi ^ 2 / 6 := by
    rw [zetaR]
    exact hasSum_zeta_two.tsum_eq
  rw [h]
  nlinarith [Real.pi_lt_d20, Real.pi_pos]

lemma zeta_two_lower : (1.64493406684 : ℝ) ≤ zetaR 2 := by
  have h : zetaR 2 = Real.pi ^ 2 / 6 := by
    rw [zetaR]
    exact hasSum_zeta_two.tsum_eq
  rw [h]
  nlinarith [Real.pi_gt_d20, Real.pi_pos]

lemma zetaR_sub_one {m : ℕ} (hm : 2 ≤ m) :
    zetaR m - 1 = ∑' n : ℕ, (1:ℝ)/(((n+2:ℕ)):ℝ)^m := by
  have hsum := summable_zetaR (k := m) hm
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have hf : (∑ i ∈ Finset.range 2, (1:ℝ)/(i:ℝ)^m) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hm0 : m ≠ 0 := by omega
    have h0 : (1:ℝ)/(((0:ℕ)):ℝ)^m = 0 := by
      have hz : (((0:ℕ)):ℝ) = 0 := by norm_num
      rw [hz, zero_pow hm0, div_zero]
    have h1 : (1:ℝ)/(((1:ℕ)):ℝ)^m = 1 := by norm_num
    rw [h0, h1, zero_add]
  rw [hf] at hsplit
  rw [zetaR]
  linarith

/-- `ζ(m) - 1 ≤ 3·2^{-m}` for `m ≥ 2`. -/
lemma zetaR_sub_one_le {m : ℕ} (hm : 2 ≤ m) : zetaR m - 1 ≤ 3 * (1/2:ℝ)^m := by
  rw [zetaR_sub_one hm]
  set c : ℝ := 4 * (1/2:ℝ)^m with hc
  have hc0 : (0:ℝ) < c := by rw [hc]; positivity
  have hcmp : ∀ n : ℕ, (1:ℝ)/(((n+2:ℕ)):ℝ)^m ≤ c * (1/(((n+2:ℕ)):ℝ)^2) := by
    intro n
    obtain ⟨x, hxdef, hxe⟩ : ∃ x : ℝ, x = (n:ℝ)+2 ∧ (((n+2:ℕ)):ℝ) = x := by
      exact ⟨((n:ℝ)+2), rfl, by push_cast; ring⟩
    rw [hxe]
    have hx2 : (2:ℝ) ≤ x := by
      rw [hxdef]
      have : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
      linarith
    have hx0 : (0:ℝ) < x := by linarith
    have ha : (1:ℝ) ≤ x/2 := by linarith
    have hp : (x/2)^2 ≤ (x/2)^m := pow_le_pow_right₀ ha (by omega)
    have key : x^2 ≤ c * x^m := by
      have e : c * x^m = 4 * (x/2)^m := by
        rw [hc]
        rw [show (4:ℝ) * (1/2)^m * x^m = 4 * ((1/2)^m * x^m) by ring]
        rw [← mul_pow]
        congr 1
        ring
      rw [e, show x^2 = 4*(x/2)^2 by ring]
      linarith
    have hxm : (0:ℝ) < x^m := by positivity
    have h1 : (1:ℝ)/x^m ≤ c/x^2 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < x^2)]
      rw [show (1:ℝ)/x^m * x^2 = x^2/x^m by ring]
      rw [div_le_iff₀ hxm]
      exact key
    calc (1:ℝ)/x^m ≤ c/(x^2) := h1
      _ = c * (1/(x^2)) := by ring
  have hsum1 : Summable (fun n : ℕ => (1:ℝ)/(((n+2:ℕ)):ℝ)^m) :=
    (summable_nat_add_iff 2).mpr (summable_zetaR hm)
  have hsum2 : Summable (fun n : ℕ => c * (1/(((n+2:ℕ)):ℝ)^2)) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num : 1 < 2)
    exact ((summable_nat_add_iff 2).mpr h).mul_left c
  have hb := Summable.tsum_le_tsum hcmp hsum1 hsum2
  have hval : (∑' n : ℕ, (1:ℝ)/(((n+2:ℕ)):ℝ)^2) = zetaR 2 - 1 :=
    (zetaR_sub_one (m := 2) (by norm_num)).symm
  rw [tsum_mul_left, hval] at hb
  have hz2 : zetaR 2 - 1 ≤ 3/4 := by
    have := zeta_two_upper; linarith
  have hz2nn : (0:ℝ) ≤ zetaR 2 - 1 := by
    have := zeta_two_lower; linarith
  have hcu : c * (zetaR 2 - 1) ≤ c * (3/4) := by
    exact mul_le_mul_of_nonneg_left hz2 hc0.le
  have hfinal : c * (3/4) = 3 * (1/2:ℝ)^m := by
    rw [hc]; ring
  linarith

/-- `log ζ(m) ≤ 3·2^{-m}`. -/
lemma log_zetaR_le {m : ℕ} (hm : 2 ≤ m) : Real.log (zetaR m) ≤ 3 * (1/2:ℝ)^m := by
  have h1 : (0:ℝ) < zetaR m := by
    have hle : (1:ℝ) ≤ zetaR m := by
      rw [zetaR]
      have hge : (1:ℝ)/(((1:ℕ)):ℝ)^m ≤ ∑' n : ℕ, (1:ℝ)/(n:ℝ)^m := by
        have hnn : ∀ i ∉ ({1} : Finset ℕ), (0:ℝ) ≤ (1:ℝ)/(i:ℝ)^m := by
          intro i hi
          rcases Nat.eq_zero_or_pos i with h | h
          · have hm0 : m ≠ 0 := by omega
            subst h
            simp [zero_pow hm0]
          · positivity
        have h := (summable_zetaR hm).sum_le_tsum {1} hnn
        simpa using h
      have hone : (1:ℝ)/(((1:ℕ)):ℝ)^m = 1 := by norm_num
      rw [hone] at hge
      exact hge
    linarith
  calc Real.log (zetaR m) ≤ zetaR m - 1 := Real.log_le_sub_one_of_pos h1
    _ ≤ 3 * (1/2:ℝ)^m := zetaR_sub_one_le hm

end M0Cert

/-! ## 6. Numerics III: bounds for `Γ = ∑_p G(1/p)` -/

open Nat

set_option maxRecDepth 10000

namespace M0Cert

/-- The truncated double sum `∑_{k=2}^{30}∑_{j≥2, kj≤60} x^{kj}/(kj)`. -/
noncomputable def boxX (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 29, ∑ j ∈ Finset.range 29,
    if (k+2)*(j+2) ≤ 60 then (1/(((k:ℝ)+2)*((j:ℝ)+2))) * x^((k+2)*(j+2)) else 0

/-- Fixed point lower version of `boxX (1/p)`. -/
def boxNumP (p : ℕ) : ℕ :=
  ∑ k ∈ Finset.range 29, ∑ j ∈ Finset.range 29,
    if (k+2)*(j+2) ≤ 60 then D / ((k+2)*(j+2)*p^((k+2)*(j+2))) else 0

/-- Fixed point upper version of `boxX (1/p)`. -/
def boxNumU (p : ℕ) : ℕ :=
  ∑ k ∈ Finset.range 29, ∑ j ∈ Finset.range 29,
    if (k+2)*(j+2) ≤ 60 then D / ((k+2)*(j+2)*p^((k+2)*(j+2))) + 1 else 0

/-- The primes below `601` (109 primes). -/
def primesF : Finset ℕ := (Finset.range 601).filter Nat.Prime

/-- Lower fixed point value of `∑_{p ∈ primesF} boxX(1/p)`. -/
def gBox : ℕ := ∑ p ∈ primesF, boxNumP p

/-- Upper fixed point value of `∑_{p ∈ primesF} boxX(1/p)`. -/
def gBoxU : ℕ := ∑ p ∈ primesF, boxNumU p

set_option maxHeartbeats 0 in
lemma gBox_val : gBox = 2647393095024443721 := by decide

set_option maxHeartbeats 0 in
lemma gBoxU_val : gBoxU = 2647393095024459199 := by decide

set_option maxHeartbeats 0 in
lemma primesF_card : primesF.card = 109 := by decide

/-! ### Termwise fixed point comparisons -/

lemma box_term_lower (p k j : ℕ) (hp : 0 < p) :
    (Nat.cast (R := ℝ) (D / ((k+2)*(j+2)*p^((k+2)*(j+2)))))/D
      ≤ (1/(((k:ℝ)+2)*((j:ℝ)+2))) * (1/(p:ℝ))^((k+2)*(j+2)) := by
  have hpp : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp
  set m : ℕ := (k+2)*(j+2)*p^((k+2)*(j+2)) with hm
  have hmpos : (0:ℝ) < (m:ℝ) := by
    rw [hm]; push_cast; positivity
  have h1 : (Nat.cast (R := ℝ) (D / m)) ≤ (D:ℝ)/(m:ℝ) := by
    simpa using Nat.cast_div_le (α := ℝ) (m := D) (n := m)
  have h2 : (Nat.cast (R := ℝ) (D / m))/D ≤ ((D:ℝ)/(m:ℝ))/D :=
    div_le_div_of_nonneg_right h1 D_pos.le
  have hD : (D:ℝ) ≠ 0 := ne_of_gt D_pos
  have hm' : (m:ℝ) ≠ 0 := ne_of_gt hmpos
  have h3 : ((D:ℝ)/(m:ℝ))/D = 1/(m:ℝ) := by field_simp
  rw [h3] at h2
  have h4 : (1:ℝ)/(m:ℝ) = (1/(((k:ℝ)+2)*((j:ℝ)+2))) * (1/(p:ℝ))^((k+2)*(j+2)) := by
    rw [hm]
    push_cast
    have e1 : (1/(p:ℝ))^((k+2)*(j+2)) = 1/((p:ℝ)^((k+2)*(j+2))) := by
      rw [one_div, inv_pow, ← one_div]
    rw [e1]
    have hk' : (((k:ℝ)+2)) ≠ 0 := by positivity
    have hj' : (((j:ℝ)+2)) ≠ 0 := by positivity
    have hp' : ((p:ℝ)) ≠ 0 := ne_of_gt hpp
    field_simp
  rw [h4] at h2
  exact h2

lemma box_term_upper (p k j : ℕ) (hp : 0 < p) :
    (1/(((k:ℝ)+2)*((j:ℝ)+2))) * (1/(p:ℝ))^((k+2)*(j+2))
      ≤ (Nat.cast (R := ℝ) (D / ((k+2)*(j+2)*p^((k+2)*(j+2)))) + 1)/D := by
  have hpp : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp
  set m : ℕ := (k+2)*(j+2)*p^((k+2)*(j+2)) with hm
  have hmpos : (0:ℝ) < (m:ℝ) := by
    rw [hm]; push_cast; positivity
  have hm0 : 0 < m := by rw [hm]; positivity
  have hnat : D < (D / m + 1) * m := digit_lt m hm0
  have key : (D:ℝ) ≤ ((Nat.cast (R := ℝ) (D / m)) + 1) * (m:ℝ) := by
    exact_mod_cast hnat.le
  have h1 : (1:ℝ)/(m:ℝ) ≤ ((Nat.cast (R := ℝ) (D / m)) + 1)/D := by
    rw [le_div_iff₀ D_pos]
    rw [show (1:ℝ)/(m:ℝ) * (D:ℝ) = (D:ℝ)/(m:ℝ) by ring]
    rw [div_le_iff₀ hmpos]
    linarith [key]
  have h4 : (1:ℝ)/(m:ℝ) = (1/(((k:ℝ)+2)*((j:ℝ)+2))) * (1/(p:ℝ))^((k+2)*(j+2)) := by
    rw [hm]
    push_cast
    have e1 : (1/(p:ℝ))^((k+2)*(j+2)) = 1/((p:ℝ)^((k+2)*(j+2))) := by
      rw [one_div, inv_pow, ← one_div]
    rw [e1]
    have hk' : (((k:ℝ)+2)) ≠ 0 := by positivity
    have hj' : (((j:ℝ)+2)) ≠ 0 := by positivity
    have hp' : ((p:ℝ)) ≠ 0 := ne_of_gt hpp
    field_simp
  rw [h4] at h1
  exact h1

lemma boxX_lower (n : ℕ) (hn : 0 < n) : (boxNumP n : ℝ)/D ≤ boxX (1/(n:ℝ)) := by
  rw [boxNumP, boxX]
  push_cast
  simp only [Finset.sum_div]
  refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun j _ => ?_))
  split_ifs with h
  · exact box_term_lower n k j hn
  · simp

lemma boxX_upper (n : ℕ) (hn : 0 < n) : boxX (1/(n:ℝ)) ≤ (boxNumU n : ℝ)/D := by
  rw [boxNumU, boxX]
  push_cast
  simp only [Finset.sum_div]
  refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun j _ => ?_))
  split_ifs with h
  · exact box_term_upper n k j hn
  · simp

/-! ### `φ y` truncated at `J`, with an explicit remainder -/

lemma phi_tail_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) (J : ℕ) :
    phi y ≤ (∑ j ∈ Finset.range J, y^(j+2)/((j:ℝ)+2)) + 2 * y^(J+2) := by
  have hy1' : y < 1 := by linarith
  have hs := hasSum_phi_shift (x := y) (by rw [abs_of_nonneg hy0]; exact hy1')
  have hsplit := hs.summable.sum_add_tsum_nat_add J
  rw [hs.tsum_eq] at hsplit
  have hsumm : Summable (fun j : ℕ => y^(J+2) * (1/2:ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hcmp : ∀ j : ℕ, y^((j+J)+2)/((((j+J:ℕ)):ℝ) + 2) ≤ y^(J+2) * (1/2:ℝ)^j := by
    intro j
    have he : y^((j+J)+2) = y^(J+2) * y^j := by
      rw [show (j+J)+2 = J+2+j by omega, pow_add]
    have hden : (2:ℝ) ≤ (((j+J:ℕ)):ℝ) + 2 := by
      have : (0:ℝ) ≤ (((j+J:ℕ)):ℝ) := Nat.cast_nonneg _
      linarith
    have hyj2 : y^j ≤ (1/2:ℝ)^j := pow_le_pow_left₀ hy0 hy1 j
    rw [he, div_le_iff₀ (by linarith : (0:ℝ) < (((j+J:ℕ)):ℝ) + 2)]
    have step : y^(J+2) * y^j ≤ y^(J+2) * (1/2:ℝ)^j :=
      mul_le_mul_of_nonneg_left hyj2 (by positivity)
    have hnn : (0:ℝ) ≤ y^(J+2) * (1/2:ℝ)^j := by positivity
    nlinarith [step, hnn, hden]
  have hsumm1 : Summable (fun j : ℕ => y^((j+J)+2)/((((j+J:ℕ)):ℝ) + 2)) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hcmp hsumm
  have hb := Summable.tsum_le_tsum hcmp hsumm1 hsumm
  have hval : (∑' j : ℕ, y^(J+2) * (1/2:ℝ)^j) = 2 * y^(J+2) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  rw [hval] at hb
  linarith

/-! ### The tail of `Gfun` -/

lemma tsum_shift_phi {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    (∑' k : ℕ, (1/((((k+29:ℕ)):ℝ)+2)) * phi (x^((k+29)+2))) ≤ (2/3) * x^62 := by
  have hx1 : x < 1 := by linarith
  have hx2' : x^2 < 1 := by nlinarith
  have hsumm : Summable (fun k : ℕ => (1/2:ℝ) * (x^2)^(k+31)) :=
    ((summable_nat_add_iff 31).mpr (summable_geometric_of_lt_one (by positivity) hx2')).mul_left _
  have hcmp : ∀ k : ℕ, (1/((((k+29:ℕ)):ℝ)+2)) * phi (x^((k+29)+2))
      ≤ (1/2) * (x^2)^(k+31) := by
    intro k
    have hke : (k+29)+2 = k+31 := by omega
    have hce : (((k+29:ℕ)):ℝ)+2 = (((k+31:ℕ)):ℝ) := by
      push_cast
      ring
    rw [hke, hce]
    have hk1 : (2:ℝ) ≤ (((k+31:ℕ)):ℝ) := by
      exact_mod_cast (show (2:ℕ) ≤ k+31 by omega)
    have hx0' : (0:ℝ) ≤ x^(k+31) := by positivity
    have hx2'' : x^(k+31) ≤ 1/2 := by
      have h := pow_add_two_le_half hx0 hx2 (k+29)
      have h2 : k + 29 + 2 = k + 31 := by omega
      rwa [h2] at h
    have hp1 := phi_le_sq hx0' hx2''
    have hf1 : (1/(((k+31:ℕ)):ℝ)) ≤ 1/2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hxx : (x^(k+31))^2 = (x^2)^(k+31) := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hxx] at hp1
    calc (1/(((k+31:ℕ)):ℝ)) * phi (x^(k+31)) ≤ (1/2) * phi (x^(k+31)) :=
          mul_le_mul_of_nonneg_right hf1 (phi_nonneg hx0' (by linarith))
      _ ≤ (1/2) * ((x^2)^(k+31)) := by linarith
  have hsumm1 : Summable (fun k : ℕ => (1/((((k+29:ℕ)):ℝ)+2)) * phi (x^((k+29)+2))) :=
    (summable_nat_add_iff 29).mpr (summable_k_phi hx0 hx2)
  have hb := Summable.tsum_le_tsum hcmp hsumm1 hsumm
  have hval : (∑' k : ℕ, (1/2:ℝ) * (x^2)^(k+31)) = (1/2) * ((x^2)^31 / (1 - x^2)) := by
    rw [tsum_mul_left]
    congr 1
    have h4 : (∑' k : ℕ, (x^2)^(k+31)) = (x^2)^31 * ∑' k : ℕ, (x^2)^k := by
      rw [← tsum_mul_left]
      exact tsum_congr (fun k => by ring)
    rw [h4, tsum_geometric_of_lt_one (by positivity) hx2']
    field_simp
  rw [hval] at hb
  have hle : (x^2)^31 / (1 - x^2) ≤ (4/3) * (x^2)^31 := by
    have hx24 : x^2 ≤ 1/4 := by nlinarith
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [pow_nonneg (pow_nonneg hx0 2) 31]
  have hx62 : (x^2)^31 = x^62 := by rw [← pow_mul]
  rw [hx62] at hb hle
  linarith [hb, hle]

/-! ### `Gfun x ≤ boxX x + 500·x^61` -/

lemma Gfun_le_box {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    Gfun x ≤ boxX x + 500 * x ^ 61 := by
  have hsplit := (summable_k_phi hx0 hx2).sum_add_tsum_nat_add 29
  have htail : (∑' k : ℕ, (1/((((k+29:ℕ)):ℝ)+2)) * phi (x^((k+29)+2))) ≤ x ^ 61 := by
    have h := tsum_shift_phi hx0 hx2
    have hx61 : (0:ℝ) ≤ x^61 := by positivity
    nlinarith [h, hx61]
  have hhead : (∑ k ∈ Finset.range 29, (1/((k:ℝ)+2)) * phi (x^(k+2)))
      ≤ boxX x + 480 * x^61 := by
    have hterm : ∀ k ∈ Finset.range 29, (1/((k:ℝ)+2)) * phi (x^(k+2))
        ≤ (∑ j ∈ Finset.range 29, if (k+2)*(j+2) ≤ 60 then
              (1/(((k:ℝ)+2)*((j:ℝ)+2))) * x^((k+2)*(j+2)) else 0) + 16 * x^61 := by
      intro k hk
      have hk28 : k ≤ 28 := by
        have h29 : k < 29 := Finset.mem_range.mp hk
        omega
      have hx0' : (0:ℝ) ≤ x^(k+2) := by positivity
      have hx2' : x^(k+2) ≤ 1/2 := pow_add_two_le_half hx0 hx2 k
      have hx61 : (0:ℝ) ≤ x^61 := by positivity
      have hx1 : x ≤ 1 := by linarith
      have hfac : (0:ℝ) < 1/((k:ℝ)+2) := by positivity
      have hfac2 : (1/((k:ℝ)+2)) ≤ 1/2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
        linarith
      -- truncate `φ`
      have hphi := phi_tail_le hx0' hx2' 29
      have e1 : ∀ j ∈ Finset.range 29, (x^(k+2))^(j+2)/((j:ℝ)+2) = x^((k+2)*(j+2))/((j:ℝ)+2) := by
        intro j _; rw [pow_mul]
      rw [Finset.sum_congr rfl e1] at hphi
      have e2 : (∑ j ∈ Finset.range 29, x^((k+2)*(j+2))/((j:ℝ)+2))
          = (∑ j ∈ Finset.range 29, if (k+2)*(j+2) ≤ 60 then x^((k+2)*(j+2))/((j:ℝ)+2) else 0)
            + (∑ j ∈ Finset.range 29, if (k+2)*(j+2) ≤ 60 then (0:ℝ) else x^((k+2)*(j+2))/((j:ℝ)+2)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
      rw [e2] at hphi
      -- the discarded terms are tiny
      have e3 : (∑ j ∈ Finset.range 29, if (k+2)*(j+2) ≤ 60 then (0:ℝ) else x^((k+2)*(j+2))/((j:ℝ)+2))
          ≤ 29 * x^61 := by
        have hb : ∀ j ∈ Finset.range 29,
            (if (k+2)*(j+2) ≤ 60 then (0:ℝ) else x^((k+2)*(j+2))/((j:ℝ)+2)) ≤ x^61 := by
          intro j hj
          split_ifs with h
          · linarith
          · have hge : 61 ≤ (k+2)*(j+2) := by omega
            have h1 : x^((k+2)*(j+2)) ≤ x^61 := pow_le_pow_of_le_one hx0 hx1 hge
            have h2 : (0:ℝ) < ((j:ℝ)+2) := by positivity
            have h3 : 1/((j:ℝ)+2) ≤ 1 := by
              rw [div_le_one h2]
              have : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
              linarith
            calc x^((k+2)*(j+2))/((j:ℝ)+2) = x^((k+2)*(j+2)) * (1/((j:ℝ)+2)) := by ring
              _ ≤ x^61 * 1 := mul_le_mul h1 h3 (by positivity) hx61
              _ = x^61 := mul_one _
        calc (∑ j ∈ Finset.range 29, (if (k+2)*(j+2) ≤ 60 then (0:ℝ) else x^((k+2)*(j+2))/((j:ℝ)+2)))
            ≤ ∑ j ∈ Finset.range 29, x^61 := Finset.sum_le_sum hb
          _ = 29 * x^61 := by simp
      have e4 : 2*(x^(k+2))^31 ≤ 2*x^61 := by
        have hp : (x^(k+2))^31 = x^((k+2)*31) := by rw [pow_mul]
        have hge : 61 ≤ (k+2)*31 := by
          have h2 : (2:ℕ) ≤ k+2 := by omega
          nlinarith
        rw [hp]
        have h1 : x^((k+2)*31) ≤ x^61 := pow_le_pow_of_le_one hx0 hx1 hge
        linarith
      have hb1 : phi (x^(k+2)) ≤ (∑ j ∈ Finset.range 29,
          if (k+2)*(j+2) ≤ 60 then x^((k+2)*(j+2))/((j:ℝ)+2) else 0) + 31 * x^61 := by
        linarith [hphi, e3, e4]
      -- multiply by `1/(k+2) ≤ 1/2`
      have hmult : (1/((k:ℝ)+2)) * phi (x^(k+2))
          ≤ (1/((k:ℝ)+2)) * ((∑ j ∈ Finset.range 29,
              if (k+2)*(j+2) ≤ 60 then x^((k+2)*(j+2))/((j:ℝ)+2) else 0) + 31 * x^61) :=
        mul_le_mul_of_nonneg_left hb1 hfac.le
      have hdist : (1/((k:ℝ)+2)) * ((∑ j ∈ Finset.range 29,
              if (k+2)*(j+2) ≤ 60 then x^((k+2)*(j+2))/((j:ℝ)+2) else 0) + 31 * x^61)
          = (∑ j ∈ Finset.range 29,
              if (k+2)*(j+2) ≤ 60 then (1/(((k:ℝ)+2)*((j:ℝ)+2))) * x^((k+2)*(j+2)) else 0)
            + (1/((k:ℝ)+2)) * (31 * x^61) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs with h
        · field_simp
        · ring
      have hfin : (1/((k:ℝ)+2)) * (31 * x^61) ≤ 16 * x^61 := by
        have h1 : (1/((k:ℝ)+2)) * (31 * x^61) ≤ (1/2) * (31 * x^61) :=
          mul_le_mul_of_nonneg_right hfac2 (by positivity)
        nlinarith [h1, hx61]
      linarith [hmult, hdist, hfin]

    calc (∑ k ∈ Finset.range 29, (1/((k:ℝ)+2)) * phi (x^(k+2)))
        ≤ ∑ k ∈ Finset.range 29, ((∑ j ∈ Finset.range 29,
              if (k+2)*(j+2) ≤ 60 then (1/(((k:ℝ)+2)*((j:ℝ)+2))) * x^((k+2)*(j+2)) else 0)
            + 16 * x^61) := Finset.sum_le_sum hterm
      _ = boxX x + 29 * (16 * x^61) := by
          rw [Finset.sum_add_distrib, boxX, Finset.sum_const, Finset.card_range]
          push_cast
          ring
      _ ≤ boxX x + 480 * x^61 := by
          have : (0:ℝ) ≤ x^61 := by positivity
          nlinarith
  have hG : Gfun x = (∑ k ∈ Finset.range 29, (1/((k:ℝ)+2)) * phi (x^(k+2)))
      + ∑' k : ℕ, (1/((((k+29:ℕ)):ℝ)+2)) * phi (x^((k+29)+2)) := by
    rw [Gfun, ← hsplit]
  have hx61 : (0:ℝ) ≤ x^61 := by positivity
  have h481 : 480 * x^61 + x^61 ≤ 500 * x^61 := by nlinarith
  linarith [hG, hhead, htail, h481]

end M0Cert

/-! ## 7. Numerics IV: the enclosure of `Γ = ∑_p G(1/p)` -/

open Nat

namespace M0Cert

/-! ### `boxX` is a lower bound for `Gfun` -/

/-- The truncated double sum is dominated by the full double sum. -/
lemma boxX_le_Gfun {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 1 / 2) : boxX x ≤ Gfun x := by
  have hstep : ∀ k ∈ Finset.range 29,
      (∑ j ∈ Finset.range 29, if (k+2)*(j+2) ≤ 60 then
          (1/(((k:ℝ)+2)*((j:ℝ)+2))) * x^((k+2)*(j+2)) else 0)
        ≤ (1/((k:ℝ)+2)) * phi (x^(k+2)) := by
    intro k hk
    have hx'0 : (0:ℝ) ≤ x^(k+2) := by positivity
    have hx'half : x^(k+2) ≤ 1/2 := pow_add_two_le_half hx0 hx2 k
    have hx'1 : x^(k+2) < 1 := by linarith
    have hs := hasSum_phi_shift (x := x^(k+2)) (by rwa [abs_of_nonneg hx'0])
    have hpar : (∑ j ∈ Finset.range 29, (x^(k+2))^(j+2)/((j:ℝ)+2)) ≤ phi (x^(k+2)) := by
      have h := hs.summable.sum_le_tsum (Finset.range 29) (fun j _ => by positivity)
      rwa [hs.tsum_eq] at h
    have hfac : (0:ℝ) ≤ 1/((k:ℝ)+2) := by positivity
    have hterm : ∀ j ∈ Finset.range 29,
        (if (k+2)*(j+2) ≤ 60 then
            (1/(((k:ℝ)+2)*((j:ℝ)+2))) * x^((k+2)*(j+2)) else 0)
          ≤ (1/((k:ℝ)+2)) * ((x^(k+2))^(j+2)/((j:ℝ)+2)) := by
      intro j hj
      split_ifs with h
      · have he : (x^(k+2))^(j+2) = x^((k+2)*(j+2)) := (pow_mul x (k+2) (j+2)).symm
        have heq : (1/(((k:ℝ)+2)*((j:ℝ)+2))) * x^((k+2)*(j+2))
            = (1/((k:ℝ)+2)) * (x^((k+2)*(j+2))/((j:ℝ)+2)) := by field_simp
        rw [he]
        exact le_of_eq heq
      · have h0 : (0:ℝ) ≤ (1/((k:ℝ)+2)) * ((x^(k+2))^(j+2)/((j:ℝ)+2)) := by positivity
        simpa using h0
    calc (∑ j ∈ Finset.range 29, if (k+2)*(j+2) ≤ 60 then
            (1/(((k:ℝ)+2)*((j:ℝ)+2))) * x^((k+2)*(j+2)) else 0)
        ≤ ∑ j ∈ Finset.range 29, (1/((k:ℝ)+2)) * ((x^(k+2))^(j+2)/((j:ℝ)+2)) :=
          Finset.sum_le_sum hterm
      _ = (1/((k:ℝ)+2)) * ∑ j ∈ Finset.range 29, ((x^(k+2))^(j+2)/((j:ℝ)+2)) := by
          rw [Finset.mul_sum]
      _ ≤ (1/((k:ℝ)+2)) * phi (x^(k+2)) := mul_le_mul_of_nonneg_left hpar hfac
  have hnnonneg : ∀ k : ℕ, 0 ≤ (1/((k:ℝ)+2)) * phi (x^(k+2)) := by
    intro k
    refine mul_nonneg (by positivity) ?_
    exact phi_nonneg (by positivity) (by linarith [pow_add_two_le_half hx0 hx2 k])
  unfold boxX Gfun
  exact le_trans (Finset.sum_le_sum hstep)
    ((summable_k_phi hx0 hx2).sum_le_tsum (Finset.range 29) (fun k _ => hnnonneg k))

/-! ### The prime-indicator extension and its tail -/

/-- The indicator extension of `p ↦ Gfun (1/p)` to all of `ℕ`. -/
noncomputable def Gind (n : ℕ) : ℝ := if n.Prime then Gfun (1/(n:ℝ)) else 0

lemma Gind_nonneg (n : ℕ) : 0 ≤ Gind n := by
  rw [Gind]
  split_ifs with h
  · exact Gfun_nonneg (by positivity) (inv_prime_le_half ⟨n, h⟩)
  · exact le_refl 0

/-- `Gind n ≤ (2/3) * n⁻⁴`. -/
lemma Gind_le (n : ℕ) : Gind n ≤ (2/3) * (1/(n:ℝ)^4) := by
  have hbase : Gind n ≤ (2/3) * (1/(n:ℝ))^4 := by
    rw [Gind]
    split_ifs with h
    · have hp2 : 2 ≤ n := h.two_le
      have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h1 : (1/(n:ℝ)) ≤ 1/2 := by
        rw [div_le_div_iff₀ hn0 (by norm_num)]
        have : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hp2
        linarith
      exact Gfun_le (by positivity) h1
    · have hnn : (0:ℝ) ≤ (2/3) * (1/(n:ℝ))^4 := by positivity
      linarith
  calc Gind n ≤ (2/3) * (1/(n:ℝ))^4 := hbase
    _ = (2/3) * (1/(n:ℝ)^4) := by simp [one_div]

/-- Summability of `Gind`, from the `x⁴` bound. -/
lemma summable_Gind : Summable Gind :=
  Summable.of_nonneg_of_le Gind_nonneg (fun n => Gind_le n)
    ((summable_zetaR (k := 4) (by norm_num)).mul_left ((2/3) : ℝ))

/-- A prime sum as an indicator sum over `ℕ`. -/
lemma tsum_primes_eq (f : ℕ → ℝ) :
    (∑' p : Nat.Primes, f p) = ∑' n : ℕ, if n.Prime then f n else 0 := by
  change (∑' p : ↑({n : ℕ | Nat.Prime n} : Set ℕ), f (p:ℕ))
    = ∑' n : ℕ, if n.Prime then f n else 0
  rw [tsum_subtype]
  exact tsum_congr (fun n => by simp [Set.indicator_apply])

/-- `∑_p G(1/p) = ∑_n Gind n`. -/
lemma tsum_primes_Gind :
    (∑' p : Nat.Primes, Gfun (1/(p:ℝ))) = ∑' n : ℕ, Gind n := by
  refine (tsum_primes_eq (fun n => Gfun (1/(n:ℝ)))).trans (tsum_congr (fun n => ?_))
  simp only [Gind]

/-- The head of the box: `∑_{n < 601} Gind n = ∑_{p ∈ primesF} Gfun(1/p)`. -/
lemma sum_Gind_head :
    (∑ n ∈ Finset.range 601, Gind n) = ∑ p ∈ primesF, Gfun (1/(p:ℝ)) := by
  rw [primesF, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [Gind]

/-- `∑'_{k} (k + 601)^{-4} ≤ 1/(3·600³)`. -/
lemma tail_rpow_four :
    (∑' k : ℕ, (1:ℝ)/(((k + 601:ℕ)):ℝ)^4) ≤ 1/(3*(600:ℝ)^3) := by
  have h := (zeta_tail (k := 4) (N := 600) (by norm_num) (by norm_num)).2
  have h2 : (1:ℝ)/(((((4:ℕ)):ℝ)-1) * ((600:ℕ):ℝ)^(4-1)) = 1/(3*(600:ℝ)^3) := by norm_num
  rw [h2] at h
  exact h

/-- Summability of the shifted `Gind` tail. -/
lemma summable_Gind_tail : Summable (fun k : ℕ => Gind (k + 601)) :=
  (summable_nat_add_iff 601).mpr summable_Gind

/-- The `p > 600` tail is at most `(2/3)·∑_{n>600} n⁻⁴ ≤ (2/3)/(3·600³)`. -/
lemma tail_Gind :
    (∑' k : ℕ, Gind (k + 601)) ≤ (2/3) * (1/(3*(600:ℝ)^3)) := by
  have hsumm0 : Summable (fun i : ℕ => (1:ℝ)/(((i + 601:ℕ)):ℝ)^4) :=
    (summable_nat_add_iff (f := fun m : ℕ => (1:ℝ)/(m:ℝ)^4) 601).mpr
      (summable_zetaR (k := 4) (by norm_num))
  have h1 : Summable (fun k : ℕ => (2/3) * (1/(((k + 601:ℕ)):ℝ)^4)) :=
    hsumm0.mul_left (2/3)
  have h2 : ∀ k : ℕ, Gind (k + 601) ≤ (2/3) * (1/(((k + 601:ℕ)):ℝ)^4) :=
    fun k => Gind_le (k + 601)
  have h3 := Summable.tsum_le_tsum h2 summable_Gind_tail h1
  have h4 : (∑' k : ℕ, (2/3) * (1/(((k + 601:ℕ)):ℝ)^4))
      = (2/3) * ∑' k : ℕ, (1/(((k + 601:ℕ)):ℝ)^4) := tsum_mul_left
  rw [h4] at h3
  have h5 := tail_rpow_four
  linarith

/-! ### Numerics -/

/-- Numerical size of the `x⁶¹` slack over the 109 primes. -/
lemma slack_61 : (109 : ℝ) * (500 * (1/2)^61) ≤ 0.000000000000024 := by norm_num

/-- The `p > 600` tail, numerically. -/
lemma ptail_num : (2/3) * (1/(3*(600:ℝ)^3)) ≤ 0.000000001029 := by norm_num

/-- The enclosure of `Γ = ∑_p G(1/p)`. -/
theorem Gamma_bounds :
    (0.026473930950 : ℝ) ≤ ∑' p : Nat.Primes, Gfun (1/(p:ℝ)) ∧
      (∑' p : Nat.Primes, Gfun (1/(p:ℝ))) ≤ 0.026473931981 := by
  rw [tsum_primes_Gind]
  have hsplit := summable_Gind.sum_add_tsum_nat_add 601
  have hhead := sum_Gind_head
  have htail0 : (0:ℝ) ≤ ∑' k : ℕ, Gind (k + 601) := tsum_nonneg (fun k => Gind_nonneg _)
  -- lower bound: the box
  have hlow : (0.026473930950 : ℝ) ≤ ∑ p ∈ primesF, Gfun (1/(p:ℝ)) := by
    have hcast : ((gBox : ℕ) : ℝ)/D = ∑ p ∈ primesF, ((boxNumP p : ℕ) : ℝ)/D := by
      rw [gBox, Nat.cast_sum, Finset.sum_div]
    have hle : ∑ p ∈ primesF, ((boxNumP p : ℕ) : ℝ)/D
        ≤ ∑ p ∈ primesF, Gfun (1/(p:ℝ)) := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hpP : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have h2 : (1/(p:ℝ)) ≤ 1/2 := inv_prime_le_half ⟨p, hpP⟩
      exact le_trans (boxX_lower p hpP.pos) (boxX_le_Gfun (by positivity) h2)
    have hg : (0.026473930950 : ℝ) ≤ ((gBox : ℕ) : ℝ)/D := by
      rw [gBox_val]
      norm_num [D]
    linarith
  -- upper bound: the box, the `x⁶¹` slack, and the prime tail
  have hup : ∑ p ∈ primesF, Gfun (1/(p:ℝ)) ≤ 0.026473930951 := by
    have hle : ∑ p ∈ primesF, Gfun (1/(p:ℝ))
        ≤ ∑ p ∈ primesF, (((boxNumU p : ℕ) : ℝ)/D + 500 * (1/2)^61) := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hpP : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have h2 : (1/(p:ℝ)) ≤ 1/2 := inv_prime_le_half ⟨p, hpP⟩
      have h3 := Gfun_le_box (x := 1/(p:ℝ)) (by positivity) h2
      have h4 : boxX (1/(p:ℝ)) ≤ ((boxNumU p : ℕ) : ℝ)/D := boxX_upper p hpP.pos
      have h5 : 500 * (1/(p:ℝ))^61 ≤ 500 * (1/2)^61 := by
        have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hpP.two_le
        have h6 : (1/(p:ℝ))^61 ≤ (1/2)^61 := by
          apply pow_le_pow_left₀ (by positivity)
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        linarith
      linarith
    have hcast : ∑ p ∈ primesF, (((boxNumU p : ℕ) : ℝ)/D + 500 * (1/2)^61)
        = ((gBoxU : ℕ) : ℝ)/D + (109 : ℝ) * (500 * (1/2)^61) := by
      rw [Finset.sum_add_distrib, gBoxU, Nat.cast_sum, Finset.sum_div]
      rw [Finset.sum_const, primesF_card, nsmul_eq_mul, Nat.cast_ofNat]
    have hnum : ((gBoxU : ℕ) : ℝ)/D + (109 : ℝ) * (500 * (1/2)^61) ≤ 0.026473930951 := by
      rw [gBoxU_val]
      norm_num [D]
    linarith
  constructor
  · linarith [hsplit, hhead, hlow, htail0]
  · have ht : (∑' k : ℕ, Gind (k + 601)) ≤ 0.000000001029 :=
      le_trans tail_Gind ptail_num
    linarith [hsplit, hhead, hup, ht]

end M0Cert

/-! ## 8. Numerics V: the enclosure of `S = ∑_k log ζ(k)/k` -/

open Nat

namespace M0Cert

/-! ### Fixed point values of `ζ(k)` -/

set_option maxHeartbeats 0 in
lemma sAk_val_3 : sAk 3 1000 = 120205640365934428060 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_4 : sAk 4 180 = 108232317702975213744 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_5 : sAk 5 64 = 103692774070180775727 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_6 : sAk 6 32 = 101734305647510726995 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_7 : sAk 7 20 = 100834927514566261788 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_8 : sAk 8 14 = 100407735514951514692 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_9 : sAk 9 10 = 100200839200240865450 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_10 : sAk 10 8 = 100099457467175227370 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_11 : sAk 11 8 = 100049418855635915878 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_12 : sAk 12 8 = 100024608654826112332 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_13 : sAk 13 8 = 100012271334704126717 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_14 : sAk 14 8 = 100006124813500117696 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_15 : sAk 15 8 = 100003058823630082949 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_16 : sAk 16 8 = 100001528225940798281 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_17 : sAk 17 8 = 100000763719763782718 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_18 : sAk 18 8 = 100000381729326499193 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_19 : sAk 19 8 = 100000190821271655304 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_20 : sAk 20 8 = 100000095396203387268 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_21 : sAk 21 8 = 100000047693298678776 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_22 : sAk 22 8 = 100000023845050272770 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_23 : sAk 23 8 = 100000011921992596528 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_24 : sAk 24 8 = 100000005960818905124 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_25 : sAk 25 8 = 100000002980350351462 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_26 : sAk 26 8 = 100000001490155482834 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_27 : sAk 27 8 = 100000000745071178982 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_28 : sAk 28 8 = 100000000372533402477 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_29 : sAk 29 8 = 100000000186265972349 := by decide
set_option maxHeartbeats 0 in
lemma sAk_val_30 : sAk 30 8 = 100000000093132743240 := by decide

/-! ### The `ζ(k)` literals -/

lemma zeta_lo_2 : (1.64493406684 : ℝ) ≤ zetaR 2 := by linarith [zeta_two_lower]

lemma zeta_hi_2 : zetaR 2 ≤ (1.64493406686 : ℝ) := by linarith [zeta_two_upper]

lemma zeta_lo_3 : (1.202056902660842283 : ℝ) ≤ zetaR 3 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 3) (N := 1000) (by norm_num) (by norm_num)
  rw [sAk_val_3] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_3 : zetaR 3 ≤ (1.2020569036593442906 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 3) (N := 1000) (by norm_num) (by norm_num)
  rw [sAk_val_3] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_4 : (1.0823232332435620379 : ℝ) ≤ zetaR 4 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 4) (N := 180) (by norm_num) (by norm_num)
  rw [sAk_val_4] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_4 : zetaR 4 ≤ (1.0823232341856734927 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 4) (N := 180) (by norm_num) (by norm_num)
  rw [sAk_val_4] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_5 : (1.0369277547069196231 : ℝ) ≤ zetaR 5 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 5) (N := 64) (by norm_num) (by norm_num)
  rw [sAk_val_5] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_5 : zetaR 5 ≤ (1.0369277556029689518 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 5) (N := 64) (by norm_num) (by norm_num)
  rw [sAk_val_5] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_6 : (1.0173430615855708342 : ℝ) ≤ zetaR 6 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 6) (N := 32) (by norm_num) (by norm_num)
  rw [sAk_val_6] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_6 : zetaR 6 ≤ (1.0173430624355717479 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 6) (N := 32) (by norm_num) (by norm_num)
  rw [sAk_val_6] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_7 : (1.0083492770889318799 : ℝ) ≤ zetaR 7 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 7) (N := 20) (by norm_num) (by norm_num)
  rw [sAk_val_7] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_7 : zetaR 7 ≤ (1.0083492777498292848 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 7) (N := 20) (by norm_num) (by norm_num)
  rw [sAk_val_7] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_8 : (1.004077355985624625 : ℝ) ≤ zetaR 8 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 8) (N := 14) (by norm_num) (by norm_num)
  rw [sAk_val_8] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_8 : zetaR 8 ≤ (1.004077356504722378 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 8) (N := 14) (by norm_num) (by norm_num)
  rw [sAk_val_8] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_9 : (1.0020083925855428797 : ℝ) ≤ zetaR 9 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 9) (N := 10) (by norm_num) (by norm_num)
  rw [sAk_val_9] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_9 : zetaR 9 ≤ (1.0020083932524086546 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 9) (N := 10) (by norm_num) (by norm_num)
  rw [sAk_val_9] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_10 : (1.0009945749585494727 : ℝ) ≤ zetaR 10 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 10) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_10] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_10 : zetaR 10 ≤ (1.0009945754995945624 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 10) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_10] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_11 : (1.0004941885850388786 : ℝ) ≤ zetaR 11 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 11) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_11] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_11 : zetaR 11 ≤ (1.0004941886494914164 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 11) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_11] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_12 : (1.0002460865511580647 : ℝ) ≤ zetaR 12 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 12) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_12] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_12 : zetaR 12 ≤ (1.0002460865588443345 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 12) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_12] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_13 : (1.000122713347336326 : ℝ) ≤ zetaR 13 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 13) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_13] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_13 : zetaR 13 ≤ (1.0001227133482539269 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 13) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_13] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_14 : (1.0000612481350314394 : ℝ) ≤ zetaR 14 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 14) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_14] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_14 : zetaR 14 ≤ (1.0000612481351410994 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 14) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_14] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_15 : (1.0000305882363039518 : ℝ) ≤ zetaR 15 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 15) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_15] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_15 : zetaR 15 ≤ (1.0000305882363170706 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 15) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_15] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_16 : (1.0000152822594083066 : ℝ) ≤ zetaR 16 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 16) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_16] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_16 : zetaR 16 ≤ (1.0000152822594098777 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 16) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_16] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_17 : (1.0000076371976378608 : ℝ) ≤ zetaR 17 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 17) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_17] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_17 : zetaR 17 ≤ (1.0000076371976380494 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 17) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_17] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_18 : (1.0000038172932649954 : ℝ) ≤ zetaR 18 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 18) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_18] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_18 : zetaR 18 ≤ (1.0000038172932650182 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 18) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_18] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_19 : (1.0000019082127165534 : ℝ) ≤ zetaR 19 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 19) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_19] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_19 : zetaR 19 ≤ (1.0000019082127165563 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 19) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_19] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_20 : (1.0000009539620338727 : ℝ) ≤ zetaR 20 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 20) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_20] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_20 : zetaR 20 ≤ (1.0000009539620338732 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 20) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_20] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_21 : (1.0000004769329867877 : ℝ) ≤ zetaR 21 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 21) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_21] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_21 : zetaR 21 ≤ (1.0000004769329867879 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 21) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_21] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_22 : (1.0000002384505027276 : ℝ) ≤ zetaR 22 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 22) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_22] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_22 : zetaR 22 ≤ (1.0000002384505027278 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 22) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_22] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_23 : (1.0000001192199259652 : ℝ) ≤ zetaR 23 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 23) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_23] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_23 : zetaR 23 ≤ (1.0000001192199259654 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 23) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_23] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_24 : (1.0000000596081890512 : ℝ) ≤ zetaR 24 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 24) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_24] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_24 : zetaR 24 ≤ (1.0000000596081890514 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 24) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_24] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_25 : (1.0000000298035035146 : ℝ) ≤ zetaR 25 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 25) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_25] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_25 : zetaR 25 ≤ (1.0000000298035035148 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 25) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_25] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_26 : (1.0000000149015548283 : ℝ) ≤ zetaR 26 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 26) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_26] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_26 : zetaR 26 ≤ (1.0000000149015548285 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 26) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_26] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_27 : (1.0000000074507117898 : ℝ) ≤ zetaR 27 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 27) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_27] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_27 : zetaR 27 ≤ (1.00000000745071179 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 27) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_27] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_28 : (1.0000000037253340247 : ℝ) ≤ zetaR 28 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 28) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_28] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_28 : zetaR 28 ≤ (1.0000000037253340249 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 28) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_28] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_29 : (1.0000000018626597234 : ℝ) ≤ zetaR 29 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 29) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_29] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_29 : zetaR 29 ≤ (1.0000000018626597236 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 29) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_29] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_lo_30 : (1.0000000009313274324 : ℝ) ≤ zetaR 30 := by
  obtain ⟨h, _⟩ := zeta_enclosure (k := 30) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_30] at h
  norm_num [D] at h ⊢
  linarith

lemma zeta_hi_30 : zetaR 30 ≤ (1.0000000009313274325 : ℝ) := by
  obtain ⟨_, h⟩ := zeta_enclosure (k := 30) (N := 8) (by norm_num) (by norm_num)
  rw [sAk_val_30] at h
  norm_num [D] at h ⊢
  linarith

/-! ### `log ζ(k)` -/

lemma logzeta_2 : (0.49770030236 : ℝ) ≤ Real.log (zetaR 2) ∧
    Real.log (zetaR 2) ≤ (0.49770030258 : ℝ) := by
  have hup : Real.exp (0.49770030236 : ℝ) ≤ (1.64493406684 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.49770030236 : ℝ)) (by norm_num) (by norm_num)
      (n := 13) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 13, (0.49770030236 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.49770030236 : ℝ)^13 * ((13 : ℝ)+1) / (((Nat.factorial 13 : ℕ) : ℝ) * (13 : ℝ))
        ≤ (1.64493406684 : ℝ) := by norm_num
    linarith
  have hdn : (1.64493406686 : ℝ) ≤ Real.exp (0.49770030258 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.49770030258 : ℝ)) (by norm_num) (by norm_num)
      (n := 13) (by norm_num)
    have h2 : (1.64493406686 : ℝ) ≤ (∑ m ∈ Finset.range 13, (0.49770030258 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.49770030258 : ℝ)^13 * ((13 : ℝ)+1) / (((Nat.factorial 13 : ℕ) : ℝ) * (13 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.64493406684 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_2)
  · have hz : (0:ℝ) < (1.64493406686 : ℝ) := by linarith [zeta_lo_2]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_2]) zeta_hi_2

lemma logzeta_3 : (0.18403417487 : ℝ) ≤ Real.log (zetaR 3) ∧
    Real.log (zetaR 3) ≤ (0.18403417591 : ℝ) := by
  have hup : Real.exp (0.18403417487 : ℝ) ≤ (1.202056902660842283 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.18403417487 : ℝ)) (by norm_num) (by norm_num)
      (n := 10) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 10, (0.18403417487 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.18403417487 : ℝ)^10 * ((10 : ℝ)+1) / (((Nat.factorial 10 : ℕ) : ℝ) * (10 : ℝ))
        ≤ (1.202056902660842283 : ℝ) := by norm_num
    linarith
  have hdn : (1.2020569036593442906 : ℝ) ≤ Real.exp (0.18403417591 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.18403417591 : ℝ)) (by norm_num) (by norm_num)
      (n := 10) (by norm_num)
    have h2 : (1.2020569036593442906 : ℝ) ≤ (∑ m ∈ Finset.range 10, (0.18403417591 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.18403417591 : ℝ)^10 * ((10 : ℝ)+1) / (((Nat.factorial 10 : ℕ) : ℝ) * (10 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.202056902660842283 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_3)
  · have hz : (0:ℝ) < (1.2020569036593442906 : ℝ) := by linarith [zeta_lo_3]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_3]) zeta_hi_3

lemma logzeta_4 : (0.07910987253 : ℝ) ≤ Real.log (zetaR 4) ∧
    Real.log (zetaR 4) ≤ (0.07910987361 : ℝ) := by
  have hup : Real.exp (0.07910987253 : ℝ) ≤ (1.0823232332435620379 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.07910987253 : ℝ)) (by norm_num) (by norm_num)
      (n := 8) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 8, (0.07910987253 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.07910987253 : ℝ)^8 * ((8 : ℝ)+1) / (((Nat.factorial 8 : ℕ) : ℝ) * (8 : ℝ))
        ≤ (1.0823232332435620379 : ℝ) := by norm_num
    linarith
  have hdn : (1.0823232341856734927 : ℝ) ≤ Real.exp (0.07910987361 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.07910987361 : ℝ)) (by norm_num) (by norm_num)
      (n := 8) (by norm_num)
    have h2 : (1.0823232341856734927 : ℝ) ≤ (∑ m ∈ Finset.range 8, (0.07910987361 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.07910987361 : ℝ)^8 * ((8 : ℝ)+1) / (((Nat.factorial 8 : ℕ) : ℝ) * (8 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0823232332435620379 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_4)
  · have hz : (0:ℝ) < (1.0823232341856734927 : ℝ) := by linarith [zeta_lo_4]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_4]) zeta_hi_4

lemma logzeta_5 : (0.03626225912 : ℝ) ≤ Real.log (zetaR 5) ∧
    Real.log (zetaR 5) ≤ (0.0362622602 : ℝ) := by
  have hup : Real.exp (0.03626225912 : ℝ) ≤ (1.0369277547069196231 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.03626225912 : ℝ)) (by norm_num) (by norm_num)
      (n := 7) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 7, (0.03626225912 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.03626225912 : ℝ)^7 * ((7 : ℝ)+1) / (((Nat.factorial 7 : ℕ) : ℝ) * (7 : ℝ))
        ≤ (1.0369277547069196231 : ℝ) := by norm_num
    linarith
  have hdn : (1.0369277556029689518 : ℝ) ≤ Real.exp (0.0362622602 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.0362622602 : ℝ)) (by norm_num) (by norm_num)
      (n := 7) (by norm_num)
    have h2 : (1.0369277556029689518 : ℝ) ≤ (∑ m ∈ Finset.range 7, (0.0362622602 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.0362622602 : ℝ)^7 * ((7 : ℝ)+1) / (((Nat.factorial 7 : ℕ) : ℝ) * (7 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0369277547069196231 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_5)
  · have hz : (0:ℝ) < (1.0369277556029689518 : ℝ) := by linarith [zeta_lo_5]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_5]) zeta_hi_5

lemma logzeta_6 : (0.01719438711 : ℝ) ≤ Real.log (zetaR 6) ∧
    Real.log (zetaR 6) ≤ (0.01719438815 : ℝ) := by
  have hup : Real.exp (0.01719438711 : ℝ) ≤ (1.0173430615855708342 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.01719438711 : ℝ)) (by norm_num) (by norm_num)
      (n := 6) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 6, (0.01719438711 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.01719438711 : ℝ)^6 * ((6 : ℝ)+1) / (((Nat.factorial 6 : ℕ) : ℝ) * (6 : ℝ))
        ≤ (1.0173430615855708342 : ℝ) := by norm_num
    linarith
  have hdn : (1.0173430624355717479 : ℝ) ≤ Real.exp (0.01719438815 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.01719438815 : ℝ)) (by norm_num) (by norm_num)
      (n := 6) (by norm_num)
    have h2 : (1.0173430624355717479 : ℝ) ≤ (∑ m ∈ Finset.range 6, (0.01719438815 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.01719438815 : ℝ)^6 * ((6 : ℝ)+1) / (((Nat.factorial 6 : ℕ) : ℝ) * (6 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0173430615855708342 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_6)
  · have hz : (0:ℝ) < (1.0173430624355717479 : ℝ) := by linarith [zeta_lo_6]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_6]) zeta_hi_6

lemma logzeta_7 : (0.00831461457 : ℝ) ≤ Real.log (zetaR 7) ∧
    Real.log (zetaR 7) ≤ (0.00831461544 : ℝ) := by
  have hup : Real.exp (0.00831461457 : ℝ) ≤ (1.0083492770889318799 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00831461457 : ℝ)) (by norm_num) (by norm_num)
      (n := 6) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 6, (0.00831461457 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00831461457 : ℝ)^6 * ((6 : ℝ)+1) / (((Nat.factorial 6 : ℕ) : ℝ) * (6 : ℝ))
        ≤ (1.0083492770889318799 : ℝ) := by norm_num
    linarith
  have hdn : (1.0083492777498292848 : ℝ) ≤ Real.exp (0.00831461544 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00831461544 : ℝ)) (by norm_num) (by norm_num)
      (n := 6) (by norm_num)
    have h2 : (1.0083492777498292848 : ℝ) ≤ (∑ m ∈ Finset.range 6, (0.00831461544 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00831461544 : ℝ)^6 * ((6 : ℝ)+1) / (((Nat.factorial 6 : ℕ) : ℝ) * (6 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0083492770889318799 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_7)
  · have hz : (0:ℝ) < (1.0083492777498292848 : ℝ) := by linarith [zeta_lo_7]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_7]) zeta_hi_7

lemma logzeta_8 : (0.00406906599 : ℝ) ≤ Real.log (zetaR 8) ∧
    Real.log (zetaR 8) ≤ (0.00406906672 : ℝ) := by
  have hup : Real.exp (0.00406906599 : ℝ) ≤ (1.004077355985624625 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00406906599 : ℝ)) (by norm_num) (by norm_num)
      (n := 5) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 5, (0.00406906599 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00406906599 : ℝ)^5 * ((5 : ℝ)+1) / (((Nat.factorial 5 : ℕ) : ℝ) * (5 : ℝ))
        ≤ (1.004077355985624625 : ℝ) := by norm_num
    linarith
  have hdn : (1.004077356504722378 : ℝ) ≤ Real.exp (0.00406906672 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00406906672 : ℝ)) (by norm_num) (by norm_num)
      (n := 5) (by norm_num)
    have h2 : (1.004077356504722378 : ℝ) ≤ (∑ m ∈ Finset.range 5, (0.00406906672 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00406906672 : ℝ)^5 * ((5 : ℝ)+1) / (((Nat.factorial 5 : ℕ) : ℝ) * (5 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.004077355985624625 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_8)
  · have hz : (0:ℝ) < (1.004077356504722378 : ℝ) := by linarith [zeta_lo_8]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_8]) zeta_hi_8

lemma logzeta_9 : (0.00200637836 : ℝ) ≤ Real.log (zetaR 9) ∧
    Real.log (zetaR 9) ≤ (0.00200637923 : ℝ) := by
  have hup : Real.exp (0.00200637836 : ℝ) ≤ (1.0020083925855428797 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00200637836 : ℝ)) (by norm_num) (by norm_num)
      (n := 5) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 5, (0.00200637836 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00200637836 : ℝ)^5 * ((5 : ℝ)+1) / (((Nat.factorial 5 : ℕ) : ℝ) * (5 : ℝ))
        ≤ (1.0020083925855428797 : ℝ) := by norm_num
    linarith
  have hdn : (1.0020083932524086546 : ℝ) ≤ Real.exp (0.00200637923 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00200637923 : ℝ)) (by norm_num) (by norm_num)
      (n := 5) (by norm_num)
    have h2 : (1.0020083932524086546 : ℝ) ≤ (∑ m ∈ Finset.range 5, (0.00200637923 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00200637923 : ℝ)^5 * ((5 : ℝ)+1) / (((Nat.factorial 5 : ℕ) : ℝ) * (5 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0020083925855428797 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_9)
  · have hz : (0:ℝ) < (1.0020083932524086546 : ℝ) := by linarith [zeta_lo_9]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_9]) zeta_hi_9

lemma logzeta_10 : (0.00099408059 : ℝ) ≤ Real.log (zetaR 10) ∧
    Real.log (zetaR 10) ≤ (0.00099408134 : ℝ) := by
  have hup : Real.exp (0.00099408059 : ℝ) ≤ (1.0009945749585494727 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00099408059 : ℝ)) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 4, (0.00099408059 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00099408059 : ℝ)^4 * ((4 : ℝ)+1) / (((Nat.factorial 4 : ℕ) : ℝ) * (4 : ℝ))
        ≤ (1.0009945749585494727 : ℝ) := by norm_num
    linarith
  have hdn : (1.0009945754995945624 : ℝ) ≤ Real.exp (0.00099408134 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00099408134 : ℝ)) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)
    have h2 : (1.0009945754995945624 : ℝ) ≤ (∑ m ∈ Finset.range 4, (0.00099408134 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00099408134 : ℝ)^4 * ((4 : ℝ)+1) / (((Nat.factorial 4 : ℕ) : ℝ) * (4 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0009945749585494727 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_10)
  · have hz : (0:ℝ) < (1.0009945754995945624 : ℝ) := by linarith [zeta_lo_10]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_10]) zeta_hi_10

lemma logzeta_11 : (0.00049406641 : ℝ) ≤ Real.log (zetaR 11) ∧
    Real.log (zetaR 11) ≤ (0.00049406668 : ℝ) := by
  have hup : Real.exp (0.00049406641 : ℝ) ≤ (1.0004941885850388786 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00049406641 : ℝ)) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 4, (0.00049406641 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00049406641 : ℝ)^4 * ((4 : ℝ)+1) / (((Nat.factorial 4 : ℕ) : ℝ) * (4 : ℝ))
        ≤ (1.0004941885850388786 : ℝ) := by norm_num
    linarith
  have hdn : (1.0004941886494914164 : ℝ) ≤ Real.exp (0.00049406668 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00049406668 : ℝ)) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)
    have h2 : (1.0004941886494914164 : ℝ) ≤ (∑ m ∈ Finset.range 4, (0.00049406668 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00049406668 : ℝ)^4 * ((4 : ℝ)+1) / (((Nat.factorial 4 : ℕ) : ℝ) * (4 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0004941885850388786 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_11)
  · have hz : (0:ℝ) < (1.0004941886494914164 : ℝ) := by linarith [zeta_lo_11]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_11]) zeta_hi_11

lemma logzeta_12 : (0.00024605617 : ℝ) ≤ Real.log (zetaR 12) ∧
    Real.log (zetaR 12) ≤ (0.00024605639 : ℝ) := by
  have hup : Real.exp (0.00024605617 : ℝ) ≤ (1.0002460865511580647 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00024605617 : ℝ)) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 4, (0.00024605617 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00024605617 : ℝ)^4 * ((4 : ℝ)+1) / (((Nat.factorial 4 : ℕ) : ℝ) * (4 : ℝ))
        ≤ (1.0002460865511580647 : ℝ) := by norm_num
    linarith
  have hdn : (1.0002460865588443345 : ℝ) ≤ Real.exp (0.00024605639 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00024605639 : ℝ)) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)
    have h2 : (1.0002460865588443345 : ℝ) ≤ (∑ m ∈ Finset.range 4, (0.00024605639 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00024605639 : ℝ)^4 * ((4 : ℝ)+1) / (((Nat.factorial 4 : ℕ) : ℝ) * (4 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0002460865511580647 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_12)
  · have hz : (0:ℝ) < (1.0002460865588443345 : ℝ) := by linarith [zeta_lo_12]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_12]) zeta_hi_12

lemma logzeta_13 : (0.00012270571 : ℝ) ≤ Real.log (zetaR 13) ∧
    Real.log (zetaR 13) ≤ (0.00012270592 : ℝ) := by
  have hup : Real.exp (0.00012270571 : ℝ) ≤ (1.000122713347336326 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00012270571 : ℝ)) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 4, (0.00012270571 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00012270571 : ℝ)^4 * ((4 : ℝ)+1) / (((Nat.factorial 4 : ℕ) : ℝ) * (4 : ℝ))
        ≤ (1.000122713347336326 : ℝ) := by norm_num
    linarith
  have hdn : (1.0001227133482539269 : ℝ) ≤ Real.exp (0.00012270592 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00012270592 : ℝ)) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)
    have h2 : (1.0001227133482539269 : ℝ) ≤ (∑ m ∈ Finset.range 4, (0.00012270592 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00012270592 : ℝ)^4 * ((4 : ℝ)+1) / (((Nat.factorial 4 : ℕ) : ℝ) * (4 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.000122713347336326 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_13)
  · have hz : (0:ℝ) < (1.0001227133482539269 : ℝ) := by linarith [zeta_lo_13]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_13]) zeta_hi_13

lemma logzeta_14 : (0.00006124615 : ℝ) ≤ Real.log (zetaR 14) ∧
    Real.log (zetaR 14) ≤ (0.00006124636 : ℝ) := by
  have hup : Real.exp (0.00006124615 : ℝ) ≤ (1.0000612481350314394 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00006124615 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 3, (0.00006124615 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00006124615 : ℝ)^3 * ((3 : ℝ)+1) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℝ))
        ≤ (1.0000612481350314394 : ℝ) := by norm_num
    linarith
  have hdn : (1.0000612481351410994 : ℝ) ≤ Real.exp (0.00006124636 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00006124636 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h2 : (1.0000612481351410994 : ℝ) ≤ (∑ m ∈ Finset.range 3, (0.00006124636 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00006124636 : ℝ)^3 * ((3 : ℝ)+1) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000612481350314394 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_14)
  · have hz : (0:ℝ) < (1.0000612481351410994 : ℝ) := by linarith [zeta_lo_14]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_14]) zeta_hi_14

lemma logzeta_15 : (0.00003058766 : ℝ) ≤ Real.log (zetaR 15) ∧
    Real.log (zetaR 15) ≤ (0.00003058787 : ℝ) := by
  have hup : Real.exp (0.00003058766 : ℝ) ≤ (1.0000305882363039518 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00003058766 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 3, (0.00003058766 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00003058766 : ℝ)^3 * ((3 : ℝ)+1) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℝ))
        ≤ (1.0000305882363039518 : ℝ) := by norm_num
    linarith
  have hdn : (1.0000305882363170706 : ℝ) ≤ Real.exp (0.00003058787 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00003058787 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h2 : (1.0000305882363170706 : ℝ) ≤ (∑ m ∈ Finset.range 3, (0.00003058787 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00003058787 : ℝ)^3 * ((3 : ℝ)+1) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000305882363039518 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_15)
  · have hz : (0:ℝ) < (1.0000305882363170706 : ℝ) := by linarith [zeta_lo_15]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_15]) zeta_hi_15

lemma logzeta_16 : (0.00001528204 : ℝ) ≤ Real.log (zetaR 16) ∧
    Real.log (zetaR 16) ≤ (0.00001528225 : ℝ) := by
  have hup : Real.exp (0.00001528204 : ℝ) ≤ (1.0000152822594083066 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00001528204 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 3, (0.00001528204 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00001528204 : ℝ)^3 * ((3 : ℝ)+1) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℝ))
        ≤ (1.0000152822594083066 : ℝ) := by norm_num
    linarith
  have hdn : (1.0000152822594098777 : ℝ) ≤ Real.exp (0.00001528225 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00001528225 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h2 : (1.0000152822594098777 : ℝ) ≤ (∑ m ∈ Finset.range 3, (0.00001528225 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00001528225 : ℝ)^3 * ((3 : ℝ)+1) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000152822594083066 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_16)
  · have hz : (0:ℝ) < (1.0000152822594098777 : ℝ) := by linarith [zeta_lo_16]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_16]) zeta_hi_16

lemma logzeta_17 : (0.00000763706 : ℝ) ≤ Real.log (zetaR 17) ∧
    Real.log (zetaR 17) ≤ (0.00000763727 : ℝ) := by
  have hup : Real.exp (0.00000763706 : ℝ) ≤ (1.0000076371976378608 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00000763706 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 3, (0.00000763706 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00000763706 : ℝ)^3 * ((3 : ℝ)+1) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℝ))
        ≤ (1.0000076371976378608 : ℝ) := by norm_num
    linarith
  have hdn : (1.0000076371976380494 : ℝ) ≤ Real.exp (0.00000763727 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00000763727 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h2 : (1.0000076371976380494 : ℝ) ≤ (∑ m ∈ Finset.range 3, (0.00000763727 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00000763727 : ℝ)^3 * ((3 : ℝ)+1) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000076371976378608 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_17)
  · have hz : (0:ℝ) < (1.0000076371976380494 : ℝ) := by linarith [zeta_lo_17]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_17]) zeta_hi_17

lemma logzeta_18 : (0.00000381718 : ℝ) ≤ Real.log (zetaR 18) ∧
    Real.log (zetaR 18) ≤ (0.00000381739 : ℝ) := by
  have hup : Real.exp (0.00000381718 : ℝ) ≤ (1.0000038172932649954 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00000381718 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 3, (0.00000381718 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00000381718 : ℝ)^3 * ((3 : ℝ)+1) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℝ))
        ≤ (1.0000038172932649954 : ℝ) := by norm_num
    linarith
  have hdn : (1.0000038172932650182 : ℝ) ≤ Real.exp (0.00000381739 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00000381739 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h2 : (1.0000038172932650182 : ℝ) ≤ (∑ m ∈ Finset.range 3, (0.00000381739 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00000381739 : ℝ)^3 * ((3 : ℝ)+1) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000038172932649954 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_18)
  · have hz : (0:ℝ) < (1.0000038172932650182 : ℝ) := by linarith [zeta_lo_18]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_18]) zeta_hi_18

lemma logzeta_19 : (0.00000190811 : ℝ) ≤ Real.log (zetaR 19) ∧
    Real.log (zetaR 19) ≤ (0.00000190832 : ℝ) := by
  have hup : Real.exp (0.00000190811 : ℝ) ≤ (1.0000019082127165534 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00000190811 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 3, (0.00000190811 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00000190811 : ℝ)^3 * ((3 : ℝ)+1) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℝ))
        ≤ (1.0000019082127165534 : ℝ) := by norm_num
    linarith
  have hdn : (1.0000019082127165563 : ℝ) ≤ Real.exp (0.00000190832 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00000190832 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h2 : (1.0000019082127165563 : ℝ) ≤ (∑ m ∈ Finset.range 3, (0.00000190832 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00000190832 : ℝ)^3 * ((3 : ℝ)+1) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000019082127165534 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_19)
  · have hz : (0:ℝ) < (1.0000019082127165563 : ℝ) := by linarith [zeta_lo_19]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_19]) zeta_hi_19

lemma logzeta_20 : (0.00000095386 : ℝ) ≤ Real.log (zetaR 20) ∧
    Real.log (zetaR 20) ≤ (0.00000095407 : ℝ) := by
  have hup : Real.exp (0.00000095386 : ℝ) ≤ (1.0000009539620338727 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00000095386 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 3, (0.00000095386 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00000095386 : ℝ)^3 * ((3 : ℝ)+1) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℝ))
        ≤ (1.0000009539620338727 : ℝ) := by norm_num
    linarith
  have hdn : (1.0000009539620338732 : ℝ) ≤ Real.exp (0.00000095407 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00000095407 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h2 : (1.0000009539620338732 : ℝ) ≤ (∑ m ∈ Finset.range 3, (0.00000095407 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00000095407 : ℝ)^3 * ((3 : ℝ)+1) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000009539620338727 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_20)
  · have hz : (0:ℝ) < (1.0000009539620338732 : ℝ) := by linarith [zeta_lo_20]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_20]) zeta_hi_20

lemma logzeta_21 : (0.00000047683 : ℝ) ≤ Real.log (zetaR 21) ∧
    Real.log (zetaR 21) ≤ (0.00000047704 : ℝ) := by
  have hup : Real.exp (0.00000047683 : ℝ) ≤ (1.0000004769329867877 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00000047683 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 3, (0.00000047683 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00000047683 : ℝ)^3 * ((3 : ℝ)+1) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℝ))
        ≤ (1.0000004769329867877 : ℝ) := by norm_num
    linarith
  have hdn : (1.0000004769329867879 : ℝ) ≤ Real.exp (0.00000047704 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00000047704 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h2 : (1.0000004769329867879 : ℝ) ≤ (∑ m ∈ Finset.range 3, (0.00000047704 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00000047704 : ℝ)^3 * ((3 : ℝ)+1) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000004769329867877 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_21)
  · have hz : (0:ℝ) < (1.0000004769329867879 : ℝ) := by linarith [zeta_lo_21]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_21]) zeta_hi_21

lemma logzeta_22 : (0.00000023835 : ℝ) ≤ Real.log (zetaR 22) ∧
    Real.log (zetaR 22) ≤ (0.00000023856 : ℝ) := by
  have hup : Real.exp (0.00000023835 : ℝ) ≤ (1.0000002384505027276 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00000023835 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 2, (0.00000023835 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00000023835 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        ≤ (1.0000002384505027276 : ℝ) := by norm_num
    linarith
  have hdn : (1.0000002384505027278 : ℝ) ≤ Real.exp (0.00000023856 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00000023856 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (1.0000002384505027278 : ℝ) ≤ (∑ m ∈ Finset.range 2, (0.00000023856 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00000023856 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000002384505027276 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_22)
  · have hz : (0:ℝ) < (1.0000002384505027278 : ℝ) := by linarith [zeta_lo_22]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_22]) zeta_hi_22

lemma logzeta_23 : (0.00000011911 : ℝ) ≤ Real.log (zetaR 23) ∧
    Real.log (zetaR 23) ≤ (0.00000011932 : ℝ) := by
  have hup : Real.exp (0.00000011911 : ℝ) ≤ (1.0000001192199259652 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00000011911 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 2, (0.00000011911 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00000011911 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        ≤ (1.0000001192199259652 : ℝ) := by norm_num
    linarith
  have hdn : (1.0000001192199259654 : ℝ) ≤ Real.exp (0.00000011932 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00000011932 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (1.0000001192199259654 : ℝ) ≤ (∑ m ∈ Finset.range 2, (0.00000011932 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00000011932 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000001192199259652 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_23)
  · have hz : (0:ℝ) < (1.0000001192199259654 : ℝ) := by linarith [zeta_lo_23]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_23]) zeta_hi_23

lemma logzeta_24 : (0.0000000595 : ℝ) ≤ Real.log (zetaR 24) ∧
    Real.log (zetaR 24) ≤ (0.00000005971 : ℝ) := by
  have hup : Real.exp (0.0000000595 : ℝ) ≤ (1.0000000596081890512 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.0000000595 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 2, (0.0000000595 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.0000000595 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        ≤ (1.0000000596081890512 : ℝ) := by norm_num
    linarith
  have hdn : (1.0000000596081890514 : ℝ) ≤ Real.exp (0.00000005971 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00000005971 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (1.0000000596081890514 : ℝ) ≤ (∑ m ∈ Finset.range 2, (0.00000005971 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00000005971 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000000596081890512 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_24)
  · have hz : (0:ℝ) < (1.0000000596081890514 : ℝ) := by linarith [zeta_lo_24]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_24]) zeta_hi_24

lemma logzeta_25 : (0.0000000297 : ℝ) ≤ Real.log (zetaR 25) ∧
    Real.log (zetaR 25) ≤ (0.00000002991 : ℝ) := by
  have hup : Real.exp (0.0000000297 : ℝ) ≤ (1.0000000298035035146 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.0000000297 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 2, (0.0000000297 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.0000000297 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        ≤ (1.0000000298035035146 : ℝ) := by norm_num
    linarith
  have hdn : (1.0000000298035035148 : ℝ) ≤ Real.exp (0.00000002991 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00000002991 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (1.0000000298035035148 : ℝ) ≤ (∑ m ∈ Finset.range 2, (0.00000002991 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00000002991 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000000298035035146 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_25)
  · have hz : (0:ℝ) < (1.0000000298035035148 : ℝ) := by linarith [zeta_lo_25]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_25]) zeta_hi_25

lemma logzeta_26 : (0.0000000148 : ℝ) ≤ Real.log (zetaR 26) ∧
    Real.log (zetaR 26) ≤ (0.00000001501 : ℝ) := by
  have hup : Real.exp (0.0000000148 : ℝ) ≤ (1.0000000149015548283 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.0000000148 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 2, (0.0000000148 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.0000000148 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        ≤ (1.0000000149015548283 : ℝ) := by norm_num
    linarith
  have hdn : (1.0000000149015548285 : ℝ) ≤ Real.exp (0.00000001501 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00000001501 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (1.0000000149015548285 : ℝ) ≤ (∑ m ∈ Finset.range 2, (0.00000001501 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00000001501 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000000149015548283 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_26)
  · have hz : (0:ℝ) < (1.0000000149015548285 : ℝ) := by linarith [zeta_lo_26]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_26]) zeta_hi_26

lemma logzeta_27 : (0.00000000735 : ℝ) ≤ Real.log (zetaR 27) ∧
    Real.log (zetaR 27) ≤ (0.00000000756 : ℝ) := by
  have hup : Real.exp (0.00000000735 : ℝ) ≤ (1.0000000074507117898 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00000000735 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 2, (0.00000000735 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00000000735 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        ≤ (1.0000000074507117898 : ℝ) := by norm_num
    linarith
  have hdn : (1.00000000745071179 : ℝ) ≤ Real.exp (0.00000000756 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00000000756 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (1.00000000745071179 : ℝ) ≤ (∑ m ∈ Finset.range 2, (0.00000000756 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00000000756 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000000074507117898 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_27)
  · have hz : (0:ℝ) < (1.00000000745071179 : ℝ) := by linarith [zeta_lo_27]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_27]) zeta_hi_27

lemma logzeta_28 : (0.00000000362 : ℝ) ≤ Real.log (zetaR 28) ∧
    Real.log (zetaR 28) ≤ (0.00000000383 : ℝ) := by
  have hup : Real.exp (0.00000000362 : ℝ) ≤ (1.0000000037253340247 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00000000362 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 2, (0.00000000362 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00000000362 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        ≤ (1.0000000037253340247 : ℝ) := by norm_num
    linarith
  have hdn : (1.0000000037253340249 : ℝ) ≤ Real.exp (0.00000000383 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00000000383 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (1.0000000037253340249 : ℝ) ≤ (∑ m ∈ Finset.range 2, (0.00000000383 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00000000383 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000000037253340247 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_28)
  · have hz : (0:ℝ) < (1.0000000037253340249 : ℝ) := by linarith [zeta_lo_28]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_28]) zeta_hi_28

lemma logzeta_29 : (0.00000000176 : ℝ) ≤ Real.log (zetaR 29) ∧
    Real.log (zetaR 29) ≤ (0.00000000197 : ℝ) := by
  have hup : Real.exp (0.00000000176 : ℝ) ≤ (1.0000000018626597234 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00000000176 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 2, (0.00000000176 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00000000176 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        ≤ (1.0000000018626597234 : ℝ) := by norm_num
    linarith
  have hdn : (1.0000000018626597236 : ℝ) ≤ Real.exp (0.00000000197 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00000000197 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (1.0000000018626597236 : ℝ) ≤ (∑ m ∈ Finset.range 2, (0.00000000197 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00000000197 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000000018626597234 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_29)
  · have hz : (0:ℝ) < (1.0000000018626597236 : ℝ) := by linarith [zeta_lo_29]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_29]) zeta_hi_29

lemma logzeta_30 : (0.00000000083 : ℝ) ≤ Real.log (zetaR 30) ∧
    Real.log (zetaR 30) ≤ (0.00000000104 : ℝ) := by
  have hup : Real.exp (0.00000000083 : ℝ) ≤ (1.0000000009313274324 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.00000000083 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 2, (0.00000000083 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.00000000083 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        ≤ (1.0000000009313274324 : ℝ) := by norm_num
    linarith
  have hdn : (1.0000000009313274325 : ℝ) ≤ Real.exp (0.00000000104 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.00000000104 : ℝ)) (by norm_num) (by norm_num)
      (n := 2) (by norm_num)
    have h2 : (1.0000000009313274325 : ℝ) ≤ (∑ m ∈ Finset.range 2, (0.00000000104 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.00000000104 : ℝ)^2 * ((2 : ℝ)+1) / (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℝ))
        := by norm_num
    linarith
  constructor
  · have hz : (0:ℝ) < (1.0000000009313274324 : ℝ) := by norm_num
    exact le_trans ((Real.le_log_iff_exp_le hz).mpr hup) (Real.log_le_log hz zeta_lo_30)
  · have hz : (0:ℝ) < (1.0000000009313274325 : ℝ) := by linarith [zeta_lo_30]
    refine le_trans ?_ ((Real.log_le_iff_le_exp hz).mpr hdn)
    exact Real.log_le_log (by linarith [zeta_lo_30]) zeta_hi_30

lemma Sfun_head_upper :
    (∑ i ∈ Finset.range 29, (1/((i:ℝ)+2)) * Real.log (zetaR (i+2))) ≤ (0.34219238394 : ℝ) := by
  have hexp : (∑ i ∈ Finset.range 29, (1/((i:ℝ)+2)) * Real.log (zetaR (i+2)))
      = (1/2) * Real.log (zetaR 2) + (1/3) * Real.log (zetaR 3) + (1/4) * Real.log (zetaR 4) + (1/5) * Real.log (zetaR 5) + (1/6) * Real.log (zetaR 6) + (1/7) * Real.log (zetaR 7) + (1/8) * Real.log (zetaR 8) + (1/9) * Real.log (zetaR 9) + (1/10) * Real.log (zetaR 10) + (1/11) * Real.log (zetaR 11) + (1/12) * Real.log (zetaR 12) + (1/13) * Real.log (zetaR 13) + (1/14) * Real.log (zetaR 14) + (1/15) * Real.log (zetaR 15) + (1/16) * Real.log (zetaR 16) + (1/17) * Real.log (zetaR 17) + (1/18) * Real.log (zetaR 18) + (1/19) * Real.log (zetaR 19) + (1/20) * Real.log (zetaR 20) + (1/21) * Real.log (zetaR 21) + (1/22) * Real.log (zetaR 22) + (1/23) * Real.log (zetaR 23) + (1/24) * Real.log (zetaR 24) + (1/25) * Real.log (zetaR 25) + (1/26) * Real.log (zetaR 26) + (1/27) * Real.log (zetaR 27) + (1/28) * Real.log (zetaR 28) + (1/29) * Real.log (zetaR 29) + (1/30) * Real.log (zetaR 30) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  rw [hexp]
  obtain ⟨-, h2⟩ := logzeta_2
  obtain ⟨-, h3⟩ := logzeta_3
  obtain ⟨-, h4⟩ := logzeta_4
  obtain ⟨-, h5⟩ := logzeta_5
  obtain ⟨-, h6⟩ := logzeta_6
  obtain ⟨-, h7⟩ := logzeta_7
  obtain ⟨-, h8⟩ := logzeta_8
  obtain ⟨-, h9⟩ := logzeta_9
  obtain ⟨-, h10⟩ := logzeta_10
  obtain ⟨-, h11⟩ := logzeta_11
  obtain ⟨-, h12⟩ := logzeta_12
  obtain ⟨-, h13⟩ := logzeta_13
  obtain ⟨-, h14⟩ := logzeta_14
  obtain ⟨-, h15⟩ := logzeta_15
  obtain ⟨-, h16⟩ := logzeta_16
  obtain ⟨-, h17⟩ := logzeta_17
  obtain ⟨-, h18⟩ := logzeta_18
  obtain ⟨-, h19⟩ := logzeta_19
  obtain ⟨-, h20⟩ := logzeta_20
  obtain ⟨-, h21⟩ := logzeta_21
  obtain ⟨-, h22⟩ := logzeta_22
  obtain ⟨-, h23⟩ := logzeta_23
  obtain ⟨-, h24⟩ := logzeta_24
  obtain ⟨-, h25⟩ := logzeta_25
  obtain ⟨-, h26⟩ := logzeta_26
  obtain ⟨-, h27⟩ := logzeta_27
  obtain ⟨-, h28⟩ := logzeta_28
  obtain ⟨-, h29⟩ := logzeta_29
  obtain ⟨-, h30⟩ := logzeta_30
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30]

lemma Sfun_head_lower :
    (∑ i ∈ Finset.range 29, (1/((i:ℝ)+2)) * Real.log (zetaR (i+2))) ≥ (0.3421923822 : ℝ) := by
  have hexp : (∑ i ∈ Finset.range 29, (1/((i:ℝ)+2)) * Real.log (zetaR (i+2)))
      = (1/2) * Real.log (zetaR 2) + (1/3) * Real.log (zetaR 3) + (1/4) * Real.log (zetaR 4) + (1/5) * Real.log (zetaR 5) + (1/6) * Real.log (zetaR 6) + (1/7) * Real.log (zetaR 7) + (1/8) * Real.log (zetaR 8) + (1/9) * Real.log (zetaR 9) + (1/10) * Real.log (zetaR 10) + (1/11) * Real.log (zetaR 11) + (1/12) * Real.log (zetaR 12) + (1/13) * Real.log (zetaR 13) + (1/14) * Real.log (zetaR 14) + (1/15) * Real.log (zetaR 15) + (1/16) * Real.log (zetaR 16) + (1/17) * Real.log (zetaR 17) + (1/18) * Real.log (zetaR 18) + (1/19) * Real.log (zetaR 19) + (1/20) * Real.log (zetaR 20) + (1/21) * Real.log (zetaR 21) + (1/22) * Real.log (zetaR 22) + (1/23) * Real.log (zetaR 23) + (1/24) * Real.log (zetaR 24) + (1/25) * Real.log (zetaR 25) + (1/26) * Real.log (zetaR 26) + (1/27) * Real.log (zetaR 27) + (1/28) * Real.log (zetaR 28) + (1/29) * Real.log (zetaR 29) + (1/30) * Real.log (zetaR 30) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  rw [hexp]
  obtain ⟨h2, -⟩ := logzeta_2
  obtain ⟨h3, -⟩ := logzeta_3
  obtain ⟨h4, -⟩ := logzeta_4
  obtain ⟨h5, -⟩ := logzeta_5
  obtain ⟨h6, -⟩ := logzeta_6
  obtain ⟨h7, -⟩ := logzeta_7
  obtain ⟨h8, -⟩ := logzeta_8
  obtain ⟨h9, -⟩ := logzeta_9
  obtain ⟨h10, -⟩ := logzeta_10
  obtain ⟨h11, -⟩ := logzeta_11
  obtain ⟨h12, -⟩ := logzeta_12
  obtain ⟨h13, -⟩ := logzeta_13
  obtain ⟨h14, -⟩ := logzeta_14
  obtain ⟨h15, -⟩ := logzeta_15
  obtain ⟨h16, -⟩ := logzeta_16
  obtain ⟨h17, -⟩ := logzeta_17
  obtain ⟨h18, -⟩ := logzeta_18
  obtain ⟨h19, -⟩ := logzeta_19
  obtain ⟨h20, -⟩ := logzeta_20
  obtain ⟨h21, -⟩ := logzeta_21
  obtain ⟨h22, -⟩ := logzeta_22
  obtain ⟨h23, -⟩ := logzeta_23
  obtain ⟨h24, -⟩ := logzeta_24
  obtain ⟨h25, -⟩ := logzeta_25
  obtain ⟨h26, -⟩ := logzeta_26
  obtain ⟨h27, -⟩ := logzeta_27
  obtain ⟨h28, -⟩ := logzeta_28
  obtain ⟨h29, -⟩ := logzeta_29
  obtain ⟨h30, -⟩ := logzeta_30
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30]

/-! ### Summability and the tail -/

lemma one_le_zetaR {m : ℕ} (hm : 2 ≤ m) : (1:ℝ) ≤ zetaR m := by
  have h := zetaR_sub_one hm
  have h0 : (0:ℝ) ≤ ∑' n : ℕ, (1:ℝ)/(((n+2:ℕ)):ℝ)^m := tsum_nonneg (fun n => by positivity)
  linarith

lemma log_zetaR_nonneg {m : ℕ} (hm : 2 ≤ m) : 0 ≤ Real.log (zetaR m) :=
  Real.log_nonneg (one_le_zetaR hm)

lemma summable_Sfun :
    Summable (fun k : ℕ => (1/((k:ℝ)+2)) * Real.log (zetaR (k+2))) := by
  have hgeo : Summable (fun k : ℕ => (1/2:ℝ)^(k+2)) :=
    (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hgeo.mul_left (3/2))
  · exact mul_nonneg (by positivity) (log_zetaR_nonneg (by omega))
  · have h1 : (1/((k:ℝ)+2)) ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast
      linarith
    have h2 := log_zetaR_le (m := k+2) (by omega)
    have h3 : (0:ℝ) ≤ Real.log (zetaR (k+2)) := log_zetaR_nonneg (by omega)
    nlinarith [h1, h2, h3]

lemma tail_Sfun :
    (∑' k : ℕ, (1/((((k+29:ℕ)):ℝ)+2)) * Real.log (zetaR ((k+29)+2))) ≤ 0.0000000000902 := by
  have hsumm : Summable (fun k : ℕ =>
      (1/((((k+29:ℕ)):ℝ)+2)) * Real.log (zetaR ((k+29)+2))) :=
    (summable_nat_add_iff (f := fun k : ℕ => (1/((k:ℝ)+2)) * Real.log (zetaR (k+2))) 29).mpr
      summable_Sfun
  have hgeo : Summable (fun k : ℕ => (3/31:ℝ) * (1/2)^(k+31)) :=
    ((summable_nat_add_iff (f := fun m : ℕ => (3/31:ℝ) * (1/2)^m) 31).mpr
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (3/31)))
  have hcmp : ∀ k : ℕ, (1/((((k+29:ℕ)):ℝ)+2)) * Real.log (zetaR ((k+29)+2))
      ≤ (3/31:ℝ) * (1/2)^(k+31) := by
    intro k
    have hK : (((k+29:ℕ)):ℝ)+2 = (((k+31:ℕ)):ℝ) := by push_cast; ring
    have h1 : (1/((((k+29:ℕ)):ℝ)+2)) ≤ 1/31 := by
      rw [hK, div_le_div_iff₀ (by linarith) (by norm_num)]
      have : (31:ℝ) ≤ (((k+31:ℕ)):ℝ) := by
        exact_mod_cast (show (31:ℕ) ≤ k+31 by omega)
      linarith
    have h2 : (0:ℝ) ≤ Real.log (zetaR ((k+29)+2)) := log_zetaR_nonneg (by omega)
    have h3 : Real.log (zetaR ((k+29)+2)) ≤ 3 * (1/2:ℝ)^((k+29)+2) :=
      log_zetaR_le (m := (k+29)+2) (by omega)
    have h4 : (1/2:ℝ)^((k+29)+2) = (1/2)^(k+31) := by
      rw [show (k+29)+2 = k+31 by omega]
    rw [h4] at h3
    have h5 : (1/((((k+29:ℕ)):ℝ)+2)) * Real.log (zetaR ((k+29)+2))
        ≤ (1/31) * (3 * (1/2:ℝ)^(k+31)) :=
      mul_le_mul h1 h3 h2 (by norm_num)
    calc (1/((((k+29:ℕ)):ℝ)+2)) * Real.log (zetaR ((k+29)+2))
        ≤ (1/31) * (3 * (1/2:ℝ)^(k+31)) := h5
      _ = (3/31:ℝ) * (1/2)^(k+31) := by ring
  have h1 := Summable.tsum_le_tsum hcmp hsumm hgeo
  have hval : (∑' k : ℕ, (3/31:ℝ) * (1/2)^(k+31)) = (6/31:ℝ) * (1/2)^31 := by
    have hg : (∑' k : ℕ, (1/2:ℝ)^(k+31)) = 2 * (1/2)^31 := by
      rw [show (fun k : ℕ => (1/2:ℝ)^(k+31)) = (fun k : ℕ => (1/2)^31 * (1/2)^k) from
        funext (fun k => by rw [pow_add, mul_comm])]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
      norm_num
    rw [tsum_mul_left, hg]
    norm_num
  rw [hval] at h1
  have h2 : (6/31:ℝ) * (1/2)^31 ≤ 0.0000000000902 := by norm_num
  linarith

/-! ### The enclosure of `Sfun` -/

theorem Sfun_bounds :
    (0.3421923822 : ℝ) ≤ Sfun ∧ Sfun ≤ (0.34219238404 : ℝ) := by
  have hsplit := summable_Sfun.sum_add_tsum_nat_add 29
  have hhead_up := Sfun_head_upper
  have hhead_lo := Sfun_head_lower
  have htail0 : (0:ℝ) ≤ ∑' k : ℕ,
      (1/((((k+29:ℕ)):ℝ)+2)) * Real.log (zetaR ((k+29)+2)) :=
    tsum_nonneg (fun k => mul_nonneg (by positivity) (log_zetaR_nonneg (by omega)))
  have htail_up := tail_Sfun
  simp only [Sfun]
  constructor
  · linarith [hsplit, hhead_lo, htail0]
  · linarith [hsplit, hhead_up, htail_up]

end M0Cert

/-! ## 9. A sharp enclosure of `γ`, and the assembly -/

open Nat

namespace M0Cert

/-- `Real.log 2` to 12 decimals, from the Taylor brackets. -/
lemma log_two_bounds :
    (0.693147180559 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (0.693147180560 : ℝ) := by
  have hexp_lo : Real.exp (0.693147180559 : ℝ) ≤ (2 : ℝ) := by
    have h := LogBounds.exp_upper (x := (0.693147180559 : ℝ)) (by norm_num) (by norm_num)
      (n := 16) (by norm_num)
    have h2 : (∑ m ∈ Finset.range 16, (0.693147180559 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        + (0.693147180559 : ℝ)^16 * ((16 : ℝ)+1)
          / (((Nat.factorial 16 : ℕ) : ℝ) * (16 : ℝ)) ≤ (2 : ℝ) := by norm_num
    linarith
  have hexp_hi : (2 : ℝ) ≤ Real.exp (0.693147180560 : ℝ) := by
    have h := LogBounds.exp_lower (x := (0.693147180560 : ℝ)) (by norm_num) (by norm_num)
      (n := 16) (by norm_num)
    have h2 : (2 : ℝ) ≤ (∑ m ∈ Finset.range 16,
          (0.693147180560 : ℝ)^m / ((m.factorial : ℕ) : ℝ))
        - (0.693147180560 : ℝ)^16 * ((16 : ℝ)+1)
          / (((Nat.factorial 16 : ℕ) : ℝ) * (16 : ℝ)) := by norm_num
    linarith
  exact ⟨(Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mpr hexp_lo,
    (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mpr hexp_hi⟩

/-- A sharp two-sided enclosure of Euler's constant (width `2.6e-9`). -/
theorem gamma_sharp :
    (0.577215664896 : ℝ) ≤ Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant ≤ 0.577215667404 := by
  obtain ⟨hl2lo, hl2hi⟩ := log_two_bounds
  have hHlo : (9.58806797578280841239 : ℝ) ≤ (harmonic GammaCert.K : ℝ) := by
    have h := GammaCert.harmonic_bounds.1
    rw [GammaCert.A1_cast, GammaCert.D_cast] at h
    linarith
  have hHhi : (harmonic GammaCert.K : ℝ) ≤ 9.58806797578280849430 := by
    have h := GammaCert.harmonic_bounds.2
    rw [GammaCert.A1_cast, GammaCert.K_cast, GammaCert.D_cast] at h
    linarith
  have h2lo : (1.64481198908484263447 : ℝ) ≤ GammaCert.H2 := by
    have h := GammaCert.H2_bounds.1
    rw [GammaCert.A2_cast, GammaCert.D_cast] at h
    linarith
  have h2hi : GammaCert.H2 ≤ 1.64481198908484271638 := by
    have h := GammaCert.H2_bounds.2
    rw [GammaCert.A2_cast, GammaCert.K_cast, GammaCert.D_cast] at h
    linarith
  have hp2 : zetaR 2 = Real.pi ^ 2 / 6 := by
    rw [zetaR]
    exact hasSum_zeta_two.tsum_eq
  have hz2lo : (1.64493406684 : ℝ) ≤ Real.pi ^ 2 / 6 := by
    rw [← hp2]
    exact zeta_two_lower
  have hz2hi : Real.pi ^ 2 / 6 ≤ 1.64493406686 := by
    rw [← hp2]
    exact zeta_two_upper
  have htail : (1:ℝ)/(6*(GammaCert.K:ℝ)^2) ≤ 0.0000000024842 := by
    rw [GammaCert.K_cast]
    norm_num
  have h1 := GammaCert.gamma_lower
  have h2 := GammaCert.gamma_upper
  rw [GammaCert.log_8192] at h1 h2
  constructor
  · linarith [h1, hHlo, h2hi, hz2lo, hl2hi, htail]
  · linarith [h2, hHhi, h2lo, hz2hi, hl2lo]

/-- `M0 = γ - S + Γ` where `S = ∑_k log ζ(k)/k` and `Γ = ∑_p G(1/p)`. -/
theorem M0_decomp :
    M0 = Real.eulerMascheroniConstant - Sfun + ∑' p : Nat.Primes, Gfun (1/(p:ℝ)) := by
  have h := Sfun_eq
  rw [M0_eq]
  linarith

/-- The sharp enclosure actually proved here (width `5.4e-9`). -/
theorem M0_sharp :
    (261497211806/10^12 : ℝ) ≤ M0 ∧ M0 ≤ (261497217185/10^12 : ℝ) := by
  obtain ⟨hgl, hgh⟩ := gamma_sharp
  obtain ⟨hSl, hSh⟩ := Sfun_bounds
  obtain ⟨hGl, hGh⟩ := Gamma_bounds
  rw [M0_decomp]
  constructor <;> linarith

/-- The enclosure promised to the caller (a subshell of `M0_sharp`). -/
theorem M0_tight :
    (26149720871/10^11 : ℝ) ≤ M0 ∧ M0 ≤ (26149722356/10^11 : ℝ) := by
  obtain ⟨h1, h2⟩ := M0_sharp
  constructor <;> linarith

/-- The statement's loose interval. -/
theorem M0_mem : (0.261497 : ℝ) ≤ M0 ∧ M0 ≤ (0.261498 : ℝ) := by
  obtain ⟨h1, h2⟩ := M0_sharp
  constructor <;> linarith

end M0Cert


/-! ## The step-function half: `∑_{p < ⌈x⌉} 1/p` for `x ∈ [2, exp 10]` -/

set_option maxHeartbeats 0

open Finset

namespace PrimeStep

open Finset

/-- `S n` is the sum of `1 / p` over the primes `p < n`. -/
noncomputable def S (n : ℕ) : ℝ := ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

/-- `ll x = log (log x)`. -/
noncomputable def ll (x : ℝ) : ℝ := Real.log (Real.log x)

lemma S_mono : Monotone S := by
  intro a b hab
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · exact Finset.filter_subset_filter _ (Finset.range_subset_range.2 hab)
  · intro x _ _; positivity

lemma ll_mono {a b : ℝ} (h1 : 1 < a) (hab : a ≤ b) : ll a ≤ ll b := by
  unfold ll
  exact Real.log_le_log (Real.log_pos h1) (Real.log_le_log (by linarith) hab)

lemma S_eq_of_no_prime {a b : ℕ} (hab : a ≤ b)
    (h : ∀ m, a ≤ m → m < b → ¬ m.Prime) : S a = S b := by
  unfold S
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨lt_of_lt_of_le h1 hab, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    by_contra hc
    exact h p (not_lt.1 hc) h1 h2

lemma S_succ_of {a b : ℕ} (ha : a.Prime) (hab : a < b)
    (h : ∀ m, a < m → m < b → ¬ m.Prime) : S b = S a + 1 / (a : ℝ) := by
  have hb : S b = S (a + 1) := by
    refine (S_eq_of_no_prime (a := a + 1) (b := b) (Nat.succ_le_of_lt hab) ?_).symm
    intro m h1 h2
    exact h m (by omega) h2
  rw [hb]
  have hins : (Finset.range (a + 1)).filter Nat.Prime
      = insert a ((Finset.range a).filter Nat.Prime) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | h3
      · exact Or.inr ⟨h3, h2⟩
      · exact Or.inl h3
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨Nat.lt_succ_self _, ha⟩
      · exact ⟨Nat.lt_trans h1 (Nat.lt_succ_self a), h2⟩
  unfold S
  rw [hins]
  have hmem : a ∉ (Finset.range a).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_range, not_and]
    exact fun h => absurd h (Nat.lt_irrefl a)
  rw [Finset.sum_insert hmem]
  rw [add_comm]

lemma S_succ_prime {a : ℕ} (ha : a.Prime) : S (a + 1) = S a + 1 / (a : ℝ) := by
  refine S_succ_of ha (Nat.lt_succ_self a) ?_
  intro m h1 h2
  omega

lemma S_two : S 2 = 0 := by
  have h : S 2 = S 0 := (S_eq_of_no_prime (a := 0) (b := 2) (by norm_num)
    (by intro m h1 h2; interval_cases m <;> norm_num)).symm
  rw [h]; simp [S]

lemma S_three : S 3 = 1/2 := by
  rw [show (3:ℕ) = 2 + 1 from rfl, S_succ_prime (by norm_num : Nat.Prime 2), S_two]
  norm_num

lemma ll_le_of_log {p hi u : ℝ} (hp : 1 < p) (h1 : Real.log p ≤ hi) (h2 : Real.log hi ≤ u) :
    ll p ≤ u := by
  unfold ll
  exact le_trans (Real.log_le_log (Real.log_pos hp) h1) h2

lemma le_ll_of_log {p lo l : ℝ} (hp : 1 < p) (h0 : 0 < lo) (h1 : lo ≤ Real.log p)
    (h2 : l ≤ Real.log lo) : l ≤ ll p := by
  unfold ll
  exact le_trans h2 (Real.log_le_log h0 h1)

/-- `ll 399 ≥ 1.788`, used for the crude (constant) branch. -/
lemma ll_399 : (1.788 : ℝ) ≤ ll 399 := by
  have h := le_ll_of_log (p := (399:ℝ)) (lo := (5.9889:ℝ)) (l := (1.788:ℝ))
    (by norm_num) (by norm_num) (by log_bound n=14) (by log_bound n=14)
  simpa using h

/-- `log 2 ≥ 0.6931`, used to treat `x = 2`. -/
lemma ll_two : (-0.367 : ℝ) ≤ ll 2 := by
  have h := le_ll_of_log (p := (2:ℝ)) (lo := (0.6931:ℝ)) (l := (-0.367:ℝ))
    (by norm_num) (by norm_num) (by log_bound n=14) (by log_bound n=14)
  simpa using h

/-- `ll 2 ≤ -0.36`, the matching upper bound. -/
lemma ll_two_le : ll (2:ℝ) ≤ -0.36 := by
  have h := ll_le_of_log (p := (2:ℝ)) (hi := (0.6932:ℝ)) (u := (-0.36:ℝ))
    (by norm_num) (by log_bound n=14) (by log_bound n=14)
  simpa using h

/-! ### Locating neighbouring primes -/

theorem exists_prime_ge (n : ℕ) : ∃ m, n ≤ m ∧ m.Prime := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact ⟨2, by omega, Nat.prime_two⟩
  · obtain ⟨p, hp, h1, _⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
    exact ⟨p, by omega, hp⟩

/-- The least prime `≥ n`. -/
def nxt (n : ℕ) : ℕ := Nat.find (exists_prime_ge n)

lemma nxt_spec (n : ℕ) : n ≤ nxt n ∧ (nxt n).Prime := Nat.find_spec (exists_prime_ge n)

lemma nxt_min {n m : ℕ} (h1 : n ≤ m) (h2 : m.Prime) : nxt n ≤ m :=
  Nat.find_min' _ ⟨h1, h2⟩

lemma nxt_no {n m : ℕ} (h1 : n ≤ m) (h2 : m < nxt n) : ¬ m.Prime :=
  fun hp => absurd (nxt_min h1 hp) (by omega)

lemma nxt_le_lim {n : ℕ} (hn : n ≤ 22027) : nxt n ≤ 22027 :=
  nxt_min hn (by norm_num)

/-- The largest prime `< n`. -/
def prv (n : ℕ) : ℕ := Nat.findGreatest (fun m => m.Prime ∧ m < n) n

lemma prv_le (n : ℕ) : prv n ≤ n := Nat.findGreatest_le _

lemma prv_spec {n : ℕ} (hn : 3 ≤ n) : (prv n).Prime ∧ prv n < n :=
  Nat.findGreatest_spec (P := fun m => m.Prime ∧ m < n) (n := n) (m := 2)
    (by omega) ⟨Nat.prime_two, by omega⟩

lemma le_prv {n m : ℕ} (hm : m < n) (hp : m.Prime) : m ≤ prv n :=
  Nat.le_findGreatest (le_of_lt hm) ⟨hp, hm⟩

lemma prv_no {n m : ℕ} (h1 : prv n < m) (h2 : m < n) : ¬ m.Prime :=
  fun hp => not_le_of_gt h1 (le_prv h2 hp)

lemma prv_mono {m n : ℕ} (h : m ≤ n) : prv m ≤ prv n := by
  unfold prv
  exact Nat.findGreatest_mono (fun a ha => ⟨ha.1, lt_of_lt_of_le ha.2 h⟩) h

lemma S_eq_nxt (n : ℕ) : S n = S (nxt n) :=
  S_eq_of_no_prime (nxt_spec n).1 (fun m h1 h2 => nxt_no h1 h2)

lemma S_eq_prv {n : ℕ} (hn : 3 ≤ n) : S n = S (prv n + 1) := by
  refine (S_eq_of_no_prime (a := prv n + 1) (b := n)
    (Nat.succ_le_of_lt (prv_spec hn).2) ?_).symm
  intro m h1 h2
  exact prv_no (Nat.lt_of_succ_le h1) h2

/-- The content certified at one prime: two-sided bounds for the running sum `S p`
and for `ll p`, plus the inner logarithm bracket. -/
def Row (p : ℕ) (aL aU lL lU lo hi : ℝ) : Prop :=
  aL ≤ S p ∧ S p ≤ aU ∧ lL ≤ ll p ∧ ll p ≤ lU ∧ lo ≤ Real.log p ∧ Real.log p ≤ hi

lemma Row.sumL {p : ℕ} {aL aU lL lU lo hi : ℝ} (h : Row p aL aU lL lU lo hi) : aL ≤ S p := by
  simp only [Row] at h; exact h.1

lemma Row.sumU {p : ℕ} {aL aU lL lU lo hi : ℝ} (h : Row p aL aU lL lU lo hi) : S p ≤ aU := by
  simp only [Row] at h; exact h.2.1

lemma Row.llL {p : ℕ} {aL aU lL lU lo hi : ℝ} (h : Row p aL aU lL lU lo hi) : lL ≤ ll p := by
  simp only [Row] at h; exact h.2.2.1

lemma Row.llU {p : ℕ} {aL aU lL lU lo hi : ℝ} (h : Row p aL aU lL lU lo hi) : ll p ≤ lU := by
  simp only [Row] at h; exact h.2.2.2.1


open Lean Meta Elab Tactic in
/-- Nat literal of a numeral expression. -/
def natOf (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal v) => some v
  | _ => (e.getAppArgs.toList.filterMap fun a =>
      match a with
      | .lit (.natVal v) => some v
      | _ => none).head?

open Lean Meta Elab Tactic in
/-- Exact rational value of a closed `ℝ`-expression built from numerals, decimal
literals and `+ - * / ^`. -/
partial def ratOf (e : Expr) : Option Rat :=
  match e with
  | .lit (.natVal v) => some (.ofInt (v : Int))
  | _ =>
    let args := e.getAppArgs
    let nth (k : Nat) : Option Expr := if k ≤ args.size then args[args.size - k]? else none
    let nlit : Option Rat := (natOf e).map fun v => (.ofInt (v : Int))
    let bin (f : Rat → Rat → Option Rat) : Option Rat :=
      match nth 2, nth 1 with
      | some a, some b => do f (← ratOf a) (← ratOf b)
      | _, _ => none
    match e.getAppFn.constName? with
    | some ``OfNat.ofNat => nlit
    | some ``OfScientific.ofScientific =>
      let lits := (args.toList.filterMap fun a =>
        match a with
        | .lit (.natVal v) => some v
        | _ => none)
      match lits with
      | [m, k] =>
        let ten : Rat := (10 : Rat) ^ k
        let negative := args.any fun a =>
          match a with
          | .const ``Bool.false _ => true
          | _ => false
        if negative then some ((m : Rat) * ten) else some ((m : Rat) / ten)
      | _ => none
    | some ``Nat.cast => nlit
    | some ``NatCast.natCast => nlit
    | some ``HDiv.hDiv | some ``Div.div => bin fun a b => if b = 0 then none else some (a / b)
    | some ``HMul.hMul | some ``Mul.mul => bin fun a b => some (a * b)
    | some ``HAdd.hAdd | some ``Add.add => bin fun a b => some (a + b)
    | some ``HSub.hSub | some ``Sub.sub => bin fun a b => some (a - b)
    | some ``HPow.hPow | some ``Pow.pow =>
      match nth 2, nth 1 with
      | some a, some b => do some ((← ratOf a) ^ (← natOf b))
      | _, _ => none
    | some ``Neg.neg =>
      match nth 1 with
      | some a => do some (-(← ratOf a))
      | none => none
    | _ => none

open Lean Meta Elab Tactic in
/-- Run a tactic script given as text (parsed as the body of a `by`). -/
def runTac (s : String) : TacticM Unit := do
  let env ← getEnv
  match Lean.Parser.runParserCategory env `term ("by" ++ "\n" ++ s) with
  | .ok stx => evalTactic stx[1]
  | .error e => throwError "row: parse error {e}"

open Lean Meta Elab Tactic in
/-- Elaborator-side primality test. -/
def isPrimeNat (n : Nat) : Bool := Id.run do
  if n < 2 then return false
  let mut i := 2
  while i * i <= n do
    if n % i == 0 then return false
    i := i + 1
  return true

open Lean Meta Elab Tactic in
/-- `row` proves a goal `Row p aL aU lL lU lo hi`, using `row_<q>` for the previous
prime `q` and four Taylor chains for the logarithmic bounds. -/
def solveRowGoal : TacticM Unit := do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let args := ty.getAppArgs
  let p ← match natOf args[0]! with
    | some v => pure v
    | none => throwError "row: p is not a numeral"
  let rat (i : Nat) : TacticM Rat := do
    match ratOf args[i]! with
    | some q => pure q
    | none => throwError "row: argument {i} is not a rational literal"
  let lL ← rat 3
  let lU ← rat 4
  let lo ← rat 5
  let hi ← rat 6
  let fR (x : Rat) : String :=
    if x.den == 1 then s!"(({x.num} : ℝ))" else s!"(({x.num} : ℝ) / {x.den})"
  let llPart :=
    "· exact le_ll_of_log (p := (" ++ toString p ++ ":ℝ)) (lo := " ++ fR lo ++
    ") (l := " ++ fR lL ++ ") (by norm_num) (by norm_num) (by log_bound n=14) (by log_bound n=14)\n" ++
    "· exact ll_le_of_log (p := (" ++ toString p ++ ":ℝ)) (hi := " ++ fR hi ++
    ") (u := " ++ fR lU ++ ") (by norm_num) (by log_bound n=14) (by log_bound n=14)\n" ++
    "· log_bound n=14\n" ++
    "· log_bound n=14"
  let gap := "(by intro m h1 h2; interval_cases m <;> norm_num)"
  let baseLeaf :=
    "· have h : S 3 = 1/2 := S_three\n" ++
    "  linarith\n"
  let body : String ←
    if p ≤ 3 then
      pure ("refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩\n" ++ baseLeaf ++ baseLeaf ++ llPart)
    else
      let mut prev := p - 1
      while prev > 3 && !isPrimeNat prev do
        prev := prev - 1
      let sumLeaf (acc : String) : String :=
        "· have hS : S " ++ toString p ++ " = S " ++ toString prev ++ " + 1/(" ++
        toString prev ++ ":ℝ) := S_succ_of (a := " ++ toString prev ++ ") (b := " ++ toString p ++
        ") (by norm_num) (by norm_num) " ++ gap ++ "\n" ++
        "  have hr := row_" ++ toString prev ++ "\n" ++
        "  linarith [hr." ++ acc ++ "]\n"
      pure ("refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩\n" ++ sumLeaf "sumL" ++ sumLeaf "sumU" ++ llPart)
  try
    runTac body
  catch e =>
    logWarning m!"PrimeStep: row failed for p = {p}"
    throw e

open Lean Meta Elab Tactic in
elab "row" : tactic => solveRowGoal

open Lean Meta Elab Tactic in
/-- put `pre` before the first line of `s` and shift the remaining lines by `pre.length`. -/
def prefixFirst (pre : String) (s : String) : String :=
  match s.splitOn "\n" with
  | [] => pre
  | l :: ls =>
    String.intercalate "\n"
      ((pre ++ l) :: ls.map (fun x => String.mk (List.replicate pre.length ' ') ++ x))

open Lean Meta Elab Tactic in
/-- Leaf proof (relative indentation): `p` is pinned to the prime `a` by the interval
bounds; every other integer of the interval is excluded by `hp`. -/
def relLeaf (a : Nat) (mode : String) : String :=
  "have e : p = " ++ toString a ++ " := by\n" ++
  "  interval_cases p <;> first | rfl | exact absurd hp (by norm_num)\n" ++
  "subst e\n" ++
  (if mode == "L" then
    "have hr := row_" ++ toString a ++ "\n" ++
    "linarith [hr.sumL, hr.llU]"
   else
    "have hS : S (" ++ toString a ++ " + 1) = S " ++ toString a ++ " + 1/(" ++
      toString a ++ ":ℝ) := S_succ_prime (by norm_num)\n" ++
    "have hr := row_" ++ toString a ++ "\n" ++
    "linarith [hr.sumU, hr.llL, hS]")

open Lean Meta Elab Tactic in
/-- Balanced binary split of the prime list (relative indentation).  Node `d` names its
hypothesis `h⟨d⟩`, so that all the interval bounds stay available in the leaves. -/
partial def relTree (ps : List Nat) (d : Nat) (mode : String) : String :=
  match ps with
  | [] => "omega"
  | [a] => relLeaf a mode
  | _ =>
    let k := ps.length / 2
    let mid := ps[k]!
    let nm := "h" ++ toString d
    "rcases Nat.lt_or_ge p " ++ toString mid ++ " with " ++ nm ++ " | " ++ nm ++ "\n" ++
    prefixFirst "· " (relTree (ps.take k) (d + 1) mode) ++ "\n" ++
    prefixFirst "· " (relTree (ps.drop k) (d + 1) mode)

open Lean Meta Elab Tactic in
/-- `p = 2` leaf (relative indentation). -/
def relTwo (mode : String) : String :=
  if mode == "U" then "omega"
  else
    "have e : p = 2 := by interval_cases p <;> first | rfl | exact absurd hp (by norm_num)\n" ++
    "subst e\n" ++
    (if mode == "L" then "rw [S_two]\npush_cast\nlinarith [ll_two_le]"
     else "rw [S_three]\npush_cast\nlinarith [ll_two]")

open Lean Meta Elab Tactic in
/-- `dispatch lo hi MODE` proves `∀ p, p.Prime → [bounds] → <inequality at p>`, by
splitting on the value of `p` at the primes of `[lo, hi]`. -/
def dispatchGoal (lo hi : Nat) (mode : String) : TacticM Unit := do
  let ps := (List.range (hi - lo + 1)).filterMap fun k =>
    let p := lo + k
    if isPrimeNat p then some p else none
  let intro4 := "intro p hp hb hle\n"
  let intro3 := "intro p hp hle\n"
  let mut s : String := (if mode == "U" then intro4 else intro3)
  s := s ++ "rcases Nat.lt_or_ge p 3 with h0 | h0\n"
  s := s ++ prefixFirst "· " (relTwo mode) ++ "\n"
  s := s ++ prefixFirst "· " (relTree ps 1 mode)
  runTac s

open Lean Meta Elab Tactic in
elab "dispatch" lo:num hi:num mode:ident : tactic => do
  dispatchGoal lo.getNat hi.getNat mode.getId.toString


/-! ### Certified rows at every prime (generated data) -/

lemma row_3 : Row 3 ((1 : ℝ) / 2) ((1 : ℝ) / 2) ((29389943 : ℝ) / 312500000) ((940478377 : ℝ) / 10000000000) ((2746530719 : ℝ) / 2500000000) ((10986122897 : ℝ) / 10000000000) := by row
lemma row_5 : Row 5 ((833333333333 : ℝ) / 1000000000000) ((416666666667 : ℝ) / 500000000000) ((4758849853 : ℝ) / 10000000000) ((2379425027 : ℝ) / 5000000000) ((8047189557 : ℝ) / 5000000000) ((3218875827 : ℝ) / 2000000000) := by row
lemma row_7 : Row 7 ((1033333333333 : ℝ) / 1000000000000) ((516666666667 : ℝ) / 500000000000) ((1331459601 : ℝ) / 2000000000) ((3328649103 : ℝ) / 5000000000) ((486477537 : ℝ) / 250000000) ((19459101501 : ℝ) / 10000000000) := by row
lemma row_11 : Row 11 ((117619047619 : ℝ) / 100000000000) ((36755952381 : ℝ) / 31250000000) ((8745913729 : ℝ) / 10000000000) ((874591393 : ℝ) / 1000000000) ((23978952717 : ℝ) / 10000000000) ((11989476369 : ℝ) / 5000000000) := by row
lemma row_13 : Row 13 ((1267099567099 : ℝ) / 1000000000000) ((633549783551 : ℝ) / 500000000000) ((9419387247 : ℝ) / 10000000000) ((1177423431 : ℝ) / 1250000000) ((6412373391 : ℝ) / 2500000000) ((5129898717 : ℝ) / 2000000000) := by row
lemma row_17 : Row 17 ((672011322011 : ℝ) / 500000000000) ((672011322013 : ℝ) / 500000000000) ((10414115147 : ℝ) / 10000000000) ((2603528837 : ℝ) / 2500000000) ((2833213343 : ℝ) / 1000000000) ((28332133451 : ℝ) / 10000000000) := by row
lemma row_19 : Row 19 ((1402846173433 : ℝ) / 1000000000000) ((701423086719 : ℝ) / 500000000000) ((2159836579 : ℝ) / 2000000000) ((1349897887 : ℝ) / 1250000000) ((29444389781 : ℝ) / 10000000000) ((14722194901 : ℝ) / 5000000000) := by row
lemma row_23 : Row 23 ((72773887619 : ℝ) / 50000000000) ((727738876193 : ℝ) / 500000000000) ((5713933981 : ℝ) / 5000000000) ((11427868163 : ℝ) / 10000000000) ((31354942149 : ℝ) / 10000000000) ((3135494217 : ℝ) / 1000000000) := by row
lemma row_29 : Row 29 ((1498956013249 : ℝ) / 1000000000000) ((187369501657 : ℝ) / 125000000000) ((12141099879 : ℝ) / 10000000000) ((151763751 : ℝ) / 125000000) ((33672958289 : ℝ) / 10000000000) ((3367295831 : ℝ) / 1000000000) := by row
lemma row_31 : Row 31 ((1533438771869 : ℝ) / 1000000000000) ((1533438771877 : ℝ) / 1000000000000) ((12337220263 : ℝ) / 10000000000) ((771076279 : ℝ) / 625000000) ((17169936017 : ℝ) / 5000000000) ((6867974411 : ℝ) / 2000000000) := by row
lemma row_37 : Row 37 ((313139367277 : ℝ) / 200000000000) ((782848418197 : ℝ) / 500000000000) ((6419809997 : ℝ) / 5000000000) ((2567924039 : ℝ) / 2000000000) ((9027294779 : ℝ) / 2500000000) ((36109179137 : ℝ) / 10000000000) := by row
lemma row_41 : Row 41 ((398180965853 : ℝ) / 250000000000) ((796361931711 : ℝ) / 500000000000) ((6559971123 : ℝ) / 5000000000) ((13119942447 : ℝ) / 10000000000) ((37135720657 : ℝ) / 10000000000) ((18567860339 : ℝ) / 5000000000) := by row
lemma row_43 : Row 43 ((808557053657 : ℝ) / 500000000000) ((64684564293 : ℝ) / 40000000000) ((13247380761 : ℝ) / 10000000000) ((6623690481 : ℝ) / 5000000000) ((18806000573 : ℝ) / 5000000000) ((37612001167 : ℝ) / 10000000000) := by row
lemma row_47 : Row 47 ((1640369921267 : ℝ) / 1000000000000) ((1640369921279 : ℝ) / 1000000000000) ((3370278689 : ℝ) / 2500000000) ((13481114957 : ℝ) / 10000000000) ((38501476007 : ℝ) / 10000000000) ((9625369007 : ℝ) / 2500000000) := by row
lemma row_53 : Row 53 ((1661646517011 : ℝ) / 1000000000000) ((51926453657 : ℝ) / 31250000000) ((6894198059 : ℝ) / 5000000000) ((13788396319 : ℝ) / 10000000000) ((317623353 : ℝ) / 80000000) ((19851459573 : ℝ) / 5000000000) := by row
lemma row_59 : Row 59 ((1680514441539 : ℝ) / 1000000000000) ((1680514441553 : ℝ) / 1000000000000) ((2810986457 : ℝ) / 2000000000) ((7027466243 : ℝ) / 5000000000) ((40775374429 : ℝ) / 10000000000) ((815507489 : ℝ) / 200000000) := by row
lemma row_61 : Row 61 ((1697463594081 : ℝ) / 1000000000000) ((106091474631 : ℝ) / 62500000000) ((14136356149 : ℝ) / 10000000000) ((282727127 : ℝ) / 200000000) ((41108738631 : ℝ) / 10000000000) ((10277184663 : ℝ) / 2500000000) := by row
lemma row_67 : Row 67 ((1713857036703 : ℝ) / 1000000000000) ((1713857036719 : ℝ) / 1000000000000) ((14362011819 : ℝ) / 10000000000) ((718100601 : ℝ) / 500000000) ((42046926183 : ℝ) / 10000000000) ((10511731551 : ℝ) / 2500000000) := by row
lemma row_71 : Row 71 ((1728782409837 : ℝ) / 1000000000000) ((864391204927 : ℝ) / 500000000000) ((3624745079 : ℝ) / 2500000000) ((14498980517 : ℝ) / 10000000000) ((1065669969 : ℝ) / 250000000) ((42626798781 : ℝ) / 10000000000) := by row
lemma row_73 : Row 73 ((1742866916879 : ℝ) / 1000000000000) ((1742866916897 : ℝ) / 1000000000000) ((1456393813 : ℝ) / 1000000000) ((14563938331 : ℝ) / 10000000000) ((42904594401 : ℝ) / 10000000000) ((21452297211 : ℝ) / 5000000000) := by row
lemma row_79 : Row 79 ((351313109403 : ℝ) / 200000000000) ((878282773517 : ℝ) / 500000000000) ((2949273283 : ℝ) / 2000000000) ((1843295827 : ℝ) / 1250000000) ((21847239257 : ℝ) / 5000000000) ((8738895707 : ℝ) / 2000000000) := by row
lemma row_83 : Row 83 ((1769223774863 : ℝ) / 1000000000000) ((1769223774883 : ℝ) / 1000000000000) ((14858773457 : ℝ) / 10000000000) ((7429386829 : ℝ) / 5000000000) ((44188406067 : ℝ) / 10000000000) ((5523550761 : ℝ) / 1250000000) := by row
lemma row_89 : Row 89 ((890635983817 : ℝ) / 500000000000) ((356254393531 : ℝ) / 200000000000) ((15015489417 : ℝ) / 10000000000) ((7507744809 : ℝ) / 5000000000) ((44886363687 : ℝ) / 10000000000) ((11221590927 : ℝ) / 2500000000) := by row
lemma row_97 : Row 97 ((179250792269 : ℝ) / 100000000000) ((224063490339 : ℝ) / 125000000000) ((7602717563 : ℝ) / 5000000000) ((15205435327 : ℝ) / 10000000000) ((1829884391 : ℝ) / 400000000) ((11436777449 : ℝ) / 2500000000) := by row
lemma row_101 : Row 101 ((22535215013 : ℝ) / 12500000000) ((1802817201063 : ℝ) / 1000000000000) ((15293379717 : ℝ) / 10000000000) ((7646689959 : ℝ) / 5000000000) ((23075602579 : ℝ) / 5000000000) ((46151205179 : ℝ) / 10000000000) := by row
lemma row_103 : Row 103 ((1812718191139 : ℝ) / 1000000000000) ((1812718191163 : ℝ) / 1000000000000) ((3067155433 : ℝ) / 2000000000) ((7667888683 : ℝ) / 5000000000) ((2896705617 : ℝ) / 625000000) ((46347289893 : ℝ) / 10000000000) := by row
lemma row_107 : Row 107 ((1822426929003 : ℝ) / 1000000000000) ((455606732257 : ℝ) / 250000000000) ((3854411561 : ℝ) / 2500000000) ((3083529289 : ℝ) / 2000000000) ((23364144167 : ℝ) / 5000000000) ((9345657671 : ℝ) / 2000000000) := by row
lemma row_109 : Row 109 ((366354544679 : ℝ) / 200000000000) ((1831772723421 : ℝ) / 1000000000000) ((772859963 : ℝ) / 500000000) ((15457199461 : ℝ) / 10000000000) ((11728369703 : ℝ) / 2500000000) ((46913478833 : ℝ) / 10000000000) := by row
lemma row_113 : Row 113 ((1840947035321 : ℝ) / 1000000000000) ((460236758837 : ℝ) / 250000000000) ((15533727817 : ℝ) / 10000000000) ((7766864009 : ℝ) / 5000000000) ((47273878177 : ℝ) / 10000000000) ((23636939099 : ℝ) / 5000000000) := by row
lemma row_127 : Row 127 ((1849796592843 : ℝ) / 1000000000000) ((1849796592871 : ℝ) / 1000000000000) ((3944448593 : ℝ) / 2500000000) ((15777794573 : ℝ) / 10000000000) ((24220935427 : ℝ) / 5000000000) ((387534967 : ℝ) / 80000000) := by row
lemma row_131 : Row 131 ((1857670608591 : ℝ) / 1000000000000) ((92883530431 : ℝ) / 50000000000) ((15841605701 : ℝ) / 10000000000) ((7920802951 : ℝ) / 5000000000) ((24375986611 : ℝ) / 5000000000) ((48751973243 : ℝ) / 10000000000) := by row
lemma row_137 : Row 137 ((1865304196377 : ℝ) / 1000000000000) ((1865304196407 : ℝ) / 1000000000000) ((3983261609 : ℝ) / 2500000000) ((15933046637 : ℝ) / 10000000000) ((1537494039 : ℝ) / 312500000) ((49199809269 : ℝ) / 10000000000) := by row
lemma row_139 : Row 139 ((1872603466449 : ℝ) / 1000000000000) ((23407543331 : ℝ) / 12500000000) ((798123029 : ℝ) / 500000000) ((15962460781 : ℝ) / 10000000000) ((49344739321 : ℝ) / 10000000000) ((24672369671 : ℝ) / 5000000000) := by row
lemma row_149 : Row 149 ((1879797711053 : ℝ) / 1000000000000) ((375959542217 : ℝ) / 200000000000) ((16102268523 : ℝ) / 10000000000) ((4025567181 : ℝ) / 2500000000) ((50039463049 : ℝ) / 10000000000) ((5003946307 : ℝ) / 1000000000) := by row
lemma row_151 : Row 151 ((29476705007 : ℝ) / 15625000000) ((1886509120481 : ℝ) / 1000000000000) ((4032219779 : ℝ) / 2500000000) ((16128879317 : ℝ) / 10000000000) ((25086399179 : ℝ) / 5000000000) ((50172798379 : ℝ) / 10000000000) := by row
lemma row_157 : Row 157 ((473282909251 : ℝ) / 250000000000) ((946565818519 : ℝ) / 500000000000) ((8103121311 : ℝ) / 5000000000) ((16206242823 : ℝ) / 10000000000) ((50562458043 : ℝ) / 10000000000) ((3160153629 : ℝ) / 625000000) := by row
lemma row_163 : Row 163 ((379900212751 : ℝ) / 200000000000) ((189950106379 : ℝ) / 100000000000) ((8140071637 : ℝ) / 5000000000) ((651205739 : ℝ) / 400000000) ((25468750999 : ℝ) / 5000000000) ((50937502019 : ℝ) / 10000000000) := by row
lemma row_167 : Row 167 ((47640900827 : ℝ) / 25000000000) ((476409008279 : ℝ) / 250000000000) ((16327625187 : ℝ) / 10000000000) ((4081906347 : ℝ) / 2500000000) ((25589969057 : ℝ) / 5000000000) ((10235987627 : ℝ) / 2000000000) := by row
lemma row_173 : Row 173 ((238953007129 : ℝ) / 125000000000) ((1911624057069 : ℝ) / 1000000000000) ((327927129 : ℝ) / 200000000) ((16396356651 : ℝ) / 10000000000) ((25766457967 : ℝ) / 5000000000) ((10306583191 : ℝ) / 2000000000) := by row
lemma row_179 : Row 179 ((479351100963 : ℝ) / 250000000000) ((191740440389 : ℝ) / 100000000000) ((16462298619 : ℝ) / 10000000000) ((823114941 : ℝ) / 500000000) ((101316129 : ℝ) / 19531250) ((51873858069 : ℝ) / 10000000000) := by row
lemma row_181 : Row 181 ((192299099603 : ℝ) / 100000000000) ((1922990996069 : ℝ) / 1000000000000) ((16483695413 : ℝ) / 10000000000) ((8241847807 : ℝ) / 5000000000) ((25992485151 : ℝ) / 5000000000) ((51984970323 : ℝ) / 10000000000) := by row
lemma row_191 : Row 191 ((482128964477 : ℝ) / 250000000000) ((482128964487 : ℝ) / 250000000000) ((16586610067 : ℝ) / 10000000000) ((4146652567 : ℝ) / 2500000000) ((5252273427 : ℝ) / 1000000000) ((52522734291 : ℝ) / 10000000000) := by row
lemma row_193 : Row 193 ((966875730001 : ℝ) / 500000000000) ((1933751460043 : ℝ) / 1000000000000) ((16606423287 : ℝ) / 10000000000) ((259475367 : ℝ) / 156250000) ((52626901879 : ℝ) / 10000000000) ((526269019 : ℝ) / 100000000) := by row
lemma row_197 : Row 197 ((121183300447 : ℝ) / 62500000000) ((969466403597 : ℝ) / 500000000000) ((3329065341 : ℝ) / 2000000000) ((8322663453 : ℝ) / 5000000000) ((52832037277 : ℝ) / 10000000000) ((26416018649 : ℝ) / 5000000000) := by row
lemma row_199 : Row 199 ((1944008949283 : ℝ) / 1000000000000) ((972004474663 : ℝ) / 500000000000) ((16664427713 : ℝ) / 10000000000) ((8332213957 : ℝ) / 5000000000) ((52933048237 : ℝ) / 10000000000) ((26466524129 : ℝ) / 5000000000) := by row
lemma row_211 : Row 211 ((1949034074911 : ℝ) / 1000000000000) ((389806814991 : ℝ) / 200000000000) ((4193609513 : ℝ) / 2500000000) ((16774438253 : ℝ) / 10000000000) ((13379645331 : ℝ) / 2500000000) ((10703716269 : ℝ) / 2000000000) := by row
lemma row_223 : Row 223 ((1953773411403 : ℝ) / 1000000000000) ((244221676431 : ℝ) / 125000000000) ((8438630841 : ℝ) / 5000000000) ((16877261883 : ℝ) / 10000000000) ((6758964713 : ℝ) / 1250000000) ((2162868709 : ℝ) / 400000000) := by row
lemma row_227 : Row 227 ((391651543267 : ℝ) / 200000000000) ((1958257716381 : ℝ) / 1000000000000) ((422752169 : ℝ) / 250000000) ((16910086961 : ℝ) / 10000000000) ((13562375041 : ℝ) / 2500000000) ((10849900037 : ℝ) / 2000000000) := by row
lemma row_229 : Row 229 ((981331501339 : ℝ) / 500000000000) ((78506520109 : ℝ) / 40000000000) ((16926243409 : ℝ) / 10000000000) ((1692624361 : ℝ) / 1000000000) ((2173488801 : ℝ) / 400000000) ((27168610023 : ℝ) / 5000000000) := by row
lemma row_233 : Row 233 ((393405962981 : ℝ) / 200000000000) ((1967029814953 : ℝ) / 1000000000000) ((2119757653 : ℝ) / 1250000000) ((678322457 : ℝ) / 400000000) ((2180415381 : ℝ) / 400000000) ((27255192273 : ℝ) / 5000000000) := by row
lemma row_239 : Row 239 ((985660830199 : ℝ) / 500000000000) ((1971321660447 : ℝ) / 1000000000000) ((8502297727 : ℝ) / 5000000000) ((3400919131 : ℝ) / 2000000000) ((54764635509 : ℝ) / 10000000000) ((5476463553 : ℝ) / 1000000000) := by row
lemma row_241 : Row 241 ((123469110051 : ℝ) / 62500000000) ((987752880433 : ℝ) / 500000000000) ((531868769 : ℝ) / 312500000) ((17019800809 : ℝ) / 10000000000) ((13711992331 : ℝ) / 2500000000) ((10969593869 : ℝ) / 2000000000) := by row
lemma row_251 : Row 251 ((1979655138409 : ℝ) / 1000000000000) ((98982756923 : ℝ) / 50000000000) ((17093652139 : ℝ) / 10000000000) ((854682617 : ℝ) / 500000000) ((55254529381 : ℝ) / 10000000000) ((27627264701 : ℝ) / 5000000000) := by row
lemma row_257 : Row 257 ((991819601077 : ℝ) / 500000000000) ((991819601103 : ℝ) / 500000000000) ((17136314327 : ℝ) / 10000000000) ((535509829 : ℝ) / 312500000) ((27745380419 : ℝ) / 5000000000) ((55490760859 : ℝ) / 10000000000) := by row
lemma row_263 : Row 263 ((1987530252737 : ℝ) / 1000000000000) ((198753025279 : ℝ) / 100000000000) ((3435563379 : ℝ) / 2000000000) ((2147227137 : ℝ) / 1250000000) ((55721540311 : ℝ) / 10000000000) ((13930385083 : ℝ) / 2500000000) := by row
lemma row_269 : Row 269 ((398266506821 : ℝ) / 200000000000) ((1991332534159 : ℝ) / 1000000000000) ((344364349 : ℝ) / 200000000) ((17218217651 : ℝ) / 10000000000) ((27973556893 : ℝ) / 5000000000) ((55947113807 : ℝ) / 10000000000) := by row
lemma row_271 : Row 271 ((1995050006223 : ℝ) / 1000000000000) ((997525003139 : ℝ) / 500000000000) ((1723144877 : ℝ) / 1000000000) ((17231448971 : ℝ) / 10000000000) ((28010594099 : ℝ) / 5000000000) ((56021188219 : ℝ) / 10000000000) := by row
lemma row_277 : Row 277 ((1998740043123 : ℝ) / 1000000000000) ((1998740043179 : ℝ) / 1000000000000) ((4317615643 : ℝ) / 2500000000) ((17270462773 : ℝ) / 10000000000) ((56240175051 : ℝ) / 10000000000) ((1757505471 : ℝ) / 312500000) := by row
lemma row_281 : Row 281 ((1001175075713 : ℝ) / 500000000000) ((2002350151483 : ℝ) / 1000000000000) ((4323980719 : ℝ) / 2500000000) ((17295923077 : ℝ) / 10000000000) ((56383546683 : ℝ) / 10000000000) ((3523971669 : ℝ) / 625000000) := by row
lemma row_283 : Row 283 ((2005908870287 : ℝ) / 1000000000000) ((401181774069 : ℝ) / 200000000000) ((8654246757 : ℝ) / 5000000000) ((3461698743 : ℝ) / 2000000000) ((28227234483 : ℝ) / 5000000000) ((56454468987 : ℝ) / 10000000000) := by row
lemma row_293 : Row 293 ((2009442439191 : ℝ) / 1000000000000) ((8037769757 : ℝ) / 4000000000) ((17369816111 : ℝ) / 10000000000) ((2171227039 : ℝ) / 1250000000) ((88752697 : ℝ) / 15625000) ((56801726101 : ℝ) / 10000000000) := by row
lemma row_307 : Row 307 ((1006427704237 : ℝ) / 500000000000) ((1006427704267 : ℝ) / 500000000000) ((872582619 : ℝ) / 500000000) ((17451652581 : ℝ) / 10000000000) ((11453695493 : ℝ) / 2000000000) ((28634238743 : ℝ) / 5000000000) := by row
lemma row_311 : Row 311 ((252014092183 : ℝ) / 125000000000) ((80644509501 : ℝ) / 40000000000) ((1092139451 : ℝ) / 625000000) ((17474231417 : ℝ) / 10000000000) ((57397929111 : ℝ) / 10000000000) ((14349482283 : ℝ) / 2500000000) := by row
lemma row_313 : Row 313 ((2019328171547 : ℝ) / 1000000000000) ((2019328171609 : ℝ) / 1000000000000) ((109283707 : ℝ) / 62500000) ((17485393321 : ℝ) / 10000000000) ((11492406379 : ℝ) / 2000000000) ((14365507979 : ℝ) / 2500000000) := by row
lemma row_317 : Row 317 ((80900922389 : ℝ) / 40000000000) ((505630764947 : ℝ) / 250000000000) ((8753733911 : ℝ) / 5000000000) ((17507468023 : ℝ) / 10000000000) ((449914201 : ℝ) / 78125000) ((57589017749 : ℝ) / 10000000000) := by row
lemma row_331 : Row 331 ((2025677633857 : ℝ) / 1000000000000) ((2025677633921 : ℝ) / 1000000000000) ((879111539 : ℝ) / 500000000) ((17582230981 : ℝ) / 10000000000) ((58021183743 : ℝ) / 10000000000) ((14505295941 : ℝ) / 2500000000) := by row
lemma row_337 : Row 337 ((2028698781893 : ℝ) / 1000000000000) ((1014349390979 : ℝ) / 500000000000) ((1100821563 : ℝ) / 625000000) ((17613145209 : ℝ) / 10000000000) ((58200829293 : ℝ) / 10000000000) ((29100414657 : ℝ) / 5000000000) := by row
lemma row_347 : Row 347 ((2031666140943 : ℝ) / 1000000000000) ((2031666141009 : ℝ) / 1000000000000) ((17663262223 : ℝ) / 10000000000) ((2207907803 : ℝ) / 1250000000) ((58493247789 : ℝ) / 10000000000) ((5849324781 : ℝ) / 1000000000) := by row
lemma row_349 : Row 349 ((2034547985323 : ℝ) / 1000000000000) ((203454798539 : ℝ) / 100000000000) ((4418270677 : ℝ) / 2500000000) ((17673082909 : ℝ) / 10000000000) ((14637679803 : ℝ) / 2500000000) ((58550719233 : ℝ) / 10000000000) := by row
lemma row_353 : Row 353 ((407482662967 : ℝ) / 200000000000) ((2037413314903 : ℝ) / 1000000000000) ((138222871 : ℝ) / 78125000) ((17692527689 : ℝ) / 10000000000) ((58664680559 : ℝ) / 10000000000) ((2933234029 : ℝ) / 500000000) := by row
lemma row_359 : Row 359 ((255030772003 : ℝ) / 125000000000) ((2040246176093 : ℝ) / 1000000000000) ((17721216243 : ℝ) / 10000000000) ((4430304111 : ℝ) / 2500000000) ((29416611937 : ℝ) / 5000000000) ((11766644779 : ℝ) / 2000000000) := by row
lemma row_367 : Row 367 ((127689480709 : ℝ) / 62500000000) ((1021515845707 : ℝ) / 500000000000) ((443965179 : ℝ) / 250000000) ((17758607361 : ℝ) / 10000000000) ((5905361847 : ℝ) / 1000000000) ((59053618491 : ℝ) / 10000000000) := by row
lemma row_373 : Row 373 ((255719560873 : ℝ) / 125000000000) ((409151297411 : ℝ) / 200000000000) ((8893015141 : ℝ) / 5000000000) ((17786030483 : ℝ) / 10000000000) ((29607892093 : ℝ) / 5000000000) ((59215784207 : ℝ) / 10000000000) := by row
lemma row_379 : Row 379 ((2048437452131 : ℝ) / 1000000000000) ((2048437452203 : ℝ) / 1000000000000) ((1781294257 : ℝ) / 1000000000) ((17812942771 : ℝ) / 10000000000) ((1484384051 : ℝ) / 250000000) ((59375362061 : ℝ) / 10000000000) := by row
lemma row_383 : Row 383 ((1025537987279 : ℝ) / 500000000000) ((2051075974631 : ℝ) / 1000000000000) ((1783060901 : ℝ) / 1000000000) ((17830609211 : ℝ) / 10000000000) ((59480349881 : ℝ) / 10000000000) ((29740174951 : ℝ) / 5000000000) := by row
lemma row_389 : Row 389 ((410737388123 : ℝ) / 200000000000) ((2053686940689 : ℝ) / 1000000000000) ((8928354259 : ℝ) / 5000000000) ((17856708719 : ℝ) / 10000000000) ((29817896713 : ℝ) / 5000000000) ((59635793447 : ℝ) / 10000000000) := by row
lemma row_397 : Row 397 ((1028128817351 : ℝ) / 500000000000) ((2056257634777 : ℝ) / 1000000000000) ((17890785823 : ℝ) / 10000000000) ((2236348253 : ℝ) / 1250000000) ((14959840699 : ℝ) / 2500000000) ((59839362817 : ℝ) / 10000000000) := by row
lemma row_401 : Row 401 ((2058776526389 : ℝ) / 1000000000000) ((411755305293 : ℝ) / 200000000000) ((4476881309 : ℝ) / 2500000000) ((17907525437 : ℝ) / 10000000000) ((59939614263 : ℝ) / 10000000000) ((14984903571 : ℝ) / 2500000000) := by row
lemma row_409 : Row 409 ((82450811679 : ℝ) / 40000000000) ((515317573013 : ℝ) / 250000000000) ((17940427099 : ℝ) / 10000000000) ((179404273 : ℝ) / 100000000) ((1202743031 : ℝ) / 200000000) ((60137151571 : ℝ) / 10000000000) := by row
lemma row_419 : Row 419 ((8254861119 : ℝ) / 4000000000) ((515928819957 : ℝ) / 250000000000) ((17980514431 : ℝ) / 10000000000) ((2247564329 : ℝ) / 1250000000) ((60378709189 : ℝ) / 10000000000) ((6037870921 : ℝ) / 1000000000) := by row
lemma row_421 : Row 421 ((1033050957297 : ℝ) / 500000000000) ((2066101914673 : ℝ) / 1000000000000) ((3597679613 : ℝ) / 2000000000) ((8994199133 : ℝ) / 5000000000) ((30213164163 : ℝ) / 5000000000) ((60426328347 : ℝ) / 10000000000) := by row
lemma row_431 : Row 431 ((1034238605753 : ℝ) / 500000000000) ((1034238605793 : ℝ) / 500000000000) ((18027172181 : ℝ) / 10000000000) ((9013586191 : ℝ) / 5000000000) ((60661080891 : ℝ) / 10000000000) ((3791317557 : ℝ) / 625000000) := by row
lemma row_433 : Row 433 ((3235620933 : ℝ) / 1562500000) ((2070797397201 : ℝ) / 1000000000000) ((4508700311 : ℝ) / 2500000000) ((3606960289 : ℝ) / 2000000000) ((6070737727 : ℝ) / 1000000000) ((60707377291 : ℝ) / 10000000000) := by row
lemma row_439 : Row 439 ((1036553432971 : ℝ) / 500000000000) ((259138358253 : ℝ) / 125000000000) ((18057444473 : ℝ) / 10000000000) ((9028722337 : ℝ) / 5000000000) ((1521124853 : ℝ) / 250000000) ((60844994141 : ℝ) / 10000000000) := by row
lemma row_443 : Row 443 ((207538477027 : ℝ) / 100000000000) ((2075384770353 : ℝ) / 1000000000000) ((18072340691 : ℝ) / 10000000000) ((4518085223 : ℝ) / 2500000000) ((6093569769 : ℝ) / 1000000000) ((60935697711 : ℝ) / 10000000000) := by row
lemma row_449 : Row 449 ((2077642106613 : ℝ) / 1000000000000) ((2077642106697 : ℝ) / 1000000000000) ((56544981 : ℝ) / 31250000) ((18094394121 : ℝ) / 10000000000) ((61070228867 : ℝ) / 10000000000) ((7633778611 : ℝ) / 1250000000) := by row
lemma row_457 : Row 457 ((415973855621 : ℝ) / 200000000000) ((207986927819 : ℝ) / 100000000000) ((9061635269 : ℝ) / 5000000000) ((18123270739 : ℝ) / 10000000000) ((30623416949 : ℝ) / 5000000000) ((61246833919 : ℝ) / 10000000000) := by row
lemma row_461 : Row 461 ((260257182739 : ℝ) / 125000000000) ((1041028730999 : ℝ) / 500000000000) ((18137489163 : ℝ) / 10000000000) ((4534372341 : ℝ) / 2500000000) ((61333980419 : ℝ) / 10000000000) ((1533349511 : ℝ) / 250000000) := by row
lemma row_463 : Row 463 ((521056664827 : ℝ) / 250000000000) ((416845331879 : ℝ) / 200000000000) ((18144544769 : ℝ) / 10000000000) ((1814454497 : ℝ) / 1000000000) ((6137727053 : ℝ) / 1000000000) ((61377270551 : ℝ) / 10000000000) := by row
lemma row_467 : Row 467 ((2086386486521 : ℝ) / 1000000000000) ((2086386486609 : ℝ) / 1000000000000) ((18158550249 : ℝ) / 10000000000) ((363171009 : ℝ) / 200000000) ((30731646283 : ℝ) / 5000000000) ((61463292587 : ℝ) / 10000000000) := by row
lemma row_479 : Row 479 ((4079155887 : ℝ) / 1953125000) ((2088527814233 : ℝ) / 1000000000000) ((3639948827 : ℝ) / 2000000000) ((1137484021 : ℝ) / 625000000) ((15429251491 : ℝ) / 2500000000) ((12343401197 : ℝ) / 2000000000) := by row
lemma row_487 : Row 487 ((130663468551 : ℝ) / 62500000000) ((1045307748453 : ℝ) / 500000000000) ((18226546049 : ℝ) / 10000000000) ((14581237 : ℝ) / 8000000) ((3094132061 : ℝ) / 500000000) ((61882641241 : ℝ) / 10000000000) := by row
lemma row_491 : Row 491 ((1046334442453 : ℝ) / 500000000000) ((2092668884997 : ℝ) / 1000000000000) ((18239755897 : ℝ) / 10000000000) ((9119878049 : ℝ) / 5000000000) ((61964441267 : ℝ) / 10000000000) ((7745555161 : ℝ) / 1250000000) := by row
lemma row_499 : Row 499 ((2094705544783 : ℝ) / 1000000000000) ((16757644359 : ℝ) / 8000000000) ((1826580459 : ℝ) / 1000000000) ((18265804791 : ℝ) / 10000000000) ((62126060947 : ℝ) / 10000000000) ((7765757621 : ℝ) / 1250000000) := by row
lemma row_503 : Row 503 ((2096709552799 : ℝ) / 1000000000000) ((524177388223 : ℝ) / 250000000000) ((18278647749 : ℝ) / 10000000000) ((365572959 : ℝ) / 200000000) ((6220590169 : ℝ) / 1000000000) ((62205901711 : ℝ) / 10000000000) := by row
lemma row_509 : Row 509 ((2098697624369 : ℝ) / 1000000000000) ((2098697624463 : ℝ) / 1000000000000) ((1143605741 : ℝ) / 625000000) ((18297692057 : ℝ) / 10000000000) ((12464896031 : ℝ) / 2000000000) ((3895280011 : ℝ) / 625000000) := by row
lemma row_521 : Row 521 ((2100662260911 : ℝ) / 1000000000000) ((1050331130503 : ℝ) / 500000000000) ((9167505187 : ℝ) / 5000000000) ((733400423 : ℝ) / 400000000) ((62557500407 : ℝ) / 10000000000) ((15639375107 : ℝ) / 2500000000) := by row
lemma row_523 : Row 523 ((2102581646707 : ℝ) / 1000000000000) ((2102581646803 : ℝ) / 1000000000000) ((18341133141 : ℝ) / 10000000000) ((9170566671 : ℝ) / 5000000000) ((6259581463 : ℝ) / 1000000000) ((62595814651 : ℝ) / 10000000000) := by row
lemma row_541 : Row 541 ((526123423149 : ℝ) / 250000000000) ((2104493692693 : ℝ) / 1000000000000) ((3679009037 : ℝ) / 2000000000) ((9197522693 : ℝ) / 5000000000) ((31467096389 : ℝ) / 5000000000) ((62934192799 : ℝ) / 10000000000) := by row
lemma row_547 : Row 547 ((2106342121431 : ℝ) / 1000000000000) ((2106342121529 : ℝ) / 1000000000000) ((4603138833 : ℝ) / 2500000000) ((18412555533 : ℝ) / 10000000000) ((31522244007 : ℝ) / 5000000000) ((12608897607 : ℝ) / 2000000000) := by row
lemma row_557 : Row 557 ((421634054999 : ℝ) / 200000000000) ((1054085137547 : ℝ) / 500000000000) ((9220625041 : ℝ) / 5000000000) ((18441250283 : ℝ) / 10000000000) ((63225652389 : ℝ) / 10000000000) ((6322565241 : ℝ) / 1000000000) := by row
lemma row_563 : Row 563 ((2109965607131 : ℝ) / 1000000000000) ((2109965607231 : ℝ) / 1000000000000) ((9229091003 : ℝ) / 5000000000) ((18458182207 : ℝ) / 10000000000) ((63332796271 : ℝ) / 10000000000) ((15833199073 : ℝ) / 2500000000) := by row
lemma row_569 : Row 569 ((422348361213 : ℝ) / 200000000000) ((1055870903083 : ℝ) / 500000000000) ((1847490627 : ℝ) / 1000000000) ((18474906471 : ℝ) / 10000000000) ((63438804331 : ℝ) / 10000000000) ((495615659 : ℝ) / 78125000) := by row
lemma row_571 : Row 571 ((2113499275309 : ℝ) / 1000000000000) ((2113499275411 : ℝ) / 1000000000000) ((9240217851 : ℝ) / 5000000000) ((18480435903 : ℝ) / 10000000000) ((31736946043 : ℝ) / 5000000000) ((63473892107 : ℝ) / 10000000000) := by row
lemma row_577 : Row 577 ((1057625294397 : ℝ) / 500000000000) ((2115250588897 : ℝ) / 1000000000000) ((3699378087 : ℝ) / 2000000000) ((4624222659 : ℝ) / 2500000000) ((12715684531 : ℝ) / 2000000000) ((15894605669 : ℝ) / 2500000000) := by row
lemma row_587 : Row 587 ((2116983691047 : ℝ) / 1000000000000) ((2116983691151 : ℝ) / 1000000000000) ((18523879743 : ℝ) / 10000000000) ((2315484993 : ℝ) / 1250000000) ((15937562047 : ℝ) / 2500000000) ((63750248209 : ℝ) / 10000000000) := by row
lemma row_593 : Row 593 ((2118687268559 : ℝ) / 1000000000000) ((264835908583 : ℝ) / 125000000000) ((4634954813 : ℝ) / 2500000000) ((18539819453 : ℝ) / 10000000000) ((63851943979 : ℝ) / 10000000000) ((7981493 : ℝ) / 1250000) := by row
lemma row_599 : Row 599 ((2120373609199 : ℝ) / 1000000000000) ((424074721861 : ℝ) / 200000000000) ((4638893327 : ℝ) / 2500000000) ((18555573509 : ℝ) / 10000000000) ((63952615971 : ℝ) / 10000000000) ((7994076999 : ℝ) / 1250000000) := by row
lemma row_601 : Row 601 ((53051076457 : ℝ) / 25000000000) ((2122043058387 : ℝ) / 1000000000000) ((18560784147 : ℝ) / 10000000000) ((4640196087 : ℝ) / 2500000000) ((12797189867 : ℝ) / 2000000000) ((15996487339 : ℝ) / 2500000000) := by row
lemma row_607 : Row 607 ((212370695179 : ℝ) / 100000000000) ((1061853475949 : ℝ) / 500000000000) ((1161018573 : ℝ) / 625000000) ((18576297369 : ℝ) / 10000000000) ((640852879 : ℝ) / 100000000) ((64085287921 : ℝ) / 10000000000) := by row
lemma row_613 : Row 613 ((2125354398247 : ℝ) / 1000000000000) ((531338599589 : ℝ) / 250000000000) ((18591633923 : ℝ) / 10000000000) ((4647908531 : ℝ) / 2500000000) ((64183649349 : ℝ) / 10000000000) ((6418364937 : ℝ) / 1000000000) := by row
lemma row_617 : Row 617 ((2126985719617 : ℝ) / 1000000000000) ((2126985719727 : ℝ) / 1000000000000) ((18601762351 : ℝ) / 10000000000) ((2325220319 : ℝ) / 1250000000) ((64248690229 : ℝ) / 10000000000) ((256994761 : ℝ) / 40000000) := by row
lemma row_619 : Row 619 ((2128606465159 : ℝ) / 1000000000000) ((212860646527 : ℝ) / 100000000000) ((18606798149 : ℝ) / 10000000000) ((372135967 : ℝ) / 200000000) ((16070263179 : ℝ) / 2500000000) ((64281052737 : ℝ) / 10000000000) := by row
lemma row_631 : Row 631 ((532555493511 : ℝ) / 250000000000) ((532555493539 : ℝ) / 250000000000) ((9318311689 : ℝ) / 5000000000) ((18636623579 : ℝ) / 10000000000) ((12894611723 : ℝ) / 2000000000) ((16118264659 : ℝ) / 2500000000) := by row
lemma row_641 : Row 641 ((2131806760097 : ℝ) / 1000000000000) ((213180676021 : ℝ) / 100000000000) ((933049077 : ℝ) / 500000000) ((18660981741 : ℝ) / 10000000000) ((64630294559 : ℝ) / 10000000000) ((3231514729 : ℝ) / 500000000) := by row
lemma row_643 : Row 643 ((2133366822499 : ℝ) / 1000000000000) ((2133366822613 : ℝ) / 1000000000000) ((18665800513 : ℝ) / 10000000000) ((9332900357 : ℝ) / 5000000000) ((1010335113 : ℝ) / 156250000) ((64661447253 : ℝ) / 10000000000) := by row
lemma row_647 : Row 647 ((533730508113 : ℝ) / 250000000000) ((2134922032567 : ℝ) / 1000000000000) ((4668846687 : ℝ) / 2500000000) ((18675386949 : ℝ) / 10000000000) ((12944692587 : ℝ) / 2000000000) ((16180865739 : ℝ) / 2500000000) := by row
lemma row_653 : Row 653 ((1068233813753 : ℝ) / 500000000000) ((1068233813811 : ℝ) / 500000000000) ((4672409637 : ℝ) / 2500000000) ((18689638749 : ℝ) / 10000000000) ((32407885641 : ℝ) / 5000000000) ((64815771303 : ℝ) / 10000000000) := by row
lemma row_659 : Row 659 ((1068999510537 : ℝ) / 500000000000) ((2137999021191 : ℝ) / 1000000000000) ((1870373999 : ℝ) / 1000000000) ((18703740191 : ℝ) / 10000000000) ((12981447067 : ℝ) / 2000000000) ((16226808839 : ℝ) / 2500000000) := by row
lemma row_661 : Row 661 ((534879117939 : ℝ) / 250000000000) ((1069758235937 : ℝ) / 500000000000) ((18708407571 : ℝ) / 10000000000) ((4677101943 : ℝ) / 2500000000) ((16234384597 : ℝ) / 2500000000) ((64937538409 : ℝ) / 10000000000) := by row
lemma row_673 : Row 673 ((107051466553 : ℝ) / 50000000000) ((2141029331179 : ℝ) / 1000000000000) ((187360751 : ℝ) / 100000000) ((18736075301 : ℝ) / 10000000000) ((32558726643 : ℝ) / 5000000000) ((65117453307 : ℝ) / 10000000000) := by row
lemma row_677 : Row 677 ((2142515215161 : ℝ) / 1000000000000) ((2142515215281 : ℝ) / 1000000000000) ((9372585677 : ℝ) / 5000000000) ((3749034311 : ℝ) / 2000000000) ((65176712719 : ℝ) / 10000000000) ((3258835637 : ℝ) / 500000000) := by row
lemma row_683 : Row 683 ((428798464007 : ℝ) / 200000000000) ((535998080039 : ℝ) / 250000000000) ((9379350071 : ℝ) / 5000000000) ((18758700343 : ℝ) / 10000000000) ((13052989717 : ℝ) / 2000000000) ((32632474303 : ℝ) / 5000000000) := by row
lemma row_691 : Row 691 ((1072728224439 : ℝ) / 500000000000) ((2145456449 : ℝ) / 1000000000) ((18776526843 : ℝ) / 10000000000) ((4694131761 : ℝ) / 2500000000) ((65381398227 : ℝ) / 10000000000) ((8172674781 : ℝ) / 1250000000) := by row
lemma row_701 : Row 701 ((3354536917 : ℝ) / 1562500000) ((2146903627003 : ℝ) / 1000000000000) ((9399239249 : ℝ) / 5000000000) ((18798478699 : ℝ) / 10000000000) ((3276253943 : ℝ) / 500000000) ((65525078881 : ℝ) / 10000000000) := by row
lemma row_709 : Row 709 ((2148330160403 : ℝ) / 1000000000000) ((2148330160527 : ℝ) / 1000000000000) ((1881578153 : ℝ) / 1000000000) ((18815781731 : ℝ) / 10000000000) ((13127711051 : ℝ) / 2000000000) ((16409638819 : ℝ) / 2500000000) := by row
lemma row_719 : Row 719 ((1074870298819 : ℝ) / 500000000000) ((2149740597763 : ℝ) / 1000000000000) ((588659269 : ℝ) / 312500000) ((18837096809 : ℝ) / 10000000000) ((65778613567 : ℝ) / 10000000000) ((16444653397 : ℝ) / 2500000000) := by row
lemma row_727 : Row 727 ((1075565709111 : ℝ) / 500000000000) ((537782854587 : ℝ) / 250000000000) ((3770780847 : ℝ) / 2000000000) ((4713476109 : ℝ) / 2500000000) ((13177852953 : ℝ) / 2000000000) ((32944632393 : ℝ) / 5000000000) := by row
lemma row_733 : Row 733 ((53812673351 : ℝ) / 25000000000) ((2152506934167 : ℝ) / 1000000000000) ((471659269 : ℝ) / 250000000) ((18866370961 : ℝ) / 10000000000) ((4123216063 : ℝ) / 625000000) ((65971457029 : ℝ) / 10000000000) := by row
lemma row_739 : Row 739 ((53846779763 : ℝ) / 25000000000) ((269233898831 : ℝ) / 125000000000) ((18878720323 : ℝ) / 10000000000) ((4719680131 : ℝ) / 2500000000) ((66052979199 : ℝ) / 10000000000) ((3302648961 : ℝ) / 500000000) := by row
lemma row_743 : Row 743 ((538806092623 : ℝ) / 250000000000) ((2155224370621 : ℝ) / 1000000000000) ((94434447 : ℝ) / 50000000) ((18886889601 : ℝ) / 10000000000) ((66106960437 : ℝ) / 10000000000) ((33053480229 : ℝ) / 5000000000) := by row
lemma row_751 : Row 751 ((269571283189 : ℝ) / 125000000000) ((1078285132821 : ℝ) / 500000000000) ((3780615343 : ℝ) / 2000000000) ((4725769229 : ℝ) / 2500000000) ((66214056507 : ℝ) / 10000000000) ((4138378533 : ℝ) / 625000000) := by row
lemma row_757 : Row 757 ((1078950911717 : ℝ) / 500000000000) ((431580364713 : ℝ) / 200000000000) ((18915087493 : ℝ) / 10000000000) ((9457543847 : ℝ) / 5000000000) ((16573408131 : ℝ) / 2500000000) ((13258726509 : ℝ) / 2000000000) := by row
lemma row_761 : Row 761 ((2159222827397 : ℝ) / 1000000000000) ((2159222827529 : ℝ) / 1000000000000) ((9461516987 : ℝ) / 5000000000) ((756921367 : ℝ) / 400000000) ((518330731 : ℝ) / 78125000) ((66346333589 : ℝ) / 10000000000) := by row
lemma row_769 : Row 769 ((2160536887843 : ℝ) / 1000000000000) ((270067110997 : ℝ) / 125000000000) ((18938783719 : ℝ) / 10000000000) ((236734799 : ℝ) / 125000000) ((13290181937 : ℝ) / 2000000000) ((33225454853 : ℝ) / 5000000000) := by row
lemma row_773 : Row 773 ((54045931949 : ℝ) / 25000000000) ((1080918639047 : ℝ) / 500000000000) ((18946588059 : ℝ) / 10000000000) ((947329413 : ℝ) / 500000000) ((2660111619 : ℝ) / 400000000) ((2078212203 : ℝ) / 312500000) := by row
lemma row_787 : Row 787 ((108156546951 : ℝ) / 50000000000) ((432626187831 : ℝ) / 200000000000) ((18973541847 : ℝ) / 10000000000) ((592923189 : ℝ) / 312500000) ((33341141237 : ℝ) / 5000000000) ((13336456499 : ℝ) / 2000000000) := by row
lemma row_797 : Row 797 ((43288031741 : ℝ) / 20000000000) ((1082200793593 : ℝ) / 500000000000) ((1187028697 : ℝ) / 625000000) ((18992459353 : ℝ) / 10000000000) ((66808546777 : ℝ) / 10000000000) ((33404273399 : ℝ) / 5000000000) := by row
lemma row_809 : Row 809 ((1082828146097 : ℝ) / 500000000000) ((2165656292331 : ℝ) / 1000000000000) ((4753700731 : ℝ) / 2500000000) ((6084737 : ℝ) / 3200000) ((1673949729 : ℝ) / 250000000) ((66957989181 : ℝ) / 10000000000) := by row
lemma row_811 : Row 811 ((2166892386137 : ℝ) / 1000000000000) ((86675695451 : ℝ) / 40000000000) ((3803697967 : ℝ) / 2000000000) ((4754622509 : ℝ) / 2500000000) ((66982680531 : ℝ) / 10000000000) ((8372835069 : ℝ) / 1250000000) := by row
lemma row_821 : Row 821 ((2168125431759 : ℝ) / 1000000000000) ((1084062715949 : ℝ) / 500000000000) ((1189798061 : ℝ) / 625000000) ((19036769177 : ℝ) / 10000000000) ((16776307771 : ℝ) / 2500000000) ((13421046221 : ℝ) / 2000000000) := by row
lemma row_823 : Row 823 ((433868691711 : ℝ) / 200000000000) ((433868691739 : ℝ) / 200000000000) ((19040394103 : ℝ) / 10000000000) ((297506161 : ℝ) / 156250000) ((16782390499 : ℝ) / 2500000000) ((67129562017 : ℝ) / 10000000000) := by row
lemma row_827 : Row 827 ((2170558525383 : ℝ) / 1000000000000) ((542639631381 : ℝ) / 250000000000) ((2380951761 : ℝ) / 1250000000) ((19047614289 : ℝ) / 10000000000) ((3358902347 : ℝ) / 500000000) ((67178046961 : ℝ) / 10000000000) := by row
lemma row_829 : Row 829 ((86870708609 : ℝ) / 40000000000) ((2171767715367 : ℝ) / 1000000000000) ((19051209051 : ℝ) / 10000000000) ((4762802313 : ℝ) / 2500000000) ((67202201541 : ℝ) / 10000000000) ((33601100781 : ℝ) / 5000000000) := by row
lemma row_839 : Row 839 ((1086486993921 : ℝ) / 500000000000) ((434594797597 : ℝ) / 200000000000) ((381380713 : ℝ) / 200000000) ((19069035851 : ℝ) / 10000000000) ((33661053527 : ℝ) / 5000000000) ((2692884283 : ℝ) / 400000000) := by row
lemma row_853 : Row 853 ((434833176591 : ℝ) / 200000000000) ((2174165883099 : ℝ) / 1000000000000) ((149168649 : ℝ) / 78125000) ((19093587273 : ℝ) / 10000000000) ((8435949433 : ℝ) / 1250000000) ((13497519097 : ℝ) / 2000000000) := by row
lemma row_857 : Row 857 ((2175338215897 : ℝ) / 1000000000000) ((1087669108021 : ℝ) / 500000000000) ((37305697 : ℝ) / 19531250) ((3820103413 : ℝ) / 2000000000) ((2701375167 : ℝ) / 400000000) ((16883594799 : ℝ) / 2500000000) := by row
lemma row_859 : Row 859 ((27206313463 : ℝ) / 12500000000) ((1088252538593 : ℝ) / 500000000000) ((19103967849 : ℝ) / 10000000000) ((382079361 : ℝ) / 200000000) ((67557689209 : ℝ) / 10000000000) ((6755768923 : ℝ) / 1000000000) := by row
lemma row_863 : Row 863 ((2177669221393 : ℝ) / 1000000000000) ((108883461077 : ℝ) / 50000000000) ((1911084223 : ℝ) / 1000000000) ((19110842431 : ℝ) / 10000000000) ((676041469 : ℝ) / 100000000) ((67604146921 : ℝ) / 10000000000) := by row
lemma row_877 : Row 877 ((272353496243 : ℝ) / 125000000000) ((544706992523 : ℝ) / 250000000000) ((19134617663 : ℝ) / 10000000000) ((2391827233 : ℝ) / 1250000000) ((67765069913 : ℝ) / 10000000000) ((33882534967 : ℝ) / 5000000000) := by row
lemma row_881 : Row 881 ((2179968220799 : ℝ) / 1000000000000) ((544992055237 : ℝ) / 250000000000) ((9570665359 : ℝ) / 5000000000) ((19141330919 : ℝ) / 10000000000) ((67810576249 : ℝ) / 10000000000) ((6781057627 : ℝ) / 1000000000) := by row
lemma row_883 : Row 883 ((1090551647289 : ℝ) / 500000000000) ((272637911841 : ℝ) / 125000000000) ((9572337071 : ℝ) / 5000000000) ((19144674343 : ℝ) / 10000000000) ((16958312999 : ℝ) / 2500000000) ((67833252017 : ℝ) / 10000000000) := by row
lemma row_887 : Row 887 ((2182235797409 : ℝ) / 1000000000000) ((54555894939 : ℝ) / 25000000000) ((3830267 : ℝ) / 2000000) ((19151335201 : ℝ) / 10000000000) ((67878449813 : ℝ) / 10000000000) ((33939224917 : ℝ) / 5000000000) := by row
lemma row_907 : Row 907 ((545840798281 : ℝ) / 250000000000) ((545840798319 : ℝ) / 250000000000) ((19184130277 : ℝ) / 10000000000) ((9592065239 : ℝ) / 5000000000) ((68101424491 : ℝ) / 10000000000) ((532042379 : ℝ) / 78125000) := by row
lemma row_911 : Row 911 ((546116432239 : ℝ) / 250000000000) ((2184465729109 : ℝ) / 1000000000000) ((9595294899 : ℝ) / 5000000000) ((19190589999 : ℝ) / 10000000000) ((34072714481 : ℝ) / 5000000000) ((68145428983 : ℝ) / 10000000000) := by row
lemma row_919 : Row 919 ((546390855949 : ℝ) / 250000000000) ((43711268479 : ℝ) / 20000000000) ((19203411819 : ℝ) / 10000000000) ((960170601 : ℝ) / 500000000) ((68232861213 : ℝ) / 10000000000) ((34116430617 : ℝ) / 5000000000) := by row
lemma row_929 : Row 929 ((2186651563077 : ℝ) / 1000000000000) ((68332861351 : ℝ) / 31250000000) ((384385211 : ℝ) / 200000000) ((19219260751 : ℝ) / 10000000000) ((34170543689 : ℝ) / 5000000000) ((68341087399 : ℝ) / 10000000000) := by row
lemma row_937 : Row 937 ((2187727989341 : ℝ) / 1000000000000) ((2187727989497 : ℝ) / 1000000000000) ((9615899687 : ℝ) / 5000000000) ((769271983 : ℝ) / 400000000) ((17106708203 : ℝ) / 2500000000) ((68426832833 : ℝ) / 10000000000) := by row
lemma row_941 : Row 941 ((5471988063 : ℝ) / 2500000000) ((2188795225357 : ℝ) / 1000000000000) ((2404752857 : ℝ) / 1250000000) ((19238023057 : ℝ) / 10000000000) ((13693886277 : ℝ) / 2000000000) ((34234715703 : ℝ) / 5000000000) := by row
lemma row_947 : Row 947 ((273732240557 : ℝ) / 125000000000) ((1094928962307 : ℝ) / 500000000000) ((19247301457 : ℝ) / 10000000000) ((9623650829 : ℝ) / 5000000000) ((68532990921 : ℝ) / 10000000000) ((34266495471 : ℝ) / 5000000000) := by row
lemma row_953 : Row 953 ((438182778133 : ℝ) / 200000000000) ((273864236353 : ℝ) / 125000000000) ((2407064117 : ℝ) / 1250000000) ((19256513137 : ℝ) / 10000000000) ((34298074513 : ℝ) / 5000000000) ((68596149047 : ℝ) / 10000000000) := by row
lemma row_967 : Row 967 ((68498850269 : ℝ) / 31250000000) ((34249425137 : ℝ) / 15625000000) ((9638875221 : ℝ) / 5000000000) ((19277750643 : ℝ) / 10000000000) ((4296374059 : ℝ) / 625000000) ((13748396993 : ℝ) / 2000000000) := by row
lemma row_971 : Row 971 ((2192997334771 : ℝ) / 1000000000000) ((548249333733 : ℝ) / 250000000000) ((301308651 : ℝ) / 156250000) ((3856750773 : ℝ) / 2000000000) ((2149477021 : ℝ) / 312500000) ((68783264693 : ℝ) / 10000000000) := by row
lemma row_977 : Row 977 ((274253400111 : ℝ) / 125000000000) ((43880544021 : ℝ) / 20000000000) ((1929270559 : ℝ) / 1000000000) ((19292705791 : ℝ) / 10000000000) ((6884486651 : ℝ) / 1000000000) ((68844866531 : ℝ) / 10000000000) := by row
lemma row_983 : Row 983 ((2195050742341 : ℝ) / 1000000000000) ((274381342813 : ℝ) / 125000000000) ((772063791 : ℝ) / 400000000) ((603174843 : ℝ) / 312500000) ((68906091191 : ℝ) / 10000000000) ((17226522803 : ℝ) / 2500000000) := by row
lemma row_991 : Row 991 ((1098034018169 : ℝ) / 500000000000) ((1098034018251 : ℝ) / 500000000000) ((301771107 : ℝ) / 156250000) ((19313351049 : ℝ) / 10000000000) ((68987145333 : ℝ) / 10000000000) ((34493572677 : ℝ) / 5000000000) := by row
lemma row_997 : Row 997 ((2197077118073 : ℝ) / 1000000000000) ((1098538559119 : ℝ) / 500000000000) ((966104841 : ℝ) / 500000000) ((19322097021 : ℝ) / 10000000000) ((69047507689 : ℝ) / 10000000000) ((6904750771 : ℝ) / 1000000000) := by row
lemma row_1009 : Row 1009 ((21980801271 : ℝ) / 10000000000) ((1099040063633 : ℝ) / 500000000000) ((4834852347 : ℝ) / 2500000000) ((19339409589 : ℝ) / 10000000000) ((69167150193 : ℝ) / 10000000000) ((34583575107 : ℝ) / 5000000000) := by row
lemma row_1013 : Row 1013 ((2199071207377 : ℝ) / 1000000000000) ((274883900943 : ℝ) / 125000000000) ((19345127931 : ℝ) / 10000000000) ((4836282033 : ℝ) / 2500000000) ((8650839379 : ℝ) / 1250000000) ((69206715053 : ℝ) / 10000000000) := by row
lemma row_1019 : Row 1019 ((34375912097 : ℝ) / 15625000000) ((275007296797 : ℝ) / 125000000000) ((3870731493 : ℝ) / 2000000000) ((9676828833 : ℝ) / 5000000000) ((34632885161 : ℝ) / 5000000000) ((69265770343 : ℝ) / 10000000000) := by row
lemma row_1021 : Row 1021 ((550259932119 : ℝ) / 250000000000) ((440207945729 : ℝ) / 200000000000) ((9678243939 : ℝ) / 5000000000) ((19356488079 : ℝ) / 10000000000) ((69285378171 : ℝ) / 10000000000) ((4330336137 : ℝ) / 625000000) := by row
lemma row_1031 : Row 1031 ((440403832081 : ℝ) / 200000000000) ((88080766423 : ℝ) / 40000000000) ((9685272707 : ℝ) / 5000000000) ((3874109123 : ℝ) / 2000000000) ((6938284483 : ℝ) / 1000000000) ((69382844851 : ℝ) / 10000000000) := by row
lemma row_1033 : Row 1033 ((2202989092509 : ℝ) / 1000000000000) ((55074727317 : ℝ) / 25000000000) ((96866691 : ℝ) / 50000000) ((19373338401 : ℝ) / 10000000000) ((69402224681 : ℝ) / 10000000000) ((34701112351 : ℝ) / 5000000000) := by row
lemma row_1039 : Row 1039 ((13774732167 : ℝ) / 6250000000) ((550989286723 : ℝ) / 250000000000) ((3876335917 : ℝ) / 2000000000) ((9690839893 : ℝ) / 5000000000) ((694601399 : ℝ) / 100000000) ((69460139921 : ℝ) / 10000000000) := by row
lemma row_1049 : Row 1049 ((2204919610627 : ℝ) / 1000000000000) ((5512299027 : ℝ) / 2500000000) ((9697730089 : ℝ) / 5000000000) ((19395460379 : ℝ) / 10000000000) ((69555926073 : ℝ) / 10000000000) ((34777963047 : ℝ) / 5000000000) := by row
lemma row_1051 : Row 1051 ((2205872899473 : ℝ) / 1000000000000) ((2205872899647 : ℝ) / 1000000000000) ((3879639653 : ℝ) / 2000000000) ((9699099233 : ℝ) / 5000000000) ((34787486849 : ℝ) / 5000000000) ((69574973719 : ℝ) / 10000000000) := by row
lemma row_1061 : Row 1061 ((1103412187129 : ℝ) / 500000000000) ((2206824374433 : ℝ) / 1000000000000) ((19411799893 : ℝ) / 10000000000) ((9705900047 : ℝ) / 5000000000) ((4354354461 : ℝ) / 625000000) ((69669671397 : ℝ) / 10000000000) := by row
lemma row_1063 : Row 1063 ((1103883440663 : ℝ) / 500000000000) ((1103883440751 : ℝ) / 500000000000) ((9707251313 : ℝ) / 5000000000) ((19414502827 : ℝ) / 10000000000) ((69688503773 : ℝ) / 10000000000) ((34844251897 : ℝ) / 5000000000) := by row
lemma row_1069 : Row 1069 ((1104353807549 : ℝ) / 500000000000) ((88348304611 : ℝ) / 40000000000) ((4855644017 : ℝ) / 2500000000) ((19422576269 : ℝ) / 10000000000) ((697447891 : ℝ) / 100000000) ((69744789121 : ℝ) / 10000000000) := by row
lemma row_1087 : Row 1087 ((2209643068793 : ℝ) / 1000000000000) ((2209643068971 : ℝ) / 1000000000000) ((19446488993 : ℝ) / 10000000000) ((9723244597 : ℝ) / 5000000000) ((69911768861 : ℝ) / 10000000000) ((34955884441 : ℝ) / 5000000000) := by row
lemma row_1091 : Row 1091 ((1105281515997 : ℝ) / 500000000000) ((2210563032173 : ℝ) / 1000000000000) ((19451741519 : ℝ) / 10000000000) ((486293543 : ℝ) / 250000000) ((8743562481 : ℝ) / 1250000000) ((69948499869 : ℝ) / 10000000000) := by row
lemma row_1093 : Row 1093 ((1105739811139 : ℝ) / 500000000000) ((1105739811229 : ℝ) / 500000000000) ((3890871907 : ℝ) / 2000000000) ((2431794967 : ℝ) / 1250000000) ((69966814871 : ℝ) / 10000000000) ((17491703723 : ℝ) / 2500000000) := by row
lemma row_1097 : Row 1097 ((2212394535361 : ℝ) / 1000000000000) ((1106197267771 : ℝ) / 500000000000) ((19459579179 : ℝ) / 10000000000) ((972978969 : ℝ) / 500000000) ((4375209037 : ℝ) / 625000000) ((70003344613 : ℝ) / 10000000000) := by row
lemma row_1103 : Row 1103 ((2213306112389 : ℝ) / 1000000000000) ((2213306112571 : ℝ) / 1000000000000) ((2433421 : ℝ) / 1250000) ((19467368201 : ℝ) / 10000000000) ((35028945091 : ℝ) / 5000000000) ((70057890203 : ℝ) / 10000000000) := by row
lemma row_1109 : Row 1109 ((1107106365351 : ℝ) / 500000000000) ((442842546177 : ℝ) / 200000000000) ((9737554277 : ℝ) / 5000000000) ((3895021751 : ℝ) / 2000000000) ((70112139863 : ℝ) / 10000000000) ((17528034971 : ℝ) / 2500000000) := by row
lemma row_1117 : Row 1117 ((2215114443957 : ℝ) / 1000000000000) ((2215114444141 : ℝ) / 1000000000000) ((19485355181 : ℝ) / 10000000000) ((9742677691 : ℝ) / 5000000000) ((3509200899 : ℝ) / 500000000) ((70184018001 : ℝ) / 10000000000) := by row
lemma row_1123 : Row 1123 ((69250303097 : ℝ) / 31250000000) ((2216009699289 : ℝ) / 1000000000000) ((19492985283 : ℝ) / 10000000000) ((4873246371 : ℝ) / 2500000000) ((70237589537 : ℝ) / 10000000000) ((35118794779 : ℝ) / 5000000000) := by row
lemma row_1129 : Row 1129 ((1108450085527 : ℝ) / 500000000000) ((55422504281 : ℝ) / 25000000000) ((4875142239 : ℝ) / 2500000000) ((19500569157 : ℝ) / 10000000000) ((70290875631 : ℝ) / 10000000000) ((17572718913 : ℝ) / 2500000000) := by row
lemma row_1151 : Row 1151 ((1108892955323 : ℝ) / 500000000000) ((2217785910833 : ℝ) / 1000000000000) ((1220499189 : ℝ) / 625000000) ((781119489 : ℝ) / 400000000) ((70483864077 : ℝ) / 10000000000) ((35241932049 : ℝ) / 5000000000) := by row
lemma row_1153 : Row 1153 ((277331840047 : ℝ) / 125000000000) ((554663680141 : ℝ) / 250000000000) ((9765224927 : ℝ) / 5000000000) ((3906090011 : ℝ) / 2000000000) ((8812653149 : ℝ) / 1250000000) ((70501225213 : ℝ) / 10000000000) := by row
lemma row_1163 : Row 1163 ((277440252883 : ℝ) / 125000000000) ((2219522023253 : ℝ) / 1000000000000) ((19542691269 : ℝ) / 10000000000) ((1954269147 : ℝ) / 1000000000) ((14117516303 : ℝ) / 2000000000) ((2205861923 : ℝ) / 312500000) := by row
lemma row_1171 : Row 1171 ((2220381868291 : ℝ) / 1000000000000) ((2220381868481 : ℝ) / 1000000000000) ((3910479639 : ℝ) / 2000000000) ((4888099599 : ℝ) / 2500000000) ((565249069 : ℝ) / 80000000) ((35328066823 : ℝ) / 5000000000) := by row
lemma row_1181 : Row 1181 ((444247167851 : ℝ) / 200000000000) ((1110617919723 : ℝ) / 500000000000) ((19564425941 : ℝ) / 10000000000) ((9782213071 : ℝ) / 5000000000) ((70741168151 : ℝ) / 10000000000) ((17685292043 : ℝ) / 2500000000) := by row
lemma row_1187 : Row 1187 ((444416515861 : ℝ) / 200000000000) ((2222082579497 : ℝ) / 1000000000000) ((782863477 : ℝ) / 400000000) ((9785793563 : ℝ) / 5000000000) ((2212245123 : ℝ) / 312500000) ((70791843957 : ℝ) / 10000000000) := by row
lemma row_1193 : Row 1193 ((277865629911 : ℝ) / 125000000000) ((2222925039481 : ℝ) / 1000000000000) ((9789353359 : ℝ) / 5000000000) ((19578706919 : ℝ) / 10000000000) ((7084226421 : ℝ) / 1000000000) ((70842264231 : ℝ) / 10000000000) := by row
lemma row_1201 : Row 1201 ((444752652451 : ℝ) / 200000000000) ((2223763262449 : ℝ) / 1000000000000) ((1958813647 : ℝ) / 1000000000) ((19588136671 : ℝ) / 10000000000) ((7090909821 : ℝ) / 1000000000) ((70909098231 : ℝ) / 10000000000) := by row
lemma row_1213 : Row 1213 ((1112297950861 : ℝ) / 500000000000) ((2224595901917 : ℝ) / 1000000000000) ((980107377 : ℝ) / 500000000) ((19602147741 : ℝ) / 10000000000) ((71008519079 : ℝ) / 10000000000) ((710085191 : ℝ) / 100000000) := by row
lemma row_1217 : Row 1217 ((222542030403 : ℝ) / 100000000000) ((1112710152113 : ℝ) / 500000000000) ((4901695697 : ℝ) / 2500000000) ((19606782989 : ℝ) / 10000000000) ((71041440919 : ℝ) / 10000000000) ((3552072047 : ℝ) / 500000000) := by row
lemma row_1223 : Row 1223 ((556560499179 : ℝ) / 250000000000) ((2226241996913 : ℝ) / 1000000000000) ((19613703173 : ℝ) / 10000000000) ((9806851687 : ℝ) / 5000000000) ((35545310673 : ℝ) / 5000000000) ((71090621367 : ℝ) / 10000000000) := by row
lemma row_1229 : Row 1229 ((556764914551 : ℝ) / 250000000000) ((1113529829201 : ℝ) / 500000000000) ((19620584939 : ℝ) / 10000000000) ((981029257 : ℝ) / 500000000) ((14227912217 : ℝ) / 2000000000) ((35569780553 : ℝ) / 5000000000) := by row
lemma row_1231 : Row 1231 ((1113936663927 : ℝ) / 500000000000) ((2227873328053 : ℝ) / 1000000000000) ((19622870349 : ℝ) / 10000000000) ((392457411 : ℝ) / 200000000) ((71155821251 : ℝ) / 10000000000) ((8894477659 : ℝ) / 1250000000) := by row
lemma row_1237 : Row 1237 ((1114342837769 : ℝ) / 500000000000) ((1114342837869 : ℝ) / 500000000000) ((19629701253 : ℝ) / 10000000000) ((9814850727 : ℝ) / 5000000000) ((71204443713 : ℝ) / 10000000000) ((35602221867 : ℝ) / 5000000000) := by row
lemma row_1249 : Row 1249 ((89179763319 : ℝ) / 40000000000) ((278686760397 : ℝ) / 125000000000) ((9821625203 : ℝ) / 5000000000) ((19643250607 : ℝ) / 10000000000) ((71300985091 : ℝ) / 10000000000) ((8912623139 : ℝ) / 1250000000) := by row
lemma row_1259 : Row 1259 ((2230294723487 : ℝ) / 1000000000000) ((2230294723689 : ℝ) / 1000000000000) ((19654428467 : ℝ) / 10000000000) ((4913607167 : ℝ) / 2500000000) ((7138073033 : ℝ) / 1000000000) ((71380730351 : ℝ) / 10000000000) := by row
lemma row_1277 : Row 1277 ((1115544502331 : ℝ) / 500000000000) ((446217800973 : ℝ) / 200000000000) ((4918574047 : ℝ) / 2500000000) ((19674296389 : ℝ) / 10000000000) ((1430453771 : ℝ) / 200000000) ((71522688571 : ℝ) / 10000000000) := by row
lemma row_1279 : Row 1279 ((1115936045009 : ℝ) / 500000000000) ((1115936045111 : ℝ) / 500000000000) ((1967648399 : ℝ) / 1000000000) ((19676484191 : ℝ) / 10000000000) ((14307667601 : ℝ) / 2000000000) ((35769169013 : ℝ) / 5000000000) := by row
lemma row_1283 : Row 1283 ((1116326975423 : ℝ) / 500000000000) ((2232653951051 : ℝ) / 1000000000000) ((9840423959 : ℝ) / 5000000000) ((19680848119 : ℝ) / 10000000000) ((17892390909 : ℝ) / 2500000000) ((71569563657 : ℝ) / 10000000000) := by row
lemma row_1289 : Row 1289 ((279179171759 : ℝ) / 125000000000) ((1116716687139 : ℝ) / 500000000000) ((984368241 : ℝ) / 500000000) ((19687365021 : ℝ) / 10000000000) ((71616220019 : ℝ) / 10000000000) ((1790405501 : ℝ) / 250000000) := by row
lemma row_1291 : Row 1291 ((1117104584631 : ℝ) / 500000000000) ((2234209169469 : ℝ) / 1000000000000) ((19689529441 : ℝ) / 10000000000) ((9844764821 : ℝ) / 5000000000) ((35815861949 : ℝ) / 5000000000) ((71631723919 : ℝ) / 10000000000) := by row
lemma row_1297 : Row 1297 ((11174918813 : ℝ) / 5000000000) ((279372970351 : ℝ) / 125000000000) ((307750007 : ℝ) / 156250000) ((19696000649 : ℝ) / 10000000000) ((71678091833 : ℝ) / 10000000000) ((35839045927 : ℝ) / 5000000000) := by row
lemma row_1301 : Row 1301 ((2235754772623 : ℝ) / 1000000000000) ((69867336651 : ℝ) / 31250000000) ((1970029553 : ℝ) / 1000000000) ((19700295731 : ℝ) / 10000000000) ((2868355391 : ℝ) / 400000000) ((17927221199 : ℝ) / 2500000000) := by row
lemma row_1303 : Row 1303 ((2236523412131 : ℝ) / 1000000000000) ((2236523412341 : ℝ) / 1000000000000) ((2462804679 : ℝ) / 1250000000) ((19702437633 : ℝ) / 10000000000) ((71724245761 : ℝ) / 10000000000) ((35862122891 : ℝ) / 5000000000) := by row
lemma row_1307 : Row 1307 ((2237290871839 : ℝ) / 1000000000000) ((44745817441 : ℝ) / 20000000000) ((985335501 : ℝ) / 500000000) ((19706710221 : ℝ) / 10000000000) ((35877448563 : ℝ) / 5000000000) ((71754897147 : ℝ) / 10000000000) := by row
lemma row_1319 : Row 1319 ((111902799139 : ℝ) / 50000000000) ((139878498937 : ℝ) / 62500000000) ((19719438941 : ℝ) / 10000000000) ((9859719571 : ℝ) / 5000000000) ((71846291517 : ℝ) / 10000000000) ((35923145769 : ℝ) / 5000000000) := by row
lemma row_1321 : Row 1321 ((2238814132893 : ℝ) / 1000000000000) ((1119407066553 : ℝ) / 500000000000) ((9860773799 : ℝ) / 5000000000) ((19721547799 : ℝ) / 10000000000) ((14372288607 : ℝ) / 2000000000) ((4491340191 : ℝ) / 625000000) := by row
lemma row_1327 : Row 1327 ((559892783791 : ℝ) / 250000000000) ((1119785567689 : ℝ) / 500000000000) ((3945570363 : ℝ) / 2000000000) ((1232990751 : ℝ) / 625000000) ((71906760333 : ℝ) / 10000000000) ((35953380177 : ℝ) / 5000000000) := by row
lemma row_1361 : Row 1361 ((1120162357333 : ℝ) / 500000000000) ((2240324714881 : ℝ) / 1000000000000) ((3952594617 : ℝ) / 2000000000) ((9881486643 : ℝ) / 5000000000) ((563748047 : ℝ) / 78125000) ((72159750037 : ℝ) / 10000000000) := by row
lemma row_1367 : Row 1367 ((2241059468523 : ℝ) / 1000000000000) ((2241059468739 : ℝ) / 1000000000000) ((3953813439 : ℝ) / 2000000000) ((4942266849 : ℝ) / 2500000000) ((72203738357 : ℝ) / 10000000000) ((36101869189 : ℝ) / 5000000000) := by row
lemma row_1373 : Row 1373 ((1120895498709 : ℝ) / 500000000000) ((448358199527 : ℝ) / 200000000000) ((19775130927 : ℝ) / 10000000000) ((2471891391 : ℝ) / 1250000000) ((72247534047 : ℝ) / 10000000000) ((18061883517 : ℝ) / 2500000000) := by row
lemma row_1381 : Row 1381 ((2242519329537 : ℝ) / 1000000000000) ((448503865951 : ℝ) / 200000000000) ((19783169143 : ℝ) / 10000000000) ((309112021 : ℝ) / 156250000) ((18076407881 : ℝ) / 2500000000) ((14461126309 : ℝ) / 2000000000) := by row
lemma row_1399 : Row 1399 ((1121621721249 : ℝ) / 500000000000) ((2243243442717 : ℝ) / 1000000000000) ((9900531481 : ℝ) / 5000000000) ((19801063163 : ℝ) / 10000000000) ((9054391217 : ℝ) / 1250000000) ((72435129757 : ℝ) / 10000000000) := by row
lemma row_1409 : Row 1409 ((2243958238781 : ℝ) / 1000000000000) ((2243958239001 : ℝ) / 1000000000000) ((9905445559 : ℝ) / 5000000000) ((19810891319 : ℝ) / 10000000000) ((18126588777 : ℝ) / 2500000000) ((72506355129 : ℝ) / 10000000000) := by row
lemma row_1423 : Row 1423 ((561166990497 : ℝ) / 250000000000) ((2244667962209 : ℝ) / 1000000000000) ((9912258997 : ℝ) / 5000000000) ((3964903639 : ℝ) / 2000000000) ((7260522597 : ℝ) / 1000000000) ((72605225991 : ℝ) / 10000000000) := by row
lemma row_1427 : Row 1427 ((561342675669 : ℝ) / 250000000000) ((1122685351449 : ℝ) / 500000000000) ((9914191693 : ℝ) / 5000000000) ((19828383587 : ℝ) / 10000000000) ((18158324041 : ℝ) / 2500000000) ((14526659237 : ℝ) / 2000000000) := by row
lemma row_1429 : Row 1429 ((2246071473523 : ℝ) / 1000000000000) ((1123035736873 : ℝ) / 500000000000) ((19830311463 : ℝ) / 10000000000) ((1239394479 : ℝ) / 625000000) ((72647301769 : ℝ) / 10000000000) ((7264730179 : ℝ) / 1000000000) := by row
lemma row_1433 : Row 1433 ((449354252717 : ℝ) / 200000000000) ((2246771263809 : ℝ) / 1000000000000) ((9917079211 : ℝ) / 5000000000) ((19834158623 : ℝ) / 10000000000) ((18168813567 : ℝ) / 2500000000) ((72675254289 : ℝ) / 10000000000) := by row
lemma row_1439 : Row 1439 ((2247469100291 : ℝ) / 1000000000000) ((561867275129 : ℝ) / 250000000000) ((619997063 : ℝ) / 312500000) ((19839906217 : ℝ) / 10000000000) ((36358518529 : ℝ) / 5000000000) ((72717037079 : ℝ) / 10000000000) := by row
lemma row_1447 : Row 1447 ((2248164027323 : ℝ) / 1000000000000) ((2248164027549 : ℝ) / 1000000000000) ((19847527211 : ℝ) / 10000000000) ((4961881853 : ℝ) / 2500000000) ((9096559657 : ℝ) / 1250000000) ((72772477277 : ℝ) / 10000000000) := by row
lemma row_1451 : Row 1451 ((1124427556163 : ℝ) / 500000000000) ((2248855112553 : ℝ) / 1000000000000) ((9925659929 : ℝ) / 5000000000) ((19851320059 : ℝ) / 10000000000) ((36400041259 : ℝ) / 5000000000) ((72800082539 : ℝ) / 10000000000) := by row
lemma row_1453 : Row 1453 ((2249544292201 : ℝ) / 1000000000000) ((2249544292429 : ℝ) / 1000000000000) ((4963302931 : ℝ) / 2500000000) ((794128477 : ℝ) / 400000000) ((582510853 : ℝ) / 80000000) ((36406928323 : ℝ) / 5000000000) := by row
lemma row_1459 : Row 1459 ((1125116261723 : ℝ) / 500000000000) ((90009300947 : ℝ) / 40000000000) ((19858869603 : ℝ) / 10000000000) ((4964717451 : ℝ) / 2500000000) ((2914202619 : ℝ) / 400000000) ((9106883187 : ℝ) / 1250000000) := by row
lemma row_1471 : Row 1471 ((450183584881 : ℝ) / 200000000000) ((450183584927 : ℝ) / 200000000000) ((19870106393 : ℝ) / 10000000000) ((9935053297 : ℝ) / 5000000000) ((18234244299 : ℝ) / 2500000000) ((72936977217 : ℝ) / 10000000000) := by row
lemma row_1481 : Row 1481 ((1125798867029 : ℝ) / 500000000000) ((2251597734289 : ℝ) / 1000000000000) ((19879391051 : ℝ) / 10000000000) ((4969847813 : ℝ) / 2500000000) ((18251182033 : ℝ) / 2500000000) ((73004728153 : ℝ) / 10000000000) := by row
lemma row_1483 : Row 1483 ((70383529797 : ℝ) / 31250000000) ((281534119217 : ℝ) / 125000000000) ((19881239429 : ℝ) / 10000000000) ((1988123963 : ℝ) / 1000000000) ((73018223411 : ℝ) / 10000000000) ((9127277929 : ℝ) / 1250000000) := by row
lemma row_1487 : Row 1487 ((2252947262337 : ℝ) / 1000000000000) ((225294726257 : ℝ) / 100000000000) ((1242807981 : ℝ) / 625000000) ((19884927897 : ℝ) / 10000000000) ((36522579727 : ℝ) / 5000000000) ((2921806379 : ℝ) / 400000000) := by row
lemma row_1489 : Row 1489 ((2253619757293 : ℝ) / 1000000000000) ((2253619757527 : ℝ) / 1000000000000) ((19886767603 : ℝ) / 10000000000) ((4971691951 : ℝ) / 2500000000) ((18264650079 : ℝ) / 2500000000) ((73058600337 : ℝ) / 10000000000) := by row
lemma row_1493 : Row 1493 ((450858269793 : ℝ) / 200000000000) ((5635728373 : ℝ) / 2500000000) ((19890439001 : ℝ) / 10000000000) ((9945219601 : ℝ) / 5000000000) ((14617085593 : ℝ) / 2000000000) ((36542713993 : ℝ) / 5000000000) := by row
lemma row_1499 : Row 1499 ((2254961141329 : ℝ) / 1000000000000) ((450992228313 : ℝ) / 200000000000) ((3979185037 : ℝ) / 2000000000) ((9947962693 : ℝ) / 5000000000) ((73125534971 : ℝ) / 10000000000) ((4570345937 : ℝ) / 625000000) := by row
lemma row_1511 : Row 1511 ((35244191449 : ℝ) / 15625000000) ((2255628252973 : ℝ) / 1000000000000) ((19906823047 : ℝ) / 10000000000) ((1244176453 : ℝ) / 625000000) ((18301317403 : ℝ) / 2500000000) ((73205269633 : ℝ) / 10000000000) := by row
lemma row_1523 : Row 1523 ((282036258263 : ℝ) / 125000000000) ((1128145033171 : ℝ) / 500000000000) ((995881149 : ℝ) / 500000000) ((19917623181 : ℝ) / 10000000000) ((36642186759 : ℝ) / 5000000000) ((73284373539 : ℝ) / 10000000000) := by row
lemma row_1531 : Row 1531 ((1128473332461 : ℝ) / 500000000000) ((2256946665161 : ℝ) / 1000000000000) ((4981192337 : ℝ) / 2500000000) ((19924769549 : ℝ) / 10000000000) ((36668381973 : ℝ) / 5000000000) ((73336763967 : ℝ) / 10000000000) := by row
lemma row_1543 : Row 1543 ((1128799916393 : ℝ) / 500000000000) ((1128799916513 : ℝ) / 500000000000) ((19935409719 : ℝ) / 10000000000) ((15574539 : ℝ) / 7812500) ((73414838513 : ℝ) / 10000000000) ((36707419267 : ℝ) / 5000000000) := by row
lemma row_1549 : Row 1549 ((90329916837 : ℝ) / 40000000000) ((1129123960583 : ℝ) / 500000000000) ((19940694703 : ℝ) / 10000000000) ((2492586863 : ℝ) / 1250000000) ((36726824197 : ℝ) / 5000000000) ((14690729683 : ℝ) / 2000000000) := by row
lemma row_1553 : Row 1553 ((2258893498717 : ℝ) / 1000000000000) ((2258893498959 : ℝ) / 1000000000000) ((19944205121 : ℝ) / 10000000000) ((9972102661 : ℝ) / 5000000000) ((73479438221 : ℝ) / 10000000000) ((36739719121 : ℝ) / 5000000000) := by row
lemma row_1559 : Row 1559 ((56488435343 : ℝ) / 25000000000) ((2259537413963 : ℝ) / 1000000000000) ((19949451533 : ℝ) / 10000000000) ((9974725867 : ℝ) / 5000000000) ((1837949967 : ℝ) / 250000000) ((73517998701 : ℝ) / 10000000000) := by row
lemma row_1567 : Row 1567 ((1130089425269 : ℝ) / 500000000000) ((1130089425391 : ℝ) / 500000000000) ((19956411179 : ℝ) / 10000000000) ((997820569 : ℝ) / 500000000) ((73569182413 : ℝ) / 10000000000) ((36784591217 : ℝ) / 5000000000) := by row
lemma row_1571 : Row 1571 ((2260817012631 : ℝ) / 1000000000000) ((565204253219 : ℝ) / 250000000000) ((19959875883 : ℝ) / 10000000000) ((4989969021 : ℝ) / 2500000000) ((18398669093 : ℝ) / 2500000000) ((73594676393 : ℝ) / 10000000000) := by row
lemma row_1579 : Row 1579 ((565363387467 : ℝ) / 250000000000) ((1130726775057 : ℝ) / 500000000000) ((623961729 : ℝ) / 312500000) ((19966775529 : ℝ) / 10000000000) ((18411367533 : ℝ) / 2500000000) ((73645470153 : ℝ) / 10000000000) := by row
lemma row_1583 : Row 1583 ((226208686209 : ℝ) / 100000000000) ((2262086862337 : ℝ) / 1000000000000) ((19970210177 : ℝ) / 10000000000) ((9985105189 : ℝ) / 5000000000) ((18417692647 : ℝ) / 2500000000) ((73670770609 : ℝ) / 10000000000) := by row
lemma row_1597 : Row 1597 ((2262718574029 : ℝ) / 1000000000000) ((2262718574277 : ℝ) / 1000000000000) ((19982154983 : ℝ) / 10000000000) ((1248884699 : ℝ) / 625000000) ((2304963171 : ℝ) / 312500000) ((73758821493 : ℝ) / 10000000000) := by row
lemma row_1601 : Row 1601 ((452668949621 : ℝ) / 200000000000) ((1131672374177 : ℝ) / 500000000000) ((3997109191 : ℝ) / 2000000000) ((4996386539 : ℝ) / 2500000000) ((73783837119 : ℝ) / 10000000000) ((3689191857 : ℝ) / 500000000) := by row
lemma row_1607 : Row 1607 ((2263969357723 : ℝ) / 1000000000000) ((2263969357973 : ℝ) / 1000000000000) ((1249413401 : ℝ) / 625000000) ((19990614617 : ℝ) / 10000000000) ((73821243647 : ℝ) / 10000000000) ((18455310917 : ℝ) / 2500000000) := by row
lemma row_1609 : Row 1609 ((1132295817629 : ℝ) / 500000000000) ((2264591635509 : ℝ) / 1000000000000) ((19992299129 : ℝ) / 10000000000) ((1999229933 : ℝ) / 1000000000) ((73833681459 : ℝ) / 10000000000) ((1845842037 : ℝ) / 250000000) := by row
lemma row_1613 : Row 1613 ((2265213139297 : ℝ) / 1000000000000) ((2265213139549 : ℝ) / 1000000000000) ((3999132287 : ℝ) / 2000000000) ((4998915409 : ℝ) / 2500000000) ((73858510771 : ℝ) / 10000000000) ((9232313849 : ℝ) / 1250000000) := by row
lemma row_1619 : Row 1619 ((2265833102099 : ℝ) / 1000000000000) ((141614568897 : ℝ) / 62500000000) ((20000687183 : ℝ) / 10000000000) ((2500085923 : ℝ) / 1250000000) ((36947819763 : ℝ) / 5000000000) ((73895639547 : ℝ) / 10000000000) := by row
lemma row_1621 : Row 1621 ((566612691831 : ℝ) / 250000000000) ((1133225383789 : ℝ) / 500000000000) ((10001178867 : ℝ) / 5000000000) ((4000471587 : ℝ) / 2000000000) ((73907985207 : ℝ) / 10000000000) ((18476996307 : ℝ) / 2500000000) := by row
lemma row_1627 : Row 1627 ((226706767047 : ℝ) / 100000000000) ((90682706829 : ℝ) / 40000000000) ((2500919423 : ℝ) / 1250000000) ((4001471117 : ℝ) / 2000000000) ((36972465531 : ℝ) / 5000000000) ((73944931083 : ℝ) / 10000000000) := by row
lemma row_1637 : Row 1637 ((2267682298619 : ℝ) / 1000000000000) ((18141458391 : ℝ) / 8000000000) ((4003127697 : ℝ) / 2000000000) ((10007819343 : ℝ) / 5000000000) ((74006205763 : ℝ) / 10000000000) ((9250775723 : ℝ) / 1250000000) := by row
lemma row_1657 : Row 1657 ((283536646521 : ℝ) / 125000000000) ((90731726897 : ℝ) / 40000000000) ((4006406743 : ℝ) / 2000000000) ((5008008479 : ℝ) / 2500000000) ((18531910041 : ℝ) / 2500000000) ((14825528037 : ℝ) / 2000000000) := by row
lemma row_1663 : Row 1663 ((2268896672469 : ℝ) / 1000000000000) ((2268896672727 : ℝ) / 1000000000000) ((5009227131 : ℝ) / 2500000000) ((801476349 : ℝ) / 400000000) ((74163784781 : ℝ) / 10000000000) ((37081892401 : ℝ) / 5000000000) := by row
lemma row_1667 : Row 1667 ((2269497995379 : ℝ) / 1000000000000) ((1134748997819 : ℝ) / 500000000000) ((20040147321 : ℝ) / 10000000000) ((10020073761 : ℝ) / 5000000000) ((74187808817 : ℝ) / 10000000000) ((37093904419 : ℝ) / 5000000000) := by row
lemma row_1669 : Row 1669 ((1135048937701 : ℝ) / 500000000000) ((1135048937831 : ℝ) / 500000000000) ((10020881707 : ℝ) / 5000000000) ((4008352723 : ℝ) / 2000000000) ((37099899613 : ℝ) / 5000000000) ((74199799247 : ℝ) / 10000000000) := by row
lemma row_1693 : Row 1693 ((70959282393 : ℝ) / 31250000000) ((2270697036837 : ℝ) / 1000000000000) ((4012197367 : ℝ) / 2000000000) ((5015246759 : ℝ) / 2500000000) ((74342573811 : ℝ) / 10000000000) ((9292821729 : ℝ) / 1250000000) := by row
lemma row_1697 : Row 1697 ((227128770403 : ℝ) / 100000000000) ((567821926073 : ℝ) / 250000000000) ((5016040167 : ℝ) / 2500000000) ((20064160869 : ℝ) / 10000000000) ((37183086321 : ℝ) / 5000000000) ((74366172663 : ℝ) / 10000000000) := by row
lemma row_1699 : Row 1699 ((2271876979221 : ℝ) / 1000000000000) ((567969244871 : ℝ) / 250000000000) ((20065744403 : ℝ) / 10000000000) ((5016436151 : ℝ) / 2500000000) ((37188975603 : ℝ) / 5000000000) ((74377951227 : ℝ) / 10000000000) := by row
lemma row_1709 : Row 1709 ((2272465560739 : ℝ) / 1000000000000) ((2272465561003 : ℝ) / 1000000000000) ((20073631481 : ℝ) / 10000000000) ((10036815841 : ℝ) / 5000000000) ((74436636821 : ℝ) / 10000000000) ((37218318421 : ℝ) / 5000000000) := by row
lemma row_1721 : Row 1721 ((1136525349123 : ℝ) / 500000000000) ((2273050698511 : ℝ) / 1000000000000) ((20083027159 : ℝ) / 10000000000) ((125518921 : ℝ) / 62500000) ((4656662997 : ℝ) / 625000000) ((74506607973 : ℝ) / 10000000000) := by row
lemma row_1723 : Row 1723 ((227363175577 : ℝ) / 100000000000) ((568407939009 : ℝ) / 250000000000) ((20084585879 : ℝ) / 10000000000) ((125528663 : ℝ) / 62500000) ((14903644471 : ℝ) / 2000000000) ((9314777797 : ℝ) / 1250000000) := by row
lemma row_1733 : Row 1733 ((1137106069411 : ℝ) / 500000000000) ((2274212139089 : ℝ) / 1000000000000) ((20092348823 : ℝ) / 10000000000) ((627885907 : ℝ) / 312500000) ((74576092887 : ℝ) / 10000000000) ((18644023227 : ℝ) / 2500000000) := by row
lemma row_1741 : Row 1741 ((2274789172867 : ℝ) / 1000000000000) ((454957834627 : ℝ) / 200000000000) ((20098522689 : ℝ) / 10000000000) ((2009852289 : ℝ) / 1000000000) ((74622149387 : ℝ) / 10000000000) ((2331942169 : ℝ) / 312500000) := by row
lemma row_1747 : Row 1747 ((455072711081 : ℝ) / 200000000000) ((1137681777837 : ℝ) / 500000000000) ((10051566007 : ℝ) / 5000000000) ((4020626443 : ℝ) / 2000000000) ((74656553091 : ℝ) / 10000000000) ((9332069139 : ℝ) / 1250000000) := by row
lemma row_1753 : Row 1753 ((9103743861 : ℝ) / 4000000000) ((28449199569 : ℝ) / 12500000000) ((20107723423 : ℝ) / 10000000000) ((2513465453 : ℝ) / 1250000000) ((74690838839 : ℝ) / 10000000000) ((3734541943 : ℝ) / 500000000) := by row
lemma row_1759 : Row 1759 ((1138253207953 : ℝ) / 500000000000) ((2276506416177 : ℝ) / 1000000000000) ((2514037131 : ℝ) / 1250000000) ((20112297249 : ℝ) / 10000000000) ((74725007437 : ℝ) / 10000000000) ((37362503729 : ℝ) / 5000000000) := by row
lemma row_1777 : Row 1777 ((1138537460369 : ℝ) / 500000000000) ((227707492101 : ℝ) / 100000000000) ((20125912509 : ℝ) / 10000000000) ((2012591271 : ℝ) / 1000000000) ((74826818271 : ℝ) / 10000000000) ((18706704573 : ℝ) / 2500000000) := by row
lemma row_1783 : Row 1783 ((2277637666939 : ℝ) / 1000000000000) ((569409416803 : ℝ) / 250000000000) ((10065208141 : ℝ) / 5000000000) ((20130416483 : ℝ) / 10000000000) ((9357565771 : ℝ) / 1250000000) ((74860526189 : ℝ) / 10000000000) := by row
lemma row_1787 : Row 1787 ((1139099259717 : ℝ) / 500000000000) ((569549629927 : ℝ) / 250000000000) ((1258338079 : ℝ) / 625000000) ((4026681893 : ℝ) / 2000000000) ((74882935141 : ℝ) / 10000000000) ((37441467581 : ℝ) / 5000000000) := by row
lemma row_1789 : Row 1789 ((569689529131 : ℝ) / 250000000000) ((2278758116799 : ℝ) / 1000000000000) ((20134902909 : ℝ) / 10000000000) ((2013490311 : ℝ) / 1000000000) ((2995764833 : ℝ) / 400000000) ((37447060423 : ℝ) / 5000000000) := by row
lemma row_1801 : Row 1801 ((142457318001 : ℝ) / 62500000000) ((569829272073 : ℝ) / 250000000000) ((20143825211 : ℝ) / 10000000000) ((5035956353 : ℝ) / 2500000000) ((74960973441 : ℝ) / 10000000000) ((37480486731 : ℝ) / 5000000000) := by row
lemma row_1811 : Row 1811 ((22798723351 : ℝ) / 10000000000) ((2279872335377 : ℝ) / 1000000000000) ((4030241829 : ℝ) / 2000000000) ((10075604673 : ℝ) / 5000000000) ((9377043071 : ℝ) / 1250000000) ((75016344589 : ℝ) / 10000000000) := by row
lemma row_1823 : Row 1823 ((456084903243 : ℝ) / 200000000000) ((2280424516493 : ℝ) / 1000000000000) ((20160009109 : ℝ) / 10000000000) ((2016000931 : ℝ) / 1000000000) ((9385298467 : ℝ) / 1250000000) ((75082387757 : ℝ) / 10000000000) := by row
lemma row_1831 : Row 1831 ((2280973062567 : ℝ) / 1000000000000) ((1140486531423 : ℝ) / 500000000000) ((10082919681 : ℝ) / 5000000000) ((20165839563 : ℝ) / 10000000000) ((18781543859 : ℝ) / 2500000000) ((75126175457 : ℝ) / 10000000000) := by row
lemma row_1847 : Row 1847 ((570379803053 : ℝ) / 250000000000) ((570379803123 : ℝ) / 250000000000) ((20177413759 : ℝ) / 10000000000) ((504435349 : ℝ) / 250000000) ((75213179791 : ℝ) / 10000000000) ((18803294953 : ℝ) / 2500000000) := by row
lemma row_1861 : Row 1861 ((285257578841 : ℝ) / 125000000000) ((2282060631009 : ℝ) / 1000000000000) ((10093724277 : ℝ) / 5000000000) ((4037489751 : ℝ) / 2000000000) ((18822173139 : ℝ) / 2500000000) ((75288692577 : ℝ) / 10000000000) := by row
lemma row_1867 : Row 1867 ((2282597976241 : ℝ) / 1000000000000) ((2282597976523 : ℝ) / 1000000000000) ((2523965379 : ℝ) / 1250000000) ((20191723233 : ℝ) / 10000000000) ((3012835257 : ℝ) / 400000000) ((37660440723 : ℝ) / 5000000000) := by row
lemma row_1871 : Row 1871 ((1783698121 : ℝ) / 781250000) ((2283133595163 : ℝ) / 1000000000000) ((20194564049 : ℝ) / 10000000000) ((80778257 : ℝ) / 40000000) ((18835570813 : ℝ) / 2500000000) ((75342283273 : ℝ) / 10000000000) := by row
lemma row_1873 : Row 1873 ((2283668068423 : ℝ) / 1000000000000) ((2283668068707 : ℝ) / 1000000000000) ((10097990989 : ℝ) / 5000000000) ((20195982179 : ℝ) / 10000000000) ((37676483507 : ℝ) / 5000000000) ((15070593407 : ℝ) / 2000000000) := by row
lemma row_1877 : Row 1877 ((571050492813 : ℝ) / 250000000000) ((2284201971537 : ℝ) / 1000000000000) ((20198812699 : ℝ) / 10000000000) ((201988129 : ℝ) / 100000000) ((15074860071 : ℝ) / 2000000000) ((9421787547 : ℝ) / 1250000000) := by row
lemma row_1879 : Row 1879 ((1142367368151 : ℝ) / 500000000000) ((571183684147 : ℝ) / 250000000000) ((10100112749 : ℝ) / 5000000000) ((20200225699 : ℝ) / 10000000000) ((2355779687 : ℝ) / 312500000) ((15076990001 : ℝ) / 2000000000) := by row
lemma row_1889 : Row 1889 ((2285266934279 : ℝ) / 1000000000000) ((1142633467283 : ℝ) / 500000000000) ((20207264039 : ℝ) / 10000000000) ((252590803 : ℝ) / 125000000) ((15087605733 : ℝ) / 2000000000) ((37719014343 : ℝ) / 5000000000) := by row
lemma row_1901 : Row 1901 ((2285796314903 : ℝ) / 1000000000000) ((2285796315191 : ℝ) / 1000000000000) ((2526956849 : ℝ) / 1250000000) ((20215654993 : ℝ) / 10000000000) ((37750676707 : ℝ) / 5000000000) ((15100270687 : ℝ) / 2000000000) := by row
lemma row_1907 : Row 1907 ((2286322353829 : ℝ) / 1000000000000) ((1143161177059 : ℝ) / 500000000000) ((4043965541 : ℝ) / 2000000000) ((10109913953 : ℝ) / 5000000000) ((37766433023 : ℝ) / 5000000000) ((75532866067 : ℝ) / 10000000000) := by row
lemma row_1913 : Row 1913 ((2286846737677 : ℝ) / 1000000000000) ((2286846737967 : ℝ) / 1000000000000) ((20223985777 : ℝ) / 10000000000) ((10111992989 : ℝ) / 5000000000) ((18891069921 : ℝ) / 2500000000) ((15112855941 : ℝ) / 2000000000) := by row
lemma row_1931 : Row 1931 ((228736947683 : ℝ) / 100000000000) ((2287369477121 : ℝ) / 1000000000000) ((20236371939 : ℝ) / 10000000000) ((1011818607 : ℝ) / 500000000) ((37828966407 : ℝ) / 5000000000) ((15131586567 : ℝ) / 2000000000) := by row
lemma row_1933 : Row 1933 ((114394367161 : ℝ) / 50000000000) ((285985917939 : ℝ) / 125000000000) ((4047548021 : ℝ) / 2000000000) ((10118870153 : ℝ) / 5000000000) ((37834142391 : ℝ) / 5000000000) ((75668284803 : ℝ) / 10000000000) := by row
lemma row_1949 : Row 1949 ((1144202336897 : ℝ) / 500000000000) ((2288404674087 : ℝ) / 1000000000000) ((10124314033 : ℝ) / 5000000000) ((20248628267 : ℝ) / 10000000000) ((15150143397 : ℝ) / 2000000000) ((37875358503 : ℝ) / 5000000000) := by row
lemma row_1951 : Row 1951 ((1144458878713 : ℝ) / 500000000000) ((57222943943 : ℝ) / 25000000000) ((20249981943 : ℝ) / 10000000000) ((316405971 : ℝ) / 156250000) ((18940243349 : ℝ) / 2500000000) ((75760973417 : ℝ) / 10000000000) := by row
lemma row_1973 : Row 1973 ((143089394693 : ℝ) / 62500000000) ((2289430315383 : ℝ) / 1000000000000) ((4052954343 : ℝ) / 2000000000) ((5066192979 : ℝ) / 2500000000) ((1517462101 : ℝ) / 200000000) ((75873105071 : ℝ) / 10000000000) := by row
lemma row_1979 : Row 1979 ((114496857873 : ℝ) / 50000000000) ((572484289439 : ℝ) / 250000000000) ((1266798307 : ℝ) / 625000000) ((20268773113 : ℝ) / 10000000000) ((37951734723 : ℝ) / 5000000000) ((75903469467 : ℝ) / 10000000000) := by row
lemma row_1987 : Row 1987 ((2290442463169 : ℝ) / 1000000000000) ((1145221231733 : ℝ) / 500000000000) ((2534260817 : ℝ) / 1250000000) ((20274086737 : ℝ) / 10000000000) ((15188762483 : ℝ) / 2000000000) ((18985953109 : ℝ) / 2500000000) := by row
lemma row_1993 : Row 1993 ((71592054201 : ℝ) / 31250000000) ((229094573473 : ℝ) / 100000000000) ((20278055891 : ℝ) / 10000000000) ((5069514023 : ℝ) / 2500000000) ((9496745399 : ℝ) / 1250000000) ((75973963213 : ℝ) / 10000000000) := by row
lemma row_1997 : Row 1997 ((1145723745289 : ℝ) / 500000000000) ((2291447490877 : ℝ) / 1000000000000) ((10140347311 : ℝ) / 5000000000) ((20280694823 : ℝ) / 10000000000) ((18998503331 : ℝ) / 2500000000) ((15198802669 : ℝ) / 2000000000) := by row
lemma row_1999 : Row 1999 ((286493530213 : ℝ) / 125000000000) ((572987060501 : ℝ) / 250000000000) ((10141005873 : ℝ) / 5000000000) ((20282011947 : ℝ) / 10000000000) ((15200804667 : ℝ) / 2000000000) ((19001005839 : ℝ) / 2500000000) := by row
lemma row_2003 : Row 2003 ((2292448491829 : ℝ) / 1000000000000) ((229244849213 : ℝ) / 100000000000) ((10142320763 : ℝ) / 5000000000) ((20284641727 : ℝ) / 10000000000) ((38012006673 : ℝ) / 5000000000) ((76024013367 : ℝ) / 10000000000) := by row
lemma row_2011 : Row 2011 ((286618467869 : ℝ) / 125000000000) ((1146473871627 : ℝ) / 500000000000) ((20289883303 : ℝ) / 10000000000) ((1268117719 : ℝ) / 625000000) ((76063873887 : ℝ) / 10000000000) ((19015968477 : ℝ) / 2500000000) := by row
lemma row_2017 : Row 2017 ((1146722503997 : ℝ) / 500000000000) ((2293445008297 : ℝ) / 1000000000000) ((2536724897 : ℝ) / 1250000000) ((20293799377 : ℝ) / 10000000000) ((76093665369 : ℝ) / 10000000000) ((7609366539 : ℝ) / 1000000000) := by row
lemma row_2027 : Row 2027 ((1146970396907 : ℝ) / 500000000000) ((1146970397059 : ℝ) / 500000000000) ((4060059287 : ℝ) / 2000000000) ((5075074159 : ℝ) / 2500000000) ((38071560727 : ℝ) / 5000000000) ((3045724859 : ℝ) / 400000000) := by row
lemma row_2029 : Row 2029 ((91777365349 : ℝ) / 40000000000) ((229443413403 : ℝ) / 100000000000) ((10150795767 : ℝ) / 5000000000) ((4060318347 : ℝ) / 2000000000) ((19038245847 : ℝ) / 2500000000) ((76152983409 : ℝ) / 10000000000) := by row
lemma row_2039 : Row 2039 ((2294926987347 : ℝ) / 1000000000000) ((2294926987653 : ℝ) / 1000000000000) ((5077011361 : ℝ) / 2500000000) ((4061609129 : ℝ) / 2000000000) ((15240429539 : ℝ) / 2000000000) ((19050536929 : ℝ) / 2500000000) := by row
lemma row_2053 : Row 2053 ((459083484767 : ℝ) / 200000000000) ((1147708712071 : ℝ) / 500000000000) ((5079255253 : ℝ) / 2500000000) ((20317021213 : ℝ) / 10000000000) ((953382177 : ℝ) / 125000000) ((76270574181 : ℝ) / 10000000000) := by row
lemma row_2063 : Row 2063 ((459180903179 : ℝ) / 200000000000) ((2295904516203 : ℝ) / 1000000000000) ((406467797 : ℝ) / 200000000) ((20323390051 : ℝ) / 10000000000) ((238497391 : ℝ) / 31250000) ((76319165141 : ℝ) / 10000000000) := by row
lemma row_2069 : Row 2069 ((2296389246869 : ℝ) / 1000000000000) ((1148194623589 : ℝ) / 500000000000) ((4065438883 : ℝ) / 2000000000) ((2540899327 : ℝ) / 1250000000) ((76348206767 : ℝ) / 10000000000) ((19087051697 : ℝ) / 2500000000) := by row
lemma row_2081 : Row 2081 ((1148436286073 : ℝ) / 500000000000) ((287109071557 : ℝ) / 125000000000) ((20334766249 : ℝ) / 10000000000) ((406695329 : ℝ) / 200000000) ((76406038253 : ℝ) / 10000000000) ((38203019137 : ℝ) / 5000000000) := by row
lemma row_2083 : Row 2083 ((574338277587 : ℝ) / 250000000000) ((2297353110659 : ℝ) / 1000000000000) ((1016801171 : ℝ) / 500000000) ((20336023621 : ℝ) / 10000000000) ((38207822201 : ℝ) / 5000000000) ((76415644423 : ℝ) / 10000000000) := by row
lemma row_2087 : Row 2087 ((57445829679 : ℝ) / 25000000000) ((143614574217 : ℝ) / 62500000000) ((20338533671 : ℝ) / 10000000000) ((1271158367 : ℝ) / 625000000) ((3821741453 : ℝ) / 500000000) ((76434829081 : ℝ) / 10000000000) := by row
lemma row_2089 : Row 2089 ((574578085961 : ℝ) / 250000000000) ((2298312344157 : ℝ) / 1000000000000) ((10169893379 : ℝ) / 5000000000) ((20339786959 : ℝ) / 10000000000) ((15288881521 : ℝ) / 2000000000) ((38222203813 : ℝ) / 5000000000) := by row
lemma row_2099 : Row 2099 ((459758208357 : ℝ) / 200000000000) ((2298791042099 : ℝ) / 1000000000000) ((20346031907 : ℝ) / 10000000000) ((5086508027 : ℝ) / 2500000000) ((19123040797 : ℝ) / 2500000000) ((76492163209 : ℝ) / 10000000000) := by row
lemma row_2111 : Row 2111 ((1149633729563 : ℝ) / 500000000000) ((2299267459441 : ℝ) / 1000000000000) ((20353481827 : ℝ) / 10000000000) ((5088370507 : ℝ) / 2500000000) ((19137292617 : ℝ) / 2500000000) ((76549170489 : ℝ) / 10000000000) := by row
lemma row_2113 : Row 2113 ((574935292067 : ℝ) / 250000000000) ((287467646073 : ℝ) / 125000000000) ((2544339853 : ℝ) / 1250000000) ((814188761 : ℝ) / 400000000) ((38279320083 : ℝ) / 5000000000) ((76558640187 : ℝ) / 10000000000) := by row
lemma row_2129 : Row 2129 ((1150107214517 : ℝ) / 500000000000) ((2300214429351 : ℝ) / 1000000000000) ((5091141849 : ℝ) / 2500000000) ((20364567597 : ℝ) / 10000000000) ((38317038319 : ℝ) / 5000000000) ((76634076659 : ℝ) / 10000000000) := by row
lemma row_2131 : Row 2131 ((1797409479 : ℝ) / 781250000) ((1150342066719 : ℝ) / 500000000000) ((10182896291 : ℝ) / 5000000000) ((20365792783 : ℝ) / 10000000000) ((7664346631 : ℝ) / 1000000000) ((76643466331 : ℝ) / 10000000000) := by row
lemma row_2137 : Row 2137 ((287644174547 : ℝ) / 125000000000) ((460230679339 : ℝ) / 200000000000) ((10184730177 : ℝ) / 5000000000) ((4073892111 : ℝ) / 2000000000) ((76671582543 : ℝ) / 10000000000) ((19167895641 : ℝ) / 2500000000) := by row
lemma row_2141 : Row 2141 ((1150810671047 : ℝ) / 500000000000) ((1150810671207 : ℝ) / 500000000000) ((10185949537 : ℝ) / 5000000000) ((814875971 : ℝ) / 400000000) ((613522263 : ℝ) / 80000000) ((4793142681 : ℝ) / 625000000) := by row
lemma row_2143 : Row 2143 ((460417682711 : ℝ) / 200000000000) ((575522103469 : ℝ) / 250000000000) ((2546639563 : ℝ) / 1250000000) ((4074623341 : ℝ) / 2000000000) ((9587452493 : ℝ) / 1250000000) ((15339923993 : ℝ) / 2000000000) := by row
lemma row_2153 : Row 2153 ((287819381139 : ℝ) / 125000000000) ((1151277524717 : ℝ) / 500000000000) ((20379184447 : ℝ) / 10000000000) ((2547398081 : ℝ) / 1250000000) ((76746174963 : ℝ) / 10000000000) ((9593271873 : ℝ) / 1250000000) := by row
lemma row_2161 : Row 2161 ((460603903459 : ℝ) / 200000000000) ((1151509758809 : ℝ) / 500000000000) ((2038401591 : ℝ) / 1000000000) ((20384016111 : ℝ) / 10000000000) ((15356652711 : ℝ) / 2000000000) ((9597907947 : ℝ) / 1250000000) := by row
lemma row_2179 : Row 2179 ((1151741133011 : ℝ) / 500000000000) ((1151741133173 : ℝ) / 500000000000) ((20394813187 : ℝ) / 10000000000) ((5098703347 : ℝ) / 2500000000) ((76866213339 : ℝ) / 10000000000) ((960827667 : ℝ) / 125000000) := by row
lemma row_2203 : Row 2203 ((1151970596067 : ℝ) / 500000000000) ((2303941192459 : ℝ) / 1000000000000) ((637782931 : ℝ) / 312500000) ((20409053993 : ℝ) / 10000000000) ((38487876729 : ℝ) / 5000000000) ((76975753479 : ℝ) / 10000000000) := by row
lemma row_2207 : Row 2207 ((2304395118597 : ℝ) / 1000000000000) ((2304395118923 : ℝ) / 1000000000000) ((10205705089 : ℝ) / 5000000000) ((20411410379 : ℝ) / 10000000000) ((19248473513 : ℝ) / 2500000000) ((76993894073 : ℝ) / 10000000000) := by row
lemma row_2213 : Row 2213 ((2304848222357 : ℝ) / 1000000000000) ((576212055671 : ℝ) / 250000000000) ((5103733931 : ℝ) / 2500000000) ((816597437 : ℝ) / 400000000) ((7702104339 : ℝ) / 1000000000) ((77021043411 : ℝ) / 10000000000) := by row
lemma row_2221 : Row 2221 ((2305300097639 : ℝ) / 1000000000000) ((2305300097967 : ℝ) / 1000000000000) ((20419619689 : ℝ) / 10000000000) ((2041961989 : ℝ) / 1000000000) ((19264282057 : ℝ) / 2500000000) ((77057128249 : ℝ) / 10000000000) := by row
lemma row_2237 : Row 2237 ((92230013811 : ℝ) / 40000000000) ((576437586401 : ℝ) / 250000000000) ((10214465349 : ℝ) / 5000000000) ((20428930899 : ℝ) / 10000000000) ((19282227401 : ℝ) / 2500000000) ((617031277 : ℝ) / 80000000) := by row
lemma row_2239 : Row 2239 ((2306197372543 : ℝ) / 1000000000000) ((2306197372873 : ℝ) / 1000000000000) ((10215044641 : ℝ) / 5000000000) ((20430089483 : ℝ) / 10000000000) ((15427569231 : ℝ) / 2000000000) ((2410557693 : ℝ) / 312500000) := by row
lemma row_2243 : Row 2243 ((2306644000501 : ℝ) / 1000000000000) ((36041312513 : ℝ) / 15625000000) ((5108100737 : ℝ) / 2500000000) ((20432403149 : ℝ) / 10000000000) ((15431139067 : ℝ) / 2000000000) ((19288923839 : ℝ) / 2500000000) := by row
lemma row_2251 : Row 2251 ((288386228997 : ℝ) / 125000000000) ((576772458077 : ℝ) / 250000000000) ((20437016327 : ℝ) / 10000000000) ((1277313533 : ℝ) / 625000000) ((77191298399 : ℝ) / 10000000000) ((3859564921 : ℝ) / 500000000) := by row
lemma row_2267 : Row 2267 ((2307534078977 : ℝ) / 1000000000000) ((230753407931 : ℝ) / 100000000000) ((10223093889 : ℝ) / 5000000000) ((20446187979 : ℝ) / 10000000000) ((15452425299 : ℝ) / 2000000000) ((19315531629 : ℝ) / 2500000000) := by row
lemma row_2269 : Row 2269 ((1153987595289 : ℝ) / 500000000000) ((18031056179 : ℝ) / 7812500000) ((20447329067 : ℝ) / 10000000000) ((5111832317 : ℝ) / 2500000000) ((77270944837 : ℝ) / 10000000000) ((38635472429 : ℝ) / 5000000000) := by row
lemma row_2273 : Row 2273 ((2308415913363 : ℝ) / 1000000000000) ((1154207956849 : ℝ) / 500000000000) ((255620103 : ℝ) / 125000000) ((20449608441 : ℝ) / 10000000000) ((19322139557 : ℝ) / 2500000000) ((77288558249 : ℝ) / 10000000000) := by row
lemma row_2281 : Row 2281 ((2308855860569 : ℝ) / 1000000000000) ((461771172181 : ℝ) / 200000000000) ((20454153027 : ℝ) / 10000000000) ((5113538307 : ℝ) / 2500000000) ((19330923053 : ℝ) / 2500000000) ((77323692233 : ℝ) / 10000000000) := by row
lemma row_2287 : Row 2287 ((2309294264777 : ℝ) / 1000000000000) ((1154647132557 : ℝ) / 500000000000) ((20457549819 : ℝ) / 10000000000) ((1022877501 : ℝ) / 500000000) ((7734996193 : ℝ) / 1000000000) ((77349961951 : ℝ) / 10000000000) := by row
lemma row_2293 : Row 2293 ((2309731518821 : ℝ) / 1000000000000) ((2309731519159 : ℝ) / 1000000000000) ((20460936563 : ℝ) / 10000000000) ((5115234191 : ℝ) / 2500000000) ((38688081409 : ℝ) / 5000000000) ((77376162839 : ℝ) / 10000000000) := by row
lemma row_2297 : Row 2297 ((28877095359 : ℝ) / 12500000000) ((2310167629059 : ℝ) / 1000000000000) ((10231594419 : ℝ) / 5000000000) ((20463189039 : ℝ) / 10000000000) ((4837099501 : ℝ) / 625000000) ((77393592037 : ℝ) / 10000000000) := by row
lemma row_2309 : Row 2309 ((2310602979177 : ℝ) / 1000000000000) ((2310602979517 : ℝ) / 1000000000000) ((1023495959 : ℝ) / 500000000) ((20469919381 : ℝ) / 10000000000) ((77445698083 : ℝ) / 10000000000) ((9680712263 : ℝ) / 1250000000) := by row
lemma row_2311 : Row 2311 ((2311036067093 : ℝ) / 1000000000000) ((1155518033717 : ℝ) / 500000000000) ((20471037063 : ℝ) / 10000000000) ((1279439829 : ℝ) / 625000000) ((19363589023 : ℝ) / 2500000000) ((77454356113 : ℝ) / 10000000000) := by row
lemma row_2333 : Row 2333 ((577867195051 : ℝ) / 250000000000) ((1155734390273 : ℝ) / 500000000000) ((10241631081 : ℝ) / 5000000000) ((20483262363 : ℝ) / 10000000000) ((7754910271 : ℝ) / 1000000000) ((77549102731 : ℝ) / 10000000000) := by row
lemma row_2339 : Row 2339 ((462379482573 : ℝ) / 200000000000) ((288987176651 : ℝ) / 125000000000) ((20486573701 : ℝ) / 10000000000) ((10243286951 : ℝ) / 5000000000) ((15514957531 : ℝ) / 2000000000) ((19393696919 : ℝ) / 2500000000) := by row
lemma row_2341 : Row 2341 ((1156162472999 : ℝ) / 500000000000) ((1156162473171 : ℝ) / 500000000000) ((20487675417 : ℝ) / 10000000000) ((10243837809 : ℝ) / 5000000000) ((9697916833 : ℝ) / 1250000000) ((15516666937 : ℝ) / 2000000000) := by row
lemma row_2347 : Row 2347 ((1156376056937 : ℝ) / 500000000000) ((2312752114219 : ℝ) / 1000000000000) ((20490974201 : ℝ) / 10000000000) ((10245487201 : ℝ) / 5000000000) ((19402232987 : ℝ) / 2500000000) ((77608931969 : ℝ) / 10000000000) := by row
lemma row_2351 : Row 2351 ((462635637943 : ℝ) / 200000000000) ((2313178190061 : ℝ) / 1000000000000) ((4098633621 : ℝ) / 2000000000) ((10246584153 : ℝ) / 5000000000) ((3105038419 : ℝ) / 400000000) ((4851622531 : ℝ) / 625000000) := by row
lemma row_2357 : Row 2357 ((2313603540629 : ℝ) / 1000000000000) ((144600221311 : ℝ) / 62500000000) ((10248225537 : ℝ) / 5000000000) ((819858051 : ℝ) / 400000000) ((77651449019 : ℝ) / 10000000000) ((970643113 : ℝ) / 125000000) := by row
lemma row_2371 : Row 2371 ((1157013904383 : ℝ) / 500000000000) ((1157013904557 : ℝ) / 500000000000) ((2050407479 : ℝ) / 1000000000) ((20504074991 : ℝ) / 10000000000) ((1554213417 : ℝ) / 200000000) ((77710670871 : ℝ) / 10000000000) := by row
lemma row_2377 : Row 2377 ((462889914347 : ℝ) / 200000000000) ((578612393021 : ℝ) / 250000000000) ((10253663279 : ℝ) / 5000000000) ((20507326759 : ℝ) / 10000000000) ((77735944663 : ℝ) / 10000000000) ((19433986171 : ℝ) / 2500000000) := by row
lemma row_2381 : Row 2381 ((1157435135047 : ℝ) / 500000000000) ((578717567611 : ℝ) / 250000000000) ((1025474463 : ℝ) / 500000000) ((20509489461 : ℝ) / 10000000000) ((38876379227 : ℝ) / 5000000000) ((3110110339 : ℝ) / 400000000) := by row
lemma row_2383 : Row 2383 ((1157645130847 : ℝ) / 500000000000) ((463058052409 : ℝ) / 200000000000) ((10255284537 : ℝ) / 5000000000) ((820422771 : ℝ) / 400000000) ((1944028869 : ℝ) / 250000000) ((77761154781 : ℝ) / 10000000000) := by row
lemma row_2389 : Row 2389 ((578927475201 : ℝ) / 250000000000) ((578927475289 : ℝ) / 250000000000) ((2051380239 : ℝ) / 1000000000) ((20513802591 : ℝ) / 10000000000) ((77786301463 : ℝ) / 10000000000) ((19446575371 : ℝ) / 2500000000) := by row
lemma row_2393 : Row 2393 ((1158064242993 : ℝ) / 500000000000) ((2316128486339 : ℝ) / 1000000000000) ((20515952847 : ℝ) / 10000000000) ((2564494131 : ℝ) / 1250000000) ((77803030869 : ℝ) / 10000000000) ((7780303089 : ℝ) / 1000000000) := by row
lemma row_2399 : Row 2399 ((463309274297 : ℝ) / 200000000000) ((2316546371839 : ℝ) / 1000000000000) ((10259585469 : ℝ) / 5000000000) ((20519171139 : ℝ) / 10000000000) ((38914036309 : ℝ) / 5000000000) ((77828072639 : ℝ) / 10000000000) := by row
lemma row_2411 : Row 2411 ((463392642367 : ℝ) / 200000000000) ((231696321219 : ℝ) / 100000000000) ((20525579957 : ℝ) / 10000000000) ((10262790079 : ℝ) / 5000000000) ((77877968771 : ℝ) / 10000000000) ((9734746099 : ℝ) / 1250000000) := by row
lemma row_2417 : Row 2417 ((579344494373 : ℝ) / 250000000000) ((289672247231 : ℝ) / 125000000000) ((20528770983 : ℝ) / 10000000000) ((1283048199 : ℝ) / 625000000) ((77902823797 : ℝ) / 10000000000) ((38951411909 : ℝ) / 5000000000) := by row
lemma row_2423 : Row 2423 ((289723964191 : ℝ) / 125000000000) ((463558342777 : ℝ) / 200000000000) ((20531953083 : ℝ) / 10000000000) ((5132988321 : ℝ) / 2500000000) ((38963808599 : ℝ) / 5000000000) ((77927617219 : ℝ) / 10000000000) := by row
lemma row_2437 : Row 2437 ((1159102212521 : ℝ) / 500000000000) ((11591022127 : ℝ) / 5000000000) ((1283708971 : ℝ) / 625000000) ((20539343737 : ℝ) / 10000000000) ((38992615263 : ℝ) / 5000000000) ((77985230547 : ℝ) / 10000000000) := by row
lemma row_2441 : Row 2441 ((289826845703 : ℝ) / 125000000000) ((2318614765983 : ℝ) / 1000000000000) ((20541446299 : ℝ) / 10000000000) ((41082893 : ℝ) / 20000000) ((78001630693 : ℝ) / 10000000000) ((39000815357 : ℝ) / 5000000000) := by row
lemma row_2447 : Row 2447 ((18117378389 : ℝ) / 7812500000) ((289878054269 : ℝ) / 125000000000) ((4108918633 : ℝ) / 2000000000) ((10272296683 : ℝ) / 5000000000) ((4876636289 : ℝ) / 625000000) ((15605236129 : ℝ) / 2000000000) := by row
lemma row_2459 : Row 2459 ((2319433097461 : ℝ) / 1000000000000) ((1159716548911 : ℝ) / 500000000000) ((321107201 : ℝ) / 156250000) ((4110172213 : ℝ) / 2000000000) ((19518775103 : ℝ) / 2500000000) ((78075100433 : ℝ) / 10000000000) := by row
lemma row_2467 : Row 2467 ((1159919883419 : ℝ) / 500000000000) ((2899799709 : ℝ) / 1250000000) ((20555020191 : ℝ) / 10000000000) ((2569377549 : ℝ) / 1250000000) ((15621516231 : ℝ) / 2000000000) ((9763447647 : ℝ) / 1250000000) := by row
lemma row_2473 : Row 2473 ((1160122558733 : ℝ) / 500000000000) ((2320245117829 : ℝ) / 1000000000000) ((10279064857 : ℝ) / 5000000000) ((4111625983 : ℝ) / 2000000000) ((15626374533 : ℝ) / 2000000000) ((39065936343 : ℝ) / 5000000000) := by row
lemma row_2477 : Row 2477 ((2320649484631 : ℝ) / 1000000000000) ((464129896999 : ℝ) / 200000000000) ((4112039601 : ℝ) / 2000000000) ((10280099103 : ℝ) / 5000000000) ((19537008571 : ℝ) / 2500000000) ((15629606861 : ℝ) / 2000000000) := by row
lemma row_2503 : Row 2503 ((2321053198801 : ℝ) / 1000000000000) ((1160526599583 : ℝ) / 500000000000) ((2057355073 : ℝ) / 1000000000) ((20573550931 : ℝ) / 10000000000) ((9781556613 : ℝ) / 1250000000) ((3130098117 : ℝ) / 400000000) := by row
lemma row_2521 : Row 2521 ((145090794961 : ℝ) / 62500000000) ((1160726359871 : ℝ) / 500000000000) ((4116540723 : ℝ) / 2000000000) ((2572837977 : ℝ) / 1250000000) ((78324109261 : ℝ) / 10000000000) ((39162054641 : ℝ) / 5000000000) := by row
lemma row_2531 : Row 2531 ((580462346841 : ℝ) / 250000000000) ((2321849387731 : ℝ) / 1000000000000) ((20587756763 : ℝ) / 10000000000) ((5146939241 : ℝ) / 2500000000) ((15672739519 : ℝ) / 2000000000) ((4897731101 : ℝ) / 625000000) := by row
lemma row_2539 : Row 2539 ((1161122244057 : ℝ) / 500000000000) ((1161122244241 : ℝ) / 500000000000) ((20591783099 : ℝ) / 10000000000) ((205917833 : ℝ) / 100000000) ((78395255807 : ℝ) / 10000000000) ((19598813957 : ℝ) / 2500000000) := by row
lemma row_2543 : Row 2543 ((1161319171981 : ℝ) / 500000000000) ((2322638344331 : ℝ) / 1000000000000) ((20593790907 : ℝ) / 10000000000) ((5148447777 : ℝ) / 2500000000) ((19602749411 : ℝ) / 2500000000) ((15682199533 : ℝ) / 2000000000) := by row
lemma row_2549 : Row 2549 ((2323031580297 : ℝ) / 1000000000000) ((2323031580667 : ℝ) / 1000000000000) ((20596795951 : ℝ) / 10000000000) ((2574599519 : ℝ) / 1250000000) ((78434564033 : ℝ) / 10000000000) ((39217282027 : ℝ) / 5000000000) := by row
lemma row_2551 : Row 2551 ((2323423891007 : ℝ) / 1000000000000) ((1161711945689 : ℝ) / 500000000000) ((1029889793 : ℝ) / 500000000) ((20597796061 : ℝ) / 10000000000) ((78442407171 : ℝ) / 10000000000) ((9805300899 : ℝ) / 1250000000) := by row
lemma row_2557 : Row 2557 ((2323815894143 : ℝ) / 1000000000000) ((464763178903 : ℝ) / 200000000000) ((20600790293 : ℝ) / 10000000000) ((10300395247 : ℝ) / 5000000000) ((39232949871 : ℝ) / 5000000000) ((78465899763 : ℝ) / 10000000000) := by row
lemma row_2579 : Row 2579 ((2324206977443 : ℝ) / 1000000000000) ((290525872227 : ℝ) / 125000000000) ((4122340499 : ℝ) / 2000000000) ((2576462837 : ℝ) / 1250000000) ((613684141 : ℝ) / 78125000) ((78551570069 : ℝ) / 10000000000) := by row
lemma row_2591 : Row 2591 ((2324594724631 : ℝ) / 1000000000000) ((464918945001 : ℝ) / 200000000000) ((4123522093 : ℝ) / 2000000000) ((10308805333 : ℝ) / 5000000000) ((15719598359 : ℝ) / 2000000000) ((9824748977 : ℝ) / 1250000000) := by row
lemma row_2593 : Row 2593 ((2324980676001 : ℝ) / 1000000000000) ((290622584547 : ℝ) / 125000000000) ((161082751 : ℝ) / 78125000) ((20618592329 : ℝ) / 10000000000) ((15721141569 : ℝ) / 2000000000) ((39302853933 : ℝ) / 5000000000) := by row
lemma row_2609 : Row 2609 ((2325366329683 : ℝ) / 1000000000000) ((2325366330059 : ℝ) / 1000000000000) ((10313207417 : ℝ) / 5000000000) ((4125283007 : ℝ) / 2000000000) ((78667222841 : ℝ) / 10000000000) ((39333611431 : ℝ) / 5000000000) := by row
lemma row_2617 : Row 2617 ((2325749618299 : ℝ) / 1000000000000) ((581437404669 : ℝ) / 250000000000) ((1289394121 : ℝ) / 625000000) ((20630306137 : ℝ) / 10000000000) ((15739567803 : ℝ) / 2000000000) ((19674459759 : ℝ) / 2500000000) := by row
lemma row_2621 : Row 2621 ((1163065867613 : ℝ) / 500000000000) ((581532933901 : ℝ) / 250000000000) ((20632246463 : ℝ) / 10000000000) ((2579030833 : ℝ) / 1250000000) ((78713112023 : ℝ) / 10000000000) ((19678278011 : ℝ) / 2500000000) := by row
lemma row_2633 : Row 2633 ((2326513268991 : ℝ) / 1000000000000) ((232651326937 : ℝ) / 100000000000) ((20638048077 : ℝ) / 10000000000) ((10319024139 : ℝ) / 5000000000) ((2461212237 : ℝ) / 312500000) ((15751758321 : ℝ) / 2000000000) := by row
lemma row_2647 : Row 2647 ((2326893063901 : ℝ) / 1000000000000) ((2326893064281 : ℝ) / 1000000000000) ((10322389541 : ℝ) / 5000000000) ((20644779283 : ℝ) / 10000000000) ((19702955503 : ℝ) / 2500000000) ((78811822033 : ℝ) / 10000000000) := by row
lemma row_2657 : Row 2657 ((1163635425037 : ℝ) / 500000000000) ((465454170091 : ℝ) / 200000000000) ((5162390607 : ℝ) / 2500000000) ((20649562629 : ℝ) / 10000000000) ((78849529447 : ℝ) / 10000000000) ((19712382367 : ℝ) / 2500000000) := by row
lemma row_2659 : Row 2659 ((1163823607197 : ℝ) / 500000000000) ((290955901847 : ℝ) / 125000000000) ((20650516663 : ℝ) / 10000000000) ((161332163 : ℝ) / 78125000) ((39428526951 : ℝ) / 5000000000) ((78857053923 : ℝ) / 10000000000) := by row
lemma row_2663 : Row 2663 ((2328023295627 : ℝ) / 1000000000000) ((232802329601 : ℝ) / 100000000000) ((5163105677 : ℝ) / 2500000000) ((20652422909 : ℝ) / 10000000000) ((9859010731 : ℝ) / 1250000000) ((78872085869 : ℝ) / 10000000000) := by row
lemma row_2671 : Row 2671 ((2328398811961 : ℝ) / 1000000000000) ((465679762469 : ℝ) / 200000000000) ((1032811257 : ℝ) / 500000000) ((20656225341 : ℝ) / 10000000000) ((78902082121 : ℝ) / 10000000000) ((39451041071 : ℝ) / 5000000000) := by row
lemma row_2677 : Row 2677 ((1164386601787 : ℝ) / 500000000000) ((2328773203959 : ℝ) / 1000000000000) ((2582383569 : ℝ) / 1250000000) ((20659068753 : ℝ) / 10000000000) ((3156980817 : ℝ) / 400000000) ((39462260223 : ℝ) / 5000000000) := by row
lemma row_2683 : Row 2683 ((1164573378029 : ℝ) / 500000000000) ((582286689111 : ℝ) / 250000000000) ((20661904793 : ℝ) / 10000000000) ((10330952497 : ℝ) / 5000000000) ((39473454247 : ℝ) / 5000000000) ((15789381703 : ℝ) / 2000000000) := by row
lemma row_2687 : Row 2687 ((465903894633 : ℝ) / 200000000000) ((145594967097 : ℝ) / 62500000000) ((20663791653 : ℝ) / 10000000000) ((10331895927 : ℝ) / 5000000000) ((19740451519 : ℝ) / 2500000000) ((78961806097 : ℝ) / 10000000000) := by row
lemma row_2689 : Row 2689 ((2329891635427 : ℝ) / 1000000000000) ((465978327163 : ℝ) / 200000000000) ((2583091737 : ℝ) / 1250000000) ((20664734097 : ℝ) / 10000000000) ((9871155819 : ℝ) / 1250000000) ((78969246573 : ℝ) / 10000000000) := by row
lemma row_2693 : Row 2693 ((1165131760443 : ℝ) / 500000000000) ((93210540851 : ℝ) / 40000000000) ((20666616017 : ℝ) / 10000000000) ((10333308109 : ℝ) / 5000000000) ((39492055459 : ℝ) / 5000000000) ((78984110939 : ℝ) / 10000000000) := by row
lemma row_2699 : Row 2699 ((2330634853971 : ℝ) / 1000000000000) ((2330634854361 : ℝ) / 1000000000000) ((20669433301 : ℝ) / 10000000000) ((10334716751 : ℝ) / 5000000000) ((1975159153 : ℝ) / 250000000) ((79006366141 : ℝ) / 10000000000) := by row
lemma row_2707 : Row 2707 ((1165502680783 : ℝ) / 500000000000) ((2331005361957 : ℝ) / 1000000000000) ((5168294681 : ℝ) / 2500000000) ((826927157 : ℝ) / 400000000) ((39517981443 : ℝ) / 5000000000) ((79035962907 : ℝ) / 10000000000) := by row
lemma row_2711 : Row 2711 ((2331374774199 : ℝ) / 1000000000000) ((2331374774591 : ℝ) / 1000000000000) ((10337523381 : ℝ) / 5000000000) ((20675046963 : ℝ) / 10000000000) ((19762682121 : ℝ) / 2500000000) ((15810145701 : ℝ) / 2000000000) := by row
lemma row_2713 : Row 2713 ((93269745671 : ℝ) / 40000000000) ((291467955271 : ℝ) / 125000000000) ((20675979617 : ℝ) / 10000000000) ((10337989909 : ℝ) / 5000000000) ((19764525779 : ℝ) / 2500000000) ((79058103137 : ℝ) / 10000000000) := by row
lemma row_2719 : Row 2719 ((93284489497 : ℝ) / 40000000000) ((2332112237819 : ℝ) / 1000000000000) ((20678773541 : ℝ) / 10000000000) ((10339386871 : ℝ) / 5000000000) ((19770048609 : ℝ) / 2500000000) ((79080194457 : ℝ) / 10000000000) := by row
lemma row_2729 : Row 2729 ((2332480019697 : ℝ) / 1000000000000) ((583120005023 : ℝ) / 250000000000) ((20683414683 : ℝ) / 10000000000) ((5170853721 : ℝ) / 2500000000) ((79116905197 : ℝ) / 10000000000) ((39558452609 : ℝ) / 5000000000) := by row
lemma row_2731 : Row 2731 ((145802903393 : ℝ) / 62500000000) ((583211613671 : ℝ) / 250000000000) ((20684340613 : ℝ) / 10000000000) ((10342170407 : ℝ) / 5000000000) ((19781057801 : ℝ) / 2500000000) ((3164969249 : ℝ) / 400000000) := by row
lemma row_2741 : Row 2741 ((2333212620527 : ℝ) / 1000000000000) ((583303155231 : ℝ) / 250000000000) ((20688958833 : ℝ) / 10000000000) ((10344479517 : ℝ) / 5000000000) ((79160780953 : ℝ) / 10000000000) ((39580390487 : ℝ) / 5000000000) := by row
lemma row_2749 : Row 2749 ((3646214767 : ℝ) / 1562500000) ((1166788725639 : ℝ) / 500000000000) ((10346319883 : ℝ) / 5000000000) ((20692639967 : ℝ) / 10000000000) ((79189924871 : ℝ) / 10000000000) ((19797481223 : ℝ) / 2500000000) := by row
lemma row_2753 : Row 2753 ((2333941219523 : ℝ) / 1000000000000) ((1166970609961 : ℝ) / 500000000000) ((20694475711 : ℝ) / 10000000000) ((2586809489 : ℝ) / 1250000000) ((79204465041 : ℝ) / 10000000000) ((39602232531 : ℝ) / 5000000000) := by row
lemma row_2767 : Row 2767 ((291788057453 : ℝ) / 125000000000) ((291788057503 : ℝ) / 125000000000) ((1035043897 : ℝ) / 500000000) ((20700878141 : ℝ) / 10000000000) ((79255189787 : ℝ) / 10000000000) ((4953449363 : ℝ) / 625000000) := by row
lemma row_2777 : Row 2777 ((291833232733 : ℝ) / 125000000000) ((466933172453 : ℝ) / 200000000000) ((10352714333 : ℝ) / 5000000000) ((20705428867 : ℝ) / 10000000000) ((79291264863 : ℝ) / 10000000000) ((19822816221 : ℝ) / 2500000000) := by row
lemma row_2789 : Row 2789 ((583756490673 : ℝ) / 250000000000) ((1167512981547 : ℝ) / 500000000000) ((517771631 : ℝ) / 250000000) ((20710865441 : ℝ) / 10000000000) ((39667191933 : ℝ) / 5000000000) ((79334383887 : ℝ) / 10000000000) := by row
lemma row_2791 : Row 2791 ((72980766067 : ℝ) / 31250000000) ((2335384514547 : ℝ) / 1000000000000) ((828470751 : ℝ) / 400000000) ((1294485561 : ℝ) / 625000000) ((3173662093 : ℝ) / 400000000) ((39670776173 : ℝ) / 5000000000) := by row
lemma row_2797 : Row 2797 ((1167871404331 : ℝ) / 500000000000) ((1167871404533 : ℝ) / 500000000000) ((2071447501 : ℝ) / 1000000000) ((20714475211 : ℝ) / 10000000000) ((39681513461 : ℝ) / 5000000000) ((79363026943 : ℝ) / 10000000000) := by row
lemma row_2801 : Row 2801 ((1168050167291 : ℝ) / 500000000000) ((2336100334987 : ℝ) / 1000000000000) ((10358137769 : ℝ) / 5000000000) ((20716275739 : ℝ) / 10000000000) ((39688658871 : ℝ) / 5000000000) ((79377317763 : ℝ) / 10000000000) := by row
lemma row_2803 : Row 2803 ((2336457349933 : ℝ) / 1000000000000) ((2336457350339 : ℝ) / 1000000000000) ((5179293679 : ℝ) / 2500000000) ((20717174917 : ℝ) / 10000000000) ((79384455501 : ℝ) / 10000000000) ((39692227761 : ℝ) / 5000000000) := by row
lemma row_2819 : Row 2819 ((1168407055273 : ℝ) / 500000000000) ((2336814110953 : ℝ) / 1000000000000) ((20724342241 : ℝ) / 10000000000) ((10362171221 : ℝ) / 5000000000) ((79441374901 : ℝ) / 10000000000) ((39720687461 : ℝ) / 5000000000) := by row
lemma row_2833 : Row 2833 ((2337168846267 : ℝ) / 1000000000000) ((93486753867 : ℝ) / 40000000000) ((20730576353 : ℝ) / 10000000000) ((10365288277 : ℝ) / 5000000000) ((19872728747 : ℝ) / 2500000000) ((79490915009 : ℝ) / 10000000000) := by row
lemma row_2837 : Row 2837 ((233752182897 : ℝ) / 100000000000) ((2337521829379 : ℝ) / 1000000000000) ((518308779 : ℝ) / 250000000) ((20732351361 : ℝ) / 10000000000) ((39752512169 : ℝ) / 5000000000) ((79505024359 : ℝ) / 10000000000) := by row
lemma row_2843 : Row 2843 ((2337874313989 : ℝ) / 1000000000000) ((2337874314399 : ℝ) / 1000000000000) ((10367504047 : ℝ) / 5000000000) ((4147001659 : ℝ) / 2000000000) ((39763075553 : ℝ) / 5000000000) ((79526151127 : ℝ) / 10000000000) := by row
lemma row_2851 : Row 2851 ((2338226055107 : ℝ) / 1000000000000) ((1169113027759 : ℝ) / 500000000000) ((2073854087 : ℝ) / 1000000000) ((20738541071 : ℝ) / 10000000000) ((79554250879 : ℝ) / 10000000000) ((795542509 : ℝ) / 100000000) := by row
lemma row_2857 : Row 2857 ((584644202307 : ℝ) / 250000000000) ((58464420241 : ℝ) / 25000000000) ((20741183137 : ℝ) / 10000000000) ((10370591669 : ℝ) / 5000000000) ((19893818503 : ℝ) / 2500000000) ((79575274033 : ℝ) / 10000000000) := by row
lemma row_2861 : Row 2861 ((292365853341 : ℝ) / 125000000000) ((2338926827141 : ℝ) / 1000000000000) ((1037147059 : ℝ) / 500000000) ((20742941381 : ℝ) / 10000000000) ((1989731623 : ℝ) / 250000000) ((79589264941 : ℝ) / 10000000000) := by row
lemma row_2879 : Row 2879 ((467855270973 : ℝ) / 200000000000) ((2339276355279 : ℝ) / 1000000000000) ((10375409141 : ℝ) / 5000000000) ((20750818483 : ℝ) / 10000000000) ((4978248931 : ℝ) / 625000000) ((79651982917 : ℝ) / 10000000000) := by row
lemma row_2887 : Row 2887 ((584905924423 : ℝ) / 250000000000) ((2339623698107 : ℝ) / 1000000000000) ((10377150721 : ℝ) / 5000000000) ((20754301643 : ℝ) / 10000000000) ((39839865893 : ℝ) / 5000000000) ((79679731807 : ℝ) / 10000000000) := by row
lemma row_2897 : Row 2897 ((2339970078017 : ℝ) / 1000000000000) ((2339970078433 : ℝ) / 1000000000000) ((20758640147 : ℝ) / 10000000000) ((5189660087 : ℝ) / 2500000000) ((79714309967 : ℝ) / 10000000000) ((19928577497 : ℝ) / 2500000000) := by row
lemma row_2903 : Row 2903 ((234031526269 : ℝ) / 100000000000) ((2340315263107 : ℝ) / 1000000000000) ((10380617643 : ℝ) / 5000000000) ((20761235487 : ℝ) / 10000000000) ((7973499963 : ℝ) / 1000000000) ((79734999651 : ℝ) / 10000000000) := by row
lemma row_2909 : Row 2909 ((1170329866963 : ℝ) / 500000000000) ((292582466793 : ℝ) / 125000000000) ((20763824397 : ℝ) / 10000000000) ((10381912299 : ℝ) / 5000000000) ((39877823287 : ℝ) / 5000000000) ((15951129319 : ℝ) / 2000000000) := by row
lemma row_2917 : Row 2917 ((585250873667 : ℝ) / 250000000000) ((2341003495087 : ℝ) / 1000000000000) ((20767267211 : ℝ) / 10000000000) ((5191816853 : ℝ) / 2500000000) ((9972888711 : ℝ) / 1250000000) ((79783109709 : ℝ) / 10000000000) := by row
lemma row_2927 : Row 2927 ((2341346312631 : ℝ) / 1000000000000) ((2341346313051 : ℝ) / 1000000000000) ((20771555817 : ℝ) / 10000000000) ((10385778009 : ℝ) / 5000000000) ((9977166607 : ℝ) / 1250000000) ((79817332877 : ℝ) / 10000000000) := by row
lemma row_2939 : Row 2939 ((292710994921 : ℝ) / 125000000000) ((2341687959789 : ℝ) / 1000000000000) ((1298542527 : ℝ) / 625000000) ((20776680633 : ℝ) / 10000000000) ((39929123327 : ℝ) / 5000000000) ((3194329867 : ℝ) / 400000000) := by row
lemma row_2953 : Row 2953 ((1171014105577 : ℝ) / 500000000000) ((292753526447 : ℝ) / 125000000000) ((5195657369 : ℝ) / 2500000000) ((20782629677 : ℝ) / 10000000000) ((79905768807 : ℝ) / 10000000000) ((19976442207 : ℝ) / 2500000000) := by row
lemma row_2957 : Row 2957 ((1171183424913 : ℝ) / 500000000000) ((2342366850249 : ℝ) / 1000000000000) ((166274587 : ℝ) / 80000000) ((2598040447 : ℝ) / 1250000000) ((19979826297 : ℝ) / 2500000000) ((79919305209 : ℝ) / 10000000000) := by row
lemma row_2963 : Row 2963 ((1171352515207 : ℝ) / 500000000000) ((1171352515419 : ℝ) / 500000000000) ((20786859397 : ℝ) / 10000000000) ((10393429799 : ℝ) / 5000000000) ((15987915093 : ℝ) / 2000000000) ((39969787743 : ℝ) / 5000000000) := by row
lemma row_2969 : Row 2969 ((468608505239 : ℝ) / 200000000000) ((117152126331 : ℝ) / 50000000000) ((20789389647 : ℝ) / 10000000000) ((2598673731 : ℝ) / 1250000000) ((79959804737 : ℝ) / 10000000000) ((39979902379 : ℝ) / 5000000000) := by row
lemma row_2971 : Row 2971 ((2343379339937 : ℝ) / 1000000000000) ((2343379340363 : ℝ) / 1000000000000) ((10395115893 : ℝ) / 5000000000) ((20790231987 : ℝ) / 10000000000) ((9995817343 : ℝ) / 1250000000) ((15993307753 : ℝ) / 2000000000) := by row
lemma row_2999 : Row 2999 ((73241122717 : ℝ) / 31250000000) ((2343715927371 : ℝ) / 1000000000000) ((20801955197 : ℝ) / 10000000000) ((10400977699 : ℝ) / 5000000000) ((80060341777 : ℝ) / 10000000000) ((40030170899 : ℝ) / 5000000000) := by row
lemma row_3001 : Row 3001 ((93761974857 : ℝ) / 40000000000) ((2344049371853 : ℝ) / 1000000000000) ((20802787867 : ℝ) / 10000000000) ((5200697017 : ℝ) / 2500000000) ((20016752111 : ℝ) / 2500000000) ((16013401693 : ℝ) / 2000000000) := by row
lemma row_3011 : Row 3011 ((586095648421 : ℝ) / 250000000000) ((2344382594113 : ℝ) / 1000000000000) ((10403470939 : ℝ) / 5000000000) ((20806942079 : ℝ) / 10000000000) ((40050137637 : ℝ) / 5000000000) ((16020055059 : ℝ) / 2000000000) := by row
lemma row_3019 : Row 3019 ((117235735463 : ℝ) / 50000000000) ((234471470969 : ℝ) / 100000000000) ((20810253929 : ℝ) / 10000000000) ((2081025413 : ℝ) / 1000000000) ((80126809287 : ℝ) / 10000000000) ((20031702327 : ℝ) / 2500000000) := by row
lemma row_3023 : Row 3023 ((36641342887 : ℝ) / 15625000000) ((2345045945199 : ℝ) / 1000000000000) ((10405953127 : ℝ) / 5000000000) ((4162381291 : ℝ) / 2000000000) ((80140049937 : ℝ) / 10000000000) ((40070024979 : ℝ) / 5000000000) := by row
lemma row_3037 : Row 3037 ((2345376741989 : ℝ) / 1000000000000) ((2345376742421 : ℝ) / 1000000000000) ((20817670087 : ℝ) / 10000000000) ((1301104393 : ℝ) / 625000000) ((1002328183 : ℝ) / 125000000) ((80186254661 : ℝ) / 10000000000) := by row
lemma row_3041 : Row 3041 ((2345706014297 : ℝ) / 1000000000000) ((234570601473 : ℝ) / 100000000000) ((20819311409 : ℝ) / 10000000000) ((2081931161 : ℝ) / 1000000000) ((40099708433 : ℝ) / 5000000000) ((80199416887 : ℝ) / 10000000000) := by row
lemma row_3049 : Row 3049 ((1173017426747 : ℝ) / 500000000000) ((293254356741 : ℝ) / 125000000000) ((20822586781 : ℝ) / 10000000000) ((10411293491 : ℝ) / 5000000000) ((80225689459 : ℝ) / 10000000000) ((2005642237 : ℝ) / 250000000) := by row
lemma row_3061 : Row 3061 ((2346362829879 : ℝ) / 1000000000000) ((1173181415157 : ℝ) / 500000000000) ((130171761 : ℝ) / 62500000) ((20827481961 : ℝ) / 10000000000) ((80264969379 : ℝ) / 10000000000) ((401324847 : ℝ) / 50000000) := by row
lemma row_3067 : Row 3067 ((1173344760251 : ℝ) / 500000000000) ((1173344760469 : ℝ) / 500000000000) ((5207480291 : ℝ) / 2500000000) ((4165984273 : ℝ) / 2000000000) ((80284551631 : ℝ) / 10000000000) ((20071137913 : ℝ) / 2500000000) := by row
lemma row_3079 : Row 3079 ((1173507786009 : ℝ) / 500000000000) ((469403114491 : ℝ) / 200000000000) ((2083478391 : ℝ) / 1000000000) ((20834784111 : ℝ) / 10000000000) ((80323601469 : ℝ) / 10000000000) ((8032360149 : ℝ) / 1000000000) := by row
lemma row_3083 : Row 3083 ((234734035279 : ℝ) / 100000000000) ((586835088307 : ℝ) / 250000000000) ((5209100023 : ℝ) / 2500000000) ((20836400293 : ℝ) / 10000000000) ((20084146067 : ℝ) / 2500000000) ((80336584289 : ℝ) / 10000000000) := by row
lemma row_3089 : Row 3089 ((117383235609 : ℝ) / 50000000000) ((2347664712619 : ℝ) / 1000000000000) ((5209704987 : ℝ) / 2500000000) ((20838820149 : ℝ) / 10000000000) ((80356026919 : ℝ) / 10000000000) ((4017801347 : ℝ) / 500000000) := by row
lemma row_3109 : Row 3109 ((1173994220771 : ℝ) / 500000000000) ((1173994220991 : ℝ) / 500000000000) ((162866001 : ℝ) / 78125000) ((20846848329 : ℝ) / 10000000000) ((8042056409 : ℝ) / 1000000000) ((80420564111 : ℝ) / 10000000000) := by row
lemma row_3119 : Row 3119 ((2348310088373 : ℝ) / 1000000000000) ((1174155044407 : ℝ) / 500000000000) ((2606355059 : ℝ) / 1250000000) ((20850840673 : ℝ) / 10000000000) ((20113169289 : ℝ) / 2500000000) ((80452677177 : ℝ) / 10000000000) := by row
lemma row_3121 : Row 3121 ((1174315351977 : ℝ) / 500000000000) ((587157676099 : ℝ) / 250000000000) ((10425818607 : ℝ) / 5000000000) ((4170327483 : ℝ) / 2000000000) ((20114771853 : ℝ) / 2500000000) ((80459087433 : ℝ) / 10000000000) := by row
lemma row_3137 : Row 3137 ((1174475557039 : ℝ) / 500000000000) ((2348951114521 : ℝ) / 1000000000000) ((20857990557 : ℝ) / 10000000000) ((10428995379 : ℝ) / 5000000000) ((80510222071 : ℝ) / 10000000000) ((20127555523 : ℝ) / 2500000000) := by row
lemma row_3163 : Row 3163 ((1174634944989 : ℝ) / 500000000000) ((1174634945211 : ℝ) / 500000000000) ((10434118719 : ℝ) / 5000000000) ((20868237639 : ℝ) / 10000000000) ((80592762223 : ℝ) / 10000000000) ((20148190561 : ℝ) / 2500000000) := by row
lemma row_3167 : Row 3167 ((1174793022763 : ℝ) / 500000000000) ((2349586045971 : ℝ) / 1000000000000) ((834792219 : ℝ) / 400000000) ((5217451419 : ℝ) / 2500000000) ((16121080091 : ℝ) / 2000000000) ((20151350119 : ℝ) / 2500000000) := by row
lemma row_3169 : Row 3169 ((1174950900881 : ℝ) / 500000000000) ((73434431319 : ℝ) / 31250000000) ((20870588659 : ℝ) / 10000000000) ((1043529443 : ℝ) / 500000000) ((40305856793 : ℝ) / 5000000000) ((80611713607 : ℝ) / 10000000000) := by row
lemma row_3181 : Row 3181 ((3672214623 : ℝ) / 1562500000) ((2350217359167 : ℝ) / 1000000000000) ((167002209 : ℝ) / 80000000) ((10437638163 : ℝ) / 5000000000) ((80649508907 : ℝ) / 10000000000) ((1260148577 : ℝ) / 156250000) := by row
lemma row_3187 : Row 3187 ((2350531725271 : ℝ) / 1000000000000) ((2350531725719 : ℝ) / 1000000000000) ((2087761241 : ℝ) / 1000000000) ((20877612611 : ℝ) / 10000000000) ((40334176567 : ℝ) / 5000000000) ((16133670631 : ℝ) / 2000000000) := by row
lemma row_3191 : Row 3191 ((117542274999 : ℝ) / 50000000000) ((2350845500429 : ℝ) / 1000000000000) ((5219791797 : ℝ) / 2500000000) ((20879167389 : ℝ) / 10000000000) ((20170224063 : ℝ) / 2500000000) ((80680896273 : ℝ) / 10000000000) := by row
lemma row_3203 : Row 3203 ((470231776273 : ℝ) / 200000000000) ((470231776363 : ℝ) / 200000000000) ((10441909207 : ℝ) / 5000000000) ((4176763723 : ℝ) / 2000000000) ((40359215743 : ℝ) / 5000000000) ((80718431507 : ℝ) / 10000000000) := by row
lemma row_3209 : Row 3209 ((235147108867 : ℝ) / 100000000000) ((2351471089121 : ℝ) / 1000000000000) ((1305383543 : ℝ) / 625000000) ((20886136889 : ℝ) / 10000000000) ((80737146401 : ℝ) / 10000000000) ((40368573211 : ℝ) / 5000000000) := by row
lemma row_3217 : Row 3217 ((587945678057 : ℝ) / 250000000000) ((58794567817 : ℝ) / 25000000000) ((10444610077 : ℝ) / 5000000000) ((4177844071 : ℝ) / 2000000000) ((40381022631 : ℝ) / 5000000000) ((80762045283 : ℝ) / 10000000000) := by row
lemma row_3221 : Row 3221 ((588023390211 : ℝ) / 250000000000) ((2352093561297 : ℝ) / 1000000000000) ((20890758657 : ℝ) / 10000000000) ((10445379429 : ℝ) / 5000000000) ((80774471483 : ℝ) / 10000000000) ((5048404469 : ℝ) / 625000000) := by row
lemma row_3229 : Row 3229 ((2352404023433 : ℝ) / 1000000000000) ((2352404023887 : ℝ) / 1000000000000) ((1305864327 : ℝ) / 625000000) ((20893829433 : ℝ) / 10000000000) ((80799277697 : ℝ) / 10000000000) ((40399638859 : ℝ) / 5000000000) := by row
lemma row_3251 : Row 3251 ((588178429209 : ℝ) / 250000000000) ((2352713717291 : ℝ) / 1000000000000) ((5225557357 : ℝ) / 2500000000) ((20902229629 : ℝ) / 10000000000) ((80867179193 : ℝ) / 10000000000) ((40433589607 : ℝ) / 5000000000) := by row
lemma row_3253 : Row 3253 ((1176510657249 : ℝ) / 500000000000) ((1176510657477 : ℝ) / 500000000000) ((20902989913 : ℝ) / 10000000000) ((10451495057 : ℝ) / 5000000000) ((40436664627 : ℝ) / 5000000000) ((3234933171 : ℝ) / 400000000) := by row
lemma row_3257 : Row 3257 ((2353328723043 : ℝ) / 1000000000000) ((4706657447 : ℝ) / 2000000000) ((5226127327 : ℝ) / 2500000000) ((20904509509 : ℝ) / 10000000000) ((40442809021 : ℝ) / 5000000000) ((80885618063 : ℝ) / 10000000000) := by row
lemma row_3259 : Row 3259 ((2353635754053 : ℝ) / 1000000000000) ((2353635754511 : ℝ) / 1000000000000) ((1045263411 : ℝ) / 500000000) ((20905268421 : ℝ) / 10000000000) ((40445878389 : ℝ) / 5000000000) ((80891756799 : ℝ) / 10000000000) := by row
lemma row_3271 : Row 3271 ((1176971298321 : ℝ) / 500000000000) ((2353942597101 : ℝ) / 1000000000000) ((20909810727 : ℝ) / 10000000000) ((1306863183 : ℝ) / 625000000) ((16185702053 : ℝ) / 2000000000) ((40464255143 : ℝ) / 5000000000) := by row
lemma row_3299 : Row 3299 ((588562078387 : ℝ) / 250000000000) ((294281039251 : ℝ) / 125000000000) ((20920337497 : ℝ) / 10000000000) ((10460168849 : ℝ) / 5000000000) ((40506873351 : ℝ) / 5000000000) ((81013746723 : ℝ) / 10000000000) := by row
lemma row_3301 : Row 3301 ((1177275717853 : ℝ) / 500000000000) ((2354551436167 : ℝ) / 1000000000000) ((4184217113 : ℝ) / 2000000000) ((10460542883 : ℝ) / 5000000000) ((20254951827 : ℝ) / 2500000000) ((81019807329 : ℝ) / 10000000000) := by row
lemma row_3307 : Row 3307 ((2354854374209 : ℝ) / 1000000000000) ((2354854374671 : ℝ) / 1000000000000) ((10461663359 : ℝ) / 5000000000) ((20923326919 : ℝ) / 10000000000) ((81037967119 : ℝ) / 10000000000) ((4051898357 : ℝ) / 500000000) := by row
lemma row_3313 : Row 3313 ((2355156763081 : ℝ) / 1000000000000) ((294394595443 : ℝ) / 125000000000) ((5231390827 : ℝ) / 2500000000) ((20925563509 : ℝ) / 10000000000) ((20264023503 : ℝ) / 2500000000) ((81056094033 : ℝ) / 10000000000) := by row
lemma row_3319 : Row 3319 ((294432325539 : ℝ) / 125000000000) ((294432325597 : ℝ) / 125000000000) ((20927795351 : ℝ) / 10000000000) ((653993611 : ℝ) / 312500000) ((81074188107 : ℝ) / 10000000000) ((2533568379 : ℝ) / 312500000) := by row
lemma row_3323 : Row 3323 ((1177879949941 : ℝ) / 500000000000) ((2355759900347 : ℝ) / 1000000000000) ((654040027 : ℝ) / 312500000) ((4185856213 : ℝ) / 2000000000) ((81086232673 : ℝ) / 10000000000) ((40543116347 : ℝ) / 5000000000) := by row
lemma row_3329 : Row 3329 ((2356060832773 : ℝ) / 1000000000000) ((2356060833239 : ℝ) / 1000000000000) ((2093150537 : ℝ) / 1000000000) ((20931505571 : ℝ) / 10000000000) ((16220854473 : ℝ) / 2000000000) ((40552136193 : ℝ) / 5000000000) := by row
lemma row_3331 : Row 3331 ((29454515291 : ℝ) / 12500000000) ((2356361223747 : ℝ) / 1000000000000) ((1308265367 : ℝ) / 625000000) ((20932246073 : ℝ) / 10000000000) ((81110278371 : ℝ) / 10000000000) ((10138784799 : ℝ) / 1250000000) := by row
lemma row_3343 : Row 3343 ((2356661433427 : ℝ) / 1000000000000) ((471332286779 : ℝ) / 200000000000) ((20936678419 : ℝ) / 10000000000) ((1046833931 : ℝ) / 500000000) ((40573119427 : ℝ) / 5000000000) ((649169911 : ℝ) / 80000000) := by row
lemma row_3347 : Row 3347 ((1178480282971 : ℝ) / 500000000000) ((2356960566411 : ℝ) / 1000000000000) ((5234537991 : ℝ) / 2500000000) ((4187630433 : ℝ) / 2000000000) ((40579098501 : ℝ) / 5000000000) ((81158197023 : ℝ) / 10000000000) := by row
lemma row_3359 : Row 3359 ((589314835241 : ℝ) / 250000000000) ((1178629670717 : ℝ) / 500000000000) ((20942560761 : ℝ) / 10000000000) ((10471280481 : ℝ) / 5000000000) ((40596992943 : ℝ) / 5000000000) ((81193985907 : ℝ) / 10000000000) := by row
lemma row_3361 : Row 3361 ((471511409723 : ℝ) / 200000000000) ((1178778524543 : ℝ) / 500000000000) ((261791173 : ℝ) / 125000000) ((20943294041 : ℝ) / 10000000000) ((81199938267 : ℝ) / 10000000000) ((5074996143 : ℝ) / 625000000) := by row
lemma row_3371 : Row 3371 ((2357854579111 : ℝ) / 1000000000000) ((2357854579583 : ℝ) / 1000000000000) ((10473475951 : ℝ) / 5000000000) ((20946952103 : ℝ) / 10000000000) ((40614823571 : ℝ) / 5000000000) ((81229647163 : ℝ) / 10000000000) := by row
lemma row_3373 : Row 3373 ((2358151226989 : ℝ) / 1000000000000) ((1179075613731 : ℝ) / 500000000000) ((5236920513 : ℝ) / 2500000000) ((20947682253 : ℝ) / 10000000000) ((4061778917 : ℝ) / 500000000) ((81235578361 : ℝ) / 10000000000) := by row
lemma row_3389 : Row 3389 ((589611924743 : ℝ) / 250000000000) ((1179223849723 : ℝ) / 500000000000) ((5238376451 : ℝ) / 2500000000) ((4190701201 : ℝ) / 2000000000) ((40641450853 : ℝ) / 5000000000) ((81282901727 : ℝ) / 10000000000) := by row
lemma row_3391 : Row 3391 ((36855355801 : ℝ) / 15625000000) ((2358742771739 : ℝ) / 1000000000000) ((20954231601 : ℝ) / 10000000000) ((10477115901 : ℝ) / 5000000000) ((81288801411 : ℝ) / 10000000000) ((10161100179 : ℝ) / 1250000000) := by row
lemma row_3407 : Row 3407 ((589759417381 : ℝ) / 250000000000) ((235903767 : ℝ) / 100000000) ((2096002073 : ℝ) / 1000000000) ((20960020931 : ℝ) / 10000000000) ((40667937083 : ℝ) / 5000000000) ((81335874187 : ℝ) / 10000000000) := by row
lemma row_3413 : Row 3413 ((1179665591439 : ℝ) / 500000000000) ((471866236671 : ℝ) / 200000000000) ((10481091893 : ℝ) / 5000000000) ((20962183987 : ℝ) / 10000000000) ((81353469479 : ℝ) / 10000000000) ((162706939 : ℝ) / 20000000) := by row
lemma row_3433 : Row 3433 ((2359624180241 : ℝ) / 1000000000000) ((2359624180719 : ℝ) / 1000000000000) ((2621170407 : ℝ) / 1250000000) ((20969363457 : ℝ) / 10000000000) ((20352974481 : ℝ) / 2500000000) ((16282379589 : ℝ) / 2000000000) := by row
lemma row_3449 : Row 3449 ((2359915470657 : ℝ) / 1000000000000) ((73747358473 : ℝ) / 31250000000) ((20975073099 : ℝ) / 10000000000) ((209750733 : ℝ) / 100000000) ((81458396119 : ℝ) / 10000000000) ((4072919807 : ℝ) / 500000000) := by row
lemma row_3457 : Row 3457 ((2360205409769 : ℝ) / 1000000000000) ((2360205410249 : ℝ) / 1000000000000) ((20977916879 : ℝ) / 10000000000) ((524447927 : ℝ) / 250000000) ((81481564389 : ℝ) / 10000000000) ((8148156441 : ℝ) / 1000000000) := by row
lemma row_3461 : Row 3461 ((14753091737 : ℝ) / 6250000000) ((2360494678401 : ℝ) / 1000000000000) ((2622417 : ℝ) / 1250000) ((20979336201 : ℝ) / 10000000000) ((40746564213 : ℝ) / 5000000000) ((81493128447 : ℝ) / 10000000000) := by row
lemma row_3463 : Row 3463 ((1180391805877 : ℝ) / 500000000000) ((590195903059 : ℝ) / 250000000000) ((2098004487 : ℝ) / 1000000000) ((20980045071 : ℝ) / 10000000000) ((40749452717 : ℝ) / 5000000000) ((16299781091 : ℝ) / 2000000000) := by row
lemma row_3467 : Row 3467 ((2361072378719 : ℝ) / 1000000000000) ((1180536189601 : ℝ) / 500000000000) ((1311341327 : ℝ) / 625000000) ((20981461433 : ℝ) / 10000000000) ((40755224723 : ℝ) / 5000000000) ((81510449467 : ℝ) / 10000000000) := by row
lemma row_3469 : Row 3469 ((2361360812523 : ℝ) / 1000000000000) ((2361360813007 : ℝ) / 1000000000000) ((839286749 : ℝ) / 400000000) ((10491084463 : ℝ) / 5000000000) ((81516216459 : ℝ) / 10000000000) ((509476353 : ℝ) / 62500000) := by row
lemma row_3491 : Row 3491 ((472329816007 : ℝ) / 200000000000) ((59041227013 : ℝ) / 25000000000) ((1049496053 : ℝ) / 500000000) ((20989921261 : ℝ) / 10000000000) ((81579435061 : ℝ) / 10000000000) ((40789717541 : ℝ) / 5000000000) := by row
lemma row_3499 : Row 3499 ((590483882727 : ℝ) / 250000000000) ((1180967765697 : ℝ) / 500000000000) ((10496363251 : ℝ) / 5000000000) ((20992726703 : ℝ) / 10000000000) ((81602324913 : ℝ) / 10000000000) ((40801162467 : ℝ) / 5000000000) := by row
lemma row_3511 : Row 3511 ((2362221326849 : ℝ) / 1000000000000) ((295277665917 : ℝ) / 125000000000) ((10498460597 : ℝ) / 5000000000) ((4199384279 : ℝ) / 2000000000) ((81636561751 : ℝ) / 10000000000) ((20409140443 : ℝ) / 2500000000) := by row
lemma row_3517 : Row 3517 ((590626536497 : ℝ) / 250000000000) ((590626536619 : ℝ) / 250000000000) ((20999012509 : ℝ) / 10000000000) ((2099901271 : ℝ) / 1000000000) ((40826818157 : ℝ) / 5000000000) ((16330727267 : ℝ) / 2000000000) := by row
lemma row_3527 : Row 3527 ((1181395239613 : ℝ) / 500000000000) ((472558095943 : ℝ) / 200000000000) ((420049783 : ℝ) / 200000000) ((21002489351 : ℝ) / 10000000000) ((20420507323 : ℝ) / 2500000000) ((81682029313 : ℝ) / 10000000000) := by row
lemma row_3529 : Row 3529 ((1181537003151 : ℝ) / 500000000000) ((295384250849 : ℝ) / 125000000000) ((21003183151 : ℝ) / 10000000000) ((2625397919 : ℝ) / 1250000000) ((40843849113 : ℝ) / 5000000000) ((81687698247 : ℝ) / 10000000000) := by row
lemma row_3533 : Row 3533 ((1181678686347 : ℝ) / 500000000000) ((472671474637 : ℝ) / 200000000000) ((21004569829 : ℝ) / 10000000000) ((2100457003 : ℝ) / 1000000000) ((81699026463 : ℝ) / 10000000000) ((20424756621 : ℝ) / 2500000000) := by row
lemma row_3539 : Row 3539 ((295455052283 : ℝ) / 125000000000) ((590910104689 : ℝ) / 250000000000) ((4201329309 : ℝ) / 2000000000) ((10503323373 : ℝ) / 5000000000) ((81715994793 : ℝ) / 10000000000) ((40857997407 : ℝ) / 5000000000) := by row
lemma row_3541 : Row 3541 ((59098074599 : ℝ) / 25000000000) ((2363922984453 : ℝ) / 1000000000000) ((10503668953 : ℝ) / 5000000000) ((21007338107 : ℝ) / 10000000000) ((81721644511 : ℝ) / 10000000000) ((20430411133 : ℝ) / 2500000000) := by row
lemma row_3547 : Row 3547 ((2364205390059 : ℝ) / 1000000000000) ((2364205390553 : ℝ) / 1000000000000) ((21009409361 : ℝ) / 10000000000) ((10504704781 : ℝ) / 5000000000) ((81738574537 : ℝ) / 10000000000) ((40869287279 : ℝ) / 5000000000) := by row
lemma row_3557 : Row 3557 ((2364487318449 : ℝ) / 1000000000000) ((73890228717 : ℝ) / 31250000000) ((10506426531 : ℝ) / 5000000000) ((21012853263 : ℝ) / 10000000000) ((81766727709 : ℝ) / 10000000000) ((8176672773 : ℝ) / 1000000000) := by row
lemma row_3559 : Row 3559 ((2364768454237 : ℝ) / 1000000000000) ((2364768454733 : ℝ) / 1000000000000) ((21013540499 : ℝ) / 10000000000) ((210135407 : ℝ) / 100000000) ((16354469769 : ℝ) / 2000000000) ((40886174433 : ℝ) / 5000000000) := by row
lemma row_3571 : Row 3571 ((2365049432039 : ℝ) / 1000000000000) ((295631179067 : ℝ) / 125000000000) ((21017656033 : ℝ) / 10000000000) ((10508828117 : ℝ) / 5000000000) ((16361201893 : ℝ) / 2000000000) ((40903004743 : ℝ) / 5000000000) := by row
lemma row_3581 : Row 3581 ((2365329465643 : ℝ) / 1000000000000) ((2365329466141 : ℝ) / 1000000000000) ((21021073807 : ℝ) / 10000000000) ((2627634251 : ℝ) / 1250000000) ((81833973689 : ℝ) / 10000000000) ((8183397371 : ℝ) / 1000000000) := by row
lemma row_3583 : Row 3583 ((36962636207 : ℝ) / 15625000000) ((2365608717747 : ℝ) / 1000000000000) ((21021756077 : ℝ) / 10000000000) ((10510878139 : ℝ) / 5000000000) ((81839557163 : ℝ) / 10000000000) ((1278743081 : ℝ) / 156250000) := by row
lemma row_3593 : Row 3593 ((2365887812977 : ℝ) / 1000000000000) ((2365887813477 : ℝ) / 1000000000000) ((10512580513 : ℝ) / 5000000000) ((21025161227 : ℝ) / 10000000000) ((81867427861 : ℝ) / 10000000000) ((40933713941 : ℝ) / 5000000000) := by row
lemma row_3607 : Row 3607 ((236616613193 : ℝ) / 100000000000) ((2366166132431 : ℝ) / 1000000000000) ((5257477533 : ℝ) / 2500000000) ((21029910333 : ℝ) / 10000000000) ((81906316799 : ℝ) / 10000000000) ((4095315841 : ℝ) / 500000000) := by row
lemma row_3613 : Row 3613 ((295805421329 : ℝ) / 125000000000) ((1183221685567 : ℝ) / 500000000000) ((4206387827 : ℝ) / 2000000000) ((2628992417 : ℝ) / 1250000000) ((81922937301 : ℝ) / 10000000000) ((40961468661 : ℝ) / 5000000000) := by row
lemma row_3617 : Row 3617 ((591680037233 : ℝ) / 250000000000) ((473344029887 : ℝ) / 200000000000) ((2629161213 : ℝ) / 1250000000) ((4206657981 : ℝ) / 2000000000) ((81934002309 : ℝ) / 10000000000) ((8193400233 : ℝ) / 1000000000) := by row
lemma row_3623 : Row 3623 ((1183498310573 : ℝ) / 500000000000) ((47339932433 : ℝ) / 20000000000) ((21035312419 : ℝ) / 10000000000) ((1051765631 : ℝ) / 500000000) ((40975288449 : ℝ) / 5000000000) ((81950576919 : ℝ) / 10000000000) := by row
lemma row_3631 : Row 3631 ((1183636317749 : ℝ) / 500000000000) ((2367272636003 : ℝ) / 1000000000000) ((21038003533 : ℝ) / 10000000000) ((10519001867 : ℝ) / 5000000000) ((10246579213 : ℝ) / 1250000000) ((3278905349 : ℝ) / 400000000) := by row
lemma row_3637 : Row 3637 ((1183774020861 : ℝ) / 500000000000) ((591887010557 : ℝ) / 250000000000) ((21040017507 : ℝ) / 10000000000) ((5260004427 : ℝ) / 2500000000) ((81989144439 : ℝ) / 10000000000) ((4099457223 : ℝ) / 500000000) := by row
lemma row_3643 : Row 3643 ((473564598721 : ℝ) / 200000000000) ((36997234283 : ℝ) / 15625000000) ((5260506939 : ℝ) / 2500000000) ((21042027957 : ℝ) / 10000000000) ((2050140699 : ℝ) / 250000000) ((82005627981 : ℝ) / 10000000000) := by row
lemma row_3659 : Row 3659 ((592024373161 : ℝ) / 250000000000) ((74003046661 : ℝ) / 31250000000) ((10523685157 : ℝ) / 5000000000) ((4209474103 : ℝ) / 2000000000) ((2051236291 : ℝ) / 250000000) ((82049451661 : ℝ) / 10000000000) := by row
lemma row_3671 : Row 3671 ((2368370791359 : ℝ) / 1000000000000) ((592092697967 : ℝ) / 250000000000) ((1052568003 : ℝ) / 500000000) ((21051360261 : ℝ) / 10000000000) ((2565068557 : ℝ) / 312500000) ((16416438769 : ℝ) / 2000000000) := by row
lemma row_3673 : Row 3673 ((1184321598349 : ℝ) / 500000000000) ((296080399651 : ℝ) / 125000000000) ((5263005899 : ℝ) / 2500000000) ((21052023797 : ℝ) / 10000000000) ((641309691 : ℝ) / 78125000) ((82087640469 : ℝ) / 10000000000) := by row
lemma row_3677 : Row 3677 ((592228863427 : ℝ) / 250000000000) ((2368915454219 : ℝ) / 1000000000000) ((21053349451 : ℝ) / 10000000000) ((5263337413 : ℝ) / 2500000000) ((82098524803 : ℝ) / 10000000000) ((10262315603 : ℝ) / 1250000000) := by row
lemma row_3691 : Row 3691 ((473837482909 : ℝ) / 200000000000) ((2369187415057 : ℝ) / 1000000000000) ((4211595447 : ℝ) / 2000000000) ((5264494359 : ℝ) / 2500000000) ((4106826351 : ℝ) / 500000000) ((82136527041 : ℝ) / 10000000000) := by row
lemma row_3697 : Row 3697 ((296182292979 : ℝ) / 125000000000) ((473891668869 : ℝ) / 200000000000) ((21059954547 : ℝ) / 10000000000) ((5264988687 : ℝ) / 2500000000) ((82152769579 : ℝ) / 10000000000) ((51345481 : ℝ) / 6250000) := by row
lemma row_3701 : Row 3701 ((1184864416709 : ℝ) / 500000000000) ((592432208483 : ℝ) / 250000000000) ((5265317689 : ℝ) / 2500000000) ((21061270957 : ℝ) / 10000000000) ((82163583313 : ℝ) / 10000000000) ((41081791667 : ℝ) / 5000000000) := by row
lemma row_3709 : Row 3709 ((2369999030661 : ℝ) / 1000000000000) ((296249878897 : ℝ) / 125000000000) ((10531949197 : ℝ) / 5000000000) ((4212779719 : ℝ) / 2000000000) ((20546293941 : ℝ) / 2500000000) ((16437035157 : ℝ) / 2000000000) := by row
lemma row_3719 : Row 3719 ((296283580639 : ℝ) / 125000000000) ((592567161407 : ℝ) / 250000000000) ((164587297 : ℝ) / 78125000) ((21067174217 : ℝ) / 10000000000) ((82212100929 : ℝ) / 10000000000) ((1644242019 : ℝ) / 200000000) := by row
lemma row_3727 : Row 3727 ((1185268767299 : ℝ) / 500000000000) ((474107507023 : ℝ) / 200000000000) ((1316861713 : ℝ) / 625000000) ((21069787609 : ℝ) / 10000000000) ((10279198623 : ℝ) / 1250000000) ((16446717801 : ℝ) / 2000000000) := by row
lemma row_3733 : Row 3733 ((2370805846913 : ℝ) / 1000000000000) ((2370805847431 : ℝ) / 1000000000000) ((21071743327 : ℝ) / 10000000000) ((2633967941 : ℝ) / 1250000000) ((82249674779 : ℝ) / 10000000000) ((205624187 : ℝ) / 25000000) := by row
lemma row_3739 : Row 3739 ((2371073727973 : ℝ) / 1000000000000) ((592768432123 : ℝ) / 250000000000) ((21073695723 : ℝ) / 10000000000) ((5268423981 : ℝ) / 2500000000) ((82265734739 : ℝ) / 10000000000) ((2056643369 : ℝ) / 250000000) := by row
lemma row_3761 : Row 3761 ((2371341179163 : ℝ) / 1000000000000) ((2371341179683 : ℝ) / 1000000000000) ((21080824563 : ℝ) / 10000000000) ((5270206191 : ℝ) / 2500000000) ((41162200787 : ℝ) / 5000000000) ((16464880319 : ℝ) / 2000000000) := by row
lemma row_3767 : Row 3767 ((474321413179 : ℝ) / 200000000000) ((148225441651 : ℝ) / 62500000000) ((21082760677 : ℝ) / 10000000000) ((10541380439 : ℝ) / 5000000000) ((41170171033 : ℝ) / 5000000000) ((82340342087 : ℝ) / 10000000000) := by row
lemma row_3769 : Row 3769 ((296484066141 : ℝ) / 125000000000) ((47437450593 : ℝ) / 20000000000) ((21083405281 : ℝ) / 10000000000) ((10541702741 : ℝ) / 5000000000) ((41172824961 : ℝ) / 5000000000) ((82345649943 : ℝ) / 10000000000) := by row
lemma row_3779 : Row 3779 ((1186068925747 : ℝ) / 500000000000) ((2372137852017 : ℝ) / 1000000000000) ((21086622553 : ℝ) / 10000000000) ((10543311377 : ℝ) / 5000000000) ((82372147023 : ℝ) / 10000000000) ((20593036761 : ℝ) / 2500000000) := by row
lemma row_3793 : Row 3793 ((2372402471763 : ℝ) / 1000000000000) ((2372402472287 : ℝ) / 1000000000000) ((21091110731 : ℝ) / 10000000000) ((5272777733 : ℝ) / 2500000000) ((41204562703 : ℝ) / 5000000000) ((82409125427 : ℝ) / 10000000000) := by row
lemma row_3797 : Row 3797 ((593166528829 : ℝ) / 250000000000) ((2372666115841 : ℝ) / 1000000000000) ((2636548707 : ℝ) / 1250000000) ((21092389857 : ℝ) / 10000000000) ((10302458199 : ℝ) / 1250000000) ((82419665613 : ℝ) / 10000000000) := by row
lemma row_3803 : Row 3803 ((2372929481131 : ℝ) / 1000000000000) ((2372929481657 : ℝ) / 1000000000000) ((10547152607 : ℝ) / 5000000000) ((4218861083 : ℝ) / 2000000000) ((82435455069 : ℝ) / 10000000000) ((8243545509 : ℝ) / 1000000000) := by row
lemma row_3821 : Row 3821 ((2373192431433 : ℝ) / 1000000000000) ((59329810799 : ℝ) / 25000000000) ((21100031619 : ℝ) / 10000000000) ((1055001591 : ℝ) / 500000000) ((2577583577 : ℝ) / 312500000) ((16496534897 : ℝ) / 2000000000) := by row
lemma row_3823 : Row 3823 ((1186727071513 : ℝ) / 500000000000) ((1186727071777 : ℝ) / 500000000000) ((10550333009 : ℝ) / 5000000000) ((21100666219 : ℝ) / 10000000000) ((41243953663 : ℝ) / 5000000000) ((82487907347 : ℝ) / 10000000000) := by row
lemma row_3833 : Row 3833 ((474743143541 : ℝ) / 200000000000) ((1186857859117 : ℝ) / 500000000000) ((5275958111 : ℝ) / 2500000000) ((4220766529 : ℝ) / 2000000000) ((82514030643 : ℝ) / 10000000000) ((10314253833 : ℝ) / 1250000000) := by row
lemma row_3847 : Row 3847 ((593494152489 : ℝ) / 250000000000) ((1186988305243 : ℝ) / 500000000000) ((21108249913 : ℝ) / 10000000000) ((10554125057 : ℝ) / 5000000000) ((82550489017 : ℝ) / 10000000000) ((41275244519 : ℝ) / 5000000000) := by row
lemma row_3851 : Row 3851 ((37097446137 : ℝ) / 15625000000) ((2374236553299 : ℝ) / 1000000000000) ((10554754369 : ℝ) / 5000000000) ((21109508939 : ℝ) / 10000000000) ((5160055083 : ℝ) / 625000000) ((82560881349 : ℝ) / 10000000000) := by row
lemma row_3853 : Row 3853 ((118724811279 : ℝ) / 50000000000) ((37101503533 : ℝ) / 15625000000) ((3298459 : ℝ) / 1562500) ((21110137801 : ℝ) / 10000000000) ((20641518359 : ℝ) / 2500000000) ((82566073457 : ℝ) / 10000000000) := by row
lemma row_3863 : Row 3863 ((1187377881801 : ℝ) / 500000000000) ((474951152827 : ℝ) / 200000000000) ((21113276433 : ℝ) / 10000000000) ((10556638317 : ℝ) / 5000000000) ((5161999601 : ℝ) / 625000000) ((82591993637 : ℝ) / 10000000000) := by row
lemma row_3877 : Row 3877 ((296876828721 : ℝ) / 125000000000) ((1187507315151 : ℝ) / 500000000000) ((2111765553 : ℝ) / 1000000000) ((21117655731 : ℝ) / 10000000000) ((41314084683 : ℝ) / 5000000000) ((82628169387 : ℝ) / 10000000000) := by row
lemma row_3881 : Row 3881 ((1187636280579 : ℝ) / 500000000000) ((2375272561693 : ℝ) / 1000000000000) ((4223780689 : ℝ) / 2000000000) ((10559451823 : ℝ) / 5000000000) ((82638481303 : ℝ) / 10000000000) ((20659620331 : ℝ) / 2500000000) := by row
lemma row_3889 : Row 3889 ((593882556677 : ℝ) / 250000000000) ((593882556811 : ℝ) / 250000000000) ((4224278991 : ℝ) / 2000000000) ((5280348789 : ℝ) / 2500000000) ((82659073331 : ℝ) / 10000000000) ((10332384169 : ℝ) / 1250000000) := by row
lemma row_3907 : Row 3907 ((1187893681109 : ℝ) / 500000000000) ((475157472551 : ℝ) / 200000000000) ((21126979909 : ℝ) / 10000000000) ((2112698011 : ℝ) / 1000000000) ((4135262547 : ℝ) / 500000000) ((82705250961 : ℝ) / 10000000000) := by row
lemma row_3911 : Row 3911 ((95041732523 : ℝ) / 40000000000) ((2376043313613 : ℝ) / 1000000000000) ((10564108547 : ℝ) / 5000000000) ((4225643459 : ℝ) / 2000000000) ((82715483737 : ℝ) / 10000000000) ((41357741879 : ℝ) / 5000000000) := by row
lemma row_3917 : Row 3917 ((2376299002157 : ℝ) / 1000000000000) ((297037375337 : ℝ) / 125000000000) ((21130070213 : ℝ) / 10000000000) ((10565035207 : ℝ) / 5000000000) ((41365406663 : ℝ) / 5000000000) ((82730813347 : ℝ) / 10000000000) := by row
lemma row_3919 : Row 3919 ((1188277149789 : ℝ) / 500000000000) ((1188277150059 : ℝ) / 500000000000) ((21130687213 : ℝ) / 10000000000) ((10565343707 : ℝ) / 5000000000) ((82735917971 : ℝ) / 10000000000) ((10341989749 : ℝ) / 1250000000) := by row
lemma row_3923 : Row 3923 ((297101183339 : ℝ) / 125000000000) ((2376809467253 : ℝ) / 1000000000000) ((10565960077 : ℝ) / 5000000000) ((4226384071 : ℝ) / 2000000000) ((20686529863 : ℝ) / 2500000000) ((82746119473 : ℝ) / 10000000000) := by row
lemma row_3929 : Row 3929 ((237706437367 : ℝ) / 100000000000) ((594266093553 : ℝ) / 250000000000) ((10566883463 : ℝ) / 5000000000) ((21133767127 : ℝ) / 10000000000) ((16552280437 : ℝ) / 2000000000) ((41380701103 : ℝ) / 5000000000) := by row
lemma row_3931 : Row 3931 ((1188659445679 : ℝ) / 500000000000) ((2377318891901 : ℝ) / 1000000000000) ((10567190907 : ℝ) / 5000000000) ((4226876403 : ℝ) / 2000000000) ((20691622811 : ℝ) / 2500000000) ((16553298253 : ℝ) / 2000000000) := by row
lemma row_3943 : Row 3943 ((1188786639777 : ℝ) / 500000000000) ((1188786640049 : ℝ) / 500000000000) ((5284515949 : ℝ) / 2500000000) ((21138063997 : ℝ) / 10000000000) ((1293702677 : ℝ) / 156250000) ((82796971349 : ℝ) / 10000000000) := by row
lemma row_3947 : Row 3947 ((2377826893553 : ℝ) / 1000000000000) ((1188913447049 : ℝ) / 500000000000) ((10569644167 : ℝ) / 5000000000) ((4227857707 : ℝ) / 2000000000) ((41403555373 : ℝ) / 5000000000) ((82807110767 : ℝ) / 10000000000) := by row
lemma row_3967 : Row 3967 ((594520062633 : ℝ) / 250000000000) ((1189040125539 : ℝ) / 500000000000) ((21145390229 : ℝ) / 10000000000) ((2114539043 : ℝ) / 1000000000) ((16571530839 : ℝ) / 2000000000) ((10357206777 : ℝ) / 1250000000) := by row
lemma row_3989 : Row 3989 ((2378332330189 : ℝ) / 1000000000000) ((148645770671 : ℝ) / 62500000000) ((21152062619 : ℝ) / 10000000000) ((1057603141 : ℝ) / 500000000) ((82912958509 : ℝ) / 10000000000) ((8291295853 : ℝ) / 1000000000) := by row
lemma row_4001 : Row 4001 ((37165359681 : ℝ) / 15625000000) ((594645755033 : ℝ) / 250000000000) ((21155684747 : ℝ) / 10000000000) ((5288921237 : ℝ) / 2500000000) ((41471498039 : ℝ) / 5000000000) ((82942996099 : ℝ) / 10000000000) := by row
lemma row_4003 : Row 4003 ((2378832957099 : ℝ) / 1000000000000) ((148677059853 : ℝ) / 62500000000) ((21156287251 : ℝ) / 10000000000) ((5289071863 : ℝ) / 2500000000) ((82947993579 : ℝ) / 10000000000) ((3240156 : ℝ) / 390625) := by row
lemma row_4007 : Row 4007 ((2379082769739 : ℝ) / 1000000000000) ((2379082770289 : ℝ) / 1000000000000) ((1322343203 : ℝ) / 625000000) ((21157491449 : ℝ) / 10000000000) ((10369747637 : ℝ) / 1250000000) ((82957981117 : ℝ) / 10000000000) := by row
lemma row_4013 : Row 4013 ((2379332333003 : ℝ) / 1000000000000) ((1189666166777 : ℝ) / 500000000000) ((21159294721 : ℝ) / 10000000000) ((10579647461 : ℝ) / 5000000000) ((20743235923 : ℝ) / 2500000000) ((82972943713 : ℝ) / 10000000000) := by row
lemma row_4019 : Row 4019 ((475916304627 : ℝ) / 200000000000) ((2379581523687 : ℝ) / 1000000000000) ((846443807 : ℝ) / 400000000) ((1322568461 : ℝ) / 625000000) ((41493941967 : ℝ) / 5000000000) ((16597576791 : ℝ) / 2000000000) := by row
lemma row_4021 : Row 4021 ((18592424541 : ℝ) / 7812500000) ((2379830341801 : ℝ) / 1000000000000) ((21161694657 : ℝ) / 10000000000) ((10580847429 : ℝ) / 5000000000) ((41496429529 : ℝ) / 5000000000) ((82992859079 : ℝ) / 10000000000) := by row
lemma row_4027 : Row 4027 ((1190039517801 : ℝ) / 500000000000) ((595019759039 : ℝ) / 250000000000) ((21163491101 : ℝ) / 10000000000) ((10581745651 : ℝ) / 5000000000) ((41503884799 : ℝ) / 5000000000) ((83007769619 : ℝ) / 10000000000) := by row
lemma row_4049 : Row 4049 ((297540919927 : ℝ) / 125000000000) ((2380327359971 : ℝ) / 1000000000000) ((21170052497 : ℝ) / 10000000000) ((10585026349 : ℝ) / 5000000000) ((1661245043 : ℝ) / 200000000) ((83062252171 : ℝ) / 10000000000) := by row
lemma row_4051 : Row 4051 ((2380574333977 : ℝ) / 1000000000000) ((2380574334533 : ℝ) / 1000000000000) ((4234129401 : ℝ) / 2000000000) ((10585323603 : ℝ) / 5000000000) ((41533595211 : ℝ) / 5000000000) ((83067190443 : ℝ) / 10000000000) := by row
lemma row_4057 : Row 4057 ((476164237321 : ℝ) / 200000000000) ((1190410593581 : ℝ) / 500000000000) ((21172428561 : ℝ) / 10000000000) ((10586214381 : ℝ) / 5000000000) ((41540995311 : ℝ) / 5000000000) ((83081990643 : ℝ) / 10000000000) := by row
lemma row_4073 : Row 4073 ((2381067674157 : ℝ) / 1000000000000) ((476213534943 : ℝ) / 200000000000) ((21177164981 : ℝ) / 10000000000) ((10588582591 : ℝ) / 5000000000) ((41560675533 : ℝ) / 5000000000) ((83121351087 : ℝ) / 10000000000) := by row
lemma row_4079 : Row 4079 ((238131319343 : ℝ) / 100000000000) ((2381313193989 : ℝ) / 1000000000000) ((2647366971 : ℝ) / 1250000000) ((21178935969 : ℝ) / 10000000000) ((83136071383 : ℝ) / 10000000000) ((20784017851 : ℝ) / 2500000000) := by row
lemma row_4091 : Row 4091 ((595389587889 : ℝ) / 250000000000) ((595389588029 : ℝ) / 250000000000) ((10591234301 : ℝ) / 5000000000) ((21182468803 : ℝ) / 10000000000) ((83165447169 : ℝ) / 10000000000) ((8316544719 : ℝ) / 1000000000) := by row
lemma row_4093 : Row 4093 ((297725348821 : ℝ) / 125000000000) ((2381802791129 : ℝ) / 1000000000000) ((21183056279 : ℝ) / 10000000000) ((132394103 : ℝ) / 62500000) ((41585167377 : ℝ) / 5000000000) ((3326813391 : ℝ) / 400000000) := by row
lemma row_4099 : Row 4099 ((2382047110137 : ℝ) / 1000000000000) ((2382047110699 : ℝ) / 1000000000000) ((10592408691 : ℝ) / 5000000000) ((21184817583 : ℝ) / 10000000000) ((16636996639 : ℝ) / 2000000000) ((5199061451 : ℝ) / 625000000) := by row
lemma row_4111 : Row 4111 ((1191145536039 : ℝ) / 500000000000) ((2382291072641 : ℝ) / 1000000000000) ((1059416547 : ℝ) / 500000000) ((21188331141 : ℝ) / 10000000000) ((41607107929 : ℝ) / 5000000000) ((83214215879 : ℝ) / 10000000000) := by row
lemma row_4127 : Row 4127 ((476506864379 : ℝ) / 200000000000) ((2382534322459 : ℝ) / 1000000000000) ((4238599571 : ℝ) / 2000000000) ((2649124757 : ℝ) / 1250000000) ((83253060287 : ℝ) / 10000000000) ((20813265077 : ℝ) / 2500000000) := by row
lemma row_4129 : Row 4129 ((476555325731 : ℝ) / 200000000000) ((119138831461 : ℝ) / 50000000000) ((10596789897 : ℝ) / 5000000000) ((4238715999 : ℝ) / 2000000000) ((2601809539 : ℝ) / 312500000) ((83257905269 : ℝ) / 10000000000) := by row
lemma row_4133 : Row 4133 ((2383018818047 : ℝ) / 1000000000000) ((2383018818613 : ℝ) / 1000000000000) ((847789709 : ℝ) / 400000000) ((10597371463 : ℝ) / 5000000000) ((16653517627 : ℝ) / 2000000000) ((20816897039 : ℝ) / 2500000000) := by row
lemma row_4139 : Row 4139 ((2383260773043 : ℝ) / 1000000000000) ((238326077361 : ℝ) / 100000000000) ((21196484761 : ℝ) / 10000000000) ((10598242481 : ℝ) / 5000000000) ((83282094907 : ℝ) / 10000000000) ((5205130933 : ℝ) / 625000000) := by row
lemma row_4153 : Row 4153 ((476700475459 : ℝ) / 200000000000) ((2383502377863 : ℝ) / 1000000000000) ((10600269267 : ℝ) / 5000000000) ((4240107747 : ℝ) / 2000000000) ((41657931213 : ℝ) / 5000000000) ((83315862447 : ℝ) / 10000000000) := by row
lemma row_4157 : Row 4157 ((476748633417 : ℝ) / 200000000000) ((1191871583827 : ℝ) / 500000000000) ((2650211743 : ℝ) / 1250000000) ((4240338829 : ℝ) / 2000000000) ((41662744691 : ℝ) / 5000000000) ((83325489403 : ℝ) / 10000000000) := by row
lemma row_4159 : Row 4159 ((2383983725179 : ℝ) / 1000000000000) ((2383983725749 : ℝ) / 1000000000000) ((21202271183 : ℝ) / 10000000000) ((2650283923 : ℝ) / 1250000000) ((83330299387 : ℝ) / 10000000000) ((5208143713 : ℝ) / 625000000) := by row
lemma row_4177 : Row 4177 ((2384224167593 : ℝ) / 1000000000000) ((596056042041 : ℝ) / 250000000000) ((10603726189 : ℝ) / 5000000000) ((21207452579 : ℝ) / 10000000000) ((41686742817 : ℝ) / 5000000000) ((16674697131 : ℝ) / 2000000000) := by row
lemma row_4201 : Row 4201 ((476892714773 : ℝ) / 200000000000) ((2384463574437 : ℝ) / 1000000000000) ((6788583 : ℝ) / 3200000) ((5303580519 : ℝ) / 2500000000) ((83430778701 : ℝ) / 10000000000) ((41715389361 : ℝ) / 5000000000) := by row
lemma row_4211 : Row 4211 ((2384701612427 : ℝ) / 1000000000000) ((2384701613 : ℝ) / 1000000000) ((4243434241 : ℝ) / 2000000000) ((10608585703 : ℝ) / 5000000000) ((83454554271 : ℝ) / 10000000000) ((20863638573 : ℝ) / 2500000000) := by row
lemma row_4217 : Row 4217 ((2384939085711 : ℝ) / 1000000000000) ((476987817257 : ℝ) / 200000000000) ((21218877169 : ℝ) / 10000000000) ((2121887737 : ℝ) / 1000000000) ((83468792527 : ℝ) / 10000000000) ((20867198137 : ℝ) / 2500000000) := by row
lemma row_4219 : Row 4219 ((477035244223 : ℝ) / 200000000000) ((238517622169 : ℝ) / 100000000000) ((21219445219 : ℝ) / 10000000000) ((1060972271 : ℝ) / 500000000) ((83473534111 : ℝ) / 10000000000) ((20868383533 : ℝ) / 2500000000) := by row
lemma row_4229 : Row 4229 ((1192706622053 : ℝ) / 500000000000) ((1192706622341 : ℝ) / 500000000000) ((5305570239 : ℝ) / 2500000000) ((21222281157 : ℝ) / 10000000000) ((20874302091 : ℝ) / 2500000000) ((16699441677 : ℝ) / 2000000000) := by row
lemma row_4231 : Row 4231 ((1192824853313 : ℝ) / 500000000000) ((2385649707203 : ℝ) / 1000000000000) ((10611423601 : ℝ) / 5000000000) ((21222847403 : ℝ) / 10000000000) ((83501936497 : ℝ) / 10000000000) ((41750968259 : ℝ) / 5000000000) := by row
lemma row_4241 : Row 4241 ((238588605737 : ℝ) / 100000000000) ((596471514487 : ℝ) / 250000000000) ((4245134789 : ℝ) / 2000000000) ((10612837073 : ℝ) / 5000000000) ((20881385921 : ℝ) / 2500000000) ((16705108741 : ℝ) / 2000000000) := by row
lemma row_4243 : Row 4243 ((1193060925407 : ℝ) / 500000000000) ((2386121851393 : ℝ) / 1000000000000) ((10613119199 : ℝ) / 5000000000) ((21226238599 : ℝ) / 10000000000) ((41765129221 : ℝ) / 5000000000) ((83530258463 : ℝ) / 10000000000) := by row
lemma row_4253 : Row 4253 ((1193178766557 : ℝ) / 500000000000) ((1193178766847 : ℝ) / 500000000000) ((10614528101 : ℝ) / 5000000000) ((21229056403 : ℝ) / 10000000000) ((41776899471 : ℝ) / 5000000000) ((83553798963 : ℝ) / 10000000000) := by row
lemma row_4259 : Row 4259 ((1193296330629 : ℝ) / 500000000000) ((2386592661839 : ℝ) / 1000000000000) ((849229733 : ℝ) / 400000000) ((10615371763 : ℝ) / 5000000000) ((83567896689 : ℝ) / 10000000000) ((8356789671 : ℝ) / 1000000000) := by row
lemma row_4261 : Row 4261 ((1193413729079 : ℝ) / 500000000000) ((119341372937 : ℝ) / 50000000000) ((5307826277 : ℝ) / 2500000000) ((21231305309 : ℝ) / 10000000000) ((20893147881 : ℝ) / 2500000000) ((16714518309 : ℝ) / 2000000000) := by row
lemma row_4271 : Row 4271 ((2387062144851 : ℝ) / 1000000000000) ((1193531072717 : ℝ) / 500000000000) ((21234109603 : ℝ) / 10000000000) ((5308527451 : ℝ) / 2500000000) ((41798016349 : ℝ) / 5000000000) ((83596032719 : ℝ) / 10000000000) := by row
lemma row_4273 : Row 4273 ((477459256411 : ℝ) / 200000000000) ((2387296282639 : ℝ) / 1000000000000) ((21234669619 : ℝ) / 10000000000) ((1061733491 : ℝ) / 500000000) ((41800357173 : ℝ) / 5000000000) ((83600714367 : ℝ) / 10000000000) := by row
lemma row_4283 : Row 4283 ((238753030967 : ℝ) / 100000000000) ((477506062051 : ℝ) / 200000000000) ((5309366327 : ℝ) / 2500000000) ((21237465509 : ℝ) / 10000000000) ((41812044883 : ℝ) / 5000000000) ((83624089787 : ℝ) / 10000000000) := by row
lemma row_4289 : Row 4289 ((1193881895437 : ℝ) / 500000000000) ((119388189573 : ℝ) / 50000000000) ((4247827843 : ℝ) / 2000000000) ((2654892427 : ℝ) / 1250000000) ((16727617767 : ℝ) / 2000000000) ((10454761107 : ℝ) / 1250000000) := by row
lemma row_4297 : Row 4297 ((477599389091 : ℝ) / 200000000000) ((1193998473021 : ℝ) / 500000000000) ((10620683509 : ℝ) / 5000000000) ((21241367219 : ℝ) / 10000000000) ((83656723827 : ℝ) / 10000000000) ((10457090481 : ℝ) / 1250000000) := by row
lemma row_4327 : Row 4327 ((2388229665957 : ℝ) / 1000000000000) ((477645933309 : ℝ) / 200000000000) ((4249936023 : ℝ) / 2000000000) ((5312420079 : ℝ) / 2500000000) ((5232893587 : ℝ) / 625000000) ((83726297413 : ℝ) / 10000000000) := by row
lemma row_4337 : Row 4337 ((2388460772959 : ℝ) / 1000000000000) ((597115193387 : ℝ) / 250000000000) ((10626218409 : ℝ) / 5000000000) ((21252437019 : ℝ) / 10000000000) ((20937345357 : ℝ) / 2500000000) ((83749381449 : ℝ) / 10000000000) := by row
lemma row_4339 : Row 4339 ((149293209193 : ℝ) / 62500000000) ((1194345673839 : ℝ) / 500000000000) ((4250597461 : ℝ) / 2000000000) ((10626493753 : ℝ) / 5000000000) ((83753991847 : ℝ) / 10000000000) ((20938497967 : ℝ) / 2500000000) := by row
lemma row_4349 : Row 4349 ((2388921814937 : ℝ) / 1000000000000) ((298615226941 : ℝ) / 125000000000) ((4251147097 : ℝ) / 2000000000) ((10627867843 : ℝ) / 5000000000) ((16755402423 : ℝ) / 2000000000) ((10472126517 : ℝ) / 1250000000) := by row
lemma row_4357 : Row 4357 ((2389151752853 : ℝ) / 1000000000000) ((477830350689 : ℝ) / 200000000000) ((21257928941 : ℝ) / 10000000000) ((10628964571 : ℝ) / 5000000000) ((83795390251 : ℝ) / 10000000000) ((1309302973 : ℝ) / 156250000) := by row
lemma row_4363 : Row 4363 ((1194690634287 : ℝ) / 500000000000) ((2389381269167 : ℝ) / 1000000000000) ((21259571077 : ℝ) / 10000000000) ((10629785639 : ℝ) / 5000000000) ((83809151721 : ℝ) / 10000000000) ((41904575871 : ℝ) / 5000000000) := by row
lemma row_4373 : Row 4373 ((477922093733 : ℝ) / 200000000000) ((2389610469259 : ℝ) / 1000000000000) ((531557559 : ℝ) / 250000000) ((21262302561 : ℝ) / 10000000000) ((1309875711 : ℝ) / 156250000) ((3353281821 : ℝ) / 400000000) := by row
lemma row_4391 : Row 4391 ((2389839144631 : ℝ) / 1000000000000) ((1194919572613 : ℝ) / 500000000000) ((21267201099 : ℝ) / 10000000000) ((212672013 : ℝ) / 100000000) ((16774624539 : ℝ) / 2000000000) ((20968280679 : ℝ) / 2500000000) := by row
lemma row_4397 : Row 4397 ((2390066883187 : ℝ) / 1000000000000) ((2390066883783 : ℝ) / 1000000000000) ((1063441451 : ℝ) / 500000000) ((21268829221 : ℝ) / 10000000000) ((83886777681 : ℝ) / 10000000000) ((41943388851 : ℝ) / 5000000000) := by row
lemma row_4409 : Row 4409 ((1195147155489 : ℝ) / 500000000000) ((95611772463 : ℝ) / 40000000000) ((10636038707 : ℝ) / 5000000000) ((4254415523 : ℝ) / 2000000000) ((83914031843 : ℝ) / 10000000000) ((10489253983 : ℝ) / 1250000000) := by row
lemma row_4421 : Row 4421 ((1195260559889 : ℝ) / 500000000000) ((298815140047 : ℝ) / 125000000000) ((21275315929 : ℝ) / 10000000000) ((2127531613 : ℝ) / 1000000000) ((10492651491 : ℝ) / 1250000000) ((83941211949 : ℝ) / 10000000000) := by row
lemma row_4423 : Row 4423 ((1195373656473 : ℝ) / 500000000000) ((478149462709 : ℝ) / 200000000000) ((851034189 : ℝ) / 400000000) ((10637927463 : ℝ) / 5000000000) ((5246608423 : ℝ) / 625000000) ((83945734789 : ℝ) / 10000000000) := by row
lemma row_4441 : Row 4441 ((1195486701917 : ℝ) / 500000000000) ((1195486702217 : ℝ) / 500000000000) ((10640345827 : ℝ) / 5000000000) ((4256138371 : ℝ) / 2000000000) ((41993174271 : ℝ) / 5000000000) ((83986348563 : ℝ) / 10000000000) := by row
lemma row_4447 : Row 4447 ((298899822293 : ℝ) / 125000000000) ((478239715789 : ℝ) / 200000000000) ((2128229909 : ℝ) / 1000000000) ((21282299291 : ℝ) / 10000000000) ((16799969979 : ℝ) / 2000000000) ((20999962479 : ℝ) / 2500000000) := by row
lemma row_4451 : Row 4451 ((2391423449043 : ℝ) / 1000000000000) ((478284689929 : ℝ) / 200000000000) ((10641684683 : ℝ) / 5000000000) ((21283369567 : ℝ) / 10000000000) ((2100221017 : ℝ) / 250000000) ((84008840701 : ℝ) / 10000000000) := by row
lemma row_4457 : Row 4457 ((298956014707 : ℝ) / 125000000000) ((2391648118259 : ℝ) / 1000000000000) ((5321243191 : ℝ) / 2500000000) ((4256994593 : ℝ) / 2000000000) ((84022311719 : ℝ) / 10000000000) ((4201115587 : ℝ) / 500000000) := by row
lemma row_4463 : Row 4463 ((2391872483821 : ℝ) / 1000000000000) ((95674899377 : ℝ) / 40000000000) ((5321643437 : ℝ) / 2500000000) ((21286573949 : ℝ) / 10000000000) ((21008941159 : ℝ) / 2500000000) ((84035764657 : ℝ) / 10000000000) := by row
lemma row_4481 : Row 4481 ((2392096548351 : ℝ) / 1000000000000) ((598024137239 : ℝ) / 250000000000) ((1330710143 : ℝ) / 625000000) ((21291362489 : ℝ) / 10000000000) ((84076015137 : ℝ) / 10000000000) ((42038007579 : ℝ) / 5000000000) := by row
lemma row_4483 : Row 4483 ((2392319712823 : ℝ) / 1000000000000) ((2392319713429 : ℝ) / 1000000000000) ((21291893019 : ℝ) / 10000000000) ((1064594661 : ℝ) / 500000000) ((84080477431 : ℝ) / 10000000000) ((21020119363 : ℝ) / 2500000000) := by row
lemma row_4493 : Row 4493 ((1196271388867 : ℝ) / 500000000000) ((2392542778341 : ℝ) / 1000000000000) ((21294542707 : ℝ) / 10000000000) ((5323635727 : ℝ) / 2500000000) ((2102568977 : ℝ) / 250000000) ((84102759101 : ℝ) / 10000000000) := by row
lemma row_4507 : Row 4507 ((2392765346173 : ℝ) / 1000000000000) ((2392765346781 : ℝ) / 1000000000000) ((5324560301 : ℝ) / 2500000000) ((4259648281 : ℝ) / 2000000000) ((10516733777 : ℝ) / 1250000000) ((84133870237 : ℝ) / 10000000000) := by row
lemma row_4513 : Row 4513 ((2392987223253 : ℝ) / 1000000000000) ((1196493611931 : ℝ) / 500000000000) ((21299822341 : ℝ) / 10000000000) ((10649911271 : ℝ) / 5000000000) ((21036793497 : ℝ) / 2500000000) ((84147174009 : ℝ) / 10000000000) := by row
lemma row_4517 : Row 4517 ((2393208805349 : ℝ) / 1000000000000) ((2393208805959 : ℝ) / 1000000000000) ((21300875127 : ℝ) / 10000000000) ((332826177 : ℝ) / 156250000) ((42078016673 : ℝ) / 5000000000) ((84156033367 : ℝ) / 10000000000) := by row
lemma row_4519 : Row 4519 ((299178773903 : ℝ) / 125000000000) ((478686038367 : ℝ) / 200000000000) ((2662675141 : ℝ) / 1250000000) ((21301401329 : ℝ) / 10000000000) ((21040115021 : ℝ) / 2500000000) ((16832092021 : ℝ) / 2000000000) := by row
lemma row_4523 : Row 4523 ((2393651479119 : ℝ) / 1000000000000) ((2393651479731 : ℝ) / 1000000000000) ((21302452351 : ℝ) / 10000000000) ((2662806569 : ℝ) / 1250000000) ((21042326921 : ℝ) / 2500000000) ((16833861541 : ℝ) / 2000000000) := by row
lemma row_4547 : Row 4547 ((1196936285657 : ℝ) / 500000000000) ((2393872571927 : ℝ) / 1000000000000) ((21308737921 : ℝ) / 10000000000) ((10654369061 : ℝ) / 5000000000) ((10527778691 : ℝ) / 1250000000) ((84222229549 : ℝ) / 10000000000) := by row
lemma row_4549 : Row 4549 ((2394092496539 : ℝ) / 1000000000000) ((2394092497153 : ℝ) / 1000000000000) ((21309260043 : ℝ) / 10000000000) ((5327315061 : ℝ) / 2500000000) ((16845325413 : ℝ) / 2000000000) ((42113313543 : ℝ) / 5000000000) := by row
lemma row_4561 : Row 4561 ((149644520317 : ℝ) / 62500000000) ((2394312325687 : ℝ) / 1000000000000) ((5328096847 : ℝ) / 2500000000) ((21312387589 : ℝ) / 10000000000) ((84252971757 : ℝ) / 10000000000) ((42126485889 : ℝ) / 5000000000) := by row
lemma row_4567 : Row 4567 ((598632893809 : ℝ) / 250000000000) ((598632893963 : ℝ) / 250000000000) ((2131394761 : ℝ) / 1000000000) ((21313947811 : ℝ) / 10000000000) ((84266118121 : ℝ) / 10000000000) ((42133059071 : ℝ) / 5000000000) := by row
lemma row_4583 : Row 4583 ((478950107471 : ℝ) / 200000000000) ((598687634493 : ℝ) / 250000000000) ((21318097019 : ℝ) / 10000000000) ((1065904861 : ℝ) / 500000000) ((16860218167 : ℝ) / 2000000000) ((10537636357 : ℝ) / 1250000000) := by row
lemma row_4591 : Row 4591 ((1197484367521 : ℝ) / 500000000000) ((119748436783 : ℝ) / 50000000000) ((21320165651 : ℝ) / 10000000000) ((5330041463 : ℝ) / 2500000000) ((10539816429 : ℝ) / 1250000000) ((84318531453 : ℝ) / 10000000000) := by row
lemma row_4597 : Row 4597 ((239518655251 : ℝ) / 100000000000) ((2395186553129 : ℝ) / 1000000000000) ((21321714481 : ℝ) / 10000000000) ((10660857341 : ℝ) / 5000000000) ((21082897987 : ℝ) / 2500000000) ((84331591969 : ℝ) / 10000000000) := by row
lemma row_4603 : Row 4603 ((2395404085683 : ℝ) / 1000000000000) ((2395404086303 : ℝ) / 1000000000000) ((21323261051 : ℝ) / 10000000000) ((5330815313 : ℝ) / 2500000000) ((21086158857 : ℝ) / 2500000000) ((84344635449 : ℝ) / 10000000000) := by row
lemma row_4621 : Row 4621 ((1197810667651 : ℝ) / 500000000000) ((2395621335923 : ℝ) / 1000000000000) ((10663943633 : ℝ) / 5000000000) ((21327887467 : ℝ) / 10000000000) ((42191832049 : ℝ) / 5000000000) ((84383664119 : ℝ) / 10000000000) := by row
lemma row_4637 : Row 4637 ((2395837738677 : ℝ) / 1000000000000) ((2395837739299 : ℝ) / 1000000000000) ((2666497821 : ℝ) / 1250000000) ((21331982769 : ℝ) / 10000000000) ((84418228833 : ℝ) / 10000000000) ((42209114427 : ℝ) / 5000000000) := by row
lemma row_4639 : Row 4639 ((2396053395351 : ℝ) / 1000000000000) ((1198026697987 : ℝ) / 500000000000) ((21332493369 : ℝ) / 10000000000) ((2133249357 : ℝ) / 1000000000) ((84422541037 : ℝ) / 10000000000) ((42211270529 : ℝ) / 5000000000) := by row
lemma row_4643 : Row 4643 ((47925379181 : ℝ) / 20000000000) ((1198134479837 : ℝ) / 500000000000) ((21333514233 : ℝ) / 10000000000) ((10666757217 : ℝ) / 5000000000) ((8443115987 : ℝ) / 1000000000) ((84431159891 : ℝ) / 10000000000) := by row
lemma row_4649 : Row 4649 ((1198242168519 : ℝ) / 500000000000) ((2396484337663 : ℝ) / 1000000000000) ((10667521843 : ℝ) / 5000000000) ((21335043887 : ℝ) / 10000000000) ((42222037103 : ℝ) / 5000000000) ((84444074227 : ℝ) / 10000000000) := by row
lemma row_4651 : Row 4651 ((2396699437059 : ℝ) / 1000000000000) ((479339887537 : ℝ) / 200000000000) ((21335553013 : ℝ) / 10000000000) ((10667776607 : ℝ) / 5000000000) ((42224187641 : ℝ) / 5000000000) ((84448375303 : ℝ) / 10000000000) := by row
lemma row_4657 : Row 4657 ((299614305573 : ℝ) / 125000000000) ((2396914445211 : ℝ) / 1000000000000) ((10668539763 : ℝ) / 5000000000) ((21337079727 : ℝ) / 10000000000) ((84461267419 : ℝ) / 10000000000) ((1055765843 : ℝ) / 125000000) := by row
lemma row_4663 : Row 4663 ((2397129175097 : ℝ) / 1000000000000) ((95885167029 : ℝ) / 40000000000) ((21338603841 : ℝ) / 10000000000) ((10669302021 : ℝ) / 5000000000) ((42237071479 : ℝ) / 5000000000) ((84474142979 : ℝ) / 10000000000) := by row
lemma row_4673 : Row 4673 ((2397343629311 : ℝ) / 1000000000000) ((119867181497 : ℝ) / 50000000000) ((10670569749 : ℝ) / 5000000000) ((21341139699 : ℝ) / 10000000000) ((84495565417 : ℝ) / 10000000000) ((42247782719 : ℝ) / 5000000000) := by row
lemma row_4679 : Row 4679 ((2397557624603 : ℝ) / 1000000000000) ((2397557625233 : ℝ) / 1000000000000) ((21342657981 : ℝ) / 10000000000) ((10671329091 : ℝ) / 5000000000) ((42254198449 : ℝ) / 5000000000) ((84508396919 : ℝ) / 10000000000) := by row
lemma row_4691 : Row 4691 ((2397771345483 : ℝ) / 1000000000000) ((1198885673057 : ℝ) / 500000000000) ((853827537 : ℝ) / 400000000) ((10672844313 : ℝ) / 5000000000) ((84534010573 : ℝ) / 10000000000) ((42267005297 : ℝ) / 5000000000) := by row
lemma row_4703 : Row 4703 ((1198992259823 : ℝ) / 500000000000) ((1198992260139 : ℝ) / 500000000000) ((21348710211 : ℝ) / 10000000000) ((5337177603 : ℝ) / 2500000000) ((84559558809 : ℝ) / 10000000000) ((8455955883 : ℝ) / 1000000000) := by row
lemma row_4721 : Row 4721 ((1199098574941 : ℝ) / 500000000000) ((479639430103 : ℝ) / 200000000000) ((21353226763 : ℝ) / 10000000000) ((5338306741 : ℝ) / 2500000000) ((16919551839 : ℝ) / 2000000000) ((5287359951 : ℝ) / 625000000) := by row
lemma row_4723 : Row 4723 ((2398408969411 : ℝ) / 1000000000000) ((479681794009 : ℝ) / 200000000000) ((21353727413 : ℝ) / 10000000000) ((10676863807 : ℝ) / 5000000000) ((1321906167 : ℝ) / 156250000) ((84601994709 : ℝ) / 10000000000) := by row
lemma row_4729 : Row 4729 ((2398620699243 : ℝ) / 1000000000000) ((1199310349939 : ℝ) / 500000000000) ((10677613971 : ℝ) / 5000000000) ((21355228143 : ℝ) / 10000000000) ((5288418151 : ℝ) / 625000000) ((84614690437 : ℝ) / 10000000000) := by row
lemma row_4733 : Row 4733 ((2398832160439 : ℝ) / 1000000000000) ((95953286443 : ℝ) / 40000000000) ((2669528389 : ℝ) / 1250000000) ((21356227313 : ℝ) / 10000000000) ((84623145289 : ℝ) / 10000000000) ((8462314531 : ℝ) / 1000000000) := by row
lemma row_4751 : Row 4751 ((2399043442923 : ℝ) / 1000000000000) ((59976086089 : ℝ) / 25000000000) ((854428469 : ℝ) / 400000000) ((10680355963 : ℝ) / 5000000000) ((84661104001 : ℝ) / 10000000000) ((42330552011 : ℝ) / 5000000000) := by row
lemma row_4759 : Row 4759 ((1199626962463 : ℝ) / 500000000000) ((599813481391 : ℝ) / 250000000000) ((2670337349 : ℝ) / 1250000000) ((21362698993 : ℝ) / 10000000000) ((84677928401 : ℝ) / 10000000000) ((42338964211 : ℝ) / 5000000000) := by row
lemma row_4783 : Row 4783 ((149966503319 : ℝ) / 62500000000) ((2399464053743 : ℝ) / 1000000000000) ((10684318829 : ℝ) / 5000000000) ((21368637859 : ℝ) / 10000000000) ((42364116213 : ℝ) / 5000000000) ((84728232447 : ℝ) / 10000000000) := by row
lemma row_4787 : Row 4787 ((2399673126907 : ℝ) / 1000000000000) ((2399673127547 : ℝ) / 1000000000000) ((2136962423 : ℝ) / 1000000000) ((21369624431 : ℝ) / 10000000000) ((84736591883 : ℝ) / 10000000000) ((2648018497 : ℝ) / 312500000) := by row
lemma row_4789 : Row 4789 ((299985253251 : ℝ) / 125000000000) ((2399882026649 : ℝ) / 1000000000000) ((2137011717 : ℝ) / 1000000000) ((21370117371 : ℝ) / 10000000000) ((84740768993 : ℝ) / 10000000000) ((42370384507 : ℝ) / 5000000000) := by row
lemma row_4793 : Row 4793 ((600022709467 : ℝ) / 250000000000) ((240009083851 : ℝ) / 100000000000) ((534277559 : ℝ) / 250000000) ((21371102561 : ℝ) / 10000000000) ((84749117981 : ℝ) / 10000000000) ((42374559001 : ℝ) / 5000000000) := by row
lemma row_4799 : Row 4799 ((300037434433 : ℝ) / 125000000000) ((2400299476107 : ℝ) / 1000000000000) ((21372578423 : ℝ) / 10000000000) ((333946541 : ℝ) / 156250000) ((10595203551 : ℝ) / 1250000000) ((84761628429 : ℝ) / 10000000000) := by row
lemma row_4801 : Row 4801 ((2400507852209 : ℝ) / 1000000000000) ((2400507852853 : ℝ) / 1000000000000) ((4274613997 : ℝ) / 2000000000) ((10686535093 : ℝ) / 5000000000) ((3390631803 : ℝ) / 400000000) ((10595724387 : ℝ) / 1250000000) := by row
lemma row_4813 : Row 4813 ((600179035537 : ℝ) / 250000000000) ((2400716142793 : ℝ) / 1000000000000) ((21376014561 : ℝ) / 10000000000) ((10688007381 : ℝ) / 5000000000) ((84790758683 : ℝ) / 10000000000) ((5299422419 : ℝ) / 625000000) := by row
lemma row_4817 : Row 4817 ((2400923912769 : ℝ) / 1000000000000) ((480184782683 : ℝ) / 200000000000) ((21376994263 : ℝ) / 10000000000) ((668031077 : ℝ) / 312500000) ((10599883257 : ℝ) / 1250000000) ((84799066077 : ℝ) / 10000000000) := by row
lemma row_4831 : Row 4831 ((2401131510859 : ℝ) / 1000000000000) ((1200565755753 : ℝ) / 500000000000) ((21380416071 : ℝ) / 10000000000) ((1336276017 : ℝ) / 625000000) ((16965617527 : ℝ) / 2000000000) ((10603510957 : ℝ) / 1250000000) := by row
lemma row_4861 : Row 4861 ((120066925367 : ℝ) / 50000000000) ((600334626997 : ℝ) / 250000000000) ((21387711337 : ℝ) / 10000000000) ((10693855769 : ℝ) / 5000000000) ((265281233 : ℝ) / 31250000) ((84889994581 : ℝ) / 10000000000) := by row
lemma row_4871 : Row 4871 ((2401544226327 : ℝ) / 1000000000000) ((75048257093 : ℝ) / 31250000000) ((4278026383 : ℝ) / 2000000000) ((5347533029 : ℝ) / 2500000000) ((5306909083 : ℝ) / 625000000) ((84910545349 : ℝ) / 10000000000) := by row
lemma row_4877 : Row 4877 ((120087476149 : ℝ) / 50000000000) ((240174952363 : ℝ) / 100000000000) ((21391581597 : ℝ) / 10000000000) ((10695790899 : ℝ) / 5000000000) ((84922855547 : ℝ) / 10000000000) ((5307678473 : ℝ) / 625000000) := by row
lemma row_4889 : Row 4889 ((300244320883 : ℝ) / 125000000000) ((480390913543 : ℝ) / 200000000000) ((21394474989 : ℝ) / 10000000000) ((2139447519 : ℝ) / 1000000000) ((16989486123 : ℝ) / 2000000000) ((21236857659 : ℝ) / 2500000000) := by row
lemma row_4903 : Row 4903 ((2402159107869 : ℝ) / 1000000000000) ((2402159108521 : ℝ) / 1000000000000) ((21397840597 : ℝ) / 10000000000) ((10698920399 : ℝ) / 5000000000) ((42488012703 : ℝ) / 5000000000) ((84976025427 : ℝ) / 10000000000) := by row
lemma row_4909 : Row 4909 ((240236306463 : ℝ) / 100000000000) ((2402363065283 : ℝ) / 1000000000000) ((10699639857 : ℝ) / 5000000000) ((4279855983 : ℝ) / 2000000000) ((8498825533 : ℝ) / 1000000000) ((84988255351 : ℝ) / 10000000000) := by row
lemma row_4919 : Row 4919 ((1201283386053 : ℝ) / 500000000000) ((60064169319 : ℝ) / 25000000000) ((21401673879 : ℝ) / 10000000000) ((133760463 : ℝ) / 62500000) ((85008605357 : ℝ) / 10000000000) ((42504302689 : ℝ) / 5000000000) := by row
lemma row_4931 : Row 4931 ((1201385032729 : ℝ) / 500000000000) ((2402770066113 : ℝ) / 1000000000000) ((21404539707 : ℝ) / 10000000000) ((5351134977 : ℝ) / 2500000000) ((21258242713 : ℝ) / 2500000000) ((85032970873 : ℝ) / 10000000000) := by row
lemma row_4933 : Row 4933 ((1201486432039 : ℝ) / 500000000000) ((1201486432367 : ℝ) / 500000000000) ((21405016587 : ℝ) / 10000000000) ((5351254197 : ℝ) / 2500000000) ((42518513001 : ℝ) / 5000000000) ((85037026023 : ℝ) / 10000000000) := by row
lemma row_4937 : Row 4937 ((2403175580477 : ℝ) / 1000000000000) ((1201587790567 : ℝ) / 500000000000) ((214059697 : ℝ) / 100000000) ((21405969901 : ℝ) / 10000000000) ((21261282843 : ℝ) / 2500000000) ((85045131393 : ℝ) / 10000000000) := by row
lemma row_4943 : Row 4943 ((1201689066317 : ℝ) / 500000000000) ((600844533323 : ℝ) / 250000000000) ((21407397751 : ℝ) / 10000000000) ((334490593 : ℝ) / 156250000) ((85057277123 : ℝ) / 10000000000) ((10632159643 : ℝ) / 1250000000) := by row
lemma row_4951 : Row 4951 ((96143217557 : ℝ) / 40000000000) ((75111888737 : ℝ) / 31250000000) ((2140929881 : ℝ) / 1000000000) ((21409299011 : ℝ) / 10000000000) ((85073448543 : ℝ) / 10000000000) ((21268362141 : ℝ) / 2500000000) := by row
lemma row_4957 : Row 4957 ((2403782418323 : ℝ) / 1000000000000) ((2403782418983 : ℝ) / 1000000000000) ((1338170147 : ℝ) / 625000000) ((21410722553 : ℝ) / 10000000000) ((8508555997 : ℝ) / 1000000000) ((85085559991 : ℝ) / 10000000000) := by row
lemma row_4967 : Row 4967 ((2403984153243 : ℝ) / 1000000000000) ((150249009619 : ℝ) / 62500000000) ((2676636331 : ℝ) / 1250000000) ((21413090849 : ℝ) / 10000000000) ((85105713141 : ℝ) / 10000000000) ((42552856581 : ℝ) / 5000000000) := by row
lemma row_4969 : Row 4969 ((601046370503 : ℝ) / 250000000000) ((1202092741337 : ℝ) / 500000000000) ((5353390917 : ℝ) / 2500000000) ((21413563869 : ℝ) / 10000000000) ((42554869453 : ℝ) / 5000000000) ((85109738927 : ℝ) / 10000000000) := by row
lemma row_4973 : Row 4973 ((2404386729747 : ℝ) / 1000000000000) ((240438673041 : ℝ) / 100000000000) ((2141450907 : ℝ) / 1000000000) ((21414509271 : ℝ) / 10000000000) ((85117785577 : ℝ) / 10000000000) ((42558892799 : ℝ) / 5000000000) := by row
lemma row_4987 : Row 4987 ((240458781561 : ℝ) / 100000000000) ((1202293908137 : ℝ) / 500000000000) ((21417811297 : ℝ) / 10000000000) ((10708905749 : ℝ) / 5000000000) ((17029179609 : ℝ) / 2000000000) ((42572949033 : ℝ) / 5000000000) := by row
lemma row_4993 : Row 4993 ((480957667393 : ℝ) / 200000000000) ((240478833763 : ℝ) / 100000000000) ((2677402921 : ℝ) / 1250000000) ((21419223569 : ℝ) / 10000000000) ((17031584419 : ℝ) / 2000000000) ((21289480529 : ℝ) / 2500000000) := by row
lemma row_4999 : Row 4999 ((2404988617357 : ℝ) / 1000000000000) ((2404988618023 : ℝ) / 1000000000000) ((21420633543 : ℝ) / 10000000000) ((1338789609 : ℝ) / 625000000) ((10646241463 : ℝ) / 1250000000) ((3406797269 : ℝ) / 400000000) := by row
lemma row_5003 : Row 5003 ((481037731473 : ℝ) / 200000000000) ((150324291127 : ℝ) / 62500000000) ((2142157261 : ℝ) / 1000000000) ((21421572811 : ℝ) / 10000000000) ((10647241263 : ℝ) / 1250000000) ((681423441 : ℝ) / 80000000) := by row
lemma row_5009 : Row 5009 ((601347134359 : ℝ) / 250000000000) ((300673567263 : ℝ) / 125000000000) ((21422979639 : ℝ) / 10000000000) ((16736703 : ℝ) / 7812500) ((85189915723 : ℝ) / 10000000000) ((2662184867 : ℝ) / 312500000) := by row
lemma row_5011 : Row 5011 ((1202794089041 : ℝ) / 500000000000) ((2405588178751 : ℝ) / 1000000000000) ((21423448229 : ℝ) / 10000000000) ((2142344843 : ℝ) / 1000000000) ((85193907739 : ℝ) / 10000000000) ((1064923847 : ℝ) / 125000000) := by row
lemma row_5021 : Row 5021 ((2405787739047 : ℝ) / 1000000000000) ((2405787739717 : ℝ) / 1000000000000) ((10712894027 : ℝ) / 5000000000) ((4285157651 : ℝ) / 2000000000) ((1704276879 : ℝ) / 200000000) ((85213843971 : ℝ) / 10000000000) := by row
lemma row_5023 : Row 5023 ((15037418141 : ℝ) / 6250000000) ((2405986903231 : ℝ) / 1000000000000) ((10713127697 : ℝ) / 5000000000) ((4285251119 : ℝ) / 2000000000) ((85217826427 : ℝ) / 10000000000) ((5326114153 : ℝ) / 625000000) := by row
lemma row_5039 : Row 5039 ((601546496693 : ℝ) / 250000000000) ((601546496861 : ℝ) / 250000000000) ((10714993323 : ℝ) / 5000000000) ((21429986847 : ℝ) / 10000000000) ((21312407319 : ℝ) / 2500000000) ((85249629297 : ℝ) / 10000000000) := by row
lemma row_5051 : Row 5051 ((481276887769 : ℝ) / 200000000000) ((1203192219759 : ℝ) / 500000000000) ((2679097051 : ℝ) / 1250000000) ((21432776609 : ℝ) / 10000000000) ((42636707607 : ℝ) / 5000000000) ((17054683047 : ℝ) / 2000000000) := by row
lemma row_5059 : Row 5059 ((1203291209721 : ℝ) / 500000000000) ((601645605029 : ℝ) / 250000000000) ((21434632139 : ℝ) / 10000000000) ((1071731617 : ℝ) / 500000000) ((21322310283 : ℝ) / 2500000000) ((85289241153 : ℝ) / 10000000000) := by row
lemma row_5077 : Row 5077 ((481356017393 : ℝ) / 200000000000) ((60169502191 : ℝ) / 25000000000) ((21438795573 : ℝ) / 10000000000) ((10719397887 : ℝ) / 5000000000) ((85324758139 : ℝ) / 10000000000) ((1066559477 : ℝ) / 125000000) := by row
lemma row_5081 : Row 5081 ((2406977053677 : ℝ) / 1000000000000) ((2406977054353 : ℝ) / 1000000000000) ((21439718541 : ℝ) / 10000000000) ((10719859371 : ℝ) / 5000000000) ((17066526741 : ℝ) / 2000000000) ((42666316863 : ℝ) / 5000000000) := by row
lemma row_5087 : Row 5087 ((150448366583 : ℝ) / 62500000000) ((481434773201 : ℝ) / 200000000000) ((670034421 : ℝ) / 312500000) ((21441101673 : ℝ) / 10000000000) ((42672217719 : ℝ) / 5000000000) ((85344435459 : ℝ) / 10000000000) := by row
lemma row_5099 : Row 5099 ((601842611211 : ℝ) / 250000000000) ((1203685222761 : ℝ) / 500000000000) ((5360965469 : ℝ) / 2500000000) ((21443862077 : ℝ) / 10000000000) ((213419993 : ℝ) / 25000000) ((85367997221 : ℝ) / 10000000000) := by row
lemma row_5101 : Row 5101 ((2407566561729 : ℝ) / 1000000000000) ((300945820301 : ℝ) / 125000000000) ((10722160619 : ℝ) / 5000000000) ((21444321439 : ℝ) / 10000000000) ((85371918769 : ℝ) / 10000000000) ((8537191879 : ℝ) / 1000000000) := by row
lemma row_5107 : Row 5107 ((2407762601721 : ℝ) / 1000000000000) ((2407762602401 : ℝ) / 1000000000000) ((5361424529 : ℝ) / 2500000000) ((21445698317 : ℝ) / 10000000000) ((5336479641 : ℝ) / 625000000) ((85383674277 : ℝ) / 10000000000) := by row
lemma row_5113 : Row 5113 ((2407958411393 : ℝ) / 1000000000000) ((1203979206037 : ℝ) / 500000000000) ((21447073189 : ℝ) / 10000000000) ((2144707339 : ℝ) / 1000000000) ((4269770797 : ℝ) / 500000000) ((85395415961 : ℝ) / 10000000000) := by row
lemma row_5119 : Row 5119 ((2408153991287 : ℝ) / 1000000000000) ((2408153991969 : ℝ) / 1000000000000) ((21448446461 : ℝ) / 10000000000) ((10724223331 : ℝ) / 5000000000) ((42703571927 : ℝ) / 5000000000) ((683257151 : ℝ) / 80000000) := by row
lemma row_5147 : Row 5147 ((2408349341941 : ℝ) / 1000000000000) ((75260916957 : ℝ) / 31250000000) ((10727415687 : ℝ) / 5000000000) ((858193263 : ℝ) / 400000000) ((42730846493 : ℝ) / 5000000000) ((85461693007 : ℝ) / 10000000000) := by row
lemma row_5153 : Row 5153 ((19268349039 : ℝ) / 8000000000) ((2408543630559 : ℝ) / 1000000000000) ((10728097261 : ℝ) / 5000000000) ((21456194723 : ℝ) / 10000000000) ((85473343473 : ℝ) / 10000000000) ((42736671747 : ℝ) / 5000000000) := by row
lemma row_5167 : Row 5167 ((1204368845793 : ℝ) / 500000000000) ((2408737692271 : ℝ) / 1000000000000) ((21459368317 : ℝ) / 10000000000) ((10729684259 : ℝ) / 5000000000) ((10687559409 : ℝ) / 1250000000) ((85500475293 : ℝ) / 10000000000) := by row
lemma row_5171 : Row 5171 ((1204465613743 : ℝ) / 500000000000) ((602232807043 : ℝ) / 250000000000) ((2682534169 : ℝ) / 1250000000) ((21460273553 : ℝ) / 10000000000) ((85508213713 : ℝ) / 10000000000) ((42754106867 : ℝ) / 5000000000) := by row
lemma row_5179 : Row 5179 ((1204562306839 : ℝ) / 500000000000) ((481824922873 : ℝ) / 200000000000) ((10731040539 : ℝ) / 5000000000) ((21462081279 : ℝ) / 10000000000) ((42761836327 : ℝ) / 5000000000) ((3420946907 : ℝ) / 400000000) := by row
lemma row_5189 : Row 5189 ((1204658850573 : ℝ) / 500000000000) ((1204658850917 : ℝ) / 500000000000) ((4292867271 : ℝ) / 2000000000) ((5366084139 : ℝ) / 2500000000) ((85542962783 : ℝ) / 10000000000) ((21385740701 : ℝ) / 2500000000) := by row
lemma row_5197 : Row 5197 ((481902083301 : ℝ) / 200000000000) ((1204755208597 : ℝ) / 500000000000) ((5366534271 : ℝ) / 2500000000) ((4293227457 : ℝ) / 2000000000) ((4277918407 : ℝ) / 500000000) ((85558368161 : ℝ) / 10000000000) := by row
lemma row_5209 : Row 5209 ((301212854401 : ℝ) / 125000000000) ((1204851417949 : ℝ) / 500000000000) ((21468832381 : ℝ) / 10000000000) ((10734416291 : ℝ) / 5000000000) ((85581431767 : ℝ) / 10000000000) ((21395357947 : ℝ) / 2500000000) := by row
lemma row_5227 : Row 5227 ((481978962127 : ℝ) / 200000000000) ((1204947405663 : ℝ) / 500000000000) ((21472862351 : ℝ) / 10000000000) ((2684107819 : ℝ) / 1250000000) ((85615927777 : ℝ) / 10000000000) ((42807963899 : ℝ) / 5000000000) := by row
lemma row_5231 : Row 5231 ((602521531241 : ℝ) / 250000000000) ((301260765707 : ℝ) / 125000000000) ((4294751159 : ℝ) / 2000000000) ((5368438999 : ℝ) / 2500000000) ((85623577423 : ℝ) / 10000000000) ((21405894361 : ℝ) / 2500000000) := by row
lemma row_5233 : Row 5233 ((2410277293 : ℝ) / 1000000000) ((2410277293693 : ℝ) / 1000000000000) ((21474202231 : ℝ) / 10000000000) ((335534413 : ℝ) / 156250000) ((85627400053 : ℝ) / 10000000000) ((42813700037 : ℝ) / 5000000000) := by row
lemma row_5237 : Row 5237 ((1205234193987 : ℝ) / 500000000000) ((602617097167 : ℝ) / 250000000000) ((21475094531 : ℝ) / 10000000000) ((5368773683 : ℝ) / 2500000000) ((21408760233 : ℝ) / 2500000000) ((85635040953 : ℝ) / 10000000000) := by row
lemma row_5261 : Row 5261 ((241065933699 : ℝ) / 100000000000) ((482131867537 : ℝ) / 200000000000) ((10740216201 : ℝ) / 5000000000) ((21480432603 : ℝ) / 10000000000) ((85680764007 : ℝ) / 10000000000) ((21420191007 : ℝ) / 2500000000) := by row
lemma row_5273 : Row 5273 ((2410849414921 : ℝ) / 1000000000000) ((2410849415617 : ℝ) / 1000000000000) ((21483091149 : ℝ) / 10000000000) ((429661827 : ℝ) / 200000000) ((17140709477 : ℝ) / 2000000000) ((42851773703 : ℝ) / 5000000000) := by row
lemma row_5279 : Row 5279 ((602759765071 : ℝ) / 250000000000) ((2411039060981 : ℝ) / 1000000000000) ((2148441799 : ℝ) / 1000000000) ((21484418191 : ℝ) / 10000000000) ((42857459819 : ℝ) / 5000000000) ((85714919659 : ℝ) / 10000000000) := by row
lemma row_5281 : Row 5281 ((24112284901 : ℝ) / 10000000000) ((1205614245399 : ℝ) / 500000000000) ((2685607487 : ℝ) / 1250000000) ((21484860097 : ℝ) / 10000000000) ((85718707517 : ℝ) / 10000000000) ((42859353769 : ℝ) / 5000000000) := by row
lemma row_5297 : Row 5297 ((150713615511 : ℝ) / 62500000000) ((19291342791 : ℝ) / 8000000000) ((1343024277 : ℝ) / 625000000) ((21488388633 : ℝ) / 10000000000) ((17149791801 : ℝ) / 2000000000) ((42874479513 : ℝ) / 5000000000) := by row
lemma row_5303 : Row 5303 ((2411606634281 : ℝ) / 1000000000000) ((2411606634981 : ℝ) / 1000000000000) ((4297941713 : ℝ) / 2000000000) ((10744854383 : ℝ) / 5000000000) ((85760279761 : ℝ) / 10000000000) ((42880139891 : ℝ) / 5000000000) := by row
lemma row_5309 : Row 5309 ((2411795206787 : ℝ) / 1000000000000) ((37684300117 : ℝ) / 15625000000) ((2686378379 : ℝ) / 1250000000) ((21491027233 : ℝ) / 10000000000) ((17154317543 : ℝ) / 2000000000) ((10721448467 : ℝ) / 1250000000) := by row
lemma row_5323 : Row 5323 ((75374486443 : ℝ) / 31250000000) ((1205991783439 : ℝ) / 500000000000) ((5373524249 : ℝ) / 2500000000) ((21494097197 : ℝ) / 10000000000) ((85797923321 : ℝ) / 10000000000) ((42898961671 : ℝ) / 5000000000) := by row
lemma row_5333 : Row 5333 ((1206085715081 : ℝ) / 500000000000) ((482434286173 : ℝ) / 200000000000) ((2687035539 : ℝ) / 1250000000) ((21496284513 : ℝ) / 10000000000) ((670442907 : ℝ) / 78125000) ((85816692117 : ℝ) / 10000000000) := by row
lemma row_5347 : Row 5347 ((2412358941881 : ℝ) / 1000000000000) ((482471788517 : ℝ) / 200000000000) ((10749669437 : ℝ) / 5000000000) ((859973563 : ℝ) / 400000000) ((85842909339 : ℝ) / 10000000000) ((1073036367 : ℝ) / 125000000) := by row
lemma row_5351 : Row 5351 ((30156824533 : ℝ) / 12500000000) ((482509192669 : ℝ) / 200000000000) ((10750104983 : ℝ) / 5000000000) ((21500210167 : ℝ) / 10000000000) ((85850387373 : ℝ) / 10000000000) ((42925193697 : ℝ) / 5000000000) := by row
lemma row_5381 : Row 5381 ((603183210899 : ℝ) / 250000000000) ((1206366422151 : ℝ) / 500000000000) ((21506720073 : ℝ) / 10000000000) ((10753360137 : ℝ) / 5000000000) ((21476573771 : ℝ) / 2500000000) ((17181259021 : ℝ) / 2000000000) := by row
lemma row_5387 : Row 5387 ((2412918682659 : ℝ) / 1000000000000) ((1206459341683 : ℝ) / 500000000000) ((21508017231 : ℝ) / 10000000000) ((2688502179 : ℝ) / 1250000000) ((5369839951 : ℝ) / 625000000) ((85917439237 : ℝ) / 10000000000) := by row
lemma row_5393 : Row 5393 ((150819019671 : ℝ) / 62500000000) ((603276078861 : ℝ) / 250000000000) ((10754656389 : ℝ) / 5000000000) ((21509312979 : ℝ) / 10000000000) ((85928570943 : ℝ) / 10000000000) ((21482142741 : ℝ) / 2500000000) := by row
lemma row_5399 : Row 5399 ((2413289740287 : ℝ) / 1000000000000) ((603322435249 : ℝ) / 250000000000) ((5377651679 : ℝ) / 2500000000) ((21510606917 : ℝ) / 10000000000) ((21484922573 : ℝ) / 2500000000) ((85939690313 : ℝ) / 10000000000) := by row
lemma row_5407 : Row 5407 ((603368739943 : ℝ) / 250000000000) ((1206737480241 : ℝ) / 500000000000) ((21512329473 : ℝ) / 10000000000) ((10756164837 : ℝ) / 5000000000) ((85954496883 : ℝ) / 10000000000) ((10744312113 : ℝ) / 1250000000) := by row
lemma row_5413 : Row 5413 ((2413659905213 : ℝ) / 1000000000000) ((603414976481 : ℝ) / 250000000000) ((10756809837 : ℝ) / 5000000000) ((172108959 : ℝ) / 80000000) ((85965587457 : ℝ) / 10000000000) ((42982793739 : ℝ) / 5000000000) := by row
lemma row_5417 : Row 5417 ((603461161413 : ℝ) / 250000000000) ((603461161591 : ℝ) / 250000000000) ((10757239461 : ℝ) / 5000000000) ((21514479123 : ℝ) / 10000000000) ((42986487173 : ℝ) / 5000000000) ((85972974367 : ℝ) / 10000000000) := by row
lemma row_5419 : Row 5419 ((603507312419 : ℝ) / 250000000000) ((2414029250389 : ℝ) / 1000000000000) ((537872707 : ℝ) / 250000000) ((21514908481 : ℝ) / 10000000000) ((17195333149 : ℝ) / 2000000000) ((42988332883 : ℝ) / 5000000000) := by row
lemma row_5431 : Row 5431 ((75444180799 : ℝ) / 31250000000) ((1207106893141 : ℝ) / 500000000000) ((268968509 : ℝ) / 125000000) ((21517480921 : ℝ) / 10000000000) ((8599878557 : ℝ) / 1000000000) ((85998785591 : ℝ) / 10000000000) := by row
lemma row_5437 : Row 5437 ((2414397913721 : ℝ) / 1000000000000) ((603599478609 : ℝ) / 250000000000) ((21518764561 : ℝ) / 10000000000) ((10759382381 : ℝ) / 5000000000) ((86009827161 : ℝ) / 10000000000) ((43004913591 : ℝ) / 5000000000) := by row
lemma row_5441 : Row 5441 ((2414581838679 : ℝ) / 1000000000000) ((482916367879 : ℝ) / 200000000000) ((21519619577 : ℝ) / 10000000000) ((10759809889 : ℝ) / 5000000000) ((43008590727 : ℝ) / 5000000000) ((3440687259 : ℝ) / 400000000) := by row
lemma row_5443 : Row 5443 ((2414765628423 : ℝ) / 1000000000000) ((120738281457 : ℝ) / 50000000000) ((10760023411 : ℝ) / 5000000000) ((21520047023 : ℝ) / 10000000000) ((43010428287 : ℝ) / 5000000000) ((17204171319 : ℝ) / 2000000000) := by row
lemma row_5449 : Row 5449 ((482989870127 : ℝ) / 200000000000) ((2414949351353 : ℝ) / 1000000000000) ((21521327507 : ℝ) / 10000000000) ((5380331927 : ℝ) / 2500000000) ((17206374767 : ℝ) / 2000000000) ((1344248029 : ℝ) / 156250000) := by row
lemma row_5471 : Row 5471 ((1207566435273 : ℝ) / 500000000000) ((483026574253 : ℝ) / 200000000000) ((10763004959 : ℝ) / 5000000000) ((21526010119 : ℝ) / 10000000000) ((8607216693 : ℝ) / 1000000000) ((86072166951 : ℝ) / 10000000000) := by row
lemma row_5477 : Row 5477 ((2415315652487 : ℝ) / 1000000000000) ((2415315653207 : ℝ) / 1000000000000) ((5381820823 : ℝ) / 2500000000) ((21527283493 : ℝ) / 10000000000) ((86083127837 : ℝ) / 10000000000) ((43041563929 : ℝ) / 5000000000) := by row
lemma row_5479 : Row 5479 ((150968639637 : ℝ) / 62500000000) ((2415498234913 : ℝ) / 1000000000000) ((5381926851 : ℝ) / 2500000000) ((4305541521 : ℝ) / 2000000000) ((17217355761 : ℝ) / 2000000000) ((43043389413 : ℝ) / 5000000000) := by row
lemma row_5483 : Row 5483 ((2415680749249 : ℝ) / 1000000000000) ((2415680749971 : ℝ) / 1000000000000) ((21528555111 : ℝ) / 10000000000) ((1345534707 : ℝ) / 625000000) ((10761759593 : ℝ) / 1250000000) ((17218815353 : ℝ) / 2000000000) := by row
lemma row_5501 : Row 5501 ((603965782789 : ℝ) / 250000000000) ((2415863131879 : ℝ) / 1000000000000) ((4306472253 : ℝ) / 2000000000) ((10766180733 : ℝ) / 5000000000) ((43063425859 : ℝ) / 5000000000) ((86126851739 : ℝ) / 10000000000) := by row
lemma row_5503 : Row 5503 ((483208983257 : ℝ) / 200000000000) ((2416044917009 : ℝ) / 1000000000000) ((21532783313 : ℝ) / 10000000000) ((10766391757 : ℝ) / 5000000000) ((2153262169 : ℝ) / 250000000) ((86130486781 : ℝ) / 10000000000) := by row
lemma row_5507 : Row 5507 ((2416226635347 : ℝ) / 1000000000000) ((302028329509 : ℝ) / 125000000000) ((1345851681 : ℝ) / 625000000) ((21533627097 : ℝ) / 10000000000) ((43068876441 : ℝ) / 5000000000) ((86137752903 : ℝ) / 10000000000) := by row
lemma row_5519 : Row 5519 ((1208204111209 : ℝ) / 500000000000) ((302051027893 : ℝ) / 125000000000) ((4307230709 : ℝ) / 2000000000) ((10768076873 : ℝ) / 5000000000) ((10769939953 : ℝ) / 1250000000) ((17231903929 : ℝ) / 2000000000) := by row
lemma row_5521 : Row 5521 ((1208294707331 : ℝ) / 500000000000) ((2416589415389 : ℝ) / 1000000000000) ((21536574057 : ℝ) / 10000000000) ((10768287129 : ℝ) / 5000000000) ((21540785703 : ℝ) / 2500000000) ((86163142833 : ℝ) / 10000000000) := by row
lemma row_5527 : Row 5527 ((2416770541269 : ℝ) / 1000000000000) ((2416770541997 : ℝ) / 1000000000000) ((10768917287 : ℝ) / 5000000000) ((861513391 : ℝ) / 400000000) ((21543501127 : ℝ) / 2500000000) ((86174004529 : ℝ) / 10000000000) := by row
lemma row_5531 : Row 5531 ((2416951471249 : ℝ) / 1000000000000) ((1208475735989 : ℝ) / 500000000000) ((21538674071 : ℝ) / 10000000000) ((673083571 : ℝ) / 312500000) ((86181239089 : ℝ) / 10000000000) ((8618123911 : ℝ) / 1000000000) := by row
lemma row_5557 : Row 5557 ((2417132270381 : ℝ) / 1000000000000) ((2417132271111 : ℝ) / 1000000000000) ((673253573 : ℝ) / 312500000) ((21544114537 : ℝ) / 10000000000) ((43114068361 : ℝ) / 5000000000) ((86228136743 : ℝ) / 10000000000) := by row
lemma row_5563 : Row 5563 ((2417312223593 : ℝ) / 1000000000000) ((604328056081 : ℝ) / 250000000000) ((5386341437 : ℝ) / 2500000000) ((21545365949 : ℝ) / 10000000000) ((8623892809 : ℝ) / 1000000000) ((86238928111 : ℝ) / 10000000000) := by row
lemma row_5569 : Row 5569 ((483498396543 : ℝ) / 200000000000) ((2417491983447 : ℝ) / 1000000000000) ((4309323131 : ℝ) / 2000000000) ((1346663491 : ℝ) / 625000000) ((3449988313 : ℝ) / 400000000) ((43124853923 : ℝ) / 5000000000) := by row
lemma row_5573 : Row 5573 ((1208835774083 : ℝ) / 500000000000) ((2417671548899 : ℝ) / 1000000000000) ((21547448091 : ℝ) / 10000000000) ((5386862073 : ℝ) / 2500000000) ((17251377573 : ℝ) / 2000000000) ((43128443943 : ℝ) / 5000000000) := by row
lemma row_5581 : Row 5581 ((483570196947 : ℝ) / 200000000000) ((2417850985469 : ℝ) / 1000000000000) ((10774555483 : ℝ) / 5000000000) ((21549111167 : ℝ) / 10000000000) ((86271232497 : ℝ) / 10000000000) ((43135616259 : ℝ) / 5000000000) := by row
lemma row_5591 : Row 5591 ((2418030164093 : ℝ) / 1000000000000) ((604507541207 : ℝ) / 250000000000) ((21551185823 : ℝ) / 10000000000) ((2693898253 : ℝ) / 1250000000) ((53930709 : ℝ) / 6250000) ((86289134421 : ℝ) / 10000000000) := by row
lemma row_5623 : Row 5623 ((2418209022973 : ℝ) / 1000000000000) ((2418209023709 : ℝ) / 1000000000000) ((21557797641 : ℝ) / 10000000000) ((10778898921 : ℝ) / 5000000000) ((10793275759 : ℝ) / 1250000000) ((86346206093 : ℝ) / 10000000000) := by row
lemma row_5639 : Row 5639 ((2418386863983 : ℝ) / 1000000000000) ((30229835809 : ℝ) / 12500000000) ((1347567989 : ℝ) / 625000000) ((862443521 : ℝ) / 400000000) ((21593655057 : ℝ) / 2500000000) ((86374620249 : ℝ) / 10000000000) := by row
lemma row_5641 : Row 5641 ((241856420039 : ℝ) / 100000000000) ((302320525141 : ℝ) / 125000000000) ((5390374591 : ℝ) / 2500000000) ((4312299713 : ℝ) / 2000000000) ((86378166327 : ℝ) / 10000000000) ((21594541587 : ℝ) / 2500000000) := by row
lemma row_5647 : Row 5647 ((2418741473923 : ℝ) / 1000000000000) ((1209370737331 : ℝ) / 500000000000) ((21562729011 : ℝ) / 10000000000) ((5390682303 : ℝ) / 2500000000) ((43194398543 : ℝ) / 5000000000) ((86388797107 : ℝ) / 10000000000) := by row
lemma row_5651 : Row 5651 ((24189185591 : ℝ) / 10000000000) ((15118240999 : ℝ) / 6250000000) ((21563548633 : ℝ) / 10000000000) ((10781774417 : ℝ) / 5000000000) ((43197938993 : ℝ) / 5000000000) ((86395878007 : ℝ) / 10000000000) := by row
lemma row_5653 : Row 5653 ((241909551893 : ℝ) / 100000000000) ((2419095519671 : ℝ) / 1000000000000) ((107819791 : ℝ) / 50000000) ((21563958401 : ℝ) / 10000000000) ((21599854139 : ℝ) / 2500000000) ((86399416577 : ℝ) / 10000000000) := by row
lemma row_5657 : Row 5657 ((302409052019 : ℝ) / 125000000000) ((1209636208447 : ℝ) / 500000000000) ((21564776851 : ℝ) / 10000000000) ((5391194263 : ℝ) / 2500000000) ((86406489943 : ℝ) / 10000000000) ((21601622491 : ℝ) / 2500000000) := by row
lemma row_5659 : Row 5659 ((604862297073 : ℝ) / 250000000000) ((483889837807 : ℝ) / 200000000000) ((4313037187 : ℝ) / 2000000000) ((2695648267 : ℝ) / 1250000000) ((86410024761 : ℝ) / 10000000000) ((43205012391 : ℝ) / 5000000000) := by row
lemma row_5669 : Row 5669 ((1209812948979 : ℝ) / 500000000000) ((1209812949351 : ℝ) / 500000000000) ((4313445787 : ℝ) / 2000000000) ((1347951821 : ℝ) / 625000000) ((86427680133 : ℝ) / 10000000000) ((43213840077 : ℝ) / 5000000000) := by row
lemma row_5683 : Row 5683 ((2419802295911 : ℝ) / 1000000000000) ((151237643541 : ℝ) / 62500000000) ((2157008239 : ℝ) / 1000000000) ((21570082591 : ℝ) / 10000000000) ((43226172701 : ℝ) / 5000000000) ((86452345423 : ℝ) / 10000000000) := by row
lemma row_5689 : Row 5689 ((241997825931 : ℝ) / 100000000000) ((302497282507 : ℝ) / 125000000000) ((21571302899 : ℝ) / 10000000000) ((215713031 : ℝ) / 100000000) ((86462897637 : ℝ) / 10000000000) ((43231448829 : ℝ) / 5000000000) := by row
lemma row_5693 : Row 5693 ((1210077018563 : ℝ) / 500000000000) ((2420154037873 : ℝ) / 1000000000000) ((862884631 : ℝ) / 400000000) ((2696514497 : ℝ) / 1250000000) ((86469926279 : ℝ) / 10000000000) ((864699263 : ℝ) / 100000000) := by row
lemma row_5701 : Row 5701 ((1210164845719 : ℝ) / 500000000000) ((1210164846093 : ℝ) / 500000000000) ((674179363 : ℝ) / 312500000) ((21573739817 : ℝ) / 10000000000) ((2162099219 : ℝ) / 250000000) ((86483968781 : ℝ) / 10000000000) := by row
lemma row_5711 : Row 5711 ((2420505099261 : ℝ) / 1000000000000) ((242050510001 : ℝ) / 100000000000) ((10787882923 : ℝ) / 5000000000) ((21575766047 : ℝ) / 10000000000) ((2703171693 : ℝ) / 312500000) ((86501494197 : ℝ) / 10000000000) := by row
lemma row_5717 : Row 5717 ((2420680199943 : ℝ) / 1000000000000) ((2420680200693 : ℝ) / 1000000000000) ((4315395937 : ℝ) / 2000000000) ((10788489943 : ℝ) / 5000000000) ((43255997351 : ℝ) / 5000000000) ((86511994723 : ℝ) / 10000000000) := by row
lemma row_5737 : Row 5737 ((2420855116857 : ℝ) / 1000000000000) ((302606889701 : ℝ) / 125000000000) ((10790507787 : ℝ) / 5000000000) ((863240631 : ℝ) / 400000000) ((21636729259 : ℝ) / 2500000000) ((86546917057 : ℝ) / 10000000000) := by row
lemma row_5741 : Row 5741 ((1210514711993 : ℝ) / 500000000000) ((1210514712369 : ℝ) / 500000000000) ((21581820869 : ℝ) / 10000000000) ((2158182107 : ℝ) / 1000000000) ((86553886891 : ℝ) / 10000000000) ((1352404483 : ℝ) / 156250000) := by row
lemma row_5743 : Row 5743 ((2421203609667 : ℝ) / 1000000000000) ((121060180521 : ℝ) / 50000000000) ((21582223281 : ℝ) / 10000000000) ((10791111741 : ℝ) / 5000000000) ((43278684999 : ℝ) / 5000000000) ((86557370019 : ℝ) / 10000000000) := by row
lemma row_5749 : Row 5749 ((75668054209 : ℝ) / 31250000000) ((1210688867721 : ℝ) / 500000000000) ((10791714791 : ℝ) / 5000000000) ((21583429783 : ℝ) / 10000000000) ((43283906023 : ℝ) / 5000000000) ((86567812067 : ℝ) / 10000000000) := by row
lemma row_5779 : Row 5779 ((1210775838991 : ℝ) / 500000000000) ((2421551678737 : ℝ) / 1000000000000) ((21589440091 : ℝ) / 10000000000) ((5397360073 : ℝ) / 2500000000) ((86619859353 : ℝ) / 10000000000) ((43309929687 : ℝ) / 5000000000) := by row
lemma row_5783 : Row 5783 ((24217247183 : ℝ) / 10000000000) ((151357794941 : ℝ) / 62500000000) ((10795119431 : ℝ) / 5000000000) ((21590239063 : ℝ) / 10000000000) ((86626778571 : ℝ) / 10000000000) ((2707086831 : ℝ) / 312500000) := by row
lemma row_5791 : Row 5791 ((2421897638929 : ℝ) / 1000000000000) ((1210948819843 : ℝ) / 500000000000) ((21591834557 : ℝ) / 10000000000) ((10795917379 : ℝ) / 5000000000) ((43320301331 : ℝ) / 5000000000) ((86640602683 : ℝ) / 10000000000) := by row
lemma row_5801 : Row 5801 ((605517580169 : ℝ) / 250000000000) ((1211035160717 : ℝ) / 500000000000) ((21593825721 : ℝ) / 10000000000) ((10796912961 : ℝ) / 5000000000) ((10832231993 : ℝ) / 1250000000) ((17331571193 : ℝ) / 2000000000) := by row
lemma row_5807 : Row 5807 ((2422242704747 : ℝ) / 1000000000000) ((1211121352753 : ℝ) / 500000000000) ((10797509291 : ℝ) / 5000000000) ((21595018783 : ℝ) / 10000000000) ((86668193643 : ℝ) / 10000000000) ((677095263 : ℝ) / 78125000) := by row
lemma row_5813 : Row 5813 ((484482982141 : ℝ) / 200000000000) ((484482982293 : ℝ) / 200000000000) ((2159621007 : ℝ) / 1000000000) ((21596210271 : ℝ) / 10000000000) ((86678520667 : ℝ) / 10000000000) ((5417407543 : ℝ) / 625000000) := by row
lemma row_5821 : Row 5821 ((2422586938917 : ℝ) / 1000000000000) ((1211293469839 : ℝ) / 500000000000) ((5399449147 : ℝ) / 2500000000) ((21597796789 : ℝ) / 10000000000) ((43346136731 : ℝ) / 5000000000) ((86692273483 : ℝ) / 10000000000) := by row
lemma row_5827 : Row 5827 ((484551746141 : ℝ) / 200000000000) ((2422758731467 : ℝ) / 1000000000000) ((10799492441 : ℝ) / 5000000000) ((21598985083 : ℝ) / 10000000000) ((86702575661 : ℝ) / 10000000000) ((43351287841 : ℝ) / 5000000000) := by row
lemma row_5839 : Row 5839 ((2422930345601 : ℝ) / 1000000000000) ((605732586591 : ℝ) / 250000000000) ((1080067869 : ℝ) / 500000000) ((21601357581 : ℝ) / 10000000000) ((5420196767 : ℝ) / 625000000) ((86723148293 : ℝ) / 10000000000) := by row
lemma row_5843 : Row 5843 ((2423101607803 : ℝ) / 1000000000000) ((2423101608567 : ℝ) / 1000000000000) ((5400536751 : ℝ) / 2500000000) ((4320429441 : ℝ) / 2000000000) ((17345999283 : ℝ) / 2000000000) ((21682499109 : ℝ) / 2500000000) := by row
lemma row_5849 : Row 5849 ((1211636376381 : ℝ) / 500000000000) ((2423272753527 : ℝ) / 1000000000000) ((21603330311 : ℝ) / 10000000000) ((1350208157 : ℝ) / 625000000) ((21685064961 : ℝ) / 2500000000) ((17348051973 : ℝ) / 2000000000) := by row
lemma row_5851 : Row 5851 ((1211721861079 : ℝ) / 500000000000) ((605860930731 : ℝ) / 250000000000) ((10801862223 : ℝ) / 5000000000) ((21603724647 : ℝ) / 10000000000) ((86743678647 : ℝ) / 10000000000) ((21685919667 : ℝ) / 2500000000) := by row
lemma row_5857 : Row 5857 ((2423614633113 : ℝ) / 1000000000000) ((60590365847 : ℝ) / 25000000000) ((432098119 : ℝ) / 200000000) ((21604906151 : ℝ) / 10000000000) ((1735078561 : ℝ) / 200000000) ((86753928071 : ℝ) / 10000000000) := by row
lemma row_5861 : Row 5861 ((302973171123 : ℝ) / 125000000000) ((302973171219 : ℝ) / 125000000000) ((21605692869 : ℝ) / 10000000000) ((2160569307 : ℝ) / 1000000000) ((43380377577 : ℝ) / 5000000000) ((3470430207 : ℝ) / 400000000) := by row
lemma row_5867 : Row 5867 ((605988997083 : ℝ) / 250000000000) ((2423955989101 : ℝ) / 1000000000000) ((10803436063 : ℝ) / 5000000000) ((21606872327 : ℝ) / 10000000000) ((86770987079 : ℝ) / 10000000000) ((867709871 : ℝ) / 100000000) := by row
lemma row_5869 : Row 5869 ((2424126433193 : ℝ) / 1000000000000) ((2424126433963 : ℝ) / 1000000000000) ((21607264913 : ℝ) / 10000000000) ((10803632557 : ℝ) / 5000000000) ((17354879079 : ℝ) / 2000000000) ((10846799427 : ℝ) / 1250000000) := by row
lemma row_5879 : Row 5879 ((242429681997 : ℝ) / 100000000000) ((2424296820741 : ℝ) / 1000000000000) ((2160922661 : ℝ) / 1000000000) ((21609226811 : ℝ) / 10000000000) ((43395709787 : ℝ) / 5000000000) ((17358283919 : ℝ) / 2000000000) := by row
lemma row_5881 : Row 5881 ((96978676677 : ℝ) / 40000000000) ((2424466917697 : ℝ) / 1000000000000) ((21609618503 : ℝ) / 10000000000) ((1350601169 : ℝ) / 625000000) ((43397410467 : ℝ) / 5000000000) ((17358964191 : ℝ) / 2000000000) := by row
lemma row_5897 : Row 5897 ((2424636956033 : ℝ) / 1000000000000) ((1212318478403 : ℝ) / 500000000000) ((4322549661 : ℝ) / 2000000000) ((10806374253 : ℝ) / 5000000000) ((347287961 : ℝ) / 40000000) ((86821990271 : ℝ) / 10000000000) := by row
lemma row_5903 : Row 5903 ((303100816723 : ℝ) / 125000000000) ((1212403267279 : ℝ) / 500000000000) ((21613919541 : ℝ) / 10000000000) ((10806959871 : ℝ) / 5000000000) ((43416079871 : ℝ) / 5000000000) ((86832159763 : ℝ) / 10000000000) := by row
lemma row_5923 : Row 5923 ((2424975939171 : ℝ) / 1000000000000) ((1212487969973 : ℝ) / 500000000000) ((21617814091 : ℝ) / 10000000000) ((5404453573 : ℝ) / 2500000000) ((1357280993 : ℝ) / 156250000) ((86865983573 : ℝ) / 10000000000) := by row
lemma row_5927 : Row 5927 ((606286193133 : ℝ) / 250000000000) ((606286193327 : ℝ) / 250000000000) ((10809295621 : ℝ) / 5000000000) ((21618591443 : ℝ) / 10000000000) ((86872734607 : ℝ) / 10000000000) ((21718183657 : ℝ) / 2500000000) := by row
lemma row_5939 : Row 5939 ((2425313491951 : ℝ) / 1000000000000) ((303164186591 : ℝ) / 125000000000) ((5405229797 : ℝ) / 2500000000) ((21620919389 : ℝ) / 10000000000) ((8689296047 : ℝ) / 1000000000) ((86892960491 : ℝ) / 10000000000) := by row
lemma row_5953 : Row 5953 ((485096374093 : ℝ) / 200000000000) ((2425481871243 : ℝ) / 1000000000000) ((10811814253 : ℝ) / 5000000000) ((21623628707 : ℝ) / 10000000000) ((86916505721 : ℝ) / 10000000000) ((43458252871 : ℝ) / 5000000000) := by row
lemma row_5981 : Row 5981 ((1212824926497 : ℝ) / 500000000000) ((2425649853773 : ℝ) / 1000000000000) ((2162902589 : ℝ) / 1000000000) ((21629026091 : ℝ) / 10000000000) ((543521441 : ℝ) / 62500000) ((86963430581 : ℝ) / 10000000000) := by row
lemma row_5987 : Row 5987 ((485163409823 : ℝ) / 200000000000) ((485163409979 : ℝ) / 200000000000) ((21630178807 : ℝ) / 10000000000) ((337971547 : ℝ) / 156250000) ((86973457299 : ℝ) / 10000000000) ((2174336433 : ℝ) / 250000000) := by row
lemma row_6007 : Row 6007 ((606496019419 : ℝ) / 250000000000) ((2425984078457 : ℝ) / 1000000000000) ((21634012579 : ℝ) / 10000000000) ((1081700639 : ℝ) / 500000000) ((43503403669 : ℝ) / 5000000000) ((87006807359 : ℝ) / 10000000000) := by row
lemma row_6011 : Row 6011 ((606537637531 : ℝ) / 250000000000) ((1213075275453 : ℝ) / 500000000000) ((10817388813 : ℝ) / 5000000000) ((21634777827 : ℝ) / 10000000000) ((4350673201 : ℝ) / 500000000) ((87013464041 : ℝ) / 10000000000) := by row
lemma row_6029 : Row 6029 ((1213158455897 : ℝ) / 500000000000) ((2426316912577 : ℝ) / 1000000000000) ((10819106663 : ℝ) / 5000000000) ((21638213527 : ℝ) / 10000000000) ((43521682187 : ℝ) / 5000000000) ((17408672879 : ℝ) / 2000000000) := by row
lemma row_6037 : Row 6037 ((2426482776779 : ℝ) / 1000000000000) ((2426482777563 : ℝ) / 1000000000000) ((4327947327 : ℝ) / 2000000000) ((5409934209 : ℝ) / 2500000000) ((87056624777 : ℝ) / 10000000000) ((43528312399 : ℝ) / 5000000000) := by row
lemma row_6043 : Row 6043 ((2426648421967 : ℝ) / 1000000000000) ((75832763211 : ℝ) / 31250000000) ((21640877641 : ℝ) / 10000000000) ((10820438921 : ℝ) / 5000000000) ((87066558553 : ℝ) / 10000000000) ((43533279287 : ℝ) / 5000000000) := by row
lemma row_6047 : Row 6047 ((75837934459 : ℝ) / 31250000000) ((1213406951737 : ℝ) / 500000000000) ((2164163761 : ℝ) / 1000000000) ((21641637811 : ℝ) / 10000000000) ((10884146949 : ℝ) / 1250000000) ((87073175613 : ℝ) / 10000000000) := by row
lemma row_6053 : Row 6053 ((1213489636973 : ℝ) / 500000000000) ((2426979274733 : ℝ) / 1000000000000) ((21642776513 : ℝ) / 10000000000) ((10821388357 : ℝ) / 5000000000) ((21770773237 : ℝ) / 2500000000) ((87083092969 : ℝ) / 10000000000) := by row
lemma row_6067 : Row 6067 ((2427144481281 : ℝ) / 1000000000000) ((2427144482069 : ℝ) / 1000000000000) ((10822714533 : ℝ) / 5000000000) ((21645429267 : ℝ) / 10000000000) ((87106195269 : ℝ) / 10000000000) ((8710619529 : ℝ) / 1000000000) := by row
lemma row_6073 : Row 6073 ((2427309307389 : ℝ) / 1000000000000) ((1213654654089 : ℝ) / 500000000000) ((21646563787 : ℝ) / 10000000000) ((5411640997 : ℝ) / 2500000000) ((21779019987 : ℝ) / 2500000000) ((87116079969 : ℝ) / 10000000000) := by row
lemma row_6079 : Row 6079 ((606868492663 : ℝ) / 250000000000) ((1213736985721 : ℝ) / 500000000000) ((10823848629 : ℝ) / 5000000000) ((21647697459 : ℝ) / 10000000000) ((87125954867 : ℝ) / 10000000000) ((10890744361 : ℝ) / 1250000000) := by row
lemma row_6089 : Row 6089 ((75863702231 : ℝ) / 31250000000) ((2427638472183 : ℝ) / 1000000000000) ((21649583609 : ℝ) / 10000000000) ((2164958381 : ℝ) / 1000000000) ((43571195713 : ℝ) / 5000000000) ((87142391447 : ℝ) / 10000000000) := by row
lemma row_6091 : Row 6091 ((2427802701971 : ℝ) / 1000000000000) ((2427802702763 : ℝ) / 1000000000000) ((1353122529 : ℝ) / 625000000) ((4329992133 : ℝ) / 2000000000) ((43572837749 : ℝ) / 5000000000) ((87145675519 : ℝ) / 10000000000) := by row
lemma row_6101 : Row 6101 ((19423735029 : ℝ) / 8000000000) ((1213983439709 : ℝ) / 500000000000) ((5412960669 : ℝ) / 2500000000) ((21651842877 : ℝ) / 10000000000) ((87162079701 : ℝ) / 10000000000) ((43581039861 : ℝ) / 5000000000) := by row
lemma row_6113 : Row 6113 ((2428130786181 : ℝ) / 1000000000000) ((97125231479 : ℝ) / 40000000000) ((4330819359 : ℝ) / 2000000000) ((5413524249 : ℝ) / 2500000000) ((8718172929 : ℝ) / 1000000000) ((87181729311 : ℝ) / 10000000000) := by row
lemma row_6121 : Row 6121 ((2428294371981 : ℝ) / 1000000000000) ((303536796597 : ℝ) / 125000000000) ((21655596803 : ℝ) / 10000000000) ((5413899251 : ℝ) / 2500000000) ((43597403799 : ℝ) / 5000000000) ((87194807619 : ℝ) / 10000000000) := by row
lemma row_6131 : Row 6131 ((2428457743979 : ℝ) / 1000000000000) ((97138309791 : ℝ) / 40000000000) ((21657468743 : ℝ) / 10000000000) ((1353591809 : ℝ) / 625000000) ((87211131467 : ℝ) / 10000000000) ((2725347859 : ℝ) / 312500000) := by row
lemma row_6133 : Row 6133 ((607155212377 : ℝ) / 250000000000) ((485724170061 : ℝ) / 200000000000) ((10828921361 : ℝ) / 5000000000) ((21657842923 : ℝ) / 10000000000) ((43607196523 : ℝ) / 5000000000) ((87214393067 : ℝ) / 10000000000) := by row
lemma row_6143 : Row 6143 ((2428783901847 : ℝ) / 1000000000000) ((485756780529 : ℝ) / 200000000000) ((21659710583 : ℝ) / 10000000000) ((338432981 : ℝ) / 156250000) ((87230685001 : ℝ) / 10000000000) ((43615342511 : ℝ) / 5000000000) := by row
lemma row_6151 : Row 6151 ((1214473344379 : ℝ) / 500000000000) ((2428946689557 : ℝ) / 1000000000000) ((21661202433 : ℝ) / 10000000000) ((10830601317 : ℝ) / 5000000000) ((43621849741 : ℝ) / 5000000000) ((87243699503 : ℝ) / 10000000000) := by row
lemma row_6163 : Row 6163 ((2429109263949 : ℝ) / 1000000000000) ((2429109264749 : ℝ) / 1000000000000) ((10831718079 : ℝ) / 5000000000) ((21663436359 : ℝ) / 10000000000) ((87263189499 : ℝ) / 10000000000) ((1090789869 : ℝ) / 125000000) := by row
lemma row_6173 : Row 6173 ((2429271522589 : ℝ) / 1000000000000) ((242927152339 : ℝ) / 100000000000) ((4333058779 : ℝ) / 2000000000) ((1354080881 : ℝ) / 625000000) ((87279402213 : ℝ) / 10000000000) ((43639701117 : ℝ) / 5000000000) := by row
lemma row_6197 : Row 6197 ((2429433518377 : ℝ) / 1000000000000) ((2429433519179 : ℝ) / 1000000000000) ((10834869407 : ℝ) / 5000000000) ((4333947803 : ℝ) / 2000000000) ((87318205819 : ℝ) / 10000000000) ((1091477573 : ℝ) / 125000000) := by row
lemma row_6199 : Row 6199 ((2429594886781 : ℝ) / 1000000000000) ((75924840237 : ℝ) / 31250000000) ((21670108357 : ℝ) / 10000000000) ((10835054279 : ℝ) / 5000000000) ((87321432667 : ℝ) / 10000000000) ((5457589543 : ℝ) / 625000000) := by row
lemma row_6203 : Row 6203 ((1214878101561 : ℝ) / 500000000000) ((1214878101963 : ℝ) / 500000000000) ((10835423523 : ℝ) / 5000000000) ((21670847247 : ℝ) / 10000000000) ((87327883239 : ℝ) / 10000000000) ((4366394163 : ℝ) / 500000000) := by row
lemma row_6211 : Row 6211 ((1214958707719 : ℝ) / 500000000000) ((2429917416243 : ℝ) / 1000000000000) ((21672322831 : ℝ) / 10000000000) ((2709040379 : ℝ) / 1250000000) ((17468154383 : ℝ) / 2000000000) ((2729399123 : ℝ) / 312500000) := by row
lemma row_6217 : Row 6217 ((2430078420107 : ℝ) / 1000000000000) ((2430078420913 : ℝ) / 1000000000000) ((21673428281 : ℝ) / 10000000000) ((10836714241 : ℝ) / 5000000000) ((21837606883 : ℝ) / 2500000000) ((87350427553 : ℝ) / 10000000000) := by row
lemma row_6221 : Row 6221 ((2430239269391 : ℝ) / 1000000000000) ((1215119635099 : ℝ) / 500000000000) ((21674164587 : ℝ) / 10000000000) ((5418541197 : ℝ) / 2500000000) ((17471371887 : ℝ) / 2000000000) ((1364950929 : ℝ) / 156250000) := by row
lemma row_6229 : Row 6229 ((2430400015251 : ℝ) / 1000000000000) ((2430400016059 : ℝ) / 1000000000000) ((10837817809 : ℝ) / 5000000000) ((21675635819 : ℝ) / 10000000000) ((43684855421 : ℝ) / 5000000000) ((87369710863 : ℝ) / 10000000000) := by row
lemma row_6247 : Row 6247 ((2430560554663 : ℝ) / 1000000000000) ((151910034717 : ℝ) / 62500000000) ((21678937753 : ℝ) / 10000000000) ((10839468977 : ℝ) / 5000000000) ((10924820783 : ℝ) / 1250000000) ((17479713257 : ℝ) / 2000000000) := by row
lemma row_6257 : Row 6257 ((2430720631499 : ℝ) / 1000000000000) ((2430720632309 : ℝ) / 1000000000000) ((10840383847 : ℝ) / 5000000000) ((4336153579 : ℝ) / 2000000000) ((87414561149 : ℝ) / 10000000000) ((8741456117 : ℝ) / 1000000000) := by row
lemma row_6263 : Row 6263 ((2430880452499 : ℝ) / 1000000000000) ((243088045331 : ℝ) / 100000000000) ((4336372819 : ℝ) / 2000000000) ((2710233037 : ℝ) / 1250000000) ((17484829163 : ℝ) / 2000000000) ((21856036459 : ℝ) / 2500000000) := by row
lemma row_6269 : Row 6269 ((2431040120389 : ℝ) / 1000000000000) ((2431040121201 : ℝ) / 1000000000000) ((10841479663 : ℝ) / 5000000000) ((21682959527 : ℝ) / 10000000000) ((43716860651 : ℝ) / 5000000000) ((87433721323 : ℝ) / 10000000000) := by row
lemma row_6271 : Row 6271 ((2431199635463 : ℝ) / 1000000000000) ((607799909069 : ℝ) / 250000000000) ((21683324143 : ℝ) / 10000000000) ((2710415543 : ℝ) / 1250000000) ((17487382219 : ℝ) / 2000000000) ((21859227779 : ℝ) / 2500000000) := by row
lemma row_6277 : Row 6277 ((2431359099663 : ℝ) / 1000000000000) ((2431359100477 : ℝ) / 1000000000000) ((10842208909 : ℝ) / 5000000000) ((21684418019 : ℝ) / 10000000000) ((87446474373 : ℝ) / 10000000000) ((43723237197 : ℝ) / 5000000000) := by row
lemma row_6287 : Row 6287 ((607879602859 : ℝ) / 250000000000) ((2431518412251 : ℝ) / 1000000000000) ((21686238023 : ℝ) / 10000000000) ((1355389889 : ℝ) / 625000000) ((87462392873 : ℝ) / 10000000000) ((43731196447 : ℝ) / 5000000000) := by row
lemma row_6299 : Row 6299 ((243167746981 : ℝ) / 100000000000) ((1215838735313 : ℝ) / 500000000000) ((4337683603 : ℝ) / 2000000000) ((2711052277 : ℝ) / 1250000000) ((43740730843 : ℝ) / 5000000000) ((87481461707 : ℝ) / 10000000000) := by row
lemma row_6301 : Row 6301 ((2431836225167 : ℝ) / 1000000000000) ((37997441031 : ℝ) / 15625000000) ((10844390449 : ℝ) / 5000000000) ((21688781099 : ℝ) / 10000000000) ((87484636289 : ℝ) / 10000000000) ((8748463631 : ℝ) / 1000000000) := by row
lemma row_6311 : Row 6311 ((1215997465067 : ℝ) / 500000000000) ((303999366369 : ℝ) / 125000000000) ((4338118677 : ℝ) / 2000000000) ((10845296793 : ℝ) / 5000000000) ((17500098841 : ℝ) / 2000000000) ((43750247113 : ℝ) / 5000000000) := by row
lemma row_6317 : Row 6317 ((2432153383627 : ℝ) / 1000000000000) ((1216076692223 : ℝ) / 500000000000) ((10845839671 : ℝ) / 5000000000) ((21691679543 : ℝ) / 10000000000) ((43754998449 : ℝ) / 5000000000) ((87509996919 : ℝ) / 10000000000) := by row
lemma row_6323 : Row 6323 ((1216155843309 : ℝ) / 500000000000) ((1216155843719 : ℝ) / 500000000000) ((433855283 : ℝ) / 200000000) ((21692764351 : ℝ) / 10000000000) ((8751949057 : ℝ) / 1000000000) ((87519490591 : ℝ) / 10000000000) := by row
lemma row_6329 : Row 6329 ((2432469839393 : ℝ) / 1000000000000) ((1216234920107 : ℝ) / 500000000000) ((5423461953 : ℝ) / 2500000000) ((21693848013 : ℝ) / 10000000000) ((87528975237 : ℝ) / 10000000000) ((43764487629 : ℝ) / 5000000000) := by row
lemma row_6337 : Row 6337 ((2432627842237 : ℝ) / 1000000000000) ((2432627843059 : ℝ) / 1000000000000) ((4339058183 : ℝ) / 2000000000) ((5423822779 : ℝ) / 2500000000) ((87541607483 : ℝ) / 10000000000) ((5471350469 : ℝ) / 625000000) := by row
lemma row_6343 : Row 6343 ((2432785645613 : ℝ) / 1000000000000) ((608196411609 : ℝ) / 250000000000) ((21696371911 : ℝ) / 10000000000) ((1356023257 : ℝ) / 625000000) ((43775535603 : ℝ) / 5000000000) ((87551071227 : ℝ) / 10000000000) := by row
lemma row_6353 : Row 6353 ((2432943299719 : ℝ) / 1000000000000) ((2432943300543 : ℝ) / 1000000000000) ((21698171041 : ℝ) / 10000000000) ((10849085621 : ℝ) / 5000000000) ((43783412101 : ℝ) / 5000000000) ((87566824223 : ℝ) / 10000000000) := by row
lemma row_6359 : Row 6359 ((608275176417 : ℝ) / 250000000000) ((2433100706493 : ℝ) / 1000000000000) ((10849624503 : ℝ) / 5000000000) ((21699249207 : ℝ) / 10000000000) ((43788132051 : ℝ) / 5000000000) ((87576264123 : ℝ) / 10000000000) := by row
lemma row_6361 : Row 6361 ((1216628981549 : ℝ) / 500000000000) ((608314490981 : ℝ) / 250000000000) ((867984323 : ℝ) / 400000000) ((5424902069 : ℝ) / 2500000000) ((21894852189 : ℝ) / 2500000000) ((87579408777 : ℝ) / 10000000000) := by row
lemma row_6367 : Row 6367 ((608353792771 : ℝ) / 250000000000) ((2433415171911 : ℝ) / 1000000000000) ((2170068453 : ℝ) / 1000000000) ((21700684731 : ℝ) / 10000000000) ((8758883679 : ℝ) / 1000000000) ((87588836811 : ℝ) / 10000000000) := by row
lemma row_6373 : Row 6373 ((2433572230923 : ℝ) / 1000000000000) ((2433572231751 : ℝ) / 1000000000000) ((4340351971 : ℝ) / 2000000000) ((2712720007 : ℝ) / 1250000000) ((87598255943 : ℝ) / 10000000000) ((21899563991 : ℝ) / 2500000000) := by row
lemma row_6379 : Row 6379 ((486745828579 : ℝ) / 200000000000) ((608432285931 : ℝ) / 250000000000) ((21702834053 : ℝ) / 10000000000) ((10851417127 : ℝ) / 5000000000) ((10950958279 : ℝ) / 1250000000) ((87607666253 : ℝ) / 10000000000) := by row
lemma row_6389 : Row 6389 ((1216942953639 : ℝ) / 500000000000) ((608471477027 : ℝ) / 250000000000) ((21704621883 : ℝ) / 10000000000) ((5426155521 : ℝ) / 2500000000) ((21905832599 : ℝ) / 2500000000) ((87623330417 : ℝ) / 10000000000) := by row
lemma row_6397 : Row 6397 ((486808485259 : ℝ) / 200000000000) ((1217021213563 : ℝ) / 500000000000) ((1356628119 : ℝ) / 625000000) ((4341210021 : ℝ) / 2000000000) ((21908961021 : ℝ) / 2500000000) ((17527168821 : ℝ) / 2000000000) := by row
lemma row_6421 : Row 6421 ((2434198749571 : ℝ) / 1000000000000) ((2434198750403 : ℝ) / 1000000000000) ((10855161029 : ℝ) / 5000000000) ((21710322259 : ℝ) / 10000000000) ((87673291467 : ℝ) / 10000000000) ((2739790359 : ℝ) / 312500000) := by row
lemma row_6427 : Row 6427 ((304294311069 : ℝ) / 125000000000) ((486870897877 : ℝ) / 200000000000) ((21711387317 : ℝ) / 10000000000) ((10855693759 : ℝ) / 5000000000) ((87682631443 : ℝ) / 10000000000) ((10960328933 : ℝ) / 1250000000) := by row
lemma row_6449 : Row 6449 ((2434510082141 : ℝ) / 1000000000000) ((97380403319 : ℝ) / 40000000000) ((21715283811 : ℝ) / 10000000000) ((5428821003 : ℝ) / 2500000000) ((4385840179 : ℝ) / 500000000) ((87716803601 : ℝ) / 10000000000) := by row
lemma row_6451 : Row 6451 ((2434665144941 : ℝ) / 1000000000000) ((152166571611 : ℝ) / 62500000000) ((21715637303 : ℝ) / 10000000000) ((84826709 : ℝ) / 39062500) ((17543980871 : ℝ) / 2000000000) ((10964988047 : ℝ) / 1250000000) := by row
lemma row_6469 : Row 6469 ((2434820159667 : ℝ) / 1000000000000) ((2434820160503 : ℝ) / 1000000000000) ((21718813249 : ℝ) / 10000000000) ((434376269 : ℝ) / 200000000) ((1754955363 : ℝ) / 200000000) ((87747768171 : ℝ) / 10000000000) := by row
lemma row_6473 : Row 6473 ((304371842883 : ℝ) / 125000000000) ((2434974743901 : ℝ) / 1000000000000) ((10859758839 : ℝ) / 5000000000) ((21719517879 : ℝ) / 10000000000) ((3510157983 : ℝ) / 400000000) ((21938487399 : ℝ) / 2500000000) := by row
lemma row_6481 : Row 6481 ((304391153867 : ℝ) / 125000000000) ((1217564615887 : ℝ) / 500000000000) ((21720925083 : ℝ) / 10000000000) ((5430231321 : ℝ) / 2500000000) ((43883150487 : ℝ) / 5000000000) ((17553260199 : ℝ) / 2000000000) := by row
lemma row_6491 : Row 6491 ((152205220507 : ℝ) / 62500000000) ((2435283528951 : ℝ) / 1000000000000) ((21722681619 : ℝ) / 10000000000) ((1086134091 : ℝ) / 500000000) ((219454297 : ℝ) / 25000000) ((87781718821 : ℝ) / 10000000000) := by row
lemma row_6521 : Row 6521 ((1217718793789 : ℝ) / 500000000000) ((1217718794209 : ℝ) / 500000000000) ((21727933197 : ℝ) / 10000000000) ((10863966699 : ℝ) / 5000000000) ((87827830163 : ℝ) / 10000000000) ((10978478773 : ℝ) / 1250000000) := by row
lemma row_6529 : Row 6529 ((2435590938291 : ℝ) / 1000000000000) ((608897734783 : ℝ) / 250000000000) ((10864664537 : ℝ) / 5000000000) ((869173171 : ℝ) / 400000000) ((87840090701 : ℝ) / 10000000000) ((43920045361 : ℝ) / 5000000000) := by row
lemma row_6547 : Row 6547 ((2435744101103 : ℝ) / 1000000000000) ((487148820389 : ℝ) / 200000000000) ((5433115711 : ℝ) / 2500000000) ((4346492609 : ℝ) / 2000000000) ((43933811037 : ℝ) / 5000000000) ((17573524419 : ℝ) / 2000000000) := by row
lemma row_6551 : Row 6551 ((38060888169 : ℝ) / 15625000000) ((2435896843659 : ℝ) / 1000000000000) ((10866578967 : ℝ) / 5000000000) ((4346631627 : ℝ) / 2000000000) ((87873729877 : ℝ) / 10000000000) ((43936864949 : ℝ) / 5000000000) := by row
lemma row_6553 : Row 6553 ((1218024745633 : ℝ) / 500000000000) ((243604949211 : ℝ) / 100000000000) ((21733505301 : ℝ) / 10000000000) ((10866752751 : ℝ) / 5000000000) ((4393839119 : ℝ) / 500000000) ((87876782401 : ℝ) / 10000000000) := by row
lemma row_6563 : Row 6563 ((2436202093127 : ℝ) / 1000000000000) ((609050523493 : ℝ) / 250000000000) ((21735240371 : ℝ) / 10000000000) ((5433810143 : ℝ) / 2500000000) ((43946015467 : ℝ) / 5000000000) ((17578406191 : ℝ) / 2000000000) := by row
lemma row_6569 : Row 6569 ((243635446247 : ℝ) / 100000000000) ((609088615829 : ℝ) / 250000000000) ((543407 : ℝ) / 250000) ((21736280201 : ℝ) / 10000000000) ((43950584459 : ℝ) / 5000000000) ((87901168939 : ℝ) / 10000000000) := by row
lemma row_6571 : Row 6571 ((1218253346321 : ℝ) / 500000000000) ((2436506693489 : ℝ) / 1000000000000) ((21736626307 : ℝ) / 10000000000) ((5434156627 : ℝ) / 2500000000) ((43952106529 : ℝ) / 5000000000) ((87904213079 : ℝ) / 10000000000) := by row
lemma row_6577 : Row 6577 ((7614558989 : ℝ) / 3125000000) ((152291179833 : ℝ) / 62500000000) ((21737664527 : ℝ) / 10000000000) ((2717208091 : ℝ) / 1250000000) ((87913339923 : ℝ) / 10000000000) ((10989167493 : ℝ) / 1250000000) := by row
lemma row_6581 : Row 6581 ((487362184297 : ℝ) / 200000000000) ((1218405461167 : ℝ) / 500000000000) ((2717294511 : ℝ) / 1250000000) ((21738356289 : ℝ) / 10000000000) ((43959709937 : ℝ) / 5000000000) ((17583883979 : ℝ) / 2000000000) := by row
lemma row_6599 : Row 6599 ((97478514963 : ℝ) / 40000000000) ((97478514997 : ℝ) / 40000000000) ((21741462329 : ℝ) / 10000000000) ((2174146253 : ℝ) / 1000000000) ((87946734003 : ℝ) / 10000000000) ((10993341753 : ℝ) / 1250000000) := by row
lemma row_6607 : Row 6607 ((1218557206093 : ℝ) / 500000000000) ((2437114413037 : ℝ) / 1000000000000) ((21742839853 : ℝ) / 10000000000) ((10871420027 : ℝ) / 5000000000) ((8795884971 : ℝ) / 1000000000) ((87958849731 : ℝ) / 10000000000) := by row
lemma row_6619 : Row 6619 ((2437265766809 : ℝ) / 1000000000000) ((2437265767661 : ℝ) / 1000000000000) ((21744902659 : ℝ) / 10000000000) ((1087245143 : ℝ) / 500000000) ((87976995791 : ℝ) / 10000000000) ((21994248953 : ℝ) / 2500000000) := by row
lemma row_6637 : Row 6637 ((304677105879 : ℝ) / 125000000000) ((487483369577 : ℝ) / 200000000000) ((21747989073 : ℝ) / 10000000000) ((10873994637 : ℝ) / 5000000000) ((88004153321 : ℝ) / 10000000000) ((44002076671 : ℝ) / 5000000000) := by row
lemma row_6653 : Row 6653 ((487513503503 : ℝ) / 200000000000) ((2437567518369 : ℝ) / 1000000000000) ((169927537 : ℝ) / 78125000) ((21750724937 : ℝ) / 10000000000) ((88028231587 : ℝ) / 10000000000) ((11003528951 : ℝ) / 1250000000) := by row
lemma row_6659 : Row 6659 ((1218858912823 : ℝ) / 500000000000) ((2437717826501 : ℝ) / 1000000000000) ((21751748721 : ℝ) / 10000000000) ((10875874461 : ℝ) / 5000000000) ((88037246011 : ℝ) / 10000000000) ((5502327877 : ℝ) / 625000000) := by row
lemma row_6661 : Row 6661 ((304733499793 : ℝ) / 125000000000) ((3047334999 : ℝ) / 1250000000) ((21752089821 : ℝ) / 10000000000) ((10876045011 : ℝ) / 5000000000) ((44020124507 : ℝ) / 5000000000) ((17608049807 : ℝ) / 2000000000) := by row
lemma row_6673 : Row 6673 ((19047016609 : ℝ) / 7812500000) ((2438018126809 : ℝ) / 1000000000000) ((2175413403 : ℝ) / 1000000000) ((21754134231 : ℝ) / 10000000000) ((88058248119 : ℝ) / 10000000000) ((4402912407 : ℝ) / 500000000) := by row
lemma row_6679 : Row 6679 ((2438167983587 : ℝ) / 1000000000000) ((487633596889 : ℝ) / 200000000000) ((108775773 : ℝ) / 50000000) ((21755154801 : ℝ) / 10000000000) ((88067235537 : ℝ) / 10000000000) ((44033617779 : ℝ) / 5000000000) := by row
lemma row_6689 : Row 6689 ((2438317706599 : ℝ) / 1000000000000) ((1219158853729 : ℝ) / 500000000000) ((21756853283 : ℝ) / 10000000000) ((5439213371 : ℝ) / 2500000000) ((88082196641 : ℝ) / 10000000000) ((44041098331 : ℝ) / 5000000000) := by row
lemma row_6691 : Row 6691 ((152404200361 : ℝ) / 62500000000) ((609616801659 : ℝ) / 250000000000) ((21757192681 : ℝ) / 10000000000) ((10878596441 : ℝ) / 5000000000) ((88085186177 : ℝ) / 10000000000) ((44042593099 : ℝ) / 5000000000) := by row
lemma row_6701 : Row 6701 ((2438616660267 : ℝ) / 1000000000000) ((304827082641 : ℝ) / 125000000000) ((10879443987 : ℝ) / 5000000000) ((870355527 : ℝ) / 400000000) ((88100120469 : ℝ) / 10000000000) ((8810012049 : ℝ) / 1000000000) := by row
lemma row_6703 : Row 6703 ((609691472931 : ℝ) / 250000000000) ((1219382946293 : ℝ) / 500000000000) ((4351845339 : ℝ) / 2000000000) ((1359951681 : ℝ) / 625000000) ((88103104653 : ℝ) / 10000000000) ((44051552337 : ℝ) / 5000000000) := by row
lemma row_6709 : Row 6709 ((487783015731 : ℝ) / 200000000000) ((1219457539759 : ℝ) / 500000000000) ((10880121091 : ℝ) / 5000000000) ((21760242383 : ℝ) / 10000000000) ((17622410373 : ℝ) / 2000000000) ((44056025943 : ℝ) / 5000000000) := by row
lemma row_6719 : Row 6719 ((487812826433 : ℝ) / 200000000000) ((2439064133029 : ℝ) / 1000000000000) ((170015097 : ℝ) / 78125000) ((21761932617 : ℝ) / 10000000000) ((88126946119 : ℝ) / 10000000000) ((4406347307 : ℝ) / 500000000) := by row
lemma row_6733 : Row 6733 ((609803240959 : ℝ) / 250000000000) ((2439212964701 : ℝ) / 1000000000000) ((21764294043 : ℝ) / 10000000000) ((5441073561 : ℝ) / 2500000000) ((705182087 : ℝ) / 80000000) ((344327191 : ℝ) / 39062500) := by row
lemma row_6737 : Row 6737 ((60984037151 : ℝ) / 25000000000) ((1219680743453 : ℝ) / 500000000000) ((21764967789 : ℝ) / 10000000000) ((2176496799 : ℝ) / 1000000000) ((88153699999 : ℝ) / 10000000000) ((4407685001 : ℝ) / 500000000) := by row
lemma row_6761 : Row 6761 ((2439509920061 : ℝ) / 1000000000000) ((76234685029 : ℝ) / 31250000000) ((21769000937 : ℝ) / 10000000000) ((10884500569 : ℝ) / 5000000000) ((4409463043 : ℝ) / 500000000) ((88189260881 : ℝ) / 10000000000) := by row
lemma row_6763 : Row 6763 ((97586313087 : ℝ) / 40000000000) ((2439657828043 : ℝ) / 1000000000000) ((21769336313 : ℝ) / 10000000000) ((10884668257 : ℝ) / 5000000000) ((17638443713 : ℝ) / 2000000000) ((44096109293 : ℝ) / 5000000000) := by row
lemma row_6779 : Row 6779 ((2439805690549 : ℝ) / 1000000000000) ((1219902845709 : ℝ) / 500000000000) ((21772015351 : ℝ) / 10000000000) ((340187743 : ℝ) / 156250000) ((22053962191 : ℝ) / 2500000000) ((17643169757 : ℝ) / 2000000000) := by row
lemma row_6781 : Row 6781 ((2439953204931 : ℝ) / 1000000000000) ((2439953205801 : ℝ) / 1000000000000) ((2721543717 : ℝ) / 1250000000) ((21772349937 : ℝ) / 10000000000) ((11027349827 : ℝ) / 1250000000) ((88218798637 : ℝ) / 10000000000) := by row
lemma row_6791 : Row 6791 ((488020135161 : ℝ) / 200000000000) ((610025169169 : ℝ) / 250000000000) ((10887010007 : ℝ) / 5000000000) ((4354804043 : ℝ) / 2000000000) ((88233534841 : ℝ) / 10000000000) ((44116767431 : ℝ) / 5000000000) := by row
lemma row_6793 : Row 6793 ((2440247929523 : ℝ) / 1000000000000) ((488049586079 : ℝ) / 200000000000) ((21774353741 : ℝ) / 10000000000) ((10887176971 : ℝ) / 5000000000) ((88236479481 : ℝ) / 10000000000) ((44118239751 : ℝ) / 5000000000) := by row
lemma row_6803 : Row 6803 ((1220197569943 : ℝ) / 500000000000) ((2440395140759 : ℝ) / 1000000000000) ((21776020737 : ℝ) / 10000000000) ((10888010469 : ℝ) / 5000000000) ((88251189693 : ℝ) / 10000000000) ((44125594857 : ℝ) / 5000000000) := by row
lemma row_6823 : Row 6823 ((2440542133859 : ℝ) / 1000000000000) ((2440542134733 : ℝ) / 1000000000000) ((34030229 : ℝ) / 15625000) ((21779346761 : ℝ) / 10000000000) ((44140272679 : ℝ) / 5000000000) ((88280545379 : ℝ) / 10000000000) := by row
lemma row_6827 : Row 6827 ((1220344348477 : ℝ) / 500000000000) ((2440688697829 : ℝ) / 1000000000000) ((21780010423 : ℝ) / 10000000000) ((170156333 : ℝ) / 78125000) ((22071601541 : ℝ) / 2500000000) ((17657281237 : ℝ) / 2000000000) := by row
lemma row_6829 : Row 6829 ((76276099193 : ℝ) / 31250000000) ((610208793763 : ℝ) / 250000000000) ((21780342191 : ℝ) / 10000000000) ((2722542799 : ℝ) / 1250000000) ((88289335279 : ℝ) / 10000000000) ((882893353 : ℝ) / 100000000) := by row
lemma row_6833 : Row 6833 ((4881963217 : ℝ) / 2000000000) ((2440981609377 : ℝ) / 1000000000000) ((5445251351 : ℝ) / 2500000000) ((4356201121 : ℝ) / 2000000000) ((88295190937 : ℝ) / 10000000000) ((44147595479 : ℝ) / 5000000000) := by row
lemma row_6841 : Row 6841 ((1220563978551 : ℝ) / 500000000000) ((122056397899 : ℝ) / 50000000000) ((4356466107 : ℝ) / 2000000000) ((1361395671 : ℝ) / 625000000) ((88306891977 : ℝ) / 10000000000) ((44153445999 : ℝ) / 5000000000) := by row
lemma row_6857 : Row 6857 ((2441274134561 : ℝ) / 1000000000000) ((30515926693 : ℝ) / 12500000000) ((5446243907 : ℝ) / 2500000000) ((21784975829 : ℝ) / 10000000000) ((44165126531 : ℝ) / 5000000000) ((88330253083 : ℝ) / 10000000000) := by row
lemma row_6863 : Row 6863 ((610354992733 : ℝ) / 250000000000) ((610354992953 : ℝ) / 250000000000) ((21785965767 : ℝ) / 10000000000) ((1361622873 : ℝ) / 625000000) ((88338999419 : ℝ) / 10000000000) ((1104237493 : ℝ) / 125000000) := by row
lemma row_6869 : Row 6869 ((488313135961 : ℝ) / 200000000000) ((1220782840343 : ℝ) / 500000000000) ((21786954943 : ℝ) / 10000000000) ((2723369393 : ℝ) / 1250000000) ((22086934533 : ℝ) / 2500000000) ((88347738153 : ℝ) / 10000000000) := by row
lemma row_6871 : Row 6871 ((2441711261403 : ℝ) / 1000000000000) ((488342252457 : ℝ) / 200000000000) ((10893642227 : ℝ) / 5000000000) ((4357456931 : ℝ) / 2000000000) ((4417532467 : ℝ) / 500000000) ((88350649361 : ℝ) / 10000000000) := by row
lemma row_6883 : Row 6883 ((3906970881 : ℝ) / 1600000000) ((610464200377 : ℝ) / 250000000000) ((5447314821 : ℝ) / 2500000000) ((4357851897 : ℝ) / 2000000000) ((88368098813 : ℝ) / 10000000000) ((44184049417 : ℝ) / 5000000000) := by row
lemma row_6899 : Row 6899 ((244200208611 : ℝ) / 100000000000) ((1221001043497 : ℝ) / 500000000000) ((21791886437 : ℝ) / 10000000000) ((10895943319 : ℝ) / 5000000000) ((17678263503 : ℝ) / 2000000000) ((2762228673 : ℝ) / 312500000) := by row
lemma row_6907 : Row 6907 ((2442147034653 : ℝ) / 1000000000000) ((1221073517769 : ℝ) / 500000000000) ((681037421 : ℝ) / 312500000) ((21793197673 : ℝ) / 10000000000) ((2210072667 : ℝ) / 250000000) ((88402906701 : ℝ) / 10000000000) := by row
lemma row_6911 : Row 6911 ((244229181531 : ℝ) / 100000000000) ((610572954049 : ℝ) / 250000000000) ((4358770471 : ℝ) / 2000000000) ((5448463139 : ℝ) / 2500000000) ((8840869623 : ℝ) / 1000000000) ((88408696251 : ℝ) / 10000000000) := by row
lemma row_6917 : Row 6917 ((244243651217 : ℝ) / 100000000000) ((2442436513057 : ℝ) / 1000000000000) ((2179483389 : ℝ) / 1000000000) ((21794834091 : ℝ) / 10000000000) ((22104343569 : ℝ) / 2500000000) ((88417374297 : ℝ) / 10000000000) := by row
lemma row_6947 : Row 6947 ((488516216703 : ℝ) / 200000000000) ((2442581084403 : ℝ) / 1000000000000) ((21799727389 : ℝ) / 10000000000) ((2179972759 : ℝ) / 1000000000) ((11057581487 : ℝ) / 1250000000) ((88460651917 : ℝ) / 10000000000) := by row
lemma row_6949 : Row 6949 ((1221362515271 : ℝ) / 500000000000) ((2442725031431 : ℝ) / 1000000000000) ((4360010557 : ℝ) / 2000000000) ((10900026493 : ℝ) / 5000000000) ((88463530423 : ℝ) / 10000000000) ((22115882611 : ℝ) / 2500000000) := by row
lemma row_6959 : Row 6959 ((2442868936139 : ℝ) / 1000000000000) ((2442868937029 : ℝ) / 1000000000000) ((10900839103 : ℝ) / 5000000000) ((21801678407 : ℝ) / 10000000000) ((44238955319 : ℝ) / 5000000000) ((88477910659 : ℝ) / 10000000000) := by row
lemma row_6961 : Row 6961 ((1221506317473 : ℝ) / 500000000000) ((2443012635837 : ℝ) / 1000000000000) ((10901001489 : ℝ) / 5000000000) ((21802003179 : ℝ) / 10000000000) ((88480784201 : ℝ) / 10000000000) ((44240392111 : ℝ) / 5000000000) := by row
lemma row_6967 : Row 6967 ((1221578146233 : ℝ) / 500000000000) ((1221578146679 : ℝ) / 500000000000) ((681343021 : ℝ) / 312500000) ((21802976873 : ℝ) / 10000000000) ((4424469997 : ℝ) / 500000000) ((88489399961 : ℝ) / 10000000000) := by row
lemma row_6971 : Row 6971 ((610824956567 : ℝ) / 250000000000) ((2443299827161 : ℝ) / 1000000000000) ((21803625283 : ℝ) / 10000000000) ((5450906371 : ℝ) / 2500000000) ((22123784911 : ℝ) / 2500000000) ((17699027933 : ℝ) / 2000000000) := by row
lemma row_6977 : Row 6977 ((2443443277709 : ℝ) / 1000000000000) ((2443443278603 : ℝ) / 1000000000000) ((21804597423 : ℝ) / 10000000000) ((2725574703 : ℝ) / 1250000000) ((88503743029 : ℝ) / 10000000000) ((1770074861 : ℝ) / 200000000) := by row
lemma row_6983 : Row 6983 ((1221793302893 : ℝ) / 500000000000) ((2443586606681 : ℝ) / 1000000000000) ((21805568633 : ℝ) / 10000000000) ((10902784417 : ℝ) / 5000000000) ((44256169509 : ℝ) / 5000000000) ((88512339039 : ℝ) / 10000000000) := by row
lemma row_6991 : Row 6991 ((305466226339 : ℝ) / 125000000000) ((305466226451 : ℝ) / 125000000000) ((2725857767 : ℝ) / 1250000000) ((21806862337 : ℝ) / 10000000000) ((17704757771 : ℝ) / 2000000000) ((22130947219 : ℝ) / 2500000000) := by row
lemma row_6997 : Row 6997 ((610968212941 : ℝ) / 250000000000) ((2443872852661 : ℝ) / 1000000000000) ((10903915591 : ℝ) / 5000000000) ((21807831383 : ℝ) / 10000000000) ((88532367637 : ℝ) / 10000000000) ((44266183829 : ℝ) / 5000000000) := by row
lemma row_7001 : Row 7001 ((2444015770157 : ℝ) / 1000000000000) ((488803154211 : ℝ) / 200000000000) ((218084767 : ℝ) / 100000000) ((21808476901 : ℝ) / 10000000000) ((88538082739 : ℝ) / 10000000000) ((2213452069 : ℝ) / 250000000) := by row
lemma row_7013 : Row 7013 ((1222079303447 : ℝ) / 500000000000) ((2444158607793 : ℝ) / 1000000000000) ((2726301349 : ℝ) / 1250000000) ((21810410993 : ℝ) / 10000000000) ((3542208339 : ℝ) / 400000000) ((5534700531 : ℝ) / 625000000) := by row
lemma row_7019 : Row 7019 ((1222150599611 : ℝ) / 500000000000) ((1222150600061 : ℝ) / 500000000000) ((21811376457 : ℝ) / 10000000000) ((10905688329 : ℝ) / 5000000000) ((88563760357 : ℝ) / 10000000000) ((44281880189 : ℝ) / 5000000000) := by row
lemma row_7027 : Row 7027 ((2444443669659 : ℝ) / 1000000000000) ((15277772941 : ℝ) / 6250000000) ((21812662583 : ℝ) / 10000000000) ((42602857 : ℝ) / 19531250) ((88575151501 : ℝ) / 10000000000) ((44287575761 : ℝ) / 5000000000) := by row
lemma row_7039 : Row 7039 ((1222292988949 : ℝ) / 500000000000) ((6111464947 : ℝ) / 2500000000) ((21814588719 : ℝ) / 10000000000) ((545364723 : ℝ) / 250000000) ((44296106963 : ℝ) / 5000000000) ((88592213947 : ℝ) / 10000000000) := by row
lemma row_7043 : Row 7043 ((611182010883 : ℝ) / 250000000000) ((488945608887 : ℝ) / 200000000000) ((42607871 : ℝ) / 19531250) ((21815230153 : ℝ) / 10000000000) ((88597894937 : ℝ) / 10000000000) ((44298947479 : ℝ) / 5000000000) := by row
lemma row_7057 : Row 7057 ((2444870028481 : ℝ) / 1000000000000) ((488974005877 : ℝ) / 200000000000) ((10908735541 : ℝ) / 5000000000) ((21817471283 : ℝ) / 10000000000) ((886177531 : ℝ) / 100000000) ((88617753121 : ℝ) / 10000000000) := by row
lemma row_7069 : Row 7069 ((1222505865877 : ℝ) / 500000000000) ((2445011732659 : ℝ) / 1000000000000) ((5454847029 : ℝ) / 2500000000) ((21819388317 : ℝ) / 10000000000) ((88634743051 : ℝ) / 10000000000) ((2769835721 : ℝ) / 312500000) := by row
lemma row_7079 : Row 7079 ((1222576597239 : ℝ) / 500000000000) ((305644149423 : ℝ) / 125000000000) ((136381143 : ℝ) / 62500000) ((21820983081 : ℝ) / 10000000000) ((88648879327 : ℝ) / 10000000000) ((22162219837 : ℝ) / 2500000000) := by row
lemma row_7103 : Row 7103 ((305661807171 : ℝ) / 125000000000) ((97811778331 : ℝ) / 40000000000) ((21824800107 : ℝ) / 10000000000) ((5456200077 : ℝ) / 2500000000) ((88682725079 : ℝ) / 10000000000) ((886827251 : ℝ) / 100000000) := by row
lemma row_7109 : Row 7109 ((2445435242951 : ℝ) / 1000000000000) ((2445435243859 : ℝ) / 1000000000000) ((5456438043 : ℝ) / 2500000000) ((21825752373 : ℝ) / 10000000000) ((88691168649 : ℝ) / 10000000000) ((8869116867 : ℝ) / 1000000000) := by row
lemma row_7121 : Row 7121 ((2445575909711 : ℝ) / 1000000000000) ((122278795531 : ℝ) / 50000000000) ((21827653621 : ℝ) / 10000000000) ((10913826911 : ℝ) / 5000000000) ((88708034429 : ℝ) / 10000000000) ((1774160689 : ℝ) / 200000000) := by row
lemma row_7127 : Row 7127 ((97828653577 : ℝ) / 40000000000) ((489143268067 : ℝ) / 200000000000) ((21828603009 : ℝ) / 10000000000) ((2182860321 : ℝ) / 1000000000) ((17743291333 : ℝ) / 2000000000) ((44358228343 : ℝ) / 5000000000) := by row
lemma row_7129 : Row 7129 ((611464162729 : ℝ) / 250000000000) ((2445856651827 : ℝ) / 1000000000000) ((10914459637 : ℝ) / 5000000000) ((873156779 : ℝ) / 400000000) ((88719262501 : ℝ) / 10000000000) ((44359631261 : ℝ) / 5000000000) := by row
lemma row_7151 : Row 7151 ((2445996923043 : ℝ) / 1000000000000) ((489199384791 : ℝ) / 200000000000) ((2729048961 : ℝ) / 1250000000) ((21832391889 : ℝ) / 10000000000) ((1775001497 : ℝ) / 200000000) ((88750074871 : ℝ) / 10000000000) := by row
lemma row_7159 : Row 7159 ((305767095453 : ℝ) / 125000000000) ((2446136764537 : ℝ) / 1000000000000) ((10916825719 : ℝ) / 5000000000) ((21833651639 : ℝ) / 10000000000) ((88761255843 : ℝ) / 10000000000) ((11095156983 : ℝ) / 1250000000) := by row
lemma row_7177 : Row 7177 ((2446276447937 : ℝ) / 1000000000000) ((2446276448851 : ℝ) / 1000000000000) ((21836480157 : ℝ) / 10000000000) ((10918240179 : ℝ) / 5000000000) ((11098295933 : ℝ) / 1250000000) ((17757273497 : ℝ) / 2000000000) := by row
lemma row_7187 : Row 7187 ((15290098637 : ℝ) / 6250000000) ((489283156567 : ℝ) / 200000000000) ((21838048259 : ℝ) / 10000000000) ((1091902423 : ℝ) / 500000000) ((22200072791 : ℝ) / 2500000000) ((17760058237 : ℝ) / 2000000000) := by row
lemma row_7193 : Row 7193 ((1223277461017 : ℝ) / 500000000000) ((48931098459 : ℝ) / 20000000000) ((5459746989 : ℝ) / 2500000000) ((21838988157 : ℝ) / 10000000000) ((11101079511 : ℝ) / 1250000000) ((88808636109 : ℝ) / 10000000000) := by row
lemma row_7207 : Row 7207 ((489338789217 : ℝ) / 200000000000) ((1223346973501 : ℝ) / 500000000000) ((10920588597 : ℝ) / 5000000000) ((4368235479 : ℝ) / 2000000000) ((88828080539 : ℝ) / 10000000000) ((1110351007 : ℝ) / 125000000) := by row
lemma row_7211 : Row 7211 ((1223416350037 : ℝ) / 500000000000) ((38231760953 : ℝ) / 15625000000) ((21841801821 : ℝ) / 10000000000) ((10920901011 : ℝ) / 5000000000) ((88833629159 : ℝ) / 10000000000) ((4441681459 : ℝ) / 500000000) := by row
lemma row_7213 : Row 7213 ((489394275419 : ℝ) / 200000000000) ((1223485689007 : ℝ) / 500000000000) ((2184211399 : ℝ) / 1000000000) ((21842114191 : ℝ) / 10000000000) ((17767280463 : ℝ) / 2000000000) ((2776137573 : ℝ) / 312500000) := by row
lemma row_7219 : Row 7219 ((152944375979 : ℝ) / 62500000000) ((305888752073 : ℝ) / 125000000000) ((21843049921 : ℝ) / 10000000000) ((10921525061 : ℝ) / 5000000000) ((88844717171 : ℝ) / 10000000000) ((11105589649 : ℝ) / 1250000000) := by row
lemma row_7229 : Row 7229 ((489449707801 : ℝ) / 200000000000) ((1223624269963 : ℝ) / 500000000000) ((21844607883 : ℝ) / 10000000000) ((5461152021 : ℝ) / 2500000000) ((1110731999 : ℝ) / 125000000) ((88858559941 : ℝ) / 10000000000) := by row
lemma row_7237 : Row 7237 ((611846717681 : ℝ) / 250000000000) ((1223693435823 : ℝ) / 500000000000) ((21845852527 : ℝ) / 10000000000) ((2730731591 : ℝ) / 1250000000) ((44434810169 : ℝ) / 5000000000) ((88869620359 : ℝ) / 10000000000) := by row
lemma row_7243 : Row 7243 ((2447525049527 : ℝ) / 1000000000000) ((48950501009 : ℝ) / 20000000000) ((10923392503 : ℝ) / 5000000000) ((21846785207 : ℝ) / 10000000000) ((88877907631 : ℝ) / 10000000000) ((22219476913 : ℝ) / 2500000000) := by row
lemma row_7247 : Row 7247 ((305957889233 : ℝ) / 125000000000) ((611915778697 : ℝ) / 250000000000) ((10923703091 : ℝ) / 5000000000) ((21847406383 : ℝ) / 10000000000) ((88883428681 : ℝ) / 10000000000) ((44441714351 : ℝ) / 5000000000) := by row
lemma row_7253 : Row 7253 ((2447801101997 : ℝ) / 1000000000000) ((1223900551461 : ℝ) / 500000000000) ((2184833723 : ℝ) / 1000000000) ((21848337431 : ℝ) / 10000000000) ((88891704543 : ℝ) / 10000000000) ((22222926141 : ℝ) / 2500000000) := by row
lemma row_7283 : Row 7283 ((122396948799 : ℝ) / 50000000000) ((1223969488453 : ℝ) / 500000000000) ((4370595931 : ℝ) / 2000000000) ((1365811241 : ℝ) / 625000000) ((11116622679 : ℝ) / 1250000000) ((88932981453 : ℝ) / 10000000000) := by row
lemma row_7297 : Row 7297 ((489615256407 : ℝ) / 200000000000) ((1224038141481 : ℝ) / 500000000000) ((4371027769 : ℝ) / 2000000000) ((10927569523 : ℝ) / 5000000000) ((88952185827 : ℝ) / 10000000000) ((11119023231 : ℝ) / 1250000000) := by row
lemma row_7307 : Row 7307 ((489642664931 : ℝ) / 200000000000) ((2448213325583 : ℝ) / 1000000000000) ((4371335661 : ℝ) / 2000000000) ((10928339253 : ℝ) / 5000000000) ((88965880707 : ℝ) / 10000000000) ((11120735091 : ℝ) / 1250000000) := by row
lemma row_7309 : Row 7309 ((97934007189 : ℝ) / 40000000000) ((1224175090327 : ℝ) / 500000000000) ((4371397183 : ℝ) / 2000000000) ((5464246529 : ℝ) / 2500000000) ((44484308717 : ℝ) / 5000000000) ((17793723491 : ℝ) / 2000000000) := by row
lemma row_7321 : Row 7321 ((2448486997347 : ℝ) / 1000000000000) ((2448486998277 : ℝ) / 1000000000000) ((4371765923 : ℝ) / 2000000000) ((2732353727 : ℝ) / 1250000000) ((44492511043 : ℝ) / 5000000000) ((88985022107 : ℝ) / 10000000000) := by row
lemma row_7331 : Row 7331 ((612155897677 : ℝ) / 250000000000) ((2448623591639 : ℝ) / 1000000000000) ((4372072693 : ℝ) / 2000000000) ((10930181833 : ℝ) / 5000000000) ((44499336051 : ℝ) / 5000000000) ((88998672123 : ℝ) / 10000000000) := by row
lemma row_7333 : Row 7333 ((1224379998873 : ℝ) / 500000000000) ((1224379999339 : ℝ) / 500000000000) ((5465167489 : ℝ) / 2500000000) ((21860670157 : ℝ) / 10000000000) ((8900139987 : ℝ) / 1000000000) ((89001399891 : ℝ) / 10000000000) := by row
lemma row_7349 : Row 7349 ((122444818379 : ℝ) / 50000000000) ((2448896368513 : ℝ) / 1000000000000) ((21863118539 : ℝ) / 10000000000) ((1093155937 : ℝ) / 500000000) ((3560927811 : ℝ) / 400000000) ((2781974853 : ℝ) / 312500000) := by row
lemma row_7351 : Row 7351 ((489806488103 : ℝ) / 200000000000) ((2449032441449 : ℝ) / 1000000000000) ((4372684839 : ℝ) / 2000000000) ((5465856099 : ℝ) / 2500000000) ((89025916363 : ℝ) / 10000000000) ((2782059887 : ℝ) / 312500000) := by row
lemma row_7369 : Row 7369 ((612292119107 : ℝ) / 250000000000) ((2449168477363 : ℝ) / 1000000000000) ((21866170943 : ℝ) / 10000000000) ((2733271393 : ℝ) / 1250000000) ((89050372897 : ℝ) / 10000000000) ((44525186459 : ℝ) / 5000000000) := by row
lemma row_7393 : Row 7393 ((2449304180051 : ℝ) / 1000000000000) ((2449304180987 : ℝ) / 1000000000000) ((21869821687 : ℝ) / 10000000000) ((341715967 : ℝ) / 156250000) ((17816577769 : ℝ) / 2000000000) ((44541444433 : ℝ) / 5000000000) := by row
lemma row_7411 : Row 7411 ((2449439443137 : ℝ) / 1000000000000) ((1224719722037 : ℝ) / 500000000000) ((4374510221 : ℝ) / 2000000000) ((10936275653 : ℝ) / 5000000000) ((89107206609 : ℝ) / 10000000000) ((8910720663 : ℝ) / 1000000000) := by row
lemma row_7417 : Row 7417 ((2449574377693 : ℝ) / 1000000000000) ((2449574378631 : ℝ) / 1000000000000) ((21873459273 : ℝ) / 10000000000) ((10936729737 : ℝ) / 5000000000) ((89115299407 : ℝ) / 10000000000) ((22278824857 : ℝ) / 2500000000) := by row
lemma row_7433 : Row 7433 ((1224854601547 : ℝ) / 500000000000) ((2449709204033 : ℝ) / 1000000000000) ((4375175413 : ℝ) / 2000000000) ((10937938633 : ℝ) / 5000000000) ((89136848237 : ℝ) / 10000000000) ((44568424129 : ℝ) / 5000000000) := by row
lemma row_7451 : Row 7451 ((1224921869137 : ℝ) / 500000000000) ((1224921869607 : ℝ) / 500000000000) ((5469647543 : ℝ) / 2500000000) ((21878590373 : ℝ) / 10000000000) ((17832207059 : ℝ) / 2000000000) ((22290258829 : ℝ) / 2500000000) := by row
lemma row_7457 : Row 7457 ((2449977948447 : ℝ) / 1000000000000) ((612494487347 : ℝ) / 250000000000) ((21879492921 : ℝ) / 10000000000) ((10939746561 : ℝ) / 5000000000) ((17833816933 : ℝ) / 2000000000) ((44584542343 : ℝ) / 5000000000) := by row
lemma row_7459 : Row 7459 ((306264006329 : ℝ) / 125000000000) ((1225056025787 : ℝ) / 500000000000) ((10939896829 : ℝ) / 5000000000) ((21879793859 : ℝ) / 10000000000) ((89171766349 : ℝ) / 10000000000) ((8917176637 : ℝ) / 1000000000) := by row
lemma row_7477 : Row 7477 ((122512305843 : ℝ) / 50000000000) ((2450246117803 : ℝ) / 1000000000000) ((10941248131 : ℝ) / 5000000000) ((21882496463 : ℝ) / 10000000000) ((89195869199 : ℝ) / 10000000000) ((4459793461 : ℝ) / 500000000) := by row
lemma row_7481 : Row 7481 ((122518993017 : ℝ) / 50000000000) ((612594965321 : ℝ) / 250000000000) ((10941547929 : ℝ) / 5000000000) ((21883096059 : ℝ) / 10000000000) ((22300304377 : ℝ) / 2500000000) ((89201217529 : ℝ) / 10000000000) := by row
lemma row_7487 : Row 7487 ((612628383077 : ℝ) / 250000000000) ((2450513533253 : ℝ) / 1000000000000) ((21883994583 : ℝ) / 10000000000) ((683874837 : ℝ) / 312500000) ((22302308653 : ℝ) / 2500000000) ((89209234633 : ℝ) / 10000000000) := by row
lemma row_7489 : Row 7489 ((2450647097153 : ℝ) / 1000000000000) ((2450647098099 : ℝ) / 1000000000000) ((21884293981 : ℝ) / 10000000000) ((10942147091 : ℝ) / 5000000000) ((5575744097 : ℝ) / 625000000) ((89211905573 : ℝ) / 10000000000) := by row
lemma row_7499 : Row 7499 ((2450780626329 : ℝ) / 1000000000000) ((612695156819 : ℝ) / 250000000000) ((10942894817 : ℝ) / 5000000000) ((4377157967 : ℝ) / 2000000000) ((89225249563 : ℝ) / 10000000000) ((5576578099 : ℝ) / 625000000) := by row
lemma row_7507 : Row 7507 ((1225456988721 : ℝ) / 500000000000) ((245091397839 : ℝ) / 100000000000) ((21886984561 : ℝ) / 10000000000) ((10943492381 : ℝ) / 5000000000) ((17847182393 : ℝ) / 2000000000) ((44617955993 : ℝ) / 5000000000) := by row
lemma row_7517 : Row 7517 ((1225523593223 : ℝ) / 500000000000) ((490209437479 : ℝ) / 200000000000) ((2188847623 : ℝ) / 1000000000) ((21888476431 : ℝ) / 10000000000) ((89249224001 : ℝ) / 10000000000) ((44624612011 : ℝ) / 5000000000) := by row
lemma row_7523 : Row 7523 ((3829969091 : ℝ) / 1562500000) ((245118021919 : ℝ) / 100000000000) ((21889370173 : ℝ) / 10000000000) ((10944685187 : ℝ) / 5000000000) ((3570288109 : ℝ) / 400000000) ((44628601373 : ℝ) / 5000000000) := by row
lemma row_7529 : Row 7529 ((1225656571967 : ℝ) / 500000000000) ((490262628977 : ℝ) / 200000000000) ((21890263323 : ℝ) / 10000000000) ((5472565881 : ℝ) / 2500000000) ((5579073443 : ℝ) / 625000000) ((89265175109 : ℝ) / 10000000000) := by row
lemma row_7537 : Row 7537 ((2451445963697 : ℝ) / 1000000000000) ((2451445964649 : ℝ) / 1000000000000) ((21891452959 : ℝ) / 10000000000) ((547286329 : ℝ) / 250000000) ((22318948757 : ℝ) / 2500000000) ((89275795049 : ℝ) / 10000000000) := by row
lemma row_7541 : Row 7541 ((2451578642481 : ℝ) / 1000000000000) ((1225789321717 : ℝ) / 500000000000) ((21892047251 : ℝ) / 10000000000) ((5473011863 : ℝ) / 2500000000) ((22320275193 : ℝ) / 2500000000) ((89281100793 : ℝ) / 10000000000) := by row
lemma row_7547 : Row 7547 ((306463906361 : ℝ) / 125000000000) ((1225855625921 : ℝ) / 500000000000) ((21892938031 : ℝ) / 10000000000) ((2736617279 : ℝ) / 1250000000) ((2790282941 : ℝ) / 312500000) ((89289054133 : ℝ) / 10000000000) := by row
lemma row_7549 : Row 7549 ((2451843753869 : ℝ) / 1000000000000) ((306480469353 : ℝ) / 125000000000) ((21893234783 : ℝ) / 10000000000) ((2736654373 : ℝ) / 1250000000) ((89291703821 : ℝ) / 10000000000) ((44645851921 : ℝ) / 5000000000) := by row
lemma row_7559 : Row 7559 ((490395244349 : ℝ) / 200000000000) ((2451976222701 : ℝ) / 1000000000000) ((1368419827 : ℝ) / 625000000) ((21894717433 : ℝ) / 10000000000) ((44652470921 : ℝ) / 5000000000) ((89304941863 : ℝ) / 10000000000) := by row
lemma row_7561 : Row 7561 ((306513564297 : ℝ) / 125000000000) ((2452108515333 : ℝ) / 1000000000000) ((1094750673 : ℝ) / 500000000) ((21895013661 : ℝ) / 10000000000) ((17861517469 : ℝ) / 2000000000) ((44653793683 : ℝ) / 5000000000) := by row
lemma row_7573 : Row 7573 ((2452240772013 : ℝ) / 1000000000000) ((2452240772971 : ℝ) / 1000000000000) ((21896789001 : ℝ) / 10000000000) ((10948394601 : ℝ) / 5000000000) ((89323445681 : ℝ) / 10000000000) ((44661722851 : ℝ) / 5000000000) := by row
lemma row_7577 : Row 7577 ((1226186410039 : ℝ) / 500000000000) ((2452372821037 : ℝ) / 1000000000000) ((21897380153 : ℝ) / 10000000000) ((10948690177 : ℝ) / 5000000000) ((89328726209 : ℝ) / 10000000000) ((8932872623 : ℝ) / 1000000000) := by row
lemma row_7583 : Row 7583 ((2452504798433 : ℝ) / 1000000000000) ((2452504799393 : ℝ) / 1000000000000) ((2189826623 : ℝ) / 1000000000) ((21898266431 : ℝ) / 10000000000) ((89336641777 : ℝ) / 10000000000) ((44668320899 : ℝ) / 5000000000) := by row
lemma row_7589 : Row 7589 ((2452636672361 : ℝ) / 1000000000000) ((1226318336661 : ℝ) / 500000000000) ((21899151529 : ℝ) / 10000000000) ((2189915173 : ℝ) / 1000000000) ((22336137771 : ℝ) / 2500000000) ((17868910221 : ℝ) / 2000000000) := by row
lemma row_7591 : Row 7591 ((2452768442027 : ℝ) / 1000000000000) ((2452768442989 : ℝ) / 1000000000000) ((4379889291 : ℝ) / 2000000000) ((171089427 : ℝ) / 78125000) ((8934718613 : ℝ) / 1000000000) ((89347186151 : ℝ) / 10000000000) := by row
lemma row_7603 : Row 7603 ((153306261061 : ℝ) / 62500000000) ((2452900177939 : ℝ) / 1000000000000) ((21901214201 : ℝ) / 10000000000) ((10950607201 : ℝ) / 5000000000) ((44681490921 : ℝ) / 5000000000) ((89362981863 : ℝ) / 10000000000) := by row
lemma row_7607 : Row 7607 ((613257926001 : ℝ) / 250000000000) ((306628963121 : ℝ) / 125000000000) ((21901802761 : ℝ) / 10000000000) ((10950901481 : ℝ) / 5000000000) ((89368241539 : ℝ) / 10000000000) ((2234206039 : ℝ) / 250000000) := by row
lemma row_7621 : Row 7621 ((2453163161871 : ℝ) / 1000000000000) ((613290790709 : ℝ) / 250000000000) ((5475965003 : ℝ) / 2500000000) ((21903860213 : ℝ) / 10000000000) ((44693314363 : ℝ) / 5000000000) ((89386628747 : ℝ) / 10000000000) := by row
lemma row_7639 : Row 7639 ((1226647189123 : ℝ) / 500000000000) ((613323594803 : ℝ) / 250000000000) ((5476624721 : ℝ) / 2500000000) ((4381299817 : ℝ) / 2000000000) ((3576408793 : ℝ) / 400000000) ((44705109923 : ℝ) / 5000000000) := by row
lemma row_7643 : Row 7643 ((306678160679 : ℝ) / 125000000000) ((2453425286399 : ℝ) / 1000000000000) ((21907084361 : ℝ) / 10000000000) ((10953542281 : ℝ) / 5000000000) ((44707727371 : ℝ) / 5000000000) ((89415454763 : ℝ) / 10000000000) := by row
lemma row_7649 : Row 7649 ((2453556124107 : ℝ) / 1000000000000) ((98142245003 : ℝ) / 40000000000) ((21907961939 : ℝ) / 10000000000) ((1095398107 : ℝ) / 500000000) ((89423301983 : ℝ) / 10000000000) ((22355825501 : ℝ) / 2500000000) := by row
lemma row_7669 : Row 7669 ((49073737203 : ℝ) / 20000000000) ((2453686861119 : ℝ) / 1000000000000) ((10955440839 : ℝ) / 5000000000) ((21910881879 : ℝ) / 10000000000) ((89449415067 : ℝ) / 10000000000) ((5590588443 : ℝ) / 625000000) := by row
lemma row_7673 : Row 7673 ((2453817255247 : ℝ) / 1000000000000) ((2453817256217 : ℝ) / 1000000000000) ((2191146461 : ℝ) / 1000000000) ((21911464811 : ℝ) / 10000000000) ((89454629511 : ℝ) / 10000000000) ((22363657383 : ℝ) / 2500000000) := by row
lemma row_7681 : Row 7681 ((76685861949 : ℝ) / 31250000000) ((2453947583339 : ℝ) / 1000000000000) ((21912629461 : ℝ) / 10000000000) ((10956314831 : ℝ) / 5000000000) ((89465050249 : ℝ) / 10000000000) ((8946505027 : ℝ) / 1000000000) := by row
lemma row_7687 : Row 7687 ((2454077773749 : ℝ) / 1000000000000) ((2454077774721 : ℝ) / 1000000000000) ((10956751107 : ℝ) / 5000000000) ((4382700483 : ℝ) / 2000000000) ((89472858683 : ℝ) / 10000000000) ((5592053669 : ℝ) / 625000000) := by row
lemma row_7691 : Row 7691 ((245420786351 : ℝ) / 100000000000) ((2454207864483 : ℝ) / 1000000000000) ((21914083629 : ℝ) / 10000000000) ((2191408383 : ℝ) / 1000000000) ((2236951523 : ℝ) / 250000000) ((89478060941 : ℝ) / 10000000000) := by row
lemma row_7699 : Row 7699 ((2454337885613 : ℝ) / 1000000000000) ((2454337886587 : ℝ) / 1000000000000) ((21915245451 : ℝ) / 10000000000) ((5478811413 : ℝ) / 2500000000) ((44744228641 : ℝ) / 5000000000) ((89488457303 : ℝ) / 10000000000) := by row
lemma row_7703 : Row 7703 ((2454467772611 : ℝ) / 1000000000000) ((1227233886793 : ℝ) / 500000000000) ((21915825859 : ℝ) / 10000000000) ((1095791303 : ℝ) / 500000000) ((89493651413 : ℝ) / 10000000000) ((44746825717 : ℝ) / 5000000000) := by row
lemma row_7717 : Row 7717 ((2454597592161 : ℝ) / 1000000000000) ((2454597593137 : ℝ) / 1000000000000) ((21917854651 : ℝ) / 10000000000) ((5479463713 : ℝ) / 2500000000) ((44755904827 : ℝ) / 5000000000) ((3580472387 : ℝ) / 400000000) := by row
lemma row_7723 : Row 7723 ((613681794049 : ℝ) / 250000000000) ((2454727177173 : ℝ) / 1000000000000) ((21918722881 : ℝ) / 10000000000) ((10959361541 : ℝ) / 5000000000) ((3580783267 : ℝ) / 400000000) ((174842933 : ℝ) / 19531250) := by row
lemma row_7727 : Row 7727 ((2454856659557 : ℝ) / 1000000000000) ((490971332107 : ℝ) / 200000000000) ((5479825321 : ℝ) / 2500000000) ((4383860297 : ℝ) / 2000000000) ((89524759669 : ℝ) / 10000000000) ((8952475969 : ℝ) / 1000000000) := by row
lemma row_7741 : Row 7741 ((2454986075889 : ℝ) / 1000000000000) ((613746519217 : ℝ) / 250000000000) ((10960661539 : ℝ) / 5000000000) ((21921323279 : ℝ) / 10000000000) ((44771430781 : ℝ) / 5000000000) ((89542861583 : ℝ) / 10000000000) := by row
lemma row_7753 : Row 7753 ((491023051633 : ℝ) / 200000000000) ((491023051829 : ℝ) / 200000000000) ((5480763203 : ℝ) / 2500000000) ((21923053013 : ℝ) / 10000000000) ((11194793929 : ℝ) / 1250000000) ((89558351453 : ℝ) / 10000000000) := by row
lemma row_7757 : Row 7757 ((1227622120247 : ℝ) / 500000000000) ((98209769659 : ℝ) / 40000000000) ((21923628729 : ℝ) / 10000000000) ((2192362893 : ℝ) / 1000000000) ((44781754697 : ℝ) / 5000000000) ((17912701883 : ℝ) / 2000000000) := by row
lemma row_7759 : Row 7759 ((2455373156311 : ℝ) / 1000000000000) ((2455373157293 : ℝ) / 1000000000000) ((21923916563 : ℝ) / 10000000000) ((5480979191 : ℝ) / 2500000000) ((44783043689 : ℝ) / 5000000000) ((89566087399 : ℝ) / 10000000000) := by row
lemma row_7789 : Row 7789 ((1227751019449 : ℝ) / 500000000000) ((2455502039881 : ℝ) / 1000000000000) ((2192822421 : ℝ) / 1000000000) ((21928224411 : ℝ) / 10000000000) ((89604677599 : ℝ) / 10000000000) ((4480233881 : ℝ) / 500000000) := by row
lemma row_7793 : Row 7793 ((2455630425083 : ℝ) / 1000000000000) ((2455630426067 : ℝ) / 1000000000000) ((2192879717 : ℝ) / 1000000000) ((21928797371 : ℝ) / 10000000000) ((5600613233 : ℝ) / 625000000) ((89609811749 : ℝ) / 10000000000) := by row
lemma row_7817 : Row 7817 ((245575874537 : ℝ) / 100000000000) ((491151749271 : ℝ) / 200000000000) ((10966114037 : ℝ) / 5000000000) ((877289131 : ℝ) / 400000000) ((11205070159 : ℝ) / 1250000000) ((89640561293 : ℝ) / 10000000000) := by row
lemma row_7823 : Row 7823 ((613971667921 : ℝ) / 250000000000) ((245588667267 : ℝ) / 100000000000) ((21933083971 : ℝ) / 10000000000) ((5483271043 : ℝ) / 2500000000) ((44824116953 : ℝ) / 5000000000) ((89648233927 : ℝ) / 10000000000) := by row
lemma row_7829 : Row 7829 ((1228007249941 : ℝ) / 500000000000) ((2456014500869 : ℝ) / 1000000000000) ((10966969569 : ℝ) / 5000000000) ((21933939339 : ℝ) / 10000000000) ((89655900659 : ℝ) / 10000000000) ((2241397517 : ℝ) / 250000000) := by row
lemma row_7841 : Row 7841 ((491228446023 : ℝ) / 200000000000) ((2456142231103 : ℝ) / 1000000000000) ((21935647289 : ℝ) / 10000000000) ((2193564749 : ℝ) / 1000000000) ((11208902069 : ℝ) / 1250000000) ((89671216573 : ℝ) / 10000000000) := by row
lemma row_7853 : Row 7853 ((614067441217 : ℝ) / 250000000000) ((2456269765857 : ℝ) / 1000000000000) ((21937352537 : ℝ) / 10000000000) ((10968676369 : ℝ) / 5000000000) ((89686509023 : ℝ) / 10000000000) ((22421627261 : ℝ) / 2500000000) := by row
lemma row_7867 : Row 7867 ((1228198552369 : ℝ) / 500000000000) ((38381204777 : ℝ) / 15625000000) ((21939338337 : ℝ) / 10000000000) ((10969669269 : ℝ) / 5000000000) ((89704320733 : ℝ) / 10000000000) ((44852160377 : ℝ) / 5000000000) := by row
lemma row_7873 : Row 7873 ((491304843599 : ℝ) / 200000000000) ((1228262109493 : ℝ) / 500000000000) ((685630881 : ℝ) / 312500000) ((21940188393 : ℝ) / 10000000000) ((89711944621 : ℝ) / 10000000000) ((44855972321 : ℝ) / 5000000000) := by row
lemma row_7877 : Row 7877 ((122832561719 : ℝ) / 50000000000) ((614162808843 : ℝ) / 250000000000) ((10970377181 : ℝ) / 5000000000) ((21940754563 : ℝ) / 10000000000) ((89717023987 : ℝ) / 10000000000) ((11214628001 : ℝ) / 1250000000) := by row
lemma row_7879 : Row 7879 ((491355637253 : ℝ) / 200000000000) ((1228389093629 : ℝ) / 500000000000) ((21941037327 : ℝ) / 10000000000) ((2742629691 : ℝ) / 1250000000) ((44859781351 : ℝ) / 5000000000) ((89719562723 : ℝ) / 10000000000) := by row
lemma row_7883 : Row 7883 ((614226276481 : ℝ) / 250000000000) ((1228452553459 : ℝ) / 500000000000) ((10970801509 : ℝ) / 5000000000) ((21941603219 : ℝ) / 10000000000) ((448623191 : ℝ) / 50000000) ((89724638221 : ℝ) / 10000000000) := by row
lemma row_7901 : Row 7901 ((1228515980591 : ℝ) / 500000000000) ((2457031962177 : ℝ) / 1000000000000) ((4388828937 : ℝ) / 2000000000) ((10972072443 : ℝ) / 5000000000) ((89747446117 : ℝ) / 10000000000) ((44873723069 : ℝ) / 5000000000) := by row
lemma row_7907 : Row 7907 ((2457158527439 : ℝ) / 1000000000000) ((491431705687 : ℝ) / 200000000000) ((10972495239 : ℝ) / 5000000000) ((21944990679 : ℝ) / 10000000000) ((8975503721 : ℝ) / 1000000000) ((89755037231 : ℝ) / 10000000000) := by row
lemma row_7919 : Row 7919 ((491456999531 : ℝ) / 200000000000) ((614321249663 : ℝ) / 250000000000) ((877867197 : ℝ) / 400000000) ((10973340063 : ℝ) / 5000000000) ((22442550533 : ℝ) / 2500000000) ((89770202153 : ℝ) / 10000000000) := by row
lemma row_7927 : Row 7927 ((98296451049 : ℝ) / 40000000000) ((2457411277223 : ℝ) / 1000000000000) ((21947804643 : ℝ) / 10000000000) ((5486951211 : ℝ) / 2500000000) ((44890149659 : ℝ) / 5000000000) ((89780299339 : ℝ) / 10000000000) := by row
lemma row_7933 : Row 7933 ((1228768713677 : ℝ) / 500000000000) ((2457537428353 : ℝ) / 1000000000000) ((10974323677 : ℝ) / 5000000000) ((4389729511 : ℝ) / 2000000000) ((89787865523 : ℝ) / 10000000000) ((11223483193 : ℝ) / 1250000000) := by row
lemma row_7937 : Row 7937 ((245766348307 : ℝ) / 100000000000) ((245766348407 : ℝ) / 100000000000) ((342956387 : ℝ) / 156250000) ((21949208969 : ℝ) / 10000000000) ((1122411331 : ℝ) / 125000000) ((89792906501 : ℝ) / 10000000000) := by row
lemma row_7949 : Row 7949 ((1228894737629 : ℝ) / 500000000000) ((2457789476259 : ℝ) / 1000000000000) ((10975445563 : ℝ) / 5000000000) ((21950891327 : ℝ) / 10000000000) ((718464113 : ℝ) / 80000000) ((44904007073 : ℝ) / 5000000000) := by row
lemma row_7951 : Row 7951 ((491583055449 : ℝ) / 200000000000) ((2457915278247 : ℝ) / 1000000000000) ((5487792811 : ℝ) / 2500000000) ((4390234289 : ℝ) / 2000000000) ((89810529849 : ℝ) / 10000000000) ((8981052987 : ℝ) / 1000000000) := by row
lemma row_7963 : Row 7963 ((614510261897 : ℝ) / 250000000000) ((2458041048591 : ℝ) / 1000000000000) ((2744106289 : ℝ) / 1250000000) ((21952850513 : ℝ) / 10000000000) ((2807050341 : ℝ) / 312500000) ((89825610933 : ℝ) / 10000000000) := by row
lemma row_7993 : Row 7993 ((2458166628399 : ℝ) / 1000000000000) ((2458166629403 : ℝ) / 1000000000000) ((21957035709 : ℝ) / 10000000000) ((2195703591 : ℝ) / 1000000000) ((44931607183 : ℝ) / 5000000000) ((89863214387 : ℝ) / 10000000000) := by row
lemma row_8009 : Row 8009 ((2458291737869 : ℝ) / 1000000000000) ((1229145869437 : ℝ) / 500000000000) ((21959260789 : ℝ) / 10000000000) ((2195926099 : ℝ) / 1000000000) ((89883211873 : ℝ) / 10000000000) ((44941605947 : ℝ) / 5000000000) := by row
lemma row_8011 : Row 8011 ((1229208298701 : ℝ) / 500000000000) ((307302074801 : ℝ) / 125000000000) ((1372471161 : ℝ) / 625000000) ((21959538777 : ℝ) / 10000000000) ((5617856797 : ℝ) / 625000000) ((89885708773 : ℝ) / 10000000000) := by row
lemma row_8017 : Row 8017 ((2458541425763 : ℝ) / 1000000000000) ((245854142677 : ℝ) / 100000000000) ((21960371477 : ℝ) / 10000000000) ((10980185839 : ℝ) / 5000000000) ((1797863913 : ℝ) / 200000000) ((89893195671 : ℝ) / 10000000000) := by row
lemma row_8039 : Row 8039 ((2458666160701 : ℝ) / 1000000000000) ((2458666161709 : ℝ) / 1000000000000) ((2196341953 : ℝ) / 1000000000) ((21963419731 : ℝ) / 10000000000) ((89920599753 : ℝ) / 10000000000) ((44960299887 : ℝ) / 5000000000) := by row
lemma row_8053 : Row 8053 ((1229395277141 : ℝ) / 500000000000) ((2458790555291 : ℝ) / 1000000000000) ((21965354379 : ℝ) / 10000000000) ((1098267729 : ℝ) / 500000000) ((89937999707 : ℝ) / 10000000000) ((5621124983 : ℝ) / 625000000) := by row
lemma row_8059 : Row 8059 ((2458914731607 : ℝ) / 1000000000000) ((2458914732617 : ℝ) / 1000000000000) ((4393236491 : ℝ) / 2000000000) ((85805401 : ℝ) / 39062500) ((89945447573 : ℝ) / 10000000000) ((44972723797 : ℝ) / 5000000000) := by row
lemma row_8069 : Row 8069 ((2459038816481 : ℝ) / 1000000000000) ((614759704373 : ℝ) / 250000000000) ((10983780531 : ℝ) / 5000000000) ((21967561263 : ℝ) / 10000000000) ((5622365523 : ℝ) / 625000000) ((89957848389 : ℝ) / 10000000000) := by row
lemma row_8081 : Row 8081 ((98366509903 : ℝ) / 40000000000) ((2459162748587 : ℝ) / 1000000000000) ((21969212887 : ℝ) / 10000000000) ((686537909 : ℝ) / 312500000) ((22493177263 : ℝ) / 2500000000) ((89972709073 : ℝ) / 10000000000) := by row
lemma row_8087 : Row 8087 ((614821623659 : ℝ) / 250000000000) ((2459286495649 : ℝ) / 1000000000000) ((21970037777 : ℝ) / 10000000000) ((10985018989 : ℝ) / 5000000000) ((1124751639 : ℝ) / 125000000) ((89980131141 : ℝ) / 10000000000) := by row
lemma row_8089 : Row 8089 ((491882029977 : ℝ) / 200000000000) ((2459410150899 : ℝ) / 1000000000000) ((21970312589 : ℝ) / 10000000000) ((2197031279 : ℝ) / 1000000000) ((1124782549 : ℝ) / 125000000) ((89982603941 : ℝ) / 10000000000) := by row
lemma row_8093 : Row 8093 ((15372086091 : ℝ) / 6250000000) ((98381351023 : ℝ) / 40000000000) ((5492715497 : ℝ) / 2500000000) ((21970862189 : ℝ) / 10000000000) ((22496886921 : ℝ) / 2500000000) ((17997509541 : ℝ) / 2000000000) := by row
lemma row_8101 : Row 8101 ((2459657338133 : ℝ) / 1000000000000) ((2459657339149 : ℝ) / 1000000000000) ((549298997 : ℝ) / 250000000) ((21971960081 : ℝ) / 10000000000) ((5624839243 : ℝ) / 625000000) ((89997427909 : ℝ) / 10000000000) := by row
lemma row_8111 : Row 8111 ((2459780779683 : ℝ) / 1000000000000) ((24597807807 : ℝ) / 10000000000) ((2746666319 : ℝ) / 1250000000) ((21973330753 : ℝ) / 10000000000) ((9000976443 : ℝ) / 1000000000) ((90009764451 : ℝ) / 10000000000) := by row
lemma row_8117 : Row 8117 ((2459904069043 : ℝ) / 1000000000000) ((2459904070061 : ℝ) / 1000000000000) ((10987076027 : ℝ) / 5000000000) ((4394830451 : ℝ) / 2000000000) ((90017159057 : ℝ) / 10000000000) ((45008579539 : ℝ) / 5000000000) := by row
lemma row_8123 : Row 8123 ((615006816817 : ℝ) / 250000000000) ((2460027268287 : ℝ) / 1000000000000) ((10987486441 : ℝ) / 5000000000) ((21974973083 : ℝ) / 10000000000) ((4501227411 : ℝ) / 500000000) ((90024548241 : ℝ) / 10000000000) := by row
lemma row_8147 : Row 8147 ((1230075187247 : ℝ) / 500000000000) ((1230075187757 : ℝ) / 500000000000) ((21978249471 : ℝ) / 10000000000) ((2747281209 : ℝ) / 1250000000) ((90054050393 : ℝ) / 10000000000) ((45027025207 : ℝ) / 5000000000) := by row
lemma row_8161 : Row 8161 ((1230136559531 : ℝ) / 500000000000) ((2460273120083 : ℝ) / 1000000000000) ((4396031173 : ℝ) / 2000000000) ((10990078033 : ℝ) / 5000000000) ((22517804971 : ℝ) / 2500000000) ((18014243981 : ℝ) / 2000000000) := by row
lemma row_8167 : Row 8167 ((492079130613 : ℝ) / 200000000000) ((2460395654087 : ℝ) / 1000000000000) ((21980971779 : ℝ) / 10000000000) ((1099048599 : ℝ) / 500000000) ((90078569223 : ℝ) / 10000000000) ((22519642311 : ℝ) / 2500000000) := by row
lemma row_8171 : Row 8171 ((1230259048523 : ℝ) / 500000000000) ((2460518098069 : ℝ) / 1000000000000) ((2747689419 : ℝ) / 1250000000) ((21981515553 : ℝ) / 10000000000) ((90083465783 : ℝ) / 10000000000) ((22520866451 : ℝ) / 2500000000) := by row
lemma row_8179 : Row 8179 ((2460640481087 : ℝ) / 1000000000000) ((2460640482111 : ℝ) / 1000000000000) ((5495650403 : ℝ) / 2500000000) ((21982601813 : ℝ) / 10000000000) ((90093251717 : ℝ) / 10000000000) ((45046625869 : ℝ) / 5000000000) := by row
lemma row_8191 : Row 8191 ((1230381372711 : ℝ) / 500000000000) ((2460762746447 : ℝ) / 1000000000000) ((2198422879 : ℝ) / 1000000000) ((21984228991 : ℝ) / 10000000000) ((18021582537 : ℝ) / 2000000000) ((45053956353 : ℝ) / 5000000000) := by row
lemma row_8209 : Row 8209 ((2460884830637 : ℝ) / 1000000000000) ((2460884831663 : ℝ) / 1000000000000) ((21986664597 : ℝ) / 10000000000) ((10993332399 : ℝ) / 5000000000) ((90129863913 : ℝ) / 10000000000) ((45064931967 : ℝ) / 5000000000) := by row
lemma row_8219 : Row 8219 ((1230503324077 : ℝ) / 500000000000) ((2461006649181 : ℝ) / 1000000000000) ((21988015261 : ℝ) / 10000000000) ((10994007731 : ℝ) / 5000000000) ((90142038251 : ℝ) / 10000000000) ((352117337 : ℝ) / 39062500) := by row
lemma row_8221 : Row 8221 ((153820519841 : ℝ) / 62500000000) ((615282079621 : ℝ) / 250000000000) ((879531407 : ℝ) / 400000000) ((343566959 : ℝ) / 156250000) ((90144471341 : ℝ) / 10000000000) ((45072235681 : ℝ) / 5000000000) := by row
lemma row_8231 : Row 8231 ((2461249957159 : ℝ) / 1000000000000) ((615312489547 : ℝ) / 250000000000) ((439792673 : ℝ) / 200000000) ((21989633851 : ℝ) / 10000000000) ((90156627919 : ℝ) / 10000000000) ((4507831397 : ℝ) / 500000000) := by row
lemma row_8233 : Row 8233 ((2461371449079 : ℝ) / 1000000000000) ((2461371450109 : ℝ) / 1000000000000) ((21989903127 : ℝ) / 10000000000) ((687184479 : ℝ) / 312500000) ((45079528731 : ℝ) / 5000000000) ((90159057483 : ℝ) / 10000000000) := by row
lemma row_8237 : Row 8237 ((1230746455743 : ℝ) / 500000000000) ((2461492912517 : ℝ) / 1000000000000) ((10995220931 : ℝ) / 5000000000) ((21990442063 : ℝ) / 10000000000) ((90163914779 : ℝ) / 10000000000) ((225409787 : ℝ) / 25000000) := by row
lemma row_8243 : Row 8243 ((2461614314909 : ℝ) / 1000000000000) ((2461614315941 : ℝ) / 1000000000000) ((1099562471 : ℝ) / 500000000) ((21991249621 : ℝ) / 10000000000) ((90171196333 : ℝ) / 10000000000) ((45085598177 : ℝ) / 5000000000) := by row
lemma row_8263 : Row 8263 ((615433907491 : ℝ) / 250000000000) ((2461735630997 : ℝ) / 1000000000000) ((5498484143 : ℝ) / 2500000000) ((21993936773 : ℝ) / 10000000000) ((90195429957 : ℝ) / 10000000000) ((45097714989 : ℝ) / 5000000000) := by row
lemma row_8269 : Row 8269 ((307732081423 : ℝ) / 125000000000) ((1230928326209 : ℝ) / 500000000000) ((21994741309 : ℝ) / 10000000000) ((2199474151 : ℝ) / 1000000000) ((90202688607 : ℝ) / 10000000000) ((22550672157 : ℝ) / 2500000000) := by row
lemma row_8273 : Row 8273 ((2461977584991 : ℝ) / 1000000000000) ((1230988793013 : ℝ) / 500000000000) ((34367621 : ℝ) / 15625000) ((21995277641 : ℝ) / 10000000000) ((90207524781 : ℝ) / 10000000000) ((45103762401 : ℝ) / 5000000000) := by row
lemma row_8287 : Row 8287 ((1231049230063 : ℝ) / 500000000000) ((1231049230581 : ℝ) / 500000000000) ((21997151633 : ℝ) / 10000000000) ((10998575917 : ℝ) / 5000000000) ((45112216499 : ℝ) / 5000000000) ((90224433019 : ℝ) / 10000000000) := by row
lemma row_8291 : Row 8291 ((153888695691 : ℝ) / 62500000000) ((2462219132093 : ℝ) / 1000000000000) ((2199768647 : ℝ) / 1000000000) ((21997686671 : ℝ) / 10000000000) ((90229258671 : ℝ) / 10000000000) ((22557314673 : ℝ) / 2500000000) := by row
lemma row_8293 : Row 8293 ((307792467971 : ℝ) / 125000000000) ((1231169872403 : ℝ) / 500000000000) ((10998976891 : ℝ) / 5000000000) ((21997953983 : ℝ) / 10000000000) ((45115835317 : ℝ) / 5000000000) ((18046334131 : ℝ) / 2000000000) := by row
lemma row_8297 : Row 8297 ((76951885231 : ℝ) / 31250000000) ((2462460328431 : ℝ) / 1000000000000) ((2199848819 : ℝ) / 1000000000) ((21998488391 : ℝ) / 10000000000) ((5639780801 : ℝ) / 625000000) ((90236492837 : ℝ) / 10000000000) := by row
lemma row_8311 : Row 8311 ((2462580852883 : ℝ) / 1000000000000) ((2462580853923 : ℝ) / 1000000000000) ((22000356367 : ℝ) / 10000000000) ((2750044571 : ℝ) / 1250000000) ((18050670433 : ℝ) / 2000000000) ((45126676093 : ℝ) / 5000000000) := by row
lemma row_8317 : Row 8317 ((2462701175347 : ℝ) / 1000000000000) ((615675294097 : ℝ) / 250000000000) ((2750144493 : ℝ) / 1250000000) ((4400231229 : ℝ) / 2000000000) ((22565142227 : ℝ) / 2500000000) ((90260568929 : ℝ) / 10000000000) := by row
lemma row_8329 : Row 8329 ((38481584547 : ℝ) / 15625000000) ((49256428241 : ℝ) / 20000000000) ((22002753179 : ℝ) / 10000000000) ((1100137669 : ℝ) / 500000000) ((90274986789 : ℝ) / 10000000000) ((9027498681 : ℝ) / 1000000000) := by row
lemma row_8353 : Row 8353 ((15393384209 : ℝ) / 6250000000) ((2462941474483 : ℝ) / 1000000000000) ((22005939993 : ℝ) / 10000000000) ((11002970097 : ℝ) / 5000000000) ((90303760337 : ℝ) / 10000000000) ((45151880179 : ℝ) / 5000000000) := by row
lemma row_8363 : Row 8363 ((1231530595453 : ℝ) / 500000000000) ((49261223839 : ℝ) / 20000000000) ((343863513 : ℝ) / 156250000) ((22007265033 : ℝ) / 10000000000) ((90315724923 : ℝ) / 10000000000) ((5644732809 : ℝ) / 625000000) := by row
lemma row_8369 : Row 8369 ((2463180765221 : ℝ) / 1000000000000) ((1231590383133 : ℝ) / 500000000000) ((22008058891 : ℝ) / 10000000000) ((5502014773 : ℝ) / 2500000000) ((9032289681 : ℝ) / 1000000000) ((90322896831 : ℝ) / 10000000000) := by row
lemma row_8377 : Row 8377 ((2463300253809 : ℝ) / 1000000000000) ((492660050971 : ℝ) / 200000000000) ((11004558327 : ℝ) / 5000000000) ((4401823371 : ℝ) / 2000000000) ((90332451331 : ℝ) / 10000000000) ((11291556419 : ℝ) / 1250000000) := by row
lemma row_8387 : Row 8387 ((1231709814143 : ℝ) / 500000000000) ((2463419629333 : ℝ) / 1000000000000) ((137565233 : ℝ) / 62500000) ((22010437481 : ℝ) / 10000000000) ((90344381659 : ℝ) / 10000000000) ((1129304771 : ℝ) / 125000000) := by row
lemma row_8389 : Row 8389 ((246353886043 : ℝ) / 100000000000) ((1231769430739 : ℝ) / 500000000000) ((4402140239 : ℝ) / 2000000000) ((5502675349 : ℝ) / 2500000000) ((45173383009 : ℝ) / 5000000000) ((90346766039 : ℝ) / 10000000000) := by row
lemma row_8419 : Row 8419 ((2463658064149 : ℝ) / 1000000000000) ((1231829032599 : ℝ) / 500000000000) ((22014651561 : ℝ) / 10000000000) ((11007325881 : ℝ) / 5000000000) ((90382463343 : ℝ) / 10000000000) ((22595615841 : ℝ) / 2500000000) := by row
lemma row_8423 : Row 8423 ((2463776843101 : ℝ) / 1000000000000) ((2463776844151 : ℝ) / 1000000000000) ((4403035419 : ℝ) / 2000000000) ((1375948581 : ℝ) / 625000000) ((90387213373 : ℝ) / 10000000000) ((45193606697 : ℝ) / 5000000000) := by row
lemma row_8429 : Row 8429 ((1231947782823 : ℝ) / 500000000000) ((2463895566697 : ℝ) / 1000000000000) ((5503991219 : ℝ) / 2500000000) ((22015965077 : ℝ) / 10000000000) ((90394334189 : ℝ) / 10000000000) ((9039433421 : ℝ) / 1000000000) := by row
lemma row_8431 : Row 8431 ((2464014203681 : ℝ) / 1000000000000) ((2464014204733 : ℝ) / 1000000000000) ((5504056833 : ℝ) / 2500000000) ((22016227533 : ℝ) / 10000000000) ((90396706669 : ℝ) / 10000000000) ((9039670669 : ℝ) / 1000000000) := by row
lemma row_8443 : Row 8443 ((2464132813573 : ℝ) / 1000000000000) ((1232066407313 : ℝ) / 500000000000) ((22017800613 : ℝ) / 10000000000) ((11008900407 : ℝ) / 5000000000) ((11301366217 : ℝ) / 1250000000) ((90410929757 : ℝ) / 10000000000) := by row
lemma row_8447 : Row 8447 ((492850250977 : ℝ) / 200000000000) ((2464251255939 : ℝ) / 1000000000000) ((22018324489 : ℝ) / 10000000000) ((2201832469 : ℝ) / 1000000000) ((90415666267 : ℝ) / 10000000000) ((5650979143 : ℝ) / 625000000) := by row
lemma row_8461 : Row 8461 ((246436964011 : ℝ) / 100000000000) ((492873928233 : ℝ) / 200000000000) ((4404031177 : ℝ) / 2000000000) ((11010078043 : ℝ) / 5000000000) ((90432226479 : ℝ) / 10000000000) ((180864453 : ℝ) / 20000000) := by row
lemma row_8467 : Row 8467 ((2464487829449 : ℝ) / 1000000000000) ((492897566101 : ℝ) / 200000000000) ((1101046987 : ℝ) / 500000000) ((22020939941 : ℝ) / 10000000000) ((45219657663 : ℝ) / 5000000000) ((90439315347 : ℝ) / 10000000000) := by row
lemma row_8501 : Row 8501 ((492921187007 : ℝ) / 200000000000) ((616151484023 : ℝ) / 250000000000) ((22025369961 : ℝ) / 10000000000) ((11012685081 : ℝ) / 5000000000) ((2827480963 : ℝ) / 312500000) ((90479390837 : ℝ) / 10000000000) := by row
lemma row_8513 : Row 8513 ((1232361784127 : ℝ) / 500000000000) ((77022611541 : ℝ) / 31250000000) ((2753366109 : ℝ) / 1250000000) ((22026929073 : ℝ) / 10000000000) ((5655843553 : ℝ) / 625000000) ((90493496869 : ℝ) / 10000000000) := by row
lemma row_8521 : Row 8521 ((308105129457 : ℝ) / 125000000000) ((492968207343 : ℝ) / 200000000000) ((22027966791 : ℝ) / 10000000000) ((1376747937 : ℝ) / 625000000) ((22625722457 : ℝ) / 2500000000) ((90502889849 : ℝ) / 10000000000) := by row
lemma row_8527 : Row 8527 ((2464958392773 : ℝ) / 1000000000000) ((2464958393833 : ℝ) / 1000000000000) ((550718613 : ℝ) / 250000000) ((22028744721 : ℝ) / 10000000000) ((90509928777 : ℝ) / 10000000000) ((45254964399 : ℝ) / 5000000000) := by row
lemma row_8537 : Row 8537 ((154067229207 : ℝ) / 62500000000) ((2465075668373 : ℝ) / 1000000000000) ((11015019693 : ℝ) / 5000000000) ((22030039587 : ℝ) / 10000000000) ((1131520617 : ℝ) / 125000000) ((90521649381 : ℝ) / 10000000000) := by row
lemma row_8539 : Row 8539 ((2465192804479 : ℝ) / 1000000000000) ((2465192805541 : ℝ) / 1000000000000) ((22030298157 : ℝ) / 10000000000) ((11015149179 : ℝ) / 5000000000) ((90523991829 : ℝ) / 10000000000) ((1810479837 : ℝ) / 200000000) := by row
lemma row_8543 : Row 8543 ((246530991421 : ℝ) / 100000000000) ((2465309915273 : ℝ) / 1000000000000) ((11015407749 : ℝ) / 5000000000) ((22030815699 : ℝ) / 10000000000) ((90528675121 : ℝ) / 10000000000) ((45264337571 : ℝ) / 5000000000) := by row
lemma row_8563 : Row 8563 ((616356742277 : ℝ) / 250000000000) ((616356742543 : ℝ) / 250000000000) ((22033398171 : ℝ) / 10000000000) ((5508349593 : ℝ) / 2500000000) ((4527602937 : ℝ) / 500000000) ((90552058761 : ℝ) / 10000000000) := by row
lemma row_8573 : Row 8573 ((2465543750609 : ℝ) / 1000000000000) ((1232771875837 : ℝ) / 500000000000) ((22034686997 : ℝ) / 10000000000) ((11017343599 : ℝ) / 5000000000) ((22640932519 : ℝ) / 2500000000) ((90563730097 : ℝ) / 10000000000) := by row
lemma row_8581 : Row 8581 ((246566039589 : ℝ) / 100000000000) ((616415099239 : ℝ) / 250000000000) ((2754464607 : ℝ) / 1250000000) ((22035717057 : ℝ) / 10000000000) ((22643264337 : ℝ) / 2500000000) ((90573057369 : ℝ) / 10000000000) := by row
lemma row_8597 : Row 8597 ((308222116553 : ℝ) / 125000000000) ((2465776933491 : ℝ) / 1000000000000) ((1101888669 : ℝ) / 500000000) ((22037773581 : ℝ) / 10000000000) ((90591685831 : ℝ) / 10000000000) ((22647921463 : ℝ) / 2500000000) := by row
lemma row_8599 : Row 8599 ((246589325207 : ℝ) / 100000000000) ((1232946626569 : ℝ) / 500000000000) ((22038030147 : ℝ) / 10000000000) ((5509507587 : ℝ) / 2500000000) ((45297005977 : ℝ) / 5000000000) ((3623760479 : ℝ) / 400000000) := by row
lemma row_8609 : Row 8609 ((1233004772331 : ℝ) / 500000000000) ((2466009545731 : ℝ) / 1000000000000) ((22039312987 : ℝ) / 10000000000) ((5509828297 : ℝ) / 2500000000) ((11325704307 : ℝ) / 1250000000) ((90605634477 : ℝ) / 10000000000) := by row
lemma row_8623 : Row 8623 ((2466125702171 : ℝ) / 1000000000000) ((2466125703241 : ℝ) / 1000000000000) ((4408221237 : ℝ) / 2000000000) ((11020553193 : ℝ) / 5000000000) ((90621883299 : ℝ) / 10000000000) ((2265547083 : ℝ) / 250000000) := by row
lemma row_8627 : Row 8627 ((2466241671091 : ℝ) / 1000000000000) ((1233120836081 : ℝ) / 500000000000) ((22041617933 : ℝ) / 10000000000) ((11020809067 : ℝ) / 5000000000) ((4531326049 : ℝ) / 500000000) ((90626521001 : ℝ) / 10000000000) := by row
lemma row_8629 : Row 8629 ((2466357586241 : ℝ) / 1000000000000) ((2466357587313 : ℝ) / 1000000000000) ((22041873709 : ℝ) / 10000000000) ((2204187391 : ℝ) / 1000000000) ((18125767803 : ℝ) / 2000000000) ((22657209759 : ℝ) / 2500000000) := by row
lemma row_8641 : Row 8641 ((616618368631 : ℝ) / 250000000000) ((2466473475597 : ℝ) / 1000000000000) ((22043406981 : ℝ) / 10000000000) ((11021703591 : ℝ) / 5000000000) ((22660683987 : ℝ) / 2500000000) ((90642735969 : ℝ) / 10000000000) := by row
lemma row_8647 : Row 8647 ((246658920187 : ℝ) / 100000000000) ((4817557037 : ℝ) / 1953125000) ((22044172731 : ℝ) / 10000000000) ((5511043233 : ℝ) / 2500000000) ((90649677179 : ℝ) / 10000000000) ((226624193 : ℝ) / 25000000) := by row
lemma row_8663 : Row 8663 ((493340969783 : ℝ) / 200000000000) ((246670484999 : ℝ) / 100000000000) ((440924237 : ℝ) / 200000000) ((22046212051 : ℝ) / 10000000000) ((11333520451 : ℝ) / 1250000000) ((90668163629 : ℝ) / 10000000000) := by row
lemma row_8669 : Row 8669 ((2466820282367 : ℝ) / 1000000000000) ((2466820283443 : ℝ) / 1000000000000) ((22046975441 : ℝ) / 10000000000) ((11023487821 : ℝ) / 5000000000) ((45337543609 : ℝ) / 5000000000) ((90675087239 : ℝ) / 10000000000) := by row
lemma row_8677 : Row 8677 ((98677425437 : ℝ) / 40000000000) ((1233467818501 : ℝ) / 500000000000) ((22047992651 : ℝ) / 10000000000) ((5511998213 : ℝ) / 2500000000) ((90684311247 : ℝ) / 10000000000) ((22671077817 : ℝ) / 2500000000) := by row
lemma row_8681 : Row 8681 ((246705088313 : ℝ) / 100000000000) ((154190680263 : ℝ) / 62500000000) ((11024250433 : ℝ) / 5000000000) ((22048501067 : ℝ) / 10000000000) ((90688920073 : ℝ) / 10000000000) ((45344460047 : ℝ) / 5000000000) := by row
lemma row_8689 : Row 8689 ((154197879827 : ℝ) / 62500000000) ((2467166078311 : ℝ) / 1000000000000) ((4409903303 : ℝ) / 2000000000) ((5512379179 : ℝ) / 2500000000) ((45349065679 : ℝ) / 5000000000) ((90698131379 : ℝ) / 10000000000) := by row
lemma row_8693 : Row 8693 ((1233640582637 : ℝ) / 500000000000) ((1233640583177 : ℝ) / 500000000000) ((22050023951 : ℝ) / 10000000000) ((2756253019 : ℝ) / 1250000000) ((4535136691 : ℝ) / 500000000) ((90702733841 : ℝ) / 10000000000) := by row
lemma row_8699 : Row 8699 ((2467396200359 : ℝ) / 1000000000000) ((15421226259 : ℝ) / 6250000000) ((11025392309 : ℝ) / 5000000000) ((22050784819 : ℝ) / 10000000000) ((18141926709 : ℝ) / 2000000000) ((45354816783 : ℝ) / 5000000000) := by row
lemma row_8707 : Row 8707 ((2467511156101 : ℝ) / 1000000000000) ((2467511157183 : ℝ) / 1000000000000) ((1378237371 : ℝ) / 625000000) ((22051798137 : ℝ) / 10000000000) ((45359412889 : ℝ) / 5000000000) ((90718825799 : ℝ) / 10000000000) := by row
lemma row_8713 : Row 8713 ((2467626006221 : ℝ) / 1000000000000) ((308453250913 : ℝ) / 125000000000) ((11026278623 : ℝ) / 5000000000) ((22052557447 : ℝ) / 10000000000) ((22681428603 : ℝ) / 2500000000) ((90725714433 : ℝ) / 10000000000) := by row
lemma row_8719 : Row 8719 ((616935194313 : ℝ) / 250000000000) ((77116899323 : ℝ) / 31250000000) ((2756664497 : ℝ) / 1250000000) ((22053316177 : ℝ) / 10000000000) ((2835393697 : ℝ) / 312500000) ((3629303933 : ℝ) / 400000000) := by row
lemma row_8731 : Row 8731 ((2467855469303 : ℝ) / 1000000000000) ((616963867597 : ℝ) / 250000000000) ((11027415849 : ℝ) / 5000000000) ((22054831899 : ℝ) / 10000000000) ((5671646993 : ℝ) / 625000000) ((90746351909 : ℝ) / 10000000000) := by row
lemma row_8737 : Row 8737 ((61699250093 : ℝ) / 25000000000) ((1233985002403 : ℝ) / 500000000000) ((5513897173 : ℝ) / 2500000000) ((22055588893 : ℝ) / 10000000000) ((11344152699 : ℝ) / 1250000000) ((90753221613 : ℝ) / 10000000000) := by row
lemma row_8741 : Row 8741 ((1234042229741 : ℝ) / 500000000000) ((2468084460569 : ℝ) / 1000000000000) ((11028046517 : ℝ) / 5000000000) ((4411218647 : ℝ) / 2000000000) ((3630311951 : ℝ) / 400000000) ((22689449699 : ℝ) / 2500000000) := by row
lemma row_8747 : Row 8747 ((617049715717 : ℝ) / 250000000000) ((617049715989 : ℝ) / 250000000000) ((22056849067 : ℝ) / 10000000000) ((5514212317 : ℝ) / 2500000000) ((5672791289 : ℝ) / 625000000) ((18152932129 : ℝ) / 2000000000) := by row
lemma row_8753 : Row 8753 ((2468313187779 : ℝ) / 1000000000000) ((617078297217 : ℝ) / 250000000000) ((882304181 : ℝ) / 400000000) ((11028802363 : ℝ) / 5000000000) ((90771517767 : ℝ) / 10000000000) ((22692879447 : ℝ) / 2500000000) := by row
lemma row_8761 : Row 8761 ((2468427434323 : ℝ) / 1000000000000) ((2468427435413 : ℝ) / 1000000000000) ((5514652727 : ℝ) / 2500000000) ((22058611109 : ℝ) / 10000000000) ((22695163329 : ℝ) / 2500000000) ((90780653337 : ℝ) / 10000000000) := by row
lemma row_8779 : Row 8779 ((77141924267 : ℝ) / 31250000000) ((493708315527 : ℝ) / 200000000000) ((2757608943 : ℝ) / 1250000000) ((4412174349 : ℝ) / 2000000000) ((90801177839 : ℝ) / 10000000000) ((4540058893 : ℝ) / 500000000) := by row
lemma row_8783 : Row 8783 ((2468655484733 : ℝ) / 1000000000000) ((98746219433 : ℝ) / 40000000000) ((22061373209 : ℝ) / 10000000000) ((2206137341 : ℝ) / 1000000000) ((90805733129 : ℝ) / 10000000000) ((1816114663 : ℝ) / 200000000) := by row
lemma row_8803 : Row 8803 ((1234384670523 : ℝ) / 500000000000) ((2468769342139 : ℝ) / 1000000000000) ((11031938867 : ℝ) / 5000000000) ((4412775587 : ℝ) / 2000000000) ((11353559813 : ℝ) / 1250000000) ((3633139141 : ℝ) / 400000000) := by row
lemma row_8807 : Row 8807 ((2468882938683 : ℝ) / 1000000000000) ((2468882939777 : ℝ) / 1000000000000) ((22064377881 : ℝ) / 10000000000) ((11032189041 : ℝ) / 5000000000) ((45416510689 : ℝ) / 5000000000) ((90833021399 : ℝ) / 10000000000) := by row
lemma row_8819 : Row 8819 ((98759859389 : ℝ) / 40000000000) ((123449824291 : ℝ) / 50000000000) ((22065876811 : ℝ) / 10000000000) ((5516469253 : ℝ) / 2500000000) ((22711659407 : ℝ) / 2500000000) ((90846637649 : ℝ) / 10000000000) := by row
lemma row_8821 : Row 8821 ((493821975253 : ℝ) / 200000000000) ((2469109877361 : ℝ) / 1000000000000) ((5516531603 : ℝ) / 2500000000) ((22066126613 : ℝ) / 10000000000) ((45424452601 : ℝ) / 5000000000) ((90848905223 : ℝ) / 10000000000) := by row
lemma row_8831 : Row 8831 ((154326452631 : ℝ) / 62500000000) ((2469223243193 : ℝ) / 1000000000000) ((11033686739 : ℝ) / 5000000000) ((22067373679 : ℝ) / 10000000000) ((22715058841 : ℝ) / 2500000000) ((18172047077 : ℝ) / 2000000000) := by row
lemma row_8837 : Row 8837 ((1234668239777 : ℝ) / 500000000000) ((617334120163 : ℝ) / 250000000000) ((4413624193 : ℝ) / 2000000000) ((11034060583 : ℝ) / 5000000000) ((18173405461 : ℝ) / 2000000000) ((45433513663 : ℝ) / 5000000000) := by row
lemma row_8839 : Row 8839 ((38585150627 : ℝ) / 15625000000) ((2469449641227 : ℝ) / 1000000000000) ((22068370003 : ℝ) / 10000000000) ((5517092551 : ℝ) / 2500000000) ((4543464513 : ℝ) / 500000000) ((90869290281 : ℝ) / 10000000000) := by row
lemma row_8849 : Row 8849 ((1234781387549 : ℝ) / 500000000000) ((1234781388099 : ℝ) / 500000000000) ((22069614251 : ℝ) / 10000000000) ((5517403613 : ℝ) / 2500000000) ((45440298681 : ℝ) / 5000000000) ((90880597383 : ℝ) / 10000000000) := by row
lemma row_8861 : Row 8861 ((2469675782217 : ℝ) / 1000000000000) ((1234837891659 : ℝ) / 500000000000) ((22071105291 : ℝ) / 10000000000) ((5517776373 : ℝ) / 2500000000) ((9089414903 : ℝ) / 1000000000) ((90894149051 : ℝ) / 10000000000) := by row
lemma row_8863 : Row 8863 ((308723579537 : ℝ) / 125000000000) ((1234894318699 : ℝ) / 500000000000) ((22071353579 : ℝ) / 10000000000) ((1103567689 : ℝ) / 500000000) ((90896405857 : ℝ) / 10000000000) ((45448202939 : ℝ) / 5000000000) := by row
lemma row_8867 : Row 8867 ((2469901464909 : ℝ) / 1000000000000) ((617475366503 : ℝ) / 250000000000) ((2207184997 : ℝ) / 1000000000) ((22071850171 : ℝ) / 10000000000) ((90900917983 : ℝ) / 10000000000) ((22725229501 : ℝ) / 2500000000) := by row
lemma row_8887 : Row 8887 ((38593972541 : ℝ) / 15625000000) ((154375890233 : ℝ) / 62500000000) ((11037164101 : ℝ) / 5000000000) ((22074328403 : ℝ) / 10000000000) ((90923448127 : ℝ) / 10000000000) ((22730862037 : ℝ) / 2500000000) := by row
lemma row_8893 : Row 8893 ((494025353307 : ℝ) / 200000000000) ((61753169191 : ℝ) / 25000000000) ((21557686 : ℝ) / 9765625) ((4415014133 : ℝ) / 2000000000) ((90930197283 : ℝ) / 10000000000) ((11366274663 : ℝ) / 1250000000) := by row
lemma row_8923 : Row 8923 ((2470239214527 : ℝ) / 1000000000000) ((2470239215633 : ℝ) / 1000000000000) ((22078773457 : ℝ) / 10000000000) ((11039386829 : ℝ) / 5000000000) ((90963874909 : ℝ) / 10000000000) ((9096387493 : ℝ) / 1000000000) := by row
lemma row_8929 : Row 8929 ((1235175642229 : ℝ) / 500000000000) ((494070257113 : ℝ) / 200000000000) ((11039756199 : ℝ) / 5000000000) ((22079512599 : ℝ) / 10000000000) ((18194119369 : ℝ) / 2000000000) ((45485298433 : ℝ) / 5000000000) := by row
lemma row_8933 : Row 8933 ((1235231639541 : ℝ) / 500000000000) ((247046328019 : ℝ) / 100000000000) ((22080004719 : ℝ) / 10000000000) ((552000123 : ℝ) / 250000000) ((90975075627 : ℝ) / 10000000000) ((1421485557 : ℝ) / 156250000) := by row
lemma row_8941 : Row 8941 ((2470575223557 : ℝ) / 1000000000000) ((1235287612333 : ℝ) / 500000000000) ((22080988627 : ℝ) / 10000000000) ((5520247207 : ℝ) / 2500000000) ((90984027177 : ℝ) / 10000000000) ((45492013599 : ℝ) / 5000000000) := by row
lemma row_8951 : Row 8951 ((2470687067869 : ℝ) / 1000000000000) ((2470687068979 : ℝ) / 1000000000000) ((11041108569 : ℝ) / 5000000000) ((22082217339 : ℝ) / 10000000000) ((45497602679 : ℝ) / 5000000000) ((90995205379 : ℝ) / 10000000000) := by row
lemma row_8963 : Row 8963 ((2470798787229 : ℝ) / 1000000000000) ((123539939417 : ℝ) / 50000000000) ((22083689343 : ℝ) / 10000000000) ((2760461193 : ℝ) / 1250000000) ((91008602703 : ℝ) / 10000000000) ((22752150681 : ℝ) / 2500000000) := by row
lemma row_8969 : Row 8969 ((494182071403 : ℝ) / 200000000000) ((2470910358127 : ℝ) / 1000000000000) ((176675397 : ℝ) / 80000000) ((11042212413 : ℝ) / 5000000000) ((91015294651 : ℝ) / 10000000000) ((5688455917 : ℝ) / 625000000) := by row
lemma row_8971 : Row 8971 ((617755463041 : ℝ) / 250000000000) ((2471021853277 : ℝ) / 1000000000000) ((11042334799 : ℝ) / 5000000000) ((22084669799 : ℝ) / 10000000000) ((18203504861 : ℝ) / 2000000000) ((45508762163 : ℝ) / 5000000000) := by row
lemma row_8999 : Row 8999 ((2471133322457 : ℝ) / 1000000000000) ((2471133323571 : ℝ) / 1000000000000) ((22088092867 : ℝ) / 10000000000) ((5522023267 : ℝ) / 2500000000) ((4552434369 : ℝ) / 500000000) ((91048687401 : ℝ) / 10000000000) := by row
lemma row_9001 : Row 9001 ((494248889183 : ℝ) / 200000000000) ((247124444703 : ℝ) / 100000000000) ((22088336933 : ℝ) / 10000000000) ((11044168567 : ℝ) / 5000000000) ((45525454801 : ℝ) / 5000000000) ((91050909623 : ℝ) / 10000000000) := by row
lemma row_9007 : Row 9007 ((2471355544681 : ℝ) / 1000000000000) ((2471355545797 : ℝ) / 1000000000000) ((5522267193 : ℝ) / 2500000000) ((22089068973 : ℝ) / 10000000000) ((91057573307 : ℝ) / 10000000000) ((5691098333 : ℝ) / 625000000) := by row
lemma row_9011 : Row 9011 ((2471466569439 : ℝ) / 1000000000000) ((617866642639 : ℝ) / 250000000000) ((4417911273 : ℝ) / 2000000000) ((11044778283 : ℝ) / 5000000000) ((711421979 : ℝ) / 78125000) ((91062013333 : ℝ) / 10000000000) := by row
lemma row_9013 : Row 9013 ((2471577544913 : ℝ) / 1000000000000) ((2471577546031 : ℝ) / 1000000000000) ((22089800071 : ℝ) / 10000000000) ((1380612517 : ℝ) / 625000000) ((3642569303 : ℝ) / 400000000) ((22766058149 : ℝ) / 2500000000) := by row
lemma row_9029 : Row 9029 ((2471688495761 : ℝ) / 1000000000000) ((30896106211 : ℝ) / 12500000000) ((22091747561 : ℝ) / 10000000000) ((11045873881 : ℝ) / 5000000000) ((91081968973 : ℝ) / 10000000000) ((45540984497 : ℝ) / 5000000000) := by row
lemma row_9041 : Row 9041 ((2471799249997 : ℝ) / 1000000000000) ((2471799251117 : ℝ) / 1000000000000) ((22093205667 : ℝ) / 10000000000) ((5523301467 : ℝ) / 2500000000) ((91095250657 : ℝ) / 10000000000) ((45547625339 : ℝ) / 5000000000) := by row
lemma row_9043 : Row 9043 ((247190985723 : ℝ) / 100000000000) ((2471909858351 : ℝ) / 1000000000000) ((5523362119 : ℝ) / 2500000000) ((22093448677 : ℝ) / 10000000000) ((91097462557 : ℝ) / 10000000000) ((45548731289 : ℝ) / 5000000000) := by row
lemma row_9049 : Row 9049 ((2472020440001 : ℝ) / 1000000000000) ((2472020441123 : ℝ) / 1000000000000) ((4418835309 : ℝ) / 2000000000) ((11047088373 : ℝ) / 5000000000) ((91104095323 : ℝ) / 10000000000) ((5694005959 : ℝ) / 625000000) := by row
lemma row_9059 : Row 9059 ((2472130949449 : ℝ) / 1000000000000) ((618032737643 : ℝ) / 250000000000) ((5523847201 : ℝ) / 2500000000) ((4419077801 : ℝ) / 2000000000) ((45557570083 : ℝ) / 5000000000) ((91115140187 : ℝ) / 10000000000) := by row
lemma row_9067 : Row 9067 ((618060334227 : ℝ) / 250000000000) ((154515083627 : ℝ) / 62500000000) ((11048178771 : ℝ) / 5000000000) ((22096357743 : ℝ) / 10000000000) ((45561983633 : ℝ) / 5000000000) ((91123967287 : ℝ) / 10000000000) := by row
lemma row_9091 : Row 9091 ((247235162697 : ℝ) / 100000000000) ((494470325619 : ℝ) / 200000000000) ((883970323 : ℝ) / 400000000) ((5524814569 : ℝ) / 2500000000) ((91150401911 : ℝ) / 10000000000) ((22787600483 : ℝ) / 2500000000) := by row
lemma row_9103 : Row 9103 ((247246162587 : ℝ) / 100000000000) ((618115406749 : ℝ) / 250000000000) ((22100705157 : ℝ) / 10000000000) ((11050352679 : ℝ) / 5000000000) ((3646543723 : ℝ) / 400000000) ((11395449137 : ℝ) / 1250000000) := by row
lemma row_9109 : Row 9109 ((618142869941 : ℝ) / 250000000000) ((2472571480891 : ℝ) / 1000000000000) ((345334811 : ℝ) / 156250000) ((4420285621 : ℝ) / 2000000000) ((91170182137 : ℝ) / 10000000000) ((45585091079 : ℝ) / 5000000000) := by row
lemma row_9127 : Row 9127 ((1236340630649 : ℝ) / 500000000000) ((1236340631213 : ℝ) / 500000000000) ((22103592981 : ℝ) / 10000000000) ((11051796591 : ℝ) / 5000000000) ((18237984663 : ℝ) / 2000000000) ((11398740417 : ℝ) / 1250000000) := by row
lemma row_9133 : Row 9133 ((618197706581 : ℝ) / 250000000000) ((2472790827453 : ℝ) / 1000000000000) ((1105215681 : ℝ) / 500000000) ((22104313821 : ℝ) / 10000000000) ((5699780941 : ℝ) / 625000000) ((91196495077 : ℝ) / 10000000000) := by row
lemma row_9137 : Row 9137 ((2472900319371 : ℝ) / 1000000000000) ((2472900320501 : ℝ) / 1000000000000) ((4420958751 : ℝ) / 2000000000) ((5526198489 : ℝ) / 2500000000) ((91200873819 : ℝ) / 10000000000) ((1140010923 : ℝ) / 125000000) := by row
lemma row_9151 : Row 9151 ((618252441121 : ℝ) / 250000000000) ((494601953123 : ℝ) / 200000000000) ((2210647239 : ℝ) / 1000000000) ((22106472591 : ℝ) / 10000000000) ((91216184409 : ℝ) / 10000000000) ((9121618443 : ℝ) / 1000000000) := by row
lemma row_9157 : Row 9157 ((1236559521079 : ℝ) / 500000000000) ((247311904329 : ℝ) / 100000000000) ((22107190933 : ℝ) / 10000000000) ((11053595567 : ℝ) / 5000000000) ((91222738921 : ℝ) / 10000000000) ((45611369471 : ℝ) / 5000000000) := by row
lemma row_9161 : Row 9161 ((2473228248229 : ℝ) / 1000000000000) ((1236614124681 : ℝ) / 500000000000) ((2763458709 : ℝ) / 1250000000) ((22107669873 : ℝ) / 10000000000) ((9122710621 : ℝ) / 1000000000) ((91227106231 : ℝ) / 10000000000) := by row
lemma row_9173 : Row 9173 ((2473337406617 : ℝ) / 1000000000000) ((2473337407751 : ℝ) / 1000000000000) ((22109104497 : ℝ) / 10000000000) ((11054552349 : ℝ) / 5000000000) ((18248039329 : ℝ) / 2000000000) ((45620098333 : ℝ) / 5000000000) := by row
lemma row_9181 : Row 9181 ((1236723211103 : ℝ) / 500000000000) ((2473446423341 : ℝ) / 1000000000000) ((22110059891 : ℝ) / 10000000000) ((5527515023 : ℝ) / 2500000000) ((91248914091 : ℝ) / 10000000000) ((1425764283 : ℝ) / 156250000) := by row
lemma row_9187 : Row 9187 ((1236777671401 : ℝ) / 500000000000) ((1236777671969 : ℝ) / 500000000000) ((2211077583 : ℝ) / 1000000000) ((22110776031 : ℝ) / 10000000000) ((11406930899 : ℝ) / 1250000000) ((91255447213 : ℝ) / 10000000000) := by row
lemma row_9199 : Row 9199 ((2473664192263 : ℝ) / 1000000000000) ((12368320967 : ℝ) / 5000000000) ((22112206153 : ℝ) / 10000000000) ((11056103177 : ℝ) / 5000000000) ((22817125151 : ℝ) / 2500000000) ((146029601 : ℝ) / 16000000) := by row
lemma row_9203 : Row 9203 ((2473772899731 : ℝ) / 1000000000000) ((2473772900869 : ℝ) / 1000000000000) ((5528170617 : ℝ) / 2500000000) ((22112682669 : ℝ) / 10000000000) ((45636423979 : ℝ) / 5000000000) ((91272847979 : ℝ) / 10000000000) := by row
lemma row_9209 : Row 9209 ((49477631199 : ℝ) / 20000000000) ((2473881561089 : ℝ) / 1000000000000) ((22113396509 : ℝ) / 10000000000) ((2211339671 : ℝ) / 1000000000) ((91279365447 : ℝ) / 10000000000) ((22819841367 : ℝ) / 2500000000) := by row
lemma row_9221 : Row 9221 ((2473990149373 : ℝ) / 1000000000000) ((2473990150513 : ℝ) / 1000000000000) ((5528705761 : ℝ) / 2500000000) ((4422964649 : ℝ) / 2000000000) ((18258477539 : ℝ) / 2000000000) ((22823096929 : ℝ) / 2500000000) := by row
lemma row_9227 : Row 9227 ((61852464937 : ℝ) / 25000000000) ((2474098598621 : ℝ) / 1000000000000) ((22115535539 : ℝ) / 10000000000) ((1105776787 : ℝ) / 500000000) ((18259778493 : ℝ) / 2000000000) ((45649446243 : ℝ) / 5000000000) := by row
lemma row_9239 : Row 9239 ((2474206975067 : ℝ) / 1000000000000) ((2474206976209 : ℝ) / 1000000000000) ((5529239747 : ℝ) / 2500000000) ((22116959189 : ℝ) / 10000000000) ((45655944663 : ℝ) / 5000000000) ((91311889347 : ℝ) / 10000000000) := by row
lemma row_9241 : Row 9241 ((2474315211889 : ℝ) / 1000000000000) ((309289401629 : ℝ) / 125000000000) ((2211719603 : ℝ) / 1000000000) ((22117196231 : ℝ) / 10000000000) ((22828513457 : ℝ) / 2500000000) ((91314053849 : ℝ) / 10000000000) := by row
lemma row_9257 : Row 9257 ((494884685057 : ℝ) / 200000000000) ((2474423426429 : ℝ) / 1000000000000) ((22119090321 : ℝ) / 10000000000) ((11059545261 : ℝ) / 5000000000) ((91331353 : ℝ) / 10000000) ((91331353021 : ℝ) / 10000000000) := by row
lemma row_9277 : Row 9277 ((2474531451643 : ℝ) / 1000000000000) ((618632863197 : ℝ) / 250000000000) ((11060726541 : ℝ) / 5000000000) ((22121453283 : ℝ) / 10000000000) ((45676467483 : ℝ) / 5000000000) ((91352934987 : ℝ) / 10000000000) := by row
lemma row_9281 : Row 9281 ((247463924511 : ℝ) / 100000000000) ((154664952891 : ℝ) / 62500000000) ((5530481239 : ℝ) / 2500000000) ((22121925157 : ℝ) / 10000000000) ((3654289831 : ℝ) / 400000000) ((22839311449 : ℝ) / 2500000000) := by row
lemma row_9283 : Row 9283 ((61868674803 : ℝ) / 25000000000) ((2474746993267 : ℝ) / 1000000000000) ((2765270101 : ℝ) / 1250000000) ((22122161009 : ℝ) / 10000000000) ((91359400483 : ℝ) / 10000000000) ((11419925063 : ℝ) / 1250000000) := by row
lemma row_9293 : Row 9293 ((618713678979 : ℝ) / 250000000000) ((309356839633 : ℝ) / 125000000000) ((884933569 : ℝ) / 400000000) ((11061669713 : ℝ) / 5000000000) ((18274033413 : ℝ) / 2000000000) ((45685083543 : ℝ) / 5000000000) := by row
lemma row_9311 : Row 9311 ((154685145237 : ℝ) / 62500000000) ((2474962324941 : ℝ) / 1000000000000) ((4425091367 : ℝ) / 2000000000) ((5531364259 : ℝ) / 2500000000) ((22847379437 : ℝ) / 2500000000) ((91389517769 : ℝ) / 10000000000) := by row
lemma row_9319 : Row 9319 ((2475069723641 : ℝ) / 1000000000000) ((2475069724791 : ℝ) / 1000000000000) ((22126396537 : ℝ) / 10000000000) ((11063198369 : ℝ) / 5000000000) ((91398106047 : ℝ) / 10000000000) ((22849526517 : ℝ) / 2500000000) := by row
lemma row_9323 : Row 9323 ((618794257823 : ℝ) / 250000000000) ((2475177032443 : ℝ) / 1000000000000) ((22126866053 : ℝ) / 10000000000) ((11063433127 : ℝ) / 5000000000) ((11425299679 : ℝ) / 1250000000) ((91402397453 : ℝ) / 10000000000) := by row
lemma row_9337 : Row 9337 ((2475284292903 : ℝ) / 1000000000000) ((495056858811 : ℝ) / 200000000000) ((55321269 : ℝ) / 25000000) ((22128507801 : ℝ) / 10000000000) ((45708701397 : ℝ) / 5000000000) ((18283480563 : ℝ) / 2000000000) := by row
lemma row_9341 : Row 9341 ((618847848421 : ℝ) / 250000000000) ((2475391394837 : ℝ) / 1000000000000) ((1383061007 : ℝ) / 625000000) ((22128976313 : ℝ) / 10000000000) ((22855421477 : ℝ) / 2500000000) ((91421685929 : ℝ) / 10000000000) := by row
lemma row_9343 : Row 9343 ((2475498448603 : ℝ) / 1000000000000) ((2475498449757 : ℝ) / 1000000000000) ((5532302571 : ℝ) / 2500000000) ((4425842097 : ℝ) / 2000000000) ((91423826777 : ℝ) / 10000000000) ((45711913399 : ℝ) / 5000000000) := by row
lemma row_9349 : Row 9349 ((495121096121 : ℝ) / 200000000000) ((15472534261 : ℝ) / 6250000000) ((5532478117 : ℝ) / 2500000000) ((22129912669 : ℝ) / 10000000000) ((22857561659 : ℝ) / 2500000000) ((91430246657 : ℝ) / 10000000000) := by row
lemma row_9371 : Row 9371 ((618928110979 : ℝ) / 250000000000) ((154732027817 : ℝ) / 62500000000) ((22132482871 : ℝ) / 10000000000) ((21613753 : ℝ) / 9765625) ((91453750921 : ℝ) / 10000000000) ((45726875471 : ℝ) / 5000000000) := by row
lemma row_9377 : Row 9377 ((2475819156113 : ℝ) / 1000000000000) ((247581915727 : ℝ) / 100000000000) ((22133182729 : ℝ) / 10000000000) ((2213318293 : ℝ) / 1000000000) ((22865037901 : ℝ) / 2500000000) ((731681213 : ℝ) / 80000000) := by row
lemma row_9391 : Row 9391 ((618981450007 : ℝ) / 250000000000) ((1237962900593 : ℝ) / 500000000000) ((110674069 : ℝ) / 50000000) ((22134814001 : ℝ) / 10000000000) ((45737535309 : ℝ) / 5000000000) ((91475070639 : ℝ) / 10000000000) := by row
lemma row_9397 : Row 9397 ((15475201781 : ℝ) / 6250000000) ((2476032286119 : ℝ) / 1000000000000) ((5533878001 : ℝ) / 2500000000) ((4427102441 : ℝ) / 2000000000) ((91481457673 : ℝ) / 10000000000) ((45740728847 : ℝ) / 5000000000) := by row
lemma row_9403 : Row 9403 ((2476138701901 : ℝ) / 1000000000000) ((2476138703061 : ℝ) / 1000000000000) ((4427241943 : ℝ) / 2000000000) ((5534052479 : ℝ) / 2500000000) ((22871960163 : ℝ) / 2500000000) ((91487840673 : ℝ) / 10000000000) := by row
lemma row_9413 : Row 9413 ((1238122525469 : ℝ) / 500000000000) ((2476245052099 : ℝ) / 1000000000000) ((22137371469 : ℝ) / 10000000000) ((2213737167 : ℝ) / 1000000000) ((18299693981 : ℝ) / 2000000000) ((45749234963 : ℝ) / 5000000000) := by row
lemma row_9419 : Row 9419 ((1238175643497 : ℝ) / 500000000000) ((619087822039 : ℝ) / 250000000000) ((2767258483 : ℝ) / 1250000000) ((4427613613 : ℝ) / 2000000000) ((45752421019 : ℝ) / 5000000000) ((91504842059 : ℝ) / 10000000000) := by row
lemma row_9421 : Row 9421 ((2476457455377 : ℝ) / 1000000000000) ((123822872827 : ℝ) / 50000000000) ((11069149943 : ℝ) / 5000000000) ((22138300087 : ℝ) / 10000000000) ((4575348259 : ℝ) / 500000000) ((91506965201 : ℝ) / 10000000000) := by row
lemma row_9431 : Row 9431 ((2476563601221 : ℝ) / 1000000000000) ((495312720477 : ℝ) / 200000000000) ((1106972959 : ℝ) / 500000000) ((22139459381 : ℝ) / 10000000000) ((18303514827 : ℝ) / 2000000000) ((22879393539 : ℝ) / 2500000000) := by row
lemma row_9433 : Row 9433 ((495333926903 : ℝ) / 200000000000) ((15479185223 : ℝ) / 6250000000) ((177117527 : ℝ) / 80000000) ((5534922769 : ℝ) / 2500000000) ((5719980911 : ℝ) / 625000000) ((91519694597 : ℝ) / 10000000000) := by row
lemma row_9437 : Row 9437 ((154798477833 : ℝ) / 62500000000) ((1238387823247 : ℝ) / 500000000000) ((22140154101 : ℝ) / 10000000000) ((11070077151 : ℝ) / 5000000000) ((9152393411 : ℝ) / 1000000000) ((91523934131 : ℝ) / 10000000000) := by row
lemma row_9439 : Row 9439 ((1238440805603 : ℝ) / 500000000000) ((2476881612373 : ℝ) / 1000000000000) ((22140385633 : ℝ) / 10000000000) ((11070192917 : ℝ) / 5000000000) ((91526053203 : ℝ) / 10000000000) ((11440756653 : ℝ) / 1250000000) := by row
lemma row_9461 : Row 9461 ((309623444329 : ℝ) / 125000000000) ((12384937779 : ℝ) / 5000000000) ((4428585779 : ℝ) / 2000000000) ((2767866137 : ℝ) / 1250000000) ((91549333637 : ℝ) / 10000000000) ((45774666829 : ℝ) / 5000000000) := by row
lemma row_9463 : Row 9463 ((309636656463 : ℝ) / 125000000000) ((2477093252873 : ℝ) / 1000000000000) ((885726391 : ℝ) / 400000000) ((2767894997 : ℝ) / 1250000000) ((18310289471 : ℝ) / 2000000000) ((5721965461 : ℝ) / 625000000) := by row
lemma row_9467 : Row 9467 ((2477198926437 : ℝ) / 1000000000000) ((2477198927607 : ℝ) / 1000000000000) ((22143621373 : ℝ) / 10000000000) ((11071810787 : ℝ) / 5000000000) ((91555673451 : ℝ) / 10000000000) ((715278699 : ℝ) / 78125000) := by row
lemma row_9473 : Row 9473 ((61932613913 : ℝ) / 25000000000) ((2477304557691 : ℝ) / 1000000000000) ((4428862673 : ℝ) / 2000000000) ((11072156783 : ℝ) / 5000000000) ((2861312789 : ℝ) / 312500000) ((91562009269 : ℝ) / 10000000000) := by row
lemma row_9479 : Row 9479 ((2477410119699 : ℝ) / 1000000000000) ((2477410120871 : ℝ) / 1000000000000) ((22145004871 : ℝ) / 10000000000) ((1384062817 : ℝ) / 625000000) ((45784170517 : ℝ) / 5000000000) ((18313668211 : ℝ) / 2000000000) := by row
lemma row_9491 : Row 9491 ((2477515616059 : ℝ) / 1000000000000) ((154844726077 : ℝ) / 62500000000) ((5536596607 : ℝ) / 2500000000) ((22146386629 : ℝ) / 10000000000) ((91580992591 : ℝ) / 10000000000) ((22895248153 : ℝ) / 2500000000) := by row
lemma row_9497 : Row 9497 ((1238810489517 : ℝ) / 500000000000) ((154851311263 : ℝ) / 62500000000) ((22147076479 : ℝ) / 10000000000) ((553676917 : ℝ) / 250000000) ((22896828093 : ℝ) / 2500000000) ((91587312393 : ℝ) / 10000000000) := by row
lemma row_9511 : Row 9511 ((2477726275443 : ℝ) / 1000000000000) ((1238863138309 : ℝ) / 500000000000) ((11074342361 : ℝ) / 5000000000) ((22148684923 : ℝ) / 10000000000) ((45801021507 : ℝ) / 5000000000) ((18320408607 : ℝ) / 2000000000) := by row
lemma row_9521 : Row 9521 ((1238915708429 : ℝ) / 500000000000) ((1238915709017 : ℝ) / 500000000000) ((22149831859 : ℝ) / 10000000000) ((1107491603 : ℝ) / 500000000) ((5725784477 : ℝ) / 625000000) ((91612551653 : ℝ) / 10000000000) := by row
lemma row_9533 : Row 9533 ((1238968223921 : ℝ) / 500000000000) ((2477936449019 : ℝ) / 1000000000000) ((11075603331 : ℝ) / 5000000000) ((22151206863 : ℝ) / 10000000000) ((45812573707 : ℝ) / 5000000000) ((18325029487 : ℝ) / 2000000000) := by row
lemma row_9539 : Row 9539 ((1239020673307 : ℝ) / 500000000000) ((154877584237 : ℝ) / 62500000000) ((22151893343 : ℝ) / 10000000000) ((2768986693 : ℝ) / 1250000000) ((91631439361 : ℝ) / 10000000000) ((45815719691 : ℝ) / 5000000000) := by row
lemma row_9547 : Row 9547 ((495629235881 : ℝ) / 200000000000) ((309768272573 : ℝ) / 125000000000) ((11076404087 : ℝ) / 5000000000) ((177222467 : ℝ) / 80000000) ((91639822469 : ℝ) / 10000000000) ((9163982249 : ℝ) / 1000000000) := by row
lemma row_9551 : Row 9551 ((2478250924351 : ℝ) / 1000000000000) ((2478250925531 : ℝ) / 1000000000000) ((2215326527 : ℝ) / 1000000000) ((22153265471 : ℝ) / 10000000000) ((9164401139 : ℝ) / 1000000000) ((91644011411 : ℝ) / 10000000000) := by row
lemma row_9587 : Row 9587 ((2478355625429 : ℝ) / 1000000000000) ((247835562661 : ℝ) / 100000000000) ((2215736961 : ℝ) / 1000000000) ((22157369811 : ℝ) / 10000000000) ((2292040823 : ℝ) / 250000000) ((91681632941 : ℝ) / 10000000000) := by row
lemma row_9601 : Row 9601 ((495691986669 : ℝ) / 200000000000) ((2478459934527 : ℝ) / 1000000000000) ((22158961127 : ℝ) / 10000000000) ((1384935083 : ℝ) / 625000000) ((2865507043 : ℝ) / 312500000) ((91696225397 : ℝ) / 10000000000) := by row
lemma row_9613 : Row 9613 ((1239282044581 : ℝ) / 500000000000) ((495712818069 : ℝ) / 200000000000) ((11080161619 : ℝ) / 5000000000) ((22160323439 : ℝ) / 10000000000) ((9170871627 : ℝ) / 1000000000) ((91708716291 : ℝ) / 10000000000) := by row
lemma row_9619 : Row 9619 ((30983351437 : ℝ) / 12500000000) ((154916757259 : ℝ) / 62500000000) ((22161003587 : ℝ) / 10000000000) ((5540250947 : ℝ) / 2500000000) ((91714955871 : ℝ) / 10000000000) ((22928738973 : ℝ) / 2500000000) := by row
lemma row_9623 : Row 9623 ((247877207587 : ℝ) / 100000000000) ((495754415411 : ℝ) / 200000000000) ((22161456891 : ℝ) / 10000000000) ((5540364273 : ℝ) / 2500000000) ((91719113443 : ℝ) / 10000000000) ((11464889183 : ℝ) / 1250000000) := by row
lemma row_9629 : Row 9629 ((2478875993567 : ℝ) / 1000000000000) ((2478875994753 : ℝ) / 1000000000000) ((2770267057 : ℝ) / 1250000000) ((22162136657 : ℝ) / 10000000000) ((45862673281 : ℝ) / 5000000000) ((91725346583 : ℝ) / 10000000000) := by row
lemma row_9631 : Row 9631 ((2478979846511 : ℝ) / 1000000000000) ((1239489923849 : ℝ) / 500000000000) ((22162362873 : ℝ) / 10000000000) ((11081181537 : ℝ) / 5000000000) ((18345484681 : ℝ) / 2000000000) ((45863711713 : ℝ) / 5000000000) := by row
lemma row_9643 : Row 9643 ((38735682467 : ℝ) / 15625000000) ((619770919769 : ℝ) / 250000000000) ((11081860141 : ℝ) / 5000000000) ((22163720483 : ℝ) / 10000000000) ((18347975083 : ℝ) / 2000000000) ((22934968859 : ℝ) / 2500000000) := by row
lemma row_9649 : Row 9649 ((495837476011 : ℝ) / 200000000000) ((619796845311 : ℝ) / 250000000000) ((5541099571 : ℝ) / 2500000000) ((4432879697 : ℝ) / 2000000000) ((9174609561 : ℝ) / 1000000000) ((91746095631 : ℝ) / 10000000000) := by row
lemma row_9661 : Row 9661 ((2479291017737 : ℝ) / 1000000000000) ((2479291018927 : ℝ) / 1000000000000) ((22165752887 : ℝ) / 10000000000) ((86584973 : ℝ) / 39062500) ((18351704881 : ℝ) / 2000000000) ((45879262213 : ℝ) / 5000000000) := by row
lemma row_9677 : Row 9677 ((247939452669 : ℝ) / 100000000000) ((2479394527881 : ℝ) / 1000000000000) ((177340449 : ℝ) / 80000000) ((11083778163 : ℝ) / 5000000000) ((45887536069 : ℝ) / 5000000000) ((91775072159 : ℝ) / 10000000000) := by row
lemma row_9679 : Row 9679 ((2479497864501 : ℝ) / 1000000000000) ((2479497865693 : ℝ) / 1000000000000) ((22167781297 : ℝ) / 10000000000) ((11083890749 : ℝ) / 5000000000) ((91777138681 : ℝ) / 10000000000) ((45888569351 : ℝ) / 5000000000) := by row
lemma row_9689 : Row 9689 ((2479601180959 : ℝ) / 1000000000000) ((309950147769 : ℝ) / 125000000000) ((4433781277 : ℝ) / 2000000000) ((11084453293 : ℝ) / 5000000000) ((91787464993 : ℝ) / 10000000000) ((45893732507 : ℝ) / 5000000000) := by row
lemma row_9697 : Row 9697 ((19372690553 : ℝ) / 7812500000) ((1239852195989 : ℝ) / 500000000000) ((2771225691 : ℝ) / 1250000000) ((22169805729 : ℝ) / 10000000000) ((91795718373 : ℝ) / 10000000000) ((45897859197 : ℝ) / 5000000000) := by row
lemma row_9719 : Row 9719 ((2479807515461 : ℝ) / 1000000000000) ((154987969791 : ℝ) / 62500000000) ((22172273937 : ℝ) / 10000000000) ((11086137069 : ℝ) / 5000000000) ((18363676021 : ℝ) / 2000000000) ((45909190063 : ℝ) / 5000000000) := by row
lemma row_9721 : Row 9721 ((154994400419 : ℝ) / 62500000000) ((24799104079 : ℝ) / 10000000000) ((2217249803 : ℝ) / 1000000000) ((22172498231 : ℝ) / 10000000000) ((45910218859 : ℝ) / 5000000000) ((91820437739 : ℝ) / 10000000000) := by row
lemma row_9733 : Row 9733 ((2480013276779 : ℝ) / 1000000000000) ((310001659747 : ℝ) / 125000000000) ((11086920759 : ℝ) / 5000000000) ((22173841719 : ℝ) / 10000000000) ((45916387257 : ℝ) / 5000000000) ((18366554907 : ℝ) / 2000000000) := by row
lemma row_9739 : Row 9739 ((2480116020023 : ℝ) / 1000000000000) ((2480116021221 : ℝ) / 1000000000000) ((11087256287 : ℝ) / 5000000000) ((886980511 : ℝ) / 400000000) ((91838937209 : ℝ) / 10000000000) ((9183893723 : ℝ) / 1000000000) := by row
lemma row_9743 : Row 9743 ((2480218699969 : ℝ) / 1000000000000) ((155013668823 : ℝ) / 62500000000) ((22174959689 : ℝ) / 10000000000) ((2217495989 : ℝ) / 1000000000) ((22960760891 : ℝ) / 2500000000) ((18368608717 : ℝ) / 2000000000) := by row
lemma row_9749 : Row 9749 ((15502008361 : ℝ) / 6250000000) ((31004016737 : ℝ) / 12500000000) ((22175629981 : ℝ) / 10000000000) ((11087815091 : ℝ) / 5000000000) ((1435143749 : ℝ) / 156250000) ((91849199957 : ℝ) / 10000000000) := by row
lemma row_9767 : Row 9767 ((2480423912383 : ℝ) / 1000000000000) ((155026494599 : ℝ) / 62500000000) ((5544409529 : ℝ) / 2500000000) ((22177638317 : ℝ) / 10000000000) ((11483455793 : ℝ) / 1250000000) ((18373529273 : ℝ) / 2000000000) := by row
lemma row_9769 : Row 9769 ((2480526297967 : ℝ) / 1000000000000) ((2480526299169 : ℝ) / 1000000000000) ((22177860989 : ℝ) / 10000000000) ((2217786119 : ℝ) / 1000000000) ((45934846923 : ℝ) / 5000000000) ((91869693867 : ℝ) / 10000000000) := by row
lemma row_9781 : Row 9781 ((2480628662589 : ℝ) / 1000000000000) ((155039291487 : ℝ) / 62500000000) ((5544799291 : ℝ) / 2500000000) ((4435839473 : ℝ) / 2000000000) ((45940985031 : ℝ) / 5000000000) ((91881970083 : ℝ) / 10000000000) := by row
lemma row_9787 : Row 9787 ((2480730901623 : ℝ) / 1000000000000) ((2480730902827 : ℝ) / 1000000000000) ((22179864569 : ℝ) / 10000000000) ((2217986477 : ℝ) / 1000000000) ((22972025631 : ℝ) / 2500000000) ((18377620509 : ℝ) / 2000000000) := by row
lemma row_9791 : Row 9791 ((2480833077979 : ℝ) / 1000000000000) ((155052067449 : ℝ) / 62500000000) ((4436061851 : ℝ) / 2000000000) ((1386269341 : ℝ) / 625000000) ((91892188743 : ℝ) / 10000000000) ((22973047191 : ℝ) / 2500000000) := by row
lemma row_9803 : Row 9803 ((155058450787 : ℝ) / 62500000000) ((1240467606899 : ℝ) / 500000000000) ((22181642103 : ℝ) / 10000000000) ((346588161 : ℝ) / 156250000) ((5744027337 : ℝ) / 625000000) ((91904437413 : ℝ) / 10000000000) := by row
lemma row_9811 : Row 9811 ((124051861109 : ℝ) / 50000000000) ((2481037223387 : ℝ) / 1000000000000) ((22182529663 : ℝ) / 10000000000) ((2772816233 : ℝ) / 1250000000) ((91912594831 : ℝ) / 10000000000) ((22978148713 : ℝ) / 2500000000) := by row
lemma row_9817 : Row 9817 ((2481139148589 : ℝ) / 1000000000000) ((2481139149797 : ℝ) / 1000000000000) ((2772899351 : ℝ) / 1250000000) ((22183195009 : ℝ) / 10000000000) ((45959354273 : ℝ) / 5000000000) ((91918708567 : ℝ) / 10000000000) := by row
lemma row_9829 : Row 9829 ((1240620506351 : ℝ) / 500000000000) ((2481241013911 : ℝ) / 1000000000000) ((4436904749 : ℝ) / 2000000000) ((11092261973 : ℝ) / 5000000000) ((3677236991 : ℝ) / 400000000) ((22982731199 : ℝ) / 2500000000) := by row
lemma row_9833 : Row 9833 ((2481342752451 : ℝ) / 1000000000000) ((2481342753661 : ℝ) / 1000000000000) ((5546241581 : ℝ) / 2500000000) ((887398661 : ℝ) / 400000000) ((91934993537 : ℝ) / 10000000000) ((45967496779 : ℝ) / 5000000000) := by row
lemma row_9839 : Row 9839 ((2481444450813 : ℝ) / 1000000000000) ((310180556503 : ℝ) / 125000000000) ((22185629819 : ℝ) / 10000000000) ((1109281501 : ℝ) / 500000000) ((45970546789 : ℝ) / 5000000000) ((91941093599 : ℝ) / 10000000000) := by row
lemma row_9851 : Row 9851 ((1240773043579 : ℝ) / 500000000000) ((248154608837 : ℝ) / 100000000000) ((22186955463 : ℝ) / 10000000000) ((1386684729 : ℝ) / 625000000) ((22988320627 : ℝ) / 2500000000) ((91953282529 : ℝ) / 10000000000) := by row
lemma row_9857 : Row 9857 ((1240823799847 : ℝ) / 500000000000) ((2481647600907 : ℝ) / 1000000000000) ((11093808807 : ℝ) / 5000000000) ((4437523563 : ℝ) / 2000000000) ((45979685703 : ℝ) / 5000000000) ((91959371427 : ℝ) / 10000000000) := by row
lemma row_9859 : Row 9859 ((2481749050439 : ℝ) / 1000000000000) ((2481749051653 : ℝ) / 1000000000000) ((2773479779 : ℝ) / 1250000000) ((22187838433 : ℝ) / 10000000000) ((18392280043 : ℝ) / 2000000000) ((22990350059 : ℝ) / 2500000000) := by row
lemma row_9871 : Row 9871 ((620462620151 : ℝ) / 250000000000) ((2481850481819 : ℝ) / 1000000000000) ((22189160897 : ℝ) / 10000000000) ((11094580549 : ℝ) / 5000000000) ((45986782217 : ℝ) / 5000000000) ((18394712891 : ℝ) / 2000000000) := by row
lemma row_9883 : Row 9883 ((1240975893731 : ℝ) / 500000000000) ((1240975894339 : ℝ) / 500000000000) ((22190481781 : ℝ) / 10000000000) ((11095240991 : ℝ) / 5000000000) ((91985713873 : ℝ) / 10000000000) ((45992856947 : ℝ) / 5000000000) := by row
lemma row_9887 : Row 9887 ((2482052971313 : ℝ) / 1000000000000) ((248205297253 : ℝ) / 100000000000) ((277386521 : ℝ) / 125000000) ((22190921881 : ℝ) / 10000000000) ((11498720051 : ℝ) / 1250000000) ((91989760429 : ℝ) / 10000000000) := by row
lemma row_9901 : Row 9901 ((2482154114227 : ℝ) / 1000000000000) ((496430823089 : ℝ) / 200000000000) ((21672324 : ℝ) / 9765625) ((22192459977 : ℝ) / 10000000000) ((92003910401 : ℝ) / 10000000000) ((46001955211 : ℝ) / 5000000000) := by row
lemma row_9907 : Row 9907 ((1241127557063 : ℝ) / 500000000000) ((496451023069 : ℝ) / 200000000000) ((11096559111 : ℝ) / 5000000000) ((22193118423 : ℝ) / 10000000000) ((92009968559 : ℝ) / 10000000000) ((4600498429 : ℝ) / 500000000) := by row
lemma row_9923 : Row 9923 ((310294506607 : ℝ) / 125000000000) ((620589013519 : ℝ) / 250000000000) ((11097435959 : ℝ) / 5000000000) ((22194872119 : ℝ) / 10000000000) ((92026105729 : ℝ) / 10000000000) ((368104423 : ℝ) / 40000000) := by row
lemma row_9929 : Row 9929 ((2482456828831 : ℝ) / 1000000000000) ((620614207513 : ℝ) / 250000000000) ((11097764373 : ℝ) / 5000000000) ((22195528947 : ℝ) / 10000000000) ((4601607523 : ℝ) / 500000000) ((92032150481 : ℝ) / 10000000000) := by row
lemma row_9931 : Row 9931 ((620639385977 : ℝ) / 250000000000) ((248255754513 : ℝ) / 100000000000) ((22195747591 : ℝ) / 10000000000) ((1387234237 : ℝ) / 625000000) ((92034164559 : ℝ) / 10000000000) ((4601708229 : ℝ) / 500000000) := by row
lemma row_9941 : Row 9941 ((1241329119351 : ℝ) / 500000000000) ((99306329597 : ℝ) / 40000000000) ((22196841083 : ℝ) / 10000000000) ((5549210321 : ℝ) / 2500000000) ((23011057243 : ℝ) / 2500000000) ((92044228993 : ℝ) / 10000000000) := by row
lemma row_9949 : Row 9949 ((2482758832203 : ℝ) / 1000000000000) ((2482758833427 : ℝ) / 1000000000000) ((22197714999 : ℝ) / 10000000000) ((3468393 : ℝ) / 1562500) ((18410454643 : ℝ) / 2000000000) ((23013068309 : ℝ) / 2500000000) := by row
lemma row_9967 : Row 9967 ((2482859344817 : ℝ) / 1000000000000) ((1241429673021 : ℝ) / 500000000000) ((4439935693 : ℝ) / 2000000000) ((11099839333 : ℝ) / 5000000000) ((92070349139 : ℝ) / 10000000000) ((2301758729 : ℝ) / 250000000) := by row
lemma row_9973 : Row 9973 ((2482959675909 : ℝ) / 1000000000000) ((496591935427 : ℝ) / 200000000000) ((277504151 : ℝ) / 125000000) ((22200332281 : ℝ) / 10000000000) ((46038183597 : ℝ) / 5000000000) ((18415273443 : ℝ) / 2000000000) := by row
lemma row_10007 : Row 10007 ((2483059946639 : ℝ) / 1000000000000) ((1241529973933 : ℝ) / 500000000000) ((5551006921 : ℝ) / 2500000000) ((4440805577 : ℝ) / 2000000000) ((4605520063 : ℝ) / 500000000) ((92110401281 : ℝ) / 10000000000) := by row
lemma row_10009 : Row 10009 ((2483159876687 : ℝ) / 1000000000000) ((496631975583 : ℝ) / 200000000000) ((22204244639 : ℝ) / 10000000000) ((555106121 : ℝ) / 250000000) ((46056199831 : ℝ) / 5000000000) ((92112399683 : ℝ) / 10000000000) := by row
lemma row_10037 : Row 10037 ((2483259786767 : ℝ) / 1000000000000) ((620814946999 : ℝ) / 250000000000) ((2220727697 : ℝ) / 1000000000) ((22207277171 : ℝ) / 10000000000) ((23035083857 : ℝ) / 2500000000) ((92140335449 : ℝ) / 10000000000) := by row
lemma row_10039 : Row 10039 ((248335941813 : ℝ) / 100000000000) ((15520996371 : ℝ) / 6250000000) ((11103746603 : ℝ) / 5000000000) ((22207493407 : ℝ) / 10000000000) ((5758895491 : ℝ) / 625000000) ((92142327877 : ℝ) / 10000000000) := by row
lemma row_10061 : Row 10061 ((496691805929 : ℝ) / 200000000000) ((620864757719 : ℝ) / 250000000000) ((22209868657 : ℝ) / 10000000000) ((11104934429 : ℝ) / 5000000000) ((23041054603 : ℝ) / 2500000000) ((92164218433 : ℝ) / 10000000000) := by row
lemma row_10067 : Row 10067 ((2483558423343 : ℝ) / 1000000000000) ((99342336983 : ℝ) / 40000000000) ((5552628877 : ℝ) / 2500000000) ((22210515709 : ℝ) / 10000000000) ((92170180257 : ℝ) / 10000000000) ((46085090139 : ℝ) / 5000000000) := by row
lemma row_10069 : Row 10069 ((1241828878901 : ℝ) / 500000000000) ((496731551807 : ℝ) / 200000000000) ((2221073103 : ℝ) / 1000000000) ((22210731231 : ℝ) / 10000000000) ((92172166749 : ℝ) / 10000000000) ((9217216677 : ℝ) / 1000000000) := by row
lemma row_10079 : Row 10079 ((248375707253 : ℝ) / 100000000000) ((620939268441 : ℝ) / 250000000000) ((22211807929 : ℝ) / 10000000000) ((2221180813 : ℝ) / 1000000000) ((92182093293 : ℝ) / 10000000000) ((46091046657 : ℝ) / 5000000000) := by row
lemma row_10091 : Row 10091 ((1241928144361 : ℝ) / 500000000000) ((2483856289957 : ℝ) / 1000000000000) ((4442619729 : ℝ) / 2000000000) ((11106549423 : ℝ) / 5000000000) ((46096996077 : ℝ) / 5000000000) ((3687759687 : ℝ) / 400000000) := by row
lemma row_10093 : Row 10093 ((155247211683 : ℝ) / 62500000000) ((620988847041 : ℝ) / 250000000000) ((22213313599 : ℝ) / 10000000000) ((111066569 : ℝ) / 50000000) ((46097986961 : ℝ) / 5000000000) ((92195973943 : ℝ) / 10000000000) := by row
lemma row_10099 : Row 10099 ((2484054465497 : ℝ) / 1000000000000) ((1242027233367 : ℝ) / 500000000000) ((11106979089 : ℝ) / 5000000000) ((22213958379 : ℝ) / 10000000000) ((9220191687 : ℝ) / 1000000000) ((92201916891 : ℝ) / 10000000000) := by row
lemma row_10103 : Row 10103 ((2484153485201 : ℝ) / 1000000000000) ((2484153486439 : ℝ) / 1000000000000) ((22214387661 : ℝ) / 10000000000) ((11107193931 : ℝ) / 5000000000) ((46102938437 : ℝ) / 5000000000) ((18441175379 : ℝ) / 2000000000) := by row
lemma row_10111 : Row 10111 ((2484252465701 : ℝ) / 1000000000000) ((124212623347 : ℝ) / 50000000000) ((22215246063 : ℝ) / 10000000000) ((2776905783 : ℝ) / 1250000000) ((4610689609 : ℝ) / 500000000) ((92213792201 : ℝ) / 10000000000) := by row
lemma row_10133 : Row 10133 ((1242175683943 : ℝ) / 500000000000) ((1242175684563 : ℝ) / 500000000000) ((22217602791 : ℝ) / 10000000000) ((1388600187 : ℝ) / 625000000) ((5764720439 : ℝ) / 625000000) ((18447105409 : ℝ) / 2000000000) := by row
lemma row_10139 : Row 10139 ((1242225027671 : ℝ) / 500000000000) ((2484450056583 : ℝ) / 1000000000000) ((444364891 : ℝ) / 200000000) ((22218244751 : ℝ) / 10000000000) ((92241446519 : ℝ) / 10000000000) ((4612072327 : ℝ) / 500000000) := by row
lemma row_10141 : Row 10141 ((1242274342199 : ℝ) / 500000000000) ((62113717141 : ℝ) / 25000000000) ((22218458377 : ℝ) / 10000000000) ((11109229289 : ℝ) / 5000000000) ((46121709453 : ℝ) / 5000000000) ((92243418927 : ℝ) / 10000000000) := by row
lemma row_10151 : Row 10151 ((1242323647001 : ℝ) / 500000000000) ((496929459049 : ℝ) / 200000000000) ((2777440851 : ℝ) / 1250000000) ((22219527009 : ℝ) / 10000000000) ((92253275007 : ℝ) / 10000000000) ((23063318757 : ℝ) / 2500000000) := by row
lemma row_10159 : Row 10159 ((2484745806463 : ℝ) / 1000000000000) ((2484745807707 : ℝ) / 1000000000000) ((22220380713 : ℝ) / 10000000000) ((11110190457 : ℝ) / 5000000000) ((922611529 : ℝ) / 100000000) ((92261152921 : ℝ) / 10000000000) := by row
lemma row_10163 : Row 10163 ((621211060337 : ℝ) / 250000000000) ((2484844242593 : ℝ) / 1000000000000) ((22220807387 : ℝ) / 10000000000) ((5555201897 : ℝ) / 2500000000) ((92265089521 : ℝ) / 10000000000) ((46132544771 : ℝ) / 5000000000) := by row
lemma row_10169 : Row 10169 ((248494263749 : ℝ) / 100000000000) ((155308914921 : ℝ) / 62500000000) ((2777680881 : ℝ) / 1250000000) ((22221447249 : ℝ) / 10000000000) ((92270991547 : ℝ) / 10000000000) ((5766936973 : ℝ) / 625000000) := by row
lemma row_10177 : Row 10177 ((310630121947 : ℝ) / 125000000000) ((2485040976823 : ℝ) / 1000000000000) ((11111149639 : ℝ) / 5000000000) ((22222299479 : ℝ) / 10000000000) ((92278855501 : ℝ) / 10000000000) ((46139427761 : ℝ) / 5000000000) := by row
lemma row_10181 : Row 10181 ((62128480909 : ℝ) / 25000000000) ((310642404701 : ℝ) / 125000000000) ((4444545023 : ℝ) / 2000000000) ((5555681329 : ℝ) / 2500000000) ((92282785161 : ℝ) / 10000000000) ((46141392591 : ℝ) / 5000000000) := by row
lemma row_10193 : Row 10193 ((1242618729269 : ℝ) / 500000000000) ((2485237459787 : ℝ) / 1000000000000) ((4444800303 : ℝ) / 2000000000) ((5556000429 : ℝ) / 2500000000) ((92294564881 : ℝ) / 10000000000) ((46147282451 : ℝ) / 5000000000) := by row
lemma row_10211 : Row 10211 ((2485335565081 : ℝ) / 1000000000000) ((2485335566331 : ℝ) / 1000000000000) ((11112956497 : ℝ) / 5000000000) ((4445182639 : ℝ) / 2000000000) ((18462441697 : ℝ) / 2000000000) ((46156104253 : ℝ) / 5000000000) := by row
lemma row_10223 : Row 10223 ((1242716749341 : ℝ) / 500000000000) ((2485433499933 : ℝ) / 1000000000000) ((22227185241 : ℝ) / 10000000000) ((11113592721 : ℝ) / 5000000000) ((92323953617 : ℝ) / 10000000000) ((46161976819 : ℝ) / 5000000000) := by row
lemma row_10243 : Row 10243 ((1242765658663 : ℝ) / 500000000000) ((1242765659289 : ℝ) / 500000000000) ((22229301977 : ℝ) / 10000000000) ((11114651089 : ℝ) / 5000000000) ((46171749117 : ℝ) / 5000000000) ((18468699651 : ℝ) / 2000000000) := by row
lemma row_10247 : Row 10247 ((1242814472487 : ℝ) / 500000000000) ((2485628946227 : ℝ) / 1000000000000) ((889188991 : ℝ) / 400000000) ((1389357811 : ℝ) / 625000000) ((92347402577 : ℝ) / 10000000000) ((46173701299 : ℝ) / 5000000000) := by row
lemma row_10253 : Row 10253 ((155357908407 : ℝ) / 62500000000) ((1242863267883 : ℝ) / 500000000000) ((5557589657 : ℝ) / 2500000000) ((22230358829 : ℝ) / 10000000000) ((23088314059 : ℝ) / 2500000000) ((92353256257 : ℝ) / 10000000000) := by row
lemma row_10259 : Row 10259 ((2485824066941 : ℝ) / 1000000000000) ((621456017049 : ℝ) / 250000000000) ((22230992071 : ℝ) / 10000000000) ((1389437017 : ℝ) / 625000000) ((9235910647 : ℝ) / 1000000000) ((92359106491 : ℝ) / 10000000000) := by row
lemma row_10267 : Row 10267 ((310740192791 : ℝ) / 125000000000) ((77685048237 : ℝ) / 31250000000) ((22231836023 : ℝ) / 10000000000) ((347372441 : ℝ) / 156250000) ((46183450731 : ℝ) / 5000000000) ((92366901483 : ℝ) / 10000000000) := by row
lemma row_10271 : Row 10271 ((2486018941763 : ℝ) / 1000000000000) ((124300947151 : ℝ) / 50000000000) ((889290309 : ℝ) / 400000000) ((11116128963 : ℝ) / 5000000000) ((92370796681 : ℝ) / 10000000000) ((46185398351 : ℝ) / 5000000000) := by row
lemma row_10273 : Row 10273 ((1243058151633 : ℝ) / 500000000000) ((621529076131 : ℝ) / 250000000000) ((5558117127 : ℝ) / 2500000000) ((22232468709 : ℝ) / 10000000000) ((46186371861 : ℝ) / 5000000000) ((92372743743 : ℝ) / 10000000000) := by row
lemma row_10289 : Row 10289 ((1243106822907 : ℝ) / 500000000000) ((2486213647073 : ℝ) / 1000000000000) ((22234153137 : ℝ) / 10000000000) ((11117076669 : ℝ) / 5000000000) ((92388306413 : ℝ) / 10000000000) ((46194153217 : ℝ) / 5000000000) := by row
lemma row_10301 : Row 10301 ((2486310836989 : ℝ) / 1000000000000) ((2486310838249 : ℝ) / 1000000000000) ((4447082941 : ℝ) / 2000000000) ((11117707453 : ℝ) / 5000000000) ((46199981279 : ℝ) / 5000000000) ((92399962579 : ℝ) / 10000000000) := by row
lemma row_10303 : Row 10303 ((1243203957471 : ℝ) / 500000000000) ((2486407916203 : ℝ) / 1000000000000) ((2779453101 : ℝ) / 1250000000) ((22235625009 : ℝ) / 10000000000) ((92401903929 : ℝ) / 10000000000) ((1848038079 : ℝ) / 200000000) := by row
lemma row_10313 : Row 10313 ((49730099481 : ℝ) / 20000000000) ((155406560957 : ℝ) / 62500000000) ((4447334929 : ℝ) / 2000000000) ((11118337423 : ℝ) / 5000000000) ((92411605133 : ℝ) / 10000000000) ((46205802577 : ℝ) / 5000000000) := by row
lemma row_10321 : Row 10321 ((497320387809 : ℝ) / 200000000000) ((621650485077 : ℝ) / 250000000000) ((22237513703 : ℝ) / 10000000000) ((1389844619 : ℝ) / 625000000) ((3696774373 : ℝ) / 400000000) ((46209679673 : ℝ) / 5000000000) := by row
lemma row_10331 : Row 10331 ((2486698828881 : ℝ) / 1000000000000) ((497339766029 : ℝ) / 200000000000) ((2779820189 : ℝ) / 1250000000) ((22238561713 : ℝ) / 10000000000) ((46214521809 : ℝ) / 5000000000) ((92429043639 : ℝ) / 10000000000) := by row
lemma row_10333 : Row 10333 ((2486795624931 : ℝ) / 1000000000000) ((621698906549 : ℝ) / 250000000000) ((22238770939 : ℝ) / 10000000000) ((1111938557 : ℝ) / 500000000) ((11553872419 : ℝ) / 1250000000) ((92430979373 : ℝ) / 10000000000) := by row
lemma row_10337 : Row 10337 ((1243446201123 : ℝ) / 500000000000) ((310861550439 : ℝ) / 125000000000) ((11119594829 : ℝ) / 5000000000) ((22239189859 : ℝ) / 10000000000) ((18486969939 : ℝ) / 2000000000) ((23108712429 : ℝ) / 2500000000) := by row
lemma row_10343 : Row 10343 ((77718410691 : ℝ) / 31250000000) ((2486989143379 : ℝ) / 1000000000000) ((111199087 : ℝ) / 50000000) ((22239817601 : ℝ) / 10000000000) ((92440652403 : ℝ) / 10000000000) ((11555081553 : ℝ) / 1250000000) := by row
lemma row_10357 : Row 10357 ((2487085825859 : ℝ) / 1000000000000) ((2487085827127 : ℝ) / 1000000000000) ((5560320141 : ℝ) / 2500000000) ((4448256153 : ℝ) / 2000000000) ((3698167159 : ℝ) / 400000000) ((23113544749 : ℝ) / 2500000000) := by row
lemma row_10369 : Row 10369 ((1243591189457 : ℝ) / 500000000000) ((2487182380183 : ℝ) / 1000000000000) ((22242532961 : ℝ) / 10000000000) ((11121266581 : ℝ) / 5000000000) ((18493151727 : ℝ) / 2000000000) ((1444777479 : ℝ) / 156250000) := by row
lemma row_10391 : Row 10391 ((2487278820229 : ℝ) / 1000000000000) ((2487278821499 : ℝ) / 1000000000000) ((22244824857 : ℝ) / 10000000000) ((11122412529 : ℝ) / 5000000000) ((2890217289 : ℝ) / 312500000) ((92486953269 : ℝ) / 10000000000) := by row
lemma row_10399 : Row 10399 ((2487375057357 : ℝ) / 1000000000000) ((621843764657 : ℝ) / 250000000000) ((1112282847 : ℝ) / 500000000) ((22245657141 : ℝ) / 10000000000) ((11561831157 : ℝ) / 1250000000) ((92494649277 : ℝ) / 10000000000) := by row
lemma row_10427 : Row 10427 ((2487471220449 : ℝ) / 1000000000000) ((2487471221721 : ℝ) / 1000000000000) ((22248563657 : ℝ) / 10000000000) ((11124281929 : ℝ) / 5000000000) ((92521538737 : ℝ) / 10000000000) ((46260769379 : ℝ) / 5000000000) := by row
lemma row_10429 : Row 10429 ((2487567125311 : ℝ) / 1000000000000) ((310945890823 : ℝ) / 125000000000) ((22248770949 : ℝ) / 10000000000) ((444975423 : ℝ) / 200000000) ((92523456651 : ℝ) / 10000000000) ((2891358021 : ℝ) / 312500000) := by row
lemma row_10433 : Row 10433 ((2487663011781 : ℝ) / 1000000000000) ((497532602611 : ℝ) / 200000000000) ((111245927 : ℝ) / 50000000) ((22249185601 : ℝ) / 10000000000) ((46263645687 : ℝ) / 5000000000) ((18505458279 : ℝ) / 2000000000) := by row
lemma row_10453 : Row 10453 ((155484928843 : ℝ) / 62500000000) ((2487758862763 : ℝ) / 1000000000000) ((22251255017 : ℝ) / 10000000000) ((11125627609 : ℝ) / 5000000000) ((18509288593 : ℝ) / 2000000000) ((46273221493 : ℝ) / 5000000000) := by row
lemma row_10457 : Row 10457 ((2487854527803 : ℝ) / 1000000000000) ((2487854529079 : ℝ) / 1000000000000) ((11125834207 : ℝ) / 5000000000) ((4450333723 : ℝ) / 2000000000) ((18510053777 : ℝ) / 2000000000) ((46275134453 : ℝ) / 5000000000) := by row
lemma row_10459 : Row 10459 ((621987539381 : ℝ) / 250000000000) ((2487950158801 : ℝ) / 1000000000000) ((22251875047 : ℝ) / 10000000000) ((1390742203 : ℝ) / 625000000) ((92552181297 : ℝ) / 10000000000) ((46276090659 : ℝ) / 5000000000) := by row
lemma row_10463 : Row 10463 ((2488045768959 : ℝ) / 1000000000000) ((2488045770237 : ℝ) / 1000000000000) ((22252288181 : ℝ) / 10000000000) ((11126144191 : ℝ) / 5000000000) ((92556005023 : ℝ) / 10000000000) ((23139001261 : ℝ) / 2500000000) := by row
lemma row_10477 : Row 10477 ((2488141343841 : ℝ) / 1000000000000) ((15550883407 : ℝ) / 6250000000) ((11126866387 : ℝ) / 5000000000) ((890149319 : ℝ) / 400000000) ((92569376563 : ℝ) / 10000000000) ((11571172073 : ℝ) / 1250000000) := by row
lemma row_10487 : Row 10487 ((248823679101 : ℝ) / 100000000000) ((248823679229 : ℝ) / 100000000000) ((22254763317 : ℝ) / 10000000000) ((11127381759 : ℝ) / 5000000000) ((11572364591 : ℝ) / 1250000000) ((92578916749 : ℝ) / 10000000000) := by row
lemma row_10499 : Row 10499 ((497666429433 : ℝ) / 200000000000) ((1244166074223 : ℝ) / 500000000000) ((5563999633 : ℝ) / 2500000000) ((22255998733 : ℝ) / 10000000000) ((3703614117 : ℝ) / 400000000) ((46295176473 : ℝ) / 5000000000) := by row
lemma row_10501 : Row 10501 ((2488427394331 : ℝ) / 1000000000000) ((2488427395613 : ℝ) / 1000000000000) ((22256204249 : ℝ) / 10000000000) ((445124089 : ℝ) / 200000000) ((92592257687 : ℝ) / 10000000000) ((23148064427 : ℝ) / 2500000000) := by row
lemma row_10513 : Row 10513 ((622130655839 : ℝ) / 250000000000) ((2488522624639 : ℝ) / 1000000000000) ((22257437641 : ℝ) / 10000000000) ((11128718921 : ℝ) / 5000000000) ((18520735729 : ℝ) / 2000000000) ((46301839333 : ℝ) / 5000000000) := by row
lemma row_10529 : Row 10529 ((2488617743683 : ℝ) / 1000000000000) ((2488617744967 : ℝ) / 1000000000000) ((1112953987 : ℝ) / 500000000) ((22259079941 : ℝ) / 10000000000) ((11577360791 : ℝ) / 1250000000) ((92618886349 : ℝ) / 10000000000) := by row
lemma row_10531 : Row 10531 ((311089089933 : ℝ) / 125000000000) ((2488712720749 : ℝ) / 1000000000000) ((22259284807 : ℝ) / 10000000000) ((1391205313 : ℝ) / 625000000) ((92620785663 : ℝ) / 10000000000) ((23155196421 : ℝ) / 2500000000) := by row
lemma row_10559 : Row 10559 ((2488807677207 : ℝ) / 1000000000000) ((2488807678493 : ℝ) / 1000000000000) ((4452430247 : ℝ) / 2000000000) ((5565537859 : ℝ) / 2500000000) ((23161834637 : ℝ) / 2500000000) ((92647338569 : ℝ) / 10000000000) := by row
lemma row_10567 : Row 10567 ((497780476629 : ℝ) / 200000000000) ((155556399027 : ℝ) / 62500000000) ((5565742167 : ℝ) / 2500000000) ((22262968869 : ℝ) / 10000000000) ((46327456077 : ℝ) / 5000000000) ((3706196487 : ℝ) / 400000000) := by row
lemma row_10589 : Row 10589 ((2488997017383 : ℝ) / 1000000000000) ((2488997018671 : ℝ) / 1000000000000) ((22265213077 : ℝ) / 10000000000) ((11132606639 : ℝ) / 5000000000) ((23168927511 : ℝ) / 2500000000) ((18535142013 : ℝ) / 2000000000) := by row
lemma row_10597 : Row 10597 ((1244545727503 : ℝ) / 500000000000) ((497818291259 : ℝ) / 200000000000) ((11133013973 : ℝ) / 5000000000) ((22266028147 : ℝ) / 10000000000) ((92683262201 : ℝ) / 10000000000) ((46341631111 : ℝ) / 5000000000) := by row
lemma row_10601 : Row 10601 ((311148227667 : ℝ) / 125000000000) ((1244592911313 : ℝ) / 500000000000) ((5566608781 : ℝ) / 2500000000) ((890657413 : ℝ) / 400000000) ((46343518071 : ℝ) / 5000000000) ((92687036163 : ℝ) / 10000000000) := by row
lemma row_10607 : Row 10607 ((2489280152059 : ℝ) / 1000000000000) ((49785603067 : ℝ) / 20000000000) ((22267045573 : ℝ) / 10000000000) ((11133522887 : ℝ) / 5000000000) ((18538538877 : ℝ) / 2000000000) ((46346347203 : ℝ) / 5000000000) := by row
lemma row_10613 : Row 10613 ((2489374429423 : ℝ) / 1000000000000) ((497874886143 : ℝ) / 200000000000) ((22267655639 : ℝ) / 10000000000) ((139172849 : ℝ) / 62500000) ((92698349427 : ℝ) / 10000000000) ((11587293681 : ℝ) / 1250000000) := by row
lemma row_10627 : Row 10627 ((2489468653487 : ℝ) / 1000000000000) ((124473432739 : ℝ) / 50000000000) ((22269077643 : ℝ) / 10000000000) ((5567269461 : ℝ) / 2500000000) ((92711532103 : ℝ) / 10000000000) ((23177883031 : ℝ) / 2500000000) := by row
lemma row_10631 : Row 10631 ((2489562753421 : ℝ) / 1000000000000) ((497912550943 : ℝ) / 200000000000) ((22269483549 : ℝ) / 10000000000) ((17815587 : ℝ) / 8000000) ((2897352981 : ℝ) / 312500000) ((92715295413 : ℝ) / 10000000000) := by row
lemma row_10639 : Row 10639 ((2489656817949 : ℝ) / 1000000000000) ((622414204811 : ℝ) / 250000000000) ((5567573713 : ℝ) / 2500000000) ((22270295053 : ℝ) / 10000000000) ((3708912709 : ℝ) / 400000000) ((46361408873 : ℝ) / 5000000000) := by row
lemma row_10651 : Row 10651 ((497950162349 : ℝ) / 200000000000) ((2489750813041 : ℝ) / 1000000000000) ((11135755271 : ℝ) / 5000000000) ((22271510743 : ℝ) / 10000000000) ((724485083 : ℝ) / 78125000) ((18546818129 : ℝ) / 2000000000) := by row
lemma row_10657 : Row 10657 ((1244922349821 : ℝ) / 500000000000) ((2489844700939 : ℝ) / 1000000000000) ((11136058909 : ℝ) / 5000000000) ((22272118019 : ℝ) / 10000000000) ((11592465289 : ℝ) / 1250000000) ((92739722333 : ℝ) / 10000000000) := by row
lemma row_10663 : Row 10663 ((62248463367 : ℝ) / 25000000000) ((1244969267989 : ℝ) / 500000000000) ((4454544943 : ℝ) / 2000000000) ((5568181229 : ℝ) / 2500000000) ((9274535083 : ℝ) / 1000000000) ((92745350851 : ℝ) / 10000000000) := by row
lemma row_10667 : Row 10667 ((2490032316917 : ℝ) / 1000000000000) ((311254039777 : ℝ) / 125000000000) ((22273129103 : ℝ) / 10000000000) ((2784141163 : ℝ) / 1250000000) ((11593637677 : ℝ) / 1250000000) ((92749101437 : ℝ) / 10000000000) := by row
lemma row_10687 : Row 10687 ((2490126063987 : ℝ) / 1000000000000) ((2490126065287 : ℝ) / 1000000000000) ((11137574263 : ℝ) / 5000000000) ((22275148727 : ℝ) / 10000000000) ((3710713331 : ℝ) / 400000000) ((5797989581 : ℝ) / 625000000) := by row
lemma row_10691 : Row 10691 ((77819363613 : ℝ) / 31250000000) ((2490219636917 : ℝ) / 1000000000000) ((5568887977 : ℝ) / 2500000000) ((22275552109 : ℝ) / 10000000000) ((1159644693 : ℝ) / 125000000) ((92771575461 : ℝ) / 10000000000) := by row
lemma row_10709 : Row 10709 ((498062634447 : ℝ) / 200000000000) ((2490313173537 : ℝ) / 1000000000000) ((22277365061 : ℝ) / 10000000000) ((11138682631 : ℝ) / 5000000000) ((46394198937 : ℝ) / 5000000000) ((18557679579 : ℝ) / 2000000000) := by row
lemma row_10711 : Row 10711 ((498081310327 : ℝ) / 200000000000) ((1245203276469 : ℝ) / 500000000000) ((11138783157 : ℝ) / 5000000000) ((4455513303 : ℝ) / 2000000000) ((92790265287 : ℝ) / 10000000000) ((23197566327 : ℝ) / 2500000000) := by row
lemma row_10723 : Row 10723 ((2490499913599 : ℝ) / 1000000000000) ((2490499914903 : ℝ) / 1000000000000) ((22278772959 : ℝ) / 10000000000) ((556969329 : ℝ) / 250000000) ((23200365613 : ℝ) / 2500000000) ((92801462473 : ℝ) / 10000000000) := by row
lemma row_10729 : Row 10729 ((1245296585541 : ℝ) / 500000000000) ((2490593172387 : ℝ) / 1000000000000) ((22279375721 : ℝ) / 10000000000) ((11139687961 : ℝ) / 5000000000) ((5800441021 : ℝ) / 625000000) ((92807056357 : ℝ) / 10000000000) := by row
lemma row_10733 : Row 10733 ((2490686376413 : ℝ) / 1000000000000) ((2490686377719 : ℝ) / 1000000000000) ((11139888677 : ℝ) / 5000000000) ((4455955511 : ℝ) / 2000000000) ((46405391927 : ℝ) / 5000000000) ((742486271 : ℝ) / 80000000) := by row
lemma row_10739 : Row 10739 ((19459215211 : ℝ) / 7812500000) ((498155909663 : ℝ) / 200000000000) ((11140189747 : ℝ) / 5000000000) ((4456075939 : ℝ) / 2000000000) ((5801023283 : ℝ) / 625000000) ((92816372549 : ℝ) / 10000000000) := by row
lemma row_10753 : Row 10753 ((2490872665547 : ℝ) / 1000000000000) ((498174533371 : ℝ) / 200000000000) ((22281783039 : ℝ) / 10000000000) ((557044581 : ℝ) / 250000000) ((92829400633 : ℝ) / 10000000000) ((46414700327 : ℝ) / 5000000000) := by row
lemma row_10771 : Row 10771 ((49819313257 : ℝ) / 20000000000) ((2490965664159 : ℝ) / 1000000000000) ((1392724039 : ℝ) / 625000000) ((891343393 : ℝ) / 400000000) ((92846126153 : ℝ) / 10000000000) ((46423063087 : ℝ) / 5000000000) := by row
lemma row_10781 : Row 10781 ((124552925237 : ℝ) / 50000000000) ((49821170121 : ℝ) / 20000000000) ((4456916813 : ℝ) / 2000000000) ((11142292133 : ℝ) / 5000000000) ((18571081207 : ℝ) / 2000000000) ((11606925757 : ℝ) / 1250000000) := by row
lemma row_10789 : Row 10789 ((1245575630257 : ℝ) / 500000000000) ((99646050473 : ℝ) / 40000000000) ((11142691439 : ℝ) / 5000000000) ((22285383079 : ℝ) / 10000000000) ((18572564749 : ℝ) / 2000000000) ((46431411883 : ℝ) / 5000000000) := by row
lemma row_10799 : Row 10799 ((249124394751 : ℝ) / 100000000000) ((1245621974411 : ℝ) / 500000000000) ((22286380473 : ℝ) / 10000000000) ((11143190337 : ℝ) / 5000000000) ((11609011019 : ℝ) / 1250000000) ((92872088173 : ℝ) / 10000000000) := by row
lemma row_10831 : Row 10831 ((622834137169 : ℝ) / 250000000000) ((2491336549989 : ℝ) / 1000000000000) ((2786195739 : ℝ) / 1250000000) ((22289566113 : ℝ) / 10000000000) ((23225419177 : ℝ) / 2500000000) ((92901676729 : ℝ) / 10000000000) := by row
lemma row_10837 : Row 10837 ((1245714438127 : ℝ) / 500000000000) ((9732144053 : ℝ) / 3906250000) ((11145081011 : ℝ) / 5000000000) ((22290162223 : ℝ) / 10000000000) ((92907214829 : ℝ) / 10000000000) ((1858144297 : ℝ) / 200000000) := by row
lemma row_10847 : Row 10847 ((1245760576357 : ℝ) / 500000000000) ((2491521154029 : ℝ) / 1000000000000) ((11145577363 : ℝ) / 5000000000) ((22291154927 : ℝ) / 10000000000) ((4645821911 : ℝ) / 500000000) ((92916438241 : ℝ) / 10000000000) := by row
lemma row_10853 : Row 10853 ((2491613344103 : ℝ) / 1000000000000) ((2491613345419 : ℝ) / 1000000000000) ((22291749861 : ℝ) / 10000000000) ((11145875031 : ℝ) / 5000000000) ((46460984087 : ℝ) / 5000000000) ((18584393639 : ℝ) / 2000000000) := by row
lemma row_10859 : Row 10859 ((99668219381 : ℝ) / 40000000000) ((1245852742921 : ℝ) / 500000000000) ((22292344633 : ℝ) / 10000000000) ((11146172417 : ℝ) / 5000000000) ((2903984221 : ℝ) / 312500000) ((92927495093 : ℝ) / 10000000000) := by row
lemma row_10861 : Row 10861 ((622949393509 : ℝ) / 250000000000) ((1245898787677 : ℝ) / 500000000000) ((22292542809 : ℝ) / 10000000000) ((2229254301 : ℝ) / 1000000000) ((23232334173 : ℝ) / 2500000000) ((92929336713 : ℝ) / 10000000000) := by row
lemma row_10867 : Row 10867 ((2491889646589 : ℝ) / 1000000000000) ((622972411977 : ℝ) / 250000000000) ((4458627419 : ℝ) / 2000000000) ((1393321081 : ℝ) / 625000000) ((72605359 : ℝ) / 7812500) ((92934859541 : ℝ) / 10000000000) := by row
lemma row_10883 : Row 10883 ((1245990834153 : ℝ) / 500000000000) ((1245990834813 : ℝ) / 500000000000) ((5573680021 : ℝ) / 2500000000) ((4458944057 : ℝ) / 2000000000) ((46474786083 : ℝ) / 5000000000) ((92949572187 : ℝ) / 10000000000) := by row
lemma row_10889 : Row 10889 ((1246036777367 : ℝ) / 500000000000) ((498414711211 : ℝ) / 200000000000) ((278691413 : ℝ) / 125000000) ((22295313241 : ℝ) / 10000000000) ((92955083833 : ℝ) / 10000000000) ((46477541927 : ℝ) / 5000000000) := by row
lemma row_10891 : Row 10891 ((2492165390531 : ℝ) / 1000000000000) ((2492165391853 : ℝ) / 1000000000000) ((5573877653 : ℝ) / 2500000000) ((22295510813 : ℝ) / 10000000000) ((4647846019 : ℝ) / 500000000) ((92956920401 : ℝ) / 10000000000) := by row
lemma row_10903 : Row 10903 ((311532151183 : ℝ) / 125000000000) ((2492257210787 : ℝ) / 1000000000000) ((22296695199 : ℝ) / 10000000000) ((111483477 : ℝ) / 50000000) ((92967932587 : ℝ) / 10000000000) ((1452623947 : ℝ) / 156250000) := by row
lemma row_10909 : Row 10909 ((2492348927339 : ℝ) / 1000000000000) ((2492348928663 : ℝ) / 1000000000000) ((22297286951 : ℝ) / 10000000000) ((1393580447 : ℝ) / 625000000) ((18594686829 : ℝ) / 2000000000) ((46486717083 : ℝ) / 5000000000) := by row
lemma row_10937 : Row 10937 ((2492440594769 : ℝ) / 1000000000000) ((1246220298047 : ℝ) / 500000000000) ((11150021851 : ℝ) / 5000000000) ((22300043903 : ℝ) / 10000000000) ((92999068143 : ℝ) / 10000000000) ((23249767041 : ℝ) / 2500000000) := by row
lemma row_10939 : Row 10939 ((3894581293 : ℝ) / 1562500000) ((1246266014423 : ℝ) / 500000000000) ((11150120157 : ℝ) / 5000000000) ((4460048103 : ℝ) / 2000000000) ((93000896631 : ℝ) / 10000000000) ((23250224163 : ℝ) / 2500000000) := by row
lemma row_10949 : Row 10949 ((1246311721777 : ℝ) / 500000000000) ((2492623444881 : ℝ) / 1000000000000) ((892048911 : ℝ) / 400000000) ((348456609 : ℝ) / 156250000) ((46505017029 : ℝ) / 5000000000) ((93010034079 : ℝ) / 10000000000) := by row
lemma row_10957 : Row 10957 ((498542955219 : ℝ) / 200000000000) ((2492714777423 : ℝ) / 1000000000000) ((22302008029 : ℝ) / 10000000000) ((2230200823 : ℝ) / 1000000000) ((46508668997 : ℝ) / 5000000000) ((18603467603 : ℝ) / 2000000000) := by row
lemma row_10973 : Row 10973 ((77900188811 : ℝ) / 31250000000) ((2492806043281 : ℝ) / 1000000000000) ((22303576633 : ℝ) / 10000000000) ((11151788417 : ℝ) / 5000000000) ((93031929879 : ℝ) / 10000000000) ((930319299 : ℝ) / 100000000) := by row
lemma row_10979 : Row 10979 ((623224293683 : ℝ) / 250000000000) ((1246448588031 : ℝ) / 500000000000) ((22304164207 : ℝ) / 10000000000) ((2788020551 : ℝ) / 1250000000) ((726854659 : ℝ) / 78125000) ((93037396373 : ℝ) / 10000000000) := by row
lemma row_10987 : Row 10987 ((623247064427 : ℝ) / 250000000000) ((2492988259039 : ℝ) / 1000000000000) ((11152473543 : ℝ) / 5000000000) ((22304947287 : ℝ) / 10000000000) ((93044680337 : ℝ) / 10000000000) ((46522340179 : ℝ) / 5000000000) := by row
lemma row_10993 : Row 10993 ((623269818591 : ℝ) / 250000000000) ((155817454731 : ℝ) / 62500000000) ((22305533831 : ℝ) / 10000000000) ((1394095877 : ℝ) / 625000000) ((18610027969 : ℝ) / 2000000000) ((46525069933 : ℝ) / 5000000000) := by row
lemma row_11003 : Row 11003 ((1246585120671 : ℝ) / 500000000000) ((99726809707 : ℝ) / 40000000000) ((22306510951 : ℝ) / 10000000000) ((1394156947 : ℝ) / 625000000) ((11632404051 : ℝ) / 1250000000) ((93059232429 : ℝ) / 10000000000) := by row
lemma row_11027 : Row 11027 ((1246630562823 : ℝ) / 500000000000) ((124663056349 : ℝ) / 50000000000) ((22308852033 : ℝ) / 10000000000) ((11154426117 : ℝ) / 5000000000) ((93081020887 : ℝ) / 10000000000) ((23270255227 : ℝ) / 2500000000) := by row
lemma row_11047 : Row 11047 ((1246675906071 : ℝ) / 500000000000) ((2493351813477 : ℝ) / 1000000000000) ((5577699657 : ℝ) / 2500000000) ((22310798829 : ℝ) / 10000000000) ((46549570879 : ℝ) / 5000000000) ((93099141779 : ℝ) / 10000000000) := by row
lemma row_11057 : Row 11057 ((498688466891 : ℝ) / 200000000000) ((2493442335791 : ℝ) / 1000000000000) ((22311770463 : ℝ) / 10000000000) ((2788971333 : ℝ) / 1250000000) ((18621637979 : ℝ) / 2000000000) ((23277047479 : ℝ) / 2500000000) := by row
lemma row_11059 : Row 11059 ((2493532774899 : ℝ) / 1000000000000) ((623383194059 : ℝ) / 250000000000) ((22311964713 : ℝ) / 10000000000) ((11155982457 : ℝ) / 5000000000) ((4655499927 : ℝ) / 500000000) ((93109998561 : ℝ) / 10000000000) := by row
lemma row_11069 : Row 11069 ((2493623198987 : ℝ) / 1000000000000) ((99744928013 : ℝ) / 40000000000) ((1115646769 : ℝ) / 500000000) ((22312935581 : ℝ) / 10000000000) ((93119036863 : ℝ) / 10000000000) ((23279759221 : ℝ) / 2500000000) := by row
lemma row_11071 : Row 11071 ((311714192673 : ℝ) / 125000000000) ((2493713542723 : ℝ) / 1000000000000) ((22313129397 : ℝ) / 10000000000) ((11156564799 : ℝ) / 5000000000) ((23280210887 : ℝ) / 2500000000) ((93120843569 : ℝ) / 10000000000) := by row
lemma row_11083 : Row 11083 ((2493803867461 : ℝ) / 1000000000000) ((2493803868801 : ℝ) / 1000000000000) ((4462858537 : ℝ) / 2000000000) ((11157146443 : ℝ) / 5000000000) ((93131676807 : ℝ) / 10000000000) ((23282919207 : ℝ) / 2500000000) := by row
lemma row_11087 : Row 11087 ((1246947047869 : ℝ) / 500000000000) ((2493894097079 : ℝ) / 1000000000000) ((22314680137 : ℝ) / 10000000000) ((11157340169 : ℝ) / 5000000000) ((93135285287 : ℝ) / 10000000000) ((23283821327 : ℝ) / 2500000000) := by row
lemma row_11093 : Row 11093 ((1246992145731 : ℝ) / 500000000000) ((623496073201 : ℝ) / 250000000000) ((11157630513 : ℝ) / 5000000000) ((22315261227 : ℝ) / 10000000000) ((93140695567 : ℝ) / 10000000000) ((23285173897 : ℝ) / 2500000000) := by row
lemma row_11113 : Row 11113 ((2494074438401 : ℝ) / 1000000000000) ((38969913121 : ℝ) / 15625000000) ((22317194811 : ℝ) / 10000000000) ((5579298753 : ℝ) / 2500000000) ((93158708721 : ℝ) / 10000000000) ((46579354371 : ℝ) / 5000000000) := by row
lemma row_11117 : Row 11117 ((2494164423103 : ℝ) / 1000000000000) ((2494164424447 : ℝ) / 1000000000000) ((11158790553 : ℝ) / 5000000000) ((22317581307 : ℝ) / 10000000000) ((46581153731 : ℝ) / 5000000000) ((93162307483 : ℝ) / 10000000000) := by row
lemma row_11119 : Row 11119 ((623563593857 : ℝ) / 250000000000) ((2494254376773 : ℝ) / 1000000000000) ((4463554839 : ℝ) / 2000000000) ((5579443599 : ℝ) / 2500000000) ((93164106347 : ℝ) / 10000000000) ((727844581 : ℝ) / 78125000) := by row
lemma row_11131 : Row 11131 ((2494344311573 : ℝ) / 1000000000000) ((2494344312919 : ℝ) / 1000000000000) ((11159465963 : ℝ) / 5000000000) ((22318932127 : ℝ) / 10000000000) ((1455857701 : ℝ) / 156250000) ((18634978577 : ℝ) / 2000000000) := by row
lemma row_11149 : Row 11149 ((62360853769 : ℝ) / 25000000000) ((2494434152107 : ℝ) / 1000000000000) ((22320665933 : ℝ) / 10000000000) ((11160333067 : ℝ) / 5000000000) ((93191050857 : ℝ) / 10000000000) ((46595525439 : ℝ) / 5000000000) := by row
lemma row_11159 : Row 11159 ((1247261922451 : ℝ) / 500000000000) ((1995619077 : ℝ) / 800000000) ((22321627931 : ℝ) / 10000000000) ((5580407033 : ℝ) / 2500000000) ((93200016251 : ℝ) / 10000000000) ((5825001017 : ℝ) / 625000000) := by row
lemma row_11161 : Row 11161 ((1247306729333 : ℝ) / 500000000000) ((498922692003 : ℝ) / 200000000000) ((2790227527 : ℝ) / 1250000000) ((22321820417 : ℝ) / 10000000000) ((46600904183 : ℝ) / 5000000000) ((93201808387 : ℝ) / 10000000000) := by row
lemma row_11171 : Row 11171 ((623675764093 : ℝ) / 250000000000) ((1247351528861 : ℝ) / 500000000000) ((2232278107 : ℝ) / 1000000000) ((22322781271 : ℝ) / 10000000000) ((745686113 : ℝ) / 80000000) ((46605382073 : ℝ) / 5000000000) := by row
lemma row_11173 : Row 11173 ((155924535867 : ℝ) / 62500000000) ((2494792575223 : ℝ) / 1000000000000) ((11161486563 : ℝ) / 5000000000) ((22322973327 : ℝ) / 10000000000) ((18642510863 : ℝ) / 2000000000) ((2912892323 : ℝ) / 312500000) := by row
lemma row_11177 : Row 11177 ((623720518837 : ℝ) / 250000000000) ((24948820767 : ℝ) / 10000000000) ((178586857 : ℝ) / 80000000) ((11161678663 : ℝ) / 5000000000) ((93216133733 : ℝ) / 10000000000) ((46608066877 : ℝ) / 5000000000) := by row
lemma row_11197 : Row 11197 ((1247485772397 : ℝ) / 500000000000) ((2494971546147 : ℝ) / 1000000000000) ((22325274839 : ℝ) / 10000000000) ((139532969 : ℝ) / 62500000) ((5827125727 : ℝ) / 625000000) ((93234011653 : ℝ) / 10000000000) := by row
lemma row_11213 : Row 11213 ((249506085443 : ℝ) / 100000000000) ((311882606973 : ℝ) / 125000000000) ((22326806281 : ℝ) / 10000000000) ((11163403241 : ℝ) / 5000000000) ((46624145487 : ℝ) / 5000000000) ((18649658199 : ℝ) / 2000000000) := by row
lemma row_11239 : Row 11239 ((2495150036629 : ℝ) / 1000000000000) ((77973438687 : ℝ) / 31250000000) ((22329289721 : ℝ) / 10000000000) ((11164644961 : ℝ) / 5000000000) ((18654290301 : ℝ) / 2000000000) ((46635725763 : ℝ) / 5000000000) := by row
lemma row_11243 : Row 11243 ((623809753129 : ℝ) / 250000000000) ((155952438367 : ℝ) / 62500000000) ((2791208903 : ℝ) / 1250000000) ((893186857 : ℝ) / 400000000) ((93275009907 : ℝ) / 10000000000) ((11659376241 : ℝ) / 1250000000) := by row
lemma row_11251 : Row 11251 ((2495327956747 : ℝ) / 1000000000000) ((311915994763 : ℝ) / 125000000000) ((22330433779 : ℝ) / 10000000000) ((1116521699 : ℝ) / 500000000) ((18656424583 : ℝ) / 2000000000) ((11660265367 : ℝ) / 1250000000) := by row
lemma row_11257 : Row 11257 ((499083367547 : ℝ) / 200000000000) ((2495416839093 : ℝ) / 1000000000000) ((11165502651 : ℝ) / 5000000000) ((22331005503 : ℝ) / 10000000000) ((93287454353 : ℝ) / 10000000000) ((46643727187 : ℝ) / 5000000000) := by row
lemma row_11261 : Row 11261 ((2495505671349 : ℝ) / 1000000000000) ((623876418177 : ℝ) / 250000000000) ((2233138613 : ℝ) / 1000000000) ((22331386331 : ℝ) / 10000000000) ((46645503533 : ℝ) / 5000000000) ((93291007087 : ℝ) / 10000000000) := by row
lemma row_11273 : Row 11273 ((2495594473409 : ℝ) / 1000000000000) ((2495594474769 : ℝ) / 1000000000000) ((4466505543 : ℝ) / 2000000000) ((5583131979 : ℝ) / 2500000000) ((2332541441 : ℝ) / 250000000) ((93301657661 : ℝ) / 10000000000) := by row
lemma row_11279 : Row 11279 ((124784159047 : ℝ) / 50000000000) ((2495683182301 : ℝ) / 1000000000000) ((5583274501 : ℝ) / 2500000000) ((4466619641 : ℝ) / 2000000000) ((23326744669 : ℝ) / 2500000000) ((93306978697 : ℝ) / 10000000000) := by row
lemma row_11287 : Row 11287 ((1247885920641 : ℝ) / 500000000000) ((623942960661 : ℝ) / 250000000000) ((11166928933 : ℝ) / 5000000000) ((22333858067 : ℝ) / 10000000000) ((93314068989 : ℝ) / 10000000000) ((9331406901 : ℝ) / 1000000000) := by row
lemma row_11299 : Row 11299 ((2495860438783 : ℝ) / 1000000000000) ((1247930220073 : ℝ) / 500000000000) ((11167498271 : ℝ) / 5000000000) ((22334996743 : ℝ) / 10000000000) ((46662347521 : ℝ) / 5000000000) ((93324695063 : ℝ) / 10000000000) := by row
lemma row_11311 : Row 11311 ((249594894219 : ℝ) / 100000000000) ((1247974471777 : ℝ) / 500000000000) ((22336133879 : ℝ) / 10000000000) ((69800419 : ℝ) / 31250000) ((18667061963 : ℝ) / 2000000000) ((23333827459 : ℝ) / 2500000000) := by row
lemma row_11317 : Row 11317 ((1248018675851 : ℝ) / 500000000000) ((2496037353067 : ℝ) / 1000000000000) ((22336702047 : ℝ) / 10000000000) ((2792087781 : ℝ) / 1250000000) ((93340612979 : ℝ) / 10000000000) ((93340613 : ℝ) / 10000000) := by row
lemma row_11321 : Row 11321 ((1248062857171 : ℝ) / 500000000000) ((624031428927 : ℝ) / 250000000000) ((22337080641 : ℝ) / 10000000000) ((11168540421 : ℝ) / 5000000000) ((4667207343 : ℝ) / 500000000) ((93344146881 : ℝ) / 10000000000) := by row
lemma row_11329 : Row 11329 ((2496214045761 : ℝ) / 1000000000000) ((312026755891 : ℝ) / 125000000000) ((2792229673 : ℝ) / 1250000000) ((4467567517 : ℝ) / 2000000000) ((46675605439 : ℝ) / 5000000000) ((93351210899 : ℝ) / 10000000000) := by row
lemma row_11351 : Row 11351 ((499260462961 : ℝ) / 200000000000) ((2496302316173 : ℝ) / 1000000000000) ((22339915379 : ℝ) / 10000000000) ((1116995779 : ℝ) / 500000000) ((93370611237 : ℝ) / 10000000000) ((46685305629 : ℝ) / 5000000000) := by row
lemma row_11353 : Row 11353 ((2496390412769 : ℝ) / 1000000000000) ((1248195207069 : ℝ) / 500000000000) ((22340104067 : ℝ) / 10000000000) ((5585026067 : ℝ) / 2500000000) ((93372373041 : ℝ) / 10000000000) ((46686186531 : ℝ) / 5000000000) := by row
lemma row_11369 : Row 11369 ((1248239247607 : ℝ) / 500000000000) ((312059812073 : ℝ) / 125000000000) ((5585403061 : ℝ) / 2500000000) ((4468322489 : ℝ) / 2000000000) ((93386456311 : ℝ) / 10000000000) ((23346614083 : ℝ) / 2500000000) := by row
lemma row_11383 : Row 11383 ((2496566453697 : ℝ) / 1000000000000) ((624141613767 : ℝ) / 250000000000) ((22342929973 : ℝ) / 10000000000) ((11171465087 : ℝ) / 5000000000) ((93398762923 : ℝ) / 10000000000) ((1459355671 : ℝ) / 156250000) := by row
lemma row_11393 : Row 11393 ((78020447 : ℝ) / 31250000) ((624163576343 : ℝ) / 250000000000) ((2234387011 : ℝ) / 1000000000) ((22343870311 : ℝ) / 10000000000) ((2918985753 : ℝ) / 312500000) ((93407544117 : ℝ) / 10000000000) := by row
lemma row_11399 : Row 11399 ((1248371038597 : ℝ) / 500000000000) ((2496742078567 : ℝ) / 1000000000000) ((22344433753 : ℝ) / 10000000000) ((11172216977 : ℝ) / 5000000000) ((46706404551 : ℝ) / 5000000000) ((93412809123 : ℝ) / 10000000000) := by row
lemma row_11411 : Row 11411 ((2496829804187 : ℝ) / 1000000000000) ((2496829805561 : ℝ) / 1000000000000) ((2793195007 : ℝ) / 1250000000) ((22345560257 : ℝ) / 10000000000) ((23355832701 : ℝ) / 2500000000) ((3736933233 : ℝ) / 400000000) := by row
lemma row_11423 : Row 11423 ((99876697557 : ℝ) / 40000000000) ((24969174403 : ℝ) / 10000000000) ((2793335631 : ℝ) / 1250000000) ((22346685249 : ℝ) / 10000000000) ((93433841447 : ℝ) / 10000000000) ((23358460367 : ℝ) / 2500000000) := by row
lemma row_11437 : Row 11437 ((1248502490801 : ℝ) / 500000000000) ((1248502491489 : ℝ) / 500000000000) ((22347995887 : ℝ) / 10000000000) ((2793499511 : ℝ) / 1250000000) ((93446089917 : ℝ) / 10000000000) ((46723044969 : ℝ) / 5000000000) := by row
lemma row_11443 : Row 11443 ((1248546208559 : ℝ) / 500000000000) ((499418483699 : ℝ) / 200000000000) ((22348557131 : ℝ) / 10000000000) ((5587139333 : ℝ) / 2500000000) ((93451334673 : ℝ) / 10000000000) ((46725667347 : ℝ) / 5000000000) := by row
lemma row_11447 : Row 11447 ((624294951697 : ℝ) / 250000000000) ((1248589904083 : ℝ) / 500000000000) ((22348931113 : ℝ) / 10000000000) ((11174465657 : ℝ) / 5000000000) ((93454829649 : ℝ) / 10000000000) ((9345482967 : ℝ) / 1000000000) := by row
lemma row_11467 : Row 11467 ((2497267165921 : ℝ) / 1000000000000) ((24972671673 : ℝ) / 10000000000) ((4470159771 : ℝ) / 2000000000) ((1396924941 : ℝ) / 625000000) ((9347228623 : ℝ) / 1000000000) ((93472286251 : ℝ) / 10000000000) := by row
lemma row_11471 : Row 11471 ((156084648293 : ℝ) / 62500000000) ((624338593517 : ℝ) / 250000000000) ((2235117197 : ℝ) / 1000000000) ((22351172171 : ℝ) / 10000000000) ((23368943473 : ℝ) / 2500000000) ((93475773913 : ℝ) / 10000000000) := by row
lemma row_11483 : Row 11483 ((499488309809 : ℝ) / 200000000000) ((1248720775213 : ℝ) / 500000000000) ((11176145227 : ℝ) / 5000000000) ((4470458131 : ℝ) / 2000000000) ((93486229587 : ℝ) / 10000000000) ((11685778701 : ℝ) / 1250000000) := by row
lemma row_11489 : Row 11489 ((2497528634301 : ℝ) / 1000000000000) ((2497528635683 : ℝ) / 1000000000000) ((2235284921 : ℝ) / 1000000000) ((22352849411 : ℝ) / 10000000000) ((46745726669 : ℝ) / 5000000000) ((93491453359 : ℝ) / 10000000000) := by row
lemma row_11491 : Row 11491 ((1248807837039 : ℝ) / 500000000000) ((2497615675461 : ℝ) / 1000000000000) ((22353035391 : ℝ) / 10000000000) ((2794129449 : ℝ) / 1250000000) ((46746596991 : ℝ) / 5000000000) ((93493194003 : ℝ) / 10000000000) := by row
lemma row_11497 : Row 11497 ((499540539741 : ℝ) / 200000000000) ((2497702700089 : ℝ) / 1000000000000) ((22353593717 : ℝ) / 10000000000) ((11176796959 : ℝ) / 5000000000) ((93498414097 : ℝ) / 10000000000) ((46749207059 : ℝ) / 5000000000) := by row
lemma row_11503 : Row 11503 ((624447419479 : ℝ) / 250000000000) ((2497789679301 : ℝ) / 1000000000000) ((22354151721 : ℝ) / 10000000000) ((11177075961 : ℝ) / 5000000000) ((730497121 : ℝ) / 78125000) ((93503631509 : ℝ) / 10000000000) := by row
lemma row_11519 : Row 11519 ((2497876611759 : ℝ) / 1000000000000) ((499575322629 : ℝ) / 200000000000) ((22355638157 : ℝ) / 10000000000) ((11177819179 : ℝ) / 5000000000) ((93517531239 : ℝ) / 10000000000) ((4675876563 : ℝ) / 500000000) := by row
lemma row_11527 : Row 11527 ((49959268497 : ℝ) / 20000000000) ((2497963426237 : ℝ) / 1000000000000) ((11178190259 : ℝ) / 5000000000) ((22356380719 : ℝ) / 10000000000) ((23381118469 : ℝ) / 2500000000) ((93524473897 : ℝ) / 10000000000) := by row
lemma row_11549 : Row 11549 ((2498050177691 : ℝ) / 1000000000000) ((2498050179079 : ℝ) / 1000000000000) ((11179209537 : ℝ) / 5000000000) ((894336771 : ℝ) / 400000000) ((93543541311 : ℝ) / 10000000000) ((23385885333 : ℝ) / 2500000000) := by row
lemma row_11551 : Row 11551 ((1249068382637 : ℝ) / 500000000000) ((2498136766663 : ℝ) / 1000000000000) ((2794825523 : ℝ) / 1250000000) ((4471720877 : ℝ) / 2000000000) ((5846579557 : ℝ) / 625000000) ((93545272933 : ℝ) / 10000000000) := by row
lemma row_11579 : Row 11579 ((499644667573 : ℝ) / 200000000000) ((499644667851 : ℝ) / 200000000000) ((22361192007 : ℝ) / 10000000000) ((1397574513 : ℝ) / 625000000) ((46784741953 : ℝ) / 5000000000) ((93569483927 : ℝ) / 10000000000) := by row
lemma row_11587 : Row 11587 ((624577425277 : ℝ) / 250000000000) ((2498309702499 : ℝ) / 1000000000000) ((22361930113 : ℝ) / 10000000000) ((11180965157 : ℝ) / 5000000000) ((93576390579 : ℝ) / 10000000000) ((467881953 : ℝ) / 50000000) := by row
lemma row_11593 : Row 11593 ((624599001181 : ℝ) / 250000000000) ((624599001529 : ℝ) / 250000000000) ((22362483323 : ℝ) / 10000000000) ((5590620881 : ℝ) / 2500000000) ((2924423983 : ℝ) / 312500000) ((93581567477 : ℝ) / 10000000000) := by row
lemma row_11597 : Row 11597 ((2498482263673 : ℝ) / 1000000000000) ((1249241132533 : ℝ) / 500000000000) ((22362851953 : ℝ) / 10000000000) ((11181426077 : ℝ) / 5000000000) ((93585017219 : ℝ) / 10000000000) ((2339625431 : ℝ) / 250000000) := by row
lemma row_11617 : Row 11617 ((249856849287 : ℝ) / 100000000000) ((312321061783 : ℝ) / 125000000000) ((4472938599 : ℝ) / 2000000000) ((5591173299 : ℝ) / 2500000000) ((18720449641 : ℝ) / 2000000000) ((46801124113 : ℝ) / 5000000000) := by row
lemma row_11621 : Row 11621 ((2498654573613 : ℝ) / 1000000000000) ((78082955469 : ℝ) / 31250000000) ((22365060783 : ℝ) / 10000000000) ((2795632623 : ℝ) / 1250000000) ((46802845421 : ℝ) / 5000000000) ((93605690863 : ℝ) / 10000000000) := by row
lemma row_11633 : Row 11633 ((2498740624727 : ℝ) / 1000000000000) ((2498740626123 : ℝ) / 1000000000000) ((4473232661 : ℝ) / 2000000000) ((11183081753 : ℝ) / 5000000000) ((731375091 : ℝ) / 78125000) ((93616011669 : ℝ) / 10000000000) := by row
lemma row_11657 : Row 11657 ((99953063483 : ℝ) / 40000000000) ((312353323559 : ℝ) / 125000000000) ((22368364579 : ℝ) / 10000000000) ((1118418239 : ℝ) / 500000000) ((93636621359 : ℝ) / 10000000000) ((4681831069 : ℝ) / 500000000) := by row
lemma row_11677 : Row 11677 ((62472809311 : ℝ) / 25000000000) ((1249456186919 : ℝ) / 500000000000) ((4474039029 : ℝ) / 2000000000) ((11185097673 : ℝ) / 5000000000) ((9365376373 : ℝ) / 1000000000) ((93653763751 : ℝ) / 10000000000) := by row
lemma row_11681 : Row 11681 ((1249499005437 : ℝ) / 500000000000) ((2498998012273 : ℝ) / 1000000000000) ((11185280421 : ℝ) / 5000000000) ((22370561043 : ℝ) / 10000000000) ((93657188681 : ℝ) / 10000000000) ((46828594351 : ℝ) / 5000000000) := by row
lemma row_11689 : Row 11689 ((1249541809991 : ℝ) / 500000000000) ((1249541810691 : ℝ) / 500000000000) ((1118564591 : ℝ) / 500000000) ((22371292021 : ℝ) / 10000000000) ((46832017533 : ℝ) / 5000000000) ((93664035087 : ℝ) / 10000000000) := by row
lemma row_11699 : Row 11699 ((2499169170499 : ℝ) / 1000000000000) ((24991691719 : ℝ) / 10000000000) ((5593051191 : ℝ) / 2500000000) ((4474440993 : ℝ) / 2000000000) ((4683629323 : ℝ) / 500000000) ((93672586481 : ℝ) / 10000000000) := by row
lemma row_11701 : Row 11701 ((249925464789 : ℝ) / 100000000000) ((624813662323 : ℝ) / 250000000000) ((22372387249 : ℝ) / 10000000000) ((447447749 : ℝ) / 200000000) ((46837147931 : ℝ) / 5000000000) ((93674295883 : ℝ) / 10000000000) := by row
lemma row_11717 : Row 11717 ((249934011067 : ℝ) / 100000000000) ((2499340112073 : ℝ) / 1000000000000) ((22373845889 : ℝ) / 10000000000) ((2237384609 : ℝ) / 1000000000) ((46843980283 : ℝ) / 5000000000) ((93687960587 : ℝ) / 10000000000) := by row
lemma row_11719 : Row 11719 ((624856364187 : ℝ) / 250000000000) ((312428182269 : ℝ) / 125000000000) ((699188377 : ℝ) / 312500000) ((4474805653 : ℝ) / 2000000000) ((46844833671 : ℝ) / 5000000000) ((93689667363 : ℝ) / 10000000000) := by row
lemma row_11731 : Row 11731 ((124975539413 : ℝ) / 50000000000) ((499902157933 : ℝ) / 200000000000) ((2796890049 : ℝ) / 1250000000) ((22375120593 : ℝ) / 10000000000) ((18739980377 : ℝ) / 2000000000) ((46849950953 : ℝ) / 5000000000) := by row
lemma row_11743 : Row 11743 ((624899008121 : ℝ) / 250000000000) ((249959603389 : ℝ) / 100000000000) ((5594052871 : ℝ) / 2500000000) ((4475242337 : ℝ) / 2000000000) ((93710125963 : ℝ) / 10000000000) ((2928441437 : ℝ) / 312500000) := by row
lemma row_11777 : Row 11777 ((1249840594799 : ℝ) / 500000000000) ((499936238201 : ℝ) / 200000000000) ((22379296223 : ℝ) / 10000000000) ((2797412053 : ℝ) / 1250000000) ((23434759387 : ℝ) / 2500000000) ((93739037569 : ℝ) / 10000000000) := by row
lemma row_11779 : Row 11779 ((499953220173 : ℝ) / 200000000000) ((2499766102273 : ℝ) / 1000000000000) ((22379477371 : ℝ) / 10000000000) ((5594869393 : ℝ) / 2500000000) ((93740735629 : ℝ) / 10000000000) ((1874814713 : ℝ) / 200000000) := by row
lemma row_11783 : Row 11783 ((499970199543 : ℝ) / 200000000000) ((624962749781 : ℝ) / 250000000000) ((4475967913 : ℝ) / 2000000000) ((11189919883 : ℝ) / 5000000000) ((93744130927 : ℝ) / 10000000000) ((23436032737 : ℝ) / 2500000000) := by row
lemma row_11789 : Row 11789 ((499987173149 : ℝ) / 200000000000) ((499987173431 : ℝ) / 200000000000) ((22380382601 : ℝ) / 10000000000) ((11190191401 : ℝ) / 5000000000) ((5859326357 : ℝ) / 625000000) ((93749221733 : ℝ) / 10000000000) := by row
lemma row_11801 : Row 11801 ((2500020690581 : ℝ) / 1000000000000) ((312502586499 : ℝ) / 125000000000) ((22381467757 : ℝ) / 10000000000) ((11190733979 : ℝ) / 5000000000) ((23439848879 : ℝ) / 2500000000) ((93759395537 : ℝ) / 10000000000) := by row
lemma row_11807 : Row 11807 ((1250052714581 : ℝ) / 500000000000) ((1250052715287 : ℝ) / 500000000000) ((22382009877 : ℝ) / 10000000000) ((11191005039 : ℝ) / 5000000000) ((93764478539 : ℝ) / 10000000000) ((586027991 : ℝ) / 62500000) := by row
lemma row_11813 : Row 11813 ((2500190124681 : ℝ) / 1000000000000) ((1250095063047 : ℝ) / 500000000000) ((22382551693 : ℝ) / 10000000000) ((11191275947 : ℝ) / 5000000000) ((93769558979 : ℝ) / 10000000000) ((93769559 : ℝ) / 10000000) := by row
lemma row_11821 : Row 11821 ((1250137388591 : ℝ) / 500000000000) ((625068694649 : ℝ) / 250000000000) ((559581841 : ℝ) / 250000000) ((22383273841 : ℝ) / 10000000000) ((93776328887 : ℝ) / 10000000000) ((23444082227 : ℝ) / 2500000000) := by row
lemma row_11827 : Row 11827 ((2500359372393 : ℝ) / 1000000000000) ((156272460863 : ℝ) / 62500000000) ((4476762949 : ℝ) / 2000000000) ((11191907473 : ℝ) / 5000000000) ((5861337707 : ℝ) / 625000000) ((93781403333 : ℝ) / 10000000000) := by row
lemma row_11831 : Row 11831 ((156277745293 : ℝ) / 62500000000) ((312555490763 : ℝ) / 125000000000) ((22384175313 : ℝ) / 10000000000) ((11192087757 : ℝ) / 5000000000) ((1465387263 : ℝ) / 156250000) ((93784784853 : ℝ) / 10000000000) := by row
lemma row_11833 : Row 11833 ((625132112099 : ℝ) / 250000000000) ((2500528449813 : ℝ) / 1000000000000) ((22384355547 : ℝ) / 10000000000) ((5596088937 : ℝ) / 2500000000) ((93786475163 : ℝ) / 10000000000) ((5861654699 : ℝ) / 625000000) := by row
lemma row_11839 : Row 11839 ((1250306478909 : ℝ) / 500000000000) ((625153239809 : ℝ) / 250000000000) ((4476979209 : ℝ) / 2000000000) ((11192448123 : ℝ) / 5000000000) ((23447886111 : ℝ) / 2500000000) ((18758308893 : ℝ) / 2000000000) := by row
lemma row_11863 : Row 11863 ((2500697424411 : ℝ) / 1000000000000) ((250069742583 : ℝ) / 100000000000) ((22387055011 : ℝ) / 10000000000) ((5596763803 : ℝ) / 2500000000) ((46905897953 : ℝ) / 5000000000) ((93811795927 : ℝ) / 10000000000) := by row
lemma row_11867 : Row 11867 ((62519543003 : ℝ) / 25000000000) ((125039086077 : ℝ) / 50000000000) ((22387414369 : ℝ) / 10000000000) ((2238741457 : ℝ) / 1000000000) ((46907583583 : ℝ) / 5000000000) ((93815167187 : ℝ) / 10000000000) := by row
lemma row_11887 : Row 11887 ((500173197483 : ℝ) / 200000000000) ((625216497209 : ℝ) / 250000000000) ((22389209149 : ℝ) / 10000000000) ((447784187 : ℝ) / 200000000) ((93832006439 : ℝ) / 10000000000) ((4691600323 : ℝ) / 500000000) := by row
lemma row_11897 : Row 11897 ((250095011293 : ℝ) / 100000000000) ((156309382147 : ℝ) / 62500000000) ((22390105287 : ℝ) / 10000000000) ((1399381593 : ℝ) / 625000000) ((46920207727 : ℝ) / 5000000000) ((3753616619 : ℝ) / 400000000) := by row
lemma row_11903 : Row 11903 ((2501034167733 : ℝ) / 1000000000000) ((625258542289 : ℝ) / 250000000000) ((22390642569 : ℝ) / 10000000000) ((2239064277 : ℝ) / 1000000000) ((93845457471 : ℝ) / 10000000000) ((23461364373 : ℝ) / 2500000000) := by row
lemma row_11909 : Row 11909 ((1250559090083 : ℝ) / 500000000000) ((250111818159 : ℝ) / 100000000000) ((699724361 : ℝ) / 312500000) ((22391179753 : ℝ) / 10000000000) ((93850496947 : ℝ) / 10000000000) ((11731312121 : ℝ) / 1250000000) := by row
lemma row_11923 : Row 11923 ((19540641799 : ℝ) / 7812500000) ((2501202151697 : ℝ) / 1000000000000) ((22392431349 : ℝ) / 10000000000) ((447848631 : ℝ) / 200000000) ((46931122929 : ℝ) / 5000000000) ((93862245879 : ℝ) / 10000000000) := by row
lemma row_11927 : Row 11927 ((125064301089 : ℝ) / 50000000000) ((1250643011603 : ℝ) / 500000000000) ((11196394353 : ℝ) / 5000000000) ((22392788907 : ℝ) / 10000000000) ((18773120031 : ℝ) / 2000000000) ((5866600011 : ℝ) / 625000000) := by row
lemma row_11933 : Row 11933 ((62534246629 : ℝ) / 25000000000) ((2501369866587 : ℝ) / 1000000000000) ((11196662247 : ℝ) / 5000000000) ((4478664939 : ℝ) / 2000000000) ((93870629493 : ℝ) / 10000000000) ((46935314757 : ℝ) / 5000000000) := by row
lemma row_11939 : Row 11939 ((2501453666383 : ℝ) / 1000000000000) ((2501453667811 : ℝ) / 1000000000000) ((1399616249 : ℝ) / 625000000) ((4478772037 : ℝ) / 2000000000) ((93875656303 : ℝ) / 10000000000) ((23468914081 : ℝ) / 2500000000) := by row
lemma row_11941 : Row 11941 ((2501537425491 : ℝ) / 1000000000000) ((62538435673 : ℝ) / 25000000000) ((11197019207 : ℝ) / 5000000000) ((4478807723 : ℝ) / 2000000000) ((18775466269 : ℝ) / 2000000000) ((46938665683 : ℝ) / 5000000000) := by row
lemma row_11953 : Row 11953 ((250162117057 : ℝ) / 100000000000) ((625405293 : ℝ) / 250000000) ((11197554151 : ℝ) / 5000000000) ((22395108503 : ℝ) / 10000000000) ((23471843927 : ℝ) / 2500000000) ((93887375729 : ℝ) / 10000000000) := by row
lemma row_11959 : Row 11959 ((100068193263 : ℝ) / 40000000000) ((1250852416503 : ℝ) / 500000000000) ((22395642801 : ℝ) / 10000000000) ((11197821501 : ℝ) / 5000000000) ((93892394109 : ℝ) / 10000000000) ((9389239413 : ℝ) / 1000000000) := by row
lemma row_11969 : Row 11969 ((1250894225303 : ℝ) / 500000000000) ((1250894226019 : ℝ) / 500000000000) ((22396532973 : ℝ) / 10000000000) ((11198266587 : ℝ) / 5000000000) ((46950376259 : ℝ) / 5000000000) ((93900752539 : ℝ) / 10000000000) := by row
lemma row_11971 : Row 11971 ((1250935999887 : ℝ) / 500000000000) ((2501872001207 : ℝ) / 1000000000000) ((22396710909 : ℝ) / 10000000000) ((2239671111 : ℝ) / 1000000000) ((46951211681 : ℝ) / 5000000000) ((93902423383 : ℝ) / 10000000000) := by row
lemma row_11981 : Row 11981 ((312744441873 : ℝ) / 125000000000) ((1250977768209 : ℝ) / 500000000000) ((11198800047 : ℝ) / 5000000000) ((4479520059 : ℝ) / 2000000000) ((23477693349 : ℝ) / 2500000000) ((93910773417 : ℝ) / 10000000000) := by row
lemma row_11987 : Row 11987 ((2502039000471 : ℝ) / 1000000000000) ((1251019500953 : ℝ) / 500000000000) ((2239813321 : ℝ) / 1000000000) ((22398133411 : ℝ) / 10000000000) ((11739472509 : ℝ) / 1250000000) ((93915780093 : ℝ) / 10000000000) := by row
lemma row_12007 : Row 12007 ((125106121209 : ℝ) / 50000000000) ((156382651601 : ℝ) / 62500000000) ((22399908137 : ℝ) / 10000000000) ((11199954169 : ℝ) / 5000000000) ((9393245091 : ℝ) / 1000000000) ((93932450931 : ℝ) / 10000000000) := by row
lemma row_12011 : Row 12011 ((250220570893 : ℝ) / 100000000000) ((2502205710367 : ℝ) / 1000000000000) ((22400262729 : ℝ) / 10000000000) ((2240026293 : ℝ) / 1000000000) ((18787156349 : ℝ) / 2000000000) ((46967890883 : ℝ) / 5000000000) := by row
lemma row_12037 : Row 12037 ((312786120743 : ℝ) / 125000000000) ((1251144483691 : ℝ) / 500000000000) ((11201282201 : ℝ) / 5000000000) ((22402564603 : ℝ) / 10000000000) ((93957405173 : ℝ) / 10000000000) ((46978702597 : ℝ) / 5000000000) := by row
lemma row_12041 : Row 12041 ((1251186021561 : ℝ) / 500000000000) ((2502372044561 : ℝ) / 1000000000000) ((22402918017 : ℝ) / 10000000000) ((11201459109 : ℝ) / 5000000000) ((23490181927 : ℝ) / 2500000000) ((93960727729 : ℝ) / 10000000000) := by row
lemma row_12043 : Row 12043 ((1251227546351 : ℝ) / 500000000000) ((1251227547071 : ℝ) / 500000000000) ((2800386847 : ℝ) / 1250000000) ((22403094977 : ℝ) / 10000000000) ((46981194281 : ℝ) / 5000000000) ((93962388583 : ℝ) / 10000000000) := by row
lemma row_12049 : Row 12049 ((250253812849 : ℝ) / 100000000000) ((2502538129931 : ℝ) / 1000000000000) ((11201812429 : ℝ) / 5000000000) ((22403625059 : ℝ) / 10000000000) ((93967369469 : ℝ) / 10000000000) ((9396736949 : ℝ) / 1000000000) := by row
lemma row_12071 : Row 12071 ((2502621122929 : ℝ) / 1000000000000) ((2502621124371 : ℝ) / 1000000000000) ((4481113199 : ℝ) / 2000000000) ((5601391549 : ℝ) / 2500000000) ((93985611597 : ℝ) / 10000000000) ((46992805809 : ℝ) / 5000000000) := by row
lemma row_12073 : Row 12073 ((1251351983053 : ℝ) / 500000000000) ((2502703967549 : ℝ) / 1000000000000) ((5601435567 : ℝ) / 2500000000) ((22405742469 : ℝ) / 10000000000) ((93987268323 : ℝ) / 10000000000) ((11748408543 : ℝ) / 1250000000) := by row
lemma row_12097 : Row 12097 ((62569669889 : ℝ) / 25000000000) ((625696699251 : ℝ) / 250000000000) ((11203927513 : ℝ) / 5000000000) ((22407855227 : ℝ) / 10000000000) ((94007127659 : ℝ) / 10000000000) ((146886137 : ℝ) / 15625000) := by row
lemma row_12101 : Row 12101 ((2502869460683 : ℝ) / 1000000000000) ((156429341383 : ℝ) / 62500000000) ((11204103351 : ℝ) / 5000000000) ((22408206903 : ℝ) / 10000000000) ((94010433717 : ℝ) / 10000000000) ((47005216869 : ℝ) / 5000000000) := by row
lemma row_12107 : Row 12107 ((2502952098481 : ℝ) / 1000000000000) ((2502952099927 : ℝ) / 1000000000000) ((11204366987 : ℝ) / 5000000000) ((896349367 : ℝ) / 400000000) ((94015390757 : ℝ) / 10000000000) ((47007695389 : ℝ) / 5000000000) := by row
lemma row_12109 : Row 12109 ((100121387813 : ℝ) / 40000000000) ((625758674193 : ℝ) / 250000000000) ((22408909667 : ℝ) / 10000000000) ((5602227467 : ℝ) / 2500000000) ((94017042557 : ℝ) / 10000000000) ((47008521289 : ℝ) / 5000000000) := by row
lemma row_12113 : Row 12113 ((2503117278527 : ℝ) / 1000000000000) ((100124691199 : ℝ) / 40000000000) ((22409260957 : ℝ) / 10000000000) ((11204630579 : ℝ) / 5000000000) ((4701017267 : ℝ) / 500000000) ((94020345361 : ℝ) / 10000000000) := by row
lemma row_12119 : Row 12119 ((1251599917229 : ℝ) / 500000000000) ((2503199835907 : ℝ) / 1000000000000) ((22409787651 : ℝ) / 10000000000) ((5602446963 : ℝ) / 2500000000) ((94025297469 : ℝ) / 10000000000) ((9402529749 : ℝ) / 1000000000) := by row
lemma row_12143 : Row 12143 ((625820587379 : ℝ) / 250000000000) ((1251641175483 : ℝ) / 500000000000) ((5602972887 : ℝ) / 2500000000) ((22411891749 : ℝ) / 10000000000) ((188090163 : ℝ) / 20000000) ((94045081521 : ℝ) / 10000000000) := by row
lemma row_12149 : Row 12149 ((156460293843 : ℝ) / 62500000000) ((2503364702939 : ℝ) / 1000000000000) ((22412416803 : ℝ) / 10000000000) ((5603104251 : ℝ) / 2500000000) ((47025010699 : ℝ) / 5000000000) ((94050021419 : ℝ) / 10000000000) := by row
lemma row_12157 : Row 12157 ((2503447012789 : ℝ) / 1000000000000) ((2503447014241 : ℝ) / 1000000000000) ((11206558349 : ℝ) / 5000000000) ((22413116899 : ℝ) / 10000000000) ((18811320827 : ℝ) / 2000000000) ((23514151039 : ℝ) / 2500000000) := by row
lemma row_12161 : Row 12161 ((625882317481 : ℝ) / 250000000000) ((2503529271377 : ℝ) / 1000000000000) ((11206733227 : ℝ) / 5000000000) ((4482693331 : ℝ) / 2000000000) ((94059893879 : ℝ) / 10000000000) ((940598939 : ℝ) / 100000000) := by row
lemma row_12163 : Row 12163 ((2503611500003 : ℝ) / 1000000000000) ((2503611501457 : ℝ) / 1000000000000) ((5603410321 : ℝ) / 2500000000) ((4482728297 : ℝ) / 2000000000) ((47030769173 : ℝ) / 5000000000) ((94061538367 : ℝ) / 10000000000) := by row
lemma row_12197 : Row 12197 ((2503693716561 : ℝ) / 1000000000000) ((4890026793 : ℝ) / 1953125000) ((22416608543 : ℝ) / 10000000000) ((2802076093 : ℝ) / 1250000000) ((47044726489 : ℝ) / 5000000000) ((94089452999 : ℝ) / 10000000000) := by row
lemma row_12203 : Row 12203 ((1251887851967 : ℝ) / 500000000000) ((250377570539 : ℝ) / 100000000000) ((11208565613 : ℝ) / 5000000000) ((22417131427 : ℝ) / 10000000000) ((94094371011 : ℝ) / 10000000000) ((11761796379 : ℝ) / 1250000000) := by row
lemma row_12211 : Row 12211 ((625964412749 : ℝ) / 250000000000) ((2503857652453 : ℝ) / 1000000000000) ((1401114231 : ℝ) / 625000000) ((22417827897 : ℝ) / 10000000000) ((23525231157 : ℝ) / 2500000000) ((94100924649 : ℝ) / 10000000000) := by row
lemma row_12227 : Row 12227 ((250393954437 : ℝ) / 100000000000) ((625984886457 : ℝ) / 250000000000) ((22419219123 : ℝ) / 10000000000) ((5604804831 : ℝ) / 2500000000) ((94114018991 : ℝ) / 10000000000) ((23528504753 : ℝ) / 2500000000) := by row
lemma row_12239 : Row 12239 ((125201066529 : ℝ) / 50000000000) ((2504021332039 : ℝ) / 1000000000000) ((22420261371 : ℝ) / 10000000000) ((5605065393 : ℝ) / 2500000000) ((94123828523 : ℝ) / 10000000000) ((1470684821 : ℝ) / 156250000) := by row
lemma row_12241 : Row 12241 ((2504103036601 : ℝ) / 1000000000000) ((2504103038061 : ℝ) / 1000000000000) ((2242043497 : ℝ) / 1000000000) ((22420435171 : ℝ) / 10000000000) ((9412546251 : ℝ) / 1000000000) ((94125462531 : ℝ) / 10000000000) := by row
lemma row_12251 : Row 12251 ((2504184729273 : ℝ) / 1000000000000) ((1252092365367 : ℝ) / 500000000000) ((2242130249 : ℝ) / 1000000000) ((22421302691 : ℝ) / 10000000000) ((47066814221 : ℝ) / 5000000000) ((94133628463 : ℝ) / 10000000000) := by row
lemma row_12253 : Row 12253 ((1252133177631 : ℝ) / 500000000000) ((626066589181 : ℝ) / 250000000000) ((224214759 : ℝ) / 100000000) ((22421476101 : ℝ) / 10000000000) ((94135260829 : ℝ) / 10000000000) ((1882705217 : ℝ) / 200000000) := by row
lemma row_12263 : Row 12263 ((313043495991 : ℝ) / 125000000000) ((2504347969391 : ℝ) / 1000000000000) ((11211171241 : ℝ) / 5000000000) ((22422342683 : ℝ) / 10000000000) ((94143418767 : ℝ) / 10000000000) ((23535854697 : ℝ) / 2500000000) := by row
lemma row_12269 : Row 12269 ((1252214757021 : ℝ) / 500000000000) ((1252214757753 : ℝ) / 500000000000) ((4484572411 : ℝ) / 2000000000) ((1401428891 : ℝ) / 625000000) ((94148310337 : ℝ) / 10000000000) ((47074155179 : ℝ) / 5000000000) := by row
lemma row_12277 : Row 12277 ((2504511020277 : ℝ) / 1000000000000) ((1252255510871 : ℝ) / 500000000000) ((22423554383 : ℝ) / 10000000000) ((2802944323 : ℝ) / 1250000000) ((94154828711 : ℝ) / 10000000000) ((23538707183 : ℝ) / 2500000000) := by row
lemma row_12281 : Row 12281 ((12522962367 : ℝ) / 5000000000) ((1252296237433 : ℝ) / 500000000000) ((560597509 : ℝ) / 250000000) ((22423900561 : ℝ) / 10000000000) ((47079043153 : ℝ) / 5000000000) ((94158086327 : ℝ) / 10000000000) := by row
lemma row_12289 : Row 12289 ((2504673899993 : ℝ) / 1000000000000) ((125233695073 : ℝ) / 50000000000) ((22424591939 : ℝ) / 10000000000) ((1121229607 : ℝ) / 500000000) ((11770574789 : ℝ) / 1250000000) ((94164598333 : ℝ) / 10000000000) := by row
lemma row_12301 : Row 12301 ((2504755273579 : ℝ) / 1000000000000) ((2504755275047 : ℝ) / 1000000000000) ((179405027 : ℝ) / 80000000) ((700800893 : ℝ) / 312500000) ((47087179189 : ℝ) / 5000000000) ((94174358399 : ℝ) / 10000000000) := by row
lemma row_12323 : Row 12323 ((1252418283891 : ℝ) / 500000000000) ((2504836569251 : ℝ) / 1000000000000) ((22427525607 : ℝ) / 10000000000) ((1401720363 : ℝ) / 625000000) ((94192227129 : ℝ) / 10000000000) ((1883844543 : ℝ) / 200000000) := by row
lemma row_12329 : Row 12329 ((626229429213 : ℝ) / 250000000000) ((1252458859161 : ℝ) / 500000000000) ((22428042383 : ℝ) / 10000000000) ((2803505323 : ℝ) / 1250000000) ((11774636861 : ℝ) / 1250000000) ((94197094909 : ℝ) / 10000000000) := by row
lemma row_12343 : Row 12343 ((2504998826431 : ℝ) / 1000000000000) ((1252499413951 : ℝ) / 500000000000) ((11214623557 : ℝ) / 5000000000) ((4485849463 : ℝ) / 2000000000) ((94208443787 : ℝ) / 10000000000) ((2944013869 : ℝ) / 312500000) := by row
lemma row_12347 : Row 12347 ((2505079844011 : ℝ) / 1000000000000) ((2505079845483 : ℝ) / 1000000000000) ((11214795523 : ℝ) / 5000000000) ((22429591247 : ℝ) / 10000000000) ((18842336793 : ℝ) / 2000000000) ((47105841993 : ℝ) / 5000000000) := by row
lemma row_12373 : Row 12373 ((156572552209 : ℝ) / 62500000000) ((2505160836817 : ℝ) / 1000000000000) ((22431823599 : ℝ) / 10000000000) ((112159119 : ℝ) / 50000000) ((23558179893 : ℝ) / 2500000000) ((94232719593 : ℝ) / 10000000000) := by row
lemma row_12377 : Row 12377 ((1252620828243 : ℝ) / 500000000000) ((62631041449 : ℝ) / 25000000000) ((1402010413 : ℝ) / 625000000) ((22432166809 : ℝ) / 10000000000) ((18847190379 : ℝ) / 2000000000) ((23558987979 : ℝ) / 2500000000) := by row
lemma row_12379 : Row 12379 ((2505322451509 : ℝ) / 1000000000000) ((313165306623 : ℝ) / 125000000000) ((11216169033 : ℝ) / 5000000000) ((22432338267 : ℝ) / 10000000000) ((18847513533 : ℝ) / 2000000000) ((47118783843 : ℝ) / 5000000000) := by row
lemma row_12391 : Row 12391 ((1252701616739 : ℝ) / 500000000000) ((1252701617477 : ℝ) / 500000000000) ((897334647 : ℝ) / 400000000) ((2804170797 : ℝ) / 1250000000) ((47123628403 : ℝ) / 5000000000) ((94247256827 : ℝ) / 10000000000) := by row
lemma row_12401 : Row 12401 ((1252741968607 : ℝ) / 500000000000) ((2505483938691 : ℝ) / 1000000000000) ((22434222091 : ℝ) / 10000000000) ((5608555573 : ℝ) / 2500000000) ((3770212957 : ℝ) / 400000000) ((47127661973 : ℝ) / 5000000000) := by row
lemma row_12409 : Row 12409 ((19574723249 : ℝ) / 7812500000) ((50111291547 : ℝ) / 20000000000) ((11217453137 : ℝ) / 5000000000) ((897396259 : ℝ) / 400000000) ((94261772937 : ℝ) / 10000000000) ((47130886479 : ℝ) / 5000000000) := by row
lemma row_12413 : Row 12413 ((1252822581271 : ℝ) / 500000000000) ((2505645164021 : ℝ) / 1000000000000) ((22435248183 : ℝ) / 10000000000) ((87637689 : ℝ) / 39062500) ((18852999177 : ℝ) / 2000000000) ((47132497953 : ℝ) / 5000000000) := by row
lemma row_12421 : Row 12421 ((626431430811 : ℝ) / 250000000000) ((626431431181 : ℝ) / 250000000000) ((4487186327 : ℝ) / 2000000000) ((5608982959 : ℝ) / 2500000000) ((18854287733 : ℝ) / 2000000000) ((47135719343 : ℝ) / 5000000000) := by row
lemma row_12433 : Row 12433 ((2505806232059 : ℝ) / 1000000000000) ((125290311677 : ℝ) / 50000000000) ((224369559 : ℝ) / 100000000) ((22436956101 : ℝ) / 10000000000) ((94281095059 : ℝ) / 10000000000) ((2357027377 : ℝ) / 250000000) := by row
lemma row_12437 : Row 12437 ((2505886663169 : ℝ) / 1000000000000) ((2505886664651 : ℝ) / 1000000000000) ((22437297079 : ℝ) / 10000000000) ((35058277 : ℝ) / 15625000) ((47142155893 : ℝ) / 5000000000) ((94284311807 : ℝ) / 10000000000) := by row
lemma row_12451 : Row 12451 ((2505967068411 : ℝ) / 1000000000000) ((1252983534947 : ℝ) / 500000000000) ((89753961 : ℝ) / 40000000) ((22438490451 : ℝ) / 10000000000) ((94295562189 : ℝ) / 10000000000) ((9429556221 : ℝ) / 1000000000) := by row
lemma row_12457 : Row 12457 ((501209476649 : ℝ) / 200000000000) ((2506047384729 : ℝ) / 1000000000000) ((4487800231 : ℝ) / 2000000000) ((5609750339 : ℝ) / 2500000000) ((47150189959 : ℝ) / 5000000000) ((94300379939 : ℝ) / 10000000000) := by row
lemma row_12473 : Row 12473 ((1253063829697 : ℝ) / 500000000000) ((2506127660879 : ℝ) / 1000000000000) ((22440362239 : ℝ) / 10000000000) ((561009061 : ℝ) / 250000000) ((94313215861 : ℝ) / 10000000000) ((47156607941 : ℝ) / 5000000000) := by row
lemma row_12479 : Row 12479 ((313275979071 : ℝ) / 125000000000) ((1253103917027 : ℝ) / 500000000000) ((22440872147 : ℝ) / 10000000000) ((5610218087 : ℝ) / 2500000000) ((18863605019 : ℝ) / 2000000000) ((23579506279 : ℝ) / 2500000000) := by row
lemma row_12487 : Row 12487 ((1253143983597 : ℝ) / 500000000000) ((2506287968681 : ℝ) / 1000000000000) ((5610387901 : ℝ) / 2500000000) ((4488310361 : ℝ) / 2000000000) ((94324433811 : ℝ) / 10000000000) ((11790554229 : ℝ) / 1250000000) := by row
lemma row_12491 : Row 12491 ((31329600631 : ℝ) / 12500000000) ((9790500203 : ℝ) / 3906250000) ((22441891151 : ℝ) / 10000000000) ((2805236419 : ℝ) / 1250000000) ((94327636629 : ℝ) / 10000000000) ((1886552733 : ℝ) / 200000000) := by row
lemma row_12497 : Row 12497 ((2506448108121 : ℝ) / 1000000000000) ((250644810961 : ℝ) / 100000000000) ((22442400247 : ℝ) / 10000000000) ((350662507 : ℝ) / 156250000) ((47166219467 : ℝ) / 5000000000) ((18866487791 : ℝ) / 2000000000) := by row
lemma row_12503 : Row 12503 ((100261125093 : ℝ) / 40000000000) ((501305625763 : ℝ) / 200000000000) ((22442909073 : ℝ) / 10000000000) ((11221454637 : ℝ) / 5000000000) ((47168619467 : ℝ) / 5000000000) ((18867447791 : ℝ) / 2000000000) := by row
lemma row_12511 : Row 12511 ((2506608108129 : ℝ) / 1000000000000) ((125330405481 : ℝ) / 50000000000) ((1402724193 : ℝ) / 625000000) ((22443587289 : ℝ) / 10000000000) ((94343635353 : ℝ) / 10000000000) ((47171817687 : ℝ) / 5000000000) := by row
lemma row_12517 : Row 12517 ((250668803779 : ℝ) / 100000000000) ((1253344019641 : ℝ) / 500000000000) ((5611023821 : ℝ) / 2500000000) ((4488819097 : ℝ) / 2000000000) ((94348429983 : ℝ) / 10000000000) ((23587107501 : ℝ) / 2500000000) := by row
lemma row_12527 : Row 12527 ((2506767929137 : ℝ) / 1000000000000) ((250676793063 : ℝ) / 100000000000) ((22444941679 : ℝ) / 10000000000) ((561123547 : ℝ) / 250000000) ((11794551991 : ℝ) / 1250000000) ((94356415949 : ℝ) / 10000000000) := by row
lemma row_12539 : Row 12539 ((2506847756709 : ℝ) / 1000000000000) ((2506847758203 : ℝ) / 1000000000000) ((1402872273 : ℝ) / 625000000) ((22445956569 : ℝ) / 10000000000) ((94365990651 : ℝ) / 10000000000) ((5897874417 : ℝ) / 625000000) := by row
lemma row_12541 : Row 12541 ((501385501577 : ℝ) / 200000000000) ((125346375469 : ℝ) / 50000000000) ((11223062689 : ℝ) / 5000000000) ((22446125579 : ℝ) / 10000000000) ((23591896387 : ℝ) / 2500000000) ((94367585569 : ℝ) / 10000000000) := by row
lemma row_12547 : Row 12547 ((1253503623171 : ℝ) / 500000000000) ((1253503623919 : ℝ) / 500000000000) ((2244663223 : ℝ) / 1000000000) ((22446632431 : ℝ) / 10000000000) ((94372368711 : ℝ) / 10000000000) ((23593092183 : ℝ) / 2500000000) := by row
lemma row_12553 : Row 12553 ((626771736667 : ℝ) / 250000000000) ((501417389633 : ℝ) / 200000000000) ((4489427763 : ℝ) / 2000000000) ((2805892377 : ℝ) / 1250000000) ((23594287397 : ℝ) / 2500000000) ((94377149609 : ℝ) / 10000000000) := by row
lemma row_12569 : Row 12569 ((25071666089 : ℝ) / 10000000000) ((1253583305199 : ℝ) / 500000000000) ((11224244199 : ℝ) / 5000000000) ((22448488599 : ℝ) / 10000000000) ((94389887429 : ℝ) / 10000000000) ((1887797749 : ℝ) / 200000000) := by row
lemma row_12577 : Row 12577 ((626811542431 : ℝ) / 250000000000) ((2507246171223 : ℝ) / 1000000000000) ((22449162477 : ℝ) / 10000000000) ((11224581339 : ℝ) / 5000000000) ((9439625027 : ℝ) / 1000000000) ((94396250291 : ℝ) / 10000000000) := by row
lemma row_12583 : Row 12583 ((2507325679941 : ℝ) / 1000000000000) ((2507325681441 : ℝ) / 1000000000000) ((897986709 : ℝ) / 400000000) ((11224833963 : ℝ) / 5000000000) ((18880203949 : ℝ) / 2000000000) ((47200509883 : ℝ) / 5000000000) := by row
lemma row_12589 : Row 12589 ((626851288061 : ℝ) / 250000000000) ((501481030749 : ℝ) / 200000000000) ((22450172707 : ℝ) / 10000000000) ((5612543227 : ℝ) / 2500000000) ((94405786947 : ℝ) / 10000000000) ((11800723371 : ℝ) / 1250000000) := by row
lemma row_12601 : Row 12601 ((250748458667 : ℝ) / 100000000000) ((626871147043 : ℝ) / 250000000000) ((22451181873 : ℝ) / 10000000000) ((11225591037 : ℝ) / 5000000000) ((47207657269 : ℝ) / 5000000000) ((94415314559 : ℝ) / 10000000000) := by row
lemma row_12611 : Row 12611 ((2507563945451 : ℝ) / 1000000000000) ((1253781973477 : ℝ) / 500000000000) ((22452022033 : ℝ) / 10000000000) ((11226011117 : ℝ) / 5000000000) ((94423247269 : ℝ) / 10000000000) ((9442324729 : ℝ) / 1000000000) := by row
lemma row_12613 : Row 12613 ((2507643241303 : ℝ) / 1000000000000) ((2507643242807 : ℝ) / 1000000000000) ((22452189977 : ℝ) / 10000000000) ((11226095089 : ℝ) / 5000000000) ((4721241653 : ℝ) / 500000000) ((94424833081 : ℝ) / 10000000000) := by row
lemma row_12619 : Row 12619 ((1253861262291 : ℝ) / 500000000000) ((2507722526087 : ℝ) / 1000000000000) ((22452693631 : ℝ) / 10000000000) ((2806586729 : ℝ) / 1250000000) ((47214794463 : ℝ) / 5000000000) ((94429588947 : ℝ) / 10000000000) := by row
lemma row_12637 : Row 12637 ((626950442541 : ℝ) / 250000000000) ((250780177167 : ℝ) / 100000000000) ((11227101503 : ℝ) / 5000000000) ((22454203207 : ℝ) / 10000000000) ((94443842967 : ℝ) / 10000000000) ((23610960747 : ℝ) / 2500000000) := by row
lemma row_12641 : Row 12641 ((2507880902869 : ℝ) / 1000000000000) ((313485113047 : ℝ) / 125000000000) ((224545381 : ℝ) / 100000000) ((22454538301 : ℝ) / 10000000000) ((47223503887 : ℝ) / 5000000000) ((18889401559 : ℝ) / 2000000000) := by row
lemma row_12647 : Row 12647 ((1253980005267 : ℝ) / 500000000000) ((1253980006021 : ℝ) / 500000000000) ((22455040521 : ℝ) / 10000000000) ((11227520361 : ℝ) / 5000000000) ((23612938277 : ℝ) / 2500000000) ((94451753129 : ℝ) / 10000000000) := by row
lemma row_12653 : Row 12653 ((2508039080669 : ℝ) / 1000000000000) ((1254019541089 : ℝ) / 500000000000) ((11227771339 : ℝ) / 5000000000) ((22455542879 : ℝ) / 10000000000) ((94456496191 : ℝ) / 10000000000) ((23614124053 : ℝ) / 2500000000) := by row
lemma row_12659 : Row 12659 ((2508118113309 : ℝ) / 1000000000000) ((2508118114819 : ℝ) / 1000000000000) ((5614011143 : ℝ) / 2500000000) ((22456044773 : ℝ) / 10000000000) ((47230618513 : ℝ) / 5000000000) ((94461237047 : ℝ) / 10000000000) := by row
lemma row_12671 : Row 12671 ((250819710849 : ℝ) / 100000000000) ((2508197110001 : ℝ) / 1000000000000) ((5614261893 : ℝ) / 2500000000) ((22457047773 : ℝ) / 10000000000) ((94470711957 : ℝ) / 10000000000) ((47235355989 : ℝ) / 5000000000) := by row
lemma row_12689 : Row 12689 ((2508276028859 : ℝ) / 1000000000000) ((2508276030371 : ℝ) / 1000000000000) ((22458550103 : ℝ) / 10000000000) ((701829697 : ℝ) / 312500000) ((94484907543 : ℝ) / 10000000000) ((23621226891 : ℝ) / 2500000000) := by row
lemma row_12697 : Row 12697 ((100334193491 : ℝ) / 40000000000) ((627088709697 : ℝ) / 250000000000) ((11229608569 : ℝ) / 5000000000) ((22459217339 : ℝ) / 10000000000) ((9449121023 : ℝ) / 1000000000) ((94491210251 : ℝ) / 10000000000) := by row
lemma row_12703 : Row 12703 ((627108399009 : ℝ) / 250000000000) ((50168671951 : ℝ) / 20000000000) ((2245971711 : ℝ) / 1000000000) ((22459717311 : ℝ) / 10000000000) ((1181199183 : ℝ) / 125000000) ((94495934661 : ℝ) / 10000000000) := by row
lemma row_12713 : Row 12713 ((2508512317597 : ℝ) / 1000000000000) ((313564039889 : ℝ) / 125000000000) ((4492109963 : ℝ) / 2000000000) ((175473047 : ℝ) / 78125000) ((94503803699 : ℝ) / 10000000000) ((2362595093 : ℝ) / 250000000) := by row
lemma row_12721 : Row 12721 ((627147744309 : ℝ) / 250000000000) ((39196734043 : ℝ) / 15625000000) ((22461215459 : ℝ) / 10000000000) ((1123060783 : ℝ) / 500000000) ((94510094491 : ℝ) / 10000000000) ((5906880907 : ℝ) / 625000000) := by row
lemma row_12739 : Row 12739 ((156791849213 : ℝ) / 62500000000) ((100346783557 : ℝ) / 40000000000) ((4492542293 : ℝ) / 2000000000) ((11231355833 : ℝ) / 5000000000) ((94524234321 : ℝ) / 10000000000) ((47262117171 : ℝ) / 5000000000) := by row
lemma row_12743 : Row 12743 ((501749617301 : ℝ) / 200000000000) ((2508748088023 : ℝ) / 1000000000000) ((11231521797 : ℝ) / 5000000000) ((4492608759 : ℝ) / 2000000000) ((2953980431 : ℝ) / 312500000) ((94527373813 : ℝ) / 10000000000) := by row
lemma row_12757 : Row 12757 ((2508826560961 : ℝ) / 1000000000000) ((31360332031 : ℝ) / 12500000000) ((1404012821 : ℝ) / 625000000) ((22464205337 : ℝ) / 10000000000) ((18907670837 : ℝ) / 2000000000) ((47269177103 : ℝ) / 5000000000) := by row
lemma row_12763 : Row 12763 ((156806559331 : ℝ) / 62500000000) ((78403279713 : ℝ) / 31250000000) ((22464702509 : ℝ) / 10000000000) ((2246470271 : ℝ) / 1000000000) ((94543056379 : ℝ) / 10000000000) ((236357641 : ℝ) / 25000000) := by row
lemma row_12781 : Row 12781 ((125449165039 : ℝ) / 50000000000) ((2508983302301 : ℝ) / 1000000000000) ((5616548269 : ℝ) / 2500000000) ((22466193277 : ℝ) / 10000000000) ((94557149711 : ℝ) / 10000000000) ((23639287433 : ℝ) / 2500000000) := by row
lemma row_12791 : Row 12791 ((2509061541919 : ℝ) / 1000000000000) ((2509061543441 : ℝ) / 1000000000000) ((22467020167 : ℝ) / 10000000000) ((1404188773 : ℝ) / 625000000) ((18912994153 : ℝ) / 2000000000) ((47282485393 : ℝ) / 5000000000) := by row
lemma row_12799 : Row 12799 ((2509139721889 : ℝ) / 1000000000000) ((627284930853 : ℝ) / 250000000000) ((5616920331 : ℝ) / 2500000000) ((898707261 : ℝ) / 400000000) ((11821402901 : ℝ) / 1250000000) ((94571223229 : ℝ) / 10000000000) := by row
lemma row_12809 : Row 12809 ((39206528953 : ℝ) / 15625000000) ((627304463629 : ℝ) / 250000000000) ((22468507129 : ℝ) / 10000000000) ((2246850733 : ℝ) / 1000000000) ((23644758317 : ℝ) / 2500000000) ((94579033289 : ℝ) / 10000000000) := by row
lemma row_12821 : Row 12821 ((1254647961549 : ℝ) / 500000000000) ((2509295924623 : ℝ) / 1000000000000) ((11234748577 : ℝ) / 5000000000) ((4493899471 : ℝ) / 2000000000) ((18917679459 : ℝ) / 2000000000) ((23647099329 : ℝ) / 2500000000) := by row
lemma row_12823 : Row 12823 ((1254686960067 : ℝ) / 500000000000) ((125468696083 : ℝ) / 50000000000) ((22469662059 : ℝ) / 10000000000) ((1123483113 : ℝ) / 500000000) ((47294978557 : ℝ) / 5000000000) ((18917991427 : ℝ) / 2000000000) := by row
lemma row_12829 : Row 12829 ((627362976251 : ℝ) / 250000000000) ((2509451906531 : ℝ) / 1000000000000) ((11235078301 : ℝ) / 5000000000) ((22470156803 : ℝ) / 10000000000) ((11824329389 : ℝ) / 1250000000) ((94594635133 : ℝ) / 10000000000) := by row
lemma row_12841 : Row 12841 ((1254764926701 : ℝ) / 500000000000) ((250952985493 : ℝ) / 100000000000) ((11235572461 : ℝ) / 5000000000) ((22471145123 : ℝ) / 10000000000) ((23650996137 : ℝ) / 2500000000) ((94603984569 : ℝ) / 10000000000) := by row
lemma row_12853 : Row 12853 ((627401932239 : ℝ) / 250000000000) ((501921546097 : ℝ) / 200000000000) ((22472132221 : ℝ) / 10000000000) ((11236066211 : ℝ) / 5000000000) ((94613325251 : ℝ) / 10000000000) ((11826665659 : ℝ) / 1250000000) := by row
lemma row_12889 : Row 12889 ((2509685531803 : ℝ) / 1000000000000) ((2509685533333 : ℝ) / 1000000000000) ((11237544007 : ℝ) / 5000000000) ((4495017643 : ℝ) / 2000000000) ((23660323781 : ℝ) / 2500000000) ((18928259029 : ℝ) / 2000000000) := by row
lemma row_12893 : Row 12893 ((2509763117341 : ℝ) / 1000000000000) ((313720389859 : ℝ) / 125000000000) ((351178373 : ℝ) / 156250000) ((22475416073 : ℝ) / 10000000000) ((5915274879 : ℝ) / 625000000) ((18928879617 : ℝ) / 2000000000) := by row
lemma row_12899 : Row 12899 ((313730084851 : ℝ) / 125000000000) ((125492034017 : ℝ) / 50000000000) ((2809488431 : ℝ) / 1250000000) ((22475907649 : ℝ) / 10000000000) ((94649050669 : ℝ) / 10000000000) ((9464905069 : ℝ) / 1000000000) := by row
lemma row_12907 : Row 12907 ((2509918204197 : ℝ) / 1000000000000) ((250991820573 : ℝ) / 100000000000) ((22476562489 : ℝ) / 10000000000) ((2247656269 : ℝ) / 1000000000) ((47327625389 : ℝ) / 5000000000) ((94655250799 : ℝ) / 10000000000) := by row
lemma row_12911 : Row 12911 ((1254997840767 : ℝ) / 500000000000) ((627498920767 : ℝ) / 250000000000) ((11238444921 : ℝ) / 5000000000) ((22476890043 : ℝ) / 10000000000) ((94658349391 : ℝ) / 10000000000) ((23664587353 : ℝ) / 2500000000) := by row
lemma row_12917 : Row 12917 ((627518283717 : ℝ) / 250000000000) ((2510073136403 : ℝ) / 1000000000000) ((1123869033 : ℝ) / 500000000) ((22477380861 : ℝ) / 10000000000) ((11832874439 : ℝ) / 1250000000) ((94662995533 : ℝ) / 10000000000) := by row
lemma row_12919 : Row 12919 ((78442204757 : ℝ) / 31250000000) ((15688440961 : ℝ) / 6250000000) ((2247754421 : ℝ) / 1000000000) ((22477544411 : ℝ) / 10000000000) ((94664543739 : ℝ) / 10000000000) ((1183306797 : ℝ) / 125000000) := by row
lemma row_12923 : Row 12923 ((502045591519 : ℝ) / 200000000000) ((627556989783 : ℝ) / 250000000000) ((11238935613 : ℝ) / 5000000000) ((22477871427 : ℝ) / 10000000000) ((3786705579 : ℝ) / 400000000) ((11833454937 : ℝ) / 1250000000) := by row
lemma row_12941 : Row 12941 ((2510305339007 : ℝ) / 1000000000000) ((502061068109 : ℝ) / 200000000000) ((2809917677 : ℝ) / 1250000000) ((22479341617 : ℝ) / 10000000000) ((47340779219 : ℝ) / 5000000000) ((94681558459 : ℝ) / 10000000000) := by row
lemma row_12953 : Row 12953 ((627595653197 : ℝ) / 250000000000) ((2510382614327 : ℝ) / 1000000000000) ((22480320287 : ℝ) / 10000000000) ((2810040061 : ℝ) / 1250000000) ((18938165399 : ℝ) / 2000000000) ((11836353377 : ℝ) / 1250000000) := by row
lemma row_12959 : Row 12959 ((125522990749 : ℝ) / 50000000000) ((62761495413 : ℝ) / 25000000000) ((22480809347 : ℝ) / 10000000000) ((5620202387 : ℝ) / 2500000000) ((47347729027 : ℝ) / 5000000000) ((3787818323 : ℝ) / 400000000) := by row
lemma row_12967 : Row 12967 ((627634245357 : ℝ) / 250000000000) ((2510536982969 : ℝ) / 1000000000000) ((22481461037 : ℝ) / 10000000000) ((11240730619 : ℝ) / 5000000000) ((18940325893 : ℝ) / 2000000000) ((47350814743 : ℝ) / 5000000000) := by row
lemma row_12973 : Row 12973 ((627653525067 : ℝ) / 250000000000) ((251061410181 : ℝ) / 100000000000) ((22481949513 : ℝ) / 10000000000) ((11240974857 : ℝ) / 5000000000) ((3788250221 : ℝ) / 400000000) ((47353127773 : ℝ) / 5000000000) := by row
lemma row_12979 : Row 12979 ((31383639793 : ℝ) / 12500000000) ((2510691184983 : ℝ) / 1000000000000) ((22482437739 : ℝ) / 10000000000) ((1124121897 : ℝ) / 500000000) ((47355439723 : ℝ) / 5000000000) ((94710879467 : ℝ) / 10000000000) := by row
lemma row_12983 : Row 12983 ((1255384115489 : ℝ) / 500000000000) ((1255384116261 : ℝ) / 500000000000) ((4496552617 : ℝ) / 2000000000) ((11241381643 : ℝ) / 5000000000) ((94713960873 : ℝ) / 10000000000) ((47356980447 : ℝ) / 5000000000) := by row
lemma row_13001 : Row 13001 ((1255422627389 : ℝ) / 500000000000) ((2510845256323 : ℝ) / 1000000000000) ((2248422577 : ℝ) / 1000000000) ((22484225971 : ℝ) / 10000000000) ((18945563111 : ℝ) / 2000000000) ((11840976947 : ℝ) / 1250000000) := by row
lemma row_13003 : Row 13003 ((1255461085969 : ℝ) / 500000000000) ((627730543371 : ℝ) / 250000000000) ((2810548519 : ℝ) / 1250000000) ((22484388353 : ℝ) / 10000000000) ((4736467689 : ℝ) / 500000000) ((94729353801 : ℝ) / 10000000000) := by row
lemma row_13007 : Row 13007 ((2510999077267 : ℝ) / 1000000000000) ((1255499539407 : ℝ) / 500000000000) ((11242356417 : ℝ) / 5000000000) ((4496942607 : ℝ) / 2000000000) ((1184155369 : ℝ) / 125000000) ((94732429541 : ℝ) / 10000000000) := by row
lemma row_13009 : Row 13009 ((1255537979473 : ℝ) / 500000000000) ((1255537980247 : ℝ) / 500000000000) ((11242437567 : ℝ) / 5000000000) ((4496975067 : ℝ) / 2000000000) ((23683491759 : ℝ) / 2500000000) ((94733967057 : ℝ) / 10000000000) := by row
lemma row_13033 : Row 13033 ((502230565761 : ℝ) / 200000000000) ((1255576415177 : ℝ) / 500000000000) ((22486820579 : ℝ) / 10000000000) ((1124341039 : ℝ) / 500000000) ((18950479761 : ℝ) / 2000000000) ((47376199413 : ℝ) / 5000000000) := by row
lemma row_13037 : Row 13037 ((251122955711 : ℝ) / 100000000000) ((125561477933 : ℝ) / 50000000000) ((4497428887 : ℝ) / 2000000000) ((5621786159 : ℝ) / 2500000000) ((47377733733 : ℝ) / 5000000000) ((94755467487 : ℝ) / 10000000000) := by row
lemma row_13043 : Row 13043 ((2511306261873 : ℝ) / 1000000000000) ((19619580183 : ℝ) / 7812500000) ((22487630013 : ℝ) / 10000000000) ((11243815107 : ℝ) / 5000000000) ((94760068693 : ℝ) / 10000000000) ((47380034357 : ℝ) / 5000000000) := by row
lemma row_13049 : Row 13049 ((50227658627 : ℝ) / 20000000000) ((1255691466451 : ℝ) / 500000000000) ((1405507209 : ℝ) / 625000000) ((4497623109 : ℝ) / 2000000000) ((23691166951 : ℝ) / 2500000000) ((3790586713 : ℝ) / 400000000) := by row
lemma row_13063 : Row 13063 ((1255729782787 : ℝ) / 500000000000) ((2511459567127 : ℝ) / 1000000000000) ((2811155853 : ℝ) / 1250000000) ((899569881 : ℝ) / 400000000) ((23693847711 : ℝ) / 2500000000) ((18955078173 : ℝ) / 2000000000) := by row
lemma row_13093 : Row 13093 ((2511536117667 : ℝ) / 1000000000000) ((2511536119221 : ℝ) / 1000000000000) ((5622916729 : ℝ) / 2500000000) ((22491667117 : ℝ) / 10000000000) ((47399165071 : ℝ) / 5000000000) ((94798330163 : ℝ) / 10000000000) := by row
lemma row_13099 : Row 13099 ((627903123589 : ℝ) / 250000000000) ((2511612495911 : ℝ) / 1000000000000) ((22492150199 : ℝ) / 10000000000) ((7028797 : ℝ) / 3125000) ((94802911693 : ℝ) / 10000000000) ((47401455857 : ℝ) / 5000000000) := by row
lemma row_13103 : Row 13103 ((2511688836061 : ℝ) / 1000000000000) ((2511688837617 : ℝ) / 1000000000000) ((5623118063 : ℝ) / 2500000000) ((22492472453 : ℝ) / 10000000000) ((2962686403 : ℝ) / 312500000) ((94805964917 : ℝ) / 10000000000) := by row
lemma row_13109 : Row 13109 ((2511765154461 : ℝ) / 1000000000000) ((1255882578009 : ℝ) / 500000000000) ((22492955127 : ℝ) / 10000000000) ((351452427 : ℝ) / 156250000) ((94810542951 : ℝ) / 10000000000) ((23702635743 : ℝ) / 2500000000) := by row
lemma row_13121 : Row 13121 ((251184143793 : ℝ) / 100000000000) ((9811880623 : ℝ) / 3906250000) ((4498784029 : ℝ) / 2000000000) ((11246960173 : ℝ) / 5000000000) ((94819692781 : ℝ) / 10000000000) ((47409846401 : ℝ) / 5000000000) := by row
lemma row_13127 : Row 13127 ((2511917651633 : ℝ) / 1000000000000) ((313989706649 : ℝ) / 125000000000) ((1405900143 : ℝ) / 625000000) ((22494402489 : ℝ) / 10000000000) ((47412132279 : ℝ) / 5000000000) ((94824264579 : ℝ) / 10000000000) := by row
lemma row_13147 : Row 13147 ((5023987661 : ℝ) / 2000000000) ((125599691603 : ℝ) / 50000000000) ((11248003837 : ℝ) / 5000000000) ((179968063 : ℝ) / 80000000) ((2963734023 : ℝ) / 312500000) ((94839488757 : ℝ) / 10000000000) := by row
lemma row_13151 : Row 13151 ((62801747337 : ℝ) / 25000000000) ((2512069895041 : ℝ) / 1000000000000) ((5624082107 : ℝ) / 2500000000) ((22496328629 : ℝ) / 10000000000) ((94842530793 : ℝ) / 10000000000) ((47421265407 : ℝ) / 5000000000) := by row
lemma row_13159 : Row 13159 ((628036483331 : ℝ) / 250000000000) ((1256072967443 : ℝ) / 500000000000) ((22496969611 : ℝ) / 10000000000) ((5624242453 : ℝ) / 2500000000) ((94848612131 : ℝ) / 10000000000) ((11856076519 : ℝ) / 1250000000) := by row
lemma row_13163 : Row 13163 ((125611096347 : ℝ) / 50000000000) ((2512221928503 : ℝ) / 1000000000000) ((22497290041 : ℝ) / 10000000000) ((11248645121 : ℝ) / 5000000000) ((47425825707 : ℝ) / 5000000000) ((18970330287 : ℝ) / 2000000000) := by row
lemma row_13171 : Row 13171 ((2512297897463 : ℝ) / 1000000000000) ((2512297899027 : ℝ) / 1000000000000) ((11248965289 : ℝ) / 5000000000) ((22497930779 : ℝ) / 10000000000) ((94857727209 : ℝ) / 10000000000) ((9485772723 : ℝ) / 1000000000) := by row
lemma row_13177 : Row 13177 ((1256186910921 : ℝ) / 500000000000) ((2512373823407 : ℝ) / 1000000000000) ((22498410699 : ℝ) / 10000000000) ((224984109 : ℝ) / 100000000) ((18972456327 : ℝ) / 2000000000) ((11857785207 : ℝ) / 1250000000) := by row
lemma row_13183 : Row 13183 ((2512449711649 : ℝ) / 1000000000000) ((502489942643 : ℝ) / 200000000000) ((11249445289 : ℝ) / 5000000000) ((22498890779 : ℝ) / 10000000000) ((94866833987 : ℝ) / 10000000000) ((11858354251 : ℝ) / 1250000000) := by row
lemma row_13187 : Row 13187 ((2512525566917 : ℝ) / 1000000000000) ((628131392121 : ℝ) / 250000000000) ((22499210363 : ℝ) / 10000000000) ((5624802641 : ℝ) / 2500000000) ((47434933869 : ℝ) / 5000000000) ((94869867759 : ℝ) / 10000000000) := by row
lemma row_13217 : Row 13217 ((314075174897 : ℝ) / 125000000000) ((314075175093 : ℝ) / 125000000000) ((22501605341 : ℝ) / 10000000000) ((11250802771 : ℝ) / 5000000000) ((94892591577 : ℝ) / 10000000000) ((47446295799 : ℝ) / 5000000000) := by row
lemma row_13219 : Row 13219 ((251267705931 : ℝ) / 100000000000) ((2512677060879 : ℝ) / 1000000000000) ((2812720599 : ℝ) / 1250000000) ((22501764993 : ℝ) / 10000000000) ((18978820933 : ℝ) / 2000000000) ((47447052343 : ℝ) / 5000000000) := by row
lemma row_13229 : Row 13229 ((2512752707997 : ℝ) / 1000000000000) ((2512752709567 : ℝ) / 1000000000000) ((450051233 : ℝ) / 200000000) ((22502561851 : ℝ) / 10000000000) ((47450833337 : ℝ) / 5000000000) ((18980333339 : ℝ) / 2000000000) := by row
lemma row_13241 : Row 13241 ((5025656599 : ℝ) / 2000000000) ((2512828301071 : ℝ) / 1000000000000) ((22503517 : ℝ) / 10000000) ((22503517201 : ℝ) / 10000000000) ((94910733543 : ℝ) / 10000000000) ((23727683391 : ℝ) / 2500000000) := by row
lemma row_13249 : Row 13249 ((78528244453 : ℝ) / 31250000000) ((628225956017 : ℝ) / 250000000000) ((22504153369 : ℝ) / 10000000000) ((2250415357 : ℝ) / 1000000000) ((47458386779 : ℝ) / 5000000000) ((94916773579 : ℝ) / 10000000000) := by row
lemma row_13259 : Row 13259 ((251297929989 : ℝ) / 100000000000) ((2512979301463 : ℝ) / 1000000000000) ((22504948233 : ℝ) / 10000000000) ((11252474217 : ℝ) / 5000000000) ((94924318451 : ℝ) / 10000000000) ((11865539809 : ℝ) / 1250000000) := by row
lemma row_13267 : Row 13267 ((2513054720359 : ℝ) / 1000000000000) ((2513054721933 : ℝ) / 1000000000000) ((22505583647 : ℝ) / 10000000000) ((2813197981 : ℝ) / 1250000000) ((94930350269 : ℝ) / 10000000000) ((9493035029 : ℝ) / 1000000000) := by row
lemma row_13291 : Row 13291 ((2513130095349 : ℝ) / 1000000000000) ((628282524231 : ℝ) / 250000000000) ((2813435919 : ℝ) / 1250000000) ((22507487553 : ℝ) / 10000000000) ((23737105981 : ℝ) / 2500000000) ((18989684789 : ℝ) / 2000000000) := by row
lemma row_13297 : Row 13297 ((314150666779 : ℝ) / 125000000000) ((9817208343 : ℝ) / 3906250000) ((5626990671 : ℝ) / 2500000000) ((4501592577 : ℝ) / 2000000000) ((47476468619 : ℝ) / 5000000000) ((94952937259 : ℝ) / 10000000000) := by row
lemma row_13309 : Row 13309 ((502656107833 : ℝ) / 200000000000) ((1256640270371 : ℝ) / 500000000000) ((11254456319 : ℝ) / 5000000000) ((22508912839 : ℝ) / 10000000000) ((148378059 : ℝ) / 15625000) ((94961957781 : ℝ) / 10000000000) := by row
lemma row_13313 : Row 13313 ((251335567629 : ℝ) / 100000000000) ((628338919467 : ℝ) / 250000000000) ((22509229079 : ℝ) / 10000000000) ((140682683 : ℝ) / 62500000) ((47482481397 : ℝ) / 5000000000) ((18992992563 : ℝ) / 2000000000) := by row
lemma row_13327 : Row 13327 ((2513430790839 : ℝ) / 1000000000000) ((1256715396209 : ℝ) / 500000000000) ((5627583949 : ℝ) / 2500000000) ((22510335997 : ℝ) / 10000000000) ((18995094661 : ℝ) / 2000000000) ((47487736663 : ℝ) / 5000000000) := by row
lemma row_13331 : Row 13331 ((31418822831 : ℝ) / 12500000000) ((125675291403 : ℝ) / 50000000000) ((4502130353 : ℝ) / 2000000000) ((11255325983 : ℝ) / 5000000000) ((94978474281 : ℝ) / 10000000000) ((47489237151 : ℝ) / 5000000000) := by row
lemma row_13337 : Row 13337 ((2513580839607 : ℝ) / 1000000000000) ((628395210297 : ℝ) / 250000000000) ((22511125521 : ℝ) / 10000000000) ((11255562861 : ℝ) / 5000000000) ((11872871757 : ℝ) / 1250000000) ((94982974077 : ℝ) / 10000000000) := by row
lemma row_13339 : Row 13339 ((2513655818987 : ℝ) / 1000000000000) ((2513655820569 : ℝ) / 1000000000000) ((5627820847 : ℝ) / 2500000000) ((22511283589 : ℝ) / 10000000000) ((94984473531 : ℝ) / 10000000000) ((5936529597 : ℝ) / 625000000) := by row
lemma row_13367 : Row 13367 ((20109846297 : ℝ) / 8000000000) ((628432697177 : ℝ) / 250000000000) ((2814186347 : ℝ) / 1250000000) ((22513490977 : ℝ) / 10000000000) ((95005442609 : ℝ) / 10000000000) ((9500544263 : ℝ) / 1000000000) := by row
lemma row_13381 : Row 13381 ((1256902799113 : ℝ) / 500000000000) ((251380559981 : ℝ) / 100000000000) ((4502918511 : ℝ) / 2000000000) ((5628648189 : ℝ) / 2500000000) ((95015910683 : ℝ) / 10000000000) ((5938494419 : ℝ) / 625000000) := by row
lemma row_13397 : Row 13397 ((157117520691 : ℝ) / 62500000000) ((2513880332641 : ℝ) / 1000000000000) ((5628962543 : ℝ) / 2500000000) ((22515850373 : ℝ) / 10000000000) ((11878482599 : ℝ) / 1250000000) ((95027860813 : ℝ) / 10000000000) := by row
lemma row_13399 : Row 13399 ((314244371829 : ℝ) / 125000000000) ((1256977488109 : ℝ) / 500000000000) ((22516007257 : ℝ) / 10000000000) ((11258003729 : ℝ) / 5000000000) ((5939334597 : ℝ) / 625000000) ((95029353573 : ℝ) / 10000000000) := by row
lemma row_13411 : Row 13411 ((2514029607067 : ℝ) / 1000000000000) ((1257014804327 : ℝ) / 500000000000) ((900677969 : ℝ) / 400000000) ((11258474713 : ℝ) / 5000000000) ((95038305437 : ℝ) / 10000000000) ((47519152729 : ℝ) / 5000000000) := by row
lemma row_13417 : Row 13417 ((1257052086361 : ℝ) / 500000000000) ((251410417431 : ℝ) / 100000000000) ((1125870993 : ℝ) / 500000000) ((22517420061 : ℝ) / 10000000000) ((760342227 : ℝ) / 80000000) ((23760694599 : ℝ) / 2500000000) := by row
lemma row_13421 : Row 13421 ((2514178705031 : ℝ) / 1000000000000) ((125708935331 : ℝ) / 50000000000) ((22517733487 : ℝ) / 10000000000) ((2814716711 : ℝ) / 1250000000) ((95045759223 : ℝ) / 10000000000) ((23761439811 : ℝ) / 2500000000) := by row
lemma row_13441 : Row 13441 ((2514253215127 : ℝ) / 1000000000000) ((2514253216717 : ℝ) / 1000000000000) ((5629825019 : ℝ) / 2500000000) ((22519300277 : ℝ) / 10000000000) ((1901213003 : ℝ) / 200000000) ((95060650171 : ℝ) / 10000000000) := by row
lemma row_13451 : Row 13451 ((2514327614353 : ℝ) / 1000000000000) ((314290951993 : ℝ) / 125000000000) ((5630020601 : ℝ) / 2500000000) ((4504016521 : ℝ) / 2000000000) ((95068087307 : ℝ) / 10000000000) ((2970877729 : ℝ) / 312500000) := by row
lemma row_13457 : Row 13457 ((2514401958267 : ℝ) / 1000000000000) ((2514401959859 : ℝ) / 1000000000000) ((22520551493 : ℝ) / 10000000000) ((11260275847 : ℝ) / 5000000000) ((95072546947 : ℝ) / 10000000000) ((11884068371 : ℝ) / 1250000000) := by row
lemma row_13463 : Row 13463 ((1257238134517 : ℝ) / 500000000000) ((2514476270627 : ℝ) / 1000000000000) ((22521020351 : ℝ) / 10000000000) ((2815127569 : ℝ) / 1250000000) ((95077004599 : ℝ) / 10000000000) ((4753850231 : ℝ) / 500000000) := by row
lemma row_13469 : Row 13469 ((2514550546683 : ℝ) / 1000000000000) ((2514550548277 : ℝ) / 1000000000000) ((22521488977 : ℝ) / 10000000000) ((11260744589 : ℝ) / 5000000000) ((19016292053 : ℝ) / 2000000000) ((47540730143 : ℝ) / 5000000000) := by row
lemma row_13477 : Row 13477 ((628656197811 : ℝ) / 250000000000) ((2514624792839 : ℝ) / 1000000000000) ((11261056727 : ℝ) / 5000000000) ((4504422731 : ℝ) / 2000000000) ((95087398067 : ℝ) / 10000000000) ((11885924761 : ℝ) / 1250000000) := by row
lemma row_13487 : Row 13487 ((2514698991733 : ℝ) / 1000000000000) ((2514698993329 : ℝ) / 1000000000000) ((11261446737 : ℝ) / 5000000000) ((900915747 : ℝ) / 400000000) ((19018963073 : ℝ) / 2000000000) ((47547407693 : ℝ) / 5000000000) := by row
lemma row_13499 : Row 13499 ((1257386568603 : ℝ) / 500000000000) ((2514773138803 : ℝ) / 1000000000000) ((4504765731 : ℝ) / 2000000000) ((2815478607 : ℝ) / 1250000000) ((47551854433 : ℝ) / 5000000000) ((95103708887 : ℝ) / 10000000000) := by row
lemma row_13513 : Row 13513 ((2514847216767 : ℝ) / 1000000000000) ((502969443673 : ℝ) / 200000000000) ((22524918539 : ℝ) / 10000000000) ((1126245937 : ℝ) / 500000000) ((9511407463 : ℝ) / 1000000000) ((95114074651 : ℝ) / 10000000000) := by row
lemma row_13523 : Row 13523 ((2514921219579 : ℝ) / 1000000000000) ((1257460610589 : ℝ) / 500000000000) ((2815712033 : ℝ) / 1250000000) ((4505139293 : ℝ) / 2000000000) ((47560736087 : ℝ) / 5000000000) ((19024294439 : ℝ) / 2000000000) := by row
lemma row_13537 : Row 13537 ((2514995167667 : ℝ) / 1000000000000) ((2514995169267 : ℝ) / 1000000000000) ((22526784011 : ℝ) / 10000000000) ((5631696053 : ℝ) / 2500000000) ((95131819551 : ℝ) / 10000000000) ((23782954893 : ℝ) / 2500000000) := by row
lemma row_13553 : Row 13553 ((1257534519639 : ℝ) / 500000000000) ((2515069040879 : ℝ) / 1000000000000) ((2252802563 : ℝ) / 1000000000) ((22528025831 : ℝ) / 10000000000) ((9514363203 : ℝ) / 1000000000) ((95143632051 : ℝ) / 10000000000) := by row
lemma row_13567 : Row 13567 ((2515142823679 : ℝ) / 1000000000000) ((2515142825281 : ℝ) / 1000000000000) ((11264555359 : ℝ) / 5000000000) ((22529110919 : ℝ) / 10000000000) ((47576978257 : ℝ) / 5000000000) ((19030791307 : ℝ) / 2000000000) := by row
lemma row_13577 : Row 13577 ((2515216531941 : ℝ) / 1000000000000) ((314402066693 : ℝ) / 125000000000) ((704058907 : ℝ) / 312500000) ((901195409 : ℝ) / 400000000) ((47580662313 : ℝ) / 5000000000) ((95161324647 : ℝ) / 10000000000) := by row
lemma row_13591 : Row 13591 ((1257645092957 : ℝ) / 500000000000) ((1257645093759 : ℝ) / 500000000000) ((11265483997 : ℝ) / 5000000000) ((4506193639 : ℝ) / 2000000000) ((95171630869 : ℝ) / 10000000000) ((9517163089 : ℝ) / 1000000000) := by row
lemma row_13597 : Row 13597 ((2515363764017 : ℝ) / 1000000000000) ((1257681882811 : ℝ) / 500000000000) ((11265715873 : ℝ) / 5000000000) ((22531431947 : ℝ) / 10000000000) ((95176044581 : ℝ) / 10000000000) ((47588022301 : ℝ) / 5000000000) := by row
lemma row_13613 : Row 13613 ((628859327413 : ℝ) / 250000000000) ((1257718655629 : ℝ) / 500000000000) ((4506533463 : ℝ) / 2000000000) ((5633166879 : ℝ) / 2500000000) ((19037560993 : ℝ) / 2000000000) ((47593902493 : ℝ) / 5000000000) := by row
lemma row_13619 : Row 13619 ((503102153769 : ℝ) / 200000000000) ((628877692613 : ℝ) / 250000000000) ((4401002 : ℝ) / 1953125) ((22533130441 : ℝ) / 10000000000) ((19038442309 : ℝ) / 2000000000) ((47596105783 : ℝ) / 5000000000) := by row
lemma row_13627 : Row 13627 ((100623367827 : ℝ) / 40000000000) ((2515584197283 : ℝ) / 1000000000000) ((22533747123 : ℝ) / 10000000000) ((5633436831 : ℝ) / 2500000000) ((95198083967 : ℝ) / 10000000000) ((23799520997 : ℝ) / 2500000000) := by row
lemma row_13633 : Row 13633 ((1257828789699 : ℝ) / 500000000000) ((2515657581007 : ℝ) / 1000000000000) ((11267104761 : ℝ) / 5000000000) ((22534209723 : ℝ) / 10000000000) ((95202486021 : ℝ) / 10000000000) ((47601243021 : ℝ) / 5000000000) := by row
lemma row_13649 : Row 13649 ((314466366353 : ℝ) / 125000000000) ((1257865466217 : ℝ) / 500000000000) ((1408465093 : ℝ) / 625000000) ((22535441689 : ℝ) / 10000000000) ((11901776921 : ℝ) / 1250000000) ((95214215389 : ℝ) / 10000000000) := by row
lemma row_13669 : Row 13669 ((314475524533 : ℝ) / 125000000000) ((20126433583 : ℝ) / 8000000000) ((5634244801 : ℝ) / 2500000000) ((4507395881 : ℝ) / 2000000000) ((95228857731 : ℝ) / 10000000000) ((11903607219 : ℝ) / 1250000000) := by row
lemma row_13679 : Row 13679 ((503175470901 : ℝ) / 200000000000) ((2515877356117 : ℝ) / 1000000000000) ((22537747129 : ℝ) / 10000000000) ((2253774733 : ℝ) / 1000000000) ((148806517 : ℝ) / 15625000) ((95236170901 : ℝ) / 10000000000) := by row
lemma row_13681 : Row 13681 ((19655862963 : ℝ) / 7812500000) ((2515950460877 : ℝ) / 1000000000000) ((140861879 : ℝ) / 62500000) ((22537900841 : ℝ) / 10000000000) ((95237632869 : ℝ) / 10000000000) ((9523763289 : ℝ) / 1000000000) := by row
lemma row_13687 : Row 13687 ((314502944167 : ℝ) / 125000000000) ((50320471099 : ℝ) / 20000000000) ((22538361023 : ℝ) / 10000000000) ((2817295153 : ℝ) / 1250000000) ((5952626097 : ℝ) / 625000000) ((95242017573 : ℝ) / 10000000000) := by row
lemma row_13691 : Row 13691 ((503219323073 : ℝ) / 200000000000) ((125804830849 : ℝ) / 50000000000) ((11269333911 : ℝ) / 5000000000) ((22538668023 : ℝ) / 10000000000) ((47622469803 : ℝ) / 5000000000) ((95244939627 : ℝ) / 10000000000) := by row
lemma row_13693 : Row 13693 ((157260603503 : ℝ) / 62500000000) ((39315150901 : ℝ) / 15625000000) ((352169081 : ℝ) / 156250000) ((4507764277 : ℝ) / 2000000000) ((95246400313 : ℝ) / 10000000000) ((47623200167 : ℝ) / 5000000000) := by row
lemma row_13697 : Row 13697 ((2516242686063 : ℝ) / 1000000000000) ((7863258399 : ℝ) / 3125000000) ((11269563917 : ℝ) / 5000000000) ((4507825607 : ℝ) / 2000000000) ((95249321087 : ℝ) / 10000000000) ((23812330277 : ℝ) / 2500000000) := by row
lemma row_13709 : Row 13709 ((2516315694751 : ℝ) / 1000000000000) ((2516315696369 : ℝ) / 1000000000000) ((2254004719 : ℝ) / 1000000000) ((22540047391 : ℝ) / 10000000000) ((47629039147 : ℝ) / 5000000000) ((19051615663 : ℝ) / 2000000000) := by row
lemma row_13711 : Row 13711 ((2516388639531 : ℝ) / 1000000000000) ((50327772823 : ℝ) / 20000000000) ((22540200329 : ℝ) / 10000000000) ((2254020053 : ℝ) / 1000000000) ((95259537083 : ℝ) / 10000000000) ((5953721069 : ℝ) / 625000000) := by row
lemma row_13721 : Row 13721 ((2516461573671 : ℝ) / 1000000000000) ((2516461575291 : ℝ) / 1000000000000) ((22540965657 : ℝ) / 10000000000) ((11270482929 : ℝ) / 5000000000) ((95266827839 : ℝ) / 10000000000) ((4763341393 : ℝ) / 500000000) := by row
lemma row_13723 : Row 13723 ((19660425427 : ℝ) / 7812500000) ((2516534456277 : ℝ) / 1000000000000) ((22541118649 : ℝ) / 10000000000) ((450822377 : ℝ) / 200000000) ((11908535669 : ℝ) / 1250000000) ((95268285373 : ℝ) / 10000000000) := by row
lemma row_13729 : Row 13729 ((2516607325019 : ℝ) / 1000000000000) ((2516607326641 : ℝ) / 1000000000000) ((901663099 : ℝ) / 400000000) ((5635394419 : ℝ) / 2500000000) ((47636328309 : ℝ) / 5000000000) ((95272656639 : ℝ) / 10000000000) := by row
lemma row_13751 : Row 13751 ((157292510221 : ℝ) / 62500000000) ((2516680165159 : ℝ) / 1000000000000) ((22543257947 : ℝ) / 10000000000) ((5635814537 : ℝ) / 2500000000) ((95288668267 : ℝ) / 10000000000) ((744442721 : ℝ) / 78125000) := by row
lemma row_13757 : Row 13757 ((2516752885519 : ℝ) / 1000000000000) ((2516752887143 : ℝ) / 1000000000000) ((11271857871 : ℝ) / 5000000000) ((22543715943 : ℝ) / 10000000000) ((47646515317 : ℝ) / 5000000000) ((19058606131 : ℝ) / 2000000000) := by row
lemma row_13759 : Row 13759 ((503365115157 : ℝ) / 200000000000) ((251682557741 : ℝ) / 100000000000) ((5635967073 : ℝ) / 2500000000) ((22543868493 : ℝ) / 10000000000) ((47647242167 : ℝ) / 5000000000) ((19058896871 : ℝ) / 2000000000) := by row
lemma row_13763 : Row 13763 ((503379651097 : ℝ) / 200000000000) ((2516898257111 : ℝ) / 1000000000000) ((22544173317 : ℝ) / 10000000000) ((11272086759 : ℝ) / 5000000000) ((95297391099 : ℝ) / 10000000000) ((1191217389 : ℝ) / 125000000) := by row
lemma row_13781 : Row 13781 ((1258485457031 : ℝ) / 500000000000) ((2516970915689 : ℝ) / 1000000000000) ((22545544719 : ℝ) / 10000000000) ((563638623 : ℝ) / 250000000) ((47655230549 : ℝ) / 5000000000) ((95310461119 : ℝ) / 10000000000) := by row
lemma row_13789 : Row 13789 ((314630434717 : ℝ) / 125000000000) ((629260869841 : ℝ) / 250000000000) ((5636538399 : ℝ) / 2500000000) ((22546153797 : ℝ) / 10000000000) ((23829066127 : ℝ) / 2500000000) ((95316264529 : ℝ) / 10000000000) := by row
lemma row_13799 : Row 13799 ((2517115999311 : ℝ) / 1000000000000) ((125855800047 : ℝ) / 50000000000) ((22546914143 : ℝ) / 10000000000) ((2818364293 : ℝ) / 1250000000) ((95323514037 : ℝ) / 10000000000) ((47661757029 : ℝ) / 5000000000) := by row
lemma row_13807 : Row 13807 ((251718846833 : ℝ) / 100000000000) ((62929711749 : ℝ) / 25000000000) ((22547522143 : ℝ) / 10000000000) ((2818440293 : ℝ) / 1250000000) ((95329309879 : ℝ) / 10000000000) ((953293099 : ℝ) / 100000000) := by row
lemma row_13829 : Row 13829 ((2517260895359 : ℝ) / 1000000000000) ((251726089699 : ℝ) / 100000000000) ((2818649017 : ℝ) / 1250000000) ((22549192337 : ℝ) / 10000000000) ((11918153893 : ℝ) / 1250000000) ((19069046233 : ℝ) / 2000000000) := by row
lemma row_13831 : Row 13831 ((2517333207167 : ℝ) / 1000000000000) ((2517333208799 : ℝ) / 1000000000000) ((352333497 : ℝ) / 156250000) ((22549344009 : ℝ) / 10000000000) ((23836669319 : ℝ) / 2500000000) ((95346677297 : ℝ) / 10000000000) := by row
lemma row_13841 : Row 13841 ((2517405508519 : ℝ) / 1000000000000) ((314675688769 : ℝ) / 125000000000) ((4510020361 : ℝ) / 2000000000) ((11275051003 : ℝ) / 5000000000) ((47676952399 : ℝ) / 5000000000) ((95353904819 : ℝ) / 10000000000) := by row
lemma row_13859 : Row 13859 ((2517477757633 : ℝ) / 1000000000000) ((2517477759267 : ℝ) / 1000000000000) ((5637866169 : ℝ) / 2500000000) ((22551464877 : ℝ) / 10000000000) ((9536690119 : ℝ) / 1000000000) ((95366901211 : ℝ) / 10000000000) := by row
lemma row_13873 : Row 13873 ((2517549912911 : ℝ) / 1000000000000) ((1258774957273 : ℝ) / 500000000000) ((2819065417 : ℝ) / 1250000000) ((22552523537 : ℝ) / 10000000000) ((9537699783 : ℝ) / 1000000000) ((95376997851 : ℝ) / 10000000000) := by row
lemma row_13877 : Row 13877 ((2517621995373 : ℝ) / 1000000000000) ((2517621997009 : ℝ) / 1000000000000) ((22552825593 : ℝ) / 10000000000) ((11276412897 : ℝ) / 5000000000) ((95379880713 : ℝ) / 10000000000) ((47689940367 : ℝ) / 5000000000) := by row
lemma row_13879 : Row 13879 ((2517694057057 : ℝ) / 1000000000000) ((1258847029347 : ℝ) / 500000000000) ((4510595337 : ℝ) / 2000000000) ((11276488443 : ℝ) / 5000000000) ((95381321843 : ℝ) / 10000000000) ((11922665233 : ℝ) / 1250000000) := by row
lemma row_13883 : Row 13883 ((2517766108357 : ℝ) / 1000000000000) ((503553221999 : ℝ) / 200000000000) ((11276639399 : ℝ) / 5000000000) ((22553278999 : ℝ) / 10000000000) ((2384605087 : ℝ) / 250000000) ((95384203501 : ℝ) / 10000000000) := by row
lemma row_13901 : Row 13901 ((2517838138897 : ℝ) / 1000000000000) ((314729767567 : ℝ) / 125000000000) ((11277318559 : ℝ) / 5000000000) ((22554637319 : ℝ) / 10000000000) ((95397160579 : ℝ) / 10000000000) ((476985803 : ℝ) / 50000000) := by row
lemma row_13903 : Row 13903 ((2517910076167 : ℝ) / 1000000000000) ((2517910077807 : ℝ) / 1000000000000) ((11277393961 : ℝ) / 5000000000) ((22554788123 : ℝ) / 10000000000) ((95398599221 : ℝ) / 10000000000) ((47699299621 : ℝ) / 5000000000) := by row
lemma row_13907 : Row 13907 ((2517982003089 : ℝ) / 1000000000000) ((251798200473 : ℝ) / 100000000000) ((22555089459 : ℝ) / 10000000000) ((1127754483 : ℝ) / 500000000) ((23850368971 : ℝ) / 2500000000) ((19080295181 : ℝ) / 2000000000) := by row
lemma row_13913 : Row 13913 ((2518053909323 : ℝ) / 1000000000000) ((503610782193 : ℝ) / 200000000000) ((4511108317 : ℝ) / 2000000000) ((11277770893 : ℝ) / 5000000000) ((5962861833 : ℝ) / 625000000) ((95405789349 : ℝ) / 10000000000) := by row
lemma row_13921 : Row 13921 ((2518125784547 : ℝ) / 1000000000000) ((251812578619 : ℝ) / 100000000000) ((5639036021 : ℝ) / 2500000000) ((4511228857 : ℝ) / 2000000000) ((95411537693 : ℝ) / 10000000000) ((47705768857 : ℝ) / 5000000000) := by row
lemma row_13931 : Row 13931 ((1259098809233 : ℝ) / 500000000000) ((251819762011 : ℝ) / 100000000000) ((2255689667 : ℝ) / 1000000000) ((22556896871 : ℝ) / 10000000000) ((95418718507 : ℝ) / 10000000000) ((1490917477 : ℝ) / 156250000) := by row
lemma row_13933 : Row 13933 ((2518269400821 : ℝ) / 1000000000000) ((1259134701233 : ℝ) / 500000000000) ((5639261779 : ℝ) / 2500000000) ((22557047317 : ℝ) / 10000000000) ((95420154051 : ℝ) / 10000000000) ((11927519259 : ℝ) / 1250000000) := by row
lemma row_13963 : Row 13963 ((314792646609 : ℝ) / 125000000000) ((1259170587259 : ℝ) / 500000000000) ((11279650471 : ℝ) / 5000000000) ((22559301143 : ℝ) / 10000000000) ((95441662519 : ℝ) / 10000000000) ((4772083127 : ℝ) / 500000000) := by row
lemma row_13967 : Row 13967 ((2518412790719 : ℝ) / 1000000000000) ((1259206396183 : ℝ) / 500000000000) ((2819950131 : ℝ) / 1250000000) ((22559601249 : ℝ) / 10000000000) ((95444526823 : ℝ) / 10000000000) ((23861131711 : ℝ) / 2500000000) := by row
lemma row_13997 : Row 13997 ((503696877611 : ℝ) / 200000000000) ((2518484389703 : ℝ) / 1000000000000) ((1128092441 : ℝ) / 500000000) ((22561849021 : ℝ) / 10000000000) ((95465982989 : ℝ) / 10000000000) ((9546598301 : ℝ) / 1000000000) := by row
lemma row_13999 : Row 13999 ((503711166387 : ℝ) / 200000000000) ((157409739599 : ℝ) / 62500000000) ((11280999241 : ℝ) / 5000000000) ((22561998683 : ℝ) / 10000000000) ((23866852941 : ℝ) / 2500000000) ((19093482357 : ℝ) / 2000000000) := by row
lemma row_14009 : Row 14009 ((314828408201 : ℝ) / 125000000000) ((1259313633629 : ℝ) / 500000000000) ((22562746439 : ℝ) / 10000000000) ((282034333 : ℝ) / 125000000) ((95474552581 : ℝ) / 10000000000) ((47737276301 : ℝ) / 5000000000) := by row
lemma row_14011 : Row 14011 ((251869864829 : ℝ) / 100000000000) ((2518698649941 : ℝ) / 1000000000000) ((564072399 : ℝ) / 250000000) ((22562896161 : ℝ) / 10000000000) ((95475980133 : ℝ) / 10000000000) ((47737990077 : ℝ) / 5000000000) := by row
lemma row_14029 : Row 14029 ((2518770020783 : ℝ) / 1000000000000) ((503754004487 : ℝ) / 200000000000) ((4512848117 : ℝ) / 2000000000) ((11282120393 : ℝ) / 5000000000) ((95488818937 : ℝ) / 10000000000) ((47744409479 : ℝ) / 5000000000) := by row
lemma row_14033 : Row 14033 ((2518841301701 : ℝ) / 1000000000000) ((1259420651677 : ℝ) / 500000000000) ((5641134783 : ℝ) / 2500000000) ((22564539333 : ℝ) / 10000000000) ((95491669767 : ℝ) / 10000000000) ((23872917447 : ℝ) / 2500000000) := by row
lemma row_14051 : Row 14051 ((2518912562301 : ℝ) / 1000000000000) ((503782512791 : ℝ) / 200000000000) ((2256588143 : ℝ) / 1000000000) ((22565881631 : ℝ) / 10000000000) ((11938061057 : ℝ) / 1250000000) ((95504488477 : ℝ) / 10000000000) := by row
lemma row_14057 : Row 14057 ((629745932903 : ℝ) / 250000000000) ((2518983733267 : ℝ) / 1000000000000) ((564158211 : ℝ) / 250000000) ((22566328641 : ℝ) / 10000000000) ((95508757703 : ℝ) / 10000000000) ((23877189431 : ℝ) / 2500000000) := by row
lemma row_14071 : Row 14071 ((1259527435273 : ℝ) / 500000000000) ((1259527436101 : ℝ) / 500000000000) ((11283685323 : ℝ) / 5000000000) ((22567370847 : ℝ) / 10000000000) ((95518712197 : ℝ) / 10000000000) ((47759356109 : ℝ) / 5000000000) := by row
lemma row_14081 : Row 14081 ((25191259387 : ℝ) / 10000000000) ((2519125940357 : ℝ) / 1000000000000) ((22568114377 : ℝ) / 10000000000) ((11284057289 : ℝ) / 5000000000) ((95525816489 : ℝ) / 10000000000) ((9552581651 : ℝ) / 1000000000) := by row
lemma row_14083 : Row 14083 ((2519196956383 : ℝ) / 1000000000000) ((2519196958041 : ℝ) / 1000000000000) ((11284131527 : ℝ) / 5000000000) ((4513652651 : ℝ) / 2000000000) ((95527236741 : ℝ) / 10000000000) ((47763618381 : ℝ) / 5000000000) := by row
lemma row_14087 : Row 14087 ((125963398199 : ℝ) / 50000000000) ((2519267965639 : ℝ) / 1000000000000) ((1410535021 : ℝ) / 625000000) ((22568560537 : ℝ) / 10000000000) ((47765038321 : ℝ) / 5000000000) ((95530076663 : ℝ) / 10000000000) := by row
lemma row_14107 : Row 14107 ((503867790283 : ℝ) / 200000000000) ((100773558123 : ℝ) / 40000000000) ((2821255669 : ℝ) / 1250000000) ((22570045553 : ℝ) / 10000000000) ((4777213203 : ℝ) / 500000000) ((95544264081 : ℝ) / 10000000000) := by row
lemma row_14143 : Row 14143 ((19682889361 : ℝ) / 7812500000) ((2519409839869 : ℝ) / 1000000000000) ((1410794533 : ℝ) / 625000000) ((22572712729 : ℝ) / 10000000000) ((238924377 : ℝ) / 25000000) ((95569750821 : ℝ) / 10000000000) := by row
lemma row_14149 : Row 14149 ((629870136141 : ℝ) / 250000000000) ((1259740273113 : ℝ) / 500000000000) ((2821644541 : ℝ) / 1250000000) ((22573156529 : ℝ) / 10000000000) ((95573992281 : ℝ) / 10000000000) ((47786996151 : ℝ) / 5000000000) := by row
lemma row_14153 : Row 14153 ((314943902617 : ℝ) / 125000000000) ((2519551222599 : ℝ) / 1000000000000) ((282168151 : ℝ) / 125000000) ((22573452281 : ℝ) / 10000000000) ((95576818937 : ℝ) / 10000000000) ((47788409479 : ℝ) / 5000000000) := by row
lemma row_14159 : Row 14159 ((2519621877333 : ℝ) / 1000000000000) ((2519621878997 : ℝ) / 1000000000000) ((11286947767 : ℝ) / 5000000000) ((4514779147 : ℝ) / 2000000000) ((47790528711 : ℝ) / 5000000000) ((95581057443 : ℝ) / 10000000000) := by row
lemma row_14173 : Row 14173 ((2519692503789 : ℝ) / 1000000000000) ((1259846252727 : ℝ) / 500000000000) ((22574929453 : ℝ) / 10000000000) ((11287464827 : ℝ) / 5000000000) ((95590940241 : ℝ) / 10000000000) ((47795470131 : ℝ) / 5000000000) := by row
lemma row_14177 : Row 14177 ((2519763060481 : ℝ) / 1000000000000) ((2519763062147 : ℝ) / 1000000000000) ((22575224651 : ℝ) / 10000000000) ((5643806213 : ℝ) / 2500000000) ((95593762111 : ℝ) / 10000000000) ((23898440533 : ℝ) / 2500000000) := by row
lemma row_14197 : Row 14197 ((503966719453 : ℝ) / 200000000000) ((629958399733 : ℝ) / 250000000000) ((176380463 : ℝ) / 78125000) ((4515339893 : ℝ) / 2000000000) ((47803929763 : ℝ) / 5000000000) ((95607859547 : ℝ) / 10000000000) := by row
lemma row_14207 : Row 14207 ((2519904034681 : ℝ) / 1000000000000) ((2519904036349 : ℝ) / 1000000000000) ((2257743571 : ℝ) / 1000000000) ((22577435911 : ℝ) / 10000000000) ((23903725197 : ℝ) / 2500000000) ((95614900809 : ℝ) / 10000000000) := by row
lemma row_14221 : Row 14221 ((2519974422517 : ℝ) / 1000000000000) ((1259987212093 : ℝ) / 500000000000) ((22578465773 : ℝ) / 10000000000) ((11289232987 : ℝ) / 5000000000) ((95624750233 : ℝ) / 10000000000) ((47812375127 : ℝ) / 5000000000) := by row
lemma row_14243 : Row 14243 ((2520044741059 : ℝ) / 1000000000000) ((2520044742729 : ℝ) / 1000000000000) ((11290041091 : ℝ) / 5000000000) ((22580082383 : ℝ) / 10000000000) ((95640208359 : ℝ) / 10000000000) ((4782010419 : ℝ) / 500000000) := by row
lemma row_14249 : Row 14249 ((1260057475493 : ℝ) / 500000000000) ((2520114952657 : ℝ) / 1000000000000) ((22580522543 : ℝ) / 10000000000) ((2822565343 : ℝ) / 1250000000) ((95644420067 : ℝ) / 10000000000) ((11955552511 : ℝ) / 1250000000) := by row
lemma row_14251 : Row 14251 ((2520185131349 : ℝ) / 1000000000000) ((2520185133021 : ℝ) / 1000000000000) ((5645167321 : ℝ) / 2500000000) ((4516133897 : ℝ) / 2000000000) ((11955727947 : ℝ) / 1250000000) ((95645823597 : ℝ) / 10000000000) := by row
lemma row_14281 : Row 14281 ((2520255301863 : ℝ) / 1000000000000) ((157515956471 : ℝ) / 62500000000) ((11291433839 : ℝ) / 5000000000) ((22582867879 : ℝ) / 10000000000) ((23916713151 : ℝ) / 2500000000) ((765334821 : ℝ) / 80000000) := by row
lemma row_14293 : Row 14293 ((252032532497 : ℝ) / 100000000000) ((630081331661 : ℝ) / 250000000000) ((22583745607 : ℝ) / 10000000000) ((1411484113 : ℝ) / 625000000) ((95675251849 : ℝ) / 10000000000) ((9567525187 : ℝ) / 1000000000) := by row
lemma row_14303 : Row 14303 ((315049411161 : ℝ) / 125000000000) ((2520395290963 : ℝ) / 1000000000000) ((22584476593 : ℝ) / 10000000000) ((11292238397 : ℝ) / 5000000000) ((47841122917 : ℝ) / 5000000000) ((19136449171 : ℝ) / 2000000000) := by row
lemma row_14321 : Row 14321 ((252046520469 : ℝ) / 100000000000) ((1260232603183 : ℝ) / 500000000000) ((22585790947 : ℝ) / 10000000000) ((5646447787 : ℝ) / 2500000000) ((47847411347 : ℝ) / 5000000000) ((19138964543 : ℝ) / 2000000000) := by row
lemma row_14323 : Row 14323 ((315066879027 : ℝ) / 125000000000) ((2520535033893 : ℝ) / 1000000000000) ((11292968437 : ℝ) / 5000000000) ((903437483 : ℝ) / 400000000) ((95696219147 : ℝ) / 10000000000) ((2990506849 : ℝ) / 312500000) := by row
lemma row_14327 : Row 14327 ((2520604849991 : ℝ) / 1000000000000) ((2520604851669 : ℝ) / 1000000000000) ((1129311433 : ℝ) / 500000000) ((22586228861 : ℝ) / 10000000000) ((23924752867 : ℝ) / 2500000000) ((95699011489 : ℝ) / 10000000000) := by row
lemma row_14341 : Row 14341 ((2520674648273 : ℝ) / 1000000000000) ((78771082811 : ℝ) / 31250000000) ((11293624601 : ℝ) / 5000000000) ((22587249403 : ℝ) / 10000000000) ((95708778457 : ℝ) / 10000000000) ((47854389239 : ℝ) / 5000000000) := by row
lemma row_14347 : Row 14347 ((2520744378417 : ℝ) / 1000000000000) ((2520744380097 : ℝ) / 1000000000000) ((22587686241 : ℝ) / 10000000000) ((11293843221 : ℝ) / 5000000000) ((9571296139 : ℝ) / 1000000000) ((95712961411 : ℝ) / 10000000000) := by row
lemma row_14369 : Row 14369 ((2520814079399 : ℝ) / 1000000000000) ((63020352027 : ℝ) / 25000000000) ((2258928699 : ℝ) / 1000000000) ((22589287191 : ℝ) / 10000000000) ((47864141931 : ℝ) / 5000000000) ((95728283883 : ℝ) / 10000000000) := by row
lemma row_14387 : Row 14387 ((39388807401 : ℝ) / 15625000000) ((1260441837673 : ℝ) / 500000000000) ((11295297341 : ℝ) / 5000000000) ((22590594883 : ℝ) / 10000000000) ((9574080299 : ℝ) / 1000000000) ((95740803011 : ℝ) / 10000000000) := by row
lemma row_14389 : Row 14389 ((2520953180857 : ℝ) / 1000000000000) ((126047659127 : ℝ) / 50000000000) ((22590739869 : ℝ) / 10000000000) ((2259074007 : ℝ) / 1000000000) ((95742193037 : ℝ) / 10000000000) ((47871096529 : ℝ) / 5000000000) := by row
lemma row_14401 : Row 14401 ((2521022678389 : ℝ) / 1000000000000) ((2521022680073 : ℝ) / 1000000000000) ((22591610527 : ℝ) / 10000000000) ((2823951341 : ℝ) / 1250000000) ((19150105853 : ℝ) / 2000000000) ((47875264643 : ℝ) / 5000000000) := by row
lemma row_14407 : Row 14407 ((2521092118011 : ℝ) / 1000000000000) ((157568257481 : ℝ) / 62500000000) ((4518409111 : ℝ) / 2000000000) ((5648011439 : ℝ) / 2500000000) ((3830187791 : ℝ) / 400000000) ((23938673699 : ℝ) / 2500000000) := by row
lemma row_14411 : Row 14411 ((1260580764357 : ℝ) / 500000000000) ((3151451913 : ℝ) / 1250000000) ((22592335463 : ℝ) / 10000000000) ((1412020979 : ℝ) / 625000000) ((47878735409 : ℝ) / 5000000000) ((95757470839 : ℝ) / 10000000000) := by row
lemma row_14419 : Row 14419 ((2521230920151 : ℝ) / 1000000000000) ((1260615460919 : ℝ) / 500000000000) ((5648228753 : ℝ) / 2500000000) ((22592915213 : ℝ) / 10000000000) ((95763020593 : ℝ) / 10000000000) ((47881510307 : ℝ) / 5000000000) := by row
lemma row_14423 : Row 14423 ((39395316767 : ℝ) / 15625000000) ((315162534347 : ℝ) / 125000000000) ((22593204653 : ℝ) / 10000000000) ((11296602427 : ℝ) / 5000000000) ((3830631773 : ℝ) / 400000000) ((47882897173 : ℝ) / 5000000000) := by row
lemma row_14431 : Row 14431 ((2521369606791 : ℝ) / 1000000000000) ((15758560053 : ℝ) / 6250000000) ((2259378367 : ℝ) / 1000000000) ((22593783871 : ℝ) / 10000000000) ((23942834871 : ℝ) / 2500000000) ((19154267901 : ℝ) / 2000000000) := by row
lemma row_14437 : Row 14437 ((1260719451029 : ℝ) / 500000000000) ((630359725937 : ℝ) / 250000000000) ((22594217699 : ℝ) / 10000000000) ((225942179 : ℝ) / 100000000) ((5985968521 : ℝ) / 625000000) ((95775496357 : ℝ) / 10000000000) := by row
lemma row_14447 : Row 14447 ((1260754084263 : ℝ) / 500000000000) ((2521508170217 : ℝ) / 1000000000000) ((141218379 : ℝ) / 62500000) ((22594940841 : ℝ) / 10000000000) ((19156484117 : ℝ) / 2000000000) ((47891210303 : ℝ) / 5000000000) := by row
lemma row_14449 : Row 14449 ((315197173381 : ℝ) / 125000000000) ((126078869437 : ℝ) / 50000000000) ((11297542581 : ℝ) / 5000000000) ((22595085363 : ℝ) / 10000000000) ((95783804859 : ℝ) / 10000000000) ((1197297561 : ℝ) / 125000000) := by row
lemma row_14461 : Row 14461 ((2521646595989 : ℝ) / 1000000000000) ((1260823298841 : ℝ) / 500000000000) ((22595951829 : ℝ) / 10000000000) ((2259595203 : ℝ) / 1000000000) ((47896053243 : ℝ) / 5000000000) ((95792106507 : ℝ) / 10000000000) := by row
lemma row_14479 : Row 14479 ((2521715747499 : ℝ) / 1000000000000) ((2521715749193 : ℝ) / 1000000000000) ((22597250341 : ℝ) / 10000000000) ((11298625271 : ℝ) / 5000000000) ((95804546017 : ℝ) / 10000000000) ((47902273019 : ℝ) / 5000000000) := by row
lemma row_14489 : Row 14489 ((1260892406521 : ℝ) / 500000000000) ((2521784814737 : ℝ) / 1000000000000) ((22597970967 : ℝ) / 10000000000) ((706186599 : ℝ) / 312500000) ((23952862547 : ℝ) / 2500000000) ((95811450209 : ℝ) / 10000000000) := by row
lemma row_14503 : Row 14503 ((2521853830917 : ℝ) / 1000000000000) ((2521853832613 : ℝ) / 1000000000000) ((22598978921 : ℝ) / 10000000000) ((11299489561 : ℝ) / 5000000000) ((3832844321 : ℝ) / 400000000) ((47910554023 : ℝ) / 5000000000) := by row
lemma row_14519 : Row 14519 ((315240347771 : ℝ) / 125000000000) ((504384556773 : ℝ) / 200000000000) ((22600129553 : ℝ) / 10000000000) ((11300064877 : ℝ) / 5000000000) ((187172137 : ℝ) / 19531250) ((19166426833 : ℝ) / 2000000000) := by row
lemma row_14533 : Row 14533 ((1260995828717 : ℝ) / 500000000000) ((630497914783 : ℝ) / 250000000000) ((2825141901 : ℝ) / 1250000000) ((22601135409 : ℝ) / 10000000000) ((23960443009 : ℝ) / 2500000000) ((95841772057 : ℝ) / 10000000000) := by row
lemma row_14537 : Row 14537 ((2522060466351 : ℝ) / 1000000000000) ((50441209361 : ℝ) / 20000000000) ((22601422341 : ℝ) / 10000000000) ((11300711271 : ℝ) / 5000000000) ((47922262007 : ℝ) / 5000000000) ((19168904807 : ℝ) / 2000000000) := by row
lemma row_14543 : Row 14543 ((504425851267 : ℝ) / 200000000000) ((504425851607 : ℝ) / 200000000000) ((11300926439 : ℝ) / 5000000000) ((22601853079 : ℝ) / 10000000000) ((95848650561 : ℝ) / 10000000000) ((47924325291 : ℝ) / 5000000000) := by row
lemma row_14549 : Row 14549 ((1261099008969 : ℝ) / 500000000000) ((2522198019639 : ℝ) / 1000000000000) ((22602283219 : ℝ) / 10000000000) ((1130114171 : ℝ) / 500000000) ((95852775407 : ℝ) / 10000000000) ((23963193857 : ℝ) / 2500000000) := by row
lemma row_14551 : Row 14551 ((157641671949 : ℝ) / 62500000000) ((1261133376443 : ℝ) / 500000000000) ((11301213311 : ℝ) / 5000000000) ((22602426823 : ℝ) / 10000000000) ((95854149977 : ℝ) / 10000000000) ((47927074999 : ℝ) / 5000000000) := by row
lemma row_14557 : Row 14557 ((2522335474983 : ℝ) / 1000000000000) ((1261167738343 : ℝ) / 500000000000) ((22602856701 : ℝ) / 10000000000) ((11301428451 : ℝ) / 5000000000) ((19171654511 : ℝ) / 2000000000) ((1497785509 : ℝ) / 156250000) := by row
lemma row_14561 : Row 14561 ((504480834091 : ℝ) / 200000000000) ((2522404172159 : ℝ) / 1000000000000) ((1412696457 : ℝ) / 625000000) ((22603143513 : ℝ) / 10000000000) ((95861019997 : ℝ) / 10000000000) ((47930510009 : ℝ) / 5000000000) := by row
lemma row_14563 : Row 14563 ((157654552941 : ℝ) / 62500000000) ((2522472848761 : ℝ) / 1000000000000) ((4520657317 : ℝ) / 2000000000) ((11301643393 : ℝ) / 5000000000) ((47931196717 : ℝ) / 5000000000) ((19172478691 : ℝ) / 2000000000) := by row
lemma row_14591 : Row 14591 ((1261270757113 : ℝ) / 500000000000) ((630635378983 : ℝ) / 250000000000) ((11302645063 : ℝ) / 5000000000) ((22605290327 : ℝ) / 10000000000) ((47940800891 : ℝ) / 5000000000) ((95881601803 : ℝ) / 10000000000) := by row
lemma row_14593 : Row 14593 ((315326256203 : ℝ) / 125000000000) ((2522610051331 : ℝ) / 1000000000000) ((11302716537 : ℝ) / 5000000000) ((904217331 : ℝ) / 400000000) ((23970743099 : ℝ) / 2500000000) ((95882972417 : ℝ) / 10000000000) := by row
lemma row_14621 : Row 14621 ((2522678575629 : ℝ) / 1000000000000) ((2522678577337 : ℝ) / 1000000000000) ((22607432071 : ℝ) / 10000000000) ((1412964517 : ℝ) / 625000000) ((47951070647 : ℝ) / 5000000000) ((19180428263 : ℝ) / 2000000000) := by row
lemma row_14627 : Row 14627 ((2522746970403 : ℝ) / 1000000000000) ((157671685757 : ℝ) / 62500000000) ((11303929939 : ℝ) / 5000000000) ((22607860079 : ℝ) / 10000000000) ((47953122069 : ℝ) / 5000000000) ((95906244159 : ℝ) / 10000000000) := by row
lemma row_14629 : Row 14629 ((1261407668561 : ℝ) / 500000000000) ((157675958677 : ℝ) / 62500000000) ((22608002437 : ℝ) / 10000000000) ((11304001319 : ℝ) / 5000000000) ((95907611379 : ℝ) / 10000000000) ((479538057 : ℝ) / 50000000) := by row
lemma row_14633 : Row 14633 ((1261441847247 : ℝ) / 500000000000) ((504576739241 : ℝ) / 200000000000) ((22608287491 : ℝ) / 10000000000) ((5652071923 : ℝ) / 2500000000) ((959103453 : ℝ) / 100000000) ((95910345321 : ℝ) / 10000000000) := by row
lemma row_14639 : Row 14639 ((126147601659 : ℝ) / 50000000000) ((630738008723 : ℝ) / 250000000000) ((2260871491 : ℝ) / 1000000000) ((22608715111 : ℝ) / 10000000000) ((95914444781 : ℝ) / 10000000000) ((47957222401 : ℝ) / 5000000000) := by row
lemma row_14653 : Row 14653 ((157688771491 : ℝ) / 62500000000) ((2523020345569 : ℝ) / 1000000000000) ((2260971147 : ℝ) / 1000000000) ((22609711671 : ℝ) / 10000000000) ((47962001853 : ℝ) / 5000000000) ((95924003727 : ℝ) / 10000000000) := by row
lemma row_14657 : Row 14657 ((1261544294633 : ℝ) / 500000000000) ((126154429549 : ℝ) / 50000000000) ((2826249501 : ℝ) / 1250000000) ((22609996209 : ℝ) / 10000000000) ((1918534663 : ℝ) / 200000000) ((95926733171 : ℝ) / 10000000000) := by row
lemma row_14669 : Row 14669 ((2523156816051 : ℝ) / 1000000000000) ((1261578408883 : ℝ) / 500000000000) ((22610849109 : ℝ) / 10000000000) ((2261084931 : ℝ) / 1000000000) ((47967458507 : ℝ) / 5000000000) ((19186983407 : ℝ) / 2000000000) := by row
lemma row_14683 : Row 14683 ((2523224987023 : ℝ) / 1000000000000) ((2523224988739 : ℝ) / 1000000000000) ((22611843419 : ℝ) / 10000000000) ((1130592181 : ℝ) / 500000000) ((95944456399 : ℝ) / 10000000000) ((4797222821 : ℝ) / 500000000) := by row
lemma row_14699 : Row 14699 ((504658618599 : ℝ) / 200000000000) ((315411636839 : ℝ) / 125000000000) ((22612978493 : ℝ) / 10000000000) ((11306489347 : ℝ) / 5000000000) ((47977673711 : ℝ) / 5000000000) ((95955347443 : ℝ) / 10000000000) := by row
lemma row_14713 : Row 14713 ((2523361124833 : ℝ) / 1000000000000) ((2523361126551 : ℝ) / 1000000000000) ((5653492641 : ℝ) / 2500000000) ((4522794153 : ℝ) / 2000000000) ((47982433673 : ℝ) / 5000000000) ((95964867367 : ℝ) / 10000000000) := by row
lemma row_14717 : Row 14717 ((78857159123 : ℝ) / 31250000000) ((504685818731 : ℝ) / 200000000000) ((11307126911 : ℝ) / 5000000000) ((22614254023 : ℝ) / 10000000000) ((95967585661 : ℝ) / 10000000000) ((47983792841 : ℝ) / 5000000000) := by row
lemma row_14723 : Row 14723 ((1261748520283 : ℝ) / 500000000000) ((1261748521143 : ℝ) / 500000000000) ((5653669637 : ℝ) / 2500000000) ((22614678749 : ℝ) / 10000000000) ((23992915437 : ℝ) / 2500000000) ((95971661769 : ℝ) / 10000000000) := by row
lemma row_14731 : Row 14731 ((1261782480753 : ℝ) / 500000000000) ((2523564963227 : ℝ) / 1000000000000) ((11307622277 : ℝ) / 5000000000) ((4523048951 : ℝ) / 2000000000) ((23994273487 : ℝ) / 2500000000) ((95977093969 : ℝ) / 10000000000) := by row
lemma row_14737 : Row 14737 ((63090821139 : ℝ) / 25000000000) ((1261816423641 : ℝ) / 500000000000) ((4523133767 : ℝ) / 2000000000) ((5653917259 : ℝ) / 2500000000) ((47990583081 : ℝ) / 5000000000) ((95981166183 : ℝ) / 10000000000) := by row
lemma row_14741 : Row 14741 ((100948028079 : ℝ) / 40000000000) ((1261850351849 : ℝ) / 500000000000) ((22615951583 : ℝ) / 10000000000) ((2826993973 : ℝ) / 1250000000) ((1919677601 : ℝ) / 200000000) ((95983880071 : ℝ) / 10000000000) := by row
lemma row_14747 : Row 14747 ((2523768539977 : ℝ) / 1000000000000) ((2523768541701 : ℝ) / 1000000000000) ((11308187773 : ℝ) / 5000000000) ((22616375747 : ℝ) / 10000000000) ((47993974751 : ℝ) / 5000000000) ((95987949523 : ℝ) / 10000000000) := by row
lemma row_14753 : Row 14753 ((2523836350379 : ℝ) / 1000000000000) ((315479544013 : ℝ) / 125000000000) ((22616799319 : ℝ) / 10000000000) ((141354997 : ℝ) / 62500000) ((95992017299 : ℝ) / 10000000000) ((2399800433 : ℝ) / 250000000) := by row
lemma row_14759 : Row 14759 ((1261952066601 : ℝ) / 500000000000) ((157744008433 : ℝ) / 62500000000) ((11308611451 : ℝ) / 5000000000) ((22617223103 : ℝ) / 10000000000) ((95996083441 : ℝ) / 10000000000) ((47998041731 : ℝ) / 5000000000) := by row
lemma row_14767 : Row 14767 ((2523971888469 : ℝ) / 1000000000000) ((630992972549 : ℝ) / 250000000000) ((2827223423 : ℝ) / 1250000000) ((4523557517 : ℝ) / 2000000000) ((48000751197 : ℝ) / 5000000000) ((19200300483 : ℝ) / 2000000000) := by row
lemma row_14771 : Row 14771 ((252403960703 : ℝ) / 100000000000) ((1262019804379 : ℝ) / 500000000000) ((11309034749 : ℝ) / 5000000000) ((22618069699 : ℝ) / 10000000000) ((9600421077 : ℝ) / 1000000000) ((96004210791 : ℝ) / 10000000000) := by row
lemma row_14779 : Row 14779 ((2524107307253 : ℝ) / 1000000000000) ((1262053654491 : ℝ) / 500000000000) ((22618633473 : ℝ) / 10000000000) ((11309316837 : ℝ) / 5000000000) ((48004812661 : ℝ) / 5000000000) ((96009625343 : ℝ) / 10000000000) := by row
lemma row_14783 : Row 14783 ((2524174970829 : ℝ) / 1000000000000) ((2524174972559 : ℝ) / 1000000000000) ((11309457667 : ℝ) / 5000000000) ((4523783107 : ℝ) / 2000000000) ((96012331499 : ℝ) / 10000000000) ((37504817 : ℝ) / 3906250) := by row
lemma row_14797 : Row 14797 ((2524242616097 : ℝ) / 1000000000000) ((631060654457 : ℝ) / 250000000000) ((4523980237 : ℝ) / 2000000000) ((11309950693 : ℝ) / 5000000000) ((19204359471 : ℝ) / 2000000000) ((187542573 : ℝ) / 19531250) := by row
lemma row_14813 : Row 14813 ((2524310197363 : ℝ) / 1000000000000) ((504862039819 : ℝ) / 200000000000) ((5655256653 : ℝ) / 2500000000) ((22621026813 : ℝ) / 10000000000) ((19206520903 : ℝ) / 2000000000) ((12004075567 : ℝ) / 1250000000) := by row
lemma row_14821 : Row 14821 ((78886803301 : ℝ) / 31250000000) ((504875541473 : ℝ) / 200000000000) ((22621588823 : ℝ) / 10000000000) ((706924657 : ℝ) / 312500000) ((96038003719 : ℝ) / 10000000000) ((4801900187 : ℝ) / 500000000) := by row
lemma row_14827 : Row 14827 ((1262222588731 : ℝ) / 500000000000) ((631111294799 : ℝ) / 250000000000) ((22622010261 : ℝ) / 10000000000) ((11311005231 : ℝ) / 5000000000) ((9604205121 : ℝ) / 1000000000) ((96042051231 : ℝ) / 10000000000) := by row
lemma row_14831 : Row 14831 ((631128155497 : ℝ) / 250000000000) ((2524512623723 : ℝ) / 1000000000000) ((4524458223 : ℝ) / 2000000000) ((5655572829 : ℝ) / 2500000000) ((96044748627 : ℝ) / 10000000000) ((12005593581 : ℝ) / 1250000000) := by row
lemma row_14843 : Row 14843 ((631145012081 : ℝ) / 250000000000) ((126229002503 : ℝ) / 50000000000) ((904925327 : ℝ) / 400000000) ((353486459 : ℝ) / 156250000) ((24013209129 : ℝ) / 2500000000) ((96052836537 : ℝ) / 10000000000) := by row
lemma row_14851 : Row 14851 ((2524647420149 : ℝ) / 1000000000000) ((1262323710943 : ℝ) / 500000000000) ((22623694131 : ℝ) / 10000000000) ((5655923583 : ℝ) / 2500000000) ((9605822481 : ℝ) / 1000000000) ((96058224831 : ℝ) / 10000000000) := by row
lemma row_14867 : Row 14867 ((2524714755681 : ℝ) / 1000000000000) ((2524714757419 : ℝ) / 1000000000000) ((22624815043 : ℝ) / 10000000000) ((5656203811 : ℝ) / 2500000000) ((12008624087 : ℝ) / 1250000000) ((96068992717 : ℝ) / 10000000000) := by row
lemma row_14869 : Row 14869 ((1262391009373 : ℝ) / 500000000000) ((504956404097 : ℝ) / 200000000000) ((2828119383 : ℝ) / 1250000000) ((4524991053 : ℝ) / 2000000000) ((48035168933 : ℝ) / 5000000000) ((96070337887 : ℝ) / 10000000000) := by row
lemma row_14879 : Row 14879 ((631212318191 : ℝ) / 250000000000) ((315606159313 : ℝ) / 125000000000) ((11312827427 : ℝ) / 5000000000) ((4525131011 : ℝ) / 2000000000) ((6004816313 : ℝ) / 625000000) ((96077061029 : ℝ) / 10000000000) := by row
lemma row_14887 : Row 14887 ((2524916481581 : ℝ) / 1000000000000) ((1262458241661 : ℝ) / 500000000000) ((2828276789 : ℝ) / 1250000000) ((22626214513 : ℝ) / 10000000000) ((24020609067 : ℝ) / 2500000000) ((96082436289 : ℝ) / 10000000000) := by row
lemma row_14891 : Row 14891 ((1262491827141 : ℝ) / 500000000000) ((315622957003 : ℝ) / 125000000000) ((5656623479 : ℝ) / 2500000000) ((22626494117 : ℝ) / 10000000000) ((19217024563 : ℝ) / 2000000000) ((24021280709 : ℝ) / 2500000000) := by row
lemma row_14897 : Row 14897 ((2525050808939 : ℝ) / 1000000000000) ((1262525405341 : ℝ) / 500000000000) ((1414182073 : ℝ) / 625000000) ((22626913369 : ℝ) / 10000000000) ((96089151283 : ℝ) / 10000000000) ((12011143913 : ℝ) / 1250000000) := by row
lemma row_14923 : Row 14923 ((631279484137 : ℝ) / 250000000000) ((631279484573 : ℝ) / 250000000000) ((22628727773 : ℝ) / 10000000000) ((11314363987 : ℝ) / 5000000000) ((96106589249 : ℝ) / 10000000000) ((9610658927 : ℝ) / 1000000000) := by row
lemma row_14929 : Row 14929 ((1262592473601 : ℝ) / 500000000000) ((2525184948947 : ℝ) / 1000000000000) ((1414321627 : ℝ) / 625000000) ((22629146233 : ℝ) / 10000000000) ((2402765227 : ℝ) / 250000000) ((96110609101 : ℝ) / 10000000000) := by row
lemma row_14939 : Row 14939 ((631312982731 : ℝ) / 250000000000) ((252525193267 : ℝ) / 100000000000) ((22629842719 : ℝ) / 10000000000) ((565746073 : ℝ) / 250000000) ((9611730521 : ℝ) / 1000000000) ((96117305231 : ℝ) / 10000000000) := by row
lemma row_14947 : Row 14947 ((157832429363 : ℝ) / 62500000000) ((505063774311 : ℝ) / 200000000000) ((22630399697 : ℝ) / 10000000000) ((11315199949 : ℝ) / 5000000000) ((96122658887 : ℝ) / 10000000000) ((24030664727 : ℝ) / 2500000000) := by row
lemma row_14951 : Row 14951 ((505077154573 : ℝ) / 200000000000) ((2525385774613 : ℝ) / 1000000000000) ((22630678063 : ℝ) / 10000000000) ((2828834783 : ℝ) / 1250000000) ((24031333663 : ℝ) / 2500000000) ((96125334673 : ℝ) / 10000000000) := by row
lemma row_14957 : Row 14957 ((2525452658023 : ℝ) / 1000000000000) ((631363164943 : ℝ) / 250000000000) ((11315547729 : ℝ) / 5000000000) ((22631095659 : ℝ) / 10000000000) ((24032336739 : ℝ) / 2500000000) ((96129346977 : ℝ) / 10000000000) := by row
lemma row_14969 : Row 14969 ((50510390327 : ℝ) / 20000000000) ((25255195181 : ℝ) / 10000000000) ((22631929693 : ℝ) / 10000000000) ((11315964947 : ℝ) / 5000000000) ((96137366739 : ℝ) / 10000000000) ((2403434169 : ℝ) / 250000000) := by row
lemma row_14983 : Row 14983 ((2525586321079 : ℝ) / 1000000000000) ((252558632283 : ℝ) / 100000000000) ((4526580407 : ℝ) / 2000000000) ((5658225559 : ℝ) / 2500000000) ((9614671503 : ℝ) / 1000000000) ((96146715051 : ℝ) / 10000000000) := by row
lemma row_15013 : Row 15013 ((1262826531693 : ℝ) / 500000000000) ((1262826532569 : ℝ) / 500000000000) ((22634982251 : ℝ) / 10000000000) ((5658745613 : ℝ) / 2500000000) ((12020839713 : ℝ) / 1250000000) ((3846668709 : ℝ) / 400000000) := by row
lemma row_15017 : Row 15017 ((631429918081 : ℝ) / 250000000000) ((2525719674077 : ℝ) / 1000000000000) ((11317629633 : ℝ) / 5000000000) ((22635259467 : ℝ) / 10000000000) ((48084690853 : ℝ) / 5000000000) ((96169381727 : ℝ) / 10000000000) := by row
lemma row_15031 : Row 15031 ((15786164147 : ℝ) / 6250000000) ((1262893132637 : ℝ) / 500000000000) ((22636228179 : ℝ) / 10000000000) ((1131811419 : ℝ) / 500000000) ((96178700131 : ℝ) / 10000000000) ((12022337519 : ℝ) / 1250000000) := by row
lemma row_15053 : Row 15053 ((2525852792693 : ℝ) / 1000000000000) ((157865799653 : ℝ) / 62500000000) ((4527549749 : ℝ) / 2000000000) ((11318874473 : ℝ) / 5000000000) ((12024165731 : ℝ) / 1250000000) ((96193325869 : ℝ) / 10000000000) := by row
lemma row_15061 : Row 15061 ((2525919224633 : ℝ) / 1000000000000) ((2525919226389 : ℝ) / 1000000000000) ((22638301069 : ℝ) / 10000000000) ((2263830127 : ℝ) / 1000000000) ((6012414937 : ℝ) / 625000000) ((96198639013 : ℝ) / 10000000000) := by row
lemma row_15073 : Row 15073 ((1262992810643 : ℝ) / 500000000000) ((2525985623043 : ℝ) / 1000000000000) ((452782579 : ℝ) / 200000000) ((22639129151 : ℝ) / 10000000000) ((48103301709 : ℝ) / 5000000000) ((96206603439 : ℝ) / 10000000000) := by row
lemma row_15077 : Row 15077 ((2526051965079 : ℝ) / 1000000000000) ((2526051966837 : ℝ) / 1000000000000) ((5659851187 : ℝ) / 2500000000) ((22639404949 : ℝ) / 10000000000) ((96209256817 : ℝ) / 10000000000) ((48104628419 : ℝ) / 5000000000) := by row
lemma row_15083 : Row 15083 ((2526118291271 : ℝ) / 1000000000000) ((252611829303 : ℝ) / 100000000000) ((11319909147 : ℝ) / 5000000000) ((4527963699 : ℝ) / 2000000000) ((96213235597 : ℝ) / 10000000000) ((48106617809 : ℝ) / 5000000000) := by row
lemma row_15091 : Row 15091 ((1263092295539 : ℝ) / 500000000000) ((1263092296419 : ℝ) / 500000000000) ((22640369407 : ℝ) / 10000000000) ((2830046201 : ℝ) / 1250000000) ((1503414659 : ℝ) / 156250000) ((96218538197 : ℝ) / 10000000000) := by row
lemma row_15101 : Row 15101 ((2526250855739 : ℝ) / 1000000000000) ((1010500343 : ℝ) / 400000000) ((5660264461 : ℝ) / 2500000000) ((4528211609 : ℝ) / 2000000000) ((96225162447 : ℝ) / 10000000000) ((24056290617 : ℝ) / 2500000000) := by row
lemma row_15107 : Row 15107 ((2526317076519 : ℝ) / 1000000000000) ((2526317078281 : ℝ) / 1000000000000) ((4528294133 : ℝ) / 2000000000) ((11320735433 : ℝ) / 5000000000) ((19245826981 : ℝ) / 2000000000) ((48114567463 : ℝ) / 5000000000) := by row
lemma row_15121 : Row 15121 ((1263191635499 : ℝ) / 500000000000) ((2526383272761 : ℝ) / 1000000000000) ((22642433211 : ℝ) / 10000000000) ((5660608353 : ℝ) / 2500000000) ((96238397841 : ℝ) / 10000000000) ((48119198931 : ℝ) / 5000000000) := by row
lemma row_15131 : Row 15131 ((252644940419 : ℝ) / 100000000000) ((1263224702977 : ℝ) / 500000000000) ((22643120141 : ℝ) / 10000000000) ((11321560171 : ℝ) / 5000000000) ((48122504487 : ℝ) / 5000000000) ((19249001799 : ℝ) / 2000000000) := by row
lemma row_15137 : Row 15137 ((101060619747 : ℝ) / 40000000000) ((31581443693 : ℝ) / 12500000000) ((11321766029 : ℝ) / 5000000000) ((22643532259 : ℝ) / 10000000000) ((96248973557 : ℝ) / 10000000000) ((48124486789 : ℝ) / 5000000000) := by row
lemma row_15139 : Row 15139 ((2526581556963 : ℝ) / 1000000000000) ((2526581558729 : ℝ) / 1000000000000) ((5660917331 : ℝ) / 2500000000) ((905746781 : ℝ) / 400000000) ((6015643421 : ℝ) / 625000000) ((96250294757 : ℝ) / 10000000000) := by row
lemma row_15149 : Row 15149 ((631661902881 : ℝ) / 250000000000) ((2526647613291 : ℝ) / 1000000000000) ((22644355353 : ℝ) / 10000000000) ((11322177777 : ℝ) / 5000000000) ((96256898011 : ℝ) / 10000000000) ((6016056127 : ℝ) / 625000000) := by row
lemma row_15161 : Row 15161 ((2526713622481 : ℝ) / 1000000000000) ((2526713624249 : ℝ) / 1000000000000) ((2830647241 : ℝ) / 1250000000) ((22645178129 : ℝ) / 10000000000) ((9626481619 : ℝ) / 1000000000) ((96264816211 : ℝ) / 10000000000) := by row
lemma row_15173 : Row 15173 ((252677958119 : ℝ) / 100000000000) ((2526779582959 : ℝ) / 1000000000000) ((4529199957 : ℝ) / 2000000000) ((11322999993 : ℝ) / 5000000000) ((19254545621 : ℝ) / 2000000000) ((48136364063 : ℝ) / 5000000000) := by row
lemma row_15187 : Row 15187 ((1263422743867 : ℝ) / 500000000000) ((78963921547 : ℝ) / 31250000000) ((1415434857 : ℝ) / 625000000) ((22646957913 : ℝ) / 10000000000) ((96281950767 : ℝ) / 10000000000) ((24070487697 : ℝ) / 2500000000) := by row
lemma row_15193 : Row 15193 ((2526911333523 : ℝ) / 1000000000000) ((1263455667647 : ℝ) / 500000000000) ((22647367953 : ℝ) / 10000000000) ((11323684077 : ℝ) / 5000000000) ((48142950367 : ℝ) / 5000000000) ((19257180151 : ℝ) / 2000000000) := by row
lemma row_15199 : Row 15199 ((631744288327 : ℝ) / 250000000000) ((63174428877 : ℝ) / 25000000000) ((707743063 : ℝ) / 312500000) ((22647778217 : ℝ) / 10000000000) ((96289849141 : ℝ) / 10000000000) ((48144924581 : ℝ) / 5000000000) := by row
lemma row_15217 : Row 15217 ((252704294711 : ℝ) / 100000000000) ((2527042948883 : ℝ) / 1000000000000) ((22649007133 : ℝ) / 10000000000) ((11324503667 : ℝ) / 5000000000) ((96301685019 : ℝ) / 10000000000) ((1203771063 : ℝ) / 125000000) := by row
lemma row_15227 : Row 15227 ((505421732617 : ℝ) / 200000000000) ((2527108664859 : ℝ) / 1000000000000) ((22649689283 : ℝ) / 10000000000) ((5662422371 : ℝ) / 2500000000) ((48154127229 : ℝ) / 5000000000) ((96308254479 : ℝ) / 10000000000) := by row
lemma row_15233 : Row 15233 ((2527174335903 : ℝ) / 1000000000000) ((1263587168839 : ℝ) / 500000000000) ((4530019667 : ℝ) / 2000000000) ((2831262317 : ℝ) / 1250000000) ((96312194051 : ℝ) / 10000000000) ((12039024259 : ℝ) / 1250000000) := by row
lemma row_15241 : Row 15241 ((2527239982853 : ℝ) / 1000000000000) ((2527239984629 : ℝ) / 1000000000000) ((11325321731 : ℝ) / 5000000000) ((22650643663 : ℝ) / 10000000000) ((24079361107 : ℝ) / 2500000000) ((96317444449 : ℝ) / 10000000000) := by row
lemma row_15259 : Row 15259 ((505461119069 : ℝ) / 200000000000) ((1263652798561 : ℝ) / 500000000000) ((22651868843 : ℝ) / 10000000000) ((5662967261 : ℝ) / 2500000000) ((24082311927 : ℝ) / 2500000000) ((96329247729 : ℝ) / 10000000000) := by row
lemma row_15263 : Row 15263 ((2527371130439 : ℝ) / 1000000000000) ((2527371132217 : ℝ) / 1000000000000) ((22652140933 : ℝ) / 10000000000) ((11326070567 : ℝ) / 5000000000) ((96331868769 : ℝ) / 10000000000) ((9633186879 : ℝ) / 1000000000) := by row
lemma row_15269 : Row 15269 ((1263718324179 : ℝ) / 500000000000) ((2527436650137 : ℝ) / 1000000000000) ((22652548921 : ℝ) / 10000000000) ((11326274561 : ℝ) / 5000000000) ((96335799071 : ℝ) / 10000000000) ((24083949773 : ℝ) / 2500000000) := by row
lemma row_15271 : Row 15271 ((2527502140531 : ℝ) / 1000000000000) ((2527502142311 : ℝ) / 1000000000000) ((22652684877 : ℝ) / 10000000000) ((11326342539 : ℝ) / 5000000000) ((96337108829 : ℝ) / 10000000000) ((1926742177 : ℝ) / 200000000) := by row
lemma row_15277 : Row 15277 ((2527567624127 : ℝ) / 1000000000000) ((631891906477 : ℝ) / 250000000000) ((22653092629 : ℝ) / 10000000000) ((2265309283 : ℝ) / 1000000000) ((96341037073 : ℝ) / 10000000000) ((48170518547 : ℝ) / 5000000000) := by row
lemma row_15287 : Row 15287 ((631908270501 : ℝ) / 250000000000) ((1263816541893 : ℝ) / 500000000000) ((22653771823 : ℝ) / 10000000000) ((2831721503 : ℝ) / 1250000000) ((1204344759 : ℝ) / 125000000) ((96347580741 : ℝ) / 10000000000) := by row
lemma row_15289 : Row 15289 ((1263849248531 : ℝ) / 500000000000) ((505539699769 : ℝ) / 200000000000) ((22653907603 : ℝ) / 10000000000) ((5663476951 : ℝ) / 2500000000) ((19269777787 : ℝ) / 2000000000) ((24087222239 : ℝ) / 2500000000) := by row
lemma row_15299 : Row 15299 ((2527763903563 : ℝ) / 1000000000000) ((2527763905347 : ℝ) / 1000000000000) ((22654586209 : ℝ) / 10000000000) ((2265458641 : ℝ) / 1000000000) ((96355427447 : ℝ) / 10000000000) ((24088856867 : ℝ) / 2500000000) := by row
lemma row_15307 : Row 15307 ((157989329207 : ℝ) / 62500000000) ((2527829269097 : ℝ) / 1000000000000) ((22655128741 : ℝ) / 10000000000) ((11327564471 : ℝ) / 5000000000) ((4818032759 : ℝ) / 500000000) ((96360655201 : ℝ) / 10000000000) := by row
lemma row_15313 : Row 15313 ((2527894596899 : ℝ) / 1000000000000) ((505578919737 : ℝ) / 200000000000) ((4531107087 : ℝ) / 2000000000) ((5663883909 : ℝ) / 2500000000) ((24091143547 : ℝ) / 2500000000) ((96364574209 : ℝ) / 10000000000) := by row
lemma row_15319 : Row 15319 ((2527959900889 : ℝ) / 1000000000000) ((631989975669 : ℝ) / 250000000000) ((22655941953 : ℝ) / 10000000000) ((11327971077 : ℝ) / 5000000000) ((4818424583 : ℝ) / 500000000) ((96368491681 : ℝ) / 10000000000) := by row
lemma row_15329 : Row 15329 ((2528025179301 : ℝ) / 1000000000000) ((2528025181089 : ℝ) / 1000000000000) ((5664154773 : ℝ) / 2500000000) ((22656619293 : ℝ) / 10000000000) ((96375017371 : ℝ) / 10000000000) ((6023438587 : ℝ) / 625000000) := by row
lemma row_15331 : Row 15331 ((316011301891 : ℝ) / 125000000000) ((2528090416917 : ℝ) / 1000000000000) ((22656754461 : ℝ) / 10000000000) ((11328377331 : ℝ) / 5000000000) ((96376322003 : ℝ) / 10000000000) ((12047040253 : ℝ) / 1250000000) := by row
lemma row_15349 : Row 15349 ((505631128489 : ℝ) / 200000000000) ((505631128847 : ℝ) / 200000000000) ((22657971909 : ℝ) / 10000000000) ((2265797211 : ℝ) / 1000000000) ((96388056033 : ℝ) / 10000000000) ((48194028027 : ℝ) / 5000000000) := by row
lemma row_15359 : Row 15359 ((2528220793269 : ℝ) / 1000000000000) ((126411039753 : ℝ) / 50000000000) ((22658647589 : ℝ) / 10000000000) ((2265864779 : ℝ) / 1000000000) ((48197284497 : ℝ) / 5000000000) ((19278913803 : ℝ) / 2000000000) := by row
lemma row_15361 : Row 15361 ((1264142950837 : ℝ) / 500000000000) ((1264142951733 : ℝ) / 500000000000) ((11329391333 : ℝ) / 5000000000) ((22658782867 : ℝ) / 10000000000) ((96395871077 : ℝ) / 10000000000) ((48197935549 : ℝ) / 5000000000) := by row
lemma row_15373 : Row 15373 ((1264175500801 : ℝ) / 500000000000) ((505670200679 : ℝ) / 200000000000) ((5664898181 : ℝ) / 2500000000) ((906383717 : ℝ) / 400000000) ((96403680019 : ℝ) / 10000000000) ((2410092001 : ℝ) / 250000000) := by row
lemma row_15377 : Row 15377 ((1264208025357 : ℝ) / 500000000000) ((632104013127 : ℝ) / 250000000000) ((5664965647 : ℝ) / 2500000000) ((22659862789 : ℝ) / 10000000000) ((19281256329 : ℝ) / 2000000000) ((48203140833 : ℝ) / 5000000000) := by row
lemma row_15383 : Row 15383 ((316060135363 : ℝ) / 125000000000) ((2528481084699 : ℝ) / 1000000000000) ((566506681 : ℝ) / 250000000) ((22660267441 : ℝ) / 10000000000) ((19282036563 : ℝ) / 2000000000) ((24102545709 : ℝ) / 2500000000) := by row
lemma row_15391 : Row 15391 ((2528546089729 : ℝ) / 1000000000000) ((101141843661 : ℝ) / 40000000000) ((2832600813 : ℝ) / 1250000000) ((4532161341 : ℝ) / 2000000000) ((96415382009 : ℝ) / 10000000000) ((9641538203 : ℝ) / 1000000000) := by row
lemma row_15401 : Row 15401 ((505722212553 : ℝ) / 200000000000) ((1264305532281 : ℝ) / 500000000000) ((22661480149 : ℝ) / 10000000000) ((453229607 : ℝ) / 200000000) ((96421877203 : ℝ) / 10000000000) ((12052734653 : ℝ) / 1250000000) := by row
lemma row_15413 : Row 15413 ((2528675993613 : ℝ) / 1000000000000) ((2528675995411 : ℝ) / 1000000000000) ((11331143943 : ℝ) / 5000000000) ((22662288087 : ℝ) / 10000000000) ((96429665871 : ℝ) / 10000000000) ((24107416473 : ℝ) / 2500000000) := by row
lemma row_15427 : Row 15427 ((632185218477 : ℝ) / 250000000000) ((2528740875707 : ℝ) / 1000000000000) ((22663229369 : ℝ) / 10000000000) ((2266322957 : ℝ) / 1000000000) ((9643874499 : ℝ) / 1000000000) ((96438745011 : ℝ) / 10000000000) := by row
lemma row_15439 : Row 15439 ((632201423831 : ℝ) / 250000000000) ((632201424281 : ℝ) / 250000000000) ((4532807121 : ℝ) / 2000000000) ((11332017903 : ℝ) / 5000000000) ((12055815067 : ℝ) / 1250000000) ((96446520557 : ℝ) / 10000000000) := by row
lemma row_15443 : Row 15443 ((1264435233179 : ℝ) / 500000000000) ((2528870468159 : ℝ) / 1000000000000) ((5666076049 : ℝ) / 2500000000) ((22664304397 : ℝ) / 10000000000) ((48224555521 : ℝ) / 5000000000) ((96449111063 : ℝ) / 10000000000) := by row
lemma row_15451 : Row 15451 ((505787044123 : ℝ) / 200000000000) ((2528935222417 : ℝ) / 1000000000000) ((22664841149 : ℝ) / 10000000000) ((453296827 : ℝ) / 200000000) ((96454290041 : ℝ) / 10000000000) ((48227145031 : ℝ) / 5000000000) := by row
lemma row_15461 : Row 15461 ((505799988269 : ℝ) / 200000000000) ((632249985787 : ℝ) / 250000000000) ((5666377977 : ℝ) / 2500000000) ((22665512109 : ℝ) / 10000000000) ((96460760021 : ℝ) / 10000000000) ((48230380021 : ℝ) / 5000000000) := by row
lemma row_15467 : Row 15467 ((1264532310107 : ℝ) / 500000000000) ((1264532311009 : ℝ) / 500000000000) ((11332957067 : ℝ) / 5000000000) ((4533182867 : ℝ) / 2000000000) ((150726 : ℝ) / 15625) ((96464640021 : ℝ) / 10000000000) := by row
lemma row_15473 : Row 15473 ((2529129273993 : ℝ) / 1000000000000) ((1264564637899 : ℝ) / 500000000000) ((5666579047 : ℝ) / 2500000000) ((22666316389 : ℝ) / 10000000000) ((48234259237 : ℝ) / 5000000000) ((19293703699 : ℝ) / 2000000000) := by row
lemma row_15493 : Row 15493 ((2529193902701 : ℝ) / 1000000000000) ((2529193904507 : ℝ) / 1000000000000) ((181341241 : ℝ) / 80000000) ((11333827663 : ℝ) / 5000000000) ((96481435869 : ℝ) / 10000000000) ((9648143589 : ℝ) / 1000000000) := by row
lemma row_15497 : Row 15497 ((2529258447979 : ℝ) / 1000000000000) ((1264629224893 : ℝ) / 500000000000) ((22667922683 : ℝ) / 10000000000) ((5666980721 : ℝ) / 2500000000) ((96484017347 : ℝ) / 10000000000) ((12060502171 : ℝ) / 1250000000) := by row
lemma row_15511 : Row 15511 ((2529322976597 : ℝ) / 1000000000000) ((505864595681 : ℝ) / 200000000000) ((22668858539 : ℝ) / 10000000000) ((1133442937 : ℝ) / 500000000) ((24123261819 : ℝ) / 2500000000) ((96493047297 : ℝ) / 10000000000) := by row
lemma row_15527 : Row 15527 ((632346861743 : ℝ) / 250000000000) ((2529387448781 : ℝ) / 1000000000000) ((11334963473 : ℝ) / 5000000000) ((22669927147 : ℝ) / 10000000000) ((96503357219 : ℝ) / 10000000000) ((2412583931 : ℝ) / 250000000) := by row
lemma row_15541 : Row 15541 ((2529451850913 : ℝ) / 1000000000000) ((2529451852723 : ℝ) / 1000000000000) ((22670860807 : ℝ) / 10000000000) ((1416928813 : ℝ) / 625000000) ((96512369709 : ℝ) / 10000000000) ((9651236973 : ℝ) / 1000000000) := by row
lemma row_15551 : Row 15551 ((632379049209 : ℝ) / 250000000000) ((2529516198647 : ℝ) / 1000000000000) ((11335763641 : ℝ) / 5000000000) ((22671527483 : ℝ) / 10000000000) ((12064850279 : ℝ) / 1250000000) ((96518802253 : ℝ) / 10000000000) := by row
lemma row_15559 : Row 15559 ((1264790250691 : ℝ) / 500000000000) ((1264790251597 : ℝ) / 500000000000) ((11336030061 : ℝ) / 5000000000) ((22672060323 : ℝ) / 10000000000) ((96523945273 : ℝ) / 10000000000) ((48261972647 : ℝ) / 5000000000) := by row
lemma row_15569 : Row 15569 ((4940712447 : ℝ) / 1953125000) ((2529644774677 : ℝ) / 1000000000000) ((11336362873 : ℝ) / 5000000000) ((22672725947 : ℝ) / 10000000000) ((24132592589 : ℝ) / 2500000000) ((96530370377 : ℝ) / 10000000000) := by row
lemma row_15581 : Row 15581 ((505941800613 : ℝ) / 200000000000) ((2529709004879 : ℝ) / 1000000000000) ((22673523873 : ℝ) / 10000000000) ((11336762037 : ℝ) / 5000000000) ((24134518753 : ℝ) / 2500000000) ((96538075033 : ℝ) / 10000000000) := by row
lemma row_15583 : Row 15583 ((2529773183797 : ℝ) / 1000000000000) ((632443296403 : ℝ) / 250000000000) ((5668414207 : ℝ) / 2500000000) ((22673657029 : ℝ) / 10000000000) ((6033709909 : ℝ) / 625000000) ((19307871713 : ℝ) / 2000000000) := by row
lemma row_15601 : Row 15601 ((632459339073 : ℝ) / 250000000000) ((632459339527 : ℝ) / 250000000000) ((11337426289 : ℝ) / 5000000000) ((22674852779 : ℝ) / 10000000000) ((96550902927 : ℝ) / 10000000000) ((24137725737 : ℝ) / 2500000000) := by row
lemma row_15607 : Row 15607 ((2529901454747 : ℝ) / 1000000000000) ((632475364141 : ℝ) / 250000000000) ((22675250823 : ℝ) / 10000000000) ((1417203189 : ℝ) / 625000000) ((19310949619 : ℝ) / 2000000000) ((24138687029 : ℝ) / 2500000000) := by row
lemma row_15619 : Row 15619 ((31624569107 : ℝ) / 12500000000) ((1264982765189 : ℝ) / 500000000000) ((11338023403 : ℝ) / 5000000000) ((22676047007 : ℝ) / 10000000000) ((48281216999 : ℝ) / 5000000000) ((96562434019 : ℝ) / 10000000000) := by row
lemma row_15629 : Row 15629 ((506005910629 : ℝ) / 200000000000) ((632507388741 : ℝ) / 250000000000) ((22676709611 : ℝ) / 10000000000) ((5669177453 : ℝ) / 2500000000) ((12071104301 : ℝ) / 1250000000) ((96568834429 : ℝ) / 10000000000) := by row
lemma row_15641 : Row 15641 ((506018707353 : ℝ) / 200000000000) ((506018707717 : ℝ) / 200000000000) ((11338752179 : ℝ) / 5000000000) ((22677504559 : ℝ) / 10000000000) ((12072063687 : ℝ) / 1250000000) ((96576509517 : ℝ) / 10000000000) := by row
lemma row_15643 : Row 15643 ((39533710489 : ℝ) / 15625000000) ((2530157473117 : ℝ) / 1000000000000) ((90710547 : ℝ) / 40000000) ((22677636951 : ℝ) / 10000000000) ((19315557621 : ℝ) / 2000000000) ((48288894063 : ℝ) / 5000000000) := by row
lemma row_15647 : Row 15647 ((632555349413 : ℝ) / 250000000000) ((1265110699737 : ℝ) / 500000000000) ((22677901479 : ℝ) / 10000000000) ((283473771 : ℝ) / 125000000) ((96580344833 : ℝ) / 10000000000) ((48290172427 : ℝ) / 5000000000) := by row
lemma row_15649 : Row 15649 ((1265142653833 : ℝ) / 500000000000) ((2530285309489 : ℝ) / 1000000000000) ((2834754227 : ℝ) / 1250000000) ((22678034017 : ℝ) / 10000000000) ((96581622951 : ℝ) / 10000000000) ((24145405743 : ℝ) / 2500000000) := by row
lemma row_15661 : Row 15661 ((316293651189 : ℝ) / 125000000000) ((316293651417 : ℝ) / 125000000000) ((22678827443 : ℝ) / 10000000000) ((5669706911 : ℝ) / 2500000000) ((48294644117 : ℝ) / 5000000000) ((19317857651 : ℝ) / 2000000000) := by row
lemma row_15667 : Row 15667 ((1265206531197 : ℝ) / 500000000000) ((2530413064219 : ℝ) / 1000000000000) ((4535844801 : ℝ) / 2000000000) ((11339612103 : ℝ) / 5000000000) ((96593118673 : ℝ) / 10000000000) ((48296559347 : ℝ) / 5000000000) := by row
lemma row_15671 : Row 15671 ((2530476890823 : ℝ) / 1000000000000) ((2530476892649 : ℝ) / 1000000000000) ((11339744143 : ℝ) / 5000000000) ((22679488487 : ℝ) / 10000000000) ((19319134297 : ℝ) / 2000000000) ((48297835753 : ℝ) / 5000000000) := by row
lemma row_15679 : Row 15679 ((31631758787 : ℝ) / 12500000000) ((2530540704787 : ℝ) / 1000000000000) ((11340008313 : ℝ) / 5000000000) ((22680016827 : ℝ) / 10000000000) ((96600775153 : ℝ) / 10000000000) ((48300387587 : ℝ) / 5000000000) := by row
lemma row_15683 : Row 15683 ((2530604482537 : ℝ) / 1000000000000) ((506120896873 : ℝ) / 200000000000) ((5670070171 : ℝ) / 2500000000) ((4536056177 : ℝ) / 2000000000) ((96603326011 : ℝ) / 10000000000) ((6037707877 : ℝ) / 625000000) := by row
lemma row_15727 : Row 15727 ((2530668245847 : ℝ) / 1000000000000) ((632667061919 : ℝ) / 250000000000) ((22683180431 : ℝ) / 10000000000) ((2835397579 : ℝ) / 1250000000) ((12078917823 : ℝ) / 1250000000) ((19326268521 : ℝ) / 2000000000) := by row
lemma row_15731 : Row 15731 ((632682957691 : ℝ) / 250000000000) ((1265365916297 : ℝ) / 500000000000) ((56708609 : ℝ) / 25000000) ((22683443801 : ℝ) / 10000000000) ((48316942829 : ℝ) / 5000000000) ((96633885679 : ℝ) / 10000000000) := by row
lemma row_15733 : Row 15733 ((2530795399513 : ℝ) / 1000000000000) ((19771839073 : ℝ) / 7812500000) ((22683575157 : ℝ) / 10000000000) ((11341787679 : ℝ) / 5000000000) ((12079394619 : ℝ) / 1250000000) ((96635156973 : ℝ) / 10000000000) := by row
lemma row_15737 : Row 15737 ((2530858960181 : ℝ) / 1000000000000) ((2530858962013 : ℝ) / 1000000000000) ((4536767643 : ℝ) / 2000000000) ((1417739901 : ℝ) / 625000000) ((6039856191 : ℝ) / 625000000) ((96637699077 : ℝ) / 10000000000) := by row
lemma row_15739 : Row 15739 ((2530922504693 : ℝ) / 1000000000000) ((1265461253263 : ℝ) / 500000000000) ((22683969717 : ℝ) / 10000000000) ((11341984959 : ℝ) / 5000000000) ((19327793973 : ℝ) / 2000000000) ((48319484943 : ℝ) / 5000000000) := by row
lemma row_15749 : Row 15749 ((2530986041131 : ℝ) / 1000000000000) ((506197208593 : ℝ) / 200000000000) ((5671156737 : ℝ) / 2500000000) ((22684627149 : ℝ) / 10000000000) ((96645321491 : ℝ) / 10000000000) ((12080665189 : ℝ) / 1250000000) := by row
lemma row_15761 : Row 15761 ((101241981489 : ℝ) / 40000000000) ((126552476953 : ℝ) / 50000000000) ((22685415019 : ℝ) / 10000000000) ((1134270761 : ℝ) / 500000000) ((96652938121 : ℝ) / 10000000000) ((48326469071 : ℝ) / 5000000000) := by row
lemma row_15767 : Row 15767 ((101244519399 : ℝ) / 40000000000) ((2531112986811 : ℝ) / 1000000000000) ((4537161761 : ℝ) / 2000000000) ((11342904503 : ℝ) / 5000000000) ((48328372131 : ℝ) / 5000000000) ((96656744283 : ℝ) / 10000000000) := by row
lemma row_15773 : Row 15773 ((2531176408581 : ℝ) / 1000000000000) ((1265588205209 : ℝ) / 500000000000) ((22686202427 : ℝ) / 10000000000) ((5671550657 : ℝ) / 2500000000) ((48330274477 : ℝ) / 5000000000) ((3866421959 : ℝ) / 400000000) := by row
lemma row_15787 : Row 15787 ((2531239808061 : ℝ) / 1000000000000) ((2531239809899 : ℝ) / 1000000000000) ((4537424047 : ℝ) / 2000000000) ((5671780109 : ℝ) / 2500000000) ((19333884189 : ℝ) / 2000000000) ((48334710483 : ℝ) / 5000000000) := by row
lemma row_15791 : Row 15791 ((1265651575659 : ℝ) / 500000000000) ((2531303153157 : ℝ) / 1000000000000) ((22687382301 : ℝ) / 10000000000) ((11343691251 : ℝ) / 5000000000) ((48335977177 : ℝ) / 5000000000) ((154675127 : ℝ) / 16000000) := by row
lemma row_15797 : Row 15797 ((2531366478529 : ℝ) / 1000000000000) ((2531366480369 : ℝ) / 1000000000000) ((22687775263 : ℝ) / 10000000000) ((2835971933 : ℝ) / 1250000000) ((19335150653 : ℝ) / 2000000000) ((48337876643 : ℝ) / 5000000000) := by row
lemma row_15803 : Row 15803 ((2531429781687 : ℝ) / 1000000000000) ((316428722941 : ℝ) / 125000000000) ((22688168059 : ℝ) / 10000000000) ((1134408413 : ℝ) / 500000000) ((48339775367 : ℝ) / 5000000000) ((19335910151 : ℝ) / 2000000000) := by row
lemma row_15809 : Row 15809 ((2531493060811 : ℝ) / 1000000000000) ((2531493062653 : ℝ) / 1000000000000) ((5672140173 : ℝ) / 2500000000) ((22688560893 : ℝ) / 10000000000) ((2417083669 : ℝ) / 250000000) ((96683346781 : ℝ) / 10000000000) := by row
lemma row_15817 : Row 15817 ((1265778157959 : ℝ) / 500000000000) ((2531556317761 : ℝ) / 1000000000000) ((11344541973 : ℝ) / 5000000000) ((22689084147 : ℝ) / 10000000000) ((96688405889 : ℝ) / 10000000000) ((9668840591 : ℝ) / 1000000000) := by row
lemma row_15823 : Row 15823 ((316452442379 : ℝ) / 125000000000) ((632904885219 : ℝ) / 250000000000) ((4537895239 : ℝ) / 2000000000) ((5672369099 : ℝ) / 2500000000) ((96692198557 : ℝ) / 10000000000) ((48346099289 : ℝ) / 5000000000) := by row
lemma row_15859 : Row 15859 ((632920684543 : ℝ) / 250000000000) ((2531682740017 : ℝ) / 1000000000000) ((2836478281 : ℝ) / 1250000000) ((22691826449 : ℝ) / 10000000000) ((24178731101 : ℝ) / 2500000000) ((3868596977 : ℝ) / 400000000) := by row
lemma row_15877 : Row 15877 ((50634915877 : ℝ) / 20000000000) ((158234112231 : ℝ) / 62500000000) ((5673249767 : ℝ) / 2500000000) ((22692999269 : ℝ) / 10000000000) ((9672626799 : ℝ) / 1000000000) ((96726268011 : ℝ) / 10000000000) := by row
lemma row_15881 : Row 15881 ((63295219451 : ℝ) / 25000000000) ((2531808779887 : ℝ) / 1000000000000) ((4538651899 : ℝ) / 2000000000) ((1418328731 : ℝ) / 625000000) ((96728787041 : ℝ) / 10000000000) ((48364393531 : ℝ) / 5000000000) := by row
lemma row_15887 : Row 15887 ((1265935873183 : ℝ) / 500000000000) ((1265935874107 : ℝ) / 500000000000) ((22693650001 : ℝ) / 10000000000) ((11346825101 : ℝ) / 5000000000) ((96732564427 : ℝ) / 10000000000) ((3022892639 : ℝ) / 312500000) := by row
lemma row_15889 : Row 15889 ((2531934690911 : ℝ) / 1000000000000) ((63298367319 : ℝ) / 25000000000) ((22693780133 : ℝ) / 10000000000) ((11346890167 : ℝ) / 5000000000) ((48366911619 : ℝ) / 5000000000) ((96733823259 : ℝ) / 10000000000) := by row
lemma row_15901 : Row 15901 ((2531997627533 : ℝ) / 1000000000000) ((2531997629383 : ℝ) / 1000000000000) ((5673640137 : ℝ) / 2500000000) ((22694560749 : ℝ) / 10000000000) ((96741372783 : ℝ) / 10000000000) ((24185343201 : ℝ) / 2500000000) := by row
lemma row_15907 : Row 15907 ((2532060516659 : ℝ) / 1000000000000) ((253206051851 : ℝ) / 100000000000) ((1418434407 : ℝ) / 625000000) ((22694950713 : ℝ) / 10000000000) ((48372572709 : ℝ) / 5000000000) ((96745145439 : ℝ) / 10000000000) := by row
lemma row_15913 : Row 15913 ((158257711379 : ℝ) / 62500000000) ((633030845979 : ℝ) / 250000000000) ((22695340313 : ℝ) / 10000000000) ((11347670257 : ℝ) / 5000000000) ((12093614579 : ℝ) / 1250000000) ((96748916653 : ℝ) / 10000000000) := by row
lemma row_15919 : Row 15919 ((506437244753 : ℝ) / 200000000000) ((1266093112809 : ℝ) / 500000000000) ((709241561 : ℝ) / 312500000) ((22695730153 : ℝ) / 10000000000) ((96752686423 : ℝ) / 10000000000) ((24188171611 : ℝ) / 2500000000) := by row
lemma row_15923 : Row 15923 ((2532249041781 : ℝ) / 1000000000000) ((506449808727 : ℝ) / 200000000000) ((11347994811 : ℝ) / 5000000000) ((22695989823 : ℝ) / 10000000000) ((24188799707 : ℝ) / 2500000000) ((96755198849 : ℝ) / 10000000000) := by row
lemma row_15937 : Row 15937 ((158269490251 : ℝ) / 62500000000) ((2532311845871 : ℝ) / 1000000000000) ((22696897899 : ℝ) / 10000000000) ((226968981 : ℝ) / 100000000) ((48381993639 : ℝ) / 5000000000) ((96763987299 : ℝ) / 10000000000) := by row
lemma row_15959 : Row 15959 ((1266187295541 : ℝ) / 500000000000) ((1266187296469 : ℝ) / 500000000000) ((11349161707 : ℝ) / 5000000000) ((4539664723 : ℝ) / 2000000000) ((96777782113 : ℝ) / 10000000000) ((48388891067 : ℝ) / 5000000000) := by row
lemma row_15971 : Row 15971 ((2532437251649 : ℝ) / 1000000000000) ((1266218626753 : ℝ) / 500000000000) ((11349550027 : ℝ) / 5000000000) ((4539820051 : ℝ) / 2000000000) ((24196324639 : ℝ) / 2500000000) ((96785298577 : ℝ) / 10000000000) := by row
lemma row_15973 : Row 15973 ((506499973027 : ℝ) / 200000000000) ((2532499866993 : ℝ) / 1000000000000) ((22699229431 : ℝ) / 10000000000) ((354675463 : ℝ) / 156250000) ((96786550747 : ℝ) / 10000000000) ((6049159423 : ℝ) / 625000000) := by row
lemma row_15991 : Row 15991 ((1266281235391 : ℝ) / 500000000000) ((2532562472641 : ℝ) / 1000000000000) ((354693641 : ℝ) / 156250000) ((908015729 : ℝ) / 400000000) ((96797813419 : ℝ) / 10000000000) ((302493167 : ℝ) / 31250000) := by row
lemma row_16001 : Row 16001 ((1266312502979 : ℝ) / 500000000000) ((1266312503909 : ℝ) / 500000000000) ((22701038841 : ℝ) / 10000000000) ((11350519521 : ℝ) / 5000000000) ((48402032491 : ℝ) / 5000000000) ((96804065003 : ℝ) / 10000000000) := by row
lemma row_16007 : Row 16007 ((2532687502051 : ℝ) / 1000000000000) ((316585937989 : ℝ) / 125000000000) ((22701426117 : ℝ) / 10000000000) ((11350713159 : ℝ) / 5000000000) ((19361562809 : ℝ) / 2000000000) ((48403907033 : ℝ) / 5000000000) := by row
lemma row_16033 : Row 16033 ((2532749974719 : ℝ) / 1000000000000) ((2532749976581 : ℝ) / 1000000000000) ((4540620493 : ℝ) / 2000000000) ((11351551333 : ℝ) / 5000000000) ((96824043761 : ℝ) / 10000000000) ((48412021891 : ℝ) / 5000000000) := by row
lemma row_16057 : Row 16057 ((1266406173039 : ℝ) / 500000000000) ((2532812347941 : ℝ) / 1000000000000) ((22704647203 : ℝ) / 10000000000) ((5676161851 : ℝ) / 2500000000) ((19367800339 : ℝ) / 2000000000) ((24209750429 : ℝ) / 2500000000) := by row
lemma row_16061 : Row 16061 ((633218656053 : ℝ) / 250000000000) ((633218656519 : ℝ) / 250000000000) ((22704904411 : ℝ) / 10000000000) ((5676226153 : ℝ) / 2500000000) ((9684149251 : ℝ) / 1000000000) ((96841492531 : ℝ) / 10000000000) := by row
lemma row_16063 : Row 16063 ((506587377367 : ℝ) / 200000000000) ((25329368887 : ℝ) / 10000000000) ((22705032989 : ℝ) / 10000000000) ((2270503319 : ℝ) / 1000000000) ((19368547537 : ℝ) / 2000000000) ((48421368853 : ℝ) / 5000000000) := by row
lemma row_16067 : Row 16067 ((1266499570853 : ℝ) / 500000000000) ((633249785893 : ℝ) / 250000000000) ((5676322523 : ℝ) / 2500000000) ((22705290293 : ℝ) / 10000000000) ((9684522757 : ℝ) / 1000000000) ((96845227591 : ℝ) / 10000000000) := by row
lemma row_16069 : Row 16069 ((1266530690539 : ℝ) / 500000000000) ((506612276589 : ℝ) / 200000000000) ((22705418617 : ℝ) / 10000000000) ((11352709409 : ℝ) / 5000000000) ((2421161807 : ℝ) / 250000000) ((96846472301 : ℝ) / 10000000000) := by row
lemma row_16073 : Row 16073 ((79160112897 : ℝ) / 31250000000) ((633280903643 : ℝ) / 250000000000) ((11352837807 : ℝ) / 5000000000) ((4541135163 : ℝ) / 2000000000) ((19369792247 : ℝ) / 2000000000) ((12106120157 : ℝ) / 1250000000) := by row
lemma row_16087 : Row 16087 ((1266592914421 : ℝ) / 500000000000) ((2533185830711 : ℝ) / 1000000000000) ((22706574547 : ℝ) / 10000000000) ((5676643687 : ℝ) / 2500000000) ((96857667703 : ℝ) / 10000000000) ((24214416931 : ℝ) / 2500000000) := by row
lemma row_16091 : Row 16091 ((633311997709 : ℝ) / 250000000000) ((1266623996353 : ℝ) / 500000000000) ((22706831227 : ℝ) / 10000000000) ((5676707857 : ℝ) / 2500000000) ((48430076937 : ℝ) / 5000000000) ((19372030779 : ℝ) / 2000000000) := by row
lemma row_16097 : Row 16097 ((2533310137377 : ℝ) / 1000000000000) ((158331883703 : ℝ) / 62500000000) ((11353608057 : ℝ) / 5000000000) ((4541443263 : ℝ) / 2000000000) ((24215970493 : ℝ) / 2500000000) ((96863881993 : ℝ) / 10000000000) := by row
lemma row_16103 : Row 16103 ((1266686130377 : ℝ) / 500000000000) ((1266686131313 : ℝ) / 500000000000) ((22707600843 : ℝ) / 10000000000) ((5676900261 : ℝ) / 2500000000) ((2421690217 : ℝ) / 250000000) ((96867608701 : ℝ) / 10000000000) := by row
lemma row_16111 : Row 16111 ((2533434360983 : ℝ) / 1000000000000) ((316679295357 : ℝ) / 125000000000) ((2270811357 : ℝ) / 1000000000) ((22708113771 : ℝ) / 10000000000) ((12109071933 : ℝ) / 1250000000) ((19374515097 : ℝ) / 2000000000) := by row
lemma row_16127 : Row 16127 ((316687053797 : ℝ) / 125000000000) ((10133985729 : ℝ) / 4000000000) ((1135456909 : ℝ) / 500000000) ((22709138381 : ℝ) / 10000000000) ((96882501639 : ℝ) / 10000000000) ((4844125083 : ℝ) / 500000000) := by row
lemma row_16139 : Row 16139 ((633389609547 : ℝ) / 250000000000) ((2533558440063 : ℝ) / 1000000000000) ((11354952951 : ℝ) / 5000000000) ((22709906103 : ℝ) / 10000000000) ((9688993981 : ℝ) / 1000000000) ((96889939831 : ℝ) / 10000000000) := by row
lemma row_16141 : Row 16141 ((506724079979 : ℝ) / 200000000000) ((2533620401771 : ℝ) / 1000000000000) ((4542006759 : ℝ) / 2000000000) ((5677508499 : ℝ) / 2500000000) ((96891178967 : ℝ) / 10000000000) ((24222794747 : ℝ) / 2500000000) := by row
lemma row_16183 : Row 16183 ((101347294157 : ℝ) / 40000000000) ((1266841177901 : ℝ) / 500000000000) ((11356357753 : ℝ) / 5000000000) ((22712715707 : ℝ) / 10000000000) ((19383433173 : ℝ) / 2000000000) ((48458582943 : ℝ) / 5000000000) := by row
lemma row_16187 : Row 16187 ((633436036791 : ℝ) / 250000000000) ((1266872074521 : ℝ) / 500000000000) ((11356485253 : ℝ) / 5000000000) ((22712970707 : ℝ) / 10000000000) ((96919637289 : ℝ) / 10000000000) ((9691963731 : ℝ) / 1000000000) := by row
lemma row_16189 : Row 16189 ((2533805925133 : ℝ) / 1000000000000) ((633451481753 : ℝ) / 250000000000) ((1135654899 : ℝ) / 500000000) ((22713098181 : ℝ) / 10000000000) ((24230218193 : ℝ) / 2500000000) ((96920872793 : ℝ) / 10000000000) := by row
lemma row_16193 : Row 16193 ((253386769547 : ℝ) / 100000000000) ((50677353947 : ℝ) / 20000000000) ((22713352877 : ℝ) / 10000000000) ((11356676539 : ℝ) / 5000000000) ((1211541791 : ℝ) / 125000000) ((96923343301 : ℝ) / 10000000000) := by row
lemma row_16217 : Row 16217 ((2533929450549 : ℝ) / 1000000000000) ((253392945243 : ℝ) / 100000000000) ((22714880797 : ℝ) / 10000000000) ((11357440499 : ℝ) / 5000000000) ((96938153527 : ℝ) / 10000000000) ((24234538387 : ℝ) / 2500000000) := by row
lemma row_16223 : Row 16223 ((506798222847 : ℝ) / 200000000000) ((2533991116117 : ℝ) / 1000000000000) ((22715262387 : ℝ) / 10000000000) ((5678815647 : ℝ) / 2500000000) ((12117731583 : ℝ) / 1250000000) ((19388370537 : ℝ) / 2000000000) := by row
lemma row_16229 : Row 16229 ((506810551023 : ℝ) / 200000000000) ((1267026378499 : ℝ) / 500000000000) ((11357821911 : ℝ) / 5000000000) ((22715644023 : ℝ) / 10000000000) ((96945550433 : ℝ) / 10000000000) ((48472775227 : ℝ) / 5000000000) := by row
lemma row_16231 : Row 16231 ((1267057186603 : ℝ) / 500000000000) ((253411437509 : ℝ) / 100000000000) ((5678942733 : ℝ) / 2500000000) ((22715771133 : ℝ) / 10000000000) ((96946782719 : ℝ) / 10000000000) ((4847339137 : ℝ) / 500000000) := by row
lemma row_16249 : Row 16249 ((316771997963 : ℝ) / 125000000000) ((2534175985589 : ℝ) / 1000000000000) ((5679228537 : ℝ) / 2500000000) ((22716914349 : ℝ) / 10000000000) ((3029933327 : ℝ) / 312500000) ((19391573297 : ℝ) / 2000000000) := by row
lemma row_16253 : Row 16253 ((39597461343 : ℝ) / 15625000000) ((1267118763919 : ℝ) / 500000000000) ((22717168007 : ℝ) / 10000000000) ((1419823013 : ℝ) / 625000000) ((96960327851 : ℝ) / 10000000000) ((1515005123 : ℝ) / 156250000) := by row
lemma row_16267 : Row 16267 ((1267149526527 : ℝ) / 500000000000) ((2534299054941 : ℝ) / 1000000000000) ((709939249 : ℝ) / 312500000) ((22718056169 : ℝ) / 10000000000) ((96968937937 : ℝ) / 10000000000) ((48484468979 : ℝ) / 5000000000) := by row
lemma row_16273 : Row 16273 ((633590131801 : ℝ) / 250000000000) ((633590132273 : ℝ) / 250000000000) ((4543687253 : ℝ) / 2000000000) ((11359218233 : ℝ) / 5000000000) ((48486312853 : ℝ) / 5000000000) ((96972625727 : ℝ) / 10000000000) := by row
lemma row_16301 : Row 16301 ((39600343417 : ℝ) / 15625000000) ((2534421980577 : ℝ) / 1000000000000) ((22720208941 : ℝ) / 10000000000) ((11360104571 : ℝ) / 5000000000) ((12123727167 : ℝ) / 1250000000) ((96989817357 : ℝ) / 10000000000) := by row
lemma row_16319 : Row 16319 ((2534483324617 : ℝ) / 1000000000000) ((2534483326507 : ℝ) / 1000000000000) ((11360673373 : ℝ) / 5000000000) ((22721346947 : ℝ) / 10000000000) ((97000853511 : ℝ) / 10000000000) ((24250213383 : ℝ) / 2500000000) := by row
lemma row_16333 : Row 16333 ((2534544602881 : ℝ) / 1000000000000) ((633636151193 : ℝ) / 250000000000) ((22722230749 : ℝ) / 10000000000) ((454444619 : ℝ) / 200000000) ((9700942879 : ℝ) / 1000000000) ((97009428811 : ℝ) / 10000000000) := by row
lemma row_16339 : Row 16339 ((126730291431 : ℝ) / 50000000000) ((158412864407 : ℝ) / 62500000000) ((22722609351 : ℝ) / 10000000000) ((1420163097 : ℝ) / 625000000) ((4850655083 : ℝ) / 500000000) ((97013101681 : ℝ) / 10000000000) := by row
lemma row_16349 : Row 16349 ((633666757969 : ℝ) / 250000000000) ((2534667033769 : ℝ) / 1000000000000) ((11361620007 : ℝ) / 5000000000) ((4544648043 : ℝ) / 2000000000) ((97019220113 : ℝ) / 10000000000) ((48509610067 : ℝ) / 5000000000) := by row
lemma row_16361 : Row 16361 ((39605128089 : ℝ) / 15625000000) ((253472819959 : ℝ) / 100000000000) ((22723996249 : ℝ) / 10000000000) ((454479929 : ℝ) / 200000000) ((97026557319 : ℝ) / 10000000000) ((4851327867 : ℝ) / 500000000) := by row
lemma row_16363 : Row 16363 ((1267394659327 : ℝ) / 500000000000) ((2534789320549 : ℝ) / 1000000000000) ((22724122229 : ℝ) / 10000000000) ((2272412243 : ℝ) / 1000000000) ((6064236229 : ℝ) / 625000000) ((19405555937 : ℝ) / 2000000000) := by row
lemma row_16369 : Row 16369 ((2534850432141 : ℝ) / 1000000000000) ((2534850434037 : ℝ) / 1000000000000) ((4544900013 : ℝ) / 2000000000) ((11362250133 : ℝ) / 5000000000) ((97031445801 : ℝ) / 10000000000) ((48515722911 : ℝ) / 5000000000) := by row
lemma row_16381 : Row 16381 ((2534911523227 : ℝ) / 1000000000000) ((633727881281 : ℝ) / 250000000000) ((22725255281 : ℝ) / 10000000000) ((11362627741 : ℝ) / 5000000000) ((48519387023 : ℝ) / 5000000000) ((97038774067 : ℝ) / 10000000000) := by row
lemma row_16411 : Row 16411 ((2534972569561 : ℝ) / 1000000000000) ((2534972571459 : ℝ) / 1000000000000) ((11363570327 : ℝ) / 5000000000) ((4545428171 : ℝ) / 2000000000) ((24264267799 : ℝ) / 2500000000) ((97057071217 : ℝ) / 10000000000) := by row
lemma row_16417 : Row 16417 ((2535033504299 : ℝ) / 1000000000000) ((1267516753099 : ℝ) / 500000000000) ((2840939659 : ℝ) / 1250000000) ((22727517473 : ℝ) / 10000000000) ((24265181653 : ℝ) / 2500000000) ((97060726633 : ℝ) / 10000000000) := by row
lemma row_16421 : Row 16421 ((2535094416767 : ℝ) / 1000000000000) ((2535094418667 : ℝ) / 1000000000000) ((22727768267 : ℝ) / 10000000000) ((5681942117 : ℝ) / 2500000000) ((48531581407 : ℝ) / 5000000000) ((19412632567 : ℝ) / 2000000000) := by row
lemma row_16427 : Row 16427 ((1267577657199 : ℝ) / 500000000000) ((2535155316299 : ℝ) / 1000000000000) ((2841018079 : ℝ) / 1250000000) ((22728144833 : ℝ) / 10000000000) ((19413363201 : ℝ) / 2000000000) ((48533408013 : ℝ) / 5000000000) := by row
lemma row_16433 : Row 16433 ((1267608094893 : ℝ) / 500000000000) ((316902023961 : ℝ) / 125000000000) ((11364260423 : ℝ) / 5000000000) ((22728521047 : ℝ) / 10000000000) ((97070467861 : ℝ) / 10000000000) ((48535233941 : ℝ) / 5000000000) := by row
lemma row_16447 : Row 16447 ((2535277042947 : ℝ) / 1000000000000) ((50705540897 : ℝ) / 20000000000) ((22729398089 : ℝ) / 10000000000) ((2272939829 : ℝ) / 1000000000) ((97078983677 : ℝ) / 10000000000) ((48539491849 : ℝ) / 5000000000) := by row
lemma row_16451 : Row 16451 ((633834461077 : ℝ) / 250000000000) ((633834461553 : ℝ) / 250000000000) ((22729648579 : ℝ) / 10000000000) ((1136482439 : ℝ) / 500000000) ((24270353859 : ℝ) / 2500000000) ((97081415457 : ℝ) / 10000000000) := by row
lemma row_16453 : Row 16453 ((1267699315443 : ℝ) / 500000000000) ((2535398632791 : ℝ) / 1000000000000) ((22729773799 : ℝ) / 10000000000) ((11364887 : ℝ) / 5000000) ((97082631093 : ℝ) / 10000000000) ((48541315557 : ℝ) / 5000000000) := by row
lemma row_16477 : Row 16477 ((101418376403 : ℝ) / 40000000000) ((2535459411981 : ℝ) / 1000000000000) ((11365637563 : ℝ) / 5000000000) ((22731275327 : ℝ) / 10000000000) ((9709720747 : ℝ) / 1000000000) ((97097207491 : ℝ) / 10000000000) := by row
lemma row_16481 : Row 16481 ((1267760050367 : ℝ) / 500000000000) ((2535520102641 : ℝ) / 1000000000000) ((22731525113 : ℝ) / 10000000000) ((11365762657 : ℝ) / 5000000000) ((48549817401 : ℝ) / 5000000000) ((97099634823 : ℝ) / 10000000000) := by row
lemma row_16487 : Row 16487 ((2535580776663 : ℝ) / 1000000000000) ((2535580778571 : ℝ) / 1000000000000) ((355185937 : ℝ) / 156250000) ((22731900169 : ℝ) / 10000000000) ((19420654939 : ℝ) / 2000000000) ((24275818679 : ℝ) / 2500000000) := by row
lemma row_16493 : Row 16493 ((2535641430511 : ℝ) / 1000000000000) ((126782071621 : ℝ) / 50000000000) ((1420767167 : ℝ) / 625000000) ((22732274873 : ℝ) / 10000000000) ((6069182079 : ℝ) / 625000000) ((19421382657 : ℝ) / 2000000000) := by row
lemma row_16519 : Row 16519 ((1267851031147 : ℝ) / 500000000000) ((633925516051 : ℝ) / 250000000000) ((4546779331 : ℝ) / 2000000000) ((2841737107 : ℝ) / 1250000000) ((19424533023 : ℝ) / 2000000000) ((6070166571 : ℝ) / 625000000) := by row
lemma row_16529 : Row 16529 ((1267881299323 : ℝ) / 500000000000) ((2535762600557 : ℝ) / 1000000000000) ((4546903949 : ℝ) / 2000000000) ((11367259973 : ℝ) / 5000000000) ((97128716919 : ℝ) / 10000000000) ((4856435847 : ℝ) / 500000000) := by row
lemma row_16547 : Row 16547 ((2535823098373 : ℝ) / 1000000000000) ((507164620057 : ℝ) / 200000000000) ((22735640259 : ℝ) / 10000000000) ((1136782023 : ℝ) / 500000000) ((6071225059 : ℝ) / 625000000) ((19427920193 : ℝ) / 2000000000) := by row
lemma row_16553 : Row 16553 ((1238224381 : ℝ) / 488281250) ((2535883534201 : ℝ) / 1000000000000) ((4547202693 : ℝ) / 2000000000) ((11368006833 : ℝ) / 5000000000) ((48571613161 : ℝ) / 5000000000) ((97143226343 : ℝ) / 10000000000) := by row
lemma row_16561 : Row 16561 ((2535943944297 : ℝ) / 1000000000000) ((2535943946211 : ℝ) / 1000000000000) ((11368255421 : ℝ) / 5000000000) ((22736511043 : ℝ) / 10000000000) ((19429611623 : ℝ) / 2000000000) ((12143507267 : ℝ) / 1250000000) := by row
lemma row_16567 : Row 16567 ((634001081781 : ℝ) / 250000000000) ((2536004329039 : ℝ) / 1000000000000) ((227368837 : ℝ) / 100000000) ((22736883901 : ℝ) / 10000000000) ((97151680429 : ℝ) / 10000000000) ((1943033609 : ℝ) / 200000000) := by row
lemma row_16573 : Row 16573 ((1268032344041 : ℝ) / 500000000000) ((1268032344999 : ℝ) / 500000000000) ((22737256409 : ℝ) / 10000000000) ((2273725661 : ℝ) / 1000000000) ((97155301431 : ℝ) / 10000000000) ((24288825363 : ℝ) / 2500000000) := by row
lemma row_16603 : Row 16603 ((2536125027187 : ℝ) / 1000000000000) ((158507814319 : ℝ) / 62500000000) ((22739117727 : ℝ) / 10000000000) ((2842389741 : ℝ) / 1250000000) ((97173386799 : ℝ) / 10000000000) ((4858669341 : ℝ) / 500000000) := by row
lemma row_16607 : Row 16607 ((507237051453 : ℝ) / 200000000000) ((2536185259183 : ℝ) / 1000000000000) ((11369682811 : ℝ) / 5000000000) ((22739365823 : ℝ) / 10000000000) ((94898238 : ℝ) / 9765625) ((97175795733 : ℝ) / 10000000000) := by row
lemma row_16619 : Row 16619 ((634061368209 : ℝ) / 250000000000) ((507249094951 : ℝ) / 200000000000) ((22740108913 : ℝ) / 10000000000) ((11370054557 : ℝ) / 5000000000) ((97183018971 : ℝ) / 10000000000) ((6073938687 : ℝ) / 625000000) := by row
lemma row_16631 : Row 16631 ((19814887851 : ℝ) / 7812500000) ((9907443933 : ℝ) / 3906250000) ((22740851613 : ℝ) / 10000000000) ((11370425907 : ℝ) / 5000000000) ((12148779627 : ℝ) / 1250000000) ((97190237037 : ℝ) / 10000000000) := by row
lemma row_16633 : Row 16633 ((2536365773603 : ℝ) / 1000000000000) ((634091443881 : ℝ) / 250000000000) ((11370487669 : ℝ) / 5000000000) ((22740975539 : ℝ) / 10000000000) ((97191439517 : ℝ) / 10000000000) ((48595719769 : ℝ) / 5000000000) := by row
lemma row_16649 : Row 16649 ((317053236881 : ℝ) / 125000000000) ((253642589697 : ℝ) / 100000000000) ((11370982277 : ℝ) / 5000000000) ((4548392951 : ℝ) / 2000000000) ((3888042173 : ℝ) / 400000000) ((48600527173 : ℝ) / 5000000000) := by row
lemma row_16651 : Row 16651 ((507297191743 : ℝ) / 200000000000) ((1268242980319 : ℝ) / 500000000000) ((22742088133 : ℝ) / 10000000000) ((11371044167 : ℝ) / 5000000000) ((48601127763 : ℝ) / 5000000000) ((97202255547 : ℝ) / 10000000000) := by row
lemma row_16657 : Row 16657 ((39633531487 : ℝ) / 15625000000) ((634136504273 : ℝ) / 250000000000) ((22742458769 : ℝ) / 10000000000) ((2274245897 : ℝ) / 1000000000) ((12150732283 : ℝ) / 1250000000) ((19441171657 : ℝ) / 2000000000) := by row
lemma row_16661 : Row 16661 ((634151512497 : ℝ) / 250000000000) ((2536606051913 : ℝ) / 1000000000000) ((22742705779 : ℝ) / 10000000000) ((1137135299 : ℝ) / 500000000) ((97208259369 : ℝ) / 10000000000) ((9720825939 : ℝ) / 1000000000) := by row
lemma row_16673 : Row 16673 ((1268333035197 : ℝ) / 500000000000) ((1981770369 : ℝ) / 781250000) ((11371723207 : ℝ) / 5000000000) ((4548689323 : ℝ) / 2000000000) ((3888618369 : ℝ) / 400000000) ((48607729623 : ℝ) / 5000000000) := by row
lemma row_16691 : Row 16691 ((1268363023801 : ℝ) / 500000000000) ((2536726049529 : ℝ) / 1000000000000) ((11372278133 : ℝ) / 5000000000) ((22744556467 : ℝ) / 10000000000) ((97226249299 : ℝ) / 10000000000) ((2430656233 : ℝ) / 250000000) := by row
lemma row_16693 : Row 16693 ((2536785960129 : ℝ) / 1000000000000) ((2536785962057 : ℝ) / 1000000000000) ((22744679501 : ℝ) / 10000000000) ((11372339851 : ℝ) / 5000000000) ((48613723739 : ℝ) / 5000000000) ((97227447499 : ℝ) / 10000000000) := by row
lemma row_16699 : Row 16699 ((1268422932739 : ℝ) / 500000000000) ((2536845867407 : ℝ) / 1000000000000) ((2274504911 : ℝ) / 1000000000) ((22745049311 : ℝ) / 10000000000) ((97231041153 : ℝ) / 10000000000) ((48615520587 : ℝ) / 5000000000) := by row
lemma row_16703 : Row 16703 ((2536905749303 : ℝ) / 1000000000000) ((2536905751233 : ℝ) / 1000000000000) ((11372647717 : ℝ) / 5000000000) ((4549059127 : ℝ) / 2000000000) ((97233436219 : ℝ) / 10000000000) ((1215417953 : ℝ) / 125000000) := by row
lemma row_16729 : Row 16729 ((2536965618787 : ℝ) / 1000000000000) ((1268482810359 : ℝ) / 500000000000) ((11373447479 : ℝ) / 5000000000) ((22746895159 : ℝ) / 10000000000) ((97248990183 : ℝ) / 10000000000) ((24312247551 : ℝ) / 2500000000) := by row
lemma row_16741 : Row 16741 ((2537025395223 : ℝ) / 1000000000000) ((507405079431 : ℝ) / 200000000000) ((909905291 : ℝ) / 400000000) ((5686908119 : ℝ) / 2500000000) ((6078510049 : ℝ) / 625000000) ((19451232161 : ℝ) / 2000000000) := by row
lemma row_16747 : Row 16747 ((2537085128811 : ℝ) / 1000000000000) ((317135641343 : ℝ) / 125000000000) ((4549600143 : ℝ) / 2000000000) ((5687000229 : ℝ) / 2500000000) ((97259744157 : ℝ) / 10000000000) ((48629872089 : ℝ) / 5000000000) := by row
lemma row_16759 : Row 16759 ((1268572420499 : ℝ) / 500000000000) ((634286210733 : ℝ) / 250000000000) ((22748737159 : ℝ) / 10000000000) ((284359217 : ℝ) / 125000000) ((97266907053 : ℝ) / 10000000000) ((48633453537 : ℝ) / 5000000000) := by row
lemma row_16763 : Row 16763 ((2537204510429 : ℝ) / 1000000000000) ((634301128091 : ℝ) / 250000000000) ((22748982511 : ℝ) / 10000000000) ((2843622839 : ℝ) / 1250000000) ((48634646773 : ℝ) / 5000000000) ((97269293567 : ℝ) / 10000000000) := by row
lemma row_16787 : Row 16787 ((2537264165621 : ℝ) / 1000000000000) ((2537264167557 : ℝ) / 1000000000000) ((22750453269 : ℝ) / 10000000000) ((2275045347 : ℝ) / 1000000000) ((97283600553 : ℝ) / 10000000000) ((48641800287 : ℝ) / 5000000000) := by row
lemma row_16811 : Row 16811 ((1268661867763 : ℝ) / 500000000000) ((2537323737463 : ℝ) / 1000000000000) ((22751921709 : ℝ) / 10000000000) ((2275192191 : ℝ) / 1000000000) ((1216223589 : ℝ) / 125000000) ((97297887141 : ℝ) / 10000000000) := by row
lemma row_16823 : Row 16823 ((2537383220387 : ℝ) / 1000000000000) ((101495328893 : ℝ) / 40000000000) ((22752655063 : ℝ) / 10000000000) ((711020477 : ℝ) / 312500000) ((97305022757 : ℝ) / 10000000000) ((48652511389 : ℝ) / 5000000000) := by row
lemma row_16829 : Row 16829 ((2537442662817 : ℝ) / 1000000000000) ((634360666189 : ℝ) / 250000000000) ((22753021523 : ℝ) / 10000000000) ((5688255431 : ℝ) / 2500000000) ((97308588667 : ℝ) / 10000000000) ((6081786793 : ℝ) / 625000000) := by row
lemma row_16831 : Row 16831 ((1268751042027 : ℝ) / 500000000000) ((1268751042997 : ℝ) / 500000000000) ((4550628729 : ℝ) / 2000000000) ((11376571923 : ℝ) / 5000000000) ((97309777021 : ℝ) / 10000000000) ((48654888521 : ℝ) / 5000000000) := by row
lemma row_16843 : Row 16843 ((253756149823 : ℝ) / 100000000000) ((2537561500171 : ℝ) / 1000000000000) ((11376938019 : ℝ) / 5000000000) ((22753876239 : ℝ) / 10000000000) ((97316904181 : ℝ) / 10000000000) ((48658452101 : ℝ) / 5000000000) := by row
lemma row_16871 : Row 16871 ((101504834803 : ℝ) / 40000000000) ((2537620872017 : ℝ) / 1000000000000) ((22755582719 : ℝ) / 10000000000) ((568889573 : ℝ) / 250000000) ((380209041 : ℝ) / 39062500) ((97333514517 : ℝ) / 10000000000) := by row
lemma row_16879 : Row 16879 ((317210017923 : ℝ) / 125000000000) ((2537680145327 : ℝ) / 1000000000000) ((22756069769 : ℝ) / 10000000000) ((2275606997 : ℝ) / 1000000000) ((24334563809 : ℝ) / 2500000000) ((97338255257 : ℝ) / 10000000000) := by row
lemma row_16883 : Row 16883 ((2537739388599 : ℝ) / 1000000000000) ((2537739390543 : ℝ) / 1000000000000) ((11378156599 : ℝ) / 5000000000) ((22756313399 : ℝ) / 10000000000) ((24335156191 : ℝ) / 2500000000) ((19468124957 : ℝ) / 2000000000) := by row
lemma row_16889 : Row 16889 ((1268899309889 : ℝ) / 500000000000) ((2537798621723 : ℝ) / 1000000000000) ((22756678223 : ℝ) / 10000000000) ((2844584803 : ℝ) / 1250000000) ((24336044501 : ℝ) / 2500000000) ((3893767121 : ℝ) / 400000000) := by row
lemma row_16901 : Row 16901 ((1268928914957 : ℝ) / 500000000000) ((126892891593 : ℝ) / 50000000000) ((5689351961 : ℝ) / 2500000000) ((4551481609 : ℝ) / 2000000000) ((97351280697 : ℝ) / 10000000000) ((48675640359 : ℝ) / 5000000000) := by row
lemma row_16903 : Row 16903 ((253791699801 : ℝ) / 100000000000) ((2537916999957 : ℝ) / 1000000000000) ((1422345587 : ℝ) / 625000000) ((22757529593 : ℝ) / 10000000000) ((97352463989 : ℝ) / 10000000000) ((9735246401 : ℝ) / 1000000000) := by row
lemma row_16921 : Row 16921 ((507595231821 : ℝ) / 200000000000) ((2537976161053 : ℝ) / 1000000000000) ((2275862261 : ℝ) / 1000000000) ((22758622811 : ℝ) / 10000000000) ((2434077683 : ℝ) / 250000000) ((97363107341 : ℝ) / 10000000000) := by row
lemma row_16927 : Row 16927 ((2538035257267 : ℝ) / 1000000000000) ((158627203701 : ℝ) / 62500000000) ((22758986731 : ℝ) / 10000000000) ((5689746733 : ℝ) / 2500000000) ((97366652581 : ℝ) / 10000000000) ((48683326301 : ℝ) / 5000000000) := by row
lemma row_16931 : Row 16931 ((31726179181 : ℝ) / 12500000000) ((253809433643 : ℝ) / 100000000000) ((113796147 : ℝ) / 50000000) ((22759229601 : ℝ) / 10000000000) ((97369015391 : ℝ) / 10000000000) ((24342253853 : ℝ) / 2500000000) := by row
lemma row_16937 : Row 16937 ((317269174717 : ℝ) / 125000000000) ((2538153399687 : ℝ) / 1000000000000) ((5689898321 : ℝ) / 2500000000) ((4551918697 : ℝ) / 2000000000) ((48686279279 : ℝ) / 5000000000) ((97372558579 : ℝ) / 10000000000) := by row
lemma row_16943 : Row 16943 ((2538212440069 : ℝ) / 1000000000000) ((2538212442021 : ℝ) / 1000000000000) ((11379978513 : ℝ) / 5000000000) ((22759957227 : ℝ) / 10000000000) ((97376100471 : ℝ) / 10000000000) ((24344025123 : ℝ) / 2500000000) := by row
lemma row_16963 : Row 16963 ((2538271461493 : ℝ) / 1000000000000) ((1269135731723 : ℝ) / 500000000000) ((11380584237 : ℝ) / 5000000000) ((910446747 : ℝ) / 400000000) ((48693948897 : ℝ) / 5000000000) ((19477579563 : ℝ) / 2000000000) := by row
lemma row_16979 : Row 16979 ((2538330413329 : ℝ) / 1000000000000) ((2538330415283 : ℝ) / 1000000000000) ((22762136499 : ℝ) / 10000000000) ((227621367 : ℝ) / 100000000) ((97397325643 : ℝ) / 10000000000) ((3043666427 : ℝ) / 312500000) := by row
lemma row_16981 : Row 16981 ((634597327403 : ℝ) / 250000000000) ((2538389311567 : ℝ) / 1000000000000) ((22762257431 : ℝ) / 10000000000) ((711320551 : ℝ) / 312500000) ((97398503499 : ℝ) / 10000000000) ((608740647 : ℝ) / 62500000) := by row
lemma row_16987 : Row 16987 ((1269224099479 : ℝ) / 500000000000) ((1269224100457 : ℝ) / 500000000000) ((11381310067 : ℝ) / 5000000000) ((4552524067 : ℝ) / 2000000000) ((24350509059 : ℝ) / 2500000000) ((97402036257 : ℝ) / 10000000000) := by row
lemma row_16993 : Row 16993 ((158656691719 : ℝ) / 62500000000) ((2538507069461 : ℝ) / 1000000000000) ((2845372837 : ℝ) / 1250000000) ((22762982897 : ℝ) / 10000000000) ((3896222709 : ℝ) / 400000000) ((48702783873 : ℝ) / 5000000000) := by row
lemma row_17011 : Row 17011 ((19832546213 : ℝ) / 7812500000) ((1269282958611 : ℝ) / 500000000000) ((4552813907 : ℝ) / 2000000000) ((2845508717 : ℝ) / 1250000000) ((24354038679 : ℝ) / 2500000000) ((97416154737 : ℝ) / 10000000000) := by row
lemma row_17021 : Row 17021 ((507724940151 : ℝ) / 200000000000) ((1269312351357 : ℝ) / 500000000000) ((11382336393 : ℝ) / 5000000000) ((22764672987 : ℝ) / 10000000000) ((48711015769 : ℝ) / 5000000000) ((97422031559 : ℝ) / 10000000000) := by row
lemma row_17027 : Row 17027 ((2538683451709 : ℝ) / 1000000000000) ((2538683453669 : ℝ) / 1000000000000) ((455300691 : ℝ) / 200000000) ((22765034751 : ℝ) / 10000000000) ((48712777987 : ℝ) / 5000000000) ((19485111199 : ℝ) / 2000000000) := by row
lemma row_17029 : Row 17029 ((63468554549 : ℝ) / 25000000000) ((2538742183921 : ℝ) / 1000000000000) ((11382577553 : ℝ) / 5000000000) ((22765155307 : ℝ) / 10000000000) ((9742673051 : ℝ) / 1000000000) ((97426730531 : ℝ) / 10000000000) := by row
lemma row_17033 : Row 17033 ((1269400452657 : ℝ) / 500000000000) ((634700226819 : ℝ) / 250000000000) ((5691349043 : ℝ) / 2500000000) ((22765396373 : ℝ) / 10000000000) ((761164681 : ℝ) / 78125000) ((97429079189 : ℝ) / 10000000000) := by row
lemma row_17041 : Row 17041 ((2538859614877 : ℝ) / 1000000000000) ((63471490421 : ℝ) / 25000000000) ((11382939059 : ℝ) / 5000000000) ((22765878319 : ℝ) / 10000000000) ((97433774831 : ℝ) / 10000000000) ((24358443713 : ℝ) / 2500000000) := by row
lemma row_17047 : Row 17047 ((2538918296879 : ℝ) / 1000000000000) ((2538918298843 : ℝ) / 1000000000000) ((22766239413 : ℝ) / 10000000000) ((11383119807 : ℝ) / 5000000000) ((97437295131 : ℝ) / 10000000000) ((6089830947 : ℝ) / 625000000) := by row
lemma row_17053 : Row 17053 ((2538976958227 : ℝ) / 1000000000000) ((39671515003 : ℝ) / 15625000000) ((2845825071 : ℝ) / 1250000000) ((22766600769 : ℝ) / 10000000000) ((97440814193 : ℝ) / 10000000000) ((48720407107 : ℝ) / 5000000000) := by row
lemma row_17077 : Row 17077 ((507807119787 : ℝ) / 200000000000) ((2539035600901 : ℝ) / 1000000000000) ((22768043789 : ℝ) / 10000000000) ((2276804399 : ℝ) / 1000000000) ((24363719517 : ℝ) / 2500000000) ((97454878089 : ℝ) / 10000000000) := by row
lemma row_17093 : Row 17093 ((2539094157229 : ℝ) / 1000000000000) ((634773539799 : ℝ) / 250000000000) ((11384502347 : ℝ) / 5000000000) ((4553800979 : ℝ) / 2000000000) ((97464243009 : ℝ) / 10000000000) ((9746424303 : ℝ) / 1000000000) := by row
lemma row_17099 : Row 17099 ((2539152660709 : ℝ) / 1000000000000) ((2539152662677 : ℝ) / 1000000000000) ((11384682389 : ℝ) / 5000000000) ((22769364979 : ℝ) / 10000000000) ((48733876301 : ℝ) / 5000000000) ((97467752623 : ℝ) / 10000000000) := by row
lemma row_17107 : Row 17107 ((2539211143661 : ℝ) / 1000000000000) ((253921114563 : ℝ) / 100000000000) ((22769844673 : ℝ) / 10000000000) ((11384922437 : ℝ) / 5000000000) ((1523006721 : ℝ) / 156250000) ((19494486033 : ℝ) / 2000000000) := by row
lemma row_17117 : Row 17117 ((2539269599263 : ℝ) / 1000000000000) ((2539269601233 : ℝ) / 1000000000000) ((11385222097 : ℝ) / 5000000000) ((4554088879 : ℝ) / 2000000000) ((24369568499 : ℝ) / 2500000000) ((97478274017 : ℝ) / 10000000000) := by row
lemma row_17123 : Row 17123 ((507865604143 : ℝ) / 200000000000) ((1269664011343 : ℝ) / 500000000000) ((11385401861 : ℝ) / 5000000000) ((22770803923 : ℝ) / 10000000000) ((97481778669 : ℝ) / 10000000000) ((9748177869 : ℝ) / 1000000000) := by row
lemma row_17137 : Row 17137 ((39677912839 : ℝ) / 15625000000) ((634846605917 : ℝ) / 250000000000) ((22771642079 : ℝ) / 10000000000) ((569291057 : ℝ) / 250000000) ((48744975733 : ℝ) / 5000000000) ((97489951487 : ℝ) / 10000000000) := by row
lemma row_17159 : Row 17159 ((1269722387483 : ℝ) / 500000000000) ((2539444776939 : ℝ) / 1000000000000) ((5693239493 : ℝ) / 2500000000) ((22772958173 : ℝ) / 10000000000) ((12187847619 : ℝ) / 1250000000) ((97502780973 : ℝ) / 10000000000) := by row
lemma row_17167 : Row 17167 ((126975152671 : ℝ) / 50000000000) ((1269751527697 : ℝ) / 500000000000) ((11386718009 : ℝ) / 5000000000) ((22773436219 : ℝ) / 10000000000) ((48753721071 : ℝ) / 5000000000) ((97507442163 : ℝ) / 10000000000) := by row
lemma row_17183 : Row 17183 ((634890326179 : ℝ) / 250000000000) ((2539561306691 : ℝ) / 1000000000000) ((22774391373 : ℝ) / 10000000000) ((11387195787 : ℝ) / 5000000000) ((97516758009 : ℝ) / 10000000000) ((9751675803 : ℝ) / 1000000000) := by row
lemma row_17189 : Row 17189 ((2539619501771 : ℝ) / 1000000000000) ((2539619503747 : ℝ) / 1000000000000) ((11387374689 : ℝ) / 5000000000) ((22774749579 : ℝ) / 10000000000) ((97520249223 : ℝ) / 10000000000) ((24380062311 : ℝ) / 2500000000) := by row
lemma row_17191 : Row 17191 ((2539677678511 : ℝ) / 1000000000000) ((317459710061 : ℝ) / 125000000000) ((22774868683 : ℝ) / 10000000000) ((5693717221 : ℝ) / 2500000000) ((9752141269 : ℝ) / 1000000000) ((97521412711 : ℝ) / 10000000000) := by row
lemma row_17203 : Row 17203 ((2539735848483 : ℝ) / 1000000000000) ((2539735850461 : ℝ) / 1000000000000) ((5693896047 : ℝ) / 2500000000) ((22775584389 : ℝ) / 10000000000) ((97528390651 : ℝ) / 10000000000) ((6095524417 : ℝ) / 625000000) := by row
lemma row_17207 : Row 17207 ((2539793977879 : ℝ) / 1000000000000) ((1269896989929 : ℝ) / 500000000000) ((2846977821 : ℝ) / 1250000000) ((22775822769 : ℝ) / 10000000000) ((97530715557 : ℝ) / 10000000000) ((48765357789 : ℝ) / 5000000000) := by row
lemma row_17209 : Row 17209 ((1269926046881 : ℝ) / 500000000000) ((1269926047871 : ℝ) / 500000000000) ((4555188347 : ℝ) / 2000000000) ((1423496371 : ℝ) / 625000000) ((97531877807 : ℝ) / 10000000000) ((24382969457 : ℝ) / 2500000000) := by row
lemma row_17231 : Row 17231 ((253991020289 : ℝ) / 100000000000) ((2539910204871 : ℝ) / 1000000000000) ((5694312891 : ℝ) / 2500000000) ((4555450353 : ℝ) / 2000000000) ((97544653651 : ℝ) / 10000000000) ((12193081709 : ℝ) / 1250000000) := by row
lemma row_17239 : Row 17239 ((2539968237827 : ℝ) / 1000000000000) ((2539968239809 : ℝ) / 1000000000000) ((1423607963 : ℝ) / 625000000) ((22777727609 : ℝ) / 10000000000) ((12193661921 : ℝ) / 1250000000) ((97549295389 : ℝ) / 10000000000) := by row
lemma row_17257 : Row 17257 ((317503280729 : ℝ) / 125000000000) ((508005249563 : ℝ) / 200000000000) ((1423674823 : ℝ) / 625000000) ((22778797369 : ℝ) / 10000000000) ((48779865681 : ℝ) / 5000000000) ((97559731383 : ℝ) / 10000000000) := by row
lemma row_17291 : Row 17291 ((2540084193331 : ℝ) / 1000000000000) ((508016839063 : ℝ) / 200000000000) ((11390407237 : ℝ) / 5000000000) ((911232587 : ℝ) / 400000000) ((97579414129 : ℝ) / 10000000000) ((1951588283 : ℝ) / 200000000) := by row
lemma row_17293 : Row 17293 ((1270071013443 : ℝ) / 500000000000) ((2540142028871 : ℝ) / 1000000000000) ((22780933003 : ℝ) / 10000000000) ((5695233301 : ℝ) / 2500000000) ((97580570733 : ℝ) / 10000000000) ((48790285377 : ℝ) / 5000000000) := by row
lemma row_17299 : Row 17299 ((317524981719 : ℝ) / 125000000000) ((1270099927869 : ℝ) / 500000000000) ((22781288499 : ℝ) / 10000000000) ((227812887 : ℝ) / 100000000) ((97584039743 : ℝ) / 10000000000) ((24396009941 : ℝ) / 2500000000) := by row
lemma row_17317 : Row 17317 ((2540257660561 : ℝ) / 1000000000000) ((635064415637 : ℝ) / 250000000000) ((22782354171 : ℝ) / 10000000000) ((5695588593 : ℝ) / 2500000000) ((97594439559 : ℝ) / 10000000000) ((4879721979 : ℝ) / 500000000) := by row
lemma row_17321 : Row 17321 ((2540315407283 : ℝ) / 1000000000000) ((2540315409271 : ℝ) / 1000000000000) ((11391295411 : ℝ) / 5000000000) ((22782591023 : ℝ) / 10000000000) ((97596749161 : ℝ) / 10000000000) ((48798374591 : ℝ) / 5000000000) := by row
lemma row_17327 : Row 17327 ((254037314067 : ℝ) / 100000000000) ((2540373142659 : ℝ) / 1000000000000) ((5695736421 : ℝ) / 2500000000) ((4556589177 : ℝ) / 2000000000) ((19520042513 : ℝ) / 2000000000) ((48800106293 : ℝ) / 5000000000) := by row
lemma row_17333 : Row 17333 ((508086170813 : ℝ) / 200000000000) ((508086171211 : ℝ) / 200000000000) ((22783300411 : ℝ) / 10000000000) ((5695825153 : ℝ) / 2500000000) ((97603674769 : ℝ) / 10000000000) ((9760367479 : ℝ) / 1000000000) := by row
lemma row_17341 : Row 17341 ((1270244273741 : ℝ) / 500000000000) ((2540488549473 : ℝ) / 1000000000000) ((2278377317 : ℝ) / 1000000000) ((22783773371 : ℝ) / 10000000000) ((97608289177 : ℝ) / 10000000000) ((48804144599 : ℝ) / 5000000000) := by row
lemma row_17351 : Row 17351 ((2540546214283 : ℝ) / 1000000000000) ((101621848651 : ℝ) / 40000000000) ((1139218189 : ℝ) / 500000000) ((22784363981 : ℝ) / 10000000000) ((24403513549 : ℝ) / 2500000000) ((97614054217 : ℝ) / 10000000000) := by row
lemma row_17359 : Row 17359 ((317575480981 : ℝ) / 125000000000) ((2540603849841 : ℝ) / 1000000000000) ((11392417999 : ℝ) / 5000000000) ((22784836199 : ℝ) / 10000000000) ((48809331909 : ℝ) / 5000000000) ((97618663839 : ℝ) / 10000000000) := by row
lemma row_17377 : Row 17377 ((2540661454853 : ℝ) / 1000000000000) ((2540661456847 : ℝ) / 1000000000000) ((22785897613 : ℝ) / 10000000000) ((11392948907 : ℝ) / 5000000000) ((97629027707 : ℝ) / 10000000000) ((6101814233 : ℝ) / 625000000) := by row
lemma row_17383 : Row 17383 ((508143800437 : ℝ) / 200000000000) ((127035950209 : ℝ) / 50000000000) ((4557250243 : ℝ) / 2000000000) ((2848281427 : ℝ) / 1250000000) ((97632479951 : ℝ) / 10000000000) ((24408119993 : ℝ) / 2500000000) := by row
lemma row_17387 : Row 17387 ((1270388264827 : ℝ) / 500000000000) ((50815530633 : ℝ) / 20000000000) ((36458379 : ℝ) / 16000000) ((5696621769 : ℝ) / 2500000000) ((19526956157 : ℝ) / 2000000000) ((48817390403 : ℝ) / 5000000000) := by row
lemma row_17389 : Row 17389 ((158802127743 : ℝ) / 62500000000) ((508166809177 : ℝ) / 200000000000) ((22786604683 : ℝ) / 10000000000) ((5696651221 : ℝ) / 2500000000) ((97635931003 : ℝ) / 10000000000) ((6102245689 : ℝ) / 625000000) := by row
lemma row_17393 : Row 17393 ((2540891551507 : ℝ) / 1000000000000) ((508178310701 : ℝ) / 200000000000) ((22786840253 : ℝ) / 10000000000) ((11393420227 : ℝ) / 5000000000) ((24409557761 : ℝ) / 2500000000) ((19527646213 : ℝ) / 2000000000) := by row
lemma row_17401 : Row 17401 ((2540949045901 : ℝ) / 1000000000000) ((25409490479 : ℝ) / 10000000000) ((4557462243 : ℝ) / 2000000000) ((2848413927 : ℝ) / 1250000000) ((48821414769 : ℝ) / 5000000000) ((97642829559 : ℝ) / 10000000000) := by row
lemma row_17417 : Row 17417 ((1270503256931 : ℝ) / 500000000000) ((1270503257931 : ℝ) / 500000000000) ((11394126211 : ℝ) / 5000000000) ((22788252623 : ℝ) / 10000000000) ((97652020187 : ℝ) / 10000000000) ((6103251263 : ℝ) / 625000000) := by row
lemma row_17419 : Row 17419 ((2541063929031 : ℝ) / 1000000000000) ((317632991379 : ℝ) / 125000000000) ((11394185003 : ℝ) / 5000000000) ((22788370207 : ℝ) / 10000000000) ((12206646053 : ℝ) / 1250000000) ((19530633689 : ℝ) / 2000000000) := by row
lemma row_17431 : Row 17431 ((2541121337607 : ℝ) / 1000000000000) ((2541121339609 : ℝ) / 1000000000000) ((22789075197 : ℝ) / 10000000000) ((11394537699 : ℝ) / 5000000000) ((48830027541 : ℝ) / 5000000000) ((97660055103 : ℝ) / 10000000000) := by row
lemma row_17443 : Row 17443 ((1270589353331 : ℝ) / 500000000000) ((508235741733 : ℝ) / 200000000000) ((22789779853 : ℝ) / 10000000000) ((11394890027 : ℝ) / 5000000000) ((97666937 : ℝ) / 10000000) ((97666937021 : ℝ) / 10000000000) := by row
lemma row_17449 : Row 17449 ((2541236036249 : ℝ) / 1000000000000) ((2541236038253 : ℝ) / 1000000000000) ((22790131981 : ℝ) / 10000000000) ((11395066091 : ℝ) / 5000000000) ((97670376183 : ℝ) / 10000000000) ((24417594051 : ℝ) / 2500000000) := by row
lemma row_17467 : Row 17467 ((2541293346123 : ℝ) / 1000000000000) ((79415417129 : ℝ) / 31250000000) ((5697796891 : ℝ) / 2500000000) ((4558237553 : ℝ) / 2000000000) ((24420171661 : ℝ) / 2500000000) ((19536137333 : ℝ) / 2000000000) := by row
lemma row_17471 : Row 17471 ((1270675298469 : ℝ) / 500000000000) ((79417206217 : ℝ) / 31250000000) ((911656879 : ℝ) / 400000000) ((712231943 : ℝ) / 312500000) ((48841488207 : ℝ) / 5000000000) ((19536595287 : ℝ) / 2000000000) := by row
lemma row_17477 : Row 17477 ((1270703917323 : ℝ) / 500000000000) ((2541407836653 : ℝ) / 1000000000000) ((569794337 : ℝ) / 250000000) ((22791773681 : ℝ) / 10000000000) ((97686410087 : ℝ) / 10000000000) ((24421602527 : ℝ) / 2500000000) := by row
lemma row_17483 : Row 17483 ((79420782897 : ℝ) / 31250000000) ((317683131839 : ℝ) / 125000000000) ((22792124853 : ℝ) / 10000000000) ((11396062527 : ℝ) / 5000000000) ((97689842581 : ℝ) / 10000000000) ((48844921301 : ℝ) / 5000000000) := by row
lemma row_17489 : Row 17489 ((20332178009 : ℝ) / 8000000000) ((1270761126567 : ℝ) / 500000000000) ((22792476093 : ℝ) / 10000000000) ((11396238147 : ℝ) / 5000000000) ((48846636949 : ℝ) / 5000000000) ((97693273919 : ℝ) / 10000000000) := by row
lemma row_17491 : Row 17491 ((2541579429923 : ℝ) / 1000000000000) ((2541579431933 : ℝ) / 1000000000000) ((22792593143 : ℝ) / 10000000000) ((356134271 : ℝ) / 156250000) ((97694417409 : ℝ) / 10000000000) ((9769441743 : ℝ) / 1000000000) := by row
lemma row_17497 : Row 17497 ((2541636602183 : ℝ) / 1000000000000) ((1270818302097 : ℝ) / 500000000000) ((11396472103 : ℝ) / 5000000000) ((22792944407 : ℝ) / 10000000000) ((24424461789 : ℝ) / 2500000000) ((97697847177 : ℝ) / 10000000000) := by row
lemma row_17509 : Row 17509 ((2541693754837 : ℝ) / 1000000000000) ((2541693756849 : ℝ) / 1000000000000) ((11396822967 : ℝ) / 5000000000) ((4558729227 : ℝ) / 2000000000) ((24426175781 : ℝ) / 2500000000) ((19540940629 : ℝ) / 2000000000) := by row
lemma row_17519 : Row 17519 ((2541750868321 : ℝ) / 1000000000000) ((1270875435167 : ℝ) / 500000000000) ((11397115151 : ℝ) / 5000000000) ((22794230503 : ℝ) / 10000000000) ((48855206421 : ℝ) / 5000000000) ((97710412863 : ℝ) / 10000000000) := by row
lemma row_17539 : Row 17539 ((635451987301 : ℝ) / 250000000000) ((1270903975609 : ℝ) / 500000000000) ((1424712371 : ℝ) / 625000000) ((22795398137 : ℝ) / 10000000000) ((97721822507 : ℝ) / 10000000000) ((1526903477 : ℝ) / 156250000) := by row
lemma row_17551 : Row 17551 ((2541864964997 : ℝ) / 1000000000000) ((635466241753 : ℝ) / 250000000000) ((5699024453 : ℝ) / 2500000000) ((22796098013 : ℝ) / 10000000000) ((97728662063 : ℝ) / 10000000000) ((24432165521 : ℝ) / 2500000000) := by row
lemma row_17569 : Row 17569 ((2541921941807 : ℝ) / 1000000000000) ((2541921943823 : ℝ) / 1000000000000) ((22797146637 : ℝ) / 10000000000) ((11398573419 : ℝ) / 5000000000) ((97738912633 : ℝ) / 10000000000) ((48869456327 : ℝ) / 5000000000) := by row
lemma row_17573 : Row 17573 ((1270989430121 : ℝ) / 500000000000) ((2541978862259 : ℝ) / 1000000000000) ((22797379549 : ℝ) / 10000000000) ((91189519 : ℝ) / 40000000) ((97741189111 : ℝ) / 10000000000) ((24435297283 : ℝ) / 2500000000) := by row
lemma row_17579 : Row 17579 ((2542035765721 : ℝ) / 1000000000000) ((2542035767739 : ℝ) / 1000000000000) ((22797728807 : ℝ) / 10000000000) ((1424858063 : ℝ) / 625000000) ((97744602857 : ℝ) / 10000000000) ((48872301439 : ℝ) / 5000000000) := by row
lemma row_17581 : Row 17581 ((1271046325889 : ℝ) / 500000000000) ((2542092653797 : ℝ) / 1000000000000) ((22797845197 : ℝ) / 10000000000) ((11398922699 : ℝ) / 5000000000) ((48872870257 : ℝ) / 5000000000) ((19549148107 : ℝ) / 2000000000) := by row
lemma row_17597 : Row 17597 ((2542149531363 : ℝ) / 1000000000000) ((2542149533383 : ℝ) / 1000000000000) ((1424923487 : ℝ) / 625000000) ((22798775993 : ℝ) / 10000000000) ((97754837109 : ℝ) / 10000000000) ((9775483713 : ℝ) / 1000000000) := by row
lemma row_17599 : Row 17599 ((2542206359231 : ℝ) / 1000000000000) ((635551590313 : ℝ) / 250000000000) ((22798892051 : ℝ) / 10000000000) ((5699723063 : ℝ) / 2500000000) ((48877986801 : ℝ) / 5000000000) ((97755973623 : ℝ) / 10000000000) := by row
lemma row_17609 : Row 17609 ((2542263180641 : ℝ) / 1000000000000) ((2542263182663 : ℝ) / 1000000000000) ((11399736563 : ℝ) / 5000000000) ((22799473327 : ℝ) / 10000000000) ((97761654129 : ℝ) / 10000000000) ((1955233083 : ℝ) / 200000000) := by row
lemma row_17623 : Row 17623 ((1271159984891 : ℝ) / 500000000000) ((508463994361 : ℝ) / 200000000000) ((11400143011 : ℝ) / 5000000000) ((22800286223 : ℝ) / 10000000000) ((1955392029 : ℝ) / 200000000) ((97769601471 : ℝ) / 10000000000) := by row
lemma row_17627 : Row 17627 ((2542376713809 : ℝ) / 1000000000000) ((2542376715833 : ℝ) / 1000000000000) ((22800518147 : ℝ) / 10000000000) ((5700129587 : ℝ) / 2500000000) ((48885935477 : ℝ) / 5000000000) ((3910874839 : ℝ) / 400000000) := by row
lemma row_17657 : Row 17657 ((15890209031 : ℝ) / 6250000000) ((508486689397 : ℝ) / 200000000000) ((5700564309 : ℝ) / 2500000000) ((22802257437 : ℝ) / 10000000000) ((97788875833 : ℝ) / 10000000000) ((48894437927 : ℝ) / 5000000000) := by row
lemma row_17659 : Row 17659 ((1271245039861 : ℝ) / 500000000000) ((635622520437 : ℝ) / 250000000000) ((22802373059 : ℝ) / 10000000000) ((1140118663 : ℝ) / 500000000) ((6111875529 : ℝ) / 625000000) ((19558001697 : ℝ) / 2000000000) := by row
lemma row_17669 : Row 17669 ((254254670807 : ℝ) / 100000000000) ((2542546710097 : ℝ) / 1000000000000) ((570073799 : ℝ) / 250000000) ((22802952161 : ℝ) / 10000000000) ((1528057339 : ℝ) / 156250000) ((97795669717 : ℝ) / 10000000000) := by row
lemma row_17681 : Row 17681 ((158912706523 : ℝ) / 62500000000) ((635650826599 : ℝ) / 250000000000) ((5700911541 : ℝ) / 2500000000) ((4560729273 : ℝ) / 2000000000) ((48901229473 : ℝ) / 5000000000) ((97802458967 : ℝ) / 10000000000) := by row
lemma row_17683 : Row 17683 ((1271329931127 : ℝ) / 500000000000) ((2542659864283 : ℝ) / 1000000000000) ((11401880907 : ℝ) / 5000000000) ((4560752403 : ℝ) / 2000000000) ((2445089751 : ℝ) / 250000000) ((97803590061 : ℝ) / 10000000000) := by row
lemma row_17707 : Row 17707 ((158919775859 : ℝ) / 62500000000) ((1271358207887 : ℝ) / 500000000000) ((22805148493 : ℝ) / 10000000000) ((11402574347 : ℝ) / 5000000000) ((24454288299 : ℝ) / 2500000000) ((97817153217 : ℝ) / 10000000000) := by row
lemma row_17713 : Row 17713 ((317846611073 : ℝ) / 125000000000) ((508554578123 : ℝ) / 200000000000) ((22805494839 : ℝ) / 10000000000) ((17816793 : ℝ) / 7812500) ((12227567639 : ℝ) / 1250000000) ((97820541133 : ℝ) / 10000000000) := by row
lemma row_17729 : Row 17729 ((1271414672147 : ℝ) / 500000000000) ((1271414673163 : ℝ) / 500000000000) ((5701604449 : ℝ) / 2500000000) ((22806417997 : ℝ) / 10000000000) ((24457392487 : ℝ) / 2500000000) ((97829569969 : ℝ) / 10000000000) := by row
lemma row_17737 : Row 17737 ((1271442874527 : ℝ) / 500000000000) ((2542885751087 : ℝ) / 1000000000000) ((22806878931 : ℝ) / 10000000000) ((5701719783 : ℝ) / 2500000000) ((3057315041 : ℝ) / 312500000) ((97834081333 : ℝ) / 10000000000) := by row
lemma row_17747 : Row 17747 ((1271471064187 : ℝ) / 500000000000) ((317867766301 : ℝ) / 125000000000) ((22807455027 : ℝ) / 10000000000) ((5701863807 : ℝ) / 2500000000) ((19567943531 : ℝ) / 2000000000) ((24459929419 : ℝ) / 2500000000) := by row
lemma row_17749 : Row 17749 ((101719939037 : ℝ) / 40000000000) ((63574961949 : ℝ) / 25000000000) ((22807570203 : ℝ) / 10000000000) ((5701892601 : ℝ) / 2500000000) ((48920422271 : ℝ) / 5000000000) ((97840844563 : ℝ) / 10000000000) := by row
lemma row_17761 : Row 17761 ((2543054817127 : ℝ) / 1000000000000) ((2543054819163 : ℝ) / 1000000000000) ((142551631 : ℝ) / 62500000) ((22808261161 : ℝ) / 10000000000) ((48923801601 : ℝ) / 5000000000) ((97847603223 : ℝ) / 10000000000) := by row
lemma row_17783 : Row 17783 ((2543111120263 : ℝ) / 1000000000000) ((25431111223 : ℝ) / 10000000000) ((22809526013 : ℝ) / 10000000000) ((11404763107 : ℝ) / 5000000000) ((97859982227 : ℝ) / 10000000000) ((12232497781 : ℝ) / 1250000000) := by row
lemma row_17789 : Row 17789 ((158947959609 : ℝ) / 62500000000) ((1271583677891 : ℝ) / 500000000000) ((2851233841 : ℝ) / 1250000000) ((22809870929 : ℝ) / 10000000000) ((97863355667 : ℝ) / 10000000000) ((12232919461 : ℝ) / 1250000000) := by row
lemma row_17791 : Row 17791 ((1271611784129 : ℝ) / 500000000000) ((2543223570297 : ℝ) / 1000000000000) ((4561997121 : ℝ) / 2000000000) ((11404992903 : ℝ) / 5000000000) ((48932239947 : ℝ) / 5000000000) ((19572895983 : ℝ) / 2000000000) := by row
lemma row_17807 : Row 17807 ((2543279776453 : ℝ) / 1000000000000) ((2543279778493 : ℝ) / 1000000000000) ((4562180821 : ℝ) / 2000000000) ((11405452153 : ℝ) / 5000000000) ((24468367291 : ℝ) / 2500000000) ((19574693837 : ℝ) / 2000000000) := by row
lemma row_17827 : Row 17827 ((2543335934143 : ℝ) / 1000000000000) ((317916992023 : ℝ) / 125000000000) ((2851506369 : ℝ) / 1250000000) ((22812051153 : ℝ) / 10000000000) ((97884694399 : ℝ) / 10000000000) ((4894234721 : ℝ) / 500000000) := by row
lemma row_17837 : Row 17837 ((254339202883 : ℝ) / 100000000000) ((317924003859 : ℝ) / 125000000000) ((5703155961 : ℝ) / 2500000000) ((4562524809 : ℝ) / 2000000000) ((19578060459 : ℝ) / 2000000000) ((24472575579 : ℝ) / 2500000000) := by row
lemma row_17839 : Row 17839 ((2543448092069 : ℝ) / 1000000000000) ((79482752941 : ℝ) / 31250000000) ((1140636919 : ℝ) / 500000000) ((22812738581 : ℝ) / 10000000000) ((97891423497 : ℝ) / 10000000000) ((48945711759 : ℝ) / 5000000000) := by row
lemma row_17851 : Row 17851 ((1271752074511 : ℝ) / 500000000000) ((1271752075533 : ℝ) / 500000000000) ((22813425299 : ℝ) / 10000000000) ((45626851 : ℝ) / 20000000) ((9789814807 : ℝ) / 1000000000) ((97898148091 : ℝ) / 10000000000) := by row
lemma row_17863 : Row 17863 ((635890042073 : ℝ) / 250000000000) ((2543560170337 : ℝ) / 1000000000000) ((5703527927 : ℝ) / 2500000000) ((22814111909 : ℝ) / 10000000000) ((24476217031 : ℝ) / 2500000000) ((19580973629 : ℝ) / 2000000000) := by row
lemma row_17881 : Row 17881 ((254361614993 : ℝ) / 100000000000) ((317952018997 : ℝ) / 125000000000) ((22815140371 : ℝ) / 10000000000) ((5703785143 : ℝ) / 2500000000) ((19582987949 : ℝ) / 2000000000) ((48957469883 : ℝ) / 5000000000) := by row
lemma row_17891 : Row 17891 ((2543672075213 : ℝ) / 1000000000000) ((127183603863 : ℝ) / 50000000000) ((5703927839 : ℝ) / 2500000000) ((22815711557 : ℝ) / 10000000000) ((9792053071 : ℝ) / 1000000000) ((97920530731 : ℝ) / 10000000000) := by row
lemma row_17903 : Row 17903 ((2543727969237 : ℝ) / 1000000000000) ((508745594257 : ℝ) / 200000000000) ((5704099019 : ℝ) / 2500000000) ((22816396277 : ℝ) / 10000000000) ((19585447149 : ℝ) / 2000000000) ((48963617883 : ℝ) / 5000000000) := by row
lemma row_17909 : Row 17909 ((2543783825797 : ℝ) / 1000000000000) ((1271891913923 : ℝ) / 500000000000) ((4563347649 : ℝ) / 2000000000) ((11408369223 : ℝ) / 5000000000) ((97930586577 : ℝ) / 10000000000) ((48965293299 : ℝ) / 5000000000) := by row
lemma row_17911 : Row 17911 ((2543839663643 : ℝ) / 1000000000000) ((2543839665693 : ℝ) / 1000000000000) ((11408426137 : ℝ) / 5000000000) ((912674099 : ℝ) / 400000000) ((12241462909 : ℝ) / 1250000000) ((97931703293 : ℝ) / 10000000000) := by row
lemma row_17921 : Row 17921 ((1271947747627 : ℝ) / 500000000000) ((508779099461 : ℝ) / 200000000000) ((11408711103 : ℝ) / 5000000000) ((22817422407 : ℝ) / 10000000000) ((783498279 : ℝ) / 80000000) ((3060540153 : ℝ) / 312500000) := by row
lemma row_17923 : Row 17923 ((2543951295711 : ℝ) / 1000000000000) ((2543951297763 : ℝ) / 1000000000000) ((22817536151 : ℝ) / 10000000000) ((713048011 : ℝ) / 312500000) ((48969200411 : ℝ) / 5000000000) ((97938400843 : ℝ) / 10000000000) := by row
lemma row_17929 : Row 17929 ((2544007089941 : ℝ) / 1000000000000) ((1272003545997 : ℝ) / 500000000000) ((228178779 : ℝ) / 100000000) ((22817878101 : ℝ) / 10000000000) ((19588349583 : ℝ) / 2000000000) ((3060679623 : ℝ) / 312500000) := by row
lemma row_17939 : Row 17939 ((5088125731 : ℝ) / 2000000000) ((1272031433777 : ℝ) / 500000000000) ((11409223601 : ℝ) / 5000000000) ((22818447403 : ℝ) / 10000000000) ((24486830979 : ℝ) / 2500000000) ((97947323937 : ℝ) / 10000000000) := by row
lemma row_17957 : Row 17957 ((2544118609967 : ℝ) / 1000000000000) ((1272059306011 : ℝ) / 500000000000) ((2852433883 : ℝ) / 1250000000) ((4563894253 : ℝ) / 2000000000) ((9795735289 : ℝ) / 1000000000) ((97957352911 : ℝ) / 10000000000) := by row
lemma row_17959 : Row 17959 ((636043574639 : ℝ) / 250000000000) ((636043575153 : ℝ) / 250000000000) ((22819584757 : ℝ) / 10000000000) ((11409792479 : ℝ) / 5000000000) ((489792333 : ℝ) / 50000000) ((97958466621 : ℝ) / 10000000000) := by row
lemma row_17971 : Row 17971 ((2544229980943 : ℝ) / 1000000000000) ((2544229983 : ℝ) / 1000000000) ((1141013331 : ℝ) / 500000000) ((22820266821 : ℝ) / 10000000000) ((19593029251 : ℝ) / 2000000000) ((24491286569 : ℝ) / 2500000000) := by row
lemma row_17977 : Row 17977 ((2544285626149 : ℝ) / 1000000000000) ((2544285628207 : ℝ) / 1000000000000) ((5705151841 : ℝ) / 2500000000) ((4564121513 : ℝ) / 2000000000) ((9796848441 : ℝ) / 1000000000) ((97968484431 : ℝ) / 10000000000) := by row
lemma row_17981 : Row 17981 ((2544341252783 : ℝ) / 1000000000000) ((1272170627421 : ℝ) / 500000000000) ((2852604307 : ℝ) / 1250000000) ((22820834657 : ℝ) / 10000000000) ((24492677307 : ℝ) / 2500000000) ((97970709249 : ℝ) / 10000000000) := by row
lemma row_17987 : Row 17987 ((1272198433521 : ℝ) / 500000000000) ((1272198434551 : ℝ) / 500000000000) ((22821174991 : ℝ) / 10000000000) ((2852646899 : ℝ) / 1250000000) ((97974045527 : ℝ) / 10000000000) ((24493511387 : ℝ) / 2500000000) := by row
lemma row_17989 : Row 17989 ((10177809851 : ℝ) / 4000000000) ((2544452464811 : ℝ) / 1000000000000) ((912851539 : ℝ) / 400000000) ((5705322169 : ℝ) / 2500000000) ((97975157379 : ℝ) / 10000000000) ((489875787 : ℝ) / 50000000) := by row
lemma row_18013 : Row 18013 ((636127013069 : ℝ) / 250000000000) ((1272254027169 : ℝ) / 500000000000) ((5705662299 : ℝ) / 2500000000) ((22822649397 : ℝ) / 10000000000) ((48994244987 : ℝ) / 5000000000) ((19597697999 : ℝ) / 2000000000) := by row
lemma row_18041 : Row 18041 ((2544563567737 : ℝ) / 1000000000000) ((12722817849 : ℝ) / 5000000000) ((22824234181 : ℝ) / 10000000000) ((11412117191 : ℝ) / 5000000000) ((49002011117 : ℝ) / 5000000000) ((19600804451 : ℝ) / 2000000000) := by row
lemma row_18043 : Row 18043 ((636154749259 : ℝ) / 250000000000) ((25446189991 : ℝ) / 10000000000) ((2282434729 : ℝ) / 1000000000) ((22824347491 : ℝ) / 10000000000) ((98005130759 : ℝ) / 10000000000) ((4900256539 : ℝ) / 500000000) := by row
lemma row_18047 : Row 18047 ((2544674420191 : ℝ) / 1000000000000) ((159042151391 : ℝ) / 62500000000) ((5706143367 : ℝ) / 2500000000) ((22824573669 : ℝ) / 10000000000) ((98007347439 : ℝ) / 10000000000) ((4900367373 : ℝ) / 500000000) := by row
lemma row_18049 : Row 18049 ((1272364915531 : ℝ) / 500000000000) ((318091229141 : ℝ) / 125000000000) ((2853085817 : ℝ) / 1250000000) ((22824686737 : ℝ) / 10000000000) ((19601691119 : ℝ) / 2000000000) ((1531382119 : ℝ) / 156250000) := by row
lemma row_18059 : Row 18059 ((2544785235793 : ℝ) / 1000000000000) ((127239261893 : ℝ) / 50000000000) ((22825251669 : ℝ) / 10000000000) ((2282525187 : ℝ) / 1000000000) ((49006997267 : ℝ) / 5000000000) ((19602798911 : ℝ) / 2000000000) := by row
lemma row_18061 : Row 18061 ((636210152461 : ℝ) / 250000000000) ((318105076489 : ℝ) / 125000000000) ((11412682327 : ℝ) / 5000000000) ((4565072971 : ℝ) / 2000000000) ((49007550977 : ℝ) / 5000000000) ((3920604079 : ℝ) / 400000000) := by row
lemma row_18077 : Row 18077 ((2544895977763 : ℝ) / 1000000000000) ((318111997479 : ℝ) / 125000000000) ((570656701 : ℝ) / 250000000) ((22826268241 : ℝ) / 10000000000) ((98023956899 : ℝ) / 10000000000) ((2450598923 : ℝ) / 250000000) := by row
lemma row_18089 : Row 18089 ((636237824169 : ℝ) / 250000000000) ((1272475649373 : ℝ) / 500000000000) ((22826945001 : ℝ) / 10000000000) ((11413472601 : ℝ) / 5000000000) ((98030592967 : ℝ) / 10000000000) ((24507648247 : ℝ) / 2500000000) := by row
lemma row_18097 : Row 18097 ((2545006578891 : ℝ) / 1000000000000) ((1272503290481 : ℝ) / 500000000000) ((11413698017 : ℝ) / 5000000000) ((4565479247 : ℝ) / 2000000000) ((49017507283 : ℝ) / 5000000000) ((98035014587 : ℝ) / 10000000000) := by row
lemma row_18119 : Row 18119 ((636265459167 : ℝ) / 250000000000) ((127253091937 : ℝ) / 50000000000) ((11414317621 : ℝ) / 5000000000) ((22828635443 : ℝ) / 10000000000) ((49023581947 : ℝ) / 5000000000) ((19609432783 : ℝ) / 2000000000) := by row
lemma row_18121 : Row 18121 ((2545117027351 : ℝ) / 1000000000000) ((159069814339 : ℝ) / 62500000000) ((4565749563 : ℝ) / 2000000000) ((1426796751 : ℝ) / 625000000) ((98048267647 : ℝ) / 10000000000) ((24512066917 : ℝ) / 2500000000) := by row
lemma row_18127 : Row 18127 ((2545172211943 : ℝ) / 1000000000000) ((2545172214017 : ℝ) / 1000000000000) ((5707271363 : ℝ) / 2500000000) ((22829085653 : ℝ) / 10000000000) ((49025789087 : ℝ) / 5000000000) ((19610315639 : ℝ) / 2000000000) := by row
lemma row_18131 : Row 18131 ((2545227378269 : ℝ) / 1000000000000) ((318153422543 : ℝ) / 125000000000) ((913172419 : ℝ) / 400000000) ((5707327669 : ℝ) / 2500000000) ((12256723073 : ℝ) / 1250000000) ((19610756921 : ℝ) / 2000000000) := by row
lemma row_18133 : Row 18133 ((318160316553 : ℝ) / 125000000000) ((5090565069 : ℝ) / 2000000000) ((11414711483 : ℝ) / 5000000000) ((22829423167 : ℝ) / 10000000000) ((49027443803 : ℝ) / 5000000000) ((98054887627 : ℝ) / 10000000000) := by row
lemma row_18143 : Row 18143 ((159083605031 : ℝ) / 62500000000) ((2545337682573 : ℝ) / 1000000000000) ((4565997043 : ℝ) / 2000000000) ((2853748177 : ℝ) / 1250000000) ((98060400893 : ℝ) / 10000000000) ((49030200457 : ℝ) / 5000000000) := by row
lemma row_18149 : Row 18149 ((636348199543 : ℝ) / 250000000000) ((10181571201 : ℝ) / 4000000000) ((22830322401 : ℝ) / 10000000000) ((11415161301 : ℝ) / 5000000000) ((98063707407 : ℝ) / 10000000000) ((24515926857 : ℝ) / 2500000000) := by row
lemma row_18169 : Row 18169 ((1272723948813 : ℝ) / 500000000000) ((509089579941 : ℝ) / 200000000000) ((22831445467 : ℝ) / 10000000000) ((5707861417 : ℝ) / 2500000000) ((98074721231 : ℝ) / 10000000000) ((24518680313 : ℝ) / 2500000000) := by row
lemma row_18181 : Row 18181 ((636375734107 : ℝ) / 250000000000) ((636375734627 : ℝ) / 250000000000) ((11416059327 : ℝ) / 5000000000) ((4566423771 : ℝ) / 2000000000) ((98081323707 : ℝ) / 10000000000) ((6130082733 : ℝ) / 625000000) := by row
lemma row_18191 : Row 18191 ((2545557938903 : ℝ) / 1000000000000) ((318194742623 : ℝ) / 125000000000) ((5708169817 : ℝ) / 2500000000) ((22832679469 : ℝ) / 10000000000) ((49043411221 : ℝ) / 5000000000) ((98086822463 : ℝ) / 10000000000) := by row
lemma row_18199 : Row 18199 ((1272806455571 : ℝ) / 500000000000) ((318201614153 : ℝ) / 125000000000) ((4566625503 : ℝ) / 2000000000) ((5708281929 : ℝ) / 2500000000) ((19618243851 : ℝ) / 2000000000) ((24522804819 : ℝ) / 2500000000) := by row
lemma row_18211 : Row 18211 ((159104241201 : ℝ) / 62500000000) ((2545667861299 : ℝ) / 1000000000000) ((22833799479 : ℝ) / 10000000000) ((8919453 : ℝ) / 3906250) ((1961956217 : ℝ) / 200000000) ((98097810871 : ℝ) / 10000000000) := by row
lemma row_18217 : Row 18217 ((1272861385541 : ℝ) / 500000000000) ((1272861386583 : ℝ) / 500000000000) ((11417067639 : ℝ) / 5000000000) ((22834135479 : ℝ) / 10000000000) ((4905055251 : ℝ) / 500000000) ((98101105041 : ℝ) / 10000000000) := by row
lemma row_18223 : Row 18223 ((1272888832431 : ℝ) / 500000000000) ((2545777666947 : ℝ) / 1000000000000) ((4566894191 : ℝ) / 2000000000) ((5708617789 : ℝ) / 2500000000) ((12263049763 : ℝ) / 1250000000) ((156967037 : ℝ) / 16000000) := by row
lemma row_18229 : Row 18229 ((318229067571 : ℝ) / 125000000000) ((1272916271327 : ℝ) / 500000000000) ((2283480651 : ℝ) / 1000000000) ((22834806711 : ℝ) / 10000000000) ((19621538021 : ℝ) / 2000000000) ((49053845063 : ℝ) / 5000000000) := by row
lemma row_18233 : Row 18233 ((636471849553 : ℝ) / 250000000000) ((2545887400299 : ℝ) / 1000000000000) ((11417515073 : ℝ) / 5000000000) ((22835030347 : ℝ) / 10000000000) ((9810988417 : ℝ) / 1000000000) ((98109884191 : ℝ) / 10000000000) := by row
lemma row_18251 : Row 18251 ((2545942243821 : ℝ) / 1000000000000) ((2545942245909 : ℝ) / 1000000000000) ((22836035839 : ℝ) / 10000000000) ((570900901 : ℝ) / 250000000) ((9811975151 : ℝ) / 1000000000) ((98119751531 : ℝ) / 10000000000) := by row
lemma row_18253 : Row 18253 ((2545997035339 : ℝ) / 1000000000000) ((636499259357 : ℝ) / 250000000000) ((5709036879 : ℝ) / 2500000000) ((22836147717 : ℝ) / 10000000000) ((1226510591 : ℝ) / 125000000) ((98120847301 : ℝ) / 10000000000) := by row
lemma row_18257 : Row 18257 ((2546051820853 : ℝ) / 1000000000000) ((2546051822943 : ℝ) / 1000000000000) ((5709092707 : ℝ) / 2500000000) ((22836371029 : ℝ) / 10000000000) ((98123038461 : ℝ) / 10000000000) ((49061519241 : ℝ) / 5000000000) := by row
lemma row_18269 : Row 18269 ((636526648591 : ℝ) / 250000000000) ((509221319291 : ℝ) / 200000000000) ((570926011 : ℝ) / 250000000) ((22837040641 : ℝ) / 10000000000) ((98129609123 : ℝ) / 10000000000) ((12266201143 : ℝ) / 1250000000) := by row
lemma row_18287 : Row 18287 ((2546161331897 : ℝ) / 1000000000000) ((2546161333989 : ℝ) / 1000000000000) ((22838043951 : ℝ) / 10000000000) ((2854755519 : ℝ) / 1250000000) ((24534864257 : ℝ) / 2500000000) ((98139457049 : ℝ) / 10000000000) := by row
lemma row_18289 : Row 18289 ((39784625243 : ℝ) / 15625000000) ((509243203529 : ℝ) / 200000000000) ((4567631077 : ℝ) / 2000000000) ((11419077793 : ℝ) / 5000000000) ((49070275321 : ℝ) / 5000000000) ((98140550663 : ℝ) / 10000000000) := by row
lemma row_18301 : Row 18301 ((2546270693227 : ℝ) / 1000000000000) ((2546270695321 : ℝ) / 1000000000000) ((22838823707 : ℝ) / 10000000000) ((5709705977 : ℝ) / 2500000000) ((98147109811 : ℝ) / 10000000000) ((12268388729 : ℝ) / 1250000000) := by row
lemma row_18307 : Row 18307 ((2546325335049 : ℝ) / 1000000000000) ((318290667143 : ℝ) / 125000000000) ((22839157687 : ℝ) / 10000000000) ((178430921 : ℝ) / 78125000) ((98150387783 : ℝ) / 10000000000) ((24537596951 : ℝ) / 2500000000) := by row
lemma row_18311 : Row 18311 ((2546379958963 : ℝ) / 1000000000000) ((2546379961059 : ℝ) / 1000000000000) ((22839380273 : ℝ) / 10000000000) ((11419690237 : ℝ) / 5000000000) ((98152572501 : ℝ) / 10000000000) ((49076286261 : ℝ) / 5000000000) := by row
lemma row_18313 : Row 18313 ((39788040171 : ℝ) / 15625000000) ((2546434573041 : ℝ) / 1000000000000) ((11419745773 : ℝ) / 5000000000) ((22839491747 : ℝ) / 10000000000) ((98153664681 : ℝ) / 10000000000) ((49076832351 : ℝ) / 5000000000) := by row
lemma row_18329 : Row 18329 ((2546489176961 : ℝ) / 1000000000000) ((2546489179059 : ℝ) / 1000000000000) ((22840381249 : ℝ) / 10000000000) ((456807629 : ℝ) / 200000000) ((98162397829 : ℝ) / 10000000000) ((1963247957 : ℝ) / 200000000) := by row
lemma row_18341 : Row 18341 ((2546543735311 : ℝ) / 1000000000000) ((254654373741 : ℝ) / 100000000000) ((4568209593 : ℝ) / 2000000000) ((11420524083 : ℝ) / 5000000000) ((98168942689 : ℝ) / 10000000000) ((9816894271 : ℝ) / 1000000000) := by row
lemma row_18353 : Row 18353 ((509319651593 : ℝ) / 200000000000) ((509319652013 : ℝ) / 200000000000) ((114208571 : ℝ) / 50000000) ((22841714401 : ℝ) / 10000000000) ((24543870817 : ℝ) / 2500000000) ((98175483289 : ℝ) / 10000000000) := by row
lemma row_18367 : Row 18367 ((2546652744969 : ℝ) / 1000000000000) ((254665274707 : ℝ) / 100000000000) ((5710622717 : ℝ) / 2500000000) ((22842491069 : ℝ) / 10000000000) ((98183108541 : ℝ) / 10000000000) ((49091554281 : ℝ) / 5000000000) := by row
lemma row_18371 : Row 18371 ((2546707190441 : ℝ) / 1000000000000) ((2546707192543 : ℝ) / 1000000000000) ((11421356327 : ℝ) / 5000000000) ((4568542571 : ℝ) / 2000000000) ((98185286123 : ℝ) / 10000000000) ((191768137 : ℝ) / 19531250) := by row
lemma row_18379 : Row 18379 ((2546761624059 : ℝ) / 1000000000000) ((1273380813081 : ℝ) / 500000000000) ((4568631213 : ℝ) / 2000000000) ((11421578133 : ℝ) / 5000000000) ((12273704983 : ℝ) / 1250000000) ((19637927977 : ℝ) / 2000000000) := by row
lemma row_18397 : Row 18397 ((2546816033983 : ℝ) / 1000000000000) ((2546816036087 : ℝ) / 1000000000000) ((22844152963 : ℝ) / 10000000000) ((5711038291 : ℝ) / 2500000000) ((49099714429 : ℝ) / 5000000000) ((98199428879 : ℝ) / 10000000000) := by row
lemma row_18401 : Row 18401 ((2546870390671 : ℝ) / 1000000000000) ((318358799097 : ℝ) / 125000000000) ((456887487 : ℝ) / 200000000) ((22844374551 : ℝ) / 10000000000) ((98201602889 : ℝ) / 10000000000) ((9820160291 : ℝ) / 1000000000) := by row
lemma row_18413 : Row 18413 ((2546924735543 : ℝ) / 1000000000000) ((2546924737649 : ℝ) / 1000000000000) ((22845038193 : ℝ) / 10000000000) ((11422519197 : ℝ) / 5000000000) ((24552030537 : ℝ) / 2500000000) ((98208122169 : ℝ) / 10000000000) := by row
lemma row_18427 : Row 18427 ((1273489522499 : ℝ) / 500000000000) ((509395809421 : ℝ) / 200000000000) ((11422906037 : ℝ) / 5000000000) ((913832491 : ℝ) / 400000000) ((98215722583 : ℝ) / 10000000000) ((24553930651 : ℝ) / 2500000000) := by row
lemma row_18433 : Row 18433 ((2547033313191 : ℝ) / 1000000000000) ((2547033315299 : ℝ) / 1000000000000) ((22846143539 : ℝ) / 10000000000) ((1142307187 : ℝ) / 500000000) ((3069343067 : ℝ) / 312500000) ((19643795633 : ℝ) / 2000000000) := by row
lemma row_18439 : Row 18439 ((2547087563719 : ℝ) / 1000000000000) ((636771891457 : ℝ) / 250000000000) ((4569294977 : ℝ) / 2000000000) ((11423237543 : ℝ) / 5000000000) ((98222232647 : ℝ) / 10000000000) ((24555558167 : ℝ) / 2500000000) := by row
lemma row_18443 : Row 18443 ((1273570898297 : ℝ) / 500000000000) ((159196362419 : ℝ) / 62500000000) ((5711673929 : ℝ) / 2500000000) ((22846695917 : ℝ) / 10000000000) ((49112200863 : ℝ) / 5000000000) ((98224401747 : ℝ) / 10000000000) := by row
lemma row_18451 : Row 18451 ((2547196017707 : ℝ) / 1000000000000) ((1273598009909 : ℝ) / 500000000000) ((22847137221 : ℝ) / 10000000000) ((11423568711 : ℝ) / 5000000000) ((3929149539 : ℝ) / 400000000) ((1534824039 : ℝ) / 156250000) := by row
lemma row_18457 : Row 18457 ((2547250215311 : ℝ) / 1000000000000) ((2547250217423 : ℝ) / 1000000000000) ((22847468211 : ℝ) / 10000000000) ((5711867103 : ℝ) / 2500000000) ((98231989803 : ℝ) / 10000000000) ((1534874841 : ℝ) / 156250000) := by row
lemma row_18461 : Row 18461 ((79603262353 : ℝ) / 31250000000) ((2547304397409 : ℝ) / 1000000000000) ((4569537761 : ℝ) / 2000000000) ((11423844503 : ℝ) / 5000000000) ((98234156767 : ℝ) / 10000000000) ((24558539197 : ℝ) / 2500000000) := by row
lemma row_18481 : Row 18481 ((1273679281771 : ℝ) / 500000000000) ((318419820707 : ℝ) / 125000000000) ((22848790987 : ℝ) / 10000000000) ((5712197797 : ℝ) / 2500000000) ((12280623069 : ℝ) / 1250000000) ((98244984573 : ℝ) / 10000000000) := by row
lemma row_18493 : Row 18493 ((159213292073 : ℝ) / 62500000000) ((2547412675283 : ℝ) / 1000000000000) ((4569890333 : ℝ) / 2000000000) ((11424725933 : ℝ) / 5000000000) ((245628689 : ℝ) / 25000000) ((98251475621 : ℝ) / 10000000000) := by row
lemma row_18503 : Row 18503 ((1273733373841 : ℝ) / 500000000000) ((1273733374899 : ℝ) / 500000000000) ((2285000187 : ℝ) / 1000000000) ((22850002071 : ℝ) / 10000000000) ((9825688159 : ℝ) / 1000000000) ((98256881611 : ℝ) / 10000000000) := by row
lemma row_18517 : Row 18517 ((2547520792971 : ℝ) / 1000000000000) ((159220049693 : ℝ) / 62500000000) ((11425385803 : ℝ) / 5000000000) ((22850771807 : ℝ) / 10000000000) ((9826444507 : ℝ) / 1000000000) ((98264445091 : ℝ) / 10000000000) := by row
lemma row_18521 : Row 18521 ((2547574797399 : ℝ) / 1000000000000) ((2547574799517 : ℝ) / 1000000000000) ((22850991413 : ℝ) / 10000000000) ((11425495807 : ℝ) / 5000000000) ((49133302507 : ℝ) / 5000000000) ((19653321007 : ℝ) / 2000000000) := by row
lemma row_18523 : Row 18523 ((2547628790163 : ℝ) / 1000000000000) ((1273814396141 : ℝ) / 500000000000) ((22851101297 : ℝ) / 10000000000) ((11425550749 : ℝ) / 5000000000) ((98267684811 : ℝ) / 10000000000) ((3070865151 : ℝ) / 312500000) := by row
lemma row_18539 : Row 18539 ((1273841388549 : ℝ) / 500000000000) ((1273841389609 : ℝ) / 500000000000) ((22851979897 : ℝ) / 10000000000) ((11425990049 : ℝ) / 5000000000) ((6142269937 : ℝ) / 625000000) ((98276319013 : ℝ) / 10000000000) := by row
lemma row_18541 : Row 18541 ((2547736717439 : ℝ) / 1000000000000) ((63693417989 : ℝ) / 25000000000) ((22852089663 : ℝ) / 10000000000) ((2856511233 : ℝ) / 1250000000) ((4913869887 : ℝ) / 500000000) ((98277397761 : ℝ) / 10000000000) := by row
lemma row_18553 : Row 18553 ((1273895325981 : ℝ) / 500000000000) ((636947663521 : ℝ) / 250000000000) ((22852747987 : ℝ) / 10000000000) ((5713187047 : ℝ) / 2500000000) ((9828386779 : ℝ) / 1000000000) ((98283867811 : ℝ) / 10000000000) := by row
lemma row_18583 : Row 18583 ((6369611379 : ℝ) / 2500000000) ((2547844553723 : ℝ) / 1000000000000) ((22854391747 : ℝ) / 10000000000) ((5713597987 : ℝ) / 2500000000) ((49150012311 : ℝ) / 5000000000) ((98300024643 : ℝ) / 10000000000) := by row
lemma row_18587 : Row 18587 ((39810911941 : ℝ) / 15625000000) ((636974591587 : ℝ) / 250000000000) ((11427305347 : ℝ) / 5000000000) ((4570922179 : ℝ) / 2000000000) ((767985757 : ℝ) / 78125000) ((98302176917 : ℝ) / 10000000000) := by row
lemma row_18593 : Row 18593 ((2547952165267 : ℝ) / 1000000000000) ((79623505231 : ℝ) / 31250000000) ((22854939017 : ℝ) / 10000000000) ((11427469609 : ℝ) / 5000000000) ((98305404437 : ℝ) / 10000000000) ((49152702229 : ℝ) / 5000000000) := by row
lemma row_18617 : Row 18617 ((2548005948949 : ℝ) / 1000000000000) ((101920238043 : ℝ) / 40000000000) ((2857031393 : ℝ) / 1250000000) ((4571250269 : ℝ) / 2000000000) ((98318304197 : ℝ) / 10000000000) ((49159152109 : ℝ) / 5000000000) := by row
lemma row_18637 : Row 18637 ((39813432239 : ℝ) / 15625000000) ((2548059665423 : ℝ) / 1000000000000) ((571433579 : ℝ) / 250000000) ((22857343361 : ℝ) / 10000000000) ((983290413 : ℝ) / 100000000) ((98329041321 : ℝ) / 10000000000) := by row
lemma row_18661 : Row 18661 ((63702833 : ℝ) / 25000000) ((159257082633 : ℝ) / 62500000000) ((5714662969 : ℝ) / 2500000000) ((22858652077 : ℝ) / 10000000000) ((157347057 : ℝ) / 16000000) ((49170955323 : ℝ) / 5000000000) := by row
lemma row_18671 : Row 18671 ((159260431731 : ℝ) / 62500000000) ((101926676393 : ℝ) / 40000000000) ((5714799157 : ℝ) / 2500000000) ((22859196829 : ℝ) / 10000000000) ((98347267959 : ℝ) / 10000000000) ((4917363399 : ℝ) / 500000000) := by row
lemma row_18679 : Row 18679 ((2548220466691 : ℝ) / 1000000000000) ((2548220468821 : ℝ) / 1000000000000) ((22859632197 : ℝ) / 10000000000) ((11429816199 : ℝ) / 5000000000) ((98351551761 : ℝ) / 10000000000) ((49175775891 : ℝ) / 5000000000) := by row
lemma row_18691 : Row 18691 ((2548274002747 : ℝ) / 1000000000000) ((1274137002439 : ℝ) / 500000000000) ((22860285167 : ℝ) / 10000000000) ((2857535671 : ℝ) / 1250000000) ((3934318961 : ℝ) / 400000000) ((49178987023 : ℝ) / 5000000000) := by row
lemma row_18701 : Row 18701 ((159270469027 : ℝ) / 62500000000) ((637081876641 : ℝ) / 250000000000) ((4572165791 : ℝ) / 2000000000) ((5715207289 : ℝ) / 2500000000) ((98363322763 : ℝ) / 10000000000) ((3073853837 : ℝ) / 312500000) := by row
lemma row_18713 : Row 18713 ((637095244377 : ℝ) / 250000000000) ((2548380979641 : ℝ) / 1000000000000) ((11430740539 : ℝ) / 5000000000) ((22861481279 : ℝ) / 10000000000) ((49184868737 : ℝ) / 5000000000) ((19673947499 : ℝ) / 2000000000) := by row
lemma row_18719 : Row 18719 ((2548434416293 : ℝ) / 1000000000000) ((2548434418427 : ℝ) / 1000000000000) ((22861806967 : ℝ) / 10000000000) ((357215737 : ℝ) / 156250000) ((12296617911 : ℝ) / 1250000000) ((98372943309 : ℝ) / 10000000000) := by row
lemma row_18731 : Row 18731 ((50969756759 : ℝ) / 20000000000) ((509697568017 : ℝ) / 200000000000) ((28578073 : ℝ) / 12500000) ((22862458601 : ℝ) / 10000000000) ((12297418979 : ℝ) / 1250000000) ((98379351853 : ℝ) / 10000000000) := by row
lemma row_18743 : Row 18743 ((1274270612691 : ℝ) / 500000000000) ((1274270613759 : ℝ) / 500000000000) ((22863109373 : ℝ) / 10000000000) ((11431554787 : ℝ) / 5000000000) ((98385756273 : ℝ) / 10000000000) ((49192878147 : ℝ) / 5000000000) := by row
lemma row_18749 : Row 18749 ((2548594578633 : ℝ) / 1000000000000) ((254859458077 : ℝ) / 100000000000) ((357241167 : ℝ) / 156250000) ((22863434889 : ℝ) / 10000000000) ((24597239239 : ℝ) / 2500000000) ((98388956977 : ℝ) / 10000000000) := by row
lemma row_18757 : Row 18757 ((254864791481 : ℝ) / 100000000000) ((637161979237 : ℝ) / 250000000000) ((11431934131 : ℝ) / 5000000000) ((22863868463 : ℝ) / 10000000000) ((4919661147 : ℝ) / 500000000) ((98393222961 : ℝ) / 10000000000) := by row
lemma row_18773 : Row 18773 ((2548701228239 : ℝ) / 1000000000000) ((1274350615189 : ℝ) / 500000000000) ((57161837 : ℝ) / 25000000) ((22864735001 : ℝ) / 10000000000) ((98401749453 : ℝ) / 10000000000) ((49200874737 : ℝ) / 5000000000) := by row
lemma row_18787 : Row 18787 ((254875449623 : ℝ) / 100000000000) ((254875449837 : ℝ) / 100000000000) ((22865492353 : ℝ) / 10000000000) ((11432746277 : ℝ) / 5000000000) ((3075287631 : ℝ) / 312500000) ((98409204213 : ℝ) / 10000000000) := by row
lemma row_18793 : Row 18793 ((1274403862263 : ℝ) / 500000000000) ((2548807726667 : ℝ) / 1000000000000) ((5716454207 : ℝ) / 2500000000) ((22865817029 : ℝ) / 10000000000) ((4920619869 : ℝ) / 500000000) ((98412397401 : ℝ) / 10000000000) := by row
lemma row_18797 : Row 18797 ((637215233957 : ℝ) / 250000000000) ((254886093797 : ℝ) / 100000000000) ((11433016541 : ℝ) / 5000000000) ((22866033283 : ℝ) / 10000000000) ((49207262803 : ℝ) / 5000000000) ((98414525627 : ℝ) / 10000000000) := by row
lemma row_18803 : Row 18803 ((1274457067903 : ℝ) / 500000000000) ((2548914137949 : ℝ) / 1000000000000) ((22866357367 : ℝ) / 10000000000) ((357286837 : ℝ) / 156250000) ((19683543419 : ℝ) / 2000000000) ((24604429279 : ℝ) / 2500000000) := by row
lemma row_18839 : Row 18839 ((318620914851 : ℝ) / 125000000000) ((318620915119 : ℝ) / 125000000000) ((1429268793 : ℝ) / 625000000) ((22868300889 : ℝ) / 10000000000) ((98436844671 : ℝ) / 10000000000) ((24609211173 : ℝ) / 2500000000) := by row
lemma row_18859 : Row 18859 ((2549020400181 : ℝ) / 1000000000000) ((1274510201163 : ℝ) / 500000000000) ((22869378543 : ℝ) / 10000000000) ((2858672343 : ℝ) / 1250000000) ((19689491063 : ℝ) / 2000000000) ((12305931917 : ℝ) / 1250000000) := by row
lemma row_18869 : Row 18869 ((2549073425261 : ℝ) / 1000000000000) ((2549073427407 : ℝ) / 1000000000000) ((22869916999 : ℝ) / 10000000000) ((57174793 : ℝ) / 25000000) ((98452756417 : ℝ) / 10000000000) ((49226378219 : ℝ) / 5000000000) := by row
lemma row_18899 : Row 18899 ((15932040139 : ℝ) / 6250000000) ((2549126424387 : ℝ) / 1000000000000) ((11435765241 : ℝ) / 5000000000) ((22871530683 : ℝ) / 10000000000) ((19693728577 : ℝ) / 2000000000) ((49234321453 : ℝ) / 5000000000) := by row
lemma row_18911 : Row 18911 ((637294833773 : ℝ) / 250000000000) ((63729483431 : ℝ) / 25000000000) ((11436087543 : ℝ) / 5000000000) ((22872175287 : ℝ) / 10000000000) ((98474990413 : ℝ) / 10000000000) ((49237495217 : ℝ) / 5000000000) := by row
lemma row_18913 : Row 18913 ((79663506699 : ℝ) / 31250000000) ((2549232216517 : ℝ) / 1000000000000) ((5718070619 : ℝ) / 2500000000) ((22872282677 : ℝ) / 10000000000) ((49238023971 : ℝ) / 5000000000) ((98476047963 : ℝ) / 10000000000) := by row
lemma row_18917 : Row 18917 ((637321272013 : ℝ) / 250000000000) ((1274642545101 : ℝ) / 500000000000) ((11436248609 : ℝ) / 5000000000) ((22872497419 : ℝ) / 10000000000) ((49239081333 : ℝ) / 5000000000) ((98478162687 : ℝ) / 10000000000) := by row
lemma row_18919 : Row 18919 ((637334487639 : ℝ) / 250000000000) ((2549337952707 : ℝ) / 1000000000000) ((22872604571 : ℝ) / 10000000000) ((5718151193 : ℝ) / 2500000000) ((4923960993 : ℝ) / 500000000) ((98479219881 : ℝ) / 10000000000) := by row
lemma row_18947 : Row 18947 ((159336925467 : ℝ) / 62500000000) ((318673851203 : ℝ) / 125000000000) ((5718526549 : ℝ) / 2500000000) ((22874106397 : ℝ) / 10000000000) ((12311751107 : ℝ) / 1250000000) ((98494008877 : ℝ) / 10000000000) := by row
lemma row_18959 : Row 18959 ((637360896569 : ℝ) / 250000000000) ((2549443588429 : ℝ) / 1000000000000) ((22874749001 : ℝ) / 10000000000) ((11437374601 : ℝ) / 5000000000) ((24625085077 : ℝ) / 2500000000) ((98500340329 : ℝ) / 10000000000) := by row
lemma row_18973 : Row 18973 ((2549496331673 : ℝ) / 1000000000000) ((2549496333827 : ℝ) / 1000000000000) ((183003987 : ℝ) / 80000000) ((1429718661 : ℝ) / 625000000) ((49253860969 : ℝ) / 5000000000) ((98507721959 : ℝ) / 10000000000) := by row
lemma row_18979 : Row 18979 ((50990980763 : ℝ) / 20000000000) ((509909808061 : ℝ) / 200000000000) ((5718954837 : ℝ) / 2500000000) ((22875819549 : ℝ) / 10000000000) ((98510883827 : ℝ) / 10000000000) ((12313860481 : ℝ) / 1250000000) := by row
lemma row_19001 : Row 19001 ((509920345593 : ℝ) / 200000000000) ((2549601730121 : ℝ) / 1000000000000) ((714906103 : ℝ) / 312500000) ((22876995497 : ℝ) / 10000000000) ((98522468873 : ℝ) / 10000000000) ((49261234447 : ℝ) / 5000000000) := by row
lemma row_19009 : Row 19009 ((1274827178387 : ℝ) / 500000000000) ((2549654358931 : ℝ) / 1000000000000) ((11438711271 : ℝ) / 5000000000) ((22877422743 : ℝ) / 10000000000) ((24631669573 : ℝ) / 2500000000) ((98526678313 : ℝ) / 10000000000) := by row
lemma row_19013 : Row 19013 ((1274853481717 : ℝ) / 500000000000) ((318713370699 : ℝ) / 125000000000) ((2287763609 : ℝ) / 1000000000) ((22877636291 : ℝ) / 10000000000) ((98528782337 : ℝ) / 10000000000) ((49264391179 : ℝ) / 5000000000) := by row
lemma row_19031 : Row 19031 ((1274879779513 : ℝ) / 500000000000) ((509951912237 : ℝ) / 200000000000) ((11439298223 : ℝ) / 5000000000) ((22878596647 : ℝ) / 10000000000) ((19707649013 : ℝ) / 2000000000) ((49269122543 : ℝ) / 5000000000) := by row
lemma row_19037 : Row 19037 ((318726513109 : ℝ) / 125000000000) ((318726513379 : ℝ) / 125000000000) ((22878916343 : ℝ) / 10000000000) ((357483071 : ℝ) / 156250000) ((98541397319 : ℝ) / 10000000000) ((4927069867 : ℝ) / 500000000) := by row
lemma row_19051 : Row 19051 ((2549864634157 : ℝ) / 1000000000000) ((1274932318159 : ℝ) / 500000000000) ((89373681 : ℝ) / 39062500) ((22879662537 : ℝ) / 10000000000) ((24637187179 : ℝ) / 2500000000) ((98548748737 : ℝ) / 10000000000) := by row
lemma row_19069 : Row 19069 ((2549917124839 : ℝ) / 1000000000000) ((2549917127001 : ℝ) / 1000000000000) ((2860077573 : ℝ) / 1250000000) ((4576124157 : ℝ) / 2000000000) ((49279096289 : ℝ) / 5000000000) ((98558192599 : ℝ) / 10000000000) := by row
lemma row_19073 : Row 19073 ((2549969565973 : ℝ) / 1000000000000) ((318746196017 : ℝ) / 125000000000) ((1430052087 : ℝ) / 625000000) ((22880833593 : ℝ) / 10000000000) ((98560290003 : ℝ) / 10000000000) ((12320036253 : ℝ) / 1250000000) := by row
lemma row_19079 : Row 19079 ((2550021996109 : ℝ) / 1000000000000) ((2550021998273 : ℝ) / 1000000000000) ((22881152513 : ℝ) / 10000000000) ((11440576357 : ℝ) / 5000000000) ((98563435317 : ℝ) / 10000000000) ((49281717669 : ℝ) / 5000000000) := by row
lemma row_19081 : Row 19081 ((2550074409757 : ℝ) / 1000000000000) ((1275037205961 : ℝ) / 500000000000) ((11440629431 : ℝ) / 5000000000) ((22881259063 : ℝ) / 10000000000) ((19712896707 : ℝ) / 2000000000) ((24641120889 : ℝ) / 2500000000) := by row
lemma row_19087 : Row 19087 ((2550126817911 : ℝ) / 1000000000000) ((2550126820077 : ℝ) / 1000000000000) ((5720394459 : ℝ) / 2500000000) ((22881578037 : ℝ) / 10000000000) ((9856762753 : ℝ) / 1000000000) ((98567627551 : ℝ) / 10000000000) := by row
lemma row_19121 : Row 19121 ((2550179209591 : ℝ) / 1000000000000) ((1275089605879 : ℝ) / 500000000000) ((5720845817 : ℝ) / 2500000000) ((22883383469 : ℝ) / 10000000000) ((49292712427 : ℝ) / 5000000000) ((788683399 : ℝ) / 80000000) := by row
lemma row_19139 : Row 19139 ((255023150811 : ℝ) / 100000000000) ((1275115755139 : ℝ) / 500000000000) ((11442168827 : ℝ) / 5000000000) ((4576867571 : ℝ) / 2000000000) ((1232435427 : ℝ) / 125000000) ((98594834181 : ℝ) / 10000000000) := by row
lemma row_19141 : Row 19141 ((2550283757443 : ℝ) / 1000000000000) ((637570939903 : ℝ) / 250000000000) ((5721110909 : ℝ) / 2500000000) ((22884443837 : ℝ) / 10000000000) ((24648969773 : ℝ) / 2500000000) ((98595879113 : ℝ) / 10000000000) := by row
lemma row_19157 : Row 19157 ((2550336001317 : ℝ) / 1000000000000) ((2550336003487 : ℝ) / 1000000000000) ((5721322763 : ℝ) / 2500000000) ((22885291253 : ℝ) / 10000000000) ((4930211731 : ℝ) / 500000000) ((98604234641 : ℝ) / 10000000000) := by row
lemma row_19163 : Row 19163 ((2550388201557 : ℝ) / 1000000000000) ((159399262733 : ℝ) / 62500000000) ((2860701079 : ℝ) / 1250000000) ((22885608833 : ℝ) / 10000000000) ((96296256 : ℝ) / 9765625) ((19721473233 : ℝ) / 2000000000) := by row
lemma row_19181 : Row 19181 ((2550440385453 : ℝ) / 1000000000000) ((20403523101 : ℝ) / 8000000000) ((5721640179 : ℝ) / 2500000000) ((22886560917 : ℝ) / 10000000000) ((98616754837 : ℝ) / 10000000000) ((49308377429 : ℝ) / 5000000000) := by row
lemma row_19183 : Row 19183 ((1275246260189 : ℝ) / 500000000000) ((2550492522551 : ℝ) / 1000000000000) ((11443333221 : ℝ) / 5000000000) ((22886666643 : ℝ) / 10000000000) ((98617797481 : ℝ) / 10000000000) ((49308898751 : ℝ) / 5000000000) := by row
lemma row_19207 : Row 19207 ((2550544649867 : ℝ) / 1000000000000) ((2550544652041 : ℝ) / 1000000000000) ((5721983553 : ℝ) / 2500000000) ((22887934413 : ℝ) / 10000000000) ((98630300739 : ℝ) / 10000000000) ((2465757519 : ℝ) / 250000000) := by row
lemma row_19211 : Row 19211 ((1275298357109 : ℝ) / 500000000000) ((2550596716393 : ℝ) / 1000000000000) ((22888145337 : ℝ) / 10000000000) ((11444072769 : ℝ) / 5000000000) ((12329047887 : ℝ) / 1250000000) ((98632383117 : ℝ) / 10000000000) := by row
lemma row_19213 : Row 19213 ((2550648767729 : ℝ) / 1000000000000) ((510129753981 : ℝ) / 200000000000) ((11444125441 : ℝ) / 5000000000) ((22888251083 : ℝ) / 10000000000) ((6164589007 : ℝ) / 625000000) ((98633424133 : ℝ) / 10000000000) := by row
lemma row_19219 : Row 19219 ((2550700815821 : ℝ) / 1000000000000) ((1275350408999 : ℝ) / 500000000000) ((22888567443 : ℝ) / 10000000000) ((5722141911 : ℝ) / 2500000000) ((9863654651 : ℝ) / 1000000000) ((98636546531 : ℝ) / 10000000000) := by row
lemma row_19231 : Row 19231 ((159422052979 : ℝ) / 62500000000) ((1275376424921 : ℝ) / 500000000000) ((11444600119 : ℝ) / 5000000000) ((22889200439 : ℝ) / 10000000000) ((98642788383 : ℝ) / 10000000000) ((24660697101 : ℝ) / 2500000000) := by row
lemma row_19237 : Row 19237 ((7971265147 : ℝ) / 3125000000) ((2550804849219 : ℝ) / 1000000000000) ((22889516473 : ℝ) / 10000000000) ((11444758337 : ℝ) / 5000000000) ((98645907859 : ℝ) / 10000000000) ((2466147697 : ℝ) / 250000000) := by row
lemma row_19249 : Row 19249 ((2550856830197 : ℝ) / 1000000000000) ((2550856832377 : ℝ) / 1000000000000) ((2861268577 : ℝ) / 1250000000) ((22890148817 : ℝ) / 10000000000) ((98652143893 : ℝ) / 10000000000) ((49326071957 : ℝ) / 5000000000) := by row
lemma row_19259 : Row 19259 ((2550908780947 : ℝ) / 1000000000000) ((318863597891 : ℝ) / 125000000000) ((22890675071 : ℝ) / 10000000000) ((2861334409 : ℝ) / 1250000000) ((98657337619 : ℝ) / 10000000000) ((2466433441 : ℝ) / 250000000) := by row
lemma row_19267 : Row 19267 ((1275480352361 : ℝ) / 500000000000) ((318870088363 : ℝ) / 125000000000) ((11445548009 : ℝ) / 5000000000) ((22891096219 : ℝ) / 10000000000) ((49330745329 : ℝ) / 5000000000) ((98661490679 : ℝ) / 10000000000) := by row
lemma row_19273 : Row 19273 ((1275506303469 : ℝ) / 500000000000) ((2551012609121 : ℝ) / 1000000000000) ((11445705801 : ℝ) / 5000000000) ((22891411803 : ℝ) / 10000000000) ((49332302153 : ℝ) / 5000000000) ((98664604327 : ℝ) / 10000000000) := by row
lemma row_19289 : Row 19289 ((637766123249 : ℝ) / 250000000000) ((127553224759 : ℝ) / 50000000000) ((22892252631 : ℝ) / 10000000000) ((715382901 : ℝ) / 312500000) ((12334112829 : ℝ) / 1250000000) ((98672902653 : ℝ) / 10000000000) := by row
lemma row_19301 : Row 19301 ((510223267203 : ℝ) / 200000000000) ((12755581691 : ℝ) / 5000000000) ((11446441449 : ℝ) / 5000000000) ((22892883099 : ℝ) / 10000000000) ((4933956093 : ℝ) / 500000000) ((98679121881 : ℝ) / 10000000000) := by row
lemma row_19309 : Row 19309 ((1275584073401 : ℝ) / 500000000000) ((637792037247 : ℝ) / 250000000000) ((22893302837 : ℝ) / 10000000000) ((11446651519 : ℝ) / 5000000000) ((12335408233 : ℝ) / 1250000000) ((19736653177 : ℝ) / 2000000000) := by row
lemma row_19319 : Row 19319 ((2551219936123 : ℝ) / 1000000000000) ((255121993831 : ℝ) / 100000000000) ((22893827491 : ℝ) / 10000000000) ((5723456923 : ℝ) / 2500000000) ((19737688691 : ℝ) / 2000000000) ((24672110869 : ℝ) / 2500000000) := by row
lemma row_19333 : Row 19333 ((637817924659 : ℝ) / 250000000000) ((318908962603 : ℝ) / 125000000000) ((715455047 : ℝ) / 312500000) ((4578912341 : ℝ) / 2000000000) ((98695687583 : ℝ) / 10000000000) ((24673921901 : ℝ) / 2500000000) := by row
lemma row_19373 : Row 19373 ((510264684733 : ℝ) / 200000000000) ((1275661712927 : ℝ) / 500000000000) ((22896655463 : ℝ) / 10000000000) ((1431040979 : ℝ) / 625000000) ((4935817811 : ℝ) / 500000000) ((98716356241 : ℝ) / 10000000000) := by row
lemma row_19379 : Row 19379 ((318921880237 : ℝ) / 125000000000) ((1275687522043 : ℝ) / 500000000000) ((11448484573 : ℝ) / 5000000000) ((22896969347 : ℝ) / 10000000000) ((19743890567 : ℝ) / 2000000000) ((12339931607 : ℝ) / 1250000000) := by row
lemma row_19381 : Row 19381 ((510285328829 : ℝ) / 200000000000) ((39866041349 : ℝ) / 15625000000) ((22897073683 : ℝ) / 10000000000) ((5724268471 : ℝ) / 2500000000) ((98720484827 : ℝ) / 10000000000) ((6170030303 : ℝ) / 625000000) := by row
lemma row_19387 : Row 19387 ((2551478241069 : ℝ) / 1000000000000) ((2551478243261 : ℝ) / 1000000000000) ((2862173403 : ℝ) / 1250000000) ((915895497 : ℝ) / 400000000) ((98723580163 : ℝ) / 10000000000) ((12340447523 : ℝ) / 1250000000) := by row
lemma row_19391 : Row 19391 ((102061192881 : ℝ) / 40000000000) ((1275764912109 : ℝ) / 500000000000) ((715549881 : ℝ) / 312500000) ((22897596393 : ℝ) / 10000000000) ((24681410797 : ℝ) / 2500000000) ((98725643209 : ℝ) / 10000000000) := by row
lemma row_19403 : Row 19403 ((2551581392341 : ℝ) / 1000000000000) ((510316278907 : ℝ) / 200000000000) ((2289822281 : ℝ) / 1000000000) ((22898223011 : ℝ) / 10000000000) ((6170739357 : ℝ) / 625000000) ((98731829733 : ℝ) / 10000000000) := by row
lemma row_19417 : Row 19417 ((1275816465381 : ℝ) / 500000000000) ((2551632932957 : ℝ) / 1000000000000) ((11449476663 : ℝ) / 5000000000) ((22898953527 : ℝ) / 10000000000) ((98739042489 : ℝ) / 10000000000) ((9873904251 : ℝ) / 1000000000) := by row
lemma row_19421 : Row 19421 ((2551684432023 : ℝ) / 1000000000000) ((2551684434219 : ℝ) / 1000000000000) ((11449580969 : ℝ) / 5000000000) ((22899162139 : ℝ) / 10000000000) ((12342637791 : ℝ) / 1250000000) ((98741102349 : ℝ) / 10000000000) := by row
lemma row_19423 : Row 19423 ((2551735922677 : ℝ) / 1000000000000) ((1275867962437 : ℝ) / 500000000000) ((11449633113 : ℝ) / 5000000000) ((22899266427 : ℝ) / 10000000000) ((12342766511 : ℝ) / 1250000000) ((98742132109 : ℝ) / 10000000000) := by row
lemma row_19427 : Row 19427 ((2551787408029 : ℝ) / 1000000000000) ((2551787410227 : ℝ) / 1000000000000) ((22899474767 : ℝ) / 10000000000) ((2862434371 : ℝ) / 1250000000) ((9874419129 : ℝ) / 1000000000) ((98744191311 : ℝ) / 10000000000) := by row
lemma row_19429 : Row 19429 ((127591944139 : ℝ) / 50000000000) ((2551838884979 : ℝ) / 1000000000000) ((1144978951 : ℝ) / 500000000) ((22899579221 : ℝ) / 10000000000) ((24686305183 : ℝ) / 2500000000) ((98745220753 : ℝ) / 10000000000) := by row
lemma row_19433 : Row 19433 ((318986294029 : ℝ) / 125000000000) ((9968321697 : ℝ) / 3906250000) ((22899787491 : ℝ) / 10000000000) ((5724946923 : ℝ) / 2500000000) ((49373639649 : ℝ) / 5000000000) ((98747279319 : ℝ) / 10000000000) := by row
lemma row_19441 : Row 19441 ((255194181109 : ℝ) / 100000000000) ((2551941813291 : ℝ) / 1000000000000) ((22900204289 : ℝ) / 10000000000) ((2290020449 : ℝ) / 1000000000) ((2468784879 : ℝ) / 250000000) ((98751395181 : ℝ) / 10000000000) := by row
lemma row_19447 : Row 19447 ((2551993248773 : ℝ) / 1000000000000) ((102079730039 : ℝ) / 40000000000) ((4580103353 : ℝ) / 2000000000) ((11450258483 : ℝ) / 5000000000) ((19750896189 : ℝ) / 2000000000) ((49377240483 : ℝ) / 5000000000) := by row
lemma row_19457 : Row 19457 ((1276022335293 : ℝ) / 500000000000) ((2552044672789 : ℝ) / 1000000000000) ((22901037321 : ℝ) / 10000000000) ((11450518761 : ℝ) / 5000000000) ((24689905451 : ℝ) / 2500000000) ((3950384873 : ℝ) / 400000000) := by row
lemma row_19463 : Row 19463 ((255209606597 : ℝ) / 100000000000) ((1276048034087 : ℝ) / 500000000000) ((22901349513 : ℝ) / 10000000000) ((11450674857 : ℝ) / 5000000000) ((24690676263 : ℝ) / 2500000000) ((98762705073 : ℝ) / 10000000000) := by row
lemma row_19469 : Row 19469 ((255214744551 : ℝ) / 100000000000) ((510429489543 : ℝ) / 200000000000) ((28627077 : ℝ) / 12500000) ((22901661801 : ℝ) / 10000000000) ((98765787349 : ℝ) / 10000000000) ((9876578737 : ℝ) / 1000000000) := by row
lemma row_19471 : Row 19471 ((19939053197 : ℝ) / 7812500000) ((1276099405711 : ℝ) / 500000000000) ((4580353121 : ℝ) / 2000000000) ((11450882903 : ℝ) / 5000000000) ((98766814571 : ℝ) / 10000000000) ((771615739 : ℝ) / 78125000) := by row
lemma row_19477 : Row 19477 ((1276125083823 : ℝ) / 500000000000) ((2552250169853 : ℝ) / 1000000000000) ((458041551 : ℝ) / 200000000) ((22902077751 : ℝ) / 10000000000) ((49384947801 : ℝ) / 5000000000) ((98769895623 : ℝ) / 10000000000) := by row
lemma row_19483 : Row 19483 ((510460302051 : ℝ) / 200000000000) ((2552301512463 : ℝ) / 1000000000000) ((22902389389 : ℝ) / 10000000000) ((2290238959 : ℝ) / 1000000000) ((24693243921 : ℝ) / 2500000000) ((19754595141 : ℝ) / 2000000000) := by row
lemma row_19489 : Row 19489 ((638088209263 : ℝ) / 250000000000) ((2552352839261 : ℝ) / 1000000000000) ((22902701123 : ℝ) / 10000000000) ((5725675331 : ℝ) / 2500000000) ((49388027409 : ℝ) / 5000000000) ((98776054839 : ℝ) / 10000000000) := by row
lemma row_19501 : Row 19501 ((2552404148047 : ℝ) / 1000000000000) ((2552404150257 : ℝ) / 1000000000000) ((22903324273 : ℝ) / 10000000000) ((11451662237 : ℝ) / 5000000000) ((49391105121 : ℝ) / 5000000000) ((98782210263 : ℝ) / 10000000000) := by row
lemma row_19507 : Row 19507 ((638113856867 : ℝ) / 250000000000) ((2552455429679 : ℝ) / 1000000000000) ((2290363569 : ℝ) / 1000000000) ((22903635891 : ℝ) / 10000000000) ((49392643267 : ℝ) / 5000000000) ((19757057311 : ℝ) / 2000000000) := by row
lemma row_19531 : Row 19531 ((638126672779 : ℝ) / 250000000000) ((159531668333 : ℝ) / 62500000000) ((22904880303 : ℝ) / 10000000000) ((2863110063 : ℝ) / 1250000000) ((12349697781 : ℝ) / 1250000000) ((98797582269 : ℝ) / 10000000000) := by row
lemma row_19541 : Row 19541 ((2552557891771 : ℝ) / 1000000000000) ((79767434187 : ℝ) / 31250000000) ((4581079679 : ℝ) / 2000000000) ((5726349649 : ℝ) / 2500000000) ((98802701003 : ℝ) / 10000000000) ((3087584407 : ℝ) / 312500000) := by row
lemma row_19543 : Row 19543 ((159538066639 : ℝ) / 62500000000) ((1276304534219 : ℝ) / 500000000000) ((22905501979 : ℝ) / 10000000000) ((1145275109 : ℝ) / 500000000) ((2470093111 : ℝ) / 250000000) ((98803724461 : ℝ) / 10000000000) := by row
lemma row_19553 : Row 19553 ((31908252943 : ℝ) / 12500000000) ((510532047531 : ℝ) / 200000000000) ((572650493 : ℝ) / 250000000) ((22906019921 : ℝ) / 10000000000) ((98808840053 : ℝ) / 10000000000) ((49404420037 : ℝ) / 5000000000) := by row
lemma row_19559 : Row 19559 ((2552711378487 : ℝ) / 1000000000000) ((2552711380703 : ℝ) / 1000000000000) ((916253209 : ℝ) / 400000000) ((11453165213 : ℝ) / 5000000000) ((19762381633 : ℝ) / 2000000000) ((49405954093 : ℝ) / 5000000000) := by row
lemma row_19571 : Row 19571 ((510552501169 : ℝ) / 200000000000) ((1276381254031 : ℝ) / 500000000000) ((22906950921 : ℝ) / 10000000000) ((11453475561 : ℝ) / 5000000000) ((98818041567 : ℝ) / 10000000000) ((24704510397 : ℝ) / 2500000000) := by row
lemma row_19577 : Row 19577 ((1276406800927 : ℝ) / 500000000000) ((319101700509 : ℝ) / 125000000000) ((2863407639 : ℝ) / 1250000000) ((22907261313 : ℝ) / 10000000000) ((98821106857 : ℝ) / 10000000000) ((49410553439 : ℝ) / 5000000000) := by row
lemma row_19583 : Row 19583 ((2552864682203 : ℝ) / 1000000000000) ((1276432342211 : ℝ) / 500000000000) ((11453785599 : ℝ) / 5000000000) ((22907571399 : ℝ) / 10000000000) ((98824171209 : ℝ) / 10000000000) ((9882417123 : ℝ) / 1000000000) := by row
lemma row_19597 : Row 19597 ((2552915746901 : ℝ) / 1000000000000) ((2552915749121 : ℝ) / 1000000000000) ((916331773 : ℝ) / 400000000) ((11454147263 : ℝ) / 5000000000) ((6176957357 : ℝ) / 625000000) ((98831317733 : ℝ) / 10000000000) := by row
lemma row_19603 : Row 19603 ((2552966775119 : ℝ) / 1000000000000) ((127648338867 : ℝ) / 50000000000) ((11454302031 : ℝ) / 5000000000) ((22908604263 : ℝ) / 10000000000) ((98834378937 : ℝ) / 10000000000) ((49417189479 : ℝ) / 5000000000) := by row
lemma row_19609 : Row 19609 ((2553017787719 : ℝ) / 1000000000000) ((2553017789941 : ℝ) / 1000000000000) ((715903553 : ℝ) / 312500000) ((22908913897 : ℝ) / 10000000000) ((12354679903 : ℝ) / 1250000000) ((19767487849 : ℝ) / 2000000000) := by row
lemma row_19661 : Row 19661 ((255306878471 : ℝ) / 100000000000) ((2553068786933 : ℝ) / 1000000000000) ((22911592821 : ℝ) / 10000000000) ((11455796511 : ℝ) / 5000000000) ((98863922561 : ℝ) / 10000000000) ((49431961291 : ℝ) / 5000000000) := by row
lemma row_19681 : Row 19681 ((1276559823411 : ℝ) / 500000000000) ((1276559824523 : ℝ) / 500000000000) ((22912621177 : ℝ) / 10000000000) ((11456310689 : ℝ) / 5000000000) ((98874089813 : ℝ) / 10000000000) ((49437044917 : ℝ) / 5000000000) := by row
lemma row_19687 : Row 19687 ((79786576789 : ℝ) / 31250000000) ((2553170459473 : ℝ) / 1000000000000) ((22912929459 : ℝ) / 10000000000) ((1145646483 : ℝ) / 500000000) ((49438568987 : ℝ) / 5000000000) ((19775427599 : ℝ) / 2000000000) := by row
lemma row_19697 : Row 19697 ((638305313047 : ℝ) / 250000000000) ((1276610627207 : ℝ) / 500000000000) ((22913443033 : ℝ) / 10000000000) ((11456721617 : ℝ) / 5000000000) ((49441108089 : ℝ) / 5000000000) ((98882216199 : ℝ) / 10000000000) := by row
lemma row_19699 : Row 19699 ((127663601067 : ℝ) / 50000000000) ((2553272023567 : ℝ) / 1000000000000) ((11456772857 : ℝ) / 5000000000) ((4582709183 : ℝ) / 2000000000) ((9888323151 : ℝ) / 1000000000) ((98883231531 : ℝ) / 10000000000) := by row
lemma row_19709 : Row 19709 ((1276661392669 : ℝ) / 500000000000) ((1276661393783 : ℝ) / 500000000000) ((22914058943 : ℝ) / 10000000000) ((2864257393 : ℝ) / 1250000000) ((98888306621 : ℝ) / 10000000000) ((49444153321 : ℝ) / 5000000000) := by row
lemma row_19717 : Row 19717 ((2553373523579 : ℝ) / 1000000000000) ((159585845363 : ℝ) / 62500000000) ((22914469321 : ℝ) / 10000000000) ((11457234761 : ℝ) / 5000000000) ((98892364857 : ℝ) / 10000000000) ((49446182439 : ℝ) / 5000000000) := by row
lemma row_19727 : Row 19727 ((2553424241233 : ℝ) / 1000000000000) ((2553424243463 : ℝ) / 1000000000000) ((4582996407 : ℝ) / 2000000000) ((5728745559 : ℝ) / 2500000000) ((98897435337 : ℝ) / 10000000000) ((49448717679 : ℝ) / 5000000000) := by row
lemma row_19739 : Row 19739 ((1276737466589 : ℝ) / 500000000000) ((2553474935409 : ℝ) / 1000000000000) ((11457798457 : ℝ) / 5000000000) ((4583119423 : ℝ) / 2000000000) ((98903516521 : ℝ) / 10000000000) ((49451758271 : ℝ) / 5000000000) := by row
lemma row_19751 : Row 19751 ((510705118861 : ℝ) / 200000000000) ((2553525596537 : ℝ) / 1000000000000) ((11458105691 : ℝ) / 5000000000) ((22916211583 : ℝ) / 10000000000) ((98909594009 : ℝ) / 10000000000) ((9890959403 : ℝ) / 1000000000) := by row
lemma row_19753 : Row 19753 ((638394056163 : ℝ) / 250000000000) ((510715245377 : ℝ) / 200000000000) ((22916313753 : ℝ) / 10000000000) ((11458156977 : ℝ) / 5000000000) ((19782121313 : ℝ) / 2000000000) ((49455303293 : ℝ) / 5000000000) := by row
lemma row_19759 : Row 19759 ((2553626849873 : ℝ) / 1000000000000) ((2553626852107 : ℝ) / 1000000000000) ((11458310399 : ℝ) / 5000000000) ((22916620999 : ℝ) / 10000000000) ((98913643617 : ℝ) / 10000000000) ((49456821819 : ℝ) / 5000000000) := by row
lemma row_19763 : Row 19763 ((2553677459721 : ℝ) / 1000000000000) ((638419365489 : ℝ) / 250000000000) ((11458412719 : ℝ) / 5000000000) ((22916825639 : ℝ) / 10000000000) ((49457833903 : ℝ) / 5000000000) ((98915667827 : ℝ) / 10000000000) := by row
lemma row_19777 : Row 19777 ((1276864029663 : ℝ) / 500000000000) ((1276864030781 : ℝ) / 500000000000) ((22917541319 : ℝ) / 10000000000) ((286469269 : ℝ) / 125000000) ((98922749243 : ℝ) / 10000000000) ((6182671829 : ℝ) / 625000000) := by row
lemma row_19793 : Row 19793 ((319222327889 : ℝ) / 125000000000) ((2553778625349 : ℝ) / 1000000000000) ((11459179393 : ℝ) / 5000000000) ((22918358987 : ℝ) / 10000000000) ((49465418089 : ℝ) / 5000000000) ((98930836199 : ℝ) / 10000000000) := by row
lemma row_19801 : Row 19801 ((319228643253 : ℝ) / 125000000000) ((1276914574131 : ℝ) / 500000000000) ((11459383623 : ℝ) / 5000000000) ((22918767447 : ℝ) / 10000000000) ((49467438597 : ℝ) / 5000000000) ((19786975443 : ℝ) / 2000000000) := by row
lemma row_19813 : Row 19813 ((2553879648523 : ℝ) / 1000000000000) ((1276939825381 : ℝ) / 500000000000) ((5729844899 : ℝ) / 2500000000) ((22919379797 : ℝ) / 10000000000) ((49470467829 : ℝ) / 5000000000) ((98940935679 : ℝ) / 10000000000) := by row
lemma row_19819 : Row 19819 ((510786024087 : ℝ) / 200000000000) ((102157204907 : ℝ) / 40000000000) ((11459842809 : ℝ) / 5000000000) ((22919685819 : ℝ) / 10000000000) ((19788792703 : ℝ) / 2000000000) ((6183997721 : ℝ) / 625000000) := by row
lemma row_19841 : Row 19841 ((2553980577067 : ℝ) / 1000000000000) ((638495144827 : ℝ) / 250000000000) ((22920806827 : ℝ) / 10000000000) ((5730201757 : ℝ) / 2500000000) ((98955057817 : ℝ) / 10000000000) ((49477528919 : ℝ) / 5000000000) := by row
lemma row_19843 : Row 19843 ((319253872219 : ℝ) / 125000000000) ((1277015489997 : ℝ) / 500000000000) ((22920908687 : ℝ) / 10000000000) ((2865113611 : ℝ) / 1250000000) ((4947803289 : ℝ) / 500000000) ((98956065801 : ℝ) / 10000000000) := by row
lemma row_19853 : Row 19853 ((2554081373357 : ℝ) / 1000000000000) ((6385203439 : ℝ) / 2500000000) ((11460708909 : ℝ) / 5000000000) ((22921418019 : ℝ) / 10000000000) ((98961104071 : ℝ) / 10000000000) ((24740276023 : ℝ) / 2500000000) := by row
lemma row_19861 : Row 19861 ((1277065871789 : ℝ) / 500000000000) ((1277065872911 : ℝ) / 500000000000) ((573045623 : ℝ) / 250000000) ((22921825121 : ℝ) / 10000000000) ((98965132877 : ℝ) / 10000000000) ((49482566449 : ℝ) / 5000000000) := by row
lemma row_19867 : Row 19867 ((255418209351 : ℝ) / 100000000000) ((510836419151 : ℝ) / 200000000000) ((1432633133 : ℝ) / 625000000) ((22922130329 : ℝ) / 10000000000) ((98968153417 : ℝ) / 10000000000) ((49484076719 : ℝ) / 5000000000) := by row
lemma row_19889 : Row 19889 ((510846485647 : ℝ) / 200000000000) ((2554232430481 : ℝ) / 1000000000000) ((5730812089 : ℝ) / 2500000000) ((22923248557 : ℝ) / 10000000000) ((9897922093 : ℝ) / 1000000000) ((98979220951 : ℝ) / 10000000000) := by row
lemma row_19891 : Row 19891 ((2554282707283 : ℝ) / 1000000000000) ((255428270953 : ℝ) / 100000000000) ((4584669989 : ℝ) / 2000000000) ((11461675073 : ℝ) / 5000000000) ((98980226461 : ℝ) / 10000000000) ((49490113241 : ℝ) / 5000000000) := by row
lemma row_19913 : Row 19913 ((638583245319 : ℝ) / 250000000000) ((638583245881 : ℝ) / 250000000000) ((44774349 : ℝ) / 19531250) ((22924466889 : ℝ) / 10000000000) ((98991280627 : ℝ) / 10000000000) ((12373910081 : ℝ) / 1250000000) := by row
lemma row_19919 : Row 19919 ((1277191599863 : ℝ) / 500000000000) ((102175328079 : ℝ) / 40000000000) ((22924771019 : ℝ) / 10000000000) ((1146238561 : ℝ) / 500000000) ((618714333 : ℝ) / 62500000) ((98994293301 : ℝ) / 10000000000) := by row
lemma row_19927 : Row 19927 ((2554433403049 : ℝ) / 1000000000000) ((2554433405299 : ℝ) / 1000000000000) ((5731294159 : ℝ) / 2500000000) ((22925176837 : ℝ) / 10000000000) ((4949915437 : ℝ) / 500000000) ((98998308761 : ℝ) / 10000000000) := by row
lemma row_19937 : Row 19937 ((2554483586217 : ℝ) / 1000000000000) ((638620897117 : ℝ) / 250000000000) ((11462841703 : ℝ) / 5000000000) ((22925683607 : ℝ) / 10000000000) ((49501662899 : ℝ) / 5000000000) ((99003325819 : ℝ) / 10000000000) := by row
lemma row_19949 : Row 19949 ((1277266872107 : ℝ) / 500000000000) ((1277266873233 : ℝ) / 500000000000) ((22926291159 : ℝ) / 10000000000) ((143289321 : ℝ) / 62500000) ((99009342947 : ℝ) / 10000000000) ((12376167871 : ℝ) / 1250000000) := by row
lemma row_19961 : Row 19961 ((2554583872039 : ℝ) / 1000000000000) ((638645968573 : ℝ) / 250000000000) ((22926898511 : ℝ) / 10000000000) ((2865862339 : ℝ) / 1250000000) ((49507678239 : ℝ) / 5000000000) ((99015356499 : ℝ) / 10000000000) := by row
lemma row_19963 : Row 19963 ((2554633969729 : ℝ) / 1000000000000) ((2554633971983 : ℝ) / 1000000000000) ((22926999697 : ℝ) / 10000000000) ((11463499949 : ℝ) / 5000000000) ((99016358381 : ℝ) / 10000000000) ((49508179201 : ℝ) / 5000000000) := by row
lemma row_19973 : Row 19973 ((1596677539 : ℝ) / 625000000) ((510936812931 : ℝ) / 200000000000) ((22927505461 : ℝ) / 10000000000) ((11463752831 : ℝ) / 5000000000) ((49510683197 : ℝ) / 5000000000) ((19804273283 : ℝ) / 2000000000) := by row
lemma row_19979 : Row 19979 ((2554734129991 : ℝ) / 1000000000000) ((2554734132247 : ℝ) / 1000000000000) ((4585561757 : ℝ) / 2000000000) ((11463904493 : ℝ) / 5000000000) ((49512184999 : ℝ) / 5000000000) ((99024370019 : ℝ) / 10000000000) := by row
lemma row_19991 : Row 19991 ((1277392091273 : ℝ) / 500000000000) ((2554784184803 : ℝ) / 1000000000000) ((22928415133 : ℝ) / 10000000000) ((11464207667 : ℝ) / 5000000000) ((49515187251 : ℝ) / 5000000000) ((99030374523 : ℝ) / 10000000000) := by row
lemma row_19993 : Row 19993 ((19959642227 : ℝ) / 7812500000) ((1277417103657 : ℝ) / 500000000000) ((2866064519 : ℝ) / 1250000000) ((22928516353 : ℝ) / 10000000000) ((49515687451 : ℝ) / 5000000000) ((99031374923 : ℝ) / 10000000000) := by row
lemma row_19997 : Row 19997 ((1277442111281 : ℝ) / 500000000000) ((2554884224821 : ℝ) / 1000000000000) ((22928718157 : ℝ) / 10000000000) ((11464359179 : ℝ) / 5000000000) ((49516687701 : ℝ) / 5000000000) ((99033375423 : ℝ) / 10000000000) := by row
lemma row_20011 : Row 20011 ((2554934230063 : ℝ) / 1000000000000) ((2554934232323 : ℝ) / 1000000000000) ((22929424823 : ℝ) / 10000000000) ((179136133 : ℝ) / 78125000) ((99040374003 : ℝ) / 10000000000) ((12380046753 : ℝ) / 1250000000) := by row
lemma row_20021 : Row 20021 ((1277492101289 : ℝ) / 500000000000) ((2554984204839 : ℝ) / 1000000000000) ((22929929251 : ℝ) / 10000000000) ((5732482363 : ℝ) / 2500000000) ((49522685003 : ℝ) / 5000000000) ((99045370027 : ℝ) / 10000000000) := by row
lemma row_20023 : Row 20023 ((2555034150133 : ℝ) / 1000000000000) ((511006830479 : ℝ) / 200000000000) ((22930030103 : ℝ) / 10000000000) ((716563447 : ℝ) / 312500000) ((99046368907 : ℝ) / 10000000000) ((3095199029 : ℝ) / 312500000) := by row
lemma row_20029 : Row 20029 ((2555084092699 : ℝ) / 1000000000000) ((1277542047481 : ℝ) / 500000000000) ((11465166297 : ℝ) / 5000000000) ((4586066559 : ℝ) / 2000000000) ((99049365013 : ℝ) / 10000000000) ((49524682517 : ℝ) / 5000000000) := by row
lemma row_20047 : Row 20047 ((2555134020303 : ℝ) / 1000000000000) ((2555134022567 : ℝ) / 1000000000000) ((5732809867 : ℝ) / 2500000000) ((22931239669 : ℝ) / 10000000000) ((49529173973 : ℝ) / 5000000000) ((99058347967 : ℝ) / 10000000000) := by row
lemma row_20051 : Row 20051 ((1277591951539 : ℝ) / 500000000000) ((2555183905343 : ℝ) / 1000000000000) ((22931440873 : ℝ) / 10000000000) ((11465720537 : ℝ) / 5000000000) ((49530171529 : ℝ) / 5000000000) ((99060343079 : ℝ) / 10000000000) := by row
lemma row_20063 : Row 20063 ((1277616887951 : ℝ) / 500000000000) ((319404222271 : ℝ) / 125000000000) ((917281793 : ℝ) / 400000000) ((11466022513 : ℝ) / 5000000000) ((49533163003 : ℝ) / 5000000000) ((99066326027 : ℝ) / 10000000000) := by row
lemma row_20071 : Row 20071 ((159705226181 : ℝ) / 62500000000) ((2555283621163 : ℝ) / 1000000000000) ((22932447239 : ℝ) / 10000000000) ((286655593 : ℝ) / 125000000) ((99070312651 : ℝ) / 10000000000) ((3095947271 : ℝ) / 312500000) := by row
lemma row_20089 : Row 20089 ((2555333442023 : ℝ) / 1000000000000) ((2555333444291 : ℝ) / 1000000000000) ((917334081 : ℝ) / 400000000) ((11466676113 : ℝ) / 5000000000) ((19815855359 : ℝ) / 2000000000) ((6192454801 : ℝ) / 625000000) := by row
lemma row_20101 : Row 20101 ((638845805127 : ℝ) / 250000000000) ((2555383222777 : ℝ) / 1000000000000) ((22933954719 : ℝ) / 10000000000) ((573348873 : ℝ) / 250000000) ((9908524843 : ℝ) / 1000000000) ((99085248451 : ℝ) / 10000000000) := by row
lemma row_20107 : Row 20107 ((638858242319 : ℝ) / 250000000000) ((1277716485773 : ℝ) / 500000000000) ((11467127959 : ℝ) / 5000000000) ((22934256119 : ℝ) / 10000000000) ((99088232911 : ℝ) / 10000000000) ((24772058233 : ℝ) / 2500000000) := by row
lemma row_20113 : Row 20113 ((2555482703199 : ℝ) / 1000000000000) ((255548270547 : ℝ) / 100000000000) ((11467278509 : ℝ) / 5000000000) ((22934557219 : ℝ) / 10000000000) ((99091216501 : ℝ) / 10000000000) ((49545608261 : ℝ) / 5000000000) := by row
lemma row_20117 : Row 20117 ((1277766211143 : ℝ) / 500000000000) ((1277766212279 : ℝ) / 500000000000) ((358355589 : ℝ) / 156250000) ((22934757897 : ℝ) / 10000000000) ((99093205067 : ℝ) / 10000000000) ((3096662659 : ℝ) / 312500000) := by row
lemma row_20123 : Row 20123 ((2555582131487 : ℝ) / 1000000000000) ((998274271 : ℝ) / 390625000) ((22935058631 : ℝ) / 10000000000) ((1433441177 : ℝ) / 625000000) ((49548093587 : ℝ) / 5000000000) ((19819237439 : ℝ) / 2000000000) := by row
lemma row_20129 : Row 20129 ((1277815912933 : ℝ) / 500000000000) ((127781591407 : ℝ) / 50000000000) ((5733839867 : ℝ) / 2500000000) ((22935359669 : ℝ) / 10000000000) ((99099168393 : ℝ) / 10000000000) ((49549584207 : ℝ) / 5000000000) := by row
lemma row_20143 : Row 20143 ((319460188179 : ℝ) / 125000000000) ((2555681507707 : ℝ) / 1000000000000) ((4587212207 : ℝ) / 2000000000) ((5734015309 : ℝ) / 2500000000) ((49553060557 : ℝ) / 5000000000) ((19821224227 : ℝ) / 2000000000) := by row
lemma row_20147 : Row 20147 ((2555731150469 : ℝ) / 1000000000000) ((511146230549 : ℝ) / 200000000000) ((4587252277 : ℝ) / 2000000000) ((11468130793 : ℝ) / 5000000000) ((99108106719 : ℝ) / 10000000000) ((4955405337 : ℝ) / 500000000) := by row
lemma row_20149 : Row 20149 ((51115615713 : ℝ) / 20000000000) ((2555780787927 : ℝ) / 1000000000000) ((22936361543 : ℝ) / 10000000000) ((1433522609 : ℝ) / 625000000) ((99109099373 : ℝ) / 10000000000) ((49554549697 : ℝ) / 5000000000) := by row
lemma row_20161 : Row 20161 ((79869700497 : ℝ) / 31250000000) ((1277915209091 : ℝ) / 500000000000) ((22936962263 : ℝ) / 10000000000) ((716780077 : ℝ) / 312500000) ((99115053231 : ℝ) / 10000000000) ((24778763313 : ℝ) / 2500000000) := by row
lemma row_20173 : Row 20173 ((1277940008309 : ℝ) / 500000000000) ((2555880018897 : ℝ) / 1000000000000) ((22937562589 : ℝ) / 10000000000) ((2293756279 : ℝ) / 1000000000) ((49560501773 : ℝ) / 5000000000) ((99121003567 : ℝ) / 10000000000) := by row
lemma row_20177 : Row 20177 ((2555929587827 : ℝ) / 1000000000000) ((2555929590107 : ℝ) / 1000000000000) ((2293776261 : ℝ) / 1000000000) ((22937762811 : ℝ) / 10000000000) ((49561493099 : ℝ) / 5000000000) ((99122986219 : ℝ) / 10000000000) := by row
lemma row_20183 : Row 20183 ((319497393651 : ℝ) / 125000000000) ((2555979151489 : ℝ) / 1000000000000) ((143362891 : ℝ) / 62500000) ((22938062761 : ℝ) / 10000000000) ((99125959439 : ℝ) / 10000000000) ((4956297973 : ℝ) / 500000000) := by row
lemma row_20201 : Row 20201 ((159751793491 : ℝ) / 62500000000) ((1278014349069 : ℝ) / 500000000000) ((22938961823 : ℝ) / 10000000000) ((2867370253 : ℝ) / 1250000000) ((99134873861 : ℝ) / 10000000000) ((49567436941 : ℝ) / 5000000000) := by row
lemma row_20219 : Row 20219 ((511215639671 : ℝ) / 200000000000) ((1278039100319 : ℝ) / 500000000000) ((22939860203 : ℝ) / 10000000000) ((5734965101 : ℝ) / 2500000000) ((99143780343 : ℝ) / 10000000000) ((24785945091 : ℝ) / 2500000000) := by row
lemma row_20231 : Row 20231 ((511225531357 : ℝ) / 200000000000) ((2556127659069 : ℝ) / 1000000000000) ((11470229317 : ℝ) / 5000000000) ((4588091767 : ℝ) / 2000000000) ((49574856797 : ℝ) / 5000000000) ((19829942723 : ℝ) / 2000000000) := by row
lemma row_20233 : Row 20233 ((1278088542939 : ℝ) / 500000000000) ((2556177088163 : ℝ) / 1000000000000) ((4588111667 : ℝ) / 2000000000) ((2867569817 : ℝ) / 1250000000) ((99150702127 : ℝ) / 10000000000) ((24787675537 : ℝ) / 2500000000) := by row
lemma row_20249 : Row 20249 ((511245302017 : ℝ) / 200000000000) ((2556226512371 : ℝ) / 1000000000000) ((22941355549 : ℝ) / 10000000000) ((91765423 : ℝ) / 40000000) ((158653771 : ℝ) / 16000000) ((6197412931 : ℝ) / 625000000) := by row
lemma row_20261 : Row 20261 ((2556275895239 : ℝ) / 1000000000000) ((1278137948763 : ℝ) / 500000000000) ((5735488251 : ℝ) / 2500000000) ((4588390641 : ℝ) / 2000000000) ((99164531339 : ℝ) / 10000000000) ((619778321 : ℝ) / 62500000) := by row
lemma row_20269 : Row 20269 ((319540656393 : ℝ) / 125000000000) ((319540656679 : ℝ) / 125000000000) ((5735587773 : ℝ) / 2500000000) ((22942351293 : ℝ) / 10000000000) ((12396059879 : ℝ) / 1250000000) ((99168479053 : ℝ) / 10000000000) := by row
lemma row_20287 : Row 20287 ((2556374587569 : ℝ) / 1000000000000) ((1278187294929 : ℝ) / 500000000000) ((5735811539 : ℝ) / 2500000000) ((22943246357 : ℝ) / 10000000000) ((774823091 : ℝ) / 78125000) ((99177355669 : ℝ) / 10000000000) := by row
lemma row_20297 : Row 20297 ((2556423880219 : ℝ) / 1000000000000) ((2556423882509 : ℝ) / 1000000000000) ((5735935759 : ℝ) / 2500000000) ((22943743237 : ℝ) / 10000000000) ((49591141849 : ℝ) / 5000000000) ((99182283719 : ℝ) / 10000000000) := by row
lemma row_20323 : Row 20323 ((2556473148583 : ℝ) / 1000000000000) ((1278236575437 : ℝ) / 500000000000) ((4589006733 : ℝ) / 2000000000) ((11472516933 : ℝ) / 5000000000) ((3967803411 : ℝ) / 400000000) ((6199692831 : ℝ) / 625000000) := by row
lemma row_20327 : Row 20327 ((639130588479 : ℝ) / 250000000000) ((159782647263 : ℝ) / 62500000000) ((11472616031 : ℝ) / 5000000000) ((22945232263 : ℝ) / 10000000000) ((19839410659 : ℝ) / 2000000000) ((24799263329 : ℝ) / 2500000000) := by row
lemma row_20333 : Row 20333 ((2556571549567 : ℝ) / 1000000000000) ((127828577593 : ℝ) / 50000000000) ((22945529577 : ℝ) / 10000000000) ((11472764889 : ℝ) / 5000000000) ((99200004599 : ℝ) / 10000000000) ((4960000231 : ℝ) / 500000000) := by row
lemma row_20341 : Row 20341 ((2556620730701 : ℝ) / 1000000000000) ((511324146599 : ℝ) / 200000000000) ((22945926113 : ℝ) / 10000000000) ((11472963157 : ℝ) / 5000000000) ((24800984579 : ℝ) / 2500000000) ((99203938337 : ℝ) / 10000000000) := by row
lemma row_20347 : Row 20347 ((639167473123 : ℝ) / 250000000000) ((2556669894787 : ℝ) / 1000000000000) ((22946223403 : ℝ) / 10000000000) ((5736555901 : ℝ) / 2500000000) ((24801721897 : ℝ) / 2500000000) ((99206887609 : ℝ) / 10000000000) := by row
lemma row_20353 : Row 20353 ((1278359519893 : ℝ) / 500000000000) ((1278359521041 : ℝ) / 500000000000) ((5736630149 : ℝ) / 2500000000) ((22946520797 : ℝ) / 10000000000) ((99209835991 : ℝ) / 10000000000) ((24802459003 : ℝ) / 2500000000) := by row
lemma row_20357 : Row 20357 ((2556768172591 : ℝ) / 1000000000000) ((319596021861 : ℝ) / 125000000000) ((22946718671 : ℝ) / 10000000000) ((2868339859 : ℝ) / 1250000000) ((9921180111 : ℝ) / 1000000000) ((99211801131 : ℝ) / 10000000000) := by row
lemma row_20359 : Row 20359 ((1278408647871 : ℝ) / 500000000000) ((63920432451 : ℝ) / 25000000000) ((5736704423 : ℝ) / 2500000000) ((22946817893 : ℝ) / 10000000000) ((3968511341 : ℝ) / 400000000) ((49606391773 : ℝ) / 5000000000) := by row
lemma row_20369 : Row 20369 ((639216603517 : ℝ) / 250000000000) ((2556866416367 : ℝ) / 1000000000000) ((22947312639 : ℝ) / 10000000000) ((573682821 : ℝ) / 250000000) ((12402211769 : ℝ) / 1250000000) ((99217694173 : ℝ) / 10000000000) := by row
lemma row_20389 : Row 20389 ((2556915508279 : ℝ) / 1000000000000) ((2556915510579 : ℝ) / 1000000000000) ((22948301731 : ℝ) / 10000000000) ((5737075483 : ℝ) / 2500000000) ((99227508177 : ℝ) / 10000000000) ((49613754099 : ℝ) / 5000000000) := by row
lemma row_20393 : Row 20393 ((2556964554333 : ℝ) / 1000000000000) ((1278482278317 : ℝ) / 500000000000) ((22948499421 : ℝ) / 10000000000) ((11474249811 : ℝ) / 5000000000) ((49614734913 : ℝ) / 5000000000) ((99229469847 : ℝ) / 10000000000) := by row
lemma row_20399 : Row 20399 ((2557013590767 : ℝ) / 1000000000000) ((2557013593069 : ℝ) / 1000000000000) ((5737198969 : ℝ) / 2500000000) ((22948796077 : ℝ) / 10000000000) ((4961620579 : ℝ) / 500000000) ((99232411601 : ℝ) / 10000000000) := by row
lemma row_20407 : Row 20407 ((2557062612777 : ℝ) / 1000000000000) ((63926565377 : ℝ) / 25000000000) ((22949191001 : ℝ) / 10000000000) ((11474595601 : ℝ) / 5000000000) ((24809083143 : ℝ) / 2500000000) ((99236332593 : ℝ) / 10000000000) := by row
lemma row_20411 : Row 20411 ((255711161557 : ℝ) / 100000000000) ((1278555808937 : ℝ) / 500000000000) ((22949388499 : ℝ) / 10000000000) ((229493887 : ℝ) / 100000000) ((99238292491 : ℝ) / 10000000000) ((3101196641 : ℝ) / 312500000) := by row
lemma row_20431 : Row 20431 ((2557160608759 : ℝ) / 1000000000000) ((319645076383 : ℝ) / 125000000000) ((2868796919 : ℝ) / 1250000000) ((22950375553 : ℝ) / 10000000000) ((24812021583 : ℝ) / 2500000000) ((99248086353 : ℝ) / 10000000000) := by row
lemma row_20441 : Row 20441 ((2557209553989 : ℝ) / 1000000000000) ((511441911259 : ℝ) / 200000000000) ((22950868379 : ℝ) / 10000000000) ((1147543429 : ℝ) / 500000000) ((99252979657 : ℝ) / 10000000000) ((49626489839 : ℝ) / 5000000000) := by row
lemma row_20443 : Row 20443 ((1278629237637 : ℝ) / 500000000000) ((2557258477581 : ℝ) / 1000000000000) ((22950966953 : ℝ) / 10000000000) ((11475483577 : ℝ) / 5000000000) ((19850791607 : ℝ) / 2000000000) ((12406744757 : ℝ) / 1250000000) := by row
lemma row_20477 : Row 20477 ((2557307391773 : ℝ) / 1000000000000) ((2557307394081 : ℝ) / 1000000000000) ((22952641083 : ℝ) / 10000000000) ((5738160321 : ℝ) / 2500000000) ((9927057583 : ℝ) / 1000000000) ((99270575851 : ℝ) / 10000000000) := by row
lemma row_20479 : Row 20479 ((2557356227051 : ℝ) / 1000000000000) ((31966952867 : ℝ) / 12500000000) ((11476369733 : ℝ) / 5000000000) ((22952739667 : ℝ) / 10000000000) ((12408944061 : ℝ) / 1250000000) ((99271552509 : ℝ) / 10000000000) := by row
lemma row_20483 : Row 20483 ((63935126439 : ℝ) / 25000000000) ((255740505987 : ℝ) / 100000000000) ((114764681 : ℝ) / 50000000) ((22952936401 : ℝ) / 10000000000) ((49636752759 : ℝ) / 5000000000) ((99273505539 : ℝ) / 10000000000) := by row
lemma row_20507 : Row 20507 ((2557453878533 : ℝ) / 1000000000000) ((639363470211 : ℝ) / 250000000000) ((11477057859 : ℝ) / 5000000000) ((22954115919 : ℝ) / 10000000000) ((24821303923 : ℝ) / 2500000000) ((99285215713 : ℝ) / 10000000000) := by row
lemma row_20509 : Row 20509 ((2557502642369 : ℝ) / 1000000000000) ((2557502644681 : ℝ) / 1000000000000) ((11477106971 : ℝ) / 5000000000) ((22954214143 : ℝ) / 10000000000) ((99286190921 : ℝ) / 10000000000) ((49643095471 : ℝ) / 5000000000) := by row
lemma row_20521 : Row 20521 ((51151028029 : ℝ) / 20000000000) ((2557551403763 : ℝ) / 1000000000000) ((5738700767 : ℝ) / 2500000000) ((22954803269 : ℝ) / 10000000000) ((992920403 : ℝ) / 100000000) ((99292040321 : ℝ) / 10000000000) := by row
lemma row_20533 : Row 20533 ((1278800066009 : ℝ) / 500000000000) ((639400033583 : ℝ) / 250000000000) ((4591078363 : ℝ) / 2000000000) ((1434712001 : ℝ) / 625000000) ((99297886259 : ℝ) / 10000000000) ((2482447157 : ℝ) / 250000000) := by row
lemma row_20543 : Row 20543 ((2557648834107 : ℝ) / 1000000000000) ((1278824418211 : ℝ) / 500000000000) ((5738970537 : ℝ) / 2500000000) ((22955882349 : ℝ) / 10000000000) ((49651377641 : ℝ) / 5000000000) ((99302755303 : ℝ) / 10000000000) := by row
lemma row_20549 : Row 20549 ((319712189061 : ℝ) / 125000000000) ((639424378701 : ℝ) / 250000000000) ((11478088111 : ℝ) / 5000000000) ((22956176423 : ℝ) / 10000000000) ((99305675559 : ℝ) / 10000000000) ((4965283779 : ℝ) / 500000000) := by row
lemma row_20551 : Row 20551 ((159859136041 : ℝ) / 62500000000) ((2557746178973 : ℝ) / 1000000000000) ((918250969 : ℝ) / 400000000) ((11478137213 : ℝ) / 5000000000) ((19861329759 : ℝ) / 2000000000) ((6206665551 : ℝ) / 625000000) := by row
lemma row_20563 : Row 20563 ((319724354511 : ℝ) / 125000000000) ((1278897419203 : ℝ) / 500000000000) ((11478431013 : ℝ) / 5000000000) ((22956862227 : ℝ) / 10000000000) ((99312486223 : ℝ) / 10000000000) ((24828121561 : ℝ) / 2500000000) := by row
lemma row_20593 : Row 20593 ((639460866781 : ℝ) / 250000000000) ((2557843469443 : ℝ) / 1000000000000) ((22958329879 : ℝ) / 10000000000) ((143489563 : ℝ) / 62500000) ((49663532451 : ℝ) / 5000000000) ((99327064923 : ℝ) / 10000000000) := by row
lemma row_20599 : Row 20599 ((1278946013657 : ℝ) / 500000000000) ((1278946014817 : ℝ) / 500000000000) ((22958623167 : ℝ) / 10000000000) ((2869827921 : ℝ) / 1250000000) ((99329978089 : ℝ) / 10000000000) ((9932997811 : ℝ) / 1000000000) := by row
lemma row_20611 : Row 20611 ((2557940573359 : ℝ) / 1000000000000) ((7993564299 : ℝ) / 3125000000) ((22959209461 : ℝ) / 10000000000) ((11479604831 : ℝ) / 5000000000) ((49667900959 : ℝ) / 5000000000) ((99335801939 : ℝ) / 10000000000) := by row
lemma row_20627 : Row 20627 ((127899454557 : ℝ) / 50000000000) ((1278994546731 : ℝ) / 500000000000) ((22959990603 : ℝ) / 10000000000) ((5739997701 : ℝ) / 2500000000) ((99343561751 : ℝ) / 10000000000) ((24835890443 : ℝ) / 2500000000) := by row
lemma row_20639 : Row 20639 ((2558037571287 : ℝ) / 1000000000000) ((255803757361 : ℝ) / 100000000000) ((22960576021 : ℝ) / 10000000000) ((11480288111 : ℝ) / 5000000000) ((49674688839 : ℝ) / 5000000000) ((99349377699 : ℝ) / 10000000000) := by row
lemma row_20641 : Row 20641 ((1279043011623 : ℝ) / 500000000000) ((255808602557 : ℝ) / 100000000000) ((11480336777 : ℝ) / 5000000000) ((4592134751 : ℝ) / 2000000000) ((9935034667 : ℝ) / 1000000000) ((99350346691 : ℝ) / 10000000000) := by row
lemma row_20663 : Row 20663 ((2558134470511 : ℝ) / 1000000000000) ((639533618209 : ℝ) / 250000000000) ((4592349147 : ℝ) / 2000000000) ((1435109121 : ℝ) / 625000000) ((3105031231 : ℝ) / 312500000) ((99360999413 : ℝ) / 10000000000) := by row
lemma row_20681 : Row 20681 ((1279091433097 : ℝ) / 500000000000) ((63954571713 : ℝ) / 25000000000) ((22962622039 : ℝ) / 10000000000) ((143516389 : ℝ) / 62500000) ((99369706823 : ℝ) / 10000000000) ((24842426711 : ℝ) / 2500000000) := by row
lemma row_20693 : Row 20693 ((511646243951 : ℝ) / 200000000000) ((1279115611041 : ℝ) / 500000000000) ((1435200361 : ℝ) / 625000000) ((22963205977 : ℝ) / 10000000000) ((6210969223 : ℝ) / 625000000) ((99375507589 : ℝ) / 10000000000) := by row
lemma row_20707 : Row 20707 ((102331181811 : ℝ) / 40000000000) ((2558279547603 : ℝ) / 1000000000000) ((5740971583 : ℝ) / 2500000000) ((22963886533 : ℝ) / 10000000000) ((99382270853 : ℝ) / 10000000000) ((49691135437 : ℝ) / 5000000000) := by row
lemma row_20717 : Row 20717 ((1279163919061 : ℝ) / 500000000000) ((2558327840451 : ℝ) / 1000000000000) ((22964372133 : ℝ) / 10000000000) ((11482186167 : ℝ) / 5000000000) ((24846774743 : ℝ) / 2500000000) ((99387098993 : ℝ) / 10000000000) := by row
lemma row_20719 : Row 20719 ((2558376107659 : ℝ) / 1000000000000) ((2558376109989 : ℝ) / 1000000000000) ((11482234631 : ℝ) / 5000000000) ((22964469463 : ℝ) / 10000000000) ((24847016079 : ℝ) / 2500000000) ((99388064337 : ℝ) / 10000000000) := by row
lemma row_20731 : Row 20731 ((319803046567 : ℝ) / 125000000000) ((2558424374867 : ℝ) / 1000000000000) ((22965051821 : ℝ) / 10000000000) ((11482526011 : ℝ) / 5000000000) ((3975754177 : ℝ) / 400000000) ((49696927223 : ℝ) / 5000000000) := by row
lemma row_20743 : Row 20743 ((102338904379 : ℝ) / 40000000000) ((2558472611807 : ℝ) / 1000000000000) ((22965634009 : ℝ) / 10000000000) ((2296563421 : ℝ) / 1000000000) ((99399641183 : ℝ) / 10000000000) ((24849910301 : ℝ) / 2500000000) := by row
lemma row_20747 : Row 20747 ((2558520818509 : ℝ) / 1000000000000) ((1279260410421 : ℝ) / 500000000000) ((22965827989 : ℝ) / 10000000000) ((2296582819 : ℝ) / 1000000000) ((49700784679 : ℝ) / 5000000000) ((99401569379 : ℝ) / 10000000000) := by row
lemma row_20749 : Row 20749 ((319821127281 : ℝ) / 125000000000) ((1279284510291 : ℝ) / 500000000000) ((5741481241 : ℝ) / 2500000000) ((4593185033 : ℝ) / 2000000000) ((99402533307 : ℝ) / 10000000000) ((6212658333 : ℝ) / 625000000) := by row
lemma row_20753 : Row 20753 ((2558617213341 : ℝ) / 1000000000000) ((639654303919 : ℝ) / 250000000000) ((11483059441 : ℝ) / 5000000000) ((22966119083 : ℝ) / 10000000000) ((3976178437 : ℝ) / 400000000) ((49702230473 : ℝ) / 5000000000) := by row
lemma row_20759 : Row 20759 ((511733079829 : ℝ) / 200000000000) ((2558665401481 : ℝ) / 1000000000000) ((22966409683 : ℝ) / 10000000000) ((5741602471 : ℝ) / 2500000000) ((19881470331 : ℝ) / 2000000000) ((24851837919 : ℝ) / 2500000000) := by row
lemma row_20771 : Row 20771 ((1279356785511 : ℝ) / 500000000000) ((2558713573359 : ℝ) / 1000000000000) ((22966991007 : ℝ) / 10000000000) ((2870873901 : ℝ) / 1250000000) ((9941313061 : ℝ) / 1000000000) ((99413130631 : ℝ) / 10000000000) := by row
lemma row_20773 : Row 20773 ((639690428767 : ℝ) / 250000000000) ((1279380858703 : ℝ) / 500000000000) ((11483543929 : ℝ) / 5000000000) ((22967088059 : ℝ) / 10000000000) ((19882818689 : ℝ) / 2000000000) ((49707046733 : ℝ) / 5000000000) := by row
lemma row_20789 : Row 20789 ((2558809854479 : ℝ) / 1000000000000) ((1279404928409 : ℝ) / 500000000000) ((229678623 : ℝ) / 100000000) ((22967862501 : ℝ) / 10000000000) ((49710896393 : ℝ) / 5000000000) ((99421792807 : ℝ) / 10000000000) := by row
lemma row_20807 : Row 20807 ((63971448921 : ℝ) / 25000000000) ((127942897959 : ℝ) / 50000000000) ((22968732763 : ℝ) / 10000000000) ((5742183241 : ℝ) / 2500000000) ((19886089493 : ℝ) / 2000000000) ((49715223743 : ℝ) / 5000000000) := by row
lemma row_20809 : Row 20809 ((639726504397 : ℝ) / 250000000000) ((2558906019929 : ℝ) / 1000000000000) ((2296882943 : ℝ) / 1000000000) ((22968829631 : ℝ) / 10000000000) ((49715704317 : ℝ) / 5000000000) ((19886281731 : ℝ) / 2000000000) := by row
lemma row_20849 : Row 20849 ((2558954073717 : ℝ) / 1000000000000) ((2558954076059 : ℝ) / 1000000000000) ((11485380313 : ℝ) / 5000000000) ((22970760827 : ℝ) / 10000000000) ((49725306317 : ℝ) / 5000000000) ((19890122531 : ℝ) / 2000000000) := by row
lemma row_20857 : Row 20857 ((159937627353 : ℝ) / 62500000000) ((2559002039991 : ℝ) / 1000000000000) ((183769171 : ℝ) / 80000000) ((1435696661 : ℝ) / 625000000) ((24863612253 : ℝ) / 2500000000) ((99454449033 : ℝ) / 10000000000) := by row
lemma row_20873 : Row 20873 ((2559049983181 : ℝ) / 1000000000000) ((102361999421 : ℝ) / 40000000000) ((11485958693 : ℝ) / 5000000000) ((22971917587 : ℝ) / 10000000000) ((99462117357 : ℝ) / 10000000000) ((49731058689 : ℝ) / 5000000000) := by row
lemma row_20879 : Row 20879 ((1279548945981 : ℝ) / 500000000000) ((2559097894307 : ℝ) / 1000000000000) ((5743051587 : ℝ) / 2500000000) ((22972206549 : ℝ) / 10000000000) ((99464991471 : ℝ) / 10000000000) ((24866247873 : ℝ) / 2500000000) := by row
lemma row_20887 : Row 20887 ((79973305843 : ℝ) / 31250000000) ((1279572894661 : ℝ) / 500000000000) ((179473371 : ℝ) / 78125000) ((22972591689 : ℝ) / 10000000000) ((49734411169 : ℝ) / 5000000000) ((99468822359 : ℝ) / 10000000000) := by row
lemma row_20897 : Row 20897 ((511838732729 : ℝ) / 200000000000) ((319899208249 : ℝ) / 125000000000) ((5743268171 : ℝ) / 2500000000) ((4594614577 : ℝ) / 2000000000) ((99473608859 : ℝ) / 10000000000) ((1243420111 : ℝ) / 125000000) := by row
lemma row_20899 : Row 20899 ((2559241517403 : ℝ) / 1000000000000) ((2559241519751 : ℝ) / 1000000000000) ((22973168893 : ℝ) / 10000000000) ((11486584547 : ℝ) / 5000000000) ((99474565889 : ℝ) / 10000000000) ((9947456591 : ℝ) / 1000000000) := by row
lemma row_20903 : Row 20903 ((1279644683291 : ℝ) / 500000000000) ((2559289368931 : ℝ) / 1000000000000) ((22973361281 : ℝ) / 10000000000) ((11486680741 : ℝ) / 5000000000) ((99476479673 : ℝ) / 10000000000) ((49738239847 : ℝ) / 5000000000) := by row
lemma row_20921 : Row 20921 ((639834301651 : ℝ) / 250000000000) ((1279668604477 : ℝ) / 500000000000) ((22974226523 : ℝ) / 10000000000) ((5743556681 : ℝ) / 2500000000) ((99485087171 : ℝ) / 10000000000) ((12435635899 : ℝ) / 1250000000) := by row
lemma row_20929 : Row 20929 ((1279692502733 : ℝ) / 500000000000) ((2559385007817 : ℝ) / 1000000000000) ((5743652703 : ℝ) / 2500000000) ((22974611013 : ℝ) / 10000000000) ((99488910349 : ℝ) / 10000000000) ((9948891037 : ℝ) / 1000000000) := by row
lemma row_20939 : Row 20939 ((2559432786057 : ℝ) / 1000000000000) ((2559432788409 : ℝ) / 1000000000000) ((22975090947 : ℝ) / 10000000000) ((5743772787 : ℝ) / 2500000000) ((99493687267 : ℝ) / 10000000000) ((12436710911 : ℝ) / 1250000000) := by row
lemma row_20947 : Row 20947 ((2559480543829 : ℝ) / 1000000000000) ((1279740273091 : ℝ) / 500000000000) ((2871934359 : ℝ) / 1250000000) ((22975475073 : ℝ) / 10000000000) ((2487437679 : ℝ) / 250000000) ((99497507181 : ℝ) / 10000000000) := by row
lemma row_20959 : Row 20959 ((1279764141681 : ℝ) / 500000000000) ((639882071429 : ℝ) / 250000000000) ((22976050459 : ℝ) / 10000000000) ((1148802533 : ℝ) / 500000000) ((99503234263 : ℝ) / 10000000000) ((24875808571 : ℝ) / 2500000000) := by row
lemma row_20963 : Row 20963 ((1279787997781 : ℝ) / 500000000000) ((2559575997917 : ℝ) / 1000000000000) ((71800757 : ℝ) / 31250000) ((22976242441 : ℝ) / 10000000000) ((99505142569 : ℝ) / 10000000000) ((9950514259 : ℝ) / 1000000000) := by row
lemma row_20981 : Row 20981 ((2559623698657 : ℝ) / 1000000000000) ((2559623701013 : ℝ) / 1000000000000) ((22977104759 : ℝ) / 10000000000) ((71803453 : ℝ) / 31250000) ((49756862721 : ℝ) / 5000000000) ((99513725463 : ℝ) / 10000000000) := by row
lemma row_20983 : Row 20983 ((2559671360827 : ℝ) / 1000000000000) ((159979460199 : ℝ) / 62500000000) ((718037517 : ℝ) / 312500000) ((4595440149 : ℝ) / 2000000000) ((1243933483 : ℝ) / 125000000) ((99514678661 : ℝ) / 10000000000) := by row
lemma row_21001 : Row 21001 ((1279859509227 : ℝ) / 500000000000) ((639929755203 : ℝ) / 250000000000) ((11489031079 : ℝ) / 5000000000) ((22978062359 : ℝ) / 10000000000) ((12440406667 : ℝ) / 1250000000) ((99523253357 : ℝ) / 10000000000) := by row
lemma row_21011 : Row 21011 ((1279883317617 : ℝ) / 500000000000) ((2559766637593 : ℝ) / 1000000000000) ((22978540481 : ℝ) / 10000000000) ((11489270341 : ℝ) / 5000000000) ((2488200347 : ℝ) / 250000000) ((99528013901 : ℝ) / 10000000000) := by row
lemma row_21013 : Row 21013 ((2559814229351 : ℝ) / 1000000000000) ((2559814231711 : ℝ) / 1000000000000) ((5744659029 : ℝ) / 2500000000) ((22978636317 : ℝ) / 10000000000) ((99528965717 : ℝ) / 10000000000) ((49764482869 : ℝ) / 5000000000) := by row
lemma row_21017 : Row 21017 ((1279930909469 : ℝ) / 500000000000) ((2559861821299 : ℝ) / 1000000000000) ((4595765471 : ℝ) / 2000000000) ((5744706889 : ℝ) / 2500000000) ((155516983 : ℝ) / 15625000) ((99530869141 : ℝ) / 10000000000) := by row
lemma row_21019 : Row 21019 ((639977349867 : ℝ) / 250000000000) ((255990940183 : ℝ) / 100000000000) ((287236537 : ℝ) / 125000000) ((22978923161 : ℝ) / 10000000000) ((19906364137 : ℝ) / 2000000000) ((49765910353 : ℝ) / 5000000000) := by row
lemma row_21023 : Row 21023 ((255995697547 : ℝ) / 100000000000) ((2559956977833 : ℝ) / 1000000000000) ((22979114139 : ℝ) / 10000000000) ((1148955717 : ℝ) / 500000000) ((12441715443 : ℝ) / 1250000000) ((19906744713 : ℝ) / 2000000000) := by row
lemma row_21031 : Row 21031 ((128000227121 : ℝ) / 50000000000) ((160000284049 : ℝ) / 62500000000) ((22979496377 : ℝ) / 10000000000) ((11489748289 : ℝ) / 5000000000) ((6221095511 : ℝ) / 625000000) ((99537528197 : ℝ) / 10000000000) := by row
lemma row_21059 : Row 21059 ((640013022819 : ℝ) / 250000000000) ((2560052093641 : ℝ) / 1000000000000) ((2872604119 : ℝ) / 1250000000) ((22980833153 : ℝ) / 10000000000) ((99550833001 : ℝ) / 10000000000) ((49775416511 : ℝ) / 5000000000) := by row
lemma row_21061 : Row 21061 ((2560099576911 : ℝ) / 1000000000000) ((2560099579277 : ℝ) / 1000000000000) ((22980928347 : ℝ) / 10000000000) ((5745232137 : ℝ) / 2500000000) ((99551782669 : ℝ) / 10000000000) ((9955178269 : ℝ) / 1000000000) := by row
lemma row_21067 : Row 21067 ((2560147058037 : ℝ) / 1000000000000) ((640036765101 : ℝ) / 250000000000) ((22981214471 : ℝ) / 10000000000) ((1436325917 : ℝ) / 625000000) ((99554631131 : ℝ) / 10000000000) ((6222164447 : ℝ) / 625000000) := by row
lemma row_21089 : Row 21089 ((64004863141 : ℝ) / 25000000000) ((320024316001 : ℝ) / 125000000000) ((5745565707 : ℝ) / 2500000000) ((22982263029 : ℝ) / 10000000000) ((19913013711 : ℝ) / 2000000000) ((3111408393 : ℝ) / 312500000) := by row
lemma row_21101 : Row 21101 ((102409677749 : ℝ) / 40000000000) ((1280120973047 : ℝ) / 500000000000) ((2872854269 : ℝ) / 1250000000) ((22982834353 : ℝ) / 10000000000) ((99570757107 : ℝ) / 10000000000) ((12446344641 : ℝ) / 1250000000) := by row
lemma row_21107 : Row 21107 ((2560289334843 : ℝ) / 1000000000000) ((2560289337213 : ℝ) / 1000000000000) ((71822249 : ℝ) / 31250000) ((22983119881 : ℝ) / 10000000000) ((9957360017 : ℝ) / 1000000000) ((99573600191 : ℝ) / 10000000000) := by row
lemma row_21121 : Row 21121 ((256033671249 : ℝ) / 100000000000) ((2560336714861 : ℝ) / 1000000000000) ((5745946391 : ℝ) / 2500000000) ((4596757153 : ℝ) / 2000000000) ((99580230841 : ℝ) / 10000000000) ((49790115431 : ℝ) / 5000000000) := by row
lemma row_21139 : Row 21139 ((2560384058733 : ℝ) / 1000000000000) ((512076812221 : ℝ) / 200000000000) ((5746160247 : ℝ) / 2500000000) ((22984641189 : ℝ) / 10000000000) ((3112148423 : ℝ) / 312500000) ((99588749557 : ℝ) / 10000000000) := by row
lemma row_21143 : Row 21143 ((128021568233 : ℝ) / 50000000000) ((2560431367033 : ℝ) / 1000000000000) ((22984830973 : ℝ) / 10000000000) ((11492415587 : ℝ) / 5000000000) ((49795320797 : ℝ) / 5000000000) ((19918128323 : ℝ) / 2000000000) := by row
lemma row_21149 : Row 21149 ((2560478661637 : ℝ) / 1000000000000) ((2560478664011 : ℝ) / 1000000000000) ((22985115877 : ℝ) / 10000000000) ((11492558039 : ℝ) / 5000000000) ((9959347901 : ℝ) / 1000000000) ((99593479031 : ℝ) / 10000000000) := by row
lemma row_21157 : Row 21157 ((640131486299 : ℝ) / 250000000000) ((2560525947571 : ℝ) / 1000000000000) ((22985495611 : ℝ) / 10000000000) ((5746373953 : ℝ) / 2500000000) ((99597260979 : ℝ) / 10000000000) ((99597261 : ℝ) / 10000000) := by row
lemma row_21163 : Row 21163 ((640143302719 : ℝ) / 250000000000) ((640143303313 : ℝ) / 250000000000) ((22985780307 : ℝ) / 10000000000) ((5746445127 : ℝ) / 2500000000) ((49800048259 : ℝ) / 5000000000) ((99600096539 : ℝ) / 10000000000) := by row
lemma row_21169 : Row 21169 ((512124092631 : ℝ) / 200000000000) ((640155116383 : ℝ) / 250000000000) ((4597212983 : ℝ) / 2000000000) ((5746516279 : ℝ) / 2500000000) ((99602931253 : ℝ) / 10000000000) ((49801465637 : ℝ) / 5000000000) := by row
lemma row_21179 : Row 21179 ((1280333851021 : ℝ) / 500000000000) ((128033385221 : ℝ) / 50000000000) ((2873317383 : ℝ) / 1250000000) ((4597307853 : ℝ) / 2000000000) ((49803827013 : ℝ) / 5000000000) ((99607654047 : ℝ) / 10000000000) := by row
lemma row_21187 : Row 21187 ((80022341207 : ℝ) / 31250000000) ((2560714921003 : ℝ) / 1000000000000) ((4597383641 : ℝ) / 2000000000) ((11493459203 : ℝ) / 5000000000) ((1245142883 : ℝ) / 125000000) ((99611430661 : ℝ) / 10000000000) := by row
lemma row_21191 : Row 21191 ((2560762117377 : ℝ) / 1000000000000) ((2560762119757 : ℝ) / 1000000000000) ((22987107717 : ℝ) / 10000000000) ((11493553959 : ℝ) / 5000000000) ((24903329603 : ℝ) / 2500000000) ((99613318433 : ℝ) / 10000000000) := by row
lemma row_21193 : Row 21193 ((2560809307221 : ℝ) / 1000000000000) ((1280404654801 : ℝ) / 500000000000) ((11493601229 : ℝ) / 5000000000) ((22987202659 : ℝ) / 10000000000) ((24903565541 : ℝ) / 2500000000) ((19922852437 : ℝ) / 2000000000) := by row
lemma row_21211 : Row 21211 ((640214123153 : ℝ) / 250000000000) ((1280428247497 : ℝ) / 500000000000) ((11494027343 : ℝ) / 5000000000) ((22988054887 : ℝ) / 10000000000) ((9962275193 : ℝ) / 1000000000) ((99622751951 : ℝ) / 10000000000) := by row
lemma row_21221 : Row 21221 ((2560903637961 : ℝ) / 1000000000000) ((320112955043 : ℝ) / 125000000000) ((11494263901 : ℝ) / 5000000000) ((22988528003 : ℝ) / 10000000000) ((49813732677 : ℝ) / 5000000000) ((797019723 : ℝ) / 80000000) := by row
lemma row_21227 : Row 21227 ((2560950761093 : ℝ) / 1000000000000) ((2560950763477 : ℝ) / 1000000000000) ((11494405777 : ℝ) / 5000000000) ((4597762351 : ℝ) / 2000000000) ((49815146171 : ℝ) / 5000000000) ((99630292363 : ℝ) / 10000000000) := by row
lemma row_21247 : Row 21247 ((512199574181 : ℝ) / 200000000000) ((256099787329 : ℝ) / 100000000000) ((22989756757 : ℝ) / 10000000000) ((11494878479 : ℝ) / 5000000000) ((99639709869 : ℝ) / 10000000000) ((9963970989 : ℝ) / 1000000000) := by row
lemma row_21269 : Row 21269 ((2561044936373 : ℝ) / 1000000000000) ((2561044938759 : ℝ) / 1000000000000) ((22990795349 : ℝ) / 10000000000) ((459815911 : ℝ) / 200000000) ((19930011783 : ℝ) / 2000000000) ((12456257367 : ℝ) / 1250000000) := by row
lemma row_21277 : Row 21277 ((2561091953157 : ℝ) / 1000000000000) ((320136494443 : ℝ) / 125000000000) ((11495586363 : ℝ) / 5000000000) ((22991172927 : ℝ) / 10000000000) ((1993076391 : ℝ) / 200000000) ((99653819571 : ℝ) / 10000000000) := by row
lemma row_21283 : Row 21283 ((320142369033 : ℝ) / 125000000000) ((640284738663 : ℝ) / 250000000000) ((22991455657 : ℝ) / 10000000000) ((11495727929 : ℝ) / 5000000000) ((99656639099 : ℝ) / 10000000000) ((1245707989 : ℝ) / 125000000) := by row
lemma row_21313 : Row 21313 ((2561185938121 : ℝ) / 1000000000000) ((256118594051 : ℝ) / 100000000000) ((22992868993 : ℝ) / 10000000000) ((11496434597 : ℝ) / 5000000000) ((99670724931 : ℝ) / 10000000000) ((12458840619 : ℝ) / 1250000000) := by row
lemma row_21317 : Row 21317 ((2561232857841 : ℝ) / 1000000000000) ((2561232860231 : ℝ) / 1000000000000) ((22993057273 : ℝ) / 10000000000) ((11496528737 : ℝ) / 5000000000) ((12459075193 : ℝ) / 1250000000) ((19934520313 : ℝ) / 2000000000) := by row
lemma row_21319 : Row 21319 ((2561279768757 : ℝ) / 1000000000000) ((640319942787 : ℝ) / 250000000000) ((11496575699 : ℝ) / 5000000000) ((22993151599 : ℝ) / 10000000000) ((49836769859 : ℝ) / 5000000000) ((99673539739 : ℝ) / 10000000000) := by row
lemma row_21323 : Row 21323 ((320165834409 : ℝ) / 125000000000) ((80041458677 : ℝ) / 31250000000) ((22993339619 : ℝ) / 10000000000) ((1149666991 : ℝ) / 500000000) ((99675415803 : ℝ) / 10000000000) ((6229713489 : ℝ) / 625000000) := by row
lemma row_21341 : Row 21341 ((640343393247 : ℝ) / 250000000000) ((2561373575381 : ℝ) / 1000000000000) ((11497093067 : ℝ) / 5000000000) ((4598837267 : ℝ) / 2000000000) ((99683853831 : ℝ) / 10000000000) ((24920963463 : ℝ) / 2500000000) := by row
lemma row_21347 : Row 21347 ((640355107787 : ℝ) / 250000000000) ((1280710216771 : ℝ) / 500000000000) ((22994468131 : ℝ) / 10000000000) ((5748617083 : ℝ) / 2500000000) ((3987466597 : ℝ) / 400000000) ((49843332473 : ℝ) / 5000000000) := by row
lemma row_21377 : Row 21377 ((2561467276137 : ℝ) / 1000000000000) ((640366819633 : ℝ) / 250000000000) ((22995876809 : ℝ) / 10000000000) ((2299587701 : ℝ) / 1000000000) ((24925177139 : ℝ) / 2500000000) ((99700708577 : ℝ) / 10000000000) := by row
lemma row_21379 : Row 21379 ((512302811077 : ℝ) / 200000000000) ((2561514057781 : ℝ) / 1000000000000) ((22995970643 : ℝ) / 10000000000) ((5748992711 : ℝ) / 2500000000) ((49850822049 : ℝ) / 5000000000) ((99701644119 : ℝ) / 10000000000) := by row
lemma row_21383 : Row 21383 ((2561560830257 : ℝ) / 1000000000000) ((1280780416327 : ℝ) / 500000000000) ((22996158283 : ℝ) / 10000000000) ((5749039621 : ℝ) / 2500000000) ((99703514917 : ℝ) / 10000000000) ((49851757469 : ℝ) / 5000000000) := by row
lemma row_21391 : Row 21391 ((2561607596379 : ℝ) / 1000000000000) ((2561607598777 : ℝ) / 1000000000000) ((2874566681 : ℝ) / 1250000000) ((22996533649 : ℝ) / 10000000000) ((24926813877 : ℝ) / 2500000000) ((99707255529 : ℝ) / 10000000000) := by row
lemma row_21397 : Row 21397 ((2561654345011 : ℝ) / 1000000000000) ((256165434741 : ℝ) / 100000000000) ((35932523 : ℝ) / 15625000) ((22996814921 : ℝ) / 10000000000) ((194746211 : ℝ) / 19531250) ((99710060053 : ℝ) / 10000000000) := by row
lemma row_21401 : Row 21401 ((1280850540267 : ℝ) / 500000000000) ((1280850541467 : ℝ) / 500000000000) ((11498501093 : ℝ) / 5000000000) ((22997002387 : ℝ) / 10000000000) ((49855964639 : ℝ) / 5000000000) ((99711929299 : ℝ) / 10000000000) := by row
lemma row_21407 : Row 21407 ((1280873903661 : ℝ) / 500000000000) ((2561747809723 : ℝ) / 1000000000000) ((22997283313 : ℝ) / 10000000000) ((11498641757 : ℝ) / 5000000000) ((99714732493 : ℝ) / 10000000000) ((49857366257 : ℝ) / 5000000000) := by row
lemma row_21419 : Row 21419 ((2561794521013 : ℝ) / 1000000000000) ((512358904683 : ℝ) / 200000000000) ((5749461327 : ℝ) / 2500000000) ((22997845509 : ℝ) / 10000000000) ((19944067313 : ℝ) / 2000000000) ((49860168293 : ℝ) / 5000000000) := by row
lemma row_21433 : Row 21433 ((2561841208533 : ℝ) / 1000000000000) ((320230151367 : ℝ) / 125000000000) ((22998500531 : ℝ) / 10000000000) ((5749625183 : ℝ) / 2500000000) ((99726870683 : ℝ) / 10000000000) ((6232929419 : ℝ) / 625000000) := by row
lemma row_21467 : Row 21467 ((2561887865557 : ℝ) / 1000000000000) ((2561887867961 : ℝ) / 1000000000000) ((5750022457 : ℝ) / 2500000000) ((23000090029 : ℝ) / 10000000000) ((49871360751 : ℝ) / 5000000000) ((99742721523 : ℝ) / 10000000000) := by row
lemma row_21481 : Row 21481 ((640483612171 : ℝ) / 250000000000) ((2561934451089 : ℝ) / 1000000000000) ((23000743439 : ℝ) / 10000000000) ((575018591 : ℝ) / 250000000) ((49874620507 : ℝ) / 5000000000) ((19949848207 : ℝ) / 2000000000) := by row
lemma row_21487 : Row 21487 ((2561981001451 : ℝ) / 1000000000000) ((2561981003857 : ℝ) / 1000000000000) ((4600204683 : ℝ) / 2000000000) ((179695497 : ℝ) / 78125000) ((9975203379 : ℝ) / 1000000000) ((99752033811 : ℝ) / 10000000000) := by row
lemma row_21491 : Row 21491 ((2562027541219 : ℝ) / 1000000000000) ((1281013771813 : ℝ) / 500000000000) ((11500605009 : ℝ) / 5000000000) ((23001210219 : ℝ) / 10000000000) ((12469236901 : ℝ) / 1250000000) ((99753895229 : ℝ) / 10000000000) := by row
lemma row_21493 : Row 21493 ((102482962893 : ℝ) / 40000000000) ((2562074074733 : ℝ) / 1000000000000) ((4600260661 : ℝ) / 2000000000) ((11500651753 : ℝ) / 5000000000) ((99754825787 : ℝ) / 10000000000) ((6234676613 : ℝ) / 625000000) := by row
lemma row_21499 : Row 21499 ((2562120599101 : ℝ) / 1000000000000) ((256212060151 : ℝ) / 100000000000) ((23001583109 : ℝ) / 10000000000) ((2300158331 : ℝ) / 1000000000) ((24939404251 : ℝ) / 2500000000) ((3990304681 : ℝ) / 400000000) := by row
lemma row_21503 : Row 21503 ((640541778223 : ℝ) / 250000000000) ((1281083557651 : ℝ) / 500000000000) ((23001769597 : ℝ) / 10000000000) ((11500884899 : ℝ) / 5000000000) ((49879738691 : ℝ) / 5000000000) ((99759477403 : ℝ) / 10000000000) := by row
lemma row_21517 : Row 21517 ((256221361803 : ℝ) / 100000000000) ((2562213620441 : ℝ) / 1000000000000) ((4600484401 : ℝ) / 2000000000) ((11501211103 : ℝ) / 5000000000) ((99765985983 : ℝ) / 10000000000) ((24941496501 : ℝ) / 2500000000) := by row
lemma row_21521 : Row 21521 ((256226009291 : ℝ) / 100000000000) ((1281130047661 : ℝ) / 500000000000) ((23002608321 : ℝ) / 10000000000) ((11501304261 : ℝ) / 5000000000) ((19953568961 : ℝ) / 2000000000) ((49883922413 : ℝ) / 5000000000) := by row
lemma row_21523 : Row 21523 ((160144159947 : ℝ) / 62500000000) ((512461312313 : ℝ) / 200000000000) ((4600540293 : ℝ) / 2000000000) ((11501350833 : ℝ) / 5000000000) ((99768774087 : ℝ) / 10000000000) ((24942193527 : ℝ) / 2500000000) := by row
lemma row_21529 : Row 21529 ((640588255269 : ℝ) / 250000000000) ((256235302349 : ℝ) / 100000000000) ((575074521 : ℝ) / 250000000) ((23002981041 : ℝ) / 10000000000) ((49885780707 : ℝ) / 5000000000) ((19954312287 : ℝ) / 2000000000) := by row
lemma row_21557 : Row 21557 ((2562399470051 : ℝ) / 1000000000000) ((1281199736233 : ℝ) / 500000000000) ((23004283457 : ℝ) / 10000000000) ((11502141829 : ℝ) / 5000000000) ((99784558677 : ℝ) / 10000000000) ((49892279349 : ℝ) / 5000000000) := by row
lemma row_21559 : Row 21559 ((512489171739 : ℝ) / 200000000000) ((2562445861111 : ℝ) / 1000000000000) ((2300437643 : ℝ) / 1000000000) ((23004376631 : ℝ) / 10000000000) ((99785486407 : ℝ) / 10000000000) ((24946371607 : ℝ) / 2500000000) := by row
lemma row_21563 : Row 21563 ((512498448607 : ℝ) / 200000000000) ((640623061363 : ℝ) / 250000000000) ((23004562347 : ℝ) / 10000000000) ((5751140637 : ℝ) / 2500000000) ((99787341609 : ℝ) / 10000000000) ((9978734163 : ℝ) / 1000000000) := by row
lemma row_21569 : Row 21569 ((2562538618771 : ℝ) / 1000000000000) ((2562538621189 : ℝ) / 1000000000000) ((359450643 : ℝ) / 156250000) ((23004841353 : ℝ) / 10000000000) ((49895061883 : ℝ) / 5000000000) ((99790123787 : ℝ) / 10000000000) := by row
lemma row_21577 : Row 21577 ((1281292490803 : ℝ) / 500000000000) ((102503399361 : ℝ) / 40000000000) ((23005212759 : ℝ) / 10000000000) ((143782581 : ℝ) / 62500000) ((19958766421 : ℝ) / 2000000000) ((49896916063 : ℝ) / 5000000000) := by row
lemma row_21587 : Row 21587 ((2562631327251 : ℝ) / 1000000000000) ((2562631329671 : ℝ) / 1000000000000) ((4601135411 : ℝ) / 2000000000) ((2875709657 : ℝ) / 1250000000) ((24949616399 : ℝ) / 2500000000) ((99798465617 : ℝ) / 10000000000) := by row
lemma row_21589 : Row 21589 ((2562677651427 : ℝ) / 1000000000000) ((320334706731 : ℝ) / 125000000000) ((4601153977 : ℝ) / 2000000000) ((11502885043 : ℝ) / 5000000000) ((24949848009 : ℝ) / 2500000000) ((99799392057 : ℝ) / 10000000000) := by row
lemma row_21599 : Row 21599 ((160170248207 : ℝ) / 62500000000) ((1281361986867 : ℝ) / 500000000000) ((23006233897 : ℝ) / 10000000000) ((11503117049 : ℝ) / 5000000000) ((99804022953 : ℝ) / 10000000000) ((49902011487 : ℝ) / 5000000000) := by row
lemma row_21601 : Row 21601 ((2562770269751 : ℝ) / 1000000000000) ((1281385136087 : ℝ) / 500000000000) ((23006326671 : ℝ) / 10000000000) ((2875790859 : ℝ) / 1250000000) ((49902474439 : ℝ) / 5000000000) ((99804948899 : ℝ) / 10000000000) := by row
lemma row_21611 : Row 21611 ((40044008811 : ℝ) / 15625000000) ((320352070791 : ℝ) / 125000000000) ((23006790399 : ℝ) / 10000000000) ((115033953 : ℝ) / 50000000) ((99809577223 : ℝ) / 10000000000) ((24952394311 : ℝ) / 2500000000) := by row
lemma row_21613 : Row 21613 ((512572567327 : ℝ) / 200000000000) ((128143141953 : ℝ) / 50000000000) ((23006883117 : ℝ) / 10000000000) ((11503441659 : ℝ) / 5000000000) ((49905251317 : ℝ) / 5000000000) ((19962100531 : ℝ) / 2000000000) := by row
lemma row_21617 : Row 21617 ((640727276271 : ℝ) / 250000000000) ((256290910751 : ℝ) / 100000000000) ((23007068523 : ℝ) / 10000000000) ((5751767181 : ℝ) / 2500000000) ((99812353201 : ℝ) / 10000000000) ((49906176611 : ℝ) / 5000000000) := by row
lemma row_21647 : Row 21647 ((640738841243 : ℝ) / 250000000000) ((2562955367399 : ℝ) / 1000000000000) ((5752114467 : ℝ) / 2500000000) ((23008458069 : ℝ) / 10000000000) ((49913110773 : ℝ) / 5000000000) ((99826221567 : ℝ) / 10000000000) := by row
lemma row_21649 : Row 21649 ((2563001560749 : ℝ) / 1000000000000) ((2563001563177 : ℝ) / 1000000000000) ((1438034401 : ℝ) / 625000000) ((23008550617 : ℝ) / 10000000000) ((99827145419 : ℝ) / 10000000000) ((623919659 : ℝ) / 62500000) := by row
lemma row_21661 : Row 21661 ((2563047752259 : ℝ) / 1000000000000) ((40047621167 : ℝ) / 15625000000) ((4601821101 : ℝ) / 2000000000) ((11504552853 : ℝ) / 5000000000) ((19966537373 : ℝ) / 2000000000) ((49916343443 : ℝ) / 5000000000) := by row
lemma row_21673 : Row 21673 ((2563093918179 : ℝ) / 1000000000000) ((2563093920609 : ℝ) / 1000000000000) ((4601932051 : ℝ) / 2000000000) ((2876207557 : ℝ) / 1250000000) ((99838225241 : ℝ) / 10000000000) ((49919112631 : ℝ) / 5000000000) := by row
lemma row_21683 : Row 21683 ((2563140058537 : ℝ) / 1000000000000) ((320392507621 : ℝ) / 125000000000) ((23010122289 : ℝ) / 10000000000) ((2301012249 : ℝ) / 1000000000) ((99842838213 : ℝ) / 10000000000) ((49921419117 : ℝ) / 5000000000) := by row
lemma row_21701 : Row 21701 ((160199136101 : ℝ) / 62500000000) ((160199136253 : ℝ) / 62500000000) ((287636917 : ℝ) / 125000000) ((23010953561 : ℝ) / 10000000000) ((24962784051 : ℝ) / 2500000000) ((3994045449 : ℝ) / 400000000) := by row
lemma row_21713 : Row 21713 ((2563232258441 : ℝ) / 1000000000000) ((1281616130437 : ℝ) / 500000000000) ((11505753493 : ℝ) / 5000000000) ((23011507187 : ℝ) / 10000000000) ((49928332187 : ℝ) / 5000000000) ((19971332879 : ℝ) / 2000000000) := by row
lemma row_21727 : Row 21727 ((2563278313799 : ℝ) / 1000000000000) ((2563278316233 : ℝ) / 1000000000000) ((23012152457 : ℝ) / 10000000000) ((11506076329 : ℝ) / 5000000000) ((99863110047 : ℝ) / 10000000000) ((24965777517 : ℝ) / 2500000000) := by row
lemma row_21737 : Row 21737 ((2563324339481 : ℝ) / 1000000000000) ((640831085479 : ℝ) / 250000000000) ((5753153307 : ℝ) / 2500000000) ((23012613429 : ℝ) / 10000000000) ((24966927889 : ℝ) / 2500000000) ((99867711577 : ℝ) / 10000000000) := by row
lemma row_21739 : Row 21739 ((2563370343989 : ℝ) / 1000000000000) ((102534813857 : ℝ) / 40000000000) ((4602541071 : ℝ) / 2000000000) ((5753176389 : ℝ) / 2500000000) ((24967157901 : ℝ) / 2500000000) ((798949053 : ℝ) / 80000000) := by row
lemma row_21751 : Row 21751 ((512683268853 : ℝ) / 200000000000) ((1281708173351 : ℝ) / 500000000000) ((5753314479 : ℝ) / 2500000000) ((23013258117 : ℝ) / 10000000000) ((49937075057 : ℝ) / 5000000000) ((19974830027 : ℝ) / 2000000000) := by row
lemma row_21757 : Row 21757 ((1281731159581 : ℝ) / 500000000000) ((1602163951 : ℝ) / 625000000) ((23013534071 : ℝ) / 10000000000) ((359586473 : ℝ) / 156250000) ((24969227057 : ℝ) / 2500000000) ((99876908249 : ℝ) / 10000000000) := by row
lemma row_21767 : Row 21767 ((2563508281381 : ℝ) / 1000000000000) ((128175414191 : ℝ) / 50000000000) ((719187317 : ℝ) / 312500000) ((4602798869 : ℝ) / 2000000000) ((49940751697 : ℝ) / 5000000000) ((19976300683 : ℝ) / 2000000000) := by row
lemma row_21773 : Row 21773 ((640888555621 : ℝ) / 250000000000) ((640888556231 : ℝ) / 250000000000) ((920570803 : ℝ) / 400000000) ((5753567569 : ℝ) / 2500000000) ((2497106487 : ℝ) / 250000000) ((99884259501 : ℝ) / 10000000000) := by row
lemma row_21787 : Row 21787 ((2563600150927 : ℝ) / 1000000000000) ((320450019171 : ℝ) / 125000000000) ((23014913591 : ℝ) / 10000000000) ((89902007 : ℝ) / 39062500) ((24972671849 : ℝ) / 2500000000) ((99890687417 : ℝ) / 10000000000) := by row
lemma row_21799 : Row 21799 ((2563646049857 : ℝ) / 1000000000000) ((2563646052299 : ℝ) / 1000000000000) ((11507732407 : ℝ) / 5000000000) ((4603093003 : ℝ) / 2000000000) ((99896193751 : ℝ) / 10000000000) ((24974048443 : ℝ) / 2500000000) := by row
lemma row_21803 : Row 21803 ((8011537261 : ℝ) / 3125000000) ((2563691925963 : ℝ) / 1000000000000) ((23015648481 : ℝ) / 10000000000) ((11507824341 : ℝ) / 5000000000) ((99898028529 : ℝ) / 10000000000) ((1997960571 : ℝ) / 200000000) := by row
lemma row_21817 : Row 21817 ((2563737788767 : ℝ) / 1000000000000) ((2563737791211 : ℝ) / 1000000000000) ((23016291023 : ℝ) / 10000000000) ((2877036403 : ℝ) / 1250000000) ((99904447603 : ℝ) / 10000000000) ((12488055953 : ℝ) / 1250000000) := by row
lemma row_21821 : Row 21821 ((2563783624583 : ℝ) / 1000000000000) ((640945906757 : ℝ) / 250000000000) ((23016474523 : ℝ) / 10000000000) ((5754118681 : ℝ) / 2500000000) ((24976570217 : ℝ) / 2500000000) ((99906280889 : ℝ) / 10000000000) := by row
lemma row_21839 : Row 21839 ((640957362999 : ℝ) / 250000000000) ((1281914727221 : ℝ) / 500000000000) ((2877162477 : ℝ) / 1250000000) ((23017300017 : ℝ) / 10000000000) ((49957263201 : ℝ) / 5000000000) ((99914526423 : ℝ) / 10000000000) := by row
lemma row_21841 : Row 21841 ((1281937620819 : ℝ) / 500000000000) ((512775048817 : ℝ) / 200000000000) ((23017391469 : ℝ) / 10000000000) ((2301739167 : ℝ) / 1000000000) ((99915442153 : ℝ) / 10000000000) ((49957721087 : ℝ) / 5000000000) := by row
lemma row_21851 : Row 21851 ((2563921027087 : ℝ) / 1000000000000) ((512784205907 : ℝ) / 200000000000) ((4603569919 : ℝ) / 2000000000) ((5754462449 : ℝ) / 2500000000) ((1998400393 : ℝ) / 200000000) ((99920019671 : ℝ) / 10000000000) := by row
lemma row_21859 : Row 21859 ((1281983395791 : ℝ) / 500000000000) ((2563966794031 : ℝ) / 1000000000000) ((23018215931 : ℝ) / 10000000000) ((5754554033 : ℝ) / 2500000000) ((4996184007 : ℝ) / 500000000) ((99923680161 : ℝ) / 10000000000) := by row
lemma row_21863 : Row 21863 ((40062695927 : ℝ) / 15625000000) ((1282006270889 : ℝ) / 500000000000) ((23018399043 : ℝ) / 10000000000) ((5754599811 : ℝ) / 2500000000) ((49962754941 : ℝ) / 5000000000) ((99925509903 : ℝ) / 10000000000) := by row
lemma row_21871 : Row 21871 ((512811655741 : ℝ) / 200000000000) ((641014570289 : ℝ) / 250000000000) ((23018765157 : ℝ) / 10000000000) ((11509382679 : ℝ) / 5000000000) ((99929168363 : ℝ) / 10000000000) ((195174157 : ℝ) / 19531250) := by row
lemma row_21881 : Row 21881 ((2564104001351 : ℝ) / 1000000000000) ((2564104003803 : ℝ) / 1000000000000) ((23019222593 : ℝ) / 10000000000) ((11509611397 : ℝ) / 5000000000) ((99933739583 : ℝ) / 10000000000) ((24983434901 : ℝ) / 2500000000) := by row
lemma row_21893 : Row 21893 ((2564149703101 : ℝ) / 1000000000000) ((1282074852777 : ℝ) / 500000000000) ((5754942803 : ℝ) / 2500000000) ((23019771413 : ℝ) / 10000000000) ((9993922229 : ℝ) / 1000000000) ((99939222311 : ℝ) / 10000000000) := by row
lemma row_21911 : Row 21911 ((2564195379801 : ℝ) / 1000000000000) ((512839076451 : ℝ) / 200000000000) ((23020593521 : ℝ) / 10000000000) ((11510296861 : ℝ) / 5000000000) ((49973720359 : ℝ) / 5000000000) ((99947440739 : ℝ) / 10000000000) := by row
lemma row_21929 : Row 21929 ((2564241018977 : ℝ) / 1000000000000) ((320530127679 : ℝ) / 125000000000) ((23021415087 : ℝ) / 10000000000) ((2877676911 : ℝ) / 1250000000) ((99955652397 : ℝ) / 10000000000) ((49977826209 : ℝ) / 5000000000) := by row
lemma row_21937 : Row 21937 ((2564286620691 : ℝ) / 1000000000000) ((2564286623147 : ℝ) / 1000000000000) ((23021779989 : ℝ) / 10000000000) ((2302178019 : ℝ) / 1000000000) ((99959299869 : ℝ) / 10000000000) ((9995929989 : ℝ) / 1000000000) := by row
lemma row_21943 : Row 21943 ((102573288231 : ℝ) / 40000000000) ((320541526029 : ℝ) / 125000000000) ((2302205357 : ℝ) / 1000000000) ((23022053771 : ℝ) / 10000000000) ((499810173 : ℝ) / 50000000) ((99962034621 : ℝ) / 10000000000) := by row
lemma row_21961 : Row 21961 ((1282188889197 : ℝ) / 500000000000) ((641094445213 : ℝ) / 250000000000) ((11511436909 : ℝ) / 5000000000) ((23022874019 : ℝ) / 10000000000) ((99970234309 : ℝ) / 10000000000) ((9997023433 : ℝ) / 1000000000) := by row
lemma row_21977 : Row 21977 ((2564423313661 : ℝ) / 1000000000000) ((64110582903 : ℝ) / 25000000000) ((5755900577 : ℝ) / 2500000000) ((23023602509 : ℝ) / 10000000000) ((99977517299 : ℝ) / 10000000000) ((2499437933 : ℝ) / 250000000) := by row
lemma row_21991 : Row 21991 ((80139650493 : ℝ) / 31250000000) ((641117204559 : ℝ) / 250000000000) ((23024239257 : ℝ) / 10000000000) ((11512119729 : ℝ) / 5000000000) ((99983885567 : ℝ) / 10000000000) ((24995971397 : ℝ) / 2500000000) := by row
lemma row_21997 : Row 21997 ((641128572231 : ℝ) / 250000000000) ((512902858277 : ℝ) / 200000000000) ((23024512099 : ℝ) / 10000000000) ((230245123 : ℝ) / 100000000) ((6249163349 : ℝ) / 625000000) ((19997322721 : ℝ) / 2000000000) := by row
lemma row_22003 : Row 22003 ((641139937417 : ℝ) / 250000000000) ((256455975213 : ℝ) / 100000000000) ((23024784859 : ℝ) / 10000000000) ((1151239253 : ℝ) / 500000000) ((12498667607 : ℝ) / 1250000000) ((99989340877 : ℝ) / 10000000000) := by row
lemma row_22013 : Row 22013 ((512921039603 : ℝ) / 200000000000) ((1282302600239 : ℝ) / 500000000000) ((11512619639 : ℝ) / 5000000000) ((23025239479 : ℝ) / 10000000000) ((99993884659 : ℝ) / 10000000000) ((2499847117 : ℝ) / 250000000) := by row
lemma row_22027 : Row 22027 ((641162656429 : ℝ) / 250000000000) ((128232531409 : ℝ) / 50000000000) ((11512937541 : ℝ) / 5000000000) ((23025875283 : ℝ) / 10000000000) ((20000048503 : ℝ) / 2000000000) ((12500030317 : ℝ) / 1250000000) := by row


/-! ### The prime statements -/

/-- Lower bound at every prime `p ≤ 22027`. -/
theorem primeL : ∀ p : ℕ, p.Prime → p ≤ 22027 → ll (p : ℝ) + 0.26149722356 ≤ S p := by
  dispatch 3 22027 L

/-- Upper bound at the primes `q ≥ 7331` (the sharp branch arm). -/
theorem primeU : ∀ q : ℕ, q.Prime → 7331 ≤ q → q ≤ 22027 →
    S (q + 1) ≤ ll (q : ℝ) + 0.26149720871 + 1.614e-3 := by
  dispatch 7331 22027 U

/-- Upper bound at the small primes `q ≤ 398` (the crude branch arm). -/
theorem primeUc : ∀ q : ℕ, q.Prime → q ≤ 398 →
    S (q + 1) ≤ ll (q : ℝ) + 0.26149720871 + 1 := by
  dispatch 3 398 Uc


/-! ### The step-function bounds for all real `x ∈ [2, Real.exp 10]` -/

/-- **Mertens' theorem in the small range**, step-function half: for every real `2 ≤ x ≤ Real.exp 10`
the partial sum of `1/p` over the primes `p < ⌈x⌉` lies between
`log log x + M₀ - 2.964·10⁻⁶/log x` and `log log x + M₀ + 1.614·10⁻³`
(respectively `+ 1` when `log x ≤ 8.9`), provided `M₀ ∈ [0.26149720871, 0.26149722356]`. -/
theorem prime_recip_bounds (M0 : ℝ) (hlo : 0.26149720871 ≤ M0) (hhi : M0 ≤ 0.26149722356) :
    ∀ x : ℝ, 2 ≤ x → x ≤ Real.exp 10 →
      Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x
        ≤ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      ∧ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
        ≤ Real.log (Real.log x) + M0 + (if Real.log x > 8.9 then (1.614e-3 : ℝ) else 1) := by
  intro x hx2 hxE
  -- spell `log (log x)` as the abbreviation `ll x`, so that `linarith` sees one atom
  change ll x + M0 - (2.964e-6 : ℝ) / Real.log x
      ≤ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
    ∧ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      ≤ ll x + M0 + (if Real.log x > 8.9 then (1.614e-3 : ℝ) else 1)
  have hx1 : 1 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos hx1
  have hexp : Real.exp 10 ≤ (22027 : ℝ) := by exp_bound
  have hxmax : x ≤ (22027 : ℝ) := le_trans hxE hexp
  set n := Nat.ceil x with hn
  have hnx : x ≤ (n : ℝ) := Nat.le_ceil x
  have hnL : n ≤ 22027 := by rw [hn]; exact Nat.ceil_le.2 hxmax
  have hn2 : 2 ≤ n := by
    rw [hn]
    calc 2 = Nat.ceil ((2 : ℕ) : ℝ) := (Nat.ceil_natCast 2).symm
      _ ≤ Nat.ceil x := Nat.ceil_mono hx2
  have h1n : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  -- the ceiling property: `n - 1 < x`
  have hceil : (n : ℝ) - 1 < x := by
    have h := (Nat.ceil_eq_iff (a := x) (n := n) (by omega : n ≠ 0)).1 hn.symm
    have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    rw [← h2]; exact h.1
  have hsum : (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) = S n := by
    simp only [S, hn]
  constructor
  · -- ===== lower bound: `ll x + M₀ - ε ≤ ll (⌈x⌉) + 0.26149722356 ≤ S (nxt ⌈x⌉) = S ⌈x⌉` =====
    rw [hsum]
    have hstep1 : ll x + M0 - 2.964e-6 / Real.log x ≤ ll (n : ℝ) + 0.26149722356 := by
      have h0 : (0 : ℝ) ≤ 2.964e-6 / Real.log x := by positivity
      have hll : ll x ≤ ll (n : ℝ) := ll_mono hx1 hnx
      linarith
    have hstep2 : ll (n : ℝ) + 0.26149722356 ≤ S n := by
      have hple : n ≤ nxt n := (nxt_spec n).1
      have hcast : (n : ℝ) ≤ ((nxt n : ℕ) : ℝ) := by exact_mod_cast hple
      have hll2 : ll (n : ℝ) ≤ ll ((nxt n : ℕ) : ℝ) := ll_mono h1n hcast
      have hrow := primeL (nxt n) (nxt_spec n).2 (nxt_le_lim hnL)
      have hS : S n = S (nxt n) := S_eq_nxt n
      linarith
    linarith
  · -- ===== upper bound: `S n = S (prv n + 1)` =====
    rw [hsum]
    rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · -- `n = 2`, so `log x ≤ 8.9` and the branch constant is `1`
      have hn2' : n = 2 := by omega
      have hx2' : x ≤ 2 := by
        have h : x ≤ (n : ℝ) := hnx
        rw [hn2'] at h
        exact_mod_cast h
      have hlog9 : Real.log x ≤ 8.9 := by
        have h1 : Real.log x ≤ Real.log 2 := Real.log_le_log (by linarith) hx2'
        have h2 : Real.log 2 ≤ 8.9 := by log_bound n=14
        linarith
      have hif : (if Real.log x > 8.9 then (1.614e-3 : ℝ) else 1) = 1 := by
        have h9 : ¬ (Real.log x > 8.9) := by linarith
        simp only [h9, if_false]
      have hllx : (-0.367 : ℝ) ≤ ll x := by
        have h : ll 2 ≤ ll x := ll_mono (by norm_num) hx2
        linarith [ll_two]
      have hS2 : S n = 0 := by rw [hn2']; exact S_two
      rw [hS2, hif]
      linarith
    · -- `n ≥ 3`
      have hq : (prv n).Prime := (prv_spec hn3).1
      have hqv : prv n < n := (prv_spec hn3).2
      have hq1 : (1 : ℝ) < ((prv n : ℕ) : ℝ) := by
        have h2 : 2 ≤ prv n := hq.two_le
        exact_mod_cast (by omega : 1 < prv n)
      have hqx : ll ((prv n : ℕ) : ℝ) ≤ ll x := by
        refine ll_mono hq1 ?_
        have h5 : ((prv n : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt hqv)
        linarith
      have hSn : S n = S (prv n + 1) := S_eq_prv hn3
      rw [hSn]
      rcases le_or_gt (Real.log x) 8.9 with hbr | hbr
      · -- ---- crude regime: `log x ≤ 8.9`, the statement's constant is `1` ----
        have hif : (if Real.log x > 8.9 then (1.614e-3 : ℝ) else 1) = 1 := by
          have h9 : ¬ (Real.log x > 8.9) := by linarith
          simp only [h9, if_false]
        rw [hif]
        rcases le_or_gt 400 n with h400 | h400
        · -- `n ≥ 400`: `S n ≤ S 7332 ≤ ((61219 : ℝ) / 25000) < ll 399 + M₀ + 1 ≤ ll x + M₀ + 1`
          have hxle : x ≤ Real.exp 8.9 := (Real.log_le_iff_le_exp (by linarith)).1 hbr
          have hexp89 : Real.exp 8.9 ≤ (7332 : ℝ) := by exp_bound
          have hn7332 : n ≤ 7332 := by
            rw [hn]; exact Nat.ceil_le.2 (le_trans hxle hexp89)
          have hS4 : S n ≤ ((61219 : ℝ) / 25000) := by
            have h1 : S n ≤ S 7332 := S_mono hn7332
            have h2 : S 7332 = S 7331 + 1 / (7331 : ℝ) := S_succ_prime (by norm_num)
            have h3 : S 7331 ≤ ((2448623591639 : ℝ) / 1000000000000) := by
              exact (row_7331).sumU
            linarith
          have hx399 : (399 : ℝ) ≤ x := by
            have h2 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h400
            linarith
          have hll399 : (1.788 : ℝ) ≤ ll x := by
            have h := ll_mono (by norm_num : (1 : ℝ) < 399) hx399
            linarith [ll_399]
          linarith
        · -- `n ≤ 399`, hence `prv n ≤ 398`: the certified small-prime bound
          have hq398 : prv n ≤ 398 := by omega
          have hrow := primeUc (prv n) hq hq398
          linarith
      · -- ---- sharp regime: `log x > 8.9`, hence `n ≥ 7332 ≥ P0` ----
        have hif : (if Real.log x > 8.9 then (1.614e-3 : ℝ) else 1) = 1.614e-3 := by
          simp only [hbr, if_true]
        rw [hif]
        have hxe89 : Real.exp 8.9 < x := by
          have h1 : Real.exp 8.9 < Real.exp (Real.log x) := Real.exp_lt_exp.2 hbr
          rwa [Real.exp_log (by linarith : (0:ℝ) < x)] at h1
        have hexp89 : (7331 : ℝ) ≤ Real.exp 8.9 := by exp_bound
        have hx7331 : (7331 : ℝ) < x := lt_of_le_of_lt hexp89 hxe89
        have hn7332 : 7332 ≤ n := by
          rw [hn]
          have h : ¬ (Nat.ceil x ≤ 7331) := fun hc => absurd (Nat.ceil_le.1 hc) (not_le.2 hx7331)
          omega
        have hq7331 : 7331 ≤ prv n :=
          le_prv (by omega : 7331 < n) (by norm_num : Nat.Prime 7331)
        have hrow := primeU (prv n) hq hq7331 (by omega)
        linarith


end PrimeStep

/-! ## Assembly

`M0Cert.M0` is definitionally the statement's `let M0`. `PrimeStep.prime_recip_bounds` states its
window with decimal literals while `M0Cert.M0_tight` states it with fractions, so the two are
transported by `linarith`.
-/

theorem Conjectures.Goldbach.MertensSmallRangeCert : let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)); (0.261497 ≤ M0 ∧ M0 ≤ 0.261498) ∧ ∀ x : ℝ, 2 ≤ x → x ≤ Real.exp 10 → Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log x) + M0 + (if Real.log x > 8.9 then (1.614e-3 : ℝ) else (1 : ℝ)) := by
  dsimp only
  have ht1 : (0.26149720871 : ℝ) ≤ M0Cert.M0 := by linarith [M0Cert.M0_tight.1]
  have ht2 : M0Cert.M0 ≤ (0.26149722356 : ℝ) := by linarith [M0Cert.M0_tight.2]
  exact ⟨M0Cert.M0_mem, PrimeStep.prime_recip_bounds M0Cert.M0 ht1 ht2⟩
