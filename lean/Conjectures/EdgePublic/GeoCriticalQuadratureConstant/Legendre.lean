import Mathlib

/- Adapted from the verified GeoDesignCodeProduct Legendre, Duality and Helpers proofs. -/
namespace CQ

open MeasureTheory Complex Filter Topology Set

/-! ### Part 1: Legendre polynomials from the three-term recurrence -/

lemma leg_one {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (l : ℕ) : P l 1 = 1 := by
  induction l using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact h0 1
    | 1 => exact h1 1
    | m + 2 =>
      have hm := hrec m 1
      rw [ih m (by omega), ih (m + 1) (by omega)] at hm
      have hne : (m : ℝ) + 2 ≠ 0 := by positivity
      exact mul_left_cancel₀ hne (by linarith)

lemma leg_cont {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (l : ℕ) : Continuous (P l) := by
  induction l using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [show P 0 = fun _ => 1 from funext h0]; exact continuous_const
    | 1 => rw [show P 1 = fun t => t from funext h1]; exact continuous_id
    | m + 2 =>
      have heq : P (m + 2) = fun t => ((2 * (m : ℝ) + 3) * t * P (m + 1) t - ((m : ℝ) + 1) * P m t) / ((m : ℝ) + 2) := by
        ext t; exact eq_div_of_mul_eq (by positivity) (by linarith [hrec m t])
      rw [heq]
      exact (((continuous_const.mul continuous_id).mul (ih (m + 1) (by omega))).sub
        (continuous_const.mul (ih m (by omega)))).div_const _

lemma leg_deriv_props {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t) :
    (∀ l t, DifferentiableAt ℝ (P l) t) ∧
    (∀ l : ℕ, Continuous (deriv (P l))) ∧
    (∀ l t, deriv (P (l + 1)) t - t * deriv (P l) t = ((l : ℝ) + 1) * P l t) ∧
    (∀ l t, t * deriv (P (l + 1)) t - deriv (P l) t = ((l : ℝ) + 1) * P (l + 1) t) := by
  have hdiff : ∀ l t, DifferentiableAt ℝ (P l) t := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ n ih =>
      intro t
      match n with
      | 0 => rw [show P 0 = fun _ => 1 from funext h0]; exact differentiableAt_const 1
      | 1 => rw [show P 1 = fun x => x from funext h1]; exact differentiableAt_id
      | m + 2 =>
        have heq : P (m + 2) = fun x => ((2 * (m : ℝ) + 3) * x * P (m + 1) x - ((m : ℝ) + 1) * P m x) / ((m : ℝ) + 2) := by
          ext x; exact eq_div_of_mul_eq (by positivity) (by linarith [hrec m x])
        rw [heq]
        exact ((((differentiableAt_id.const_mul _).mul (ih (m + 1) (by omega) t)).sub
          ((ih m (by omega) t).const_mul _)).div_const _)
  have hAB : ∀ l t,
      (deriv (P (l + 1)) t - t * deriv (P l) t = ((l : ℝ) + 1) * P l t) ∧
      (t * deriv (P (l + 1)) t - deriv (P l) t = ((l : ℝ) + 1) * P (l + 1) t) := by
    intro l
    induction l with
    | zero =>
      intro t
      have d0 : deriv (P 0) t = 0 := by rw [show P 0 = fun _ => 1 from funext h0]; simp
      have d1 : deriv (P 1) t = 1 := by rw [show P 1 = fun x => x from funext h1]; simp
      rw [d0, d1, h0 t, h1 t]; constructor <;> ring
    | succ m ih =>
      intro t
      obtain ⟨hA, hB⟩ := ih t
      have hdr : ((m : ℝ) + 2) * deriv (P (m + 2)) t =
          (2 * (m : ℝ) + 3) * (P (m + 1) t + t * deriv (P (m + 1)) t) - ((m : ℝ) + 1) * deriv (P m) t := by
        have hl : HasDerivAt (fun x => ((m : ℝ) + 2) * P (m + 2) x) (((m : ℝ) + 2) * deriv (P (m + 2)) t) t :=
          (hdiff (m + 2) t).hasDerivAt.const_mul _
        have hr1 : HasDerivAt (fun x => (2 * (m : ℝ) + 3) * x * P (m + 1) x)
            ((2 * (m : ℝ) + 3) * 1 * P (m + 1) t + (2 * (m : ℝ) + 3) * t * deriv (P (m + 1)) t) t :=
          ((hasDerivAt_id t).const_mul (2 * (m : ℝ) + 3)).mul (hdiff (m + 1) t).hasDerivAt
        have hr := hr1.sub ((hdiff m t).hasDerivAt.const_mul ((m : ℝ) + 1))
        have heq : (fun x => ((m : ℝ) + 2) * P (m + 2) x) =
            fun x => (2 * (m : ℝ) + 3) * x * P (m + 1) x - ((m : ℝ) + 1) * P m x := funext (hrec m)
        rw [heq] at hl
        linarith [hl.unique hr]
      have hne : (m : ℝ) + 2 ≠ 0 := by positivity
      have hA' : deriv (P (m + 2)) t - t * deriv (P (m + 1)) t = ((m : ℝ) + 2) * P (m + 1) t := by
        have : ((m : ℝ) + 2) * (deriv (P (m + 2)) t - t * deriv (P (m + 1)) t) =
            ((m : ℝ) + 2) * (((m : ℝ) + 2) * P (m + 1) t) := by
          nlinarith [hdr, hB]
        exact mul_left_cancel₀ hne this
      have hB' : t * deriv (P (m + 2)) t - deriv (P (m + 1)) t = ((m : ℝ) + 2) * P (m + 2) t := by
        linear_combination t * hA' + t * hB - hA - hrec m t
      constructor
      · push_cast; linarith [hA']
      · push_cast; linarith [hB']
  have hdc : ∀ l, Continuous (deriv (P l)) := by
    intro l
    induction l with
    | zero =>
      rw [show deriv (P 0) = fun _ => 0 from funext fun t => by rw [show P 0 = fun _ => 1 from funext h0]; simp]
      exact continuous_const
    | succ m ihm =>
      have : deriv (P (m + 1)) = fun t => t * deriv (P m) t + ((m : ℝ) + 1) * P m t := by
        ext t; linarith [(hAB m t).1]
      rw [this]
      exact (continuous_id.mul ihm).add ((leg_cont h0 h1 hrec m).const_mul _)
  exact ⟨hdiff, hdc, fun l t => (hAB l t).1, fun l t => (hAB l t).2⟩

lemma leg_sturm {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (l : ℕ) (t : ℝ) :
    HasDerivAt (fun x => (1 - x ^ 2) * deriv (P l) x) (-(l : ℝ) * ((l : ℝ) + 1) * P l t) t := by
  obtain ⟨hdiff, _, hA, hB⟩ := leg_deriv_props h0 h1 hrec
  cases l with
  | zero =>
    have heq : (fun x => (1 - x ^ 2) * deriv (P 0) x) = fun _ => 0 := by
      ext x; rw [show P 0 = fun _ => 1 from funext h0]; simp
    rw [heq]; simpa using hasDerivAt_const t (0 : ℝ)
  | succ m =>
    have heq : (fun x => (1 - x ^ 2) * deriv (P (m + 1)) x) =
        fun x => ((m : ℝ) + 1) * (P m x - x * P (m + 1) x) := by
      ext x; linear_combination hA m x - x * hB m x
    rw [heq]
    have hd := ((hdiff m t).hasDerivAt.sub ((hasDerivAt_id t).mul (hdiff (m + 1) t).hasDerivAt)).const_mul ((m : ℝ) + 1)
    refine hd.congr_deriv ?_
    dsimp only [id_eq]
    have hBm := hB m t
    push_cast; linear_combination -((m : ℝ) + 1) * hBm

lemma leg_orthog {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (l m : ℕ) :
    ∫ u in (-1 : ℝ)..1, P l u * P m u = if l = m then 2 / (2 * (l : ℝ) + 1) else 0 := by
  obtain ⟨hdiff, _, _, _⟩ := leg_deriv_props h0 h1 hrec
  have hpc := leg_cont h0 h1 hrec
  have hne_orth : ∀ i j : ℕ, i ≠ j → ∫ u in (-1 : ℝ)..1, P i u * P j u = 0 := by
    intro i j hij
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun x => (1 - x ^ 2) * (deriv (P i) x * P j x - deriv (P j) x * P i x))
          (((j : ℝ) * ((j : ℝ) + 1) - (i : ℝ) * ((i : ℝ) + 1)) * (P i u * P j u)) u := by
      intro u _
      have heq : (fun x => (1 - x ^ 2) * (deriv (P i) x * P j x - deriv (P j) x * P i x)) =
          fun x => ((1 - x ^ 2) * deriv (P i) x) * P j x - ((1 - x ^ 2) * deriv (P j) x) * P i x := by
        ext x; ring
      rw [heq]
      have h1d := (leg_sturm h0 h1 hrec i u).mul (hdiff j u).hasDerivAt
      have h2d := (leg_sturm h0 h1 hrec j u).mul (hdiff i u).hasDerivAt
      exact (h1d.sub h2d).congr_deriv (by ring)
    have hci : Continuous (fun u => ((j : ℝ) * ((j : ℝ) + 1) - (i : ℝ) * ((i : ℝ) + 1)) * (P i u * P j u)) :=
      continuous_const.mul ((hpc i).mul (hpc j))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hci.intervalIntegrable (-1) 1)
    simp only [one_pow, neg_sq, sub_self, zero_mul] at hftc
    rw [intervalIntegral.integral_const_mul] at hftc
    have hnz : (j : ℝ) * ((j : ℝ) + 1) - (i : ℝ) * ((i : ℝ) + 1) ≠ 0 := by
      intro h
      have : ((j : ℝ) - (i : ℝ)) * ((j : ℝ) + (i : ℝ) + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with hji | hsum
      · exact hij (by exact_mod_cast (sub_eq_zero.1 hji).symm)
      · linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
    exact (mul_eq_zero.1 hftc).resolve_left hnz
  split_ifs with hlm
  · subst hlm
    induction l with
    | zero =>
      simp only [h0, mul_one, intervalIntegral.integral_const, smul_eq_mul, Nat.cast_zero, mul_zero, zero_add, div_one]
      norm_num
    | succ k ih =>
      have h1e : ((k : ℝ) + 1) * ∫ u in (-1 : ℝ)..1, P (k + 1) u * P (k + 1) u =
          (2 * (k : ℝ) + 1) * ∫ u in (-1 : ℝ)..1, u * P k u * P (k + 1) u := by
        cases k with
        | zero =>
          simp only [Nat.cast_zero, zero_add, one_mul, mul_one, h0, h1]
          ring
        | succ r =>
          have hfn : (fun u => ((r : ℝ) + 2) * (P (r + 2) u * P (r + 2) u)) =
              fun u => (2 * (r : ℝ) + 3) * (u * P (r + 1) u * P (r + 2) u) - ((r : ℝ) + 1) * (P r u * P (r + 2) u) := by
            ext u; linear_combination P (r + 2) u * hrec r u
          have hi := congr_arg (fun f => ∫ u in (-1 : ℝ)..1, f u) hfn
          dsimp only at hi
          have hc1 : Continuous (fun u => (2 * (r : ℝ) + 3) * (u * P (r + 1) u * P (r + 2) u)) :=
            ((continuous_id.mul (hpc (r + 1))).mul (hpc (r + 2))).const_mul _
          have hc2 : Continuous (fun u => ((r : ℝ) + 1) * (P r u * P (r + 2) u)) :=
            ((hpc r).mul (hpc (r + 2))).const_mul _
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_sub (hc1.intervalIntegrable (-1) 1) (hc2.intervalIntegrable (-1) 1),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hne_orth r (r + 2) (by omega), mul_zero, sub_zero] at hi
          push_cast; linarith [hi]
      have h2e : (2 * (k : ℝ) + 3) * ∫ u in (-1 : ℝ)..1, u * P k u * P (k + 1) u =
          ((k : ℝ) + 1) * ∫ u in (-1 : ℝ)..1, P k u * P k u := by
        have hfn : (fun u => ((k : ℝ) + 2) * (P (k + 2) u * P k u)) =
            fun u => (2 * (k : ℝ) + 3) * (u * P k u * P (k + 1) u) - ((k : ℝ) + 1) * (P k u * P k u) := by
          ext u; linear_combination P k u * hrec k u
        have hi := congr_arg (fun f => ∫ u in (-1 : ℝ)..1, f u) hfn
        dsimp only at hi
        have hc1 : Continuous (fun u => (2 * (k : ℝ) + 3) * (u * P k u * P (k + 1) u)) :=
          ((continuous_id.mul (hpc k)).mul (hpc (k + 1))).const_mul _
        have hc2 : Continuous (fun u => ((k : ℝ) + 1) * (P k u * P k u)) :=
          ((hpc k).mul (hpc k)).const_mul _
        rw [intervalIntegral.integral_const_mul, hne_orth (k + 2) k (by omega), mul_zero,
          intervalIntegral.integral_sub (hc1.intervalIntegrable (-1) 1) (hc2.intervalIntegrable (-1) 1),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
        linarith
      rw [ih] at h2e
      have hpos1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hpos2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      have hpos3 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
      have huI : ∫ u in (-1 : ℝ)..1, u * P k u * P (k + 1) u =
          2 * ((k : ℝ) + 1) / ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 1)) := by
        field_simp at h2e ⊢; linarith
      rw [huI] at h1e
      push_cast; field_simp at h1e ⊢; linarith
  · exact hne_orth l m hlm

lemma leg_kernel_coeff {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (N l : ℕ) :
    ∫ u in (-1 : ℝ)..1, (1 + u) ^ N * P l u =
      if l ≤ N then (2 : ℝ) ^ (N + 1) * ((N.factorial : ℝ) ^ 2) / (((N - l).factorial : ℝ) * ((N + l + 1).factorial : ℝ))
      else 0 := by
  obtain ⟨hdiff, hdc, _, _⟩ := leg_deriv_props h0 h1 hrec
  have hpc := leg_cont h0 h1 hrec
  have hJ_rec : ∀ n k : ℕ, 1 ≤ n →
      ((n : ℝ) * ((n : ℝ) + 1) - (k : ℝ) * ((k : ℝ) + 1)) * (∫ u in (-1 : ℝ)..1, (1 + u) ^ n * P k u) =
      2 * (n : ℝ) ^ 2 * (∫ u in (-1 : ℝ)..1, (1 + u) ^ (n - 1) * P k u) := by
    intro n k hn
    cases n with
    | zero => omega
    | succ r =>
      have h1_ibp : ∫ u in (-1 : ℝ)..1, (1 + u) ^ (r + 1) * (-(k : ℝ) * ((k : ℝ) + 1) * P k u) =
          -∫ u in (-1 : ℝ)..1, ((r : ℝ) + 1) * (1 + u) ^ r * ((1 - u ^ 2) * deriv (P k) u) := by
        have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
            HasDerivAt (fun x => (1 + x) ^ (r + 1) * ((1 - x ^ 2) * deriv (P k) x))
              (((r : ℝ) + 1) * (1 + u) ^ r * ((1 - u ^ 2) * deriv (P k) u) +
               (1 + u) ^ (r + 1) * (-(k : ℝ) * ((k : ℝ) + 1) * P k u)) u := by
          intro u _
          have ha : HasDerivAt (fun x => (1 + x) ^ (r + 1)) (((r : ℝ) + 1) * (1 + u) ^ r) u :=
            (((hasDerivAt_id u).const_add 1).pow (r + 1)).congr_deriv (by dsimp only [id_eq]; push_cast; ring)
          exact ha.mul (leg_sturm h0 h1 hrec k u)
        have hc1 : Continuous (fun u => ((r : ℝ) + 1) * (1 + u) ^ r * ((1 - u ^ 2) * deriv (P k) u)) :=
          (continuous_const.mul ((continuous_const.add continuous_id).pow r)).mul
            ((continuous_const.sub (continuous_pow 2)).mul (hdc k))
        have hc2 : Continuous (fun u => (1 + u) ^ (r + 1) * (-(k : ℝ) * ((k : ℝ) + 1) * P k u)) :=
          ((continuous_const.add continuous_id).pow (r + 1)).mul (continuous_const.mul (hpc k))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hc1.add hc2).intervalIntegrable (-1) 1)
        simp only [one_pow, neg_sq, sub_self, zero_mul, mul_zero] at hftc
        rw [intervalIntegral.integral_add (hc1.intervalIntegrable (-1) 1) (hc2.intervalIntegrable (-1) 1)] at hftc
        linarith
      have h2_ibp : ∫ u in (-1 : ℝ)..1, ((r : ℝ) + 1) * (1 + u) ^ r * ((1 - u ^ 2) * deriv (P k) u) =
          -∫ u in (-1 : ℝ)..1, (((r : ℝ) + 1) * ((2 * ((r : ℝ) + 1) * (1 + u) ^ r) - ((r : ℝ) + 2) * (1 + u) ^ (r + 1))) * P k u := by
        have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
            HasDerivAt (fun x => ((r : ℝ) + 1) * (1 + x) ^ (r + 1) * (1 - x) * P k x)
              ((((r : ℝ) + 1) * ((2 * ((r : ℝ) + 1) * (1 + u) ^ r) - ((r : ℝ) + 2) * (1 + u) ^ (r + 1))) * P k u +
               ((r : ℝ) + 1) * (1 + u) ^ r * ((1 - u ^ 2) * deriv (P k) u)) u := by
          intro u _
          have ha : HasDerivAt (fun x => ((r : ℝ) + 1) * (1 + x) ^ (r + 1) * (1 - x))
              (((r : ℝ) + 1) * ((2 * ((r : ℝ) + 1) * (1 + u) ^ r) - ((r : ℝ) + 2) * (1 + u) ^ (r + 1))) u := by
            have h1d : HasDerivAt (fun x => (1 + x) ^ (r + 1)) (((r : ℝ) + 1) * (1 + u) ^ r) u :=
              (((hasDerivAt_id u).const_add 1).pow (r + 1)).congr_deriv (by dsimp only [id_eq]; push_cast; ring)
            have h2d : HasDerivAt (fun x => 1 - x) (-1) u :=
              ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
            exact ((h1d.const_mul ((r : ℝ) + 1)).mul h2d).congr_deriv (by ring)
          exact (ha.mul (hdiff k u).hasDerivAt).congr_deriv (by ring)
        have hc1 : Continuous (fun u => (((r : ℝ) + 1) * ((2 * ((r : ℝ) + 1) * (1 + u) ^ r) - ((r : ℝ) + 2) * (1 + u) ^ (r + 1))) * P k u) := by
          have := hpc k; fun_prop
        have hc2 : Continuous (fun u => ((r : ℝ) + 1) * (1 + u) ^ r * ((1 - u ^ 2) * deriv (P k) u)) :=
          (continuous_const.mul ((continuous_const.add continuous_id).pow r)).mul
            ((continuous_const.sub (continuous_pow 2)).mul (hdc k))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hc1.add hc2).intervalIntegrable (-1) 1)
        simp only [sub_self, zero_mul, mul_zero, add_neg_cancel, zero_pow (Nat.succ_ne_zero r)] at hftc
        rw [intervalIntegral.integral_add (hc1.intervalIntegrable (-1) 1) (hc2.intervalIntegrable (-1) 1)] at hftc
        linarith
      rw [h2_ibp, neg_neg] at h1_ibp
      have hlhs : ∫ u in (-1 : ℝ)..1, (1 + u) ^ (r + 1) * (-(k : ℝ) * ((k : ℝ) + 1) * P k u) =
          -(k : ℝ) * ((k : ℝ) + 1) * ∫ u in (-1 : ℝ)..1, (1 + u) ^ (r + 1) * P k u := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext u; ring
      have hrhs : ∫ u in (-1 : ℝ)..1, (((r : ℝ) + 1) * ((2 * ((r : ℝ) + 1) * (1 + u) ^ r) - ((r : ℝ) + 2) * (1 + u) ^ (r + 1))) * P k u =
          2 * ((r : ℝ) + 1) ^ 2 * (∫ u in (-1 : ℝ)..1, (1 + u) ^ r * P k u) -
          ((r : ℝ) + 1) * ((r : ℝ) + 2) * (∫ u in (-1 : ℝ)..1, (1 + u) ^ (r + 1) * P k u) := by
        have hfn : (fun u => (((r : ℝ) + 1) * ((2 * ((r : ℝ) + 1) * (1 + u) ^ r) - ((r : ℝ) + 2) * (1 + u) ^ (r + 1))) * P k u) =
            fun u => (2 * ((r : ℝ) + 1) ^ 2) * ((1 + u) ^ r * P k u) - ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((1 + u) ^ (r + 1) * P k u) := by
          ext u; ring
        have ha : Continuous (fun u => (2 * ((r : ℝ) + 1) ^ 2) * ((1 + u) ^ r * P k u)) := by have := hpc k; fun_prop
        have hb : Continuous (fun u => ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((1 + u) ^ (r + 1) * P k u)) := by have := hpc k; fun_prop
        rw [hfn, intervalIntegral.integral_sub (ha.intervalIntegrable (-1) 1) (hb.intervalIntegrable (-1) 1),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hlhs, hrhs] at h1_ibp
      push_cast; linarith
  have hpow_orth : ∀ k n : ℕ, n < k → ∫ u in (-1 : ℝ)..1, u ^ n * P k u = 0 := by
    intro k
    have hspan : ∀ n : ℕ, ∃ c : Fin (n + 1) → ℝ, ∀ u, u ^ n = ∑ j : Fin (n + 1), c j * P j.val u := by
      intro n
      induction n with
      | zero => exact ⟨fun _ => 1, fun u => by simp [h0 u]⟩
      | succ m ih =>
        obtain ⟨c, hc⟩ := ih
        have hup : ∀ j : ℕ, ∃ d : Fin (j + 2) → ℝ, ∀ u, u * P j u = ∑ i : Fin (j + 2), d i * P i.val u := by
          intro j
          cases j with
          | zero => exact ⟨![0, 1], fun u => by simp [h0 u, h1 u, Fin.sum_univ_succ]⟩
          | succ r =>
            refine ⟨fun i => if i.val = r + 2 then ((r : ℝ) + 2) / (2 * (r : ℝ) + 3)
              else if i.val = r then ((r : ℝ) + 1) / (2 * (r : ℝ) + 3) else 0, fun u => ?_⟩
            have hne : 2 * (r : ℝ) + 3 ≠ 0 := by positivity
            have hr := hrec r u
            have hs : ∑ i : Fin (r + 3), (if i.val = r + 2 then ((r : ℝ) + 2) / (2 * (r : ℝ) + 3)
                else if i.val = r then ((r : ℝ) + 1) / (2 * (r : ℝ) + 3) else 0) * P i.val u =
                ((r : ℝ) + 1) / (2 * (r : ℝ) + 3) * P r u + ((r : ℝ) + 2) / (2 * (r : ℝ) + 3) * P (r + 2) u := by
              rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
              have hz : ∑ x : Fin r, (if x.val = r + 2 then ((r : ℝ) + 2) / (2 * (r : ℝ) + 3)
                  else if x.val = r then ((r : ℝ) + 1) / (2 * (r : ℝ) + 3) else 0) * P x.val u = 0 :=
                Finset.sum_eq_zero fun x _ => by simp [show x.val ≠ r + 2 by omega, show x.val ≠ r by omega]
              simp only [Fin.val_castSucc, Fin.val_last, hz, zero_add,
                show r ≠ r + 2 by omega, ↓reduceIte,
                show r + 1 ≠ r + 2 by omega, show r + 1 ≠ r by omega, zero_mul, add_zero]
            rw [hs]; field_simp; linarith
        choose d hd using hup
        refine ⟨fun i => ∑ j : Fin (m + 1), c j * if h : i.val < j.val + 2 then d j.val ⟨i.val, h⟩ else 0, fun u => ?_⟩
        calc u ^ (m + 1) = u * u ^ m := by ring
          _ = ∑ j : Fin (m + 1), c j * (u * P j.val u) := by rw [hc u, Finset.mul_sum]; congr 1; ext j; ring
          _ = ∑ j : Fin (m + 1), c j * ∑ i : Fin (j.val + 2), d j.val i * P i.val u := by
              congr 1; ext j; rw [hd j.val u]
          _ = ∑ j : Fin (m + 1), ∑ i : Fin (m + 2), c j * (if h : i.val < j.val + 2 then d j.val ⟨i.val, h⟩ else 0) * P i.val u := by
              congr 1; ext j; rw [Finset.mul_sum]
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m + 2) => i.val < j.val + 2)]
              have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) => ¬ i.val < j.val + 2),
                  c j * (if h : i.val < j.val + 2 then d j.val ⟨i.val, h⟩ else 0) * P i.val u = 0 :=
                Finset.sum_eq_zero fun i hi => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  simp [dite_eq_right hi]
              rw [hz, add_zero]
              refine Finset.sum_bij (fun (i : Fin (j.val + 2)) _ => (⟨i.val, by omega⟩ : Fin (m + 2)))
                (fun i _ => by simp [i.isLt])
                (fun i1 _ i2 _ h => Fin.ext (by simpa using congr_arg Fin.val h))
                (fun i hi => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun i _ => by simp; ring)
          _ = ∑ i : Fin (m + 2), (∑ j : Fin (m + 1), c j * (if h : i.val < j.val + 2 then d j.val ⟨i.val, h⟩ else 0)) * P i.val u := by
              rw [Finset.sum_comm]; congr 1; ext i; rw [Finset.sum_mul]
    intro n hnk
    obtain ⟨c, hc⟩ := hspan n
    have hrew : (fun u => u ^ n * P k u) = fun u => ∑ j : Fin (n + 1), c j * (P j.val u * P k u) := by
      ext u; rw [hc u, Finset.sum_mul]; congr 1; ext j; ring
    rw [hrew]
    have hgen : ∀ s : Finset ℕ, ∫ u in (-1 : ℝ)..1, ∑ j ∈ s,
        (if h : j < n + 1 then c ⟨j, h⟩ else 0) * (P j u * P k u) = 0 := by
      intro s; induction s using Finset.induction with
      | empty => simp
      | insert a t hat ihs =>
        have h1c : Continuous (fun u : ℝ => (if h : a < n + 1 then c ⟨a, h⟩ else 0) * (P a u * P k u)) :=
          ((hpc a).mul (hpc k)).const_mul _
        have h2c : Continuous (fun u : ℝ => ∑ j ∈ t, (if h : j < n + 1 then c ⟨j, h⟩ else 0) * (P j u * P k u)) := by
          clear hat ihs
          induction t using Finset.induction with
          | empty => simpa using continuous_const
          | insert b s hbs iht =>
            have hbc : Continuous (fun u : ℝ => (if h : b < n + 1 then c ⟨b, h⟩ else 0) * (P b u * P k u)) :=
              ((hpc b).mul (hpc k)).const_mul _
            have hadd : (fun u : ℝ => ∑ j ∈ insert b s, (if h : j < n + 1 then c ⟨j, h⟩ else 0) * (P j u * P k u)) =
                fun u => (if h : b < n + 1 then c ⟨b, h⟩ else 0) * (P b u * P k u) +
                  ∑ j ∈ s, (if h : j < n + 1 then c ⟨j, h⟩ else 0) * (P j u * P k u) := by
              ext u; exact Finset.sum_insert hbs
            rw [hadd]; exact hbc.add iht
        simp_rw [Finset.sum_insert hat]
        rw [intervalIntegral.integral_add (h1c.intervalIntegrable (-1) 1) (h2c.intervalIntegrable (-1) 1),
          ihs, add_zero, intervalIntegral.integral_const_mul]
        split_ifs with ha
        · rw [leg_orthog h0 h1 hrec a k, ite_eq_right (by omega), mul_zero]
        · simp
    have hmatch : (fun u => ∑ j : Fin (n + 1), c j * (P j.val u * P k u)) =
        fun u => ∑ j ∈ Finset.range (n + 1), (if h : j < n + 1 then c ⟨j, h⟩ else 0) * (P j u * P k u) := by
      ext u
      rw [← Fin.sum_univ_eq_sum_range (fun j => (if h : j < n + 1 then c ⟨j, h⟩ else 0) * (P j u * P k u))]
      congr 1; ext j; simp [j.isLt]
    rw [hmatch]; exact hgen (Finset.range (n + 1))
  have hdiag : ∀ k : ℕ, ∫ u in (-1 : ℝ)..1, (1 + u) ^ k * P k u =
      (2 : ℝ) ^ (k + 1) * ((k.factorial : ℝ) ^ 2) / ((2 * k + 1).factorial : ℝ) := by
    have hup : ∀ k : ℕ, ∫ u in (-1 : ℝ)..1, u ^ k * P k u =
        (2 : ℝ) ^ (k + 1) * ((k.factorial : ℝ) ^ 2) / ((2 * k + 1).factorial : ℝ) := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, h0, intervalIntegral.integral_const, smul_eq_mul, mul_one,
          Nat.factorial_zero, Nat.cast_one, mul_zero, zero_add, Nat.factorial_one, div_one, pow_one]
        norm_num
      | succ m ih =>
        have hstep : ∫ u in (-1 : ℝ)..1, u ^ (m + 1) * P (m + 1) u =
            ((m : ℝ) + 1) / (2 * (m : ℝ) + 3) * (∫ u in (-1 : ℝ)..1, u ^ m * P m u) := by
          have hfn : (fun u => (2 * (m : ℝ) + 3) * (u ^ (m + 1) * P (m + 1) u)) =
              fun u => ((m : ℝ) + 2) * (u ^ m * P (m + 2) u) + ((m : ℝ) + 1) * (u ^ m * P m u) := by
            ext u; linear_combination -u ^ m * hrec m u
          have h1e := congr_arg (fun f => ∫ u in (-1 : ℝ)..1, f u) hfn
          dsimp only at h1e
          have ha : Continuous (fun u => ((m : ℝ) + 2) * (u ^ m * P (m + 2) u)) := by have := hpc (m + 2); fun_prop
          have hb : Continuous (fun u => ((m : ℝ) + 1) * (u ^ m * P m u)) := by have := hpc m; fun_prop
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (ha.intervalIntegrable (-1) 1) (hb.intervalIntegrable (-1) 1),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hpow_orth (m + 2) m (by omega), mul_zero, zero_add] at h1e
          have hpos : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
          field_simp at h1e ⊢; linarith
        rw [hstep, ih]
        have hf1 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ m
        have hf2 : ((2 * (m + 1) + 1).factorial : ℝ) =
            (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2) * ((2 * m + 1).factorial : ℝ) := by
          have : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
          rw [this, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
        rw [hf1, hf2, pow_succ]
        have : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
        have : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
        have : ((2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
        field_simp; ring
    intro k
    have heq : ∫ u in (-1 : ℝ)..1, (1 + u) ^ k * P k u = ∫ u in (-1 : ℝ)..1, u ^ k * P k u := by
      have hbin : ∀ u : ℝ, (1 + u) ^ k * P k u = u ^ k * P k u +
          ∑ j ∈ Finset.range k, ((Nat.choose k j : ℕ) : ℝ) * (u ^ j * P k u) := fun u => by
        rw [add_comm (1 : ℝ) u, add_pow, Finset.sum_range_succ]
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
        rw [add_mul, Finset.sum_mul, add_comm]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      have ha : Continuous (fun u : ℝ => u ^ k * P k u) := by have := hpc k; fun_prop
      have hb : Continuous (fun u : ℝ => ∑ j ∈ Finset.range k, ((Nat.choose k j : ℕ) : ℝ) * (u ^ j * P k u)) := by
        have := hpc k; fun_prop
      rw [show (fun u => (1 + u) ^ k * P k u) = _ from funext hbin,
        intervalIntegral.integral_add (ha.intervalIntegrable (-1) 1) (hb.intervalIntegrable (-1) 1)]
      have hzero_s : ∫ u in (-1 : ℝ)..1, ∑ j ∈ Finset.range k, ((Nat.choose k j : ℕ) : ℝ) * (u ^ j * P k u) = 0 := by
        have hgen : ∀ s : Finset ℕ, (∀ j ∈ s, j < k) →
            ∫ u in (-1 : ℝ)..1, ∑ j ∈ s, ((Nat.choose k j : ℕ) : ℝ) * (u ^ j * P k u) = 0 := by
          intro s; induction s using Finset.induction with
          | empty => intro _; simp
          | insert a t hat ihs =>
            intro hlt
            have h1c : Continuous (fun u : ℝ => ((Nat.choose k a : ℕ) : ℝ) * (u ^ a * P k u)) := by have := hpc k; fun_prop
            have h2c : Continuous (fun u : ℝ => ∑ j ∈ t, ((Nat.choose k j : ℕ) : ℝ) * (u ^ j * P k u)) := by have := hpc k; fun_prop
            simp_rw [Finset.sum_insert hat]
            rw [intervalIntegral.integral_add (h1c.intervalIntegrable (-1) 1) (h2c.intervalIntegrable (-1) 1),
              intervalIntegral.integral_const_mul, hpow_orth k a (hlt a (Finset.mem_insert_self a t)),
              mul_zero, zero_add, ihs (fun j hj => hlt j (Finset.mem_insert_of_mem hj))]
        exact hgen (Finset.range k) (fun j hj => Finset.mem_range.1 hj)
      rw [hzero_s, add_zero]
    rw [heq, hup k]
  revert l
  induction N with
  | zero =>
    intro l
    simp only [pow_zero, one_mul, Nat.le_zero]
    split_ifs with hl
    · subst hl
      simp only [h0, intervalIntegral.integral_const, smul_eq_mul, mul_one, Nat.sub_self,
        Nat.factorial_zero, Nat.cast_one, zero_add, Nat.factorial_one, div_one, pow_one]
      norm_num
    · have := hpow_orth l 0 (by omega)
      simpa using this
  | succ r ih =>
    intro l
    split_ifs with hl
    · by_cases hlt : l ≤ r
      · have hrec_r := hJ_rec (r + 1) l (by omega)
        have hdiff_pos : (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1) - (l : ℝ) * ((l : ℝ) + 1)) ≠ 0 := by
          have : (l : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_succ_of_le hlt)
          nlinarith
        simp only [Nat.add_sub_cancel] at hrec_r
        have ihr := ih l
        rw [ite_eq_left hlt] at ihr
        rw [ihr] at hrec_r
        have hf1 : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ r
        have hf2 : ((r + 1 - l).factorial : ℝ) = ((r : ℝ) + 1 - (l : ℝ)) * ((r - l).factorial : ℝ) := by
          have : r + 1 - l = (r - l) + 1 := by omega
          rw [this, Nat.factorial_succ]
          have : ((r - l : ℕ) : ℝ) = (r : ℝ) - (l : ℝ) := Nat.cast_sub hlt
          push_cast [this]; ring
        have hf3 : ((r + 1 + l + 1).factorial : ℝ) = ((r : ℝ) + (l : ℝ) + 2) * ((r + l + 1).factorial : ℝ) := by
          have : r + 1 + l + 1 = (r + l + 1) + 1 := by omega
          rw [this, Nat.factorial_succ]; push_cast; ring
        have hfac : ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1) - (l : ℝ) * ((l : ℝ) + 1) =
            ((r : ℝ) + 1 - (l : ℝ)) * ((r : ℝ) + (l : ℝ) + 2) := by push_cast; ring
        have hval : ∫ u in (-1 : ℝ)..1, (1 + u) ^ (r + 1) * P l u =
            2 * ((r + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ) ^ 2 /
              (((r - l).factorial : ℝ) * ((r + l + 1).factorial : ℝ))) /
            (((r : ℝ) + 1 - (l : ℝ)) * ((r : ℝ) + (l : ℝ) + 2)) := by
          rw [hfac] at hrec_r; exact eq_div_of_mul_eq (by rw [← hfac]; exact hdiff_pos) (by linarith)
        rw [hval, hf1, hf2, hf3, pow_succ]
        have : (r : ℝ) + 1 - (l : ℝ) ≠ 0 := by
          have : (l : ℝ) < (r : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hlt
          linarith
        have : (r : ℝ) + (l : ℝ) + 2 ≠ 0 := by positivity
        have : ((r - l).factorial : ℝ) ≠ 0 := by positivity
        have : ((r + l + 1).factorial : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      · have heq : l = r + 1 := by omega
        subst heq
        simpa [Nat.sub_self, two_mul, add_assoc] using hdiag (r + 1)
    · have hgt : ¬ l ≤ r := by omega
      have hrec_r := hJ_rec (r + 1) l (by omega)
      simp only [Nat.add_sub_cancel] at hrec_r
      have ihr := ih l
      rw [ite_eq_right hgt] at ihr
      rw [ihr, mul_zero] at hrec_r
      have hnz : (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1) - (l : ℝ) * ((l : ℝ) + 1)) ≠ 0 := by
        have : ((r + 1 : ℕ) : ℝ) < (l : ℝ) := by exact_mod_cast (show r + 1 < l by omega)
        nlinarith
      exact (mul_eq_zero.1 hrec_r).resolve_left hnz

noncomputable def legKernelH (N l : ℕ) : ℝ :=
  if l ≤ N then ((N + 1).factorial : ℝ) * (N.factorial : ℝ) /
    (((N - l).factorial : ℝ) * ((N + l + 1).factorial : ℝ))
  else 0

lemma legKernelH_eq_int {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (N l : ℕ) :
    legKernelH N l = (1 / 2) * ∫ u in (-1 : ℝ)..1, ((N : ℝ) + 1) * ((1 + u) / 2) ^ N * P l u := by
  have heq : (fun u => ((N : ℝ) + 1) * ((1 + u) / 2) ^ N * P l u) =
      fun u => (((N : ℝ) + 1) / (2 : ℝ) ^ N) * ((1 + u) ^ N * P l u) := by
    ext u; rw [div_pow]; ring
  rw [heq, intervalIntegral.integral_const_mul, leg_kernel_coeff h0 h1 hrec N l]
  dsimp [legKernelH]
  split_ifs with hl
  · have hf : ((N + 1).factorial : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ N
    rw [hf, pow_succ]
    have : (2 : ℝ) ^ N ≠ 0 := by positivity
    have : ((N - l).factorial : ℝ) ≠ 0 := by positivity
    have : ((N + l + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · ring

lemma legKernelH_bounds (N l : ℕ) :
    0 ≤ legKernelH N l ∧ legKernelH N l ≤ 1 ∧ legKernelH N 0 = 1 ∧
    (l ≤ N → 1 - (l : ℝ) * ((l : ℝ) + 1) / ((N : ℝ) + 1) ≤ legKernelH N l ∧
      legKernelH N l ≤ Real.exp (-((l : ℝ) ^ 2) / (2 * ((N : ℝ) + 1)))) := by
  have hprod : ∀ k ≤ N, legKernelH N k = ∏ j ∈ Finset.range k, (((N : ℝ) - (j : ℝ)) / ((N : ℝ) + 2 + (j : ℝ))) := by
    intro k hk
    induction k with
    | zero =>
      simp only [legKernelH, Nat.zero_le, ↓reduceIte, Nat.sub_zero, add_zero, Finset.range_zero, Finset.prod_empty]
      have : (N.factorial : ℝ) ≠ 0 := by positivity
      have : ((N + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    | succ m ih =>
      have hm : m ≤ N := by omega
      rw [Finset.prod_range_succ, ← ih hm]
      dsimp [legKernelH]
      rw [ite_eq_left hk, ite_eq_left hm]
      have hf1 : ((N - m).factorial : ℝ) = ((N : ℝ) - (m : ℝ)) * ((N - (m + 1)).factorial : ℝ) := by
        have : N - m = (N - (m + 1)) + 1 := by omega
        rw [this, Nat.factorial_succ]
        have : ((N - (m + 1) : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        push_cast [this]; ring
      have hf2 : ((N + (m + 1) + 1).factorial : ℝ) = ((N : ℝ) + 2 + (m : ℝ)) * ((N + m + 1).factorial : ℝ) := by
        have : N + (m + 1) + 1 = (N + m + 1) + 1 := by omega
        rw [this, Nat.factorial_succ]; push_cast; ring
      rw [hf1, hf2]
      have : (N : ℝ) - (m : ℝ) ≠ 0 := by
        have : (m : ℝ) < (N : ℝ) := by exact_mod_cast (show m < N by omega)
        linarith
      have : (N : ℝ) + 2 + (m : ℝ) ≠ 0 := by positivity
      have : ((N - (m + 1)).factorial : ℝ) ≠ 0 := by positivity
      have : ((N + m + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp
  have hle1_all : ∀ k : ℕ, legKernelH N k ≤ 1 := by
    intro k
    by_cases hk : k ≤ N
    · rw [hprod k hk]
      have hsub : ∀ r ≤ N, ∏ j ∈ Finset.range r, (((N : ℝ) - (j : ℝ)) / ((N : ℝ) + 2 + (j : ℝ))) ≤ 1 := by
        intro r; induction r with
        | zero => simp
        | succ m ihm =>
          intro hm
          rw [Finset.prod_range_succ]
          have h1 : ∏ j ∈ Finset.range m, (((N : ℝ) - (j : ℝ)) / ((N : ℝ) + 2 + (j : ℝ))) ≤ 1 := ihm (by omega)
          have hnn_p : 0 ≤ ∏ j ∈ Finset.range m, (((N : ℝ) - (j : ℝ)) / ((N : ℝ) + 2 + (j : ℝ))) :=
            Finset.prod_nonneg fun j hj => div_nonneg (by
              have : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show j ≤ N by have := Finset.mem_range.1 hj; omega)
              linarith) (by positivity)
          have h2 : ((N : ℝ) - (m : ℝ)) / ((N : ℝ) + 2 + (m : ℝ)) ≤ 1 :=
            div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
          have h2nn : 0 ≤ ((N : ℝ) - (m : ℝ)) / ((N : ℝ) + 2 + (m : ℝ)) :=
            div_nonneg (by
              have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show m ≤ N by omega)
              linarith) (by positivity)
          nlinarith
      exact hsub k hk
    · simp [legKernelH, hk]
  have hnn : 0 ≤ legKernelH N l := by dsimp [legKernelH]; split_ifs <;> positivity
  have h0_eq : legKernelH N 0 = 1 := by simpa using hprod 0 (Nat.zero_le N)
  refine ⟨hnn, hle1_all l, h0_eq, fun hl => ⟨?_, ?_⟩⟩
  · have hlo_all : ∀ k ≤ N, 1 - (k : ℝ) * ((k : ℝ) + 1) / ((N : ℝ) + 1) ≤ legKernelH N k := by
      intro k
      induction k with
      | zero => intro _; simp [h0_eq]
      | succ m ih =>
        intro hk
        have hm : m ≤ N := by omega
        have hstep : legKernelH N (m + 1) = legKernelH N m * (((N : ℝ) - (m : ℝ)) / ((N : ℝ) + 2 + (m : ℝ))) := by
          rw [hprod (m + 1) hk, hprod m hm, Finset.prod_range_succ]
        rw [hstep]
        have hfrac : 1 - ((N : ℝ) - (m : ℝ)) / ((N : ℝ) + 2 + (m : ℝ)) ≤ 2 * ((m : ℝ) + 1) / ((N : ℝ) + 1) := by
          have hpos : (N : ℝ) + 2 + (m : ℝ) ≠ 0 := by positivity
          rw [show 1 - ((N : ℝ) - (m : ℝ)) / ((N : ℝ) + 2 + (m : ℝ)) = (2 * (m : ℝ) + 2) / ((N : ℝ) + 2 + (m : ℝ)) by
            field_simp; ring,
            show 2 * ((m : ℝ) + 1) = 2 * (m : ℝ) + 2 by ring]
          exact div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) + 2)
            (by positivity : (0 : ℝ) < (N : ℝ) + 1)
            (show (N : ℝ) + 1 ≤ (N : ℝ) + 2 + (m : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) m])
        have hfac_nn : 0 ≤ ((N : ℝ) - (m : ℝ)) / ((N : ℝ) + 2 + (m : ℝ)) :=
          div_nonneg (by
            have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
            linarith) (by positivity)
        have hfac_le : ((N : ℝ) - (m : ℝ)) / ((N : ℝ) + 2 + (m : ℝ)) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] : (N : ℝ) - (m : ℝ) ≤ (N : ℝ) + 2 + (m : ℝ)) (by positivity)
        have ihm := ih hm
        have hle_m := hle1_all m
        calc 1 - ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)
            = (1 - (m : ℝ) * ((m : ℝ) + 1) / ((N : ℝ) + 1)) - 2 * ((m : ℝ) + 1) / ((N : ℝ) + 1) := by
              push_cast; field_simp; ring
          _ ≤ legKernelH N m - 2 * ((m : ℝ) + 1) / ((N : ℝ) + 1) := sub_le_sub_right ihm _
          _ ≤ legKernelH N m - (1 - ((N : ℝ) - (m : ℝ)) / ((N : ℝ) + 2 + (m : ℝ))) := by linarith
          _ ≤ legKernelH N m * (((N : ℝ) - (m : ℝ)) / ((N : ℝ) + 2 + (m : ℝ))) := by nlinarith
    exact hlo_all l hl
  · rw [hprod l hl]
    have hpe : ∀ k ≤ N, ∏ j ∈ Finset.range k, (((N : ℝ) - (j : ℝ)) / ((N : ℝ) + 2 + (j : ℝ))) ≤
        ∏ j ∈ Finset.range k, Real.exp (-(2 * (j : ℝ) + 2) / ((N : ℝ) + 2 + (j : ℝ))) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hf : ((N : ℝ) - (m : ℝ)) / ((N : ℝ) + 2 + (m : ℝ)) ≤
            Real.exp (-(2 * (m : ℝ) + 2) / ((N : ℝ) + 2 + (m : ℝ))) := by
          have heq : ((N : ℝ) - (m : ℝ)) / ((N : ℝ) + 2 + (m : ℝ)) =
              (-(2 * (m : ℝ) + 2) / ((N : ℝ) + 2 + (m : ℝ))) + 1 := by
            have : (N : ℝ) + 2 + (m : ℝ) ≠ 0 := by positivity
            field_simp; ring
          rw [heq]; exact Real.add_one_le_exp _
        have hnn1 : 0 ≤ ∏ j ∈ Finset.range m, (((N : ℝ) - (j : ℝ)) / ((N : ℝ) + 2 + (j : ℝ))) :=
          Finset.prod_nonneg fun j hj => div_nonneg (by
            have : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show j ≤ N by have := Finset.mem_range.1 hj; omega)
            linarith) (by positivity)
        have hnn2 : 0 ≤ ((N : ℝ) - (m : ℝ)) / ((N : ℝ) + 2 + (m : ℝ)) :=
          div_nonneg (by
            have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show m ≤ N by omega)
            linarith) (by positivity)
        exact mul_le_mul (ihm (by omega)) hf hnn2 (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    calc ∏ j ∈ Finset.range l, ((N : ℝ) - (j : ℝ)) / ((N : ℝ) + 2 + (j : ℝ))
        ≤ ∏ j ∈ Finset.range l, Real.exp (-(2 * (j : ℝ) + 2) / ((N : ℝ) + 2 + (j : ℝ))) := hpe l hl
      _ = Real.exp (∑ j ∈ Finset.range l, -(2 * (j : ℝ) + 2) / ((N : ℝ) + 2 + (j : ℝ))) := by
          rw [← Real.exp_sum]
      _ ≤ Real.exp (-((l : ℝ) ^ 2) / (2 * ((N : ℝ) + 1))) := by
          apply Real.exp_le_exp.2
          have hsum : ∑ j ∈ Finset.range l, ((j : ℝ) + 1) / ((N : ℝ) + 1) ≤
              ∑ j ∈ Finset.range l, (2 * (j : ℝ) + 2) / ((N : ℝ) + 2 + (j : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show j ≤ N by have := Finset.mem_range.1 hj; omega)
            exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)
          have htri : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((j : ℝ) + 1) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
            intro k; induction k with
            | zero => simp
            | succ m ihm => rw [Finset.sum_range_succ, ihm]; push_cast; ring
          have hlo : (l : ℝ) ^ 2 / (2 * ((N : ℝ) + 1)) ≤
              ∑ j ∈ Finset.range l, (2 * (j : ℝ) + 2) / ((N : ℝ) + 2 + (j : ℝ)) := by
            calc (l : ℝ) ^ 2 / (2 * ((N : ℝ) + 1))
                ≤ ((l : ℝ) * ((l : ℝ) + 1) / 2) / ((N : ℝ) + 1) := by
                  rw [div_div, mul_comm (2 : ℝ)]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
              _ = (∑ j ∈ Finset.range l, ((j : ℝ) + 1)) / ((N : ℝ) + 1) := by rw [htri l]
              _ = ∑ j ∈ Finset.range l, ((j : ℝ) + 1) / ((N : ℝ) + 1) := Finset.sum_div _ _ _
              _ ≤ _ := hsum
          have hneg : ∑ j ∈ Finset.range l, -(2 * (j : ℝ) + 2) / ((N : ℝ) + 2 + (j : ℝ)) =
              -(∑ j ∈ Finset.range l, (2 * (j : ℝ) + 2) / ((N : ℝ) + 2 + (j : ℝ))) := by
            simp_rw [neg_div, Finset.sum_neg_distrib]
          rw [hneg, neg_div]; linarith

lemma leg_laplace {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (l : ℕ) (θ : ℝ) :
    ((P l (Real.cos θ) : ℝ) : ℂ) =
      (1 / (Real.pi : ℂ)) * ∫ φ in (0 : ℝ)..Real.pi,
        ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ)) ^ l := by
  induction l using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp only [h0, Complex.ofReal_one, pow_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    | 1 =>
      simp only [h1, pow_one]
      have hcos : ∫ φ in (0 : ℝ)..Real.pi, ((Real.cos φ : ℝ) : ℂ) = 0 := by
        have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
            HasDerivAt (fun x : ℝ => (Real.sin x : ℂ)) (Real.cos φ : ℂ) φ :=
          fun φ _ => (Real.hasDerivAt_sin φ).ofReal_comp
        have hc : Continuous (fun φ : ℝ => (Real.cos φ : ℂ)) := Complex.continuous_ofReal.comp Real.continuous_cos
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 Real.pi)]
        simp [Real.sin_pi]
      have hsp : ∫ φ in (0 : ℝ)..Real.pi, ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ)) =
          (∫ _ in (0 : ℝ)..Real.pi, (Real.cos θ : ℂ)) +
          Complex.I * (Real.sin θ : ℂ) * ∫ φ in (0 : ℝ)..Real.pi, (Real.cos φ : ℂ) := by
        have hc2 : Continuous (fun φ : ℝ => Complex.I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ)) := by fun_prop
        rw [intervalIntegral.integral_add intervalIntegrable_const (hc2.intervalIntegrable 0 Real.pi),
          intervalIntegral.integral_const_mul]
      rw [hsp, hcos, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    | m + 2 =>
      let c : ℂ := (Real.cos θ : ℂ)
      let s : ℂ := (Real.sin θ : ℂ)
      let z : ℝ → ℂ := fun φ => c + Complex.I * s * (Real.cos φ : ℂ)
      have hc_cont : ∀ k : ℕ, Continuous (fun φ : ℝ => z φ ^ k) := fun k => by dsimp [z]; fun_prop
      have hcs : c ^ 2 + s ^ 2 = 1 := by dsimp [c, s]; norm_cast; exact Real.cos_sq_add_sin_sq θ
      have hpoly : ∀ φ : ℝ,
          (((m : ℂ) + 2) * z φ ^ (m + 2) - (2 * (m : ℂ) + 3) * c * z φ ^ (m + 1) + ((m : ℂ) + 1) * z φ ^ m) =
          Complex.I * s * ((Real.cos φ : ℂ) * z φ ^ (m + 1) +
            ((m : ℂ) + 1) * (Real.sin φ : ℂ) * z φ ^ m * (-Complex.I * s * (Real.sin φ : ℂ))) := fun φ => by
        have hfp : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by norm_cast; exact Real.cos_sq_add_sin_sq φ
        have hz : z φ - c = Complex.I * s * (Real.cos φ : ℂ) := by dsimp [z]; ring
        have hs2 : s ^ 2 = 1 - c ^ 2 := by linear_combination hcs
        have hsin2 : (Real.sin φ : ℂ) ^ 2 = 1 - (Real.cos φ : ℂ) ^ 2 := by linear_combination hfp
        have hkey : s ^ 2 * (Real.sin φ : ℂ) ^ 2 = 1 - 2 * c * z φ + z φ ^ 2 := by
          calc s ^ 2 * (Real.sin φ : ℂ) ^ 2
              = s ^ 2 - (s * (Real.cos φ : ℂ)) ^ 2 := by rw [hsin2]; ring
            _ = (1 - c ^ 2) + (Complex.I * s * (Real.cos φ : ℂ)) ^ 2 := by
                rw [hs2]; linear_combination -(s * (Real.cos φ : ℂ)) ^ 2 * Complex.I_sq
            _ = (1 - c ^ 2) + (z φ - c) ^ 2 := by rw [hz]
            _ = 1 - 2 * c * z φ + z φ ^ 2 := by ring
        calc ((m : ℂ) + 2) * z φ ^ (m + 2) - (2 * (m : ℂ) + 3) * c * z φ ^ (m + 1) + ((m : ℂ) + 1) * z φ ^ m
            = (z φ - c) * z φ ^ (m + 1) + ((m : ℂ) + 1) * (1 - 2 * c * z φ + z φ ^ 2) * z φ ^ m := by ring
          _ = Complex.I * s * (Real.cos φ : ℂ) * z φ ^ (m + 1) +
              ((m : ℂ) + 1) * (s ^ 2 * (Real.sin φ : ℂ) ^ 2) * z φ ^ m := by rw [hz, hkey]
          _ = Complex.I * s * ((Real.cos φ : ℂ) * z φ ^ (m + 1) +
              ((m : ℂ) + 1) * (Real.sin φ : ℂ) * z φ ^ m * (-Complex.I * s * (Real.sin φ : ℂ))) := by
              linear_combination ((m : ℂ) + 1) * s ^ 2 * (Real.sin φ : ℂ) ^ 2 * z φ ^ m * Complex.I_sq
      have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun x : ℝ => Complex.I * s * ((Real.sin x : ℂ) * z x ^ (m + 1)))
            (((m : ℂ) + 2) * z φ ^ (m + 2) - (2 * (m : ℂ) + 3) * c * z φ ^ (m + 1) + ((m : ℂ) + 1) * z φ ^ m) φ := by
        intro φ _
        have hz_d : HasDerivAt z (-Complex.I * s * (Real.sin φ : ℂ)) φ := by
          have hc_d : HasDerivAt (fun x : ℝ => (Real.cos x : ℂ)) (-(Real.sin φ : ℂ)) φ := by
            simpa using (Real.hasDerivAt_cos φ).ofReal_comp
          exact (hc_d.const_mul (Complex.I * s) |>.const_add c).congr_deriv (by ring)
        have hzp := hz_d.pow (m + 1)
        have hsin_d : HasDerivAt (fun x : ℝ => (Real.sin x : ℂ)) (Real.cos φ : ℂ) φ :=
          (Real.hasDerivAt_sin φ).ofReal_comp
        exact ((hsin_d.mul hzp).const_mul (Complex.I * s)).congr_deriv (by
          dsimp only [Pi.pow_apply]; rw [hpoly φ]; push_cast; ring)
      have hint_zero : ∫ φ in (0 : ℝ)..Real.pi,
          (((m : ℂ) + 2) * z φ ^ (m + 2) - (2 * (m : ℂ) + 3) * c * z φ ^ (m + 1) + ((m : ℂ) + 1) * z φ ^ m) = 0 := by
        have hci : Continuous (fun φ : ℝ => ((m : ℂ) + 2) * z φ ^ (m + 2) - (2 * (m : ℂ) + 3) * c * z φ ^ (m + 1) + ((m : ℂ) + 1) * z φ ^ m) := by
          have := hc_cont (m + 2); have := hc_cont (m + 1); have := hc_cont m; fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hci.intervalIntegrable 0 Real.pi)]
        simp [Real.sin_pi]
      have hsplit : ((m : ℂ) + 2) * (∫ φ in (0 : ℝ)..Real.pi, z φ ^ (m + 2)) -
          (2 * (m : ℂ) + 3) * c * (∫ φ in (0 : ℝ)..Real.pi, z φ ^ (m + 1)) +
          ((m : ℂ) + 1) * (∫ φ in (0 : ℝ)..Real.pi, z φ ^ m) = 0 := by
        have hA : Continuous (fun φ : ℝ => ((m : ℂ) + 2) * z φ ^ (m + 2)) := (hc_cont (m + 2)).const_mul _
        have hB : Continuous (fun φ : ℝ => (2 * (m : ℂ) + 3) * c * z φ ^ (m + 1)) := (hc_cont (m + 1)).const_mul _
        have hC : Continuous (fun φ : ℝ => ((m : ℂ) + 1) * z φ ^ m) := (hc_cont m).const_mul _
        rw [← hint_zero,
          intervalIntegral.integral_add
            (f := fun φ => ((m : ℂ) + 2) * z φ ^ (m + 2) - (2 * (m : ℂ) + 3) * c * z φ ^ (m + 1))
            (g := fun φ => ((m : ℂ) + 1) * z φ ^ m)
            ((hA.sub hB).intervalIntegrable 0 Real.pi) (hC.intervalIntegrable 0 Real.pi),
          intervalIntegral.integral_sub
            (f := fun φ => ((m : ℂ) + 2) * z φ ^ (m + 2))
            (g := fun φ => (2 * (m : ℂ) + 3) * c * z φ ^ (m + 1))
            (hA.intervalIntegrable 0 Real.pi) (hB.intervalIntegrable 0 Real.pi),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hmul : ((m : ℂ) + 2) * ((1 / (Real.pi : ℂ)) * ∫ φ in (0 : ℝ)..Real.pi, z φ ^ (m + 2)) =
          (2 * (m : ℂ) + 3) * c * ((1 / (Real.pi : ℂ)) * ∫ φ in (0 : ℝ)..Real.pi, z φ ^ (m + 1)) -
          ((m : ℂ) + 1) * ((1 / (Real.pi : ℂ)) * ∫ φ in (0 : ℝ)..Real.pi, z φ ^ m) := by
        linear_combination (1 / (Real.pi : ℂ)) * hsplit
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      dsimp [z, c, s] at hmul ih1 ih0 ⊢
      rw [← ih1, ← ih0] at hmul
      have hrc : ((m : ℂ) + 2) * (P (m + 2) (Real.cos θ) : ℂ) =
          (2 * (m : ℂ) + 3) * (Real.cos θ : ℂ) * (P (m + 1) (Real.cos θ) : ℂ) -
          ((m : ℂ) + 1) * (P m (Real.cos θ) : ℂ) := by exact_mod_cast hrec m (Real.cos θ)
      have hne : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
      exact mul_left_cancel₀ hne (hrc.trans hmul.symm)

lemma leg_abs_le_one {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (l : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) : |P l u| ≤ 1 := by
  let θ : ℝ := Real.arccos u
  rw [← Real.cos_arccos hu.1 hu.2]
  have hl := leg_laplace h0 h1 hrec l θ
  have hn : |P l (Real.cos θ)| = ‖(P l (Real.cos θ) : ℂ)‖ := by simp [Complex.norm_real]
  rw [hn, hl, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hb : ‖∫ φ in (0 : ℝ)..Real.pi, ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ)) ^ l‖ ≤
      1 * |Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ _ => ?_
    rw [norm_pow]
    have hz1 : ‖(Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ)‖ ≤ 1 := by
      have hsq : ‖(Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ)‖ ^ 2 ≤ 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, one_mul, zero_add]
        have hc2 : Real.cos φ ^ 2 ≤ 1 := by nlinarith [Real.cos_sq_add_sin_sq φ, sq_nonneg (Real.sin φ)]
        nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.sin θ)]
      nlinarith [norm_nonneg ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ))]
    exact pow_le_one₀ (norm_nonneg _) hz1
  rw [sub_zero, abs_of_pos Real.pi_pos, one_mul] at hb
  calc (Real.pi)⁻¹ * ‖∫ φ in (0 : ℝ)..Real.pi, ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ)) ^ l‖
      ≤ (Real.pi)⁻¹ * Real.pi := mul_le_mul_of_nonneg_left hb (inv_nonneg.2 Real.pi_pos.le)
    _ = 1 := inv_mul_cancel₀ Real.pi_ne_zero

/-! ### Part 1b: Legendre addition theorem, kernel convolution, and discrete Laplacian -/

private lemma avg_exp_2pi (k : ℤ) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast; field_simp
  · have hnz : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hk)
    have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / (Complex.I * (k : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) φ := by
      intro φ _
      have ht : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ)) (Complex.I * (k : ℂ)) φ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (Complex.I * (k : ℂ))
      exact ((ht.cexp).div_const _).congr_deriv (by field_simp)
    have hc : Continuous (fun φ : ℝ => Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 (2 * Real.pi))]
    have hp : Complex.exp (Complex.I * (k : ℂ) * (2 * (Real.pi : ℂ))) = 1 := by
      rw [show Complex.I * (k : ℂ) * (2 * (Real.pi : ℂ)) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [show ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) by push_cast; rfl, hp]
    simp

private lemma continuous_sum_c {α : Type*} [TopologicalSpace α] (s : Finset ℕ) (f : ℕ → α → ℂ)
    (hcf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun φ => ∑ i ∈ s, f i φ) := by
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have hadd : (fun φ => ∑ i ∈ insert a t, f i φ) = fun φ => f a φ + ∑ i ∈ t, f i φ := by
      ext φ; exact Finset.sum_insert hat
    rw [hadd]
    exact (hcf a (Finset.mem_insert_self a t)).add (ih fun i hi => hcf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum_c (a b : ℝ) (s : Finset ℕ) (f : ℕ → ℝ → ℂ)
    (hcf : ∀ i ∈ s, Continuous (f i)) :
    ∫ φ in a..b, ∑ i ∈ s, f i φ = ∑ i ∈ s, ∫ φ in a..b, f i φ := by
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    have hadd : (fun φ => ∑ i ∈ insert x t, f i φ) = fun φ => f x φ + ∑ i ∈ t, f i φ := by
      ext φ; exact Finset.sum_insert hxt
    have h1 := (hcf x (Finset.mem_insert_self x t)).intervalIntegrable (μ := volume) a b
    have h2 := (continuous_sum_c t f fun i hi => hcf i (Finset.mem_insert_of_mem hi)).intervalIntegrable (μ := volume) a b
    rw [hadd, intervalIntegral.integral_add h1 h2, Finset.sum_insert hxt,
      ih fun i hi => hcf i (Finset.mem_insert_of_mem hi)]

private lemma cos_pow_avg_2pi (m : ℕ) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (Real.cos ψ : ℂ) ^ m =
    if m % 2 = 0 then ((Nat.choose m (m / 2) : ℕ) : ℂ) / (2 : ℂ) ^ m else 0 := by
  have hc : ∀ ψ : ℝ, (Real.cos ψ : ℂ) ^ m =
      (1 / (2 : ℂ) ^ m) * ∑ j ∈ Finset.range (m + 1), ((Nat.choose m j : ℕ) : ℂ) *
        Complex.exp (Complex.I * (((j : ℤ) - ((m - j : ℕ) : ℤ) : ℤ) : ℂ) * (ψ : ℂ)) := by
    intro ψ
    have hc1 : (Real.cos ψ : ℂ) = (Complex.exp (Complex.I * (ψ : ℂ)) + Complex.exp (Complex.I * (-(ψ : ℂ)))) / 2 := by
      rw [show Complex.I * (ψ : ℂ) = (ψ : ℂ) * Complex.I by ring,
        show Complex.I * (-(ψ : ℂ)) = ((-ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      simp only [Complex.ofReal_neg]; ring
    rw [hc1, div_pow, add_pow, one_div, inv_mul_eq_div]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have he : Complex.exp ((j : ℂ) * (Complex.I * (ψ : ℂ))) *
        Complex.exp (((m - j : ℕ) : ℂ) * (Complex.I * (-(ψ : ℂ)))) =
        Complex.exp (Complex.I * (((j : ℤ) - ((m - j : ℕ) : ℤ) : ℤ) : ℂ) * (ψ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← he]; ring
  simp_rw [hc]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_sum_c 0 (2 * Real.pi) (Finset.range (m + 1)) _ (fun j _ => by fun_prop),
    ← mul_assoc, mul_comm (1 / (2 * (Real.pi : ℂ))) (1 / (2 : ℂ) ^ m), mul_assoc, Finset.mul_sum]
  have heach : ∀ j ∈ Finset.range (m + 1),
      (1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ((Nat.choose m j : ℕ) : ℂ) *
          Complex.exp (Complex.I * (((j : ℤ) - ((m - j : ℕ) : ℤ) : ℤ) : ℂ) * (ψ : ℂ)) =
      if (j : ℤ) - ((m - j : ℕ) : ℤ) = 0 then ((Nat.choose m j : ℕ) : ℂ) else 0 := by
    intro j _
    rw [intervalIntegral.integral_const_mul, ← mul_assoc,
      mul_comm (1 / (2 * (Real.pi : ℂ))), mul_assoc, avg_exp_2pi]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl heach]
  split_ifs with hev
  · rw [Finset.sum_eq_single (m / 2)]
    · rw [ite_eq_left (by omega : ((m / 2 : ℕ) : ℤ) - ((m - m / 2 : ℕ) : ℤ) = 0)]; ring
    · intro j hj hne; exact ite_eq_right (by have := Finset.mem_range.1 hj; omega)
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [Finset.sum_eq_zero (fun j hj => ite_eq_right (by have := Finset.mem_range.1 hj; omega)), mul_zero]

private lemma phi_avg_trinom (l : ℕ) (a b c w wb : ℂ) (x2y2 z : ℂ) (hwwb : w * wb = x2y2) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (a * w * Complex.exp (Complex.I * (φ : ℂ)) +
       b * wb * Complex.exp (Complex.I * (-(φ : ℂ))) + c * z) ^ l =
    ∑ p ∈ Finset.range (l / 2 + 1),
      ((Nat.choose l (2 * p) : ℕ) : ℂ) * ((Nat.choose (2 * p) p : ℕ) : ℂ) *
      (a * b) ^ p * c ^ (l - 2 * p) * x2y2 ^ p * z ^ (l - 2 * p) := by
  have hexp : ∀ φ : ℝ,
      (a * w * Complex.exp (Complex.I * (φ : ℂ)) +
       b * wb * Complex.exp (Complex.I * (-(φ : ℂ))) + c * z) ^ l =
      ∑ m ∈ Finset.range (l + 1), ∑ p ∈ Finset.range (m + 1),
        ((Nat.choose l m : ℕ) : ℂ) * ((Nat.choose m p : ℕ) : ℂ) *
        (a * w) ^ p * (b * wb) ^ (m - p) * (c * z) ^ (l - m) *
        Complex.exp (Complex.I * (((p : ℤ) - ((m - p : ℕ) : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
    intro φ
    rw [add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [add_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_pow (a * w), mul_pow (b * wb), ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have he : Complex.exp ((p : ℂ) * (Complex.I * (φ : ℂ))) *
        Complex.exp (((m - p : ℕ) : ℂ) * (Complex.I * (-(φ : ℂ)))) =
        Complex.exp (Complex.I * (((p : ℤ) - ((m - p : ℕ) : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (a * w) ^ p * Complex.exp (↑p * (Complex.I * ↑φ)) *
          ((b * wb) ^ (m - p) * Complex.exp (↑(m - p) * (Complex.I * -↑φ))) *
          ↑(m.choose p) * (c * z) ^ (l - m) * ↑(l.choose m)
        = ↑(l.choose m) * ↑(m.choose p) * (a * w) ^ p * (b * wb) ^ (m - p) *
          (c * z) ^ (l - m) *
          (Complex.exp (↑p * (Complex.I * ↑φ)) * Complex.exp (↑(m - p) * (Complex.I * -↑φ))) := by ring
      _ = _ := by rw [he]
  simp_rw [hexp]
  rw [intervalIntegral_sum_c 0 (2 * Real.pi) (Finset.range (l + 1)) _
    (fun m _ => continuous_sum_c (Finset.range (m + 1)) _ fun p _ => by fun_prop), Finset.mul_sum]
  have heval : ∀ m ∈ Finset.range (l + 1),
      (1 / (2 * (Real.pi : ℂ))) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∑ p ∈ Finset.range (m + 1),
          ((Nat.choose l m : ℕ) : ℂ) * ((Nat.choose m p : ℕ) : ℂ) *
          (a * w) ^ p * (b * wb) ^ (m - p) * (c * z) ^ (l - m) *
          Complex.exp (Complex.I * (((p : ℤ) - ((m - p : ℕ) : ℤ) : ℤ) : ℂ) * (φ : ℂ)) =
      if m % 2 = 0 then
        ((Nat.choose l m : ℕ) : ℂ) * ((Nat.choose m (m / 2) : ℕ) : ℂ) *
        (a * b) ^ (m / 2) * c ^ (l - m) * x2y2 ^ (m / 2) * z ^ (l - m)
      else 0 := by
    intro m _
    rw [intervalIntegral_sum_c 0 (2 * Real.pi) (Finset.range (m + 1)) _ (fun p _ => by fun_prop),
      Finset.mul_sum]
    have heach : ∀ p ∈ Finset.range (m + 1),
        (1 / (2 * (Real.pi : ℂ))) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ((Nat.choose l m : ℕ) : ℂ) * ((Nat.choose m p : ℕ) : ℂ) *
          (a * w) ^ p * (b * wb) ^ (m - p) * (c * z) ^ (l - m) *
          Complex.exp (Complex.I * (((p : ℤ) - ((m - p : ℕ) : ℤ) : ℤ) : ℂ) * (φ : ℂ)) =
        if (p : ℤ) - ((m - p : ℕ) : ℤ) = 0 then
          ((Nat.choose l m : ℕ) : ℂ) * ((Nat.choose m p : ℕ) : ℂ) *
          (a * w) ^ p * (b * wb) ^ (m - p) * (c * z) ^ (l - m)
        else 0 := by
      intro p _
      rw [intervalIntegral.integral_const_mul, ← mul_assoc,
        mul_comm (1 / (2 * (Real.pi : ℂ))), mul_assoc, avg_exp_2pi]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl heach]
    split_ifs with hev
    · have hmem : m / 2 ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
      rw [Finset.sum_eq_single (m / 2)]
      · rw [ite_eq_left (by omega : ((m / 2 : ℕ) : ℤ) - ((m - m / 2 : ℕ) : ℤ) = 0),
          show m - m / 2 = m / 2 by omega, mul_pow, mul_pow, mul_pow]
        calc ↑(l.choose m) * ↑(m.choose (m / 2)) * (a ^ (m / 2) * w ^ (m / 2)) *
              (b ^ (m / 2) * wb ^ (m / 2)) * (c ^ (l - m) * z ^ (l - m))
            = ↑(l.choose m) * ↑(m.choose (m / 2)) * (a * b) ^ (m / 2) *
              c ^ (l - m) * (w * wb) ^ (m / 2) * z ^ (l - m) := by
              rw [mul_pow, mul_pow]; ring
          _ = _ := by rw [hwwb]
      · intro p hp hne; exact ite_eq_right (by have := Finset.mem_range.1 hp; omega)
      · intro h; exact absurd hmem h
    · exact Finset.sum_eq_zero fun p hp => ite_eq_right (by have := Finset.mem_range.1 hp; omega)
  rw [Finset.sum_congr rfl heval, ← Finset.sum_filter]
  refine Finset.sum_bij (fun m _ => m / 2)
    (fun m hm => by simp only [Finset.mem_filter, Finset.mem_range] at hm; exact Finset.mem_range.2 (by omega))
    (fun m1 hm1 m2 hm2 h => by simp only [Finset.mem_filter, Finset.mem_range] at hm1 hm2; omega)
    (fun p hp => by
      have hp_lt := Finset.mem_range.1 hp
      exact ⟨2 * p, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩, by omega⟩)
    (fun m hm => by
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      rw [show 2 * (m / 2) = m by omega])

lemma leg_addition {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (l : ℕ) (α β : ℝ) :
    (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      P l (Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos φ) =
    P l (Real.cos α) * P l (Real.cos β) := by
  have hlap_2pi : ∀ (θ : ℝ),
      ((P l (Real.cos θ) : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) * (Real.cos ψ : ℂ)) ^ l := by
    intro θ
    let f : ℝ → ℂ := fun ψ => ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) * (Real.cos ψ : ℂ)) ^ l
    have hfc : Continuous f := by dsimp [f]; fun_prop
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable (μ := volume) 0 Real.pi) (hfc.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
    have hsym : ∫ ψ in Real.pi..(2 * Real.pi), f ψ = ∫ ψ in (0 : ℝ)..Real.pi, f ψ := by
      have h1s := intervalIntegral.integral_comp_sub_left f (2 * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
      have heq : (fun ψ : ℝ => f (2 * Real.pi - ψ)) = f := by
        ext ψ; dsimp [f]; rw [Real.cos_two_pi_sub]
      rw [heq, show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at h1s
      exact h1s.symm
    have htot : ∫ ψ in (0 : ℝ)..(2 * Real.pi), f ψ = 2 * ∫ ψ in (0 : ℝ)..Real.pi, f ψ := by
      rw [← hsp, hsym]; ring
    rw [htot, leg_laplace h0 h1 hrec l θ]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    dsimp [f]; field_simp
  -- For any real a, b, c with a^2 + b^2 + c^2 = r^2, the psi-average of (c + i*(a cos psi + b sin psi))^l
  -- equals r^l * P_l(c / r) (and equals 0 if r = 0, l ≥ 1).
  have hrot_psi : ∀ (a b c : ℝ),
      (1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ((c : ℂ) + Complex.I * ((a : ℂ) * (Real.cos ψ : ℂ) + (b : ℂ) * (Real.sin ψ : ℂ))) ^ l =
      let r := Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)
      if r = 0 then (if l = 0 then 1 else 0) else ((r : ℂ) ^ l) * (P l (c / r) : ℂ) := by
    intro a b c
    set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)
    set s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    by_cases hr : r = 0
    · have habc : a ^ 2 + b ^ 2 + c ^ 2 = 0 := by
        have := Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2)
        change r ^ 2 = _ at this; rw [hr] at this; linarith
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
      have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
      simp only [hr, ↓reduceIte]
      by_cases hl : l = 0
      · subst hl; simp only [↓reduceIte, pow_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
        push_cast; field_simp
      · simp [ha, hb, hc, hl, zero_pow hl]
    · simp only [hr, ↓reduceIte]
      have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      have hr2 : r ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
      have hs2 : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      have hcr_le : |c / r| ≤ 1 := by
        rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
        nlinarith [sq_nonneg (|c|), sq_abs c, sq_nonneg a, sq_nonneg b]
      let θ : ℝ := Real.arccos (c / r)
      have hcosθ : Real.cos θ = c / r := Real.cos_arccos (abs_le.1 hcr_le).1 (abs_le.1 hcr_le).2
      have hsinθ : Real.sin θ = s / r := by
        rw [Real.sin_arccos]
        have : 1 - (c / r) ^ 2 = (s / r) ^ 2 := by
          field_simp; nlinarith [hr2, hs2]
        rw [this, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hr_pos.le)]
      by_cases hs : s = 0
      · have hs0 : a ^ 2 + b ^ 2 = 0 := by rw [← hs2, hs]; ring
        have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have hsin0 : Real.sin θ = 0 := by rw [hsinθ, hs, zero_div]
        rw [← hcosθ, hlap_2pi θ]
        simp only [ha, hb, hsin0, Complex.ofReal_zero, mul_zero, add_zero, zero_mul,
          intervalIntegral.integral_const, sub_zero, Complex.real_smul]
        rw [hcosθ]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
        push_cast; rw [div_pow]; field_simp
      · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
        let ψ₀ : ℝ := Complex.arg ((a : ℂ) + Complex.I * (b : ℂ))
        have hnm : ‖(a : ℂ) + Complex.I * (b : ℂ)‖ = s := by
          have hsq : ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = s ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, one_mul, zero_add, add_zero]
            nlinarith [hs2]
          nlinarith [norm_nonneg ((a : ℂ) + Complex.I * (b : ℂ))]
        have hca : a = s * Real.cos ψ₀ := by
          have := Complex.cos_arg (x := (a : ℂ) + Complex.I * (b : ℂ)) (by
            intro h; rw [h, norm_zero] at hnm; exact hs hnm.symm)
          rw [hnm] at this
          simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at this
          have := congr_arg (fun x => s * x) this
          field_simp at this; linarith
        have hsb : b = s * Real.sin ψ₀ := by
          have := Complex.sin_arg ((a : ℂ) + Complex.I * (b : ℂ))
          rw [hnm] at this
          simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, one_mul, zero_add] at this
          have := congr_arg (fun x => s * x) this
          field_simp at this; linarith
        have hcomb : ∀ ψ : ℝ, a * Real.cos ψ + b * Real.sin ψ = s * Real.cos (ψ - ψ₀) := fun ψ => by
          rw [hca, hsb, Real.cos_sub]; ring
        have heq_f : (fun ψ : ℝ => ((c : ℂ) + Complex.I * ((a : ℂ) * (Real.cos ψ : ℂ) + (b : ℂ) * (Real.sin ψ : ℂ))) ^ l) =
            fun ψ : ℝ => (r : ℂ) ^ l * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) * (Real.cos (ψ - ψ₀) : ℂ)) ^ l := by
          ext ψ
          have h1e : (a : ℂ) * (Real.cos ψ : ℂ) + (b : ℂ) * (Real.sin ψ : ℂ) = (s : ℂ) * (Real.cos (ψ - ψ₀) : ℂ) := by
            exact_mod_cast hcomb ψ
          rw [h1e, ← mul_pow, mul_add, hcosθ, hsinθ]
          have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
          congr 1; push_cast; field_simp
        rw [heq_f, intervalIntegral.integral_const_mul]
        let g : ℝ → ℂ := fun ψ => ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) * (Real.cos ψ : ℂ)) ^ l
        have hper : Function.Periodic g (2 * Real.pi) := fun ψ => by
          dsimp [g]; rw [Real.cos_add_two_pi]
        have hsh : ∫ ψ in (0 : ℝ)..(2 * Real.pi), g (ψ - ψ₀) = ∫ ψ in (0 : ℝ)..(2 * Real.pi), g ψ := by
          have := intervalIntegral.integral_comp_sub_right g ψ₀ (a := (0 : ℝ)) (b := 2 * Real.pi)
          rw [this, zero_sub, show 2 * Real.pi - ψ₀ = -ψ₀ + 2 * Real.pi by ring]
          simpa using hper.intervalIntegral_add_eq (-ψ₀) 0
        change (1 / (2 * (Real.pi : ℂ))) * ((r : ℂ) ^ l * ∫ ψ in (0 : ℝ)..(2 * Real.pi), g (ψ - ψ₀)) = _
        rw [hsh, ← mul_assoc, mul_comm (1 / (2 * (Real.pi : ℂ))) ((r : ℂ) ^ l), mul_assoc, ← hlap_2pi θ, hcosθ]
  -- Define Q(x, y, z) by averaging H(R_phi (x, y, z)) over phi in [0, 2*pi]
  let Qfn : ℝ → ℝ → ℝ → ℂ := fun x y z =>
    (1 / (2 * (Real.pi : ℂ))) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        let u := x * Real.cos φ - y * Real.sin φ
        let v := x * Real.sin φ + y * Real.cos φ
        let A := u * Real.cos β - z * Real.sin β
        let B := v
        let C := u * Real.sin β + z * Real.cos β
        ((C : ℂ) + Complex.I * ((A : ℂ) * (Real.cos ψ : ℂ) + (B : ℂ) * (Real.sin ψ : ℂ))) ^ l
  -- Expand as sum over p = 0..l/2 of d_p * (x^2 + y^2)^p * z^(l - 2p)
  -- via writing u = (w*e^{i*phi} + conj(w)*e^{-i*phi})/2, v = (w*e^{i*phi} - conj(w)*e^{-i*phi})/(2i)!
  let expI : ℝ → ℂ := fun φ => Complex.exp (Complex.I * (φ : ℂ))
  have havg_exp : ∀ (k : ℤ), (1 / (2 * (Real.pi : ℂ))) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) = if k = 0 then 1 else 0 := by
    intro k
    split_ifs with hk
    · subst hk; simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast; field_simp
    · have hnz : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hk)
      have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / (Complex.I * (k : ℂ)))
            (Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) φ := by
        intro φ _
        have ht : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ)) (Complex.I * (k : ℂ)) φ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (Complex.I * (k : ℂ))
        exact ((ht.cexp).div_const _).congr_deriv (by field_simp)
      have hc : Continuous (fun φ : ℝ => Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 (2 * Real.pi))]
      have hp : Complex.exp (Complex.I * (k : ℂ) * (2 * (Real.pi : ℂ))) = 1 := by
        rw [show Complex.I * (k : ℂ) * (2 * (Real.pi : ℂ)) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I k
      rw [show ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) by push_cast; rfl, hp]
      simp
  -- Write the integrand as a polynomial in (w * e^{i*phi}), (w_bar * e^{-i*phi}), z with coeffs depending on (psi, beta)!
  let coeffP : ℝ → ℂ := fun ψ => ((Real.cos β : ℂ) + Complex.I * (Real.sin β : ℂ) * (Real.cos ψ : ℂ)) / 2
  let coeffM : ℝ → ℂ := fun ψ => ((Real.cos β : ℂ) + Complex.I * (Real.sin β : ℂ) * (Real.cos ψ : ℂ)) / 2
  let coeffA : ℝ → ℂ := fun ψ => ((Real.sin β : ℂ) + Complex.I * (Real.cos β : ℂ) * (Real.cos ψ : ℂ) + (Real.sin ψ : ℂ)) / 2
  let coeffB : ℝ → ℂ := fun ψ => ((Real.sin β : ℂ) + Complex.I * (Real.cos β : ℂ) * (Real.cos ψ : ℂ) - (Real.sin ψ : ℂ)) / 2
  let coeffC : ℝ → ℂ := fun ψ => (Real.cos β : ℂ) - Complex.I * (Real.sin β : ℂ) * (Real.cos ψ : ℂ)
  have hAB : ∀ ψ : ℝ, 4 * coeffA ψ * coeffB ψ = -(coeffC ψ ^ 2) := fun ψ => by
    dsimp [coeffA, coeffB, coeffC]
    have hc2 : (Real.cos β : ℂ) ^ 2 + (Real.sin β : ℂ) ^ 2 = 1 := by norm_cast; exact Real.cos_sq_add_sin_sq β
    have hp2 : (Real.cos ψ : ℂ) ^ 2 + (Real.sin ψ : ℂ) ^ 2 = 1 := by norm_cast; exact Real.cos_sq_add_sin_sq ψ
    have hstep1 : 4 * (((Real.sin β : ℂ) + Complex.I * (Real.cos β : ℂ) * (Real.cos ψ : ℂ) + (Real.sin ψ : ℂ)) / 2) *
        (((Real.sin β : ℂ) + Complex.I * (Real.cos β : ℂ) * (Real.cos ψ : ℂ) - (Real.sin ψ : ℂ)) / 2) =
        ((Real.sin β : ℂ) + Complex.I * (Real.cos β : ℂ) * (Real.cos ψ : ℂ)) ^ 2 - (Real.sin ψ : ℂ) ^ 2 := by ring
    rw [hstep1]
    linear_combination ((Real.cos β : ℂ) ^ 2 + (Real.sin β : ℂ) ^ 2) * (Real.cos ψ : ℂ) ^ 2 * Complex.I_sq + hc2 - hp2 -
      (Real.cos ψ : ℂ) ^ 2 * hc2
  -- WAIT: look at the formula we just derived for coeffA*coeffB = -coeffC^2 / 4!
  -- Now expand (coeffA * w * e^{i phi} + coeffB * conj w * e^{-i phi} + coeffC * z)^l!
  let dp : ℕ → ℂ := fun p =>
    (1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      ((Nat.choose l (2 * p) : ℕ) : ℂ) * ((Nat.choose (2 * p) p : ℕ) : ℂ) *
      (coeffA ψ * coeffB ψ) ^ p * (coeffC ψ) ^ (l - 2 * p)
  have hQ_eq : ∀ (x y z : ℝ), Qfn x y z =
      ∑ p ∈ Finset.range (l / 2 + 1), dp p * (((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ p) * ((z : ℂ) ^ (l - 2 * p)) := by
    intro x y z
    let w : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
    let wb : ℂ := (x : ℂ) - Complex.I * (y : ℂ)
    have hwwb : w * wb = ((x ^ 2 + y ^ 2 : ℝ) : ℂ) := by
      dsimp [w, wb]; push_cast; linear_combination -(y : ℂ) ^ 2 * Complex.I_sq
    have hlin : ∀ (φ ψ : ℝ),
        let u := x * Real.cos φ - y * Real.sin φ
        let v := x * Real.sin φ + y * Real.cos φ
        let A := u * Real.cos β - z * Real.sin β
        let B := v
        let C := u * Real.sin β + z * Real.cos β
        ((C : ℂ) + Complex.I * ((A : ℂ) * (Real.cos ψ : ℂ) + (B : ℂ) * (Real.sin ψ : ℂ))) =
        coeffA ψ * w * Complex.exp (Complex.I * (φ : ℂ)) +
        coeffB ψ * wb * Complex.exp (Complex.I * (-(φ : ℂ))) + coeffC ψ * (z : ℂ) := by
      intro φ ψ
      have hu : ((x * Real.cos φ - y * Real.sin φ : ℝ) : ℂ) =
          (w * Complex.exp (Complex.I * (φ : ℂ)) + wb * Complex.exp (Complex.I * (-(φ : ℂ)))) / 2 := by
        rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
          show Complex.I * (-(φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        dsimp [w, wb]
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
        linear_combination -((y : ℂ) * (Real.sin φ : ℂ)) * Complex.I_sq
      have hv : ((x * Real.sin φ + y * Real.cos φ : ℝ) : ℂ) =
          (w * Complex.exp (Complex.I * (φ : ℂ)) - wb * Complex.exp (Complex.I * (-(φ : ℂ)))) / (2 * Complex.I) := by
        rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
          show Complex.I * (-(φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        dsimp [w, wb]
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
        have hi : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
        field_simp
        ring_nf
      dsimp [coeffA, coeffB, coeffC]
      have h1r : ((x * Real.cos φ - y * Real.sin φ : ℝ) : ℂ) = (w * Complex.exp (Complex.I * (φ : ℂ)) + wb * Complex.exp (Complex.I * (-(φ : ℂ)))) / 2 := hu
      have h2r : ((x * Real.sin φ + y * Real.cos φ : ℝ) : ℂ) = (w * Complex.exp (Complex.I * (φ : ℂ)) - wb * Complex.exp (Complex.I * (-(φ : ℂ)))) / (2 * Complex.I) := hv
      rw [show (((x * Real.cos φ - y * Real.sin φ) * Real.sin β + z * Real.cos β : ℝ) : ℂ) =
          ((x * Real.cos φ - y * Real.sin φ : ℝ) : ℂ) * (Real.sin β : ℂ) + (z : ℂ) * (Real.cos β : ℂ) by push_cast; ring,
        show (((x * Real.cos φ - y * Real.sin φ) * Real.cos β - z * Real.sin β : ℝ) : ℂ) =
          ((x * Real.cos φ - y * Real.sin φ : ℝ) : ℂ) * (Real.cos β : ℂ) - (z : ℂ) * (Real.sin β : ℂ) by push_cast; ring,
        h1r, h2r]
      have hi : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp; ring
    -- Use Fubini to swap phi and psi, then average phi term by term!
    dsimp [Qfn]
    have hswap : (∫ φ in (0 : ℝ)..(2 * Real.pi), (1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ((let u := x * Real.cos φ - y * Real.sin φ; let v := x * Real.sin φ + y * Real.cos φ;
            let A := u * Real.cos β - z * Real.sin β; let B := v; let C := u * Real.sin β + z * Real.cos β
            ((C : ℂ) + Complex.I * ((A : ℂ) * (Real.cos ψ : ℂ) + (B : ℂ) * (Real.sin ψ : ℂ))) ^ l))) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (coeffA ψ * w * Complex.exp (Complex.I * (φ : ℂ)) +
           coeffB ψ * wb * Complex.exp (Complex.I * (-(φ : ℂ))) + coeffC ψ * (z : ℂ)) ^ l := by
      let g : ℝ → ℝ → ℂ := fun φ ψ =>
        (coeffA ψ * w * Complex.exp (Complex.I * (φ : ℂ)) +
         coeffB ψ * wb * Complex.exp (Complex.I * (-(φ : ℂ))) + coeffC ψ * (z : ℂ)) ^ l
      have hrw : ∀ φ ψ : ℝ,
          ((let u := x * Real.cos φ - y * Real.sin φ; let v := x * Real.sin φ + y * Real.cos φ;
            let A := u * Real.cos β - z * Real.sin β; let B := v; let C := u * Real.sin β + z * Real.cos β
            ((C : ℂ) + Complex.I * ((A : ℂ) * (Real.cos ψ : ℂ) + (B : ℂ) * (Real.sin ψ : ℂ))) ^ l)) = g φ ψ :=
        fun φ ψ => congrArg (· ^ l) (hlin φ ψ)
      have hcA : Continuous coeffA := by
        change Continuous (fun ψ : ℝ => ((Real.sin β : ℂ) + Complex.I * (Real.cos β : ℂ) * (Real.cos ψ : ℂ) + (Real.sin ψ : ℂ)) / 2)
        exact ((continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos))).add
          (Complex.continuous_ofReal.comp Real.continuous_sin)).div_const 2
      have hcB : Continuous coeffB := by
        change Continuous (fun ψ : ℝ => ((Real.sin β : ℂ) + Complex.I * (Real.cos β : ℂ) * (Real.cos ψ : ℂ) - (Real.sin ψ : ℂ)) / 2)
        exact ((continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos))).sub
          (Complex.continuous_ofReal.comp Real.continuous_sin)).div_const 2
      have hcC : Continuous coeffC := by
        change Continuous (fun ψ : ℝ => (Real.cos β : ℂ) - Complex.I * (Real.sin β : ℂ) * (Real.cos ψ : ℂ))
        exact continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos))
      have hcg : Continuous (Function.uncurry g) := by
        have h1c : Continuous (fun p : ℝ × ℝ => coeffA p.2) := hcA.comp continuous_snd
        have h2c : Continuous (fun p : ℝ × ℝ => coeffB p.2) := hcB.comp continuous_snd
        have h3c : Continuous (fun p : ℝ × ℝ => coeffC p.2) := hcC.comp continuous_snd
        have he1 : Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * (p.1 : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
        have he2 : Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * (-(p.1 : ℂ)))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst).neg)
        exact (((h1c.mul continuous_const).mul he1).add ((h2c.mul continuous_const).mul he2) |>.add
          (h3c.mul continuous_const)).pow l
      have hInt : IntegrableOn (Function.uncurry g)
          (Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) (volume.prod volume) :=
        (hcg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      have hLHS_eq : ∫ φ in (0 : ℝ)..(2 * Real.pi), (1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ((let u := x * Real.cos φ - y * Real.sin φ; let v := x * Real.sin φ + y * Real.cos φ;
            let A := u * Real.cos β - z * Real.sin β; let B := v; let C := u * Real.sin β + z * Real.cos β
            ((C : ℂ) + Complex.I * ((A : ℂ) * (Real.cos ψ : ℂ) + (B : ℂ) * (Real.sin ψ : ℂ))) ^ l)) =
          ∫ φ in (0 : ℝ)..(2 * Real.pi), (1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), g φ ψ := by
        have hfun : (fun φ ψ : ℝ =>
            ((let u := x * Real.cos φ - y * Real.sin φ; let v := x * Real.sin φ + y * Real.cos φ;
              let A := u * Real.cos β - z * Real.sin β; let B := v; let C := u * Real.sin β + z * Real.cos β
              ((C : ℂ) + Complex.I * ((A : ℂ) * (Real.cos ψ : ℂ) + (B : ℂ) * (Real.sin ψ : ℂ))) ^ l))) = g :=
          funext fun φ => funext fun ψ => hrw φ ψ
        exact congrArg (fun F : ℝ → ℝ → ℂ =>
          ∫ φ in (0 : ℝ)..(2 * Real.pi), (1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F φ ψ) hfun
      have hpull_c : (∫ φ in (0 : ℝ)..(2 * Real.pi), (1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), g φ ψ) =
          (1 / (2 * (Real.pi : ℂ))) * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi), g φ ψ :=
        intervalIntegral.integral_const_mul _ _
      have hsw : ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi), g φ ψ =
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ ψ := by
        simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        have hInt' : Integrable (Function.uncurry g)
            ((volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
          rw [Measure.prod_restrict]; exact hInt
        exact MeasureTheory.integral_integral_swap hInt'
      exact (hLHS_eq.trans hpull_c).trans (congrArg (fun t : ℂ => (1 / (2 * (Real.pi : ℂ))) * t) hsw)
    rw [hswap]
    have hphi_avg : ∀ ψ : ℝ,
        (1 / (2 * (Real.pi : ℂ))) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (coeffA ψ * w * Complex.exp (Complex.I * (φ : ℂ)) +
           coeffB ψ * wb * Complex.exp (Complex.I * (-(φ : ℂ))) + coeffC ψ * (z : ℂ)) ^ l =
        ∑ p ∈ Finset.range (l / 2 + 1),
          ((Nat.choose l (2 * p) : ℕ) : ℂ) * ((Nat.choose (2 * p) p : ℕ) : ℂ) *
          (coeffA ψ * coeffB ψ) ^ p * (coeffC ψ) ^ (l - 2 * p) *
          (((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ p) * ((z : ℂ) ^ (l - 2 * p)) :=
      fun ψ => phi_avg_trinom l (coeffA ψ) (coeffB ψ) (coeffC ψ) w wb ((x ^ 2 + y ^ 2 : ℝ) : ℂ) (z : ℂ) hwwb
    -- Pull (1/(2*pi)) * integral_phi inside integral_psi using hphi_avg!
    rw [show (1 / (2 * (Real.pi : ℂ))) * ((1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            (coeffA ψ * w * Complex.exp (Complex.I * (φ : ℂ)) +
             coeffB ψ * wb * Complex.exp (Complex.I * (-(φ : ℂ))) + coeffC ψ * (z : ℂ)) ^ l) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (1 / (2 * (Real.pi : ℂ))) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            (coeffA ψ * w * Complex.exp (Complex.I * (φ : ℂ)) +
             coeffB ψ * wb * Complex.exp (Complex.I * (-(φ : ℂ))) + coeffC ψ * (z : ℂ)) ^ l by
      rw [intervalIntegral.integral_const_mul]]
    simp_rw [hphi_avg]
    have hcA' : Continuous coeffA :=
      ((continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos))).add
        (Complex.continuous_ofReal.comp Real.continuous_sin)).div_const 2
    have hcB' : Continuous coeffB :=
      ((continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos))).sub
        (Complex.continuous_ofReal.comp Real.continuous_sin)).div_const 2
    have hcC' : Continuous coeffC :=
      continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos))
    rw [intervalIntegral_sum_c 0 (2 * Real.pi) (Finset.range (l / 2 + 1))
      (fun p ψ => ((Nat.choose l (2 * p) : ℕ) : ℂ) * ((Nat.choose (2 * p) p : ℕ) : ℂ) *
        (coeffA ψ * coeffB ψ) ^ p * (coeffC ψ) ^ (l - 2 * p) *
        (((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ p) * ((z : ℂ) ^ (l - 2 * p)))
      (fun p _ => (((continuous_const.mul ((hcA'.mul hcB').pow p)).mul (hcC'.pow (l - 2 * p))).mul
        continuous_const).mul continuous_const), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [dp]
    have hrew : (fun ψ : ℝ => ((Nat.choose l (2 * p) : ℕ) : ℂ) * ((Nat.choose (2 * p) p : ℕ) : ℂ) *
        (coeffA ψ * coeffB ψ) ^ p * (coeffC ψ) ^ (l - 2 * p) *
        (((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ p) * ((z : ℂ) ^ (l - 2 * p))) =
        fun ψ => ((((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ p) * ((z : ℂ) ^ (l - 2 * p))) *
          (((Nat.choose l (2 * p) : ℕ) : ℂ) * ((Nat.choose (2 * p) p : ℕ) : ℂ) *
            (coeffA ψ * coeffB ψ) ^ p * (coeffC ψ) ^ (l - 2 * p)) := by ext ψ; ring
    rw [hrew, intervalIntegral.integral_const_mul]; ring
  -- Compute dp p DIRECTLY from hAB: 4 * coeffA * coeffB = -coeffC^2!!
  have hdp_eq : ∀ p ∈ Finset.range (l / 2 + 1),
      dp p = dp 0 * ((-1 : ℂ) ^ p * ((Nat.choose l (2 * p) : ℕ) : ℂ) * ((Nat.choose (2 * p) p : ℕ) : ℂ) / (4 : ℂ) ^ p) := by
    intro p _
    dsimp [dp]
    have h0_eq : (1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ((Nat.choose l 0 : ℕ) : ℂ) * ((Nat.choose 0 0 : ℕ) : ℂ) * (coeffA ψ * coeffB ψ) ^ 0 * coeffC ψ ^ l =
        (1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), coeffC ψ ^ l := by
      congr 1; exact intervalIntegral.integral_congr fun ψ _ => by simp
    rw [h0_eq]
    have hpt : ∀ ψ : ℝ, (coeffA ψ * coeffB ψ) ^ p * coeffC ψ ^ (l - 2 * p) =
        ((-1 : ℂ) ^ p / (4 : ℂ) ^ p) * coeffC ψ ^ l := fun ψ => by
      have hab : coeffA ψ * coeffB ψ = -(coeffC ψ ^ 2) / 4 := by
        have := hAB ψ; linear_combination this / 4
      rw [hab, div_pow, neg_pow, ← pow_mul]
      have hp_le : 2 * p ≤ l := by have := Finset.mem_range.1 ‹_›; omega
      calc (-1 : ℂ) ^ p * coeffC ψ ^ (2 * p) / (4 : ℂ) ^ p * coeffC ψ ^ (l - 2 * p)
          = ((-1 : ℂ) ^ p / (4 : ℂ) ^ p) * (coeffC ψ ^ (2 * p) * coeffC ψ ^ (l - 2 * p)) := by ring
        _ = ((-1 : ℂ) ^ p / (4 : ℂ) ^ p) * coeffC ψ ^ l := by rw [← pow_add, show 2 * p + (l - 2 * p) = l by omega]
    have hrew : (fun ψ : ℝ => ((Nat.choose l (2 * p) : ℕ) : ℂ) * ((Nat.choose (2 * p) p : ℕ) : ℂ) *
        (coeffA ψ * coeffB ψ) ^ p * coeffC ψ ^ (l - 2 * p)) =
        fun ψ => (((-1 : ℂ) ^ p * ((Nat.choose l (2 * p) : ℕ) : ℂ) * ((Nat.choose (2 * p) p : ℕ) : ℂ) / (4 : ℂ) ^ p)) *
          coeffC ψ ^ l := by
      ext ψ; linear_combination ((Nat.choose l (2 * p) : ℕ) : ℂ) * ((Nat.choose (2 * p) p : ℕ) : ℂ) * hpt ψ
    rw [hrew, intervalIntegral.integral_const_mul]; ring
  -- Evaluate dp 0 = P_l(cos beta), and the sum = P_l(cos alpha)!!
  have hdp0 : dp 0 = (P l (Real.cos β) : ℂ) := by
    have := hQ_eq 0 0 1
    simp only [Complex.ofReal_one] at this
    have hsum : ∑ p ∈ Finset.range (l / 2 + 1), dp p * (((0 ^ 2 + 0 ^ 2 : ℝ) : ℂ) ^ p) * ((1 : ℂ) ^ (l - 2 * p)) = dp 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro p _ hp; simp [zero_pow hp]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    rw [hsum] at this
    rw [← this]
    dsimp [Qfn]
    have hinner : ∀ φ : ℝ,
        (1 / (2 * (Real.pi : ℂ))) * (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          let u := (0 : ℝ) * Real.cos φ - 0 * Real.sin φ
          let v := (0 : ℝ) * Real.sin φ + 0 * Real.cos φ
          let A := u * Real.cos β - 1 * Real.sin β
          let B := v
          let C := u * Real.sin β + 1 * Real.cos β
          ((C : ℂ) + Complex.I * ((A : ℂ) * (Real.cos ψ : ℂ) + (B : ℂ) * (Real.sin ψ : ℂ))) ^ l) =
        (P l (Real.cos β) : ℂ) := by
      intro φ
      have hr := hrot_psi (-Real.sin β) 0 (Real.cos β)
      have hsq : Real.sqrt ((-Real.sin β) ^ 2 + 0 ^ 2 + Real.cos β ^ 2) = 1 := by
        rw [show (-Real.sin β) ^ 2 + 0 ^ 2 + Real.cos β ^ 2 = 1 by nlinarith [Real.sin_sq_add_cos_sq β]]
        exact Real.sqrt_one
      simp only [zero_mul, sub_self, add_zero, one_mul, zero_add, zero_sub]
      convert hr using 1
      simp only [hsq, one_ne_zero, ↓reduceIte, Complex.ofReal_one, one_pow, div_one, one_mul]
    simp_rw [hinner]
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast; field_simp
  -- Compute sum over p of ((-1)^p C(l,2p) C(2p,p) / 4^p) * (sin^2 α)^p * (cos α)^(l - 2p) = P_l(cos α)!
  have hsum_alpha : ∑ p ∈ Finset.range (l / 2 + 1),
      ((-1 : ℂ) ^ p * ((Nat.choose l (2 * p) : ℕ) : ℂ) * ((Nat.choose (2 * p) p : ℕ) : ℂ) / (4 : ℂ) ^ p) *
      (((Real.sin α ^ 2 : ℝ) : ℂ) ^ p) * ((Real.cos α : ℂ) ^ (l - 2 * p)) = (P l (Real.cos α) : ℂ) := by
    rw [hlap_2pi α]
    have hbin : ∀ ψ : ℝ,
        ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ) * (Real.cos ψ : ℂ)) ^ l =
        ∑ m ∈ Finset.range (l + 1), ((Nat.choose l m : ℕ) : ℂ) *
          (Complex.I * (Real.sin α : ℂ)) ^ m * (Real.cos α : ℂ) ^ (l - m) * (Real.cos ψ : ℂ) ^ m := by
      intro ψ; rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun m _ => ?_; rw [mul_pow]; ring
    simp_rw [hbin]
    rw [intervalIntegral_sum_c 0 (2 * Real.pi) (Finset.range (l + 1)) _ (fun m _ => by fun_prop),
      Finset.mul_sum]
    have hmatch : ∀ m ∈ Finset.range (l + 1),
        (1 / (2 * (Real.pi : ℂ))) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ((Nat.choose l m : ℕ) : ℂ) * (Complex.I * (Real.sin α : ℂ)) ^ m *
            (Real.cos α : ℂ) ^ (l - m) * (Real.cos ψ : ℂ) ^ m =
        if m % 2 = 0 then
          ((-1 : ℂ) ^ (m / 2) * ((Nat.choose l m : ℕ) : ℂ) * ((Nat.choose m (m / 2) : ℕ) : ℂ) / (4 : ℂ) ^ (m / 2)) *
          (((Real.sin α ^ 2 : ℝ) : ℂ) ^ (m / 2)) * ((Real.cos α : ℂ) ^ (l - m))
        else 0 := by
      intro m _
      rw [intervalIntegral.integral_const_mul, ← mul_assoc,
        mul_comm (1 / (2 * (Real.pi : ℂ))), mul_assoc, cos_pow_avg_2pi m]
      split_ifs with hev
      · set q := m / 2
        have hm : m = 2 * q := by omega
        have hi2 : Complex.I ^ m = (-1 : ℂ) ^ q := by
          rw [hm, pow_mul, Complex.I_sq]
        have hs2 : (Real.sin α : ℂ) ^ m = ((Real.sin α ^ 2 : ℝ) : ℂ) ^ q := by
          rw [hm, pow_mul]; push_cast; rfl
        have h4 : (2 : ℂ) ^ m = (4 : ℂ) ^ q := by rw [hm, pow_mul]; norm_num
        rw [mul_pow, hi2, hs2, h4]; ring
      · simp
    rw [Finset.sum_congr rfl hmatch, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun m _ => m / 2)
      (fun m hm => by simp only [Finset.mem_filter, Finset.mem_range] at hm; exact Finset.mem_range.2 (by omega))
      (fun m1 hm1 m2 hm2 h => by simp only [Finset.mem_filter, Finset.mem_range] at hm1 hm2; omega)
      (fun p hp => by
        have hp_lt := Finset.mem_range.1 hp
        exact ⟨2 * p, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩, by omega⟩)
      (fun m hm => by
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        rw [show 2 * (m / 2) = m by omega])
  -- Finally plug in (x, y, z) = (sin α, 0, cos α)!!
  have hfinal := hQ_eq (Real.sin α) 0 (Real.cos α)
  have hsum_val : ∑ p ∈ Finset.range (l / 2 + 1),
      dp p * (((Real.sin α ^ 2 + 0 ^ 2 : ℝ) : ℂ) ^ p) * ((Real.cos α : ℂ) ^ (l - 2 * p)) =
      (P l (Real.cos β) : ℂ) * (P l (Real.cos α) : ℂ) := by
    have hrew : ∀ p ∈ Finset.range (l / 2 + 1),
        dp p * (((Real.sin α ^ 2 + 0 ^ 2 : ℝ) : ℂ) ^ p) * ((Real.cos α : ℂ) ^ (l - 2 * p)) =
        dp 0 * (((-1 : ℂ) ^ p * ((Nat.choose l (2 * p) : ℕ) : ℂ) * ((Nat.choose (2 * p) p : ℕ) : ℂ) / (4 : ℂ) ^ p) *
          (((Real.sin α ^ 2 : ℝ) : ℂ) ^ p) * ((Real.cos α : ℂ) ^ (l - 2 * p))) := by
      intro p hp; rw [hdp_eq p hp]; simp; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, hdp0, hsum_alpha]
  have hLHS : Qfn (Real.sin α) 0 (Real.cos α) =
      ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        P l (Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos φ) : ℝ) := by
    dsimp [Qfn]
    have hinn : ∀ φ : ℝ,
        (1 / (2 * (Real.pi : ℂ))) * (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          let u := Real.sin α * Real.cos φ - 0 * Real.sin φ
          let v := Real.sin α * Real.sin φ + 0 * Real.cos φ
          let A := u * Real.cos β - Real.cos α * Real.sin β
          let B := v
          let C := u * Real.sin β + Real.cos α * Real.cos β
          ((C : ℂ) + Complex.I * ((A : ℂ) * (Real.cos ψ : ℂ) + (B : ℂ) * (Real.sin ψ : ℂ))) ^ l) =
        (P l (Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos φ) : ℂ) := by
      intro φ
      let A := Real.sin α * Real.cos φ * Real.cos β - Real.cos α * Real.sin β
      let B := Real.sin α * Real.sin φ
      let C := Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos φ
      have hsq : A ^ 2 + B ^ 2 + C ^ 2 = 1 := calc
        A ^ 2 + B ^ 2 + C ^ 2
            = Real.sin α ^ 2 * Real.sin φ ^ 2 +
              (Real.sin α ^ 2 * Real.cos φ ^ 2 + Real.cos α ^ 2) * (Real.cos β ^ 2 + Real.sin β ^ 2) := by
              dsimp [A, B, C]; ring
        _ = Real.sin α ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + Real.cos α ^ 2 := by
              rw [Real.cos_sq_add_sin_sq β]; ring
        _ = 1 := by rw [Real.sin_sq_add_cos_sq φ, mul_one, Real.sin_sq_add_cos_sq α]
      have hr := hrot_psi A B C
      rw [hsq, Real.sqrt_one] at hr
      simp only [one_ne_zero, ↓reduceIte, div_one] at hr
      convert hr using 4 <;> dsimp [A, B, C] <;> ring
    simp_rw [hinn]
    have hc : Continuous (fun φ : ℝ => P l (Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos φ)) :=
      (leg_cont h0 h1 hrec l).comp (by fun_prop)
    have hof : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (P l (Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos φ) : ℂ)) =
        ((∫ φ in (0 : ℝ)..(2 * Real.pi),
          P l (Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos φ) : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    rw [hof]; push_cast; rfl
  rw [hLHS, hsum_val] at hfinal
  have := congr_arg Complex.re hfinal
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at this
  linarith

lemma leg_one_sub_le {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (l : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-1) 1) :
    1 - P l u ≤ ((l : ℝ) * ((l : ℝ) + 1) / 2) * (1 - u) := by
  have h1u : 0 ≤ 1 - u := by linarith [hu.2]
  have hstep : ∀ n : ℕ, ((n : ℝ) + 1) * |P n u - P (n + 1) u| ≤ ((n : ℝ) + 1) ^ 2 * (1 - u) := by
    intro n; induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, one_mul, one_pow, h0 u, h1 u, abs_of_nonneg h1u, le_refl]
    | succ m ih =>
      have hPm : |P (m + 1) u| ≤ 1 := leg_abs_le_one h0 h1 hrec (m + 1) hu
      have hrec' := hrec m u
      have hrel : ((m : ℝ) + 2) * (P (m + 1) u - P (m + 2) u) =
          ((m : ℝ) + 1) * (P m u - P (m + 1) u) + (2 * (m : ℝ) + 3) * (1 - u) * P (m + 1) u := by
        linarith
      have htri := congrArg abs hrel
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 2)] at htri
      have hab : |(m + 1 : ℝ) * (P m u - P (m + 1) u) + (2 * (m : ℝ) + 3) * (1 - u) * P (m + 1) u| ≤
          ((m : ℝ) + 1) * |P m u - P (m + 1) u| + (2 * (m : ℝ) + 3) * (1 - u) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1)]
        · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * (m : ℝ) + 3) * (1 - u))]
          exact (mul_le_mul_of_nonneg_left hPm (by positivity)).trans_eq (mul_one _)
      push_cast; nlinarith
  have hdiff : ∀ n : ℕ, P n u - P (n + 1) u ≤ ((n : ℝ) + 1) * (1 - u) := fun n => by
    have h1 := (mul_le_mul_of_nonneg_left (le_abs_self (P n u - P (n + 1) u)) (by positivity : 0 ≤ (n : ℝ) + 1)).trans (hstep n)
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    nlinarith
  induction l with
  | zero => simp [h0 u]
  | succ m ih =>
    have := hdiff m
    push_cast; nlinarith
lemma leg_poly_exists {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (n : ℕ) : ∃ Q : Polynomial ℝ, Q.natDegree = n ∧ 0 < Q.leadingCoeff ∧ ∀ t, Q.eval t = P n t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact ⟨1, Polynomial.natDegree_one, by simp, fun t => by simp [h0 t]⟩
    | 1 => exact ⟨Polynomial.X, Polynomial.natDegree_X, by simp, fun t => by simp [h1 t]⟩
    | m + 2 =>
      obtain ⟨Q1, hd1, hl1, he1⟩ := ih (m + 1) (by omega)
      obtain ⟨Q0, hd0, _, he0⟩ := ih m (by omega)
      let c1 : ℝ := (2 * (m : ℝ) + 3) / ((m : ℝ) + 2)
      let c0 : ℝ := ((m : ℝ) + 1) / ((m : ℝ) + 2)
      let Q : Polynomial ℝ := Polynomial.C c1 * Polynomial.X * Q1 - Polynomial.C c0 * Q0
      have hc1 : 0 < c1 := by dsimp [c1]; positivity
      have hdegA : (Polynomial.C c1 * Polynomial.X * Q1).natDegree = m + 2 := by
        have hlc1 : (Polynomial.C c1 * Polynomial.X).leadingCoeff = c1 := by
          simp [Polynomial.leadingCoeff_mul]
        have hdX : (Polynomial.C c1 * Polynomial.X).natDegree = 1 := by
          rw [Polynomial.natDegree_C_mul hc1.ne', Polynomial.natDegree_X]
        rw [Polynomial.natDegree_mul (by
          intro h; have := congrArg Polynomial.leadingCoeff h; rw [hlc1] at this; exact hc1.ne' this)
          (by intro h; rw [h, Polynomial.leadingCoeff_zero] at hl1; linarith), hdX, hd1]; omega
      have hdegB : (Polynomial.C c0 * Q0).natDegree < m + 2 := by
        have := Polynomial.natDegree_C_mul_le c0 Q0; omega
      have hdeg : Q.natDegree = m + 2 := by
        dsimp [Q]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hdegA]
      have hlc : 0 < Q.leadingCoeff := by
        dsimp [Q]
        have hlt_deg : (Polynomial.C c0 * Q0).degree < (Polynomial.C c1 * Polynomial.X * Q1).degree := by
          have hA_ne : Polynomial.C c1 * Polynomial.X * Q1 ≠ 0 := by
            intro h; rw [h, Polynomial.natDegree_zero] at hdegA; omega
          by_cases hB : Polynomial.C c0 * Q0 = 0
          · rw [hB, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hA_ne]
            exact WithBot.bot_lt_coe _
          · rw [Polynomial.degree_eq_natDegree hB, Polynomial.degree_eq_natDegree hA_ne]
            exact_mod_cast (hdegA ▸ hdegB)
        rw [Polynomial.leadingCoeff_sub_of_degree_lt hlt_deg,
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X]
        have := mul_pos hc1 hl1; linarith
      refine ⟨Q, hdeg, hlc, fun t => ?_⟩
      dsimp [Q]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, he1, he0]
      have := hrec m t; dsimp [c1, c0]
      have hne : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp at this ⊢; linarith

lemma leg_expansion_of_poly {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (d : ℕ) (p : Polynomial ℝ) (hdeg : p.natDegree ≤ d) :
    ∃ c : ℕ → ℝ, (∀ l > d, c l = 0) ∧ (∀ t : ℝ, p.eval t = ∑ l ∈ Finset.range (d + 1), c l * P l t) ∧
      (∀ l : ℕ, c l = ((2 * (l : ℝ) + 1) / 2) * ∫ u in (-1 : ℝ)..1, p.eval u * P l u) := by
  have hex : ∀ k : ℕ, ∀ q : Polynomial ℝ, q.natDegree ≤ k →
      ∃ c : ℕ → ℝ, (∀ l > k, c l = 0) ∧ (∀ t : ℝ, q.eval t = ∑ l ∈ Finset.range (k + 1), c l * P l t) := by
    intro k; induction k with
    | zero =>
      intro q hq
      have heq : ∀ t, q.eval t = q.coeff 0 * P 0 t := fun t => by
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq), Polynomial.eval_C, h0 t, mul_one]; simp
      exact ⟨fun l => if l = 0 then q.coeff 0 else 0, fun l hl => by simp [show l ≠ 0 by omega],
        fun t => by simp [heq t]⟩
    | succ m ih =>
      intro q hq
      obtain ⟨Q, hQd, hQl, hQe⟩ := leg_poly_exists h0 h1 hrec (m + 1)
      let α : ℝ := q.coeff (m + 1) / Q.leadingCoeff
      let r : Polynomial ℝ := q - Polynomial.C α * Q
      have hrdeg : r.natDegree ≤ m := by
        have h1d : r.natDegree ≤ m + 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le hq ((Polynomial.natDegree_C_mul_le α Q).trans hQd.le))
        have hc0 : r.coeff (m + 1) = 0 := by
          change (q - Polynomial.C α * Q).coeff (m + 1) = 0
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← hQd, Polynomial.coeff_natDegree,
            div_mul_cancel₀ _ hQl.ne', hQd, sub_self]
        by_contra hgt; push Not at hgt
        have heqd : r.natDegree = m + 1 := by omega
        have hne : r ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at heqd; omega
        have := Polynomial.leadingCoeff_ne_zero.2 hne
        rw [Polynomial.leadingCoeff, heqd] at this
        exact this hc0
      obtain ⟨c, hcs, hce⟩ := ih r hrdeg
      refine ⟨fun l => if l = m + 1 then α else c l,
        fun l hl => by simp [show l ≠ m + 1 by omega, hcs l (by omega)], fun t => ?_⟩
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      have hsum_eq : ∑ l ∈ Finset.range (m + 1), (if l = m + 1 then α else c l) * P l t =
          ∑ l ∈ Finset.range (m + 1), c l * P l t :=
        Finset.sum_congr rfl fun l hl => by simp [show l ≠ m + 1 by have := Finset.mem_range.1 hl; omega]
      rw [hsum_eq, ← hce t, ← hQe t]
      dsimp [r]; simp
  obtain ⟨c, hcs, hce⟩ := hex d p hdeg
  refine ⟨c, hcs, hce, fun n => ?_⟩
  have heq_f : ∀ u : ℝ, p.eval u * P n u = ∑ l ∈ Finset.range (d + 1), c l * (P l u * P n u) := fun u => by
    rw [hce u, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
  have hint_eq : ∫ u in (-1 : ℝ)..1, p.eval u * P n u =
      ∑ l ∈ Finset.range (d + 1), c l * ∫ u in (-1 : ℝ)..1, P l u * P n u := by
    simp_rw [heq_f]
    induction (Finset.range (d + 1)) using Finset.induction with
    | empty => simp
    | insert a t hat ihs =>
      have hadd : (fun u : ℝ => ∑ l ∈ insert a t, c l * (P l u * P n u)) =
          fun u => c a * (P a u * P n u) + ∑ l ∈ t, c l * (P l u * P n u) := by
        ext u; exact Finset.sum_insert hat
      have h1c : Continuous (fun u : ℝ => c a * (P a u * P n u)) := by
        have := leg_cont h0 h1 hrec a; have := leg_cont h0 h1 hrec n; fun_prop
      have h2c : Continuous (fun u : ℝ => ∑ l ∈ t, c l * (P l u * P n u)) := by
        clear hat ihs hadd
        induction t using Finset.induction with
        | empty => simpa using continuous_const
        | insert b u hbu ihu =>
          have hadd' : (fun x : ℝ => ∑ l ∈ insert b u, c l * (P l x * P n x)) =
              fun x => c b * (P b x * P n x) + ∑ l ∈ u, c l * (P l x * P n x) := by
            ext x; exact Finset.sum_insert hbu
          rw [hadd']
          exact (continuous_const.mul ((leg_cont h0 h1 hrec b).mul (leg_cont h0 h1 hrec n))).add ihu
      rw [hadd, intervalIntegral.integral_add (h1c.intervalIntegrable _ _) (h2c.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, Finset.sum_insert hat, ihs]
  rw [hint_eq]
  simp_rw [leg_orthog h0 h1 hrec]
  by_cases hn : n ≤ d
  · rw [Finset.sum_eq_single n]
    · simp only [↓reduceIte]
      have hne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    · intro l _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [hcs n (by omega), Finset.sum_eq_zero (fun l hl => by simp [show l ≠ n by have := Finset.mem_range.1 hl; omega]), mul_zero]

end CQ
