import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveQuantumStatesAndTimeLaws.FreeFock

/-
Discrete Fourier coefficient convergence (`hatL l f k → hat f k`),
row-L1 bounds and summability of ordered free bosonic products,
and fixed-particle trace limits for `FreeFock`.
-/

noncomputable section
open scoped BigOperators Real ComplexConjugate Classical

namespace FerroDQSTL

/-! ### Discrete Fourier orthogonality & `hatL l f k → hat f k` -/

lemma sum_torus_exp (l : ℕ) (m : K) :
    ((V l : ℝ) : ℂ)⁻¹ * ∑ x : X l,
      Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (m i : ℝ) * sample x i : ℝ) : ℂ)) =
    if ∀ i : Fin 3, ((l + 3 : ℤ) ∣ m i) then 1 else 0 := by
  have h1d : ∀ a : ℤ,
      ((l + 3 : ℝ) : ℂ)⁻¹ * ∑ u : ZMod (l + 3),
        Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) * (u.val : ℝ) / R l : ℝ) : ℂ)) =
      if (l + 3 : ℤ) ∣ a then 1 else 0 := fun a => by
    let ω : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) / R l : ℝ) : ℂ))
    have hpow : ∀ u : ZMod (l + 3),
        Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) * (u.val : ℝ) / R l : ℝ) : ℂ)) = ω ^ u.val :=
      fun u => by dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hpow]
    have hsum : ∑ u : ZMod (l + 3), ω ^ u.val = ∑ r ∈ Finset.range (l + 3), ω ^ r :=
      Finset.sum_bij (fun u _ => u.val) (fun u _ => Finset.mem_range.mpr (ZMod.val_lt u))
        (fun _ _ _ _ h => ZMod.val_injective (l + 3) h)
        (fun r hr => ⟨(r : ZMod (l + 3)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
        (fun _ _ => rfl)
    rw [hsum]
    have hR : ((l + 3 : ℝ) : ℂ) = ((l + 3 : ℕ) : ℂ) := by push_cast; rfl
    by_cases hd : (l + 3 : ℤ) ∣ a
    · rw [ite_eq_left hd]; obtain ⟨c, rfl⟩ := hd
      have hω1 : ω = 1 := by
        dsimp [ω]; unfold R
        rw [show Complex.I * ((2 * Real.pi * (((l + 3 : ℤ) * c : ℤ) : ℝ) / ((l : ℝ) + 3) : ℝ) : ℂ) =
          (c : ℂ) * (2 * Real.pi * Complex.I) by
          have hne : ((l : ℝ) + 3) ≠ 0 := by positivity
          have hreal : 2 * Real.pi * (((l + 3 : ℤ) * c : ℤ) : ℝ) / ((l : ℝ) + 3) = (c : ℝ) * (2 * Real.pi) := by
            push_cast; field_simp [hne]
          rw [hreal]; push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I c
      have hne_c : ((l : ℝ) + 3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : ((l : ℝ) + 3) ≠ 0)
      simp only [hω1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [← hR]; push_cast; exact inv_mul_cancel₀ hne_c
    · rw [ite_eq_right hd]
      have hωne : ω ≠ 1 := fun h1 => hd (by
        rw [Complex.exp_eq_one_iff] at h1; obtain ⟨c, hc⟩ := h1
        have h2 := congrArg Complex.im hc
        have hrhs : ((c : ℂ) * (2 * Real.pi * Complex.I)).im = (c : ℝ) * (2 * Real.pi) := by
          rw [show (c : ℂ) * (2 * Real.pi * Complex.I) = (((c : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.mul_I_im, Complex.ofReal_re]
        have hlhs : (Complex.I * ((2 * Real.pi * (a : ℝ) / R l : ℝ) : ℂ)).im = 2 * Real.pi * (a : ℝ) / R l := by
          rw [mul_comm, Complex.mul_I_im, Complex.ofReal_re]
        rw [hlhs, hrhs] at h2
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        have heq : (a : ℝ) / R l = (c : ℝ) := by
          have : (2 * Real.pi) * ((a : ℝ) / R l) = (2 * Real.pi) * (c : ℝ) := by
            rw [← mul_div_assoc, h2, mul_comm]
          exact mul_left_cancel₀ hpi this
        have hZ : (a : ℝ) = (((l + 3 : ℤ) * c : ℤ) : ℝ) := by
          unfold R at heq; push_cast
          have hne : ((l : ℝ) + 3) ≠ 0 := by positivity
          field_simp [hne] at heq; linarith
        exact ⟨c, by exact_mod_cast hZ⟩)
      have hωN : ω ^ (l + 3) = 1 := by
        dsimp [ω]; rw [← Complex.exp_nat_mul]; unfold R
        rw [show ((l + 3 : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi * (a : ℝ) / ((l : ℝ) + 3) : ℝ) : ℂ)) =
          (a : ℂ) * (2 * Real.pi * Complex.I) by
          have hne : ((l : ℝ) + 3) ≠ 0 := by positivity
          have hreal : ((l + 3 : ℕ) : ℝ) * (2 * Real.pi * (a : ℝ) / ((l : ℝ) + 3)) = (a : ℝ) * (2 * Real.pi) := by
            push_cast; field_simp [hne]
          rw [show ((l + 3 : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi * (a : ℝ) / ((l : ℝ) + 3) : ℝ) : ℂ)) =
            Complex.I * ((((l + 3 : ℕ) : ℝ) * (2 * Real.pi * (a : ℝ) / ((l : ℝ) + 3)) : ℝ) : ℂ) by push_cast; ring, hreal]
          push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I a
      rw [geom_sum_eq hωne, hωN, sub_self, zero_div, mul_zero]
  have hfac : ∀ x : X l,
      Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (m i : ℝ) * sample x i : ℝ) : ℂ)) =
      ∏ i : Fin 3, Complex.exp (Complex.I * ((2 * Real.pi * (m i : ℝ) * ((x i).val : ℝ) / R l : ℝ) : ℂ)) :=
    fun x => by
      rw [← Complex.exp_sum]; congr 1
      unfold sample; push_cast; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hfac]
  rw [show ∑ x : X l, ∏ i : Fin 3, Complex.exp (Complex.I * ((2 * Real.pi * (m i : ℝ) * ((x i).val : ℝ) / R l : ℝ) : ℂ)) =
      ∏ i : Fin 3, ∑ u : ZMod (l + 3), Complex.exp (Complex.I * ((2 * Real.pi * (m i : ℝ) * (u.val : ℝ) / R l : ℝ) : ℂ)) from
    (Fintype.prod_sum (fun (i : Fin 3) (u : ZMod (l + 3)) =>
      Complex.exp (Complex.I * ((2 * Real.pi * (m i : ℝ) * (u.val : ℝ) / R l : ℝ) : ℂ)))).symm]
  rw [show ((V l : ℝ) : ℂ)⁻¹ = ∏ _i : Fin 3, ((l + 3 : ℝ) : ℂ)⁻¹ by unfold V; push_cast; simp [inv_pow],
    ← Finset.prod_mul_distrib]
  simp_rw [h1d]
  by_cases hall : ∀ i : Fin 3, (l + 3 : ℤ) ∣ m i
  · rw [if_pos hall]; exact Finset.prod_eq_one fun i _ => if_pos (hall i)
  · rw [if_neg hall]; push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)

lemma tendsto_hatL {f : Tor3 → ℂ} (hf : smoothPer f) (k : K) :
    Filter.Tendsto (fun l : ℕ => hatL l f k) Filter.atTop (nhds (hat f k)) := by
  have hs := summable_hat hf
  have hbound : ∀ l : ℕ, ‖hatL l f k - hat f k‖ ≤
      ∑' m : K, if m ≠ k then ‖hat f m‖ * (if ∀ i : Fin 3, (l + 3 : ℤ) ∣ (m i - k i) then 1 else 0) else 0 :=
    fun l => by
      have hrew : hatL l f k = ∑' m : K, hat f m *
          (if ∀ i : Fin 3, (l + 3 : ℤ) ∣ (m i - k i) then 1 else 0) := by
        unfold hatL
        have hsub : ∀ x : X l,
            Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * sample x i : ℝ) : ℂ)) * f (sample x) =
            ∑' m : K, hat f m * Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, ((m i - k i : ℤ) : ℝ) * sample x i : ℝ) : ℂ)) :=
          fun x => by
            have hfi := (fourier_inversion_smoothPer hf (sample x)).mul_left
              (Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * sample x i : ℝ) : ℂ)))
            rw [← hfi.tsum_eq]
            refine tsum_congr fun m => ?_
            rw [mul_left_comm, ← Complex.exp_add]; congr 1; congr 1
            push_cast
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [hsub]
        have hsm : ∀ x : X l, Summable (fun m : K => hat f m *
            Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, ((m i - k i : ℤ) : ℝ) * sample x i : ℝ) : ℂ))) :=
          fun x => Summable.of_norm_bounded hs fun m => by
            rw [norm_mul, show ‖Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, ((m i - k i : ℤ) : ℝ) * sample x i : ℝ) : ℂ))‖ = 1 by
              rw [mul_comm, Complex.norm_exp_ofReal_mul_I], mul_one]
        rw [← Summable.tsum_finsetSum fun x _ => hsm x, ← tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [← Finset.mul_sum, mul_left_comm, sum_torus_exp l (fun i => m i - k i)]
      rw [hrew]
      have hsm1 : Summable (fun m : K => hat f m * (if ∀ i : Fin 3, (l + 3 : ℤ) ∣ (m i - k i) then (1 : ℂ) else 0)) :=
        Summable.of_norm_bounded hs fun m => by split_ifs <;> simp
      have hsm2 : Summable (fun m : K => if m = k then hat f k else (0 : ℂ)) :=
        summable_of_ne_finset_zero (s := {k}) fun m hm => if_neg (by simpa using hm)
      have hsplit : (∑' m : K, hat f m * (if ∀ i : Fin 3, (l + 3 : ℤ) ∣ (m i - k i) then 1 else 0)) - hat f k =
          ∑' m : K, if m ≠ k then hat f m * (if ∀ i : Fin 3, (l + 3 : ℤ) ∣ (m i - k i) then 1 else 0) else 0 := by
        rw [show hat f k = ∑' m : K, if m = k then hat f k else (0 : ℂ) by
            rw [tsum_eq_single k (fun b' hb' => ite_eq_right hb'), ite_eq_left rfl],
          ← hsm1.tsum_sub hsm2]
        refine tsum_congr fun m => by by_cases hmk : m = k <;> simp [hmk]
      rw [hsplit]
      have hsm_rhs : Summable (fun m : K => if m ≠ k then ‖hat f m‖ * (if ∀ i : Fin 3, (l + 3 : ℤ) ∣ (m i - k i) then 1 else 0) else 0) :=
        hs.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun _ => by split_ifs <;> simp [norm_nonneg]
      refine (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsm_rhs fun m => by
        by_cases hmk : m ≠ k <;> simp [hmk]; split_ifs <;> simp)).trans (le_of_eq (tsum_congr fun m => ?_))
      by_cases hmk : m ≠ k <;> simp [hmk]; split_ifs <;> simp
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hbound ?_)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp (hs.hasSum.eventually
    (isOpen_Ioo.mem_nhds ⟨(by linarith : ∑' m, ‖hat f m‖ - ε < ∑' m, ‖hat f m‖),
      (by linarith : ∑' m, ‖hat f m‖ < ∑' m, ‖hat f m‖ + ε)⟩))
  let M : ℕ := F.sup fun m => (Finset.univ : Finset (Fin 3)).sup fun i => (m i - k i).natAbs
  refine ⟨M, fun l hl => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by split_ifs <;> positivity)]
  have hzero_F : ∀ m ∈ F,
      (if m ≠ k then ‖hat f m‖ * (if ∀ i : Fin 3, (l + 3 : ℤ) ∣ (m i - k i) then 1 else 0) else 0) = 0 :=
    fun m hm => by
      by_cases hmk : m = k; · simp [hmk]
      rw [if_pos hmk]
      have hne : ∃ i : Fin 3, m i - k i ≠ 0 := by
        by_contra h; push Not at h; exact hmk (funext fun i => sub_eq_zero.mp (h i))
      obtain ⟨i₀, hi₀⟩ := hne
      have hlt : (m i₀ - k i₀).natAbs < l + 3 := by
        have h1 : (m i₀ - k i₀).natAbs ≤ M :=
          (Finset.le_sup (f := fun i : Fin 3 => (m i - k i).natAbs) (Finset.mem_univ i₀)).trans
            (Finset.le_sup (f := fun m => (Finset.univ : Finset (Fin 3)).sup fun i => (m i - k i).natAbs) hm)
        omega
      have hnd : ¬ ((l + 3 : ℤ) ∣ (m i₀ - k i₀)) := fun hd => by
        have hd' : l + 3 ∣ (m i₀ - k i₀).natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd
        have := Nat.le_of_dvd (Int.natAbs_pos.mpr hi₀) hd'; omega
      rw [if_neg fun hall => hnd (hall i₀), mul_zero]
  have hsm_l : Summable (fun m : K => if m ≠ k then ‖hat f m‖ * (if ∀ i : Fin 3, (l + 3 : ℤ) ∣ (m i - k i) then 1 else 0) else 0) :=
    hs.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun _ => by split_ifs <;> simp [norm_nonneg]
  have hsub_F : Summable (fun m : K => if m ∈ F then ‖hat f m‖ else 0) :=
    summable_of_ne_finset_zero (s := F) fun m hm => ite_eq_right hm
  calc ∑' m : K, (if m ≠ k then ‖hat f m‖ * (if ∀ i : Fin 3, (l + 3 : ℤ) ∣ (m i - k i) then 1 else 0) else 0)
      ≤ ∑' m : K, (‖hat f m‖ - if m ∈ F then ‖hat f m‖ else 0) :=
        hsm_l.tsum_le_tsum (fun m => by
          by_cases hm : m ∈ F
          · rw [hzero_F m hm, ite_eq_left hm, sub_self]
          · rw [ite_eq_right hm, sub_zero]
            by_cases hmk : m ≠ k
            · rw [ite_eq_left hmk]
              by_cases hd : ∀ i : Fin 3, (l + 3 : ℤ) ∣ (m i - k i) <;> simp [hd, norm_nonneg]
            · simp [hmk, norm_nonneg])
          (hs.sub hsub_F)
    _ = (∑' m : K, ‖hat f m‖) - ∑ m ∈ F, ‖hat f m‖ := by
        rw [hs.tsum_sub hsub_F]
        congr 1; rw [tsum_eq_sum (s := F) fun m hm => ite_eq_right hm]
        exact Finset.sum_congr rfl fun m hm => ite_eq_left hm
    _ < ε := by linarith [(hF F Finset.Subset.rfl).1]

/-! ### Row-L1 bounds and `Summable ‖term a‖` for ordered free bosonic products -/

lemma summable_row_freeOp_cube (j : Fin 3) {g : Tor3 → ℂ} (hg : smoothPer g) (a : O) :
    Summable (fun d : O => ‖freeOp j g a d‖) ∧
    (∑' d : O, ‖freeOp j g a d‖) ≤ (1 + (number a : ℝ)) ^ 3 * ∑' k : K, ‖hat g k‖ := by
  have hsg := summable_hat hg
  have hcard_le : ∀ k : K, (a k : ℝ) ≤ (number a : ℝ) := fun k => by
    by_cases hm : k ∈ a.support
    · exact_mod_cast Finset.single_le_sum (f := fun m => a m) (fun _ _ => Nat.zero_le _) hm
    · have : a k = 0 := by simpa [Finsupp.mem_support_iff] using hm
      simp [this]
  have hsupp_card : (a.support.card : ℝ) ≤ (number a : ℝ) := by
    have : a.support.card ≤ number a := by
      unfold number Finsupp.sum
      calc a.support.card = ∑ _k ∈ a.support, 1 := by simp
        _ ≤ ∑ k ∈ a.support, a k := Finset.sum_le_sum fun k hk =>
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
    exact_mod_cast this
  have hsqrt_le : ∀ x : ℝ, 0 ≤ x → x ≤ 1 + (number a : ℝ) → Real.sqrt x ≤ 1 + (number a : ℝ) :=
    fun x _ hx => Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) (number a)]⟩
  have h1le : (1 : ℝ) ≤ 1 + (number a : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (number a)]
  match j with
  | 0 =>
    have hfin : ∀ d : O, d ∉ a.support.image (fun k => a - Finsupp.single k 1) → ‖freeOp 0 g a d‖ = 0 :=
      fun d hd => by
        unfold freeOp ac; simp only [↓reduceIte]
        rw [Finset.sum_eq_zero fun k hk => ite_eq_right fun heq => hd (Finset.mem_image.mpr ⟨k, hk, by
          ext m; have h1 := congrArg (fun u : O => u m) heq; dsimp at h1
          by_cases hm : m = k
          · subst hm; simp at h1 ⊢; omega
          · simp [Finsupp.single_eq_of_ne hm] at h1 ⊢; omega⟩), norm_zero]
    refine ⟨summable_of_ne_finset_zero hfin, ?_⟩
    change ∑' d : O, ‖freeOp 0 g a d‖ ≤ _
    rw [tsum_eq_sum hfin]
    let T0 := a.support.image (fun k => a - Finsupp.single k 1)
    let F0 : O → K → ℝ := fun d k => if a = d + Finsupp.single k 1 then ‖hat g k‖ * Real.sqrt ((d k : ℝ) + 1) else 0
    have h1_le : ∑ d ∈ T0, ‖freeOp 0 g a d‖ ≤ ∑ d ∈ T0, ∑ k ∈ a.support, F0 d k :=
      Finset.sum_le_sum fun d _ => by
        unfold freeOp ac; simp only [↓reduceIte]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        dsimp only [F0]
        by_cases hc : a = d + Finsupp.single k 1
        · rw [ite_eq_left hc, ite_eq_left hc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _)]
        · rw [ite_eq_right hc, ite_eq_right hc, norm_zero]
    calc ∑ d ∈ T0, ‖freeOp 0 g a d‖
        ≤ ∑ d ∈ T0, ∑ k ∈ a.support, F0 d k := h1_le
      _ = ∑ k ∈ a.support, ∑ d ∈ T0, F0 d k := Finset.sum_comm
      _ ≤ ∑ k ∈ a.support, (1 + (number a : ℝ)) ^ 3 * ‖hat g k‖ :=
          Finset.sum_le_sum fun k hk => by
            rw [Finset.sum_eq_single (a - Finsupp.single k 1)]
            · dsimp only [F0]
              have heq : a = (a - Finsupp.single k 1) + Finsupp.single k 1 := by
                ext m; by_cases hm : m = k
                · subst hm; have := Finsupp.mem_support_iff.mp hk; simp; omega
                · simp [Finsupp.single_eq_of_ne hm]
              rw [ite_eq_left heq]
              have hdk : ((((a - (Finsupp.single k 1 : O)) : O) k : ℕ) : ℝ) + 1 = (a k : ℝ) := by
                have hpos : 1 ≤ a k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
                have hnat : ((a - (Finsupp.single k 1 : O)) : O) k + 1 = a k := by
                  rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
                exact_mod_cast hnat
              have hs := hsqrt_le ((((a - (Finsupp.single k 1 : O)) : O) k : ℝ) + 1) (by positivity)
                (by rw [hdk]; linarith [hcard_le k])
              have hp : (1 + (number a : ℝ)) ≤ (1 + (number a : ℝ)) ^ 3 := by
                calc 1 + (number a : ℝ) = (1 + (number a : ℝ)) * 1 := by ring
                  _ ≤ (1 + (number a : ℝ)) * (1 + (number a : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
                  _ = (1 + (number a : ℝ)) ^ 3 := by ring
              nlinarith [norm_nonneg (hat g k)]
            · intro d _ hdne; dsimp only [F0]; exact ite_eq_right fun heq => hdne (by
                ext m; have h1 := congrArg (fun u : O => u m) heq; dsimp at h1
                by_cases hm : m = k
                · subst hm; simp at h1 ⊢; omega
                · simp [Finsupp.single_eq_of_ne hm] at h1 ⊢; omega)
            · intro h; exact absurd (Finset.mem_image_of_mem _ hk) h
      _ ≤ (1 + (number a : ℝ)) ^ 3 * ∑' k : K, ‖hat g k‖ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hsg.sum_le_tsum a.support fun _ _ => norm_nonneg _) (by positivity)
  | 1 =>
    have hinj : Function.Injective (fun k : K => a + Finsupp.single k 1) := fun k1 k2 heq => by
      by_contra hne
      have h1 := congrArg (fun u : O => u k1) heq
      dsimp only at h1
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne] at h1
      omega
    have hzero : ∀ d : O, d ∉ Set.range (fun k : K => a + Finsupp.single k 1) → ‖freeOp 1 g a d‖ = 0 :=
      fun d hd => by
        unfold freeOp ac; simp only [Fin.isValue, one_ne_zero, ↓reduceIte, norm_star]
        rw [Finset.sum_eq_zero fun k _ => ite_eq_right fun heq => hd ⟨k, heq.symm⟩, norm_zero]
    have hval : ∀ k : K, ‖freeOp 1 g a (a + Finsupp.single k 1)‖ = ‖hat g k‖ * Real.sqrt ((a k : ℝ) + 1) :=
      fun k => by
        unfold freeOp ac; simp only [Fin.isValue, one_ne_zero, ↓reduceIte, norm_star]
        have hm : k ∈ (a + Finsupp.single k 1).support := by rw [Finsupp.mem_support_iff]; simp
        rw [Finset.sum_eq_single k]
        · simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        · intro k' _ hk'; exact ite_eq_right fun heq => hk' (hinj heq.symm)
        · intro h; exact absurd hm h
    have hp3 : (1 + (number a : ℝ)) ≤ (1 + (number a : ℝ)) ^ 3 := by
      calc 1 + (number a : ℝ) = (1 + (number a : ℝ)) * 1 := by ring
        _ ≤ (1 + (number a : ℝ)) * (1 + (number a : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = (1 + (number a : ℝ)) ^ 3 := by ring
    have hcomp_sum : Summable (fun k : K => ‖freeOp 1 g a (a + Finsupp.single k 1)‖) :=
      (hsg.mul_left ((1 + (number a : ℝ)) ^ 3)).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
        rw [hval k]
        have hs := hsqrt_le ((a k : ℝ) + 1) (by positivity) (by linarith [hcard_le k])
        nlinarith [norm_nonneg (hat g k)]
    have hsm_d : Summable (fun d : O => ‖freeOp 1 g a d‖) := by
      rw [← (hinj.summable_iff (fun d hd => hzero d hd))]
      exact hcomp_sum
    refine ⟨hsm_d, ?_⟩
    rw [← hinj.tsum_eq (fun d hd => by by_contra hnr; exact hd (hzero d hnr))]
    exact (hcomp_sum.tsum_le_tsum (fun k => by
      rw [hval k]
      have hs := hsqrt_le ((a k : ℝ) + 1) (by positivity) (by linarith [hcard_le k])
      nlinarith [norm_nonneg (hat g k)]) (hsg.mul_left _)).trans_eq tsum_mul_left
  | 2 =>
    let φ : a.support → K → O := fun k m => a - Finsupp.single k.1 1 + Finsupp.single (k.1 - m) 1
    have hφ_inj : ∀ k : a.support, Function.Injective (φ k) := fun k m1 m2 heq => by
      by_contra hne
      have h1 := congrArg (fun u : O => u (k.1 - m1)) heq
      dsimp only [φ] at h1
      have hne' : k.1 - m2 ≠ k.1 - m1 := fun h => hne (sub_right_injective h.symm)
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne'.symm] at h1
      omega
    have hpt : ∀ d : O, ‖freeOp 2 g a d‖ ≤
        ∑ k : a.support, ∑' m : K,
          if d = φ k m then (1 + (number a : ℝ)) ^ 2 * ‖hat g m‖ else 0 := fun d => by
      change ‖∑ k ∈ a.support, ∑ h ∈ d.support,
        if a = d - Finsupp.single h 1 + Finsupp.single k 1 then
          hat g (k - h) * (Real.sqrt (d h : ℝ) : ℂ) *
            (Real.sqrt (((((d - (Finsupp.single h 1 : O) : O) k) : ℕ) : ℝ) + 1) : ℂ)
        else 0‖ ≤ _
      refine (norm_sum_le _ _).trans ?_
      rw [← Finset.sum_coe_sort a.support]
      refine Finset.sum_le_sum fun k _ => ?_
      refine (norm_sum_le _ _).trans ?_
      have hle_sum : ∑ h ∈ d.support,
          ‖if a = d - Finsupp.single h 1 + Finsupp.single k.1 1 then
            hat g (k.1 - h) * (Real.sqrt (d h : ℝ) : ℂ) *
              (Real.sqrt (((((d - (Finsupp.single h 1 : O) : O) k.1) : ℕ) : ℝ) + 1) : ℂ)
           else 0‖ ≤
          ∑ h ∈ d.support,
            if d = φ k (k.1 - h) then (1 + (number a : ℝ)) ^ 2 * ‖hat g (k.1 - h)‖ else 0 :=
        Finset.sum_le_sum fun h hh => by
          by_cases heq : a = d - Finsupp.single h 1 + Finsupp.single k.1 1
          · have hinv : d = φ k (k.1 - h) := by
              dsimp [φ]; rw [sub_sub_cancel]; ext m
              have h1 := congrArg (fun u : O => u m) heq; dsimp at h1
              have hkp : 1 ≤ a k.1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp k.2)
              have hhp : 1 ≤ d h := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hh)
              by_cases hmk : m = k.1 <;> by_cases hmh : m = h <;> simp_all [Finsupp.single_eq_of_ne] <;> omega
            rw [ite_eq_left heq, ite_eq_left hinv]
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
            have hdh : (d h : ℝ) ≤ 1 + (number a : ℝ) := by
              have h1 := congrArg (fun u : O => u h) heq; dsimp at h1
              have hle : d h ≤ a h + 1 := by by_cases hkh : h = k.1 <;> simp_all [Finsupp.single_eq_of_ne] <;> omega
              linarith [show (d h : ℝ) ≤ (a h : ℝ) + 1 by exact_mod_cast hle, hcard_le h]
            have hdk : ((((d - (Finsupp.single h 1 : O) : O) k.1) : ℕ) : ℝ) + 1 ≤ 1 + (number a : ℝ) := by
              have h1 := congrArg (fun u : O => u k.1) heq
              rw [Finsupp.add_apply, Finsupp.single_eq_same] at h1
              linarith [show ((((d - (Finsupp.single h 1 : O) : O) k.1) : ℕ) : ℝ) + 1 = (a k.1 : ℝ) by exact_mod_cast h1.symm, hcard_le k.1]
            have hs1 := hsqrt_le _ (Nat.cast_nonneg _) hdh
            have hs2' := hsqrt_le (((((d - (Finsupp.single h 1 : O) : O) k.1) : ℕ) : ℝ) + 1) (by positivity) hdk
            calc ‖hat g (k.1 - h)‖ * Real.sqrt (d h : ℝ) *
                  Real.sqrt (((((d - (Finsupp.single h 1 : O) : O) k.1) : ℕ) : ℝ) + 1)
                = ‖hat g (k.1 - h)‖ * (Real.sqrt (d h : ℝ) *
                  Real.sqrt (((((d - (Finsupp.single h 1 : O) : O) k.1) : ℕ) : ℝ) + 1)) := by ring
              _ ≤ ‖hat g (k.1 - h)‖ * ((1 + (number a : ℝ)) * (1 + (number a : ℝ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hs1 hs2' (Real.sqrt_nonneg _) (by positivity)) (norm_nonneg _)
              _ = (1 + (number a : ℝ)) ^ 2 * ‖hat g (k.1 - h)‖ := by ring
          · rw [ite_eq_right heq, norm_zero]; split_ifs <;> positivity
      refine hle_sum.trans ?_
      have hsm_m : Summable (fun m : K => if d = φ k m then (1 + (number a : ℝ)) ^ 2 * ‖hat g m‖ else 0) :=
        (hsg.mul_left _).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          fun m => by
            by_cases hm : d = φ k m
            · rw [ite_eq_left hm]
            · rw [ite_eq_right hm]; exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
      rw [show (∑ h ∈ d.support, if d = φ k (k.1 - h) then (1 + (number a : ℝ)) ^ 2 * ‖hat g (k.1 - h)‖ else 0) =
          ∑ m ∈ d.support.image (fun h => k.1 - h), if d = φ k m then (1 + (number a : ℝ)) ^ 2 * ‖hat g m‖ else 0 from
        (Finset.sum_image (f := fun m : K => if d = φ k m then (1 + (number a : ℝ)) ^ 2 * ‖hat g m‖ else 0)
          fun x _ y _ h => sub_right_injective h).symm]
      exact hsm_m.sum_le_tsum _ fun _ _ => by split_ifs <;> positivity
    have hsm_k : ∀ k : a.support,
        Summable (fun d : O => ∑' m : K, if d = φ k m then (1 + (number a : ℝ)) ^ 2 * ‖hat g m‖ else 0) ∧
        (∑' d : O, ∑' m : K, if d = φ k m then (1 + (number a : ℝ)) ^ 2 * ‖hat g m‖ else 0) =
          (1 + (number a : ℝ)) ^ 2 * ∑' m : K, ‖hat g m‖ := fun k => by
      let tk : O → ℝ := fun d => ∑' m : K, if d = φ k m then (1 + (number a : ℝ)) ^ 2 * ‖hat g m‖ else 0
      have htk_zero : ∀ d : O, d ∉ Set.range (φ k) → tk d = 0 := fun d hd => by
        dsimp [tk]; rw [tsum_congr fun m => ite_eq_right fun heq => hd ⟨m, heq.symm⟩, tsum_zero]
      have htk_val : ∀ m : K, tk (φ k m) = (1 + (number a : ℝ)) ^ 2 * ‖hat g m‖ := fun m => by
        dsimp [tk]; rw [tsum_eq_single m (fun m' hm' => ite_eq_right fun heq => hm' (hφ_inj k heq.symm)),
          ite_eq_left rfl]
      have hsm_tk : Summable tk := by
        rw [← (hφ_inj k).summable_iff htk_zero]
        exact (hsg.mul_left _).congr fun m => (htk_val m).symm
      refine ⟨hsm_tk, ?_⟩
      rw [← (hφ_inj k).tsum_eq fun d hd => by by_contra hnr; exact hd (htk_zero d hnr)]
      change ∑' m : K, tk (φ k m) = _
      simp_rw [htk_val]; exact tsum_mul_left
    have hsm_maj : Summable (fun d : O => ∑ k : a.support, ∑' m : K, if d = φ k m then (1 + (number a : ℝ)) ^ 2 * ‖hat g m‖ else 0) :=
      summable_sum fun k _ => (hsm_k k).1
    have hsm_d : Summable (fun d : O => ‖freeOp 2 g a d‖) := hsm_maj.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
    refine ⟨hsm_d, ?_⟩
    calc ∑' d : O, ‖freeOp 2 g a d‖
        ≤ ∑' d : O, ∑ k : a.support, ∑' m : K, if d = φ k m then (1 + (number a : ℝ)) ^ 2 * ‖hat g m‖ else 0 :=
          hsm_d.tsum_le_tsum hpt hsm_maj
      _ = ∑ k : a.support, ∑' d : O, ∑' m : K, if d = φ k m then (1 + (number a : ℝ)) ^ 2 * ‖hat g m‖ else 0 :=
          Summable.tsum_finsetSum fun k _ => (hsm_k k).1
      _ = (a.support.card : ℝ) * ((1 + (number a : ℝ)) ^ 2 * ∑' m : K, ‖hat g m‖) := by
          simp_rw [(hsm_k _).2]; simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 + (number a : ℝ)) ^ 3 * ∑' m : K, ‖hat g m‖ := by
          have hs_nn : 0 ≤ ∑' m : K, ‖hat g m‖ := tsum_nonneg fun _ => norm_nonneg _
          have h1 := mul_le_mul_of_nonneg_right (by linarith [hsupp_card] : (a.support.card : ℝ) ≤ 1 + (number a : ℝ))
            (mul_nonneg (sq_nonneg (1 + (number a : ℝ))) hs_nn)
          linarith

lemma freeOp_number_step (j : Fin 3) (g : Tor3 → ℂ) (a d : O) (hne : freeOp j g a d ≠ 0) :
    number d ≤ number a + 1 := by
  match j with
  | 0 =>
    unfold freeOp ac at hne; simp only [↓reduceIte] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hk with heq
    · have := congrArg number heq; rw [number_add, number_single] at this; omega
    · exact absurd rfl hk
  | 1 =>
    unfold freeOp ac at hne; simp only [Fin.isValue, one_ne_zero, ↓reduceIte, star_ne_zero] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hk with heq
    · have := congrArg number heq; rw [number_add, number_single] at this; omega
    · exact absurd rfl hk
  | 2 =>
    change (∑ k ∈ a.support, ∑ h ∈ d.support,
      if a = d - Finsupp.single h 1 + Finsupp.single k 1 then
        hat g (k - h) * (Real.sqrt (d h : ℝ) : ℂ) *
          (Real.sqrt (((((d - (Finsupp.single h 1 : O) : O) k) : ℕ) : ℝ) + 1) : ℂ)
      else 0) ≠ 0 at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨h, hh, hkh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    split_ifs at hkh with heq
    · have h1 : d - Finsupp.single h 1 + Finsupp.single h 1 = d := by
        ext m; by_cases hm : m = h
        · subst hm; have := Finsupp.mem_support_iff.mp hh; simp; omega
        · simp [Finsupp.single_eq_of_ne hm]
      have h2 := congrArg number heq; rw [number_add, number_single] at h2
      have h3 := congrArg number h1; rw [number_add, number_single] at h3; omega
    · exact absurd rfl hkh

lemma summable_tail_freeOp : ∀ (r : ℕ) (kind : Fin r → Fin 3) (f : Fin r → Tor3 → ℂ)
    (_hf : ∀ j, smoothPer (f j)) (a0 : O),
    Summable (fun tail : Fin r → O =>
      ∏ j : Fin r, ‖freeOp (kind j) (f j) ((Fin.cons (α := fun _ => O) a0 tail) j.castSucc) ((Fin.cons (α := fun _ => O) a0 tail) j.succ)‖) ∧
    (∑' tail : Fin r → O,
      ∏ j : Fin r, ‖freeOp (kind j) (f j) ((Fin.cons (α := fun _ => O) a0 tail) j.castSucc) ((Fin.cons (α := fun _ => O) a0 tail) j.succ)‖) ≤
    ((1 + (number a0 : ℝ) + r) ^ (3 * r)) * ∏ j : Fin r, ∑' k : K, ‖hat (f j) k‖ := by
  intro r
  induction r with
  | zero => intro _ _ _ _; exact ⟨(hasSum_fintype _).summable, by simp⟩
  | succ r ih =>
    intro kind f hf a0
    let e : (O × (Fin r → O)) ≃ (Fin (r + 1) → O) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun u => (u 0, fun j => u j.succ)
        left_inv := fun ⟨a1, tl⟩ => by simp
        right_inv := fun u => by ext i; cases i using Fin.cases <;> simp }
    let G : O → (Fin r → O) → ℝ := fun a1 tl =>
      ‖freeOp (kind 0) (f 0) a0 a1‖ *
        ∏ j : Fin r, ‖freeOp (kind j.succ) (f j.succ)
          ((Fin.cons (α := fun _ => O) a1 tl) j.castSucc) ((Fin.cons (α := fun _ => O) a1 tl) j.succ)‖
    have hG_eq : ∀ p : O × (Fin r → O),
        (∏ j : Fin (r + 1), ‖freeOp (kind j) (f j)
          ((Fin.cons (α := fun _ => O) a0 (e p)) j.castSucc)
          ((Fin.cons (α := fun _ => O) a0 (e p)) j.succ)‖) =
        G p.1 p.2 := fun ⟨a1, tl⟩ => by
      have hep : e (a1, tl) = Fin.cons (α := fun _ => O) a1 tl := rfl
      rw [hep]; dsimp only [G]
      rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
      refine congrArg (‖freeOp (kind 0) (f 0) a0 a1‖ * ·) (Finset.prod_congr rfl fun j _ => ?_)
      have h1 : (Fin.cons (α := fun _ => O) a0 (Fin.cons (α := fun _ => O) a1 tl)) j.succ.castSucc =
          (Fin.cons (α := fun _ => O) a1 tl) j.castSucc := by
        rw [← Fin.succ_castSucc, Fin.cons_succ]
      rw [h1]
    have hrow0 := summable_row_freeOp_cube (kind 0) (hf 0) a0
    have hih : ∀ a1 : O, Summable (G a1) ∧
        (∑' tl : Fin r → O, G a1 tl) ≤
        ‖freeOp (kind 0) (f 0) a0 a1‖ *
          ((1 + (number a0 : ℝ) + (r + 1)) ^ (3 * r) * ∏ j : Fin r, ∑' k : K, ‖hat (f j.succ) k‖) :=
      fun a1 => by
        obtain ⟨hs1, hb1⟩ := ih (fun j => kind j.succ) (fun j => f j.succ) (fun j => hf j.succ) a1
        refine ⟨hs1.mul_left _, ?_⟩
        dsimp [G]; rw [tsum_mul_left]
        by_cases hz : freeOp (kind 0) (f 0) a0 a1 = 0
        · simp [hz]
        · have hstep := freeOp_number_step (kind 0) (f 0) a0 a1 hz
          refine mul_le_mul_of_nonneg_left (hb1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _))) (norm_nonneg _)
          refine pow_le_pow_left₀ (by positivity) ?_ (3 * r)
          have : (number a1 : ℝ) ≤ (number a0 : ℝ) + 1 := by exact_mod_cast hstep
          push_cast; linarith
    have houter : Summable (fun a1 : O => ∑' tl : Fin r → O, G a1 tl) :=
      (hrow0.1.mul_right _).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by dsimp [G]; positivity)
        fun a1 => (hih a1).2
    have hprod_sum : Summable (Function.uncurry G) :=
      (summable_prod_of_nonneg fun p => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mpr
        ⟨fun a1 => (hih a1).1, houter⟩
    have hsm : Summable (fun tail : Fin (r + 1) → O =>
        ∏ j : Fin (r + 1), ‖freeOp (kind j) (f j)
          ((Fin.cons (α := fun _ => O) a0 tail) j.castSucc)
          ((Fin.cons (α := fun _ => O) a0 tail) j.succ)‖) := by
      rw [← e.summable_iff]
      exact hprod_sum.congr fun p => (hG_eq p).symm
    refine ⟨hsm, ?_⟩
    rw [← e.tsum_eq]
    simp_rw [hG_eq]
    rw [show (∑' c : O × (Fin r → O), G c.1 c.2) = ∑' p : O × (Fin r → O), Function.uncurry G p from rfl,
      hprod_sum.tsum_prod]
    calc ∑' a1 : O, ∑' tl : Fin r → O, G a1 tl
        ≤ ∑' a1 : O, ‖freeOp (kind 0) (f 0) a0 a1‖ *
            ((1 + (number a0 : ℝ) + (r + 1)) ^ (3 * r) * ∏ j : Fin r, ∑' k : K, ‖hat (f j.succ) k‖) :=
          houter.tsum_le_tsum (fun a1 => (hih a1).2) (hrow0.1.mul_right _)
      _ = (∑' a1 : O, ‖freeOp (kind 0) (f 0) a0 a1‖) *
            ((1 + (number a0 : ℝ) + (r + 1)) ^ (3 * r) * ∏ j : Fin r, ∑' k : K, ‖hat (f j.succ) k‖) :=
          tsum_mul_right
      _ ≤ ((1 + (number a0 : ℝ) + (r + 1)) ^ 3 * ∑' k : K, ‖hat (f 0) k‖) *
            ((1 + (number a0 : ℝ) + (r + 1)) ^ (3 * r) * ∏ j : Fin r, ∑' k : K, ‖hat (f j.succ) k‖) :=
          mul_le_mul_of_nonneg_right (hrow0.2.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 3)
            (tsum_nonneg fun _ => norm_nonneg _))) (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _))
      _ = ((1 + (number a0 : ℝ) + (r + 1 : ℕ)) ^ (3 * (r + 1))) * ∏ j : Fin (r + 1), ∑' k : K, ‖hat (f j) k‖ := by
          rw [Fin.prod_univ_succ]; push_cast; rw [show 3 * ((r : ℕ) + 1) = 3 + 3 * r by ring, pow_add]; ring

lemma summable_w_mul_poly (sel : Bool) {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (m : ℕ) :
    Summable (fun a : O => w sel t b a * (1 + (number a : ℝ)) ^ m) := by
  let δ : ℝ := min (t * Real.pi ^ 2) (b / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hw2 := (summable_w_and_z_eq sel (t := t / 2) (b := b / 2) (by positivity) (by positivity)).1
  have hMb : ∀ n : ℕ, (1 + (n : ℝ)) ^ m * Real.exp (-δ * n) ≤ Real.exp δ * ((m.factorial : ℝ) / δ ^ m) := fun n => by
    have hpow := Real.pow_div_factorial_le_exp (δ * (1 + (n : ℝ))) (by positivity) m
    rw [mul_pow] at hpow
    have h1 := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-(δ * (1 + (n : ℝ))))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (Nat.cast_nonneg m.factorial) (pow_nonneg hδ.le m))
    have he : (m.factorial : ℝ) / δ ^ m * (δ ^ m * (1 + (n : ℝ)) ^ m / (m.factorial : ℝ) * Real.exp (-(δ * (1 + (n : ℝ))))) =
        (1 + (n : ℝ)) ^ m * Real.exp (-(δ * (1 + (n : ℝ)))) := by
      field_simp [pow_ne_zero m hδ.ne', (show (m.factorial : ℝ) ≠ 0 by positivity)]
    have hex : Real.exp (-δ * n) = Real.exp δ * Real.exp (-(δ * (1 + (n : ℝ)))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hex]; nlinarith [Real.exp_pos δ]
  refine (hw2.mul_right (Real.exp δ * ((m.factorial : ℝ) / δ ^ m))).of_nonneg_of_le
    (fun a => mul_nonneg (by unfold w; split_ifs <;> positivity) (by positivity)) fun a => ?_
  have hdec : w sel t b a ≤ w sel (t / 2) (b / 2) a * Real.exp (-δ * (number a : ℝ)) := by
    cases sel with
    | false =>
      simp only [w, Bool.false_eq_true, ↓reduceIte, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [min_le_right (t * Real.pi ^ 2) (b / 2), energy_nonneg a, Nat.cast_nonneg (α := ℝ) (number a)]
    | true =>
      by_cases h0 : a 0 = 0
      · simp only [w, ↓reduceIte, h0, ← Real.exp_add, Real.exp_le_exp]
        nlinarith [min_le_left (t * Real.pi ^ 2) (b / 2), energy_ge_mul_number a h0]
      · simp [w, h0]
  calc w sel t b a * (1 + (number a : ℝ)) ^ m
      ≤ w sel (t / 2) (b / 2) a * ((1 + (number a : ℝ)) ^ m * Real.exp (-δ * (number a : ℝ))) := by
        nlinarith [hdec, show (0 : ℝ) ≤ (1 + (number a : ℝ)) ^ m by positivity]
    _ ≤ w sel (t / 2) (b / 2) a * (Real.exp δ * ((m.factorial : ℝ) / δ ^ m)) :=
        mul_le_mul_of_nonneg_left (hMb (number a)) (by unfold w; split_ifs <;> positivity)

lemma summable_norm_free_term (sel : Bool) {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    {q : ℕ} (kind : Fin q → Fin 3) (f : Fin q → Tor3 → ℂ) (hf : ∀ j, smoothPer (f j))
    (s : Fin q → ℝ) :
    let term := fun a : Fin (q + 1) → O => if a (Fin.last q) = a 0 then
      ((w sel t b (a 0) / z sel t b : ℝ) : ℂ) * ∏ j : Fin q,
        Complex.exp (Complex.I * ((s j * (energy (a j.castSucc) - energy (a j.succ)) : ℝ) : ℂ)) *
          freeOp (kind j) (f j) (a j.castSucc) (a j.succ)
      else 0
    Summable (fun a : Fin (q + 1) → O => ‖term a‖) := by
  intro term
  have hz_pos := (summable_w_and_z_eq sel ht hb).2.2
  let e : (O × (Fin q → O)) ≃ (Fin (q + 1) → O) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun u => (u 0, fun j => u j.succ)
      left_inv := fun ⟨a0, tl⟩ => by simp
      right_inv := fun u => by ext i; cases i using Fin.cases <;> simp }
  have hw_nn : ∀ a0 : O, 0 ≤ w sel t b a0 := fun a0 => by unfold w; split_ifs <;> positivity
  let P : O → (Fin q → O) → ℝ := fun a0 tl =>
    (w sel t b a0 / z sel t b) *
      ∏ j : Fin q, ‖freeOp (kind j) (f j) ((Fin.cons (α := fun _ => O) a0 tl) j.castSucc) ((Fin.cons (α := fun _ => O) a0 tl) j.succ)‖
  have hP_sum : Summable (Function.uncurry P) := by
    have hP_nn : ∀ p : O × (Fin q → O), 0 ≤ Function.uncurry P p :=
      fun p => mul_nonneg (div_nonneg (hw_nn p.1) hz_pos.le) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    refine (summable_prod_of_nonneg hP_nn).mpr ⟨fun a0 =>
      (summable_tail_freeOp q kind f hf a0).1.mul_left (w sel t b a0 / z sel t b), ?_⟩
    let C : ℝ := ((1 + (q : ℝ)) ^ (3 * q)) * (z sel t b)⁻¹ * ∏ j : Fin q, ∑' k : K, ‖hat (f j) k‖
    have hsm_w : Summable (fun a0 : O => w sel t b a0 * (1 + (number a0 : ℝ)) ^ (3 * q) * C) :=
      (summable_w_mul_poly sel ht hb (3 * q)).mul_right C
    refine hsm_w.of_nonneg_of_le (fun a0 => tsum_nonneg fun tl => hP_nn (a0, tl)) fun a0 => ?_
    change ∑' tl : Fin q → O, (w sel t b a0 / z sel t b) *
      ∏ j : Fin q, ‖freeOp (kind j) (f j)
        ((Fin.cons (α := fun _ => O) a0 tl) j.castSucc) ((Fin.cons (α := fun _ => O) a0 tl) j.succ)‖ ≤ _
    rw [tsum_mul_left]
    have hb := (summable_tail_freeOp q kind f hf a0).2
    have hpoly : (1 + (number a0 : ℝ) + (q : ℝ)) ^ (3 * q) ≤ (1 + (q : ℝ)) ^ (3 * q) * (1 + (number a0 : ℝ)) ^ (3 * q) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) (number a0), Nat.cast_nonneg (α := ℝ) q]) _
    calc w sel t b a0 / z sel t b * _
        ≤ w sel t b a0 / z sel t b * ((1 + (number a0 : ℝ) + q) ^ (3 * q) * ∏ j : Fin q, ∑' k : K, ‖hat (f j) k‖) :=
          mul_le_mul_of_nonneg_left hb (div_nonneg (hw_nn a0) hz_pos.le)
      _ ≤ w sel t b a0 / z sel t b * (((1 + (q : ℝ)) ^ (3 * q) * (1 + (number a0 : ℝ)) ^ (3 * q)) * ∏ j : Fin q, ∑' k : K, ‖hat (f j) k‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly (Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _))
            (div_nonneg (hw_nn a0) hz_pos.le)
      _ = w sel t b a0 * (1 + (number a0 : ℝ)) ^ (3 * q) * C := by dsimp [C]; ring
  rw [← e.summable_iff]
  refine hP_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  dsimp [term, e, P, Function.uncurry]
  split_ifs
  · simp only [Fin.cons_zero]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hw_nn p.1) hz_pos.le), norm_prod]
    refine le_of_eq (congrArg _ (Finset.prod_congr rfl fun j _ => ?_))
    rw [norm_mul, show ‖Complex.exp (Complex.I * ((s j * (energy ((Fin.cons (α := fun _ => O) p.1 p.2) j.castSucc) - energy ((Fin.cons (α := fun _ => O) p.1 p.2) j.succ)) : ℝ) : ℂ))‖ = 1 by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I], one_mul]
  · rw [norm_zero]; exact mul_nonneg (div_nonneg (hw_nn p.1) hz_pos.le) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end FerroDQSTL
