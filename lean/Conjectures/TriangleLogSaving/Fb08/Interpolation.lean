import Conjectures.TriangleLogSaving.Fb08.Foundation

noncomputable section
namespace FB08

theorem ip_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

theorem ip_e_shape (x : ℝ) :
    e x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  unfold e
  push_cast
  ring_nf

theorem ip_e_norm (x : ℝ) : ‖e x‖ = 1 := by
  rw [ip_e_shape, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem ip_e_dist (x y : ℝ) : ‖e x - e y‖ ≤ 8 * |x - y| := by
  have hxy : e x - e y = (e (x - y) - 1) * e y := by
    rw [sub_mul, ← ip_e_add, sub_add_cancel, one_mul]
  rw [hxy, norm_mul, ip_e_norm, mul_one, ip_e_shape]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x-y))).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

theorem ip_e_low (x : ℝ) (hx : |x| ≤ 1 / 2) : 4 * |x| ≤ ‖e x - 1‖ := by
  rw [ip_e_shape, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    show (2 * Real.pi * x) / 2 = Real.pi * x by ring]
  have ha : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, div_eq_mul_one_div Real.pi]
    exact mul_le_mul_of_nonneg_left hx Real.pi_pos.le
  have hh := Real.mul_abs_le_abs_sin ha
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc,
    div_mul_cancel₀ _ Real.pi_pos.ne'] at hh
  linarith

end FB08
end

noncomputable section
namespace FB08.Interp

open Finset ZMod
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]

def coeF (v : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  (N:ℂ)⁻¹ * 𝓕 v k

def grids (N : ℕ) [NeZero N] (g : ℝ → ℂ) (j : ZMod N) : ℂ :=
  g ((j.val:ℝ)/N)

def rad (k : ZMod N) : ℝ := |(k.valMinAbs : ℝ)|

lemma npos : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N

omit [NeZero N] in
lemma rad_nonneg (k : ZMod N) : 0 ≤ rad k := abs_nonneg _

lemma rad_half (k : ZMod N) : rad k ≤ (N:ℝ)/2 := by
  have hk : (k.valMinAbs.natAbs:ℝ) ≤ ((N / 2 : ℕ):ℝ) := by
    exact_mod_cast ZMod.natAbs_valMinAbs_le k
  have h : rad k = (k.valMinAbs.natAbs:ℝ) := by
    rw [rad, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h]
  refine hk.trans ?_
  simpa using (Nat.cast_div_le (m := N) (n := 2) (α := ℝ))

lemma char_center (k : ZMod N) :
    stdAddChar k = e ((k.valMinAbs:ℝ)/N) := by
  have h := ZMod.stdAddChar_coe (N := N) k.valMinAbs
  rw [ZMod.coe_valMinAbs] at h
  rw [h, e]
  push_cast
  rw [mul_div_assoc]

lemma char_grid (k j : ZMod N) :
    stdAddChar (k*j) = e ((k.valMinAbs:ℝ)*((j.val:ℝ)/N)) := by
  have h := ZMod.stdAddChar_coe (N := N) (k.valMinAbs * j.val)
  rw [Int.cast_mul, ZMod.coe_valMinAbs, Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [h, e]
  push_cast
  ring_nf

lemma char_lower (k : ZMod N) :
    rad k ≤ (N:ℝ) * ‖stdAddChar k - 1‖ := by
  have hn : 0 < (N:ℝ) := npos
  rw [char_center, ← div_le_iff₀' hn]
  have h : |(k.valMinAbs:ℝ)/N| = rad k / N := by
    rw [abs_div, abs_of_pos hn, rad]
  rw [← h]
  refine le_trans ?_ (ip_e_low _ ?_)
  · linarith [abs_nonneg ((k.valMinAbs:ℝ)/N)]
  · rw [h, div_le_iff₀ hn]
    linarith [rad_half k]

lemma recover (v : ZMod N → ℂ) (j : ZMod N) :
    (∑ k, coeF v k * stdAddChar (k*j)) = v j := by
  calc
    _ = (ZMod.dft.symm (𝓕 v)) j := by
      rw [ZMod.invDFT_apply, smul_eq_mul, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [coeF, smul_eq_mul]
      ring
    _ = v j := by rw [LinearEquiv.symm_apply_apply]

lemma char_conj (k : ZMod N) :
    stdAddChar (-k) = conj (stdAddChar k) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj]
  exact Circle.norm_coe (ZMod.toCircle k)

lemma conj_recover (v : ZMod N → ℂ) (j : ZMod N) :
    (∑ k, stdAddChar (-(j*k)) * conj (coeF v k)) = conj (v j) := by
  conv_rhs => rw [← recover v j, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, char_conj, mul_comm j, mul_comm]

lemma parseval (v : ZMod N → ℂ) :
    (∑ k, ‖coeF v k‖^2) = (N:ℝ)⁻¹ * ∑ j, ‖v j‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj']
  calc
    _ = ∑ k, ∑ j, (N:ℂ)⁻¹ * v j * (stdAddChar (-(j*k)) * conj (coeF v k)) := by
      refine sum_congr rfl fun k _ => ?_
      conv_lhs => lhs; rw [coeF, dft_apply, mul_sum]
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul]
      ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum, conj_recover, mul_assoc]

lemma coeF_le (v : ZMod N → ℂ) {K : ℝ} (h : ∀ j, ‖v j‖ ≤ K) :
    (∑ k, ‖coeF v k‖^2) ≤ K^2 := by
  have hn : 0 < (N:ℝ) := npos
  rw [parseval]
  calc
    _ ≤ (N:ℝ)⁻¹ * ∑ _j : ZMod N, K^2 := by
      gcongr with j
      exact h j
    _ = K^2 := by
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, inv_mul_cancel_left₀ hn.ne']

lemma char_shift (j k : ZMod N) :
    stdAddChar (-(j*k)) = stdAddChar k * stdAddChar (-((j+1)*k)) := by
  rw [← AddChar.map_add_eq_mul]
  have h : k + -((j+1)*k) = -(j*k) := by
    rw [add_mul, one_mul, neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]
  rw [h]

lemma sum_shift (u : ZMod N → ℂ) : ∑ j, u (j+1) = ∑ j, u j := by
  simpa only [Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) u

lemma dft_shift (v : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (fun j => v (j+1)) k = stdAddChar k * 𝓕 v k := by
  simp only [dft_apply, smul_eq_mul]
  rw [← sum_shift (fun j => stdAddChar (-(j*k)) * v j), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [char_shift j k, mul_assoc]

lemma coeF_shift (v : ZMod N → ℂ) (k : ZMod N) :
    coeF (fun j => v (j+1)) k = stdAddChar k * coeF v k := by
  rw [coeF, dft_shift, coeF, mul_left_comm]

lemma coeF_diff (v : ZMod N → ℂ) (k : ZMod N) :
    coeF (fun j => v (j+1) - v j) k = (stdAddChar k - 1) * coeF v k := by
  have h : coeF (fun j => v (j+1) - v j) k =
      coeF (fun j => v (j+1)) k - coeF v k := by
    simp only [coeF, dft_apply, smul_sub, sum_sub_distrib, mul_sub]
  rw [h, coeF_shift, sub_mul, one_mul]

end FB08.Interp
end

noncomputable section
namespace FB08.Interp

open Finset

variable {N : ℕ} [NeZero N]

lemma grid_mem (j : ZMod N) : (j.val:ℝ) / N ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 0 < (N:ℝ) := npos
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hn, one_mul]
  exact_mod_cast (ZMod.val_lt j).le

lemma grid_next (g : ℝ → ℂ) (hg : g 0 = g 1) (j : ZMod N) :
    grids N g (j+1) = g (((j.val:ℝ) + 1) / N) := by
  have hn : 0 < (N:ℝ) := npos
  have hj := ZMod.val_lt j
  have hj' : (↑(j.val + 1) : ZMod N) = j + 1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [grids, ← hj']
  have hle : j.val + 1 ≤ N := Nat.succ_le_of_lt hj
  rcases lt_or_eq_of_le hle with h|h
  · rw [ZMod.val_natCast_of_lt h, Nat.cast_add, Nat.cast_one]
  · have h' : (j.val:ℝ) + 1 = N := by exact_mod_cast h
    rw [h', h, ZMod.natCast_self, ZMod.val_zero, Nat.cast_zero, zero_div, div_self hn.ne', hg]

lemma grid_diff (g : ℝ → ℂ) {K M : ℝ} (hg : g 0 = g 1)
    (hl : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
        ‖g u - g v‖ ≤ K * M * |u - v|) (j : ZMod N) :
    ‖grids N g (j + 1) - grids N g j‖ ≤ K * M / N := by
  have hn : 0 < (N:ℝ) := npos
  have ht : (((j.val:ℝ) + 1) / N) ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn, one_mul]
    exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt j)
  rw [grid_next g hg, grids]
  refine (hl _ ht _ (grid_mem j)).trans_eq ?_
  rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity : (0:ℝ) < 1/N),
    mul_one_div]

theorem grid_L2 (N : ℕ) [NeZero N] (g : ℝ → ℂ) {K : ℝ}
    (hb : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖g u‖ ≤ K) :
    (∑ k, ‖coeF (grids N g) k‖^2) ≤ K^2 :=
  coeF_le _ fun j => hb _ (grid_mem j)

lemma rad_L2_aux (v : ZMod N → ℂ) {B : ℝ}
    (hd : ∀ j : ZMod N, ‖v (j+1) - v j‖ ≤ B / N) :
    (∑ k, (rad k * ‖coeF v k‖)^2) ≤ B^2 := by
  have hn : 0 < (N:ℝ) := npos
  let u := fun j => v (j+1) - v j
  have hu : (∑ k, ‖coeF u k‖^2) ≤ (B / N)^2 := coeF_le u hd
  calc
    _ ≤ ∑ k, (N:ℝ)^2 * ‖coeF u k‖^2 := by
      refine sum_le_sum fun k _ => ?_
      change (rad k * ‖coeF v k‖)^2 ≤ (N:ℝ)^2 *
        ‖coeF (fun j => v (j+1) - v j) k‖^2
      rw [coeF_diff, norm_mul, ← mul_pow, ← mul_assoc]
      exact pow_le_pow_left₀ (mul_nonneg (rad_nonneg _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (char_lower k) (norm_nonneg _)) _
    _ = (N:ℝ)^2 * ∑ k, ‖coeF u k‖^2 := (mul_sum _ _ _).symm
    _ ≤ (N:ℝ)^2 * (B/N)^2 := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    _ = B^2 := by rw [← mul_pow, mul_div_cancel₀ _ hn.ne']

theorem grid_rad_L2 (N : ℕ) [NeZero N] (g : ℝ → ℂ) {K M : ℝ} (hg : g 0 = g 1)
    (hl : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
        ‖g u - g v‖ ≤ K * M * |u - v|) :
    (∑ k, (rad k * ‖coeF (grids N g) k‖)^2) ≤ (K*M)^2 :=
  rad_L2_aux _ (grid_diff g hg hl)

end FB08.Interp
end

noncomputable section
namespace FB08.Interp
open Finset

lemma wt_step {x : ℝ} (hx : 1 ≤ x) :
    (x⁻¹)^2 ≤ 2 * x⁻¹ - 2 * (x+1)⁻¹ := by
  have hp : 0 < x := by linarith
  have he : 0 < x + 1 := by positivity
  field_simp
  linarith

lemma wt_half (M : ℝ) (hm : 1 ≤ M) (n : ℕ) :
    ∑ j ∈ range n, ((M + (j:ℝ))⁻¹)^2 ≤ 2 * M⁻¹ := by
  let F : ℕ → ℝ := fun j => 2 * (M + (j:ℝ))⁻¹
  calc
    _ ≤ ∑ j ∈ range n, (F j - F (j+1)) := by
      refine sum_le_sum fun j _ => ?_
      simp only [F, Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact wt_step (hm.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    _ = F 0 - F n := sum_range_sub' F n
    _ ≤ 2 * M⁻¹ := by
      have hp : 0 < M := by linarith
      simp only [F, Nat.cast_zero, add_zero]
      exact sub_le_self _ (by positivity)

lemma wt_abs (M : ℝ) (hm : 1 ≤ M) (s : Finset ℤ) :
    ∑ k ∈ s, ((M + |(k:ℝ)|)⁻¹)^2 ≤ 4 * M⁻¹ := by
  let n := s.sup Int.natAbs + 1
  let u : Finset ℤ := (range n).image Nat.cast
  let v : Finset ℤ := (range n).image fun j : ℕ => -(j:ℤ)
  have hsub : s ⊆ u ∪ v := by
    intro k hk
    have h : k.natAbs ∈ range n := mem_range.mpr (Nat.lt_succ_of_le (le_sup hk))
    rcases le_total 0 k with hp|hp
    · exact mem_union.mpr (Or.inl (mem_image.mpr
        ⟨k.natAbs, h, by rw [← Int.abs_eq_natAbs, abs_of_nonneg hp]⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨k.natAbs, h, by rw [← Int.abs_eq_natAbs, abs_of_nonpos hp, neg_neg]⟩))
  let f : ℤ → ℝ := fun k => ((M + |(k:ℝ)|)⁻¹)^2
  have hu : ∑ k ∈ u, f k ≤ 2 * M⁻¹ := by
    have hi : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
    rw [show u = (range n).image Nat.cast from rfl, sum_image hi.injOn]
    simpa only [f, Int.cast_natCast, Nat.abs_cast] using wt_half M hm n
  have hv : ∑ k ∈ v, f k ≤ 2 * M⁻¹ := by
    have hi : Function.Injective (fun j : ℕ => -(j:ℤ)) := by
      intro j k h
      exact_mod_cast neg_injective h
    rw [show v = (range n).image (fun j : ℕ => -(j:ℤ)) from rfl, sum_image hi.injOn]
    simpa only [f, Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast] using wt_half M hm n
  calc
    ∑ k ∈ s, f k ≤ ∑ k ∈ u ∪ v, f k :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ (∑ k ∈ u ∪ v, f k) + ∑ k ∈ u ∩ v, f k :=
      le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
    _ = (∑ k ∈ u, f k) + ∑ k ∈ v, f k := sum_union_inter
    _ ≤ 4 * M⁻¹ := by linarith only [hu,hv]

end FB08.Interp
end

noncomputable section
namespace FB08.Interp
open Finset

variable {N : ℕ} [NeZero N]

lemma wt_sum (N : ℕ) [NeZero N] {M : ℝ} (hm : 1 ≤ M) :
    (∑ k : ZMod N, ((M + rad k)⁻¹)^2) ≤ 4 * M⁻¹ := by
  have h := wt_abs _ hm ((Finset.univ : Finset (ZMod N)).image ZMod.valMinAbs)
  rwa [sum_image ZMod.injective_valMinAbs.injOn] at h

lemma wt_mix {b : ZMod N → ℂ} {K M : ℝ}
    (hb : (∑ k, ‖b k‖^2) ≤ K^2)
    (hd : (∑ k, (rad k * ‖b k‖)^2) ≤ (K*M)^2) :
    (∑ k, ((M + rad k) * ‖b k‖)^2) ≤ 4 * (K*M)^2 := by
  calc
    _ ≤ ∑ k, (2 * M^2 * ‖b k‖^2 + 2 * (rad k * ‖b k‖)^2) := by
      refine sum_le_sum fun k _ => ?_
      linarith only [sq_nonneg ((M-rad k) * ‖b k‖)]
    _ = 2 * M^2 * (∑ k, ‖b k‖^2) + 2 * ∑ k, (rad k * ‖b k‖)^2 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * M^2 * K^2 + 2 * (K*M)^2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
        (mul_le_mul_of_nonneg_left hd (by norm_num))
    _ = _ := by ring

lemma coeff_L1 {b : ZMod N → ℂ} {K M : ℝ} (hk : 0 ≤ K) (hm : 1 ≤ M)
    (hb : (∑ k, ‖b k‖^2) ≤ K^2)
    (hd : (∑ k, (rad k * ‖b k‖)^2) ≤ (K*M)^2) :
    (∑ k, ‖b k‖) ≤ 4 * K * Real.sqrt M := by
  have hp : 0 < M := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = (∑ k, ((M + rad k) * ‖b k‖) * (M + rad k)⁻¹)^2 := by
      refine congrArg (fun r : ℝ => r^2) (sum_congr rfl fun k _ => ?_)
      have he := add_pos_of_pos_of_nonneg hp (rad_nonneg k)
      field_simp
    _ ≤ (∑ k, ((M + rad k) * ‖b k‖)^2) * ∑ k : ZMod N, ((M + rad k)⁻¹)^2 :=
      sum_mul_sq_le_sq_mul_sq univ _ _
    _ ≤ 4 * (K*M)^2 * (4 * M⁻¹) :=
      mul_le_mul (wt_mix hb hd) (wt_sum N hm) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow (4*K), Real.sq_sqrt hp.le]
      field_simp

def tau (k : ℤ) : ℝ := -(Real.pi / 4) * (k:ℝ)

lemma tau_abs (k : ℤ) : |tau k| = (Real.pi / 4) * |(k:ℝ)| := by
  rw [tau, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < Real.pi / 4)]

omit [NeZero N] in
lemma tau_rad (k : ZMod N) : rad k / 2 ≤ |tau k.valMinAbs| := by
  rw [tau_abs, div_eq_mul_one_div, mul_comm (rad k), rad]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi]) (abs_nonneg _)

lemma coeff_weight {b : ZMod N → ℂ} {K : ℝ} (hk : 0 ≤ K)
    (hb : (∑ k, ‖b k‖^2) ≤ K^2) :
    (∑ k, ‖b k‖/(1+|tau k.valMinAbs|)) ≤ 4 * K := by
  have hs : (∑ k, ‖b k‖ * (1 + rad k)⁻¹) ≤ 2 * K := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (∑ k, ‖b k‖^2) * ∑ k : ZMod N, ((1 + rad k)⁻¹)^2 :=
        sum_mul_sq_le_sq_mul_sq univ _ _
      _ ≤ K^2 * (4 * (1:ℝ)⁻¹) :=
        mul_le_mul hb (wt_sum N le_rfl) (by positivity) (sq_nonneg _)
      _ = _ := by ring_nf
  calc
    _ ≤ ∑ k, 2 * (‖b k‖ * (1 + rad k)⁻¹) := by
      refine sum_le_sum fun k _ => ?_
      rw [← div_eq_mul_inv, ← mul_div_assoc]
      have hr := rad_nonneg k
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [mul_assoc 2, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [tau_rad k]) (norm_nonneg _)
    _ = 2 * ∑ k, ‖b k‖ * (1 + rad k)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ 4 * K := by linarith only [hs]

lemma coeff_deriv {b : ZMod N → ℂ} {K M : ℝ} (hk : 0 ≤ K) (hm : 1 ≤ M)
    (hd : (∑ k, (rad k * ‖b k‖)^2) ≤ (K*M)^2) :
    (∑ k, rad k * ‖b k‖) ≤ K * M * Real.sqrt N := by
  have hp : 0 < M := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  have h := sum_mul_sq_le_sq_mul_sq univ (fun k => rad k * ‖b k‖) (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h
  rw [mul_pow (K*M), Real.sq_sqrt (Nat.cast_nonneg _)]
  exact h.trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))

end FB08.Interp
end

noncomputable section
namespace FB08.Interp
open Finset

variable {N : ℕ} [NeZero N]

def trig (v : ZMod N → ℂ) (u : ℝ) : ℂ :=
  ∑ k, coeF v k * e ((k.valMinAbs:ℝ) * u)

lemma trig_grid (v : ZMod N → ℂ) (j : ZMod N) :
    trig v ((j.val:ℝ)/N) = v j := by
  simp only [trig, ← char_grid, recover]

lemma trig_lip (v : ZMod N → ℂ) (u w : ℝ) :
    ‖trig v u - trig v w‖ ≤
      8 * (∑ k, rad k * ‖coeF v k‖) * |u - w| := by
  rw [trig, trig, ← sum_sub_distrib, mul_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left (ip_e_dist _ _) (norm_nonneg _)).trans_eq ?_
  rw [← mul_sub, abs_mul, rad]
  ring

lemma floor_grid (N : ℕ) [NeZero N] (u : ℝ) (hu : u ∈ Set.Ico (0:ℝ) 1) :
    ∃ j : ZMod N, |u - (j.val:ℝ)/N| ≤ (N:ℝ)⁻¹ := by
  have hn : 0 < (N:ℝ) := npos
  have hpu : 0 ≤ u * N := mul_nonneg hu.1 hn.le
  have hf : ⌊u * N⌋₊ < N :=
    (Nat.floor_lt hpu).mpr (by simpa using mul_lt_mul_of_pos_right hu.2 hn)
  refine ⟨(⌊u * N⌋₊ : ZMod N), ?_⟩
  rw [ZMod.val_natCast_of_lt hf]
  have hh := (div_le_iff₀ hn).mpr (Nat.floor_le hpu)
  rw [abs_of_nonneg (sub_nonneg.mpr hh), sub_le_iff_le_add, ← one_div,
    ← add_div, le_div_iff₀ hn]
  linarith only [Nat.lt_floor_add_one (u * N)]

theorem trig_error (N : ℕ) [NeZero N] (g : ℝ → ℂ) {K M : ℝ} (hk : 0 ≤ K)
    (hm : 1 ≤ M) (hg : g 0 = g 1)
    (hl : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
        ‖g u - g v‖ ≤ K * M * |u - v|) (u : ℝ) (hu : u ∈ Set.Ico (0:ℝ) 1) :
    ‖g u - trig (grids N g) u‖ ≤ K*M / N + 8 * (K*M*Real.sqrt N) / N := by
  obtain ⟨j,hj⟩ := floor_grid N u hu
  let w := (j.val:ℝ) / N
  have hw : w ∈ Set.Icc (0:ℝ) 1 := grid_mem j
  have hp : 0 < M := by linarith
  have hrough := hl u ⟨hu.1, hu.2.le⟩ w hw
  have heq : trig (grids N g) w = g w := trig_grid _ _
  have htri := trig_lip (grids N g) u w
  have hder := coeff_deriv hk hm (grid_rad_L2 N g hg hl)
  have hdist := dist_triangle (g u) (g w) (trig (grids N g) u)
  simp only [dist_eq_norm] at hdist
  refine hdist.trans (add_le_add ?_ ?_)
  · rw [div_eq_mul_inv]
    exact hrough.trans (mul_le_mul_of_nonneg_left hj (by positivity))
  · rw [norm_sub_rev, ← heq, div_eq_mul_inv]
    refine htri.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hder (by norm_num)) hj (abs_nonneg _)
      (by positivity)

lemma error_X {K M X : ℝ} (hk : 0 ≤ K) (hx : 1 ≤ X) (hm : M ≤ 4*Real.sqrt X) :
    K*M / X^4 + 8 * (K*M*Real.sqrt (X^4)) / X^4 ≤ (40*K)/X := by
  have hp : 0 < X := by linarith
  have hs : M ≤ 4 * X := hm.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩) (by norm_num))
  have hsq : Real.sqrt (X^4) = X^2 := by
    rw [show X^4 = (X^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  rw [hsq]
  calc
    _ ≤ K*(4*X)/X^4 + 8*(K*(4*X)*X^2)/X^4 := by gcongr
    _ = 4*K/X^3 + 32*K/X := by field_simp; ring
    _ ≤ 4*K/X + 32*K/X := by
      gcongr
      exact le_self_pow₀ hx (by decide)
    _ ≤ _ := by rw [← add_div]; gcongr; linarith

end FB08.Interp
end

noncomputable section
namespace FB08
open Finset Filter
namespace Interp

lemma window_arg {X x : ℝ} (hx : 0 < X) (hl : X/16 ≤ x) (hu : x ≤ 4*X) :
    1/2 + Real.log (x / X) / 8 ∈ Set.Ico (0:ℝ) 1 := by
  have lo : (16:ℝ)⁻¹ ≤ x / X := (le_div_iff₀ hx).mpr (by linarith)
  have up : x / X ≤ 16 := (div_le_iff₀ hx).mpr (by linarith)
  have ha := Real.log_le_log (by norm_num : (0:ℝ) < 16⁻¹) lo
  have hb := Real.log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ) < 16⁻¹) lo) up
  have hc : Real.log 16 < 4 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  rw [Real.log_inv] at ha
  constructor <;> linarith only [ha,hb,hc]

def rot (X : ℝ) (k : ℤ) : ℂ :=
  e ((k:ℝ) * (1/2 - Real.log X / 8))

lemma rotate {X x : ℝ} (hX : 0 < X) (hx : 0 < x) (k : ℤ) :
    rot X k * logPhase (tau k) x = e ((k:ℝ) * (1/2 + Real.log (x/X) / 8)) := by
  rw [rot, e, e, logPhase, tau, Real.log_div hx.ne' hX.ne', ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

lemma tau_le {N : ℕ} [NeZero N] (k : ZMod N) : |tau k.valMinAbs| ≤ (N:ℝ) := by
  rw [tau_abs]
  have hh : ((Real.pi / 4) * |(k.valMinAbs:ℝ)|) ≤ 1 * rad k :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)
  rw [one_mul] at hh
  exact hh.trans ((rad_half k).trans (half_le_self (Nat.cast_nonneg _)))

lemma approx_grid {K : ℝ} (hk : 1 ≤ K) (X : ℕ) (hX : 1 ≤ X) (M : ℝ) (g : ℝ → ℂ)
    (hm : 1 ≤ M) (hu : M ≤ 4 * Real.sqrt X)
    (hg : g 0 = g 1)
    (hb : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖g u‖ ≤ K)
    (hl : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
      ‖g u - g v‖ ≤ K * M * |u - v|) :
    MApprox X M (40*K) (fun x => g (1/2 + Real.log (x / X) / 8)) := by
  have hX' : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hXp : 0 < (X:ℝ) := by linarith
  have hk' : 0 ≤ K := by linarith
  let N := X^4
  have hN : (N : ℝ) = (X:ℝ)^4 := by simp [N]
  have : NeZero N := ⟨by
    dsimp [N]
    exact pow_ne_zero _ (by omega)⟩
  let v := grids N g
  let b : ℤ → ℂ := fun k => coeF v (k:ZMod N) * rot X k
  have hn (k : ZMod N) : ‖b k.valMinAbs‖ = ‖coeF v k‖ := by
    simp only [b, rot, ZMod.coe_valMinAbs, norm_mul, ip_e_norm, mul_one]
  have hi := ZMod.injective_valMinAbs (n := N)
  refine ⟨(univ : Finset (ZMod N)).image ZMod.valMinAbs, b, tau, ?_, ?_, ?_, ?_⟩
  · intro k h
    obtain ⟨r, _, rfl⟩ := mem_image.mp h
    refine (tau_le r).trans ?_
    rw [hN]
    have hj : 1 ≤ (X:ℝ)^4 := one_le_pow₀ hX'
    have hq : (X:ℝ)^4 ≤ ((X:ℝ)^4)^3 := le_self_pow₀ hj (by decide)
    linarith only [hj, hq]
  · rw [sum_image hi.injOn]
    simp only [hn]
    exact (coeff_L1 hk' hm (grid_L2 N g hb) (grid_rad_L2 N g hg hl)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · rw [sum_image hi.injOn]
    simp only [hn]
    exact (coeff_weight hk' (grid_L2 N g hb)).trans (by linarith)
  · intro x hx hx'
    have hxp : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [sum_image hi.injOn]
    simp only [b, ZMod.coe_valMinAbs, mul_assoc, rotate hXp hxp]
    refine (trig_error N g hk' hm hg hl _ (window_arg hXp hx hx')).trans ?_
    rw [hN]
    exact error_X hk' hX' hu

end Interp

theorem mellin_interp (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ (M : ℝ) (g : ℝ → ℂ),
      1 ≤ M → M ≤ 4 * Real.sqrt X →
      g 0 = g 1 →
      (∀ u ∈ Set.Icc (0:ℝ) 1, ‖g u‖ ≤ K) →
      (∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
        ‖g u - g v‖ ≤ K * M * |u - v|) →
      MApprox X M C (fun x => g (1/2 + Real.log (x / X) / 8)) := by
  refine ⟨40*K, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with X hX
  exact Interp.approx_grid hK X hX

end FB08
end
