import Mathlib
import Conjectures.EdgePublic.FerroWholePartitionDensityL2.HeatKernelAndLiggett
import Conjectures.EdgePublic.FerroWholePartitionDensityL2.ClassBasis

/-
Free heat trace limit `(Ci3)` via 1-particle discrete Fourier diagonalization,
Liggett's SEP correlation bound (`liggett_sep_product_le`), and Duhamel comparison
between the k-particle interchange generator and the free k-particle Laplacian.
-/

noncomputable section
open Finset BigOperators Filter Topology
open scoped Classical

namespace FerroWPD

open FerroPermCmp

/-! ### Part 1: 1-particle heat kernel formula, bound, and trace limit -/

def lam1D (l : ℕ) (m : ZMod (l + 3)) : ℝ :=
  1 - Real.cos (2 * Real.pi * (m.val : ℝ) / ((l : ℝ) + 3))

def lam3D (l : ℕ) (k : Torus l) : ℝ :=
  ∑ d : Fin 3, lam1D l (k d)

def p1 (l : ℕ) (s : ℝ) (x y : Torus l) : ℝ :=
  (heatOp l (siteAct l) s (deltaVec y)).ofLp x

lemma p1_nonneg (l : ℕ) {s : ℝ} (hs : 0 ≤ s) (x y : Torus l) : 0 ≤ p1 l s x y :=
  heatOp_nonneg l (siteAct l) hs (fun z => by simp [deltaVec_apply]; split_ifs <;> norm_num) x

lemma p1_symm (l : ℕ) (s : ℝ) (x y : Torus l) : p1 l s x y = p1 l s y x := by
  have h := heatOp_isSymmetric l (siteAct l) s (deltaVec x) (deltaVec y)
  calc p1 l s x y
      = inner ℝ (deltaVec x) (heatOp l (siteAct l) s (deltaVec y)) := (inner_deltaVec_left x _).symm
    _ = inner ℝ (heatOp l (siteAct l) s (deltaVec x)) (deltaVec y) := h.symm
    _ = inner ℝ (deltaVec y) (heatOp l (siteAct l) s (deltaVec x)) := real_inner_comm _ _
    _ = p1 l s y x := inner_deltaVec_left y _

lemma p1_zero (l : ℕ) (x y : Torus l) : p1 l 0 x y = if x = y then 1 else 0 := by
  unfold p1; rw [heatOp_zero]; exact deltaVec_apply y x

lemma p1_comp (l : ℕ) (s₁ s₂ : ℝ) (x y : Torus l) :
    ∑ z : Torus l, p1 l s₁ x z * p1 l s₂ z y = p1 l (s₁ + s₂) x y := by
  unfold p1; rw [heatOp_comp]
  have hdecomp : heatOp l (siteAct l) s₂ (deltaVec y) =
      ∑ z : Torus l, (heatOp l (siteAct l) s₂ (deltaVec y)).ofLp z • deltaVec z := by
    ext w; simp [deltaVec_apply]
  conv_rhs => rw [hdecomp, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

lemma p1_sum_eq_one (l : ℕ) (s : ℝ) (x : Torus l) : ∑ y : Torus l, p1 l s x y = 1 := by
  have h1 : (heatOp l (siteAct l) s (toE fun _ => (1 : ℝ))).ofLp x = 1 := by
    have he : torusGen l (siteAct l) (toE fun _ => (1 : ℝ)) = (0 : ℝ) • toE fun _ => (1 : ℝ) := by
      ext z; simp [torusGen_apply, toE]
    have hh := heatOp_eigenvalue l (siteAct l) s 0 he
    rw [mul_zero, Real.exp_zero, one_smul] at hh
    exact congrArg (fun v => v.ofLp x) hh
  have hdecomp : (toE fun _ : Torus l => (1 : ℝ)) = ∑ y : Torus l, deltaVec y := by
    ext z; simp [deltaVec_apply, toE]
  rw [hdecomp, map_sum] at h1
  simpa [p1] using h1

lemma p1_eq_fourier (l : ℕ) (s : ℝ) (x y : Torus l) :
    p1 l s x y = (vol l : ℝ)⁻¹ * ∑ k : Torus l,
      Real.exp (-s * lam3D l k) * Real.cos (2 * Real.pi * torusDot k (x - y) / ((l : ℝ) + 3)) := by
  let N : ℝ := (vol l : ℝ)
  have hN_pos : 0 < N := vol_cast_pos l
  let vk : Torus l → ESpace (Torus l) := fun k =>
    toE fun u => Real.cos (2 * Real.pi * torusDot k (u - y) / ((l : ℝ) + 3))
  have hdecomp : deltaVec y = N⁻¹ • ∑ k : Torus l, vk k := by
    ext u; simp only [deltaVec_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, vk, toE]
    rw [torus_cos_orth l (u - y)]
    by_cases huy : u = y
    · subst huy; simp only [sub_self, ite_true]
      have : (((l + 3) ^ 3 : ℕ) : ℝ) = N := rfl
      rw [this]; exact (inv_mul_cancel₀ hN_pos.ne').symm
    · simp [huy, sub_ne_zero.mpr huy]
  unfold p1; rw [hdecomp, map_smul, map_sum]
  have heig : ∀ k : Torus l, heatOp l (siteAct l) s (vk k) = Real.exp (-s * lam3D l k) • vk k := fun k =>
    heatOp_eigenvalue l (siteAct l) s (lam3D l k) (oneParticle_eigen_cos l k y)
  simp_rw [heig]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, vk, toE]
  rfl

lemma p1_trace_eq_cube (l : ℕ) (s : ℝ) :
    ∑ x : Torus l, p1 l s x x = (∑ m : ZMod (l + 3), Real.exp (-s * lam1D l m)) ^ 3 := by
  simp_rw [p1_eq_fourier, sub_self, show ∀ k : Torus l, torusDot k 0 = 0 from fun k => by simp [torusDot],
    mul_zero, zero_div, Real.cos_zero, mul_one]
  rw [Finset.sum_const, Finset.card_univ, card_torus, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (vol_cast_pos l).ne', one_mul]
  let e3 : Torus l ≃ ZMod (l + 3) × ZMod (l + 3) × ZMod (l + 3) :=
    { toFun := fun k => (k 0, k 1, k 2)
      invFun := fun p j => match j with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun k => funext fun j => by fin_cases j <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have h1 : ∑ k : Torus l, Real.exp (-s * lam3D l k) =
      ∑ p : ZMod (l + 3) × ZMod (l + 3) × ZMod (l + 3),
        Real.exp (-s * lam1D l p.1) * Real.exp (-s * lam1D l p.2.1) * Real.exp (-s * lam1D l p.2.2) := by
    refine Fintype.sum_equiv e3 _ _ fun k => ?_
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    dsimp only [e3, Equiv.coe_fn_mk, lam3D]; rw [Fin.sum_univ_three]; ring
  rw [h1, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private lemma one_sub_cos_ge_sq {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by
  have hsin : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
    have hpos : 0 ≤ |θ| / 2 ∧ |θ| / 2 ≤ Real.pi / 2 := ⟨by positivity, by linarith⟩
    have hj := Real.mul_le_sin hpos.1 hpos.2
    have h1 : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
      rcases le_or_gt 0 θ with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg h]))]
      · rw [abs_of_neg h, show -θ / 2 = -(θ / 2) by ring, Real.sin_neg, abs_of_nonpos
          (by have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(θ / 2)) (by linarith) (by linarith [abs_of_neg h]); rw [Real.sin_neg] at this; linarith)]
    rw [h1]; convert hj using 1; ring
  have hsq : θ ^ 2 / Real.pi ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ |θ| / Real.pi) hsin 2
    simpa [div_pow, sq_abs] using h1
  have hid : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    have hs := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this; linarith
  rw [hid]
  have heq : 2 / Real.pi ^ 2 * θ ^ 2 = 2 * (θ ^ 2 / Real.pi ^ 2) := by ring
  linarith

private lemma summable_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast (by simpa [sq] using Nat.le_mul_self n : n ≤ n ^ 2)
      nlinarith)
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)))
  refine summable_of_sum_le (c := Real.exp 0 + 2 * ∑' n : ℕ, Real.exp (-c * (n : ℝ) ^ 2))
    (fun _ => (Real.exp_pos _).le) fun F => ?_
  have hsub : ∑ k ∈ F, Real.exp (-c * (k : ℝ) ^ 2) ≤
      (∑ n ∈ F.image Int.natAbs, Real.exp (-c * (n : ℝ) ^ 2)) +
      (∑ n ∈ F.image Int.natAbs, Real.exp (-c * (n : ℝ) ^ 2)) := by
    let Spos := F.filter (fun k : ℤ => 0 ≤ k)
    let Sneg := F.filter (fun k : ℤ => ¬ (0 ≤ k))
    rw [← Finset.sum_filter_add_sum_filter_not F (fun k : ℤ => 0 ≤ k)]
    refine add_le_add ?_ ?_
    · calc ∑ k ∈ Spos, Real.exp (-c * (k : ℝ) ^ 2)
          = ∑ n ∈ Spos.image Int.natAbs, Real.exp (-c * (n : ℝ) ^ 2) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun k hk => ?_
              have h0 : 0 ≤ k := (Finset.mem_filter.mp hk).2
              congr 2
              rw [← sq_abs (k : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            · intro a ha b hb hab
              have ha0 := (Finset.mem_filter.mp ha).2; have hb0 := (Finset.mem_filter.mp hb).2
              omega
        _ ≤ ∑ n ∈ F.image Int.natAbs, Real.exp (-c * (n : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image (Finset.filter_subset _ _))
              fun _ _ _ => (Real.exp_pos _).le
    · calc ∑ k ∈ Sneg, Real.exp (-c * (k : ℝ) ^ 2)
          = ∑ n ∈ Sneg.image Int.natAbs, Real.exp (-c * (n : ℝ) ^ 2) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun k hk => ?_
              have h0 : ¬ (0 ≤ k) := (Finset.mem_filter.mp hk).2
              congr 2
              rw [← sq_abs (k : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            · intro a ha b hb hab
              have ha0 := (Finset.mem_filter.mp ha).2; have hb0 := (Finset.mem_filter.mp hb).2
              omega
        _ ≤ ∑ n ∈ F.image Int.natAbs, Real.exp (-c * (n : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image (Finset.filter_subset _ _))
              fun _ _ _ => (Real.exp_pos _).le
  have hle := hnat.sum_le_tsum (F.image Int.natAbs) fun _ _ => (Real.exp_pos _).le
  linarith [Real.exp_pos 0]

lemma oneD_sum_le_exp_bound (l : ℕ) {s : ℝ} (hs : 0 < s) :
    ∑ m : ZMod (l + 3), Real.exp (-s * lam1D l m) ≤
      ∑' k : ℤ, Real.exp (-8 * (s / ((l : ℝ) + 3) ^ 2) * (k : ℝ) ^ 2) := by
  let R : ℝ := (l : ℝ) + 3
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hs_pos : 0 < s := hs
  have hsum_Z : Summable (fun k : ℤ => Real.exp (-8 * (s / R ^ 2) * (k : ℝ) ^ 2)) := by
    have := summable_exp_neg_mul_sq (c := 8 * (s / R ^ 2)) (by positivity)
    exact this.congr fun k => by ring_nf
  let emb (m : ZMod (l + 3)) : ℤ :=
    if 2 * m.val ≤ l + 3 then (m.val : ℤ) else (m.val : ℤ) - ((l + 3 : ℕ) : ℤ)
  have hemb_inj : Function.Injective emb := fun a b hab => by
    have ha := ZMod.val_lt a; have hb := ZMod.val_lt b
    dsimp [emb] at hab
    split_ifs at hab <;> apply ZMod.val_injective (l + 3) <;> omega
  have hterm : ∀ m : ZMod (l + 3), Real.exp (-s * lam1D l m) ≤
      Real.exp (-8 * (s / R ^ 2) * (emb m : ℝ) ^ 2) := fun m => by
    apply Real.exp_le_exp.mpr
    have hm_lt : m.val < l + 3 := ZMod.val_lt m
    have hcos : Real.cos (2 * Real.pi * (m.val : ℝ) / R) = Real.cos (2 * Real.pi * (emb m : ℝ) / R) := by
      dsimp [emb]; split_ifs
      · rfl
      · push_cast
        rw [show 2 * Real.pi * ((m.val : ℝ) - R) / R = 2 * Real.pi * (m.val : ℝ) / R - 2 * Real.pi by
          field_simp [hR_pos.ne'], Real.cos_sub_two_pi]
    have habs : |2 * Real.pi * (emb m : ℝ) / R| ≤ Real.pi := by
      rw [abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      dsimp [emb]; split_ifs with h
      · rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
        have : (2 * m.val : ℝ) ≤ R := by dsimp [R]; exact_mod_cast h
        nlinarith [Real.pi_pos]
      · have heqR : (m.val : ℝ) - ((l : ℝ) + 3) = -((l + 3 - m.val : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : m.val ≤ l + 3)]; push_cast; ring
        push_cast
        rw [heqR, abs_neg, abs_of_nonneg (by positivity)]
        have : (2 * (l + 3 - m.val) : ℝ) ≤ R := by
          have h1 : (2 * (l + 3 - m.val) : ℕ) ≤ l + 3 := by omega
          have h1r : ((2 * (l + 3 - m.val) : ℕ) : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast h1
          dsimp [R]; push_cast at h1r ⊢; linarith
        nlinarith [Real.pi_pos]
    have hge := one_sub_cos_ge_sq habs
    have hlam : 8 * ((emb m : ℝ) ^ 2 / R ^ 2) ≤ lam1D l m := by
      unfold lam1D; rw [hcos]
      have : 2 / Real.pi ^ 2 * (2 * Real.pi * (emb m : ℝ) / R) ^ 2 = 8 * ((emb m : ℝ) ^ 2 / R ^ 2) := by
        field_simp [Real.pi_ne_zero, hR_pos.ne']; ring
      linarith
    have : -s * lam1D l m ≤ -s * (8 * ((emb m : ℝ) ^ 2 / R ^ 2)) := by nlinarith
    linarith [show -s * (8 * ((emb m : ℝ) ^ 2 / R ^ 2)) = -8 * (s / R ^ 2) * (emb m : ℝ) ^ 2 by ring]
  calc ∑ m : ZMod (l + 3), Real.exp (-s * lam1D l m)
      ≤ ∑ m : ZMod (l + 3), Real.exp (-8 * (s / R ^ 2) * (emb m : ℝ) ^ 2) := Finset.sum_le_sum fun m _ => hterm m
    _ = ∑ k ∈ Finset.univ.image emb, Real.exp (-8 * (s / R ^ 2) * (k : ℝ) ^ 2) :=
        (Finset.sum_image (f := fun k : ℤ => Real.exp (-8 * (s / R ^ 2) * (k : ℝ) ^ 2))
          fun _ _ _ _ h => hemb_inj h).symm
    _ ≤ ∑' k : ℤ, Real.exp (-8 * (s / R ^ 2) * (k : ℝ) ^ 2) :=
        hsum_Z.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

lemma p1_le_of_ge (l : ℕ) {t₀ s : ℝ} (ht₀ : 0 < t₀) (hs : t₀ * ((l : ℝ) + 3) ^ 2 ≤ s) (x y : Torus l) :
    p1 l s x y ≤ (∑' k : ℤ, Real.exp (-8 * t₀ * (k : ℝ) ^ 2)) ^ 3 / (vol l : ℝ) := by
  let R : ℝ := (l : ℝ) + 3
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs
  rw [p1_eq_fourier, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : ∑ k : Torus l, Real.exp (-s * lam3D l k) * Real.cos (2 * Real.pi * torusDot k (x - y) / R) ≤
      ∑ k : Torus l, Real.exp (-s * lam3D l k) :=
    Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
  have hcube : ∑ k : Torus l, Real.exp (-s * lam3D l k) = (∑ m : ZMod (l + 3), Real.exp (-s * lam1D l m)) ^ 3 := by
    have := p1_trace_eq_cube l s
    simp_rw [p1_eq_fourier, sub_self, show ∀ k : Torus l, torusDot k 0 = 0 from fun k => by simp [torusDot],
      mul_zero, zero_div, Real.cos_zero, mul_one] at this
    rw [Finset.sum_const, Finset.card_univ, card_torus, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (vol_cast_pos l).ne', one_mul] at this
    exact this
  rw [hcube] at hle
  have hsum_t : Summable (fun k : ℤ => Real.exp (-8 * t₀ * (k : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_sq (c := 8 * t₀) (by positivity)).congr fun k => by ring_nf
  have hsum_s : Summable (fun k : ℤ => Real.exp (-8 * (s / R ^ 2) * (k : ℝ) ^ 2)) :=
    hsum_t.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun k =>
      Real.exp_le_exp.mpr (by
        have hdiv : t₀ ≤ s / R ^ 2 := (le_div_iff₀ (by positivity)).mpr hs
        nlinarith [sq_nonneg (k : ℝ)])
  have h1d : ∑ m : ZMod (l + 3), Real.exp (-s * lam1D l m) ≤ ∑' k : ℤ, Real.exp (-8 * t₀ * (k : ℝ) ^ 2) :=
    (oneD_sum_le_exp_bound l hs_pos).trans (hsum_s.tsum_le_tsum (fun k =>
      Real.exp_le_exp.mpr (by
        have hdiv : t₀ ≤ s / R ^ 2 := (le_div_iff₀ (by positivity)).mpr hs
        nlinarith [sq_nonneg (k : ℝ)])) hsum_t)
  exact hle.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) h1d 3)

lemma tendsto_p1_trace {β : ℕ → ℝ} {t : ℝ} (hβ : ∀ l, 0 < β l) (ht : 0 < t)
    (hlim : Tendsto (fun l : ℕ => β l / ((l : ℝ) + 3) ^ 2) atTop (nhds t)) {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun l : ℕ => ∑ x : Torus l, p1 l ((j : ℝ) * β l) x x) atTop (nhds (htTheta t j)) := by
  simp_rw [p1_trace_eq_cube, htTheta_eq_cube ht hj]
  refine Tendsto.pow ?_ 3
  let emb (l : ℕ) (m : ZMod (l + 3)) : ℤ :=
    if 2 * m.val ≤ l + 3 then (m.val : ℤ) else (m.val : ℤ) - ((l + 3 : ℕ) : ℤ)
  let g (l : ℕ) (k : ℤ) : ℝ :=
    if -((l + 3 : ℕ) : ℤ) < 2 * k ∧ 2 * k ≤ ((l + 3 : ℕ) : ℤ) then
      Real.exp (-((j : ℝ) * β l) * (1 - Real.cos (2 * Real.pi * (k : ℝ) / ((l : ℝ) + 3))))
    else 0
  have hsum_eq : ∀ l : ℕ, ∑ m : ZMod (l + 3), Real.exp (-((j : ℝ) * β l) * lam1D l m) = ∑' k : ℤ, g l k := fun l => by
    let R : ℝ := (l : ℝ) + 3
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hsupp : Function.support (g l) ⊆ Finset.univ.image (emb l) := by
      intro k hk; simp only [Function.mem_support, ne_eq, g] at hk
      have hcond : -((l + 3 : ℕ) : ℤ) < 2 * k ∧ 2 * k ≤ ((l + 3 : ℕ) : ℤ) := by by_contra h; exact hk (if_neg h)
      refine Finset.mem_image.mpr ?_
      by_cases hk0 : 0 ≤ k
      · refine ⟨(k.toNat : ZMod (l + 3)), Finset.mem_univ _, ?_⟩
        have hlt : k.toNat < l + 3 := by omega
        have hv : ((k.toNat : ZMod (l + 3))).val = k.toNat := ZMod.val_natCast_of_lt hlt
        dsimp [emb]; rw [hv, if_pos (by omega)]; omega
      · refine ⟨((l + 3 - (-k).toNat : ℕ) : ZMod (l + 3)), Finset.mem_univ _, ?_⟩
        have hlt : l + 3 - (-k).toNat < l + 3 := by omega
        have hv : ((l + 3 - (-k).toNat : ℕ) : ZMod (l + 3)).val = l + 3 - (-k).toNat := ZMod.val_natCast_of_lt hlt
        dsimp [emb]; rw [hv, if_neg (by omega)]; omega
    rw [tsum_eq_sum (s := Finset.univ.image (emb l)) fun k hk => by
      by_contra hne; exact hk (hsupp (Function.mem_support.mpr hne))]
    rw [Finset.sum_image fun a _ b _ he => by
      have ha := ZMod.val_lt a; have hb := ZMod.val_lt b; dsimp [emb] at he
      split_ifs at he <;> apply ZMod.val_injective (l + 3) <;> omega]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm := ZMod.val_lt m
    have hcond : -((l + 3 : ℕ) : ℤ) < 2 * emb l m ∧ 2 * emb l m ≤ ((l + 3 : ℕ) : ℤ) := by
      dsimp [emb]; split_ifs with h <;> constructor <;> omega
    dsimp [g]; rw [if_pos (by push_cast at hcond; exact hcond)]; unfold lam1D
    refine congrArg (fun u : ℝ => Real.exp (-((j : ℝ) * β l) * (1 - u))) ?_
    dsimp [emb]; split_ifs
    · rfl
    · push_cast
      rw [show 2 * Real.pi * ((m.val : ℝ) - R) / R = 2 * Real.pi * (m.val : ℝ) / R - 2 * Real.pi by
        field_simp [hR_pos.ne'], Real.cos_sub_two_pi]
  simp_rw [hsum_eq]
  have hev : ∀ᶠ l : ℕ in atTop, t / 2 ≤ β l / ((l : ℝ) + 3) ^ 2 :=
    (hlim.eventually (lt_mem_nhds (by linarith : t / 2 < t))).mono fun _ h => h.le
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hev
  rw [← tendsto_add_atTop_iff_nat L0]
  unfold ht1D
  have hbound_sum : Summable (fun k : ℤ => Real.exp (-4 * t * (j : ℝ) * (k : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_sq (c := 4 * t * (j : ℝ)) (by positivity)).congr fun k => by ring_nf
  refine tendsto_tsum_of_dominated_convergence hbound_sum (fun k => ?_) ?_
  · let R : ℕ → ℝ := fun l => ((l + L0 : ℕ) : ℝ) + 3
    have hR_atTop : Tendsto R atTop atTop :=
      Filter.tendsto_atTop_mono (fun l => by dsimp [R]; push_cast; linarith) tendsto_natCast_atTop_atTop
    have hcond_ev : ∀ᶠ l : ℕ in atTop, -((l + L0 + 3 : ℕ) : ℤ) < 2 * k ∧ 2 * k ≤ ((l + L0 + 3 : ℕ) : ℤ) := by
      filter_upwards [Filter.eventually_ge_atTop (2 * k.natAbs + 1)] with l hl
      constructor <;> omega
    have harg : Tendsto (fun l : ℕ => 2 * Real.pi * (k : ℝ) / R l) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hR_atTop
    have hcos_lim : Tendsto (fun l : ℕ => R l ^ 2 * (1 - Real.cos (2 * Real.pi * (k : ℝ) / R l)))
        atTop (nhds (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) := by
      have hsq : ∀ l : ℕ, R l ^ 2 * (1 - Real.cos (2 * Real.pi * (k : ℝ) / R l)) =
          2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (Real.sin (Real.pi * (k : ℝ) / R l) / (Real.pi * (k : ℝ) / R l)) ^ 2 := fun l => by
        by_cases hk0 : k = 0
        · simp [hk0]
        · have hRpos : 0 < R l := by dsimp [R]; positivity
          have hx : Real.pi * (k : ℝ) / R l ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hk0)) hRpos.ne'
          have hid : 1 - Real.cos (2 * Real.pi * (k : ℝ) / R l) = 2 * Real.sin (Real.pi * (k : ℝ) / R l) ^ 2 := by
            have := Real.cos_two_mul (Real.pi * (k : ℝ) / R l)
            have hs := Real.sin_sq_add_cos_sq (Real.pi * (k : ℝ) / R l)
            rw [show 2 * (Real.pi * (k : ℝ) / R l) = 2 * Real.pi * (k : ℝ) / R l by ring] at this; linarith
          rw [hid, div_pow]; field_simp [hx, Real.pi_ne_zero, hRpos.ne']
      simp_rw [hsq]
      by_cases hk0 : k = 0
      · simp [hk0]
      · have hsinc : Tendsto (fun x : ℝ => Real.sin x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
          have hd := Real.hasDerivAt_sin 0
          rw [hasDerivAt_iff_tendsto_slope_zero] at hd
          simpa [slope_def_field, Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using hd
        have hx_ne : ∀ l : ℕ, Real.pi * (k : ℝ) / R l ≠ 0 := fun l =>
          div_ne_zero (mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hk0)) (by dsimp [R]; positivity)
        have hx0 : Tendsto (fun l : ℕ => Real.pi * (k : ℝ) / R l) atTop (nhdsWithin 0 {0}ᶜ) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_const_nhds.div_atTop hR_atTop) (Filter.Eventually.of_forall hx_ne)
        simpa using tendsto_const_nhds.mul ((hsinc.comp hx0).pow 2)
    have hprod := ((hlim.comp (tendsto_add_atTop_nat L0)).const_mul (-(j : ℝ))).mul hcos_lim
    have heq : ∀ l : ℕ, -((j : ℝ) * β (l + L0)) * (1 - Real.cos (2 * Real.pi * (k : ℝ) / R l)) =
        -(j : ℝ) * (β (l + L0) / R l ^ 2) * (R l ^ 2 * (1 - Real.cos (2 * Real.pi * (k : ℝ) / R l))) := fun l => by
      have hRpos : 0 < R l := by dsimp [R]; positivity
      field_simp [hRpos.ne']
    have htarget : -(j : ℝ) * t * (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) = -2 * Real.pi ^ 2 * (t * (j : ℝ)) * (k : ℝ) ^ 2 := by ring
    have hcomp := (Real.continuous_exp.tendsto (-(j : ℝ) * t * (2 * Real.pi ^ 2 * (k : ℝ) ^ 2))).comp hprod
    rw [htarget] at hcomp
    refine hcomp.congr' (hcond_ev.mono fun l hl => ?_)
    dsimp [g, Function.comp_apply]
    rw [if_pos (by push_cast at hl ⊢; exact hl)]
    congr 1; exact (heq l).symm
  · refine Filter.Eventually.of_forall fun l k => ?_
    rw [Real.norm_eq_abs]; dsimp [g]
    split_ifs with h
    · rw [abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_exp.mpr
      let R : ℝ := ((l + L0 : ℕ) : ℝ) + 3
      have hRpos : 0 < R := by dsimp [R]; positivity
      have habs : |2 * Real.pi * (k : ℝ) / R| ≤ Real.pi := by
        rw [abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have : (2 * |(k : ℝ)| : ℝ) ≤ R := by
          have h1 : 2 * |k| ≤ ((l + L0 + 3 : ℕ) : ℤ) := by
            rcases abs_cases k with ⟨hk, _⟩ | ⟨hk, _⟩ <;> omega
          have h1r : (2 * (|k| : ℝ)) ≤ ((l + L0 + 3 : ℕ) : ℝ) := by exact_mod_cast h1
          dsimp [R]; push_cast at h1r ⊢; linarith
        nlinarith [Real.pi_pos]
      have hge := one_sub_cos_ge_sq habs
      have hlam : 8 * ((k : ℝ) ^ 2 / R ^ 2) ≤ 1 - Real.cos (2 * Real.pi * (k : ℝ) / R) := by
        have : 2 / Real.pi ^ 2 * (2 * Real.pi * (k : ℝ) / R) ^ 2 = 8 * ((k : ℝ) ^ 2 / R ^ 2) := by
          field_simp [Real.pi_ne_zero, hRpos.ne']; ring
        linarith
      have hβ_ge : t / 2 ≤ β (l + L0) / R ^ 2 := hL0 (l + L0) (Nat.le_add_left L0 l)
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := by positivity
      have hjb_nn : (0 : ℝ) ≤ (j : ℝ) * β (l + L0) := mul_nonneg hj_nn (hβ (l + L0)).le
      have h1 : -((j : ℝ) * β (l + L0)) * (1 - Real.cos (2 * Real.pi * (k : ℝ) / R)) ≤
          -((j : ℝ) * β (l + L0)) * (8 * ((k : ℝ) ^ 2 / R ^ 2)) := by
        nlinarith
      have h2 : -((j : ℝ) * β (l + L0)) * (8 * ((k : ℝ) ^ 2 / R ^ 2)) =
          -8 * (j : ℝ) * (β (l + L0) / R ^ 2) * (k : ℝ) ^ 2 := by ring
      have h3 : (4 * t * (j : ℝ)) * (k : ℝ) ^ 2 ≤ (8 * (j : ℝ) * (β (l + L0) / R ^ 2)) * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg (k : ℝ))
      linarith
    · simp [(Real.exp_pos _).le]

/-! ### Part 2: Liggett `ℓ¹→ℓ^∞` bound on `OmegaK l k` -/

lemma heatOp_omega_le_sep (l k : ℕ) {s : ℝ} (hs : 0 ≤ s) (x y : OmegaK l k) :
    (heatOp l (omegaAct l k) s (deltaVec y)).ofLp x ≤
      (heatOp l (sepAct l k) s (deltaVec ⟨Finset.univ.image y.1, by
        rw [Finset.card_image_of_injective _ y.2, Finset.card_univ, Fintype.card_fin]⟩)).ofLp
      ⟨Finset.univ.image x.1, by
        rw [Finset.card_image_of_injective _ x.2, Finset.card_univ, Fintype.card_fin]⟩ := by
  let φ (f : OmegaK l k) : { A : Finset (Torus l) // A.card = k } :=
    ⟨Finset.univ.image f.1, by rw [Finset.card_image_of_injective _ f.2, Finset.card_univ, Fintype.card_fin]⟩
  have hφ_eqv : ∀ σ f, φ ((omegaAct l k).act σ f) = (sepAct l k).act σ (φ f) := fun σ f => by
    apply Subtype.ext; ext z; simp [φ, omegaAct, sepAct, Finset.image_image]
  rw [heatOp_eq_tsum_net, heatOp_eq_tsum_net]
  have hfac : 0 ≤ Real.exp (-3 * (((l + 3) ^ 3 : ℕ) : ℝ) * s / 2) := (Real.exp_pos _).le
  refine mul_le_mul_of_nonneg_left ?_ hfac
  refine (heatOp_summable_net l (omegaAct l k) s (deltaVec y) x).tsum_le_tsum (fun n => ?_)
    (heatOp_summable_net l (sepAct l k) s (deltaVec (φ y)) (φ x))
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by positivity)
  simp only [deltaVec_apply]
  by_cases he : (omegaAct l k).act (netEdge e) x = y
  · rw [if_pos he, if_pos (by rw [← hφ_eqv, he])]
  · rw [if_neg he]; split_ifs <;> norm_num

lemma heatOp_omega_le_pow (l k : ℕ) {t₀ s : ℝ} (ht₀ : 0 < t₀) (hs : t₀ * ((l : ℝ) + 3) ^ 2 ≤ s)
    (x y : OmegaK l k) :
    (heatOp l (omegaAct l k) s (deltaVec y)).ofLp x ≤
      ((k : ℝ) * (∑' m : ℤ, Real.exp (-8 * t₀ * (m : ℝ) ^ 2)) ^ 3 / (vol l : ℝ)) ^ k := by
  have hs_nn : 0 ≤ s := le_trans (by positivity) hs
  let Sx : { A : Finset (Torus l) // A.card = k } :=
    ⟨Finset.univ.image x.1, by rw [Finset.card_image_of_injective _ x.2, Finset.card_univ, Fintype.card_fin]⟩
  let Sy : { A : Finset (Torus l) // A.card = k } :=
    ⟨Finset.univ.image y.1, by rw [Finset.card_image_of_injective _ y.2, Finset.card_univ, Fintype.card_fin]⟩
  let indY : Torus l → ℝ := fun z => if z ∈ Sy.1 then 1 else 0
  have h1 := heatOp_omega_le_sep l k hs_nn x y
  have h2 : (heatOp l (sepAct l k) s (deltaVec Sy)).ofLp Sx ≤
      (heatOp l (sepAct l k) s (toE fun B => ∏ z ∈ B.1, indY z)).ofLp Sx :=
    heatOp_mono l (sepAct l k) hs_nn (fun B => by
      simp only [deltaVec_apply, toE, WithLp.ofLp_toLp, indY]
      by_cases hB : B = Sy
      · subst hB; simp only [ite_true]
        exact (Finset.prod_eq_one fun z hz => if_pos hz).ge
      · rw [if_neg hB]; exact Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num) Sx
  have h3 := liggett_sep_product_le l k hs_nn (φ := indY) (fun _ => by dsimp [indY]; split_ifs <;> norm_num) Sx
  have h4 : ∀ a : Torus l, (heatOp l (siteAct l) s (toE indY)).ofLp a ≤
      (k : ℝ) * (∑' m : ℤ, Real.exp (-8 * t₀ * (m : ℝ) ^ 2)) ^ 3 / (vol l : ℝ) := fun a => by
    have hdecomp : toE indY = ∑ b ∈ Sy.1, deltaVec b := by
      ext z; simp [indY, toE, deltaVec_apply]
    rw [hdecomp, map_sum]; simp only [WithLp.ofLp_sum, Finset.sum_apply]
    calc ∑ b ∈ Sy.1, p1 l s a b
        ≤ ∑ _b ∈ Sy.1, (∑' m : ℤ, Real.exp (-8 * t₀ * (m : ℝ) ^ 2)) ^ 3 / (vol l : ℝ) :=
          Finset.sum_le_sum fun b _ => p1_le_of_ge l ht₀ hs a b
      _ = (k : ℝ) * (∑' m : ℤ, Real.exp (-8 * t₀ * (m : ℝ) ^ 2)) ^ 3 / (vol l : ℝ) := by
          rw [Finset.sum_const, Sy.2, nsmul_eq_mul]; ring
  have hindY_nn : ∀ z : Torus l, 0 ≤ (toE indY).ofLp z := fun _ => by dsimp [toE, indY]; split_ifs <;> norm_num
  have hprod_le : ∀ (s0 : Finset (Torus l)) (f : Torus l → ℝ) (B : ℝ),
      (∀ a ∈ s0, 0 ≤ f a) → (∀ a ∈ s0, f a ≤ B) → ∏ a ∈ s0, f a ≤ ∏ _a ∈ s0, B := by
    intro s0 f B hf hB; induction s0 using Finset.induction_on with
    | empty => simp
    | @insert a s0 ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hB a (Finset.mem_insert_self a s0))
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)) (fun b hb => hB b (Finset.mem_insert_of_mem hb)))
        (Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb))
        ((hf a (Finset.mem_insert_self a s0)).trans (hB a (Finset.mem_insert_self a s0)))
  refine h1.trans (h2.trans (h3.trans ?_))
  calc ∏ a ∈ Sx.1, (heatOp l (siteAct l) s (toE indY)).ofLp a
      ≤ ∏ _a ∈ Sx.1, ((k : ℝ) * (∑' m : ℤ, Real.exp (-8 * t₀ * (m : ℝ) ^ 2)) ^ 3 / (vol l : ℝ)) :=
        hprod_le Sx.1 _ _ (fun a _ => heatOp_nonneg l (siteAct l) hs_nn hindY_nn a) (fun a _ => h4 a)
    _ = _ := by rw [Finset.prod_const, Sx.2]

/-! ### Part 3: Duhamel comparison and `(Ci3)` limit -/

def freeK (l k : ℕ) (s : ℝ) (x y : Fin k → Torus l) : ℝ :=
  ∏ r : Fin k, p1 l s (x r) (y r)

lemma freeK_nonneg (l k : ℕ) {s : ℝ} (hs : 0 ≤ s) (x y : Fin k → Torus l) : 0 ≤ freeK l k s x y :=
  Finset.prod_nonneg fun r _ => p1_nonneg l hs (x r) (y r)

lemma freeK_sum_eq_one (l k : ℕ) (s : ℝ) (x : Fin k → Torus l) :
    ∑ y : Fin k → Torus l, freeK l k s x y = 1 := by
  unfold freeK
  rw [(Fintype.prod_sum fun r y => p1 l s (x r) y).symm]
  exact Finset.prod_eq_one fun r _ => p1_sum_eq_one l s (x r)

lemma freeK_zero (l k : ℕ) (x y : Fin k → Torus l) :
    freeK l k 0 x y = if x = y then 1 else 0 := by
  unfold freeK; simp_rw [p1_zero]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]; have ⟨r, hr⟩ : ∃ r : Fin k, x r ≠ y r := by by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

lemma freeK_le_of_ge (l k : ℕ) {t₀ s : ℝ} (ht₀ : 0 < t₀) (hs : t₀ * ((l : ℝ) + 3) ^ 2 ≤ s)
    (x y : Fin k → Torus l) :
    freeK l k s x y ≤ ((∑' m : ℤ, Real.exp (-8 * t₀ * (m : ℝ) ^ 2)) ^ 3 / (vol l : ℝ)) ^ k := by
  unfold freeK
  have hprod_le : ∀ (s0 : Finset (Fin k)) (f : Fin k → ℝ) (B : ℝ),
      (∀ a ∈ s0, 0 ≤ f a) → (∀ a ∈ s0, f a ≤ B) → ∏ a ∈ s0, f a ≤ ∏ _a ∈ s0, B := by
    intro s0 f B hf hB; induction s0 using Finset.induction_on with
    | empty => simp
    | @insert a s0 ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hB a (Finset.mem_insert_self a s0))
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)) (fun b hb => hB b (Finset.mem_insert_of_mem hb)))
        (Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb))
        ((hf a (Finset.mem_insert_self a s0)).trans (hB a (Finset.mem_insert_self a s0)))
  calc ∏ r : Fin k, p1 l s (x r) (y r)
      ≤ ∏ _r : Fin k, ((∑' m : ℤ, Real.exp (-8 * t₀ * (m : ℝ) ^ 2)) ^ 3 / (vol l : ℝ)) :=
        hprod_le Finset.univ _ _ (fun r _ => p1_nonneg l (le_trans (by positivity) hs) _ _)
          (fun r _ => p1_le_of_ge l ht₀ hs (x r) (y r))
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma hasDerivAt_finset_prod_fhl {ι : Type*} (s0 : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ) {x : ℝ}
    (hf : ∀ i ∈ s0, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun u => ∏ i ∈ s0, f i u) (∑ i ∈ s0, f' i * ∏ j ∈ s0.erase i, f j x) x := by
  induction s0 using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert a s0 ha ih =>
    have hfun : (fun u => ∏ i ∈ insert a s0, f i u) = fun u => f a u * ∏ i ∈ s0, f i u :=
      funext fun u => Finset.prod_insert ha
    rw [hfun]
    have hmul := (hf a (Finset.mem_insert_self a s0)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]; ring

lemma freeK_hasDerivAt (l k : ℕ) (s : ℝ) (x y : Fin k → Torus l) :
    HasDerivAt (fun r => freeK l k r x y)
      (-((1 / 2 : ℝ) * ∑ r : Fin k, ∑ e : Torus l × Fin 3,
        (freeK l k s x y - freeK l k s (Function.update x r (Equiv.swap e.1 (edgeTip e.1 e.2) (x r))) y))) s := by
  unfold freeK
  have hcoord : ∀ r ∈ (Finset.univ : Finset (Fin k)),
      HasDerivAt (fun u => p1 l u (x r) (y r))
        (-((1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
          (p1 l s (x r) (y r) - p1 l s (Equiv.swap e.1 (edgeTip e.1 e.2) (x r)) (y r)))) s :=
    fun r _ => heatOp_hasDerivAt_coord l (siteAct l) (deltaVec (y r)) (x r) s
  refine (hasDerivAt_finset_prod_fhl Finset.univ (fun r u => p1 l u (x r) (y r)) _ hcoord).congr_deriv ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hprod : ∀ z : Torus l,
      ∏ j ∈ Finset.univ.erase r, p1 l s (Function.update x r z j) (y j) =
      ∏ j ∈ Finset.univ.erase r, p1 l s (x j) (y j) := fun z =>
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hfac : ∀ z : Torus l,
      p1 l s z (y r) * ∏ j ∈ Finset.univ.erase r, p1 l s (x j) (y j) =
      ∏ j : Fin k, p1 l s (Function.update x r z j) (y j) := fun z => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self, hprod z]
  have herase_eq : @Finset.erase (Fin k) (Classical.decEq _) Finset.univ r = Finset.univ.erase r := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  rw [herase_eq]
  rw [show -(1 / 2 * ∑ e : Torus l × Fin 3,
      (p1 l s (x r) (y r) - p1 l s (Equiv.swap e.1 (edgeTip e.1 e.2) (x r)) (y r))) *
      ∏ j ∈ Finset.univ.erase r, p1 l s (x j) (y j) =
    -(1 / 2 : ℝ) * ((∑ e : Torus l × Fin 3,
      (p1 l s (x r) (y r) - p1 l s (Equiv.swap e.1 (edgeTip e.1 e.2) (x r)) (y r))) *
      ∏ j ∈ Finset.univ.erase r, p1 l s (x j) (y j)) by ring]
  rw [Finset.sum_mul]
  rw [show -(1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
      (p1 l s (x r) (y r) - p1 l s (Equiv.swap e.1 (edgeTip e.1 e.2) (x r)) (y r)) *
        ∏ j ∈ Finset.univ.erase r, p1 l s (x j) (y j) =
    -((1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
      ((∏ j : Fin k, p1 l s (x j) (y j)) -
        ∏ j : Fin k, p1 l s (Function.update x r (Equiv.swap e.1 (edgeTip e.1 e.2) (x r)) j) (y j))) by
    rw [neg_mul]; congr 2; refine Finset.sum_congr rfl fun e _ => ?_
    rw [sub_mul, hfac, hfac, Function.update_eq_self]]

lemma card_adj_omega_edges_le (l k : ℕ) (_hk : 1 ≤ k) :
    ((Finset.univ : Finset (OmegaK l k × (Torus l × Fin 3))).filter fun ⟨z, e⟩ =>
      e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1).card ≤
    3 * k ^ 2 * (vol l) ^ (k - 1) := by
  let S := (Finset.univ : Finset (OmegaK l k × (Torus l × Fin 3))).filter fun ⟨z, e⟩ =>
    e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1
  let U := (Finset.univ : Finset ((Fin k × Fin k × Fin 3) × (Fin k → Torus l))).filter fun ⟨p, z⟩ =>
    p.1 ≠ p.2.1 ∧ z p.2.1 = edgeTip (z p.1) p.2.2
  have hleU : S.card ≤ U.card := by
    let f : ↥S → ↥U := fun ⟨⟨z, e⟩, hze⟩ =>
      let hmem := (Finset.mem_filter.mp hze).2
      let r1 := Classical.choose (Finset.mem_image.mp hmem.1)
      let r2 := Classical.choose (Finset.mem_image.mp hmem.2)
      have hr1 : z.1 r1 = e.1 := (Classical.choose_spec (Finset.mem_image.mp hmem.1)).2
      have hr2 : z.1 r2 = edgeTip e.1 e.2 := (Classical.choose_spec (Finset.mem_image.mp hmem.2)).2
      have hne_ab : e.1 ≠ edgeTip e.1 e.2 := by
        intro h; have := congrFun h e.2; simp only [edgeTip, ↓reduceIte] at this
        have h1 : (1 : ZMod (l + 3)) = 0 := add_left_cancel (this.symm.trans (add_zero _).symm)
        haveI : Fact (1 < l + 3) := ⟨by omega⟩
        have h2 := congrArg ZMod.val h1; rw [ZMod.val_one, ZMod.val_zero] at h2; omega
      have hne : r1 ≠ r2 := fun h => hne_ab (hr1.symm.trans ((congrArg z.1 h).trans hr2))
      ⟨((r1, r2, e.2), z.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, by rw [hr1, hr2]⟩⟩
    rw [← Fintype.card_coe S, ← Fintype.card_coe U]
    exact Fintype.card_le_of_injective f fun ⟨⟨z1, e1⟩, h1⟩ ⟨⟨z2, e2⟩, h2⟩ he => by
      have hval := congrArg Subtype.val he
      have hz : z1 = z2 := Subtype.ext (congrArg Prod.snd hval)
      subst hz
      have hd : e1.2 = e2.2 := congrArg (fun x => x.1.2.2) hval
      have hr1_eq : Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp h1).2.1) =
          Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp h2).2.1) :=
        congrArg (fun x => x.1.1) hval
      have he1 : e1.1 = e2.1 := by
        rw [← (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp h1).2.1)).2,
            ← (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp h2).2.1)).2, hr1_eq]
      exact Subtype.ext (Prod.ext rfl (Prod.ext he1 hd))
  have hU_le : U.card ≤ 3 * k ^ 2 * (vol l) ^ (k - 1) := by
    rw [show U = (Finset.univ : Finset (Fin k × Fin k × Fin 3)).biUnion fun p =>
        ((Finset.univ : Finset (Fin k → Torus l)).filter fun z => p.1 ≠ p.2.1 ∧ z p.2.1 = edgeTip (z p.1) p.2.2).map
          ⟨fun z => (p, z), fun _ _ h => (Prod.mk.inj h).2⟩ by
      ext ⟨p, z⟩
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun h => ⟨p, z, h, rfl⟩, fun ⟨_, _, h, heq⟩ => by cases heq; exact h⟩]
    refine (Finset.card_biUnion_le).trans ?_
    have hfib : ∀ p : Fin k × Fin k × Fin 3,
        (((Finset.univ : Finset (Fin k → Torus l)).filter fun z => p.1 ≠ p.2.1 ∧ z p.2.1 = edgeTip (z p.1) p.2.2).map
          ⟨fun z => (p, z), fun _ _ h => (Prod.mk.inj h).2⟩).card ≤ (vol l) ^ (k - 1) := fun ⟨r1, r2, d⟩ => by
      rw [Finset.card_map]
      by_cases hne : r1 = r2
      · subst hne; simp
      · have hle_f : ((Finset.univ : Finset (Fin k → Torus l)).filter fun z => r1 ≠ r2 ∧ z r2 = edgeTip (z r1) d).card ≤
            Fintype.card ({r : Fin k // r ≠ r2} → Torus l) := by
          rw [← Fintype.card_coe]
          exact Fintype.card_le_of_injective (fun ⟨z, _⟩ r => z r.1) fun ⟨z1, h1⟩ ⟨z2, h2⟩ he => Subtype.ext (funext fun r => by
            dsimp only
            by_cases hr : r = r2
            · subst hr
              have hz_eq : z1 r1 = z2 r1 := congrFun he ⟨r1, hne⟩
              rw [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2, hz_eq]
            · exact congrFun he ⟨r, hr⟩)
        refine hle_f.trans_eq ?_
        have hcr : Fintype.card {r : Fin k // r ≠ r2} = k - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin]
          have : Fintype.card {r : Fin k // r = r2} = 1 := Fintype.card_unique
          omega
        rw [Fintype.card_fun, card_torus, hcr]
    calc ∑ p : Fin k × Fin k × Fin 3, _
        ≤ ∑ _p : Fin k × Fin k × Fin 3, (vol l) ^ (k - 1) := Finset.sum_le_sum fun p _ => hfib p
      _ = 3 * k ^ 2 * (vol l) ^ (k - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin, smul_eq_mul]; ring
  exact hleU.trans hU_le

theorem tendsto_duhamel_perm_trace {k : ℕ} (hk : 1 ≤ k) (τ : Equiv.Perm (Fin k))
    {β : ℕ → ℝ} {t : ℝ} (hβ : ∀ l, 0 < β l) (ht : 0 < t)
    (hlim : Tendsto (fun l : ℕ => β l / ((l : ℝ) + 3) ^ 2) atTop (nhds t)) :
    Tendsto (fun l : ℕ =>
      (∑ x : OmegaK l k, (heatOp l (omegaAct l k) (β l) (deltaVec ⟨x.1 ∘ τ, x.2.comp τ.injective⟩)).ofLp x) -
      (∑ x : OmegaK l k, freeK l k (β l) x.1 (x.1 ∘ τ)))
      atTop (nhds 0) := by
  let C1 : ℝ := (∑' m : ℤ, Real.exp (-8 * (t / 4) * (m : ℝ) ^ 2)) ^ 3
  have hC1_pos : 0 < C1 := pow_pos (by
    have hsum : Summable (fun m : ℤ => Real.exp (-8 * (t / 4) * (m : ℝ) ^ 2)) :=
      (summable_exp_neg_mul_sq (c := 8 * (t / 4)) (by positivity)).congr fun m => by ring_nf
    exact lt_of_lt_of_le (Real.exp_pos _) (hsum.le_tsum 0 fun _ _ => (Real.exp_pos _).le)) 3
  let Ctot : ℝ := 6 * (k : ℝ) ^ 2 * ((k : ℝ) * C1) ^ k
  have hbound : ∀ l : ℕ, (t / 2) * ((l : ℝ) + 3) ^ 2 ≤ β l →
      |(∑ x : OmegaK l k, (heatOp l (omegaAct l k) (β l) (deltaVec ⟨x.1 ∘ τ, x.2.comp τ.injective⟩)).ofLp x) -
       (∑ x : OmegaK l k, freeK l k (β l) x.1 (x.1 ∘ τ))| ≤
      Ctot * (β l / (vol l : ℝ)) := by
    intro l hβl
    let F : ℝ → ℝ := fun s =>
      ∑ x : OmegaK l k, (heatOp l (omegaAct l k) s
        (toE fun z : OmegaK l k => freeK l k (β l - s) z.1 (x.1 ∘ τ))).ofLp x
    let diffOp (s : ℝ) (y : Fin k → Torus l) (z : OmegaK l k) : ℝ :=
      (1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
        ((∑ r : Fin k, (freeK l k s z.1 y - freeK l k s (Function.update z.1 r (Equiv.swap e.1 (edgeTip e.1 e.2) (z.1 r))) y)) -
         (freeK l k s z.1 y - freeK l k s (Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1) y))
    have hdiff_zero : ∀ s y (z : OmegaK l k) (e : Torus l × Fin 3),
        ¬ (e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1) →
        (∑ r : Fin k, (freeK l k s z.1 y - freeK l k s (Function.update z.1 r (Equiv.swap e.1 (edgeTip e.1 e.2) (z.1 r))) y)) -
          (freeK l k s z.1 y - freeK l k s (Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1) y) = 0 := by
      intro s y z e hnot
      have hne_ab : e.1 ≠ edgeTip e.1 e.2 := by
        intro h; have := congrFun h e.2; simp only [edgeTip, ↓reduceIte] at this
        have h1 : (1 : ZMod (l + 3)) = 0 := by
          have := add_left_cancel (this.symm.trans (add_zero _).symm); exact this
        haveI : Fact (1 < l + 3) := ⟨by omega⟩
        have h2 : (1 : ZMod (l + 3)).val = (0 : ZMod (l + 3)).val := congrArg ZMod.val h1
        rw [ZMod.val_one, ZMod.val_zero] at h2; omega
      by_cases ha : e.1 ∈ Finset.univ.image z.1
      · have hb : edgeTip e.1 e.2 ∉ Finset.univ.image z.1 := fun hb => hnot ⟨ha, hb⟩
        obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp ha
        have hsw : Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1 = Function.update z.1 r0 (edgeTip e.1 e.2) := by
          funext r; simp only [Function.comp_apply]
          by_cases hr : r = r0
          · subst hr; simp [hr0]
          · rw [Function.update_of_ne hr, Equiv.swap_apply_of_ne_of_ne
              (fun h => hr (z.2 (h.trans hr0.symm)))
              (fun h => hb (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩))]
        rw [Finset.sum_eq_single r0]
        · simp [hr0, hsw]
        · intro r _ hr
          rw [Equiv.swap_apply_of_ne_of_ne
            (fun h => hr (z.2 (h.trans hr0.symm)))
            (fun h => hb (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩)),
            Function.update_eq_self, sub_self]
        · intro h; simp at h
      · by_cases hb : edgeTip e.1 e.2 ∈ Finset.univ.image z.1
        · obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp hb
          have hsw : Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1 = Function.update z.1 r0 e.1 := by
            funext r; simp only [Function.comp_apply]
            by_cases hr : r = r0
            · subst hr; simp [hr0]
            · rw [Function.update_of_ne hr, Equiv.swap_apply_of_ne_of_ne
                (fun h => ha (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩))
                (fun h => hr (z.2 (h.trans hr0.symm)))]
          rw [Finset.sum_eq_single r0]
          · simp [hr0, hsw]
          · intro r _ hr
            rw [Equiv.swap_apply_of_ne_of_ne
              (fun h => ha (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩))
              (fun h => hr (z.2 (h.trans hr0.symm))),
              Function.update_eq_self, sub_self]
          · intro h; simp at h
        · have hsw : Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1 = z.1 := by
            funext r; exact Equiv.swap_apply_of_ne_of_ne
              (fun h => ha (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩))
              (fun h => hb (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩))
          rw [hsw, sub_self, sub_zero]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [Equiv.swap_apply_of_ne_of_ne
            (fun h => ha (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩))
            (fun h => hb (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩)),
            Function.update_eq_self, sub_self]
    have hdiff_abs : ∀ (s : ℝ) (hs : 0 ≤ s) (y : Fin k → Torus l) (z : OmegaK l k) (e : Torus l × Fin 3),
        (hmem : e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1) →
        |(∑ r : Fin k, (freeK l k s z.1 y - freeK l k s (Function.update z.1 r (Equiv.swap e.1 (edgeTip e.1 e.2) (z.1 r))) y)) -
          (freeK l k s z.1 y - freeK l k s (Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1) y)| =
        let r1 := Classical.choose (Finset.mem_image.mp hmem.1)
        let r2 := Classical.choose (Finset.mem_image.mp hmem.2)
        |freeK l k s z.1 y + freeK l k s (Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1) y -
          freeK l k s (Function.update z.1 r1 (edgeTip e.1 e.2)) y -
          freeK l k s (Function.update z.1 r2 e.1) y| := by
      intro s hs y z e ⟨ha, hb⟩
      let r1 := Classical.choose (Finset.mem_image.mp ha)
      let r2 := Classical.choose (Finset.mem_image.mp hb)
      have hr1 : z.1 r1 = e.1 := (Classical.choose_spec (Finset.mem_image.mp ha)).2
      have hr2 : z.1 r2 = edgeTip e.1 e.2 := (Classical.choose_spec (Finset.mem_image.mp hb)).2
      have hne_ab : e.1 ≠ edgeTip e.1 e.2 := by
        intro h; have := congrFun h e.2; simp only [edgeTip, ↓reduceIte] at this
        have h1 : (1 : ZMod (l + 3)) = 0 := add_left_cancel (this.symm.trans (add_zero _).symm)
        haveI : Fact (1 < l + 3) := ⟨by omega⟩
        have h2 := congrArg ZMod.val h1; rw [ZMod.val_one, ZMod.val_zero] at h2; omega
      have hne12 : r1 ≠ r2 := fun h => hne_ab (hr1.symm.trans ((congrArg z.1 h).trans hr2))
      have hsum : ∑ r : Fin k, (freeK l k s z.1 y - freeK l k s (Function.update z.1 r (Equiv.swap e.1 (edgeTip e.1 e.2) (z.1 r))) y) =
          (freeK l k s z.1 y - freeK l k s (Function.update z.1 r1 (edgeTip e.1 e.2)) y) +
          (freeK l k s z.1 y - freeK l k s (Function.update z.1 r2 e.1) y) := by
        rw [← Finset.sum_subset (s₁ := {r1, r2}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne12, hr1, hr2, Equiv.swap_apply_left, Equiv.swap_apply_right]
        · intro r _ hr; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          rw [Equiv.swap_apply_of_ne_of_ne (fun h => hr.1 (z.2 (h.trans hr1.symm)))
            (fun h => hr.2 (z.2 (h.trans hr2.symm))), Function.update_eq_self, sub_self]
      rw [hsum]; congr 1; ring
    have hF_deriv : ∀ s : ℝ, HasDerivAt F
        (∑ x : OmegaK l k, ∑ z : OmegaK l k,
          (heatOp l (omegaAct l k) s (deltaVec x)).ofLp z * diffOp (β l - s) (x.1 ∘ τ) z) s := by
      intro s
      have hrew : F = fun u => ∑ x : OmegaK l k, ∑ z : OmegaK l k,
          (heatOp l (omegaAct l k) u (deltaVec x)).ofLp z * freeK l k (β l - u) z.1 (x.1 ∘ τ) := by
        funext u; refine Finset.sum_congr rfl fun x _ => ?_
        have hdecomp : toE (fun z : OmegaK l k => freeK l k (β l - u) z.1 (x.1 ∘ τ)) =
            ∑ z : OmegaK l k, freeK l k (β l - u) z.1 (x.1 ∘ τ) • deltaVec z := by
          ext w; simp [toE, deltaVec_apply]
        rw [hdecomp, map_sum]; simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hsym := heatOp_isSymmetric l (omegaAct l k) u (deltaVec x) (deltaVec z)
        rw [← inner_deltaVec_left z (heatOp l (omegaAct l k) u (deltaVec x)),
          real_inner_comm, hsym, inner_deltaVec_left x, mul_comm]
      rw [hrew]
      refine HasDerivAt.fun_sum fun x _ => ?_
      have hd_prod : ∀ z ∈ (Finset.univ : Finset (OmegaK l k)),
          HasDerivAt (fun u => (heatOp l (omegaAct l k) u (deltaVec x)).ofLp z * freeK l k (β l - u) z.1 (x.1 ∘ τ))
            ((-(torusGen l (omegaAct l k) (heatOp l (omegaAct l k) s (deltaVec x))).ofLp z) * freeK l k (β l - s) z.1 (x.1 ∘ τ) +
             (heatOp l (omegaAct l k) s (deltaVec x)).ofLp z *
               ((1 / 2 : ℝ) * ∑ r : Fin k, ∑ e : Torus l × Fin 3,
                 (freeK l k (β l - s) z.1 (x.1 ∘ τ) - freeK l k (β l - s) (Function.update z.1 r (Equiv.swap e.1 (edgeTip e.1 e.2) (z.1 r))) (x.1 ∘ τ)))) s := by
        intro z _
        have h1 := heatOp_hasDerivAt_coord l (omegaAct l k) (deltaVec x) z s
        have hsub : HasDerivAt (fun u => β l - u) (-1) s := (hasDerivAt_const s (β l)).sub (hasDerivAt_id s) |>.congr_deriv (by ring)
        have h2 := (freeK_hasDerivAt l k (β l - s) z.1 (x.1 ∘ τ)).comp s hsub
        have h2' := h2.congr_deriv (show (-((1 / 2 : ℝ) * ∑ r : Fin k, ∑ e : Torus l × Fin 3,
          (freeK l k (β l - s) z.1 (x.1 ∘ τ) - freeK l k (β l - s) (Function.update z.1 r (Equiv.swap e.1 (edgeTip e.1 e.2) (z.1 r))) (x.1 ∘ τ)))) * (-1) =
          (1 / 2 : ℝ) * ∑ r : Fin k, ∑ e : Torus l × Fin 3,
            (freeK l k (β l - s) z.1 (x.1 ∘ τ) - freeK l k (β l - s) (Function.update z.1 r (Equiv.swap e.1 (edgeTip e.1 e.2) (z.1 r))) (x.1 ∘ τ)) by ring)
        exact h1.mul h2'
      refine (HasDerivAt.fun_sum hd_prod).congr_deriv ?_
      have hsym : ∑ z : OmegaK l k,
          (torusGen l (omegaAct l k) (heatOp l (omegaAct l k) s (deltaVec x))).ofLp z * freeK l k (β l - s) z.1 (x.1 ∘ τ) =
          ∑ z : OmegaK l k,
            (heatOp l (omegaAct l k) s (deltaVec x)).ofLp z *
              (torusGen l (omegaAct l k) (toE fun w : OmegaK l k => freeK l k (β l - s) w.1 (x.1 ∘ τ))).ofLp z := by
        have h := torusGen_isSymmetric l (omegaAct l k)
          (heatOp l (omegaAct l k) s (deltaVec x))
          (toE fun w : OmegaK l k => freeK l k (β l - s) w.1 (x.1 ∘ τ))
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, toE, mul_comm] using h
      rw [Finset.sum_add_distrib, show ∑ z : OmegaK l k, -(torusGen l (omegaAct l k) (heatOp l (omegaAct l k) s (deltaVec x))).ofLp z * freeK l k (β l - s) z.1 (x.1 ∘ τ) =
          -(∑ z : OmegaK l k, (torusGen l (omegaAct l k) (heatOp l (omegaAct l k) s (deltaVec x))).ofLp z * freeK l k (β l - s) z.1 (x.1 ∘ τ)) by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring,
        hsym, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp [diffOp]; rw [torusGen_apply, show (toE fun w : OmegaK l k => freeK l k (β l - s) w.1 (x.1 ∘ τ)).ofLp =
        fun w : OmegaK l k => freeK l k (β l - s) w.1 (x.1 ∘ τ) from rfl]
      rw [Finset.sum_comm]; simp_rw [Finset.sum_sub_distrib]; ring_nf
      simp only [omegaAct, Finset.mul_sum]; ring
    have hP_sum : ∀ s (z : OmegaK l k), ∑ x : OmegaK l k, (heatOp l (omegaAct l k) s (deltaVec x)).ofLp z = 1 := fun s z => by
      have h1 : (heatOp l (omegaAct l k) s (toE fun _ => (1 : ℝ))).ofLp z = 1 := by
        have he : torusGen l (omegaAct l k) (toE fun _ => (1 : ℝ)) = (0 : ℝ) • toE fun _ => (1 : ℝ) := by
          ext w; simp [torusGen_apply, toE]
        have hh := heatOp_eigenvalue l (omegaAct l k) s 0 he
        rw [mul_zero, Real.exp_zero, one_smul] at hh
        exact congrArg (fun v => v.ofLp z) hh
      have hd : (toE fun _ : OmegaK l k => (1 : ℝ)) = ∑ x : OmegaK l k, deltaVec x := by
        ext w; simp [toE, deltaVec_apply]
      rw [hd, map_sum] at h1; simpa using h1
    have hderiv_1 : ∀ s ∈ Set.Icc (0 : ℝ) (β l / 2),
        ‖∑ x : OmegaK l k, ∑ z : OmegaK l k, (heatOp l (omegaAct l k) s (deltaVec x)).ofLp z * diffOp (β l - s) (x.1 ∘ τ) z‖ ≤
        6 * (k : ℝ) ^ 2 * C1 ^ k / (vol l : ℝ) := fun s ⟨hs0, hs1⟩ => by
      rw [Real.norm_eq_abs]
      have hβs : (t / 4) * ((l : ℝ) + 3) ^ 2 ≤ β l - s := by linarith
      have hdiff_pt : ∀ (y : Fin k → Torus l) (z : OmegaK l k),
          |diffOp (β l - s) y z| ≤ 2 * (C1 / (vol l : ℝ)) ^ k *
            ((Finset.univ : Finset (Torus l × Fin 3)).filter fun e =>
              e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1).card := by
        intro y z; dsimp [diffOp]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by norm_num)).trans ?_
        have hsum_le : ∑ e : Torus l × Fin 3,
            |(∑ r : Fin k, (freeK l k (β l - s) z.1 y - freeK l k (β l - s) (Function.update z.1 r (Equiv.swap e.1 (edgeTip e.1 e.2) (z.1 r))) y)) -
              (freeK l k (β l - s) z.1 y - freeK l k (β l - s) (Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1) y)| ≤
            ∑ e ∈ (Finset.univ : Finset (Torus l × Fin 3)).filter (fun e =>
              e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1), 4 * (C1 / (vol l : ℝ)) ^ k := by
          let P : Torus l × Fin 3 → Prop := fun e => e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
          have h0 : ∑ e ∈ Finset.univ.filter (fun e => ¬ P e),
              |(∑ r : Fin k, (freeK l k (β l - s) z.1 y - freeK l k (β l - s) (Function.update z.1 r (Equiv.swap e.1 (edgeTip e.1 e.2) (z.1 r))) y)) -
                (freeK l k (β l - s) z.1 y - freeK l k (β l - s) (Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1) y)| = 0 :=
            Finset.sum_eq_zero fun e he => by rw [hdiff_zero (β l - s) y z e (Finset.mem_filter.mp he).2, abs_zero]
          rw [h0, add_zero]
          refine Finset.sum_le_sum fun e he => ?_
          rw [hdiff_abs (β l - s) (by linarith) y z e (Finset.mem_filter.mp he).2]
          have hbd := fun w => freeK_le_of_ge l k (by linarith : 0 < t / 4) hβs w y
          have hnn := fun w => freeK_nonneg l k (by linarith : 0 ≤ β l - s) w y
          let r1 := Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp he).2.1)
          let r2 := Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp he).2.2)
          change |freeK l k (β l - s) z.1 y + freeK l k (β l - s) (Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1) y -
            freeK l k (β l - s) (Function.update z.1 r1 (edgeTip e.1 e.2)) y -
            freeK l k (β l - s) (Function.update z.1 r2 e.1) y| ≤ _
          rw [abs_le]; constructor <;> linarith [hbd z.1, hbd (Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1),
            hbd (Function.update z.1 r1 (edgeTip e.1 e.2)), hbd (Function.update z.1 r2 e.1),
            hnn z.1, hnn (Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1),
            hnn (Function.update z.1 r1 (edgeTip e.1 e.2)), hnn (Function.update z.1 r2 e.1)]
        calc (1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
              |(∑ r : Fin k, (freeK l k (β l - s) z.1 y - freeK l k (β l - s) (Function.update z.1 r (Equiv.swap e.1 (edgeTip e.1 e.2) (z.1 r))) y)) -
                (freeK l k (β l - s) z.1 y - freeK l k (β l - s) (Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1) y)|
            ≤ (1 / 2 : ℝ) * ∑ _e ∈ (Finset.univ : Finset (Torus l × Fin 3)).filter (fun e =>
                e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1), 4 * (C1 / (vol l : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_left hsum_le (by norm_num)
          _ = 2 * (C1 / (vol l : ℝ)) ^ k * _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      calc |∑ x : OmegaK l k, ∑ z : OmegaK l k, (heatOp l (omegaAct l k) s (deltaVec x)).ofLp z * diffOp (β l - s) (x.1 ∘ τ) z|
          ≤ ∑ x : OmegaK l k, ∑ z : OmegaK l k, (heatOp l (omegaAct l k) s (deltaVec x)).ofLp z * |diffOp (β l - s) (x.1 ∘ τ) z| :=
            (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun x _ =>
              (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun z _ => by
                rw [abs_mul, abs_of_nonneg (heatOp_nonneg l (omegaAct l k) hs0 (fun w => by simp [deltaVec_apply]; split_ifs <;> norm_num) z)]))
        _ ≤ ∑ x : OmegaK l k, ∑ z : OmegaK l k, (heatOp l (omegaAct l k) s (deltaVec x)).ofLp z *
              (2 * (C1 / (vol l : ℝ)) ^ k *
                ((Finset.univ : Finset (Torus l × Fin 3)).filter fun e =>
                  e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1).card) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (hdiff_pt _ z)
                (heatOp_nonneg l (omegaAct l k) hs0 (fun w => by simp [deltaVec_apply]; split_ifs <;> norm_num) z)
        _ = 2 * (C1 / (vol l : ℝ)) ^ k *
              ∑ z : OmegaK l k, (∑ x : OmegaK l k, (heatOp l (omegaAct l k) s (deltaVec x)).ofLp z) *
                ((Finset.univ : Finset (Torus l × Fin 3)).filter fun e =>
                  e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1).card := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        _ = 2 * (C1 / (vol l : ℝ)) ^ k *
              (((Finset.univ : Finset (OmegaK l k × (Torus l × Fin 3))).filter fun ⟨z, e⟩ =>
                e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1).card : ℝ) := by
            simp_rw [hP_sum s, one_mul]; congr 1
            have hcard_eq : (∑ z : OmegaK l k, ((Finset.univ : Finset (Torus l × Fin 3)).filter fun (e : Torus l × Fin 3) =>
                e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1).card) =
              ((Finset.univ : Finset (OmegaK l k × (Torus l × Fin 3))).filter fun ⟨z, e⟩ =>
                e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1).card := by
              rw [Finset.card_filter, Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun z _ => Finset.card_filter _ _
            exact_mod_cast hcard_eq
        _ ≤ 2 * (C1 / (vol l : ℝ)) ^ k * (3 * (k : ℝ) ^ 2 * (vol l : ℝ) ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast card_adj_omega_edges_le l k hk) (by positivity)
        _ = 6 * (k : ℝ) ^ 2 * C1 ^ k / (vol l : ℝ) := by
            have hV : (vol l : ℝ) ^ k = (vol l : ℝ) ^ (k - 1) * (vol l : ℝ) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            rw [div_pow, hV]; field_simp [(vol_cast_pos l).ne']; ring
    have hderiv_2 : ∀ s ∈ Set.Icc (β l / 2) (β l),
        ‖∑ x : OmegaK l k, ∑ z : OmegaK l k, (heatOp l (omegaAct l k) s (deltaVec x)).ofLp z * diffOp (β l - s) (x.1 ∘ τ) z‖ ≤
        6 * (k : ℝ) ^ 2 * ((k : ℝ) * C1) ^ k / (vol l : ℝ) := fun s ⟨hs0, hs1⟩ => by
      rw [Real.norm_eq_abs]
      have hs_ge : (t / 4) * ((l : ℝ) + 3) ^ 2 ≤ s := by linarith
      have hP_bd : ∀ (x z : OmegaK l k), (heatOp l (omegaAct l k) s (deltaVec x)).ofLp z ≤ ((k : ℝ) * C1 / (vol l : ℝ)) ^ k :=
        fun x z => heatOp_omega_le_pow l k (by linarith : 0 < t / 4) hs_ge z x
      have hP_nn : ∀ (x z : OmegaK l k), 0 ≤ (heatOp l (omegaAct l k) s (deltaVec x)).ofLp z := fun x z =>
        heatOp_nonneg l (omegaAct l k) (by linarith) (fun w => by rw [deltaVec_apply]; split_ifs <;> norm_num) z
      have hsum_x : ∀ w : Fin k → Torus l, ∑ x : OmegaK l k, freeK l k (β l - s) w (x.1 ∘ τ) ≤ 1 := fun w => by
        have hinj : Function.Injective (fun x : OmegaK l k => x.1 ∘ τ) := fun x₁ x₂ h =>
          Subtype.ext (funext fun r => by simpa using congrFun h (τ.symm r))
        calc ∑ x : OmegaK l k, freeK l k (β l - s) w (x.1 ∘ τ)
            = ∑ y ∈ Finset.univ.image (fun x : OmegaK l k => x.1 ∘ τ), freeK l k (β l - s) w y :=
              (Finset.sum_image (f := fun y => freeK l k (β l - s) w y) fun _ _ _ _ h => hinj h).symm
          _ ≤ ∑ y : Fin k → Torus l, freeK l k (β l - s) w y :=
              Finset.sum_le_univ_sum_of_nonneg fun y => freeK_nonneg l k (by linarith) w y
          _ = 1 := freeK_sum_eq_one l k (β l - s) w
      have hstep_abs : |∑ x : OmegaK l k, ∑ z : OmegaK l k, (heatOp l (omegaAct l k) s (deltaVec x)).ofLp z * diffOp (β l - s) (x.1 ∘ τ) z| ≤
          ∑ z : OmegaK l k, ∑ x : OmegaK l k, ((k : ℝ) * C1 / (vol l : ℝ)) ^ k * |diffOp (β l - s) (x.1 ∘ τ) z| := by
        have h1 : |∑ x : OmegaK l k, ∑ z : OmegaK l k, (heatOp l (omegaAct l k) s (deltaVec x)).ofLp z * diffOp (β l - s) (x.1 ∘ τ) z| ≤
            ∑ x : OmegaK l k, ∑ z : OmegaK l k, (heatOp l (omegaAct l k) s (deltaVec x)).ofLp z * |diffOp (β l - s) (x.1 ∘ τ) z| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => by
              rw [abs_mul, abs_of_nonneg (hP_nn x z)]))
        refine h1.trans ?_; rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (hP_bd x z) (abs_nonneg _)
      calc |∑ x : OmegaK l k, ∑ z : OmegaK l k, (heatOp l (omegaAct l k) s (deltaVec x)).ofLp z * diffOp (β l - s) (x.1 ∘ τ) z|
          ≤ ∑ z : OmegaK l k, ∑ x : OmegaK l k, ((k : ℝ) * C1 / (vol l : ℝ)) ^ k * |diffOp (β l - s) (x.1 ∘ τ) z| := hstep_abs
        _ ≤ ((k : ℝ) * C1 / (vol l : ℝ)) ^ k * ∑ z : OmegaK l k, (1 / 2 : ℝ) *
              ∑ e ∈ (Finset.univ : Finset (Torus l × Fin 3)).filter (fun e =>
                e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1), (4 : ℝ) := by
            have hpull : ∑ z : OmegaK l k, ∑ x : OmegaK l k, ((k : ℝ) * C1 / (vol l : ℝ)) ^ k * |diffOp (β l - s) (x.1 ∘ τ) z| =
                ((k : ℝ) * C1 / (vol l : ℝ)) ^ k * ∑ z : OmegaK l k, ∑ x : OmegaK l k, |diffOp (β l - s) (x.1 ∘ τ) z| := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
            rw [hpull]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
            calc ∑ x : OmegaK l k, |diffOp (β l - s) (x.1 ∘ τ) z|
                ≤ (1 / 2 : ℝ) * ∑ e : Torus l × Fin 3, ∑ x : OmegaK l k,
                    |(∑ r : Fin k, (freeK l k (β l - s) z.1 (x.1 ∘ τ) - freeK l k (β l - s) (Function.update z.1 r (Equiv.swap e.1 (edgeTip e.1 e.2) (z.1 r))) (x.1 ∘ τ))) -
                     (freeK l k (β l - s) z.1 (x.1 ∘ τ) - freeK l k (β l - s) (Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1) (x.1 ∘ τ))| := by
                  rw [Finset.sum_comm, Finset.mul_sum]
                  exact Finset.sum_le_sum fun x _ => by
                    dsimp [diffOp]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
                    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by norm_num)
              _ ≤ (1 / 2 : ℝ) * ∑ e ∈ (Finset.univ : Finset (Torus l × Fin 3)).filter (fun e =>
                    e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1), (4 : ℝ) := by
                  let P : Torus l × Fin 3 → Prop := fun e => e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1
                  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
                  have h0 : ∑ e ∈ Finset.univ.filter (fun e => ¬ P e),
                      ∑ x : OmegaK l k, |(∑ r : Fin k, (freeK l k (β l - s) z.1 (x.1 ∘ τ) - freeK l k (β l - s) (Function.update z.1 r (Equiv.swap e.1 (edgeTip e.1 e.2) (z.1 r))) (x.1 ∘ τ))) -
                        (freeK l k (β l - s) z.1 (x.1 ∘ τ) - freeK l k (β l - s) (Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1) (x.1 ∘ τ))| = 0 :=
                    Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun x _ => by
                      rw [hdiff_zero (β l - s) (x.1 ∘ τ) z e (Finset.mem_filter.mp he).2, abs_zero]
                  rw [h0, add_zero]
                  refine Finset.sum_le_sum fun e he => ?_
                  let r1 := Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp he).2.1)
                  let r2 := Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp he).2.2)
                  let a1 : OmegaK l k → ℝ := fun x => freeK l k (β l - s) z.1 (x.1 ∘ τ)
                  let a2 : OmegaK l k → ℝ := fun x => freeK l k (β l - s) (Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1) (x.1 ∘ τ)
                  let a3 : OmegaK l k → ℝ := fun x => freeK l k (β l - s) (Function.update z.1 r1 (edgeTip e.1 e.2)) (x.1 ∘ τ)
                  let a4 : OmegaK l k → ℝ := fun x => freeK l k (β l - s) (Function.update z.1 r2 e.1) (x.1 ∘ τ)
                  have hnn1 : ∀ x, 0 ≤ a1 x := fun x => freeK_nonneg l k (by linarith) _ _
                  have hnn2 : ∀ x, 0 ≤ a2 x := fun x => freeK_nonneg l k (by linarith) _ _
                  have hnn3 : ∀ x, 0 ≤ a3 x := fun x => freeK_nonneg l k (by linarith) _ _
                  have hnn4 : ∀ x, 0 ≤ a4 x := fun x => freeK_nonneg l k (by linarith) _ _
                  have hstep1 : ∑ x : OmegaK l k, |(∑ r : Fin k, (freeK l k (β l - s) z.1 (x.1 ∘ τ) - freeK l k (β l - s) (Function.update z.1 r (Equiv.swap e.1 (edgeTip e.1 e.2) (z.1 r))) (x.1 ∘ τ))) -
                        (freeK l k (β l - s) z.1 (x.1 ∘ τ) - freeK l k (β l - s) (Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1) (x.1 ∘ τ))| =
                      ∑ x : OmegaK l k, |a1 x + a2 x - a3 x - a4 x| :=
                    Finset.sum_congr rfl fun x _ => hdiff_abs (β l - s) (by linarith) (x.1 ∘ τ) z e (Finset.mem_filter.mp he).2
                  rw [hstep1]
                  have hstep2 : ∑ x : OmegaK l k, |a1 x + a2 x - a3 x - a4 x| ≤
                      ∑ x : OmegaK l k, (a1 x + a2 x + a3 x + a4 x) :=
                    Finset.sum_le_sum fun x _ => by
                      rw [abs_le]; exact ⟨by linarith [hnn1 x, hnn2 x, hnn3 x, hnn4 x],
                        by linarith [hnn1 x, hnn2 x, hnn3 x, hnn4 x]⟩
                  refine hstep2.trans ?_
                  simp_rw [Finset.sum_add_distrib]
                  have hs1 := hsum_x z.1
                  have hs2 := hsum_x (Equiv.swap e.1 (edgeTip e.1 e.2) ∘ z.1)
                  have hs3 := hsum_x (Function.update z.1 r1 (edgeTip e.1 e.2))
                  have hs4 := hsum_x (Function.update z.1 r2 e.1)
                  linarith
        _ = 2 * ((k : ℝ) * C1 / (vol l : ℝ)) ^ k *
              (((Finset.univ : Finset (OmegaK l k × (Torus l × Fin 3))).filter fun ⟨z, e⟩ =>
                e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1).card : ℝ) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul]
            have hsc : ∀ z : OmegaK l k, (1 / 2 : ℝ) *
                ((((Finset.univ : Finset (Torus l × Fin 3)).filter fun (e : Torus l × Fin 3) =>
                  e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1).card : ℝ) * 4) =
                2 * (((Finset.univ : Finset (Torus l × Fin 3)).filter fun (e : Torus l × Fin 3) =>
                  e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1).card : ℝ) := fun _ => by ring
            simp_rw [hsc, ← Finset.mul_sum]
            have hcard_eq : (∑ z : OmegaK l k, ((Finset.univ : Finset (Torus l × Fin 3)).filter fun (e : Torus l × Fin 3) =>
                e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1).card) =
              ((Finset.univ : Finset (OmegaK l k × (Torus l × Fin 3))).filter fun ⟨z, e⟩ =>
                e.1 ∈ Finset.univ.image z.1 ∧ edgeTip e.1 e.2 ∈ Finset.univ.image z.1).card := by
              rw [Finset.card_filter, Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun z _ => Finset.card_filter _ _
            rw [← mul_assoc, mul_comm (((k : ℝ) * C1 / (vol l : ℝ)) ^ k) 2]
            congr 1; exact_mod_cast hcard_eq
        _ ≤ 2 * ((k : ℝ) * C1 / (vol l : ℝ)) ^ k * (3 * (k : ℝ) ^ 2 * (vol l : ℝ) ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast card_adj_omega_edges_le l k hk) (by positivity)
        _ = 6 * (k : ℝ) ^ 2 * ((k : ℝ) * C1) ^ k / (vol l : ℝ) := by
            have hV : (vol l : ℝ) ^ k = (vol l : ℝ) ^ (k - 1) * (vol l : ℝ) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            rw [div_pow, hV]; field_simp [(vol_cast_pos l).ne']; ring
    have hF0 : F 0 = ∑ x : OmegaK l k, freeK l k (β l) x.1 (x.1 ∘ τ) := by
      dsimp [F]; refine Finset.sum_congr rfl fun x _ => by rw [heatOp_zero, sub_zero]; rfl
    have hFβ : F (β l) = ∑ x : OmegaK l k, (heatOp l (omegaAct l k) (β l) (deltaVec ⟨x.1 ∘ τ, x.2.comp τ.injective⟩)).ofLp x := by
      dsimp [F]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [sub_self]
      have harg : (toE fun z : OmegaK l k => freeK l k 0 z.1 (x.1 ∘ τ)) = deltaVec ⟨x.1 ∘ τ, x.2.comp τ.injective⟩ := by
        ext z; dsimp only [toE, WithLp.ofLp_toLp]; rw [freeK_zero]
        have hd := deltaVec_apply (⟨x.1 ∘ τ, x.2.comp τ.injective⟩ : OmegaK l k) z
        refine Eq.trans ?_ hd.symm
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd (Subtype.ext h1) h2
        · exact absurd (congrArg Subtype.val h3) h1
        · rfl
      rw [harg]
    have hmvt1 : |F (β l / 2) - F 0| ≤ (6 * (k : ℝ) ^ 2 * C1 ^ k / (vol l : ℝ)) * (β l / 2) := by
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (s := Set.Icc 0 (β l / 2))
        (fun s _ => (hF_deriv s).hasDerivWithinAt) hderiv_1 (convex_Icc _ _)
        ⟨le_rfl, by linarith [hβ l]⟩ ⟨by linarith [hβ l], le_rfl⟩
      simpa [Real.norm_eq_abs, abs_of_pos (hβ l)] using this
    have hmvt2 : |F (β l) - F (β l / 2)| ≤ (6 * (k : ℝ) ^ 2 * ((k : ℝ) * C1) ^ k / (vol l : ℝ)) * (β l / 2) := by
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (s := Set.Icc (β l / 2) (β l))
        (fun s _ => (hF_deriv s).hasDerivWithinAt) hderiv_2 (convex_Icc _ _)
        ⟨le_rfl, by linarith [hβ l]⟩ ⟨by linarith [hβ l], le_rfl⟩
      simpa [Real.norm_eq_abs, show β l - β l / 2 = β l / 2 by ring, abs_of_pos (hβ l)] using this
    have hpow_le : C1 ^ k ≤ ((k : ℝ) * C1) ^ k :=
      pow_le_pow_left₀ hC1_pos.le (le_mul_of_one_le_left hC1_pos.le (by exact_mod_cast hk)) k
    rw [← hFβ, ← hF0]
    have htri := abs_sub_le (F (β l)) (F (β l / 2)) (F 0)
    have h1 : (6 * (k : ℝ) ^ 2 * C1 ^ k / (vol l : ℝ)) * (β l / 2) ≤
        (6 * (k : ℝ) ^ 2 * ((k : ℝ) * C1) ^ k / (vol l : ℝ)) * (β l / 2) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith) (vol_cast_pos l).le) (by linarith [hβ l])
    have hsum_eq' : (6 * (k : ℝ) ^ 2 * ((k : ℝ) * C1) ^ k / (vol l : ℝ)) * (β l / 2) +
        (6 * (k : ℝ) ^ 2 * ((k : ℝ) * C1) ^ k / (vol l : ℝ)) * (β l / 2) =
        6 * (k : ℝ) ^ 2 * ((k : ℝ) * C1) ^ k * (β l / (vol l : ℝ)) := by ring
    dsimp [Ctot]; linarith [hsum_eq']
  have hRHS_lim : Tendsto (fun l : ℕ => Ctot * (β l / (vol l : ℝ))) atTop (nhds 0) := by
    have heq : ∀ l : ℕ, Ctot * (β l / (vol l : ℝ)) = Ctot * (β l / ((l : ℝ) + 3) ^ 2) * (1 / ((l : ℝ) + 3)) := fun l => by
      have hv : (vol l : ℝ) = ((l : ℝ) + 3) ^ 3 := by unfold vol; push_cast; rfl
      rw [hv]; field_simp [show (l : ℝ) + 3 ≠ 0 by positivity]
    simp_rw [heq]
    have hinv : Tendsto (fun l : ℕ => 1 / ((l : ℝ) + 3)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds.mul hlim).mul hinv
  have hev : ∀ᶠ l : ℕ in atTop, (t / 2) * ((l : ℝ) + 3) ^ 2 ≤ β l :=
    (hlim.eventually (lt_mem_nhds (by linarith : t / 2 < t))).mono fun l hl =>
      ((lt_div_iff₀ (by positivity : (0 : ℝ) < ((l : ℝ) + 3) ^ 2)).mp hl).le
  exact squeeze_zero_norm' (hev.mono fun l hl => by rw [Real.norm_eq_abs]; exact hbound l hl) hRHS_lim

/-- Exact identity relating `bg` and `heatOp` on `OmegaK`. -/
lemma bg_card_emb_eq_omega_trace {l k : ℕ} (s : ℝ) (τ : Equiv.Perm (Fin k)) :
    let bg := fun (f : Equiv.Perm (Torus l) → ℝ) =>
      Real.exp (-3 * ((vol l : ℝ)) * s / 2) *
        ∑' n : ℕ, (s / 2) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → Torus l × Fin 3, f (netEdge e)
    bg (fun σ => ∑ x : OmegaK l k, if ∀ r : Fin k, σ (x.1 r) = x.1 (τ r) then (1 : ℝ) else 0) =
    ∑ x : OmegaK l k, (heatOp l (omegaAct l k) s (deltaVec ⟨x.1 ∘ τ, x.2.comp τ.injective⟩)).ofLp x := by
  intro bg
  simp_rw [heatOp_eq_tsum_net]
  have hsum_comm : ∑ x : OmegaK l k, ∑' n : ℕ,
      (s / 2) ^ n / (n.factorial : ℝ) *
        ∑ e : Fin n → Torus l × Fin 3, (deltaVec ⟨x.1 ∘ τ, x.2.comp τ.injective⟩).ofLp ((omegaAct l k).act (netEdge e) x) =
      ∑' n : ℕ, (s / 2) ^ n / (n.factorial : ℝ) *
        ∑ e : Fin n → Torus l × Fin 3,
          ∑ x : OmegaK l k, if ∀ r : Fin k, netEdge e (x.1 r) = x.1 (τ r) then (1 : ℝ) else 0 := by
    rw [← Summable.tsum_finsetSum (fun x _ => heatOp_summable_net l (omegaAct l k) s _ x)]
    refine tsum_congr fun n => ?_
    rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ => ?_
    have h := deltaVec_apply (⟨x.1 ∘ τ, x.2.comp τ.injective⟩ : OmegaK l k) ((omegaAct l k).act (netEdge e) x)
    refine h.trans ?_
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (fun r => congrFun (congrArg Subtype.val h1) r) h2
    · exact absurd (Subtype.ext (funext h3)) h1
    · rfl
  rw [← Finset.mul_sum, hsum_comm]; rfl

lemma tendsto_freeK_trace {k : ℕ} (τ : Equiv.Perm (Fin k))
    {β : ℕ → ℝ} {t : ℝ} (hβ : ∀ l, 0 < β l) (ht : 0 < t)
    (hlim : Tendsto (fun l : ℕ => β l / ((l : ℝ) + 3) ^ 2) atTop (nhds t)) :
    Tendsto (fun l : ℕ =>
      (∑ x : Fin k → Torus l, freeK l k (β l) x (x ∘ τ)) -
      (∑ x : OmegaK l k, freeK l k (β l) x.1 (x.1 ∘ τ))) atTop (nhds 0) := by
  let C1 : ℝ := (∑' m : ℤ, Real.exp (-8 * (t / 2) * (m : ℝ) ^ 2)) ^ 3
  have hev : ∀ᶠ l : ℕ in atTop, (t / 2) * ((l : ℝ) + 3) ^ 2 ≤ β l :=
    (hlim.eventually (lt_mem_nhds (by linarith : t / 2 < t))).mono fun l hl =>
      ((lt_div_iff₀ (by positivity : (0 : ℝ) < ((l : ℝ) + 3) ^ 2)).mp hl).le
  refine squeeze_zero_norm' (a := fun l => (k : ℝ) ^ 2 * C1 ^ k / (vol l : ℝ)) (hev.mono fun l hβl => ?_) ?_
  · rw [Real.norm_eq_abs]
    have hsplit : ∑ x : Fin k → Torus l, freeK l k (β l) x (x ∘ τ) =
        (∑ x : OmegaK l k, freeK l k (β l) x.1 (x.1 ∘ τ)) +
        ∑ x ∈ Finset.univ.filter (fun x : Fin k → Torus l => ¬ Function.Injective x), freeK l k (β l) x (x ∘ τ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin k → Torus l => Function.Injective x)]
      congr 1; exact Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩) (fun _ _ => rfl)
    rw [hsplit, add_sub_cancel_left, abs_of_nonneg (Finset.sum_nonneg fun x _ => freeK_nonneg l k (hβ l).le _ _)]
    have hcard_col : (Finset.univ.filter fun x : Fin k → Torus l => ¬ Function.Injective x).card ≤
        k ^ 2 * (vol l) ^ (k - 1) := by
      by_cases hk0 : k = 0
      · subst hk0
        have hinj0 : ∀ f : Fin 0 → Torus l, Function.Injective f := fun _ a => a.elim0
        have hempty : (Finset.univ.filter fun x : Fin 0 → Torus l => ¬ Function.Injective x) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun x _ => not_not.mpr (hinj0 x)
        rw [hempty]; simp
      · calc _ ≤ ((Finset.univ : Finset (Fin k × Fin k)).biUnion fun p =>
                (Finset.univ : Finset (Fin k → Torus l)).filter fun x => p.1 ≠ p.2 ∧ x p.1 = x p.2).card :=
              Finset.card_le_card fun x hx => by
                have hni := (Finset.mem_filter.mp hx).2; rw [Function.Injective] at hni; push Not at hni
                obtain ⟨a, b, hab, hne⟩ := hni
                exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hab⟩⟩
          _ ≤ ∑ p : Fin k × Fin k, ((Finset.univ : Finset (Fin k → Torus l)).filter fun x => p.1 ≠ p.2 ∧ x p.1 = x p.2).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _p : Fin k × Fin k, (vol l) ^ (k - 1) := Finset.sum_le_sum fun ⟨r1, r2⟩ _ => by
              by_cases hne : r1 = r2
              · subst hne; simp
              · rw [← Fintype.card_coe]
                refine (Fintype.card_le_of_injective (fun ⟨x, _⟩ (r : {r : Fin k // r ≠ r2}) => x r.1)
                  fun ⟨x1, h1⟩ ⟨x2, h2⟩ he => Subtype.ext (funext fun r => by
                    have hx_eq : x1 r1 = x2 r1 := congrFun he ⟨r1, hne⟩
                    by_cases hr : r = r2
                    · subst hr
                      have h1e : x1 r1 = x1 r := (Finset.mem_filter.mp h1).2.2
                      have h2e : x2 r1 = x2 r := (Finset.mem_filter.mp h2).2.2
                      change x1 r = x2 r
                      rw [← h1e, ← h2e, hx_eq]
                    · exact congrFun he ⟨r, hr⟩)).trans_eq ?_
                have hcr : Fintype.card {r : Fin k // r ≠ r2} = k - 1 := by
                  simpa using Fintype.card_subtype_compl (fun r : Fin k => r = r2)
                rw [Fintype.card_fun, card_torus, hcr]
          _ = k ^ 2 * (vol l) ^ (k - 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]; ring
    by_cases hk0 : k = 0
    · subst hk0
      have hinj0 : ∀ f : Fin 0 → Torus l, Function.Injective f := fun _ a => a.elim0
      have hempty : (Finset.univ.filter fun x : Fin 0 → Torus l => ¬ Function.Injective x) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun x _ => not_not.mpr (hinj0 x)
      rw [hempty]; simp
    · calc _ ≤ ∑ _x ∈ Finset.univ.filter (fun x : Fin k → Torus l => ¬ Function.Injective x), (C1 / (vol l : ℝ)) ^ k :=
              Finset.sum_le_sum fun x _ => freeK_le_of_ge l k (by linarith : 0 < t / 2) hβl x (x ∘ τ)
        _ ≤ ((k : ℝ) ^ 2 * (vol l : ℝ) ^ (k - 1)) * (C1 / (vol l : ℝ)) ^ k := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_col) (by positivity)
        _ = (k : ℝ) ^ 2 * C1 ^ k / (vol l : ℝ) := by
              have hV : (vol l : ℝ) ^ k = (vol l : ℝ) ^ (k - 1) * (vol l : ℝ) := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
              rw [div_pow, hV]; field_simp [(vol_cast_pos l).ne']
  · exact tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_mono (fun l => by
        have hl : (0 : ℝ) ≤ (l : ℝ) := by positivity
        have : (l : ℝ) ≤ ((l : ℝ) + 3) ^ 3 := by nlinarith [sq_nonneg (l : ℝ)]
        unfold vol; push_cast; linarith) tendsto_natCast_atTop_atTop)

private lemma p1_cycle_sum_eq (l : ℕ) (s : ℝ) :
    ∀ m : ℕ, ∑ f : Fin (m + 1) → Torus l, ∏ p : Fin (m + 1), p1 l s (f p) (f ⟨(p.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) =
      ∑ x : Torus l, p1 l (((m + 1 : ℕ) : ℝ) * s) x x := by
  have hchain : ∀ (r : ℕ) (x y : Torus l),
      ∑ g : Fin r → Torus l,
        (match r with
         | 0 => p1 l s x y
         | r' + 1 => p1 l s x (g 0) * (∏ j : Fin r', p1 l s (g j.castSucc) (g j.succ)) * p1 l s (g (Fin.last r')) y) =
      p1 l (((r + 1 : ℕ) : ℝ) * s) x y := by
    intro r; induction r with
    | zero => intro x y; simp
    | succ r ih =>
      intro x y
      let e : (Torus l × (Fin r → Torus l)) ≃ (Fin (r + 1) → Torus l) :=
        { toFun := fun ⟨z, g'⟩ => Fin.cons z g'
          invFun := fun g => (g 0, fun j => g j.succ)
          left_inv := fun ⟨_, _⟩ => by ext <;> simp
          right_inv := fun g => Fin.cons_self_tail g }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hrew : ∀ z : Torus l, ∑ g' : Fin r → Torus l,
          p1 l s x (e (z, g') 0) * (∏ j : Fin r, p1 l s (e (z, g') j.castSucc) (e (z, g') j.succ)) * p1 l s (e (z, g') (Fin.last r)) y =
          p1 l s x z * p1 l (((r + 1 : ℕ) : ℝ) * s) z y := fun z => by
        cases r with
        | zero =>
          simp only [Nat.zero_add, Nat.cast_one, one_mul, Fintype.sum_unique]
          rw [Fin.prod_univ_zero, mul_one]
          have h0 : e (z, default) 0 = z := rfl
          have hl : e (z, default) (Fin.last 0) = z := rfl
          exact congrArg₂ (fun a b => p1 l s x a * p1 l s b y) h0 hl
        | succ r' =>
          have hrew1 : ∀ g' : Fin (r' + 1) → Torus l,
            p1 l s x (Fin.cons (α := fun _ => Torus l) z g' 0) *
              (∏ j : Fin (r' + 1), p1 l s (Fin.cons (α := fun _ => Torus l) z g' j.castSucc) (Fin.cons (α := fun _ => Torus l) z g' j.succ)) *
              p1 l s (Fin.cons (α := fun _ => Torus l) z g' (Fin.last (r' + 1))) y =
            p1 l s x z * (p1 l s z (g' 0) * (∏ j : Fin r', p1 l s (g' j.castSucc) (g' j.succ)) * p1 l s (g' (Fin.last r')) y) :=
            fun g' => by
              rw [Fin.prod_univ_succ]
              have h0 : Fin.cons (α := fun _ => Torus l) z g' 0 = z := rfl
              have hs0 : Fin.cons (α := fun _ => Torus l) z g' (0 : Fin (r' + 1)).succ = g' 0 :=
                Fin.cons_succ (α := fun _ => Torus l) z g' 0
              have hl : Fin.cons (α := fun _ => Torus l) z g' (Fin.last (r' + 1)) = g' (Fin.last r') := by
                rw [← Fin.succ_last]; exact Fin.cons_succ (α := fun _ => Torus l) z g' (Fin.last r')
              have hcs : ∀ j : Fin r', Fin.cons (α := fun _ => Torus l) z g' j.succ.castSucc = g' j.castSucc :=
                fun j => by rw [← Fin.succ_castSucc]; exact Fin.cons_succ (α := fun _ => Torus l) z g' j.castSucc
              have hss : ∀ j : Fin r', Fin.cons (α := fun _ => Torus l) z g' j.succ.succ = g' j.succ :=
                fun j => Fin.cons_succ (α := fun _ => Torus l) z g' j.succ
              rw [h0, hl, Fin.castSucc_zero, h0, hs0]
              simp_rw [hcs, hss]; ring
          change ∑ g' : Fin (r' + 1) → Torus l,
              p1 l s x (Fin.cons (α := fun _ => Torus l) z g' 0) *
                (∏ j : Fin (r' + 1), p1 l s (Fin.cons (α := fun _ => Torus l) z g' j.castSucc) (Fin.cons (α := fun _ => Torus l) z g' j.succ)) *
                p1 l s (Fin.cons (α := fun _ => Torus l) z g' (Fin.last (r' + 1))) y = _
          simp_rw [hrew1, ← Finset.mul_sum, ih z y]
      simp_rw [hrew]; rw [p1_comp]; congr 1; push_cast; ring
  intro m
  let e : (Torus l × (Fin m → Torus l)) ≃ (Fin (m + 1) → Torus l) :=
    { toFun := fun ⟨x, g⟩ => Fin.cons (α := fun _ => Torus l) x g
      invFun := fun f => (f 0, fun j => f j.succ)
      left_inv := fun ⟨_, _⟩ => by ext <;> simp
      right_inv := fun f => funext fun i => by cases i using Fin.cases <;> simp }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hchain m x x]
  refine Finset.sum_congr rfl fun g _ => ?_
  cases m with
  | zero => dsimp only; rw [Fin.prod_univ_one]; simp [e]
  | succ m' =>
    change ∏ p : Fin (m' + 2), p1 l s (Fin.cons (α := fun _ => Torus l) x g p)
      (Fin.cons (α := fun _ => Torus l) x g ⟨(p.1 + 1) % (m' + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩) = _
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    have h0 : Fin.cons (α := fun _ => Torus l) x g 0 = x := rfl
    have h1 : (⟨(0 + 1) % (m' + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (m' + 2)) = (0 : Fin (m' + 1)).succ :=
      Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < m' + 2)])
    have hlast : (⟨((Fin.last m').succ.1 + 1) % (m' + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (m' + 2)) = 0 :=
      Fin.ext (by simp)
    rw [Fin.val_zero, h0, h1, Fin.cons_succ, hlast, h0, Fin.cons_succ]
    have hmid : ∏ j : Fin m', p1 l s (Fin.cons (α := fun _ => Torus l) x g j.castSucc.succ)
        (Fin.cons (α := fun _ => Torus l) x g ⟨(j.castSucc.succ.1 + 1) % (m' + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩) =
        ∏ j : Fin m', p1 l s (g j.castSucc) (g j.succ) :=
      Finset.prod_congr rfl fun j _ => by
        rw [Fin.cons_succ, show (⟨(j.castSucc.succ.1 + 1) % (m' + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (m' + 2)) = j.succ.succ from
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : j.1 + 2 < m' + 2)]), Fin.cons_succ]
    rw [hmid]; ring

/-- `(Ci3)` for factorial moments of cycle counts! -/
theorem tendsto_bg_descFactorial {K : ℕ} (a : Fin K → ℕ)
    {β : ℕ → ℝ} {t : ℝ} (hβ : ∀ l, 0 < β l) (ht : 0 < t)
    (hlim : Tendsto (fun l : ℕ => β l / ((l : ℝ) + 3) ^ 2) atTop (nhds t)) :
    let bg := fun (l : ℕ) (f : Equiv.Perm (Torus l) → ℝ) =>
      Real.exp (-3 * ((vol l : ℝ)) * β l / 2) *
        ∑' n : ℕ, (β l / 2) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → Torus l × Fin 3, f (netEdge e)
    Tendsto (fun l : ℕ => bg l (fun σ => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i) : ℝ)))
      atTop (nhds (∏ i : Fin K, (htTheta t (i.1 + 1) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i))) := by
  intro bg
  let D := Σ i : Fin K, Fin (a i) × Fin (i.1 + 1)
  let k := Fintype.card D
  let eD : Fin k ≃ D := (Fintype.equivFin D).symm
  let τ : Equiv.Perm (Fin k) := Equiv.permCongr eD.symm (blockPerm a)
  have hrel : ∀ l : ℕ,
      (∏ i : Fin K, ((i.1 + 1 : ℕ) : ℝ) ^ (a i)) *
        bg l (fun σ => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i) : ℝ)) =
      ∑ x : OmegaK l k, (heatOp l (omegaAct l k) (β l) (deltaVec ⟨x.1 ∘ τ, x.2.comp τ.injective⟩)).ofLp x := fun l => by
    rw [← bg_card_emb_eq_omega_trace (β l) τ]
    dsimp [bg]; rw [mul_left_comm]; congr 1
    rw [← tsum_mul_left]; refine tsum_congr fun n => ?_
    rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
    have hcard : (∑ x : OmegaK l k, if ∀ r : Fin k, netEdge e (x.1 r) = x.1 (τ r) then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun φ : D ↪ Torus l => ∀ d : D, netEdge e (φ d) = φ (blockPerm a d)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact congrArg (fun m : ℕ => (m : ℝ)) <| Finset.card_bij
        (fun x _ => eD.symm.toEmbedding.trans ⟨x.1, x.2⟩)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d => by
          simpa [τ, Equiv.permCongr_apply] using (Finset.mem_filter.mp hx).2 (eD.symm d)⟩)
        (fun x₁ _ x₂ _ h => Subtype.ext (funext fun r => by simpa using congrArg (fun f : D ↪ Torus l => f (eD r)) h))
        (fun ψ hψ => ⟨⟨fun r => ψ (eD r), ψ.injective.comp eD.injective⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => by
            simpa [τ, Equiv.permCongr_apply] using (Finset.mem_filter.mp hψ).2 (eD r)⟩,
          Function.Embedding.ext fun d => by simp⟩)
    rw [hcard, card_emb_realizing_blockPerm a (netEdge e), Finset.prod_mul_distrib]
  have hfree_eq : ∀ l : ℕ,
      ∑ x : Fin k → Torus l, freeK l k (β l) x (x ∘ τ) =
      ∏ i : Fin K, (∑ z : Torus l, p1 l (((i.1 + 1 : ℕ) : ℝ) * β l) z z) ^ (a i) := fun l => by
    let eF : (D → Torus l) ≃ (Fin k → Torus l) :=
      { toFun := fun f r => f (eD r)
        invFun := fun g d => g (eD.symm d)
        left_inv := fun _ => by funext d; simp
        right_inv := fun _ => by funext r; simp }
    rw [← Equiv.sum_comp eF]
    have hprod_eq : ∀ f : D → Torus l, freeK l k (β l) (eF f) (eF f ∘ τ) =
        ∏ i : Fin K, ∏ r : Fin (a i), ∏ p : Fin (i.1 + 1),
          p1 l (β l) (f ⟨i, r, p⟩) (f ⟨i, r, ⟨(p.1 + 1) % (i.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩) := fun f => by
      unfold freeK
      have h1 : ∏ r : Fin k, p1 l (β l) (eF f r) ((eF f ∘ τ) r) =
          ∏ d : D, p1 l (β l) (f d) (f (blockPerm a d)) :=
        Fintype.prod_equiv eD _ _ fun r => by simp [eF, τ, Equiv.permCongr_apply]
      rw [h1, Fintype.prod_sigma]; refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.prod_prod_type]; rfl
    simp_rw [hprod_eq]
    let eG : (D → Torus l) ≃ ((i : Fin K) → (Fin (a i) → (Fin (i.1 + 1) → Torus l))) :=
      { toFun := fun f i r p => f ⟨i, r, p⟩
        invFun := fun g ⟨i, r, p⟩ => g i r p
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsg := Fintype.sum_equiv eG
      (fun f : D → Torus l => ∏ i : Fin K, ∏ r : Fin (a i), ∏ p : Fin (i.1 + 1),
        p1 l (β l) (f ⟨i, r, p⟩) (f ⟨i, r, ⟨(p.1 + 1) % (i.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩))
      (fun g : (i : Fin K) → (Fin (a i) → (Fin (i.1 + 1) → Torus l)) => ∏ i : Fin K, ∏ r : Fin (a i), ∏ p : Fin (i.1 + 1),
        p1 l (β l) (g i r p) (g i r ⟨(p.1 + 1) % (i.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩))
      (fun _ => rfl)
    rw [hsg, (Fintype.prod_sum fun (i : Fin K) (g : Fin (a i) → Fin (i.1 + 1) → Torus l) =>
      ∏ r : Fin (a i), ∏ p : Fin (i.1 + 1),
        p1 l (β l) (g r p) (g r ⟨(p.1 + 1) % (i.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)).symm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(Fintype.prod_sum fun (_r : Fin (a i)) (g : Fin (i.1 + 1) → Torus l) =>
      ∏ p : Fin (i.1 + 1),
        p1 l (β l) (g p) (g ⟨(p.1 + 1) % (i.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)).symm]
    simp_rw [p1_cycle_sum_eq l (β l) i.1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfree_lim : Tendsto (fun l : ℕ => ∑ x : Fin k → Torus l, freeK l k (β l) x (x ∘ τ))
      atTop (nhds (∏ i : Fin K, (htTheta t (i.1 + 1)) ^ (a i))) := by
    simp_rw [hfree_eq]
    have hpt : ∀ s : Finset (Fin K),
        Tendsto (fun l => ∏ i ∈ s, (∑ z : Torus l, p1 l (((i.1 + 1 : ℕ) : ℝ) * β l) z z) ^ (a i))
          atTop (nhds (∏ i ∈ s, (htTheta t (i.1 + 1)) ^ (a i))) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simp_rw [Finset.prod_insert hi]
        exact ((tendsto_p1_trace hβ ht hlim (Nat.succ_pos i.1)).pow (a i)).mul ih
    exact hpt Finset.univ
  have homega_lim : Tendsto (fun l : ℕ =>
      ∑ x : OmegaK l k, (heatOp l (omegaAct l k) (β l) (deltaVec ⟨x.1 ∘ τ, x.2.comp τ.injective⟩)).ofLp x)
      atTop (nhds (∏ i : Fin K, (htTheta t (i.1 + 1)) ^ (a i))) := by
    by_cases hk0 : k = 0
    · have ha0 : ∀ i : Fin K, a i = 0 := fun i => by
        by_contra hne
        have hpos : 0 < a i := Nat.pos_of_ne_zero hne
        have : Nonempty D := ⟨⟨i, ⟨0, hpos⟩, ⟨0, Nat.succ_pos _⟩⟩⟩
        have : 0 < k := Fintype.card_pos
        omega
      have hconst : ∀ l : ℕ,
          ∑ x : OmegaK l k, (heatOp l (omegaAct l k) (β l) (deltaVec ⟨x.1 ∘ τ, x.2.comp τ.injective⟩)).ofLp x = 1 := fun l => by
        rw [← hrel l]; simp_rw [ha0]; simp only [pow_zero, Finset.prod_const_one, one_mul, Nat.descFactorial_zero, Nat.cast_one]
        have := heatOp_permAct_eq_bg l (β l) (fun _ => (1 : ℝ))
        have h1 : (heatOp l (permAct l) (β l) (toE fun _ => (1 : ℝ))).ofLp 1 = 1 := by
          have he : torusGen l (permAct l) (toE fun _ => (1 : ℝ)) = (0 : ℝ) • toE fun _ => (1 : ℝ) := by
            ext σ; simp [torusGen_apply, toE]
          have hh := heatOp_eigenvalue l (permAct l) (β l) 0 he
          rw [mul_zero, Real.exp_zero, one_smul] at hh
          exact congrArg (fun v => v.ofLp 1) hh
        rw [h1] at this; exact this.symm
      simp_rw [hconst, ha0, pow_zero, Finset.prod_const_one]; exact tendsto_const_nhds
    · have h1 := tendsto_duhamel_perm_trace (Nat.pos_of_ne_zero hk0) τ hβ ht hlim
      have h2 := tendsto_freeK_trace τ hβ ht hlim
      simpa using (h1.sub h2).add hfree_lim
  have hden_ne : (∏ i : Fin K, ((i.1 + 1 : ℕ) : ℝ) ^ (a i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by positivity
  have hdiv := homega_lim.const_mul ((∏ i : Fin K, ((i.1 + 1 : ℕ) : ℝ) ^ (a i))⁻¹)
  have heq_l : ∀ l : ℕ, bg l (fun σ => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i) : ℝ)) =
      (∏ i : Fin K, ((i.1 + 1 : ℕ) : ℝ) ^ (a i))⁻¹ *
        ∑ x : OmegaK l k, (heatOp l (omegaAct l k) (β l) (deltaVec ⟨x.1 ∘ τ, x.2.comp τ.injective⟩)).ofLp x :=
    fun l => by rw [← hrel l, inv_mul_cancel_left₀ hden_ne]
  have heq_lim : (∏ i : Fin K, ((i.1 + 1 : ℕ) : ℝ) ^ (a i))⁻¹ *
      (∏ i : Fin K, (htTheta t (i.1 + 1)) ^ (a i)) =
      ∏ i : Fin K, (htTheta t (i.1 + 1) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [div_pow, div_eq_inv_mul]
  rw [← heq_lim]; exact hdiv.congr fun l => (heq_l l).symm

lemma tendsto_bg_charlierK {K : ℕ} (a : Fin K → ℕ)
    {β : ℕ → ℝ} {t : ℝ} (hβ : ∀ l, 0 < β l) (ht : 0 < t)
    (hlim : Tendsto (fun l : ℕ => β l / ((l : ℝ) + 3) ^ 2) atTop (nhds t)) :
    let bg := fun (l : ℕ) (f : Equiv.Perm (Torus l) → ℝ) =>
      Real.exp (-3 * ((vol l : ℝ)) * β l / 2) *
        ∑' n : ℕ, (β l / 2) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → Torus l × Fin 3, f (netEdge e)
    Tendsto (fun l : ℕ => bg l (charlierK a))
      atTop (nhds (∏ i : Fin K, ((htTheta t (i.1 + 1) - 1) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i))) := by
  intro bg
  have hbg_eq : ∀ l : ℕ, bg l (charlierK a) =
      ∑ r : (i : Fin K) → Fin (a i + 1),
        (∏ i : Fin K, (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - (r i).1) * ((a i).choose (r i).1 : ℝ)) *
          bg l (fun σ => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (r i).1 : ℝ)) := by
    intro l
    have hsm : ∀ f : Equiv.Perm (Torus l) → ℝ,
        Summable (fun n : ℕ => (β l / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → Torus l × Fin 3, f (netEdge e)) :=
      fun f => heatOp_summable_net l (permAct l) (β l) (toE f) 1
    have hexp : ∀ σ : Equiv.Perm (Torus l), charlierK a σ =
        ∑ r : (i : Fin K) → Fin (a i + 1),
          (∏ i : Fin K, (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - (r i).1) * ((a i).choose (r i).1 : ℝ)) *
            ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (r i).1 : ℝ) := fun σ => by
      unfold charlierK charlier1
      have hterm : ∀ i : Fin K,
          ∑ r ∈ Finset.range (a i + 1), (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r) * ((a i).choose r : ℝ) *
            ((cycNum σ (i.1 + 1)).descFactorial r : ℝ) =
          ∑ r : Fin (a i + 1), (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r.1) * ((a i).choose r.1 : ℝ) *
            ((cycNum σ (i.1 + 1)).descFactorial r.1 : ℝ) := fun i =>
        (Fin.sum_univ_eq_sum_range (fun r => (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r) * ((a i).choose r : ℝ) *
          ((cycNum σ (i.1 + 1)).descFactorial r : ℝ)) (a i + 1)).symm
      simp_rw [hterm]
      rw [Fintype.prod_sum]; exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib
    dsimp [bg]
    have hinner : ∀ n : ℕ, ∑ e : Fin n → Torus l × Fin 3, charlierK a (netEdge e) =
        ∑ r : (i : Fin K) → Fin (a i + 1),
          (∏ i : Fin K, (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - (r i).1) * ((a i).choose (r i).1 : ℝ)) *
            ∑ e : Fin n → Torus l × Fin 3, ∏ i : Fin K, ((cycNum (netEdge e) (i.1 + 1)).descFactorial (r i).1 : ℝ) := fun n => by
      simp_rw [hexp]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
    simp_rw [hinner]
    let coeff (r : (i : Fin K) → Fin (a i + 1)) : ℝ :=
      ∏ i : Fin K, (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - (r i).1) * ((a i).choose (r i).1 : ℝ)
    let Fr (r : (i : Fin K) → Fin (a i + 1)) (σ : Equiv.Perm (Torus l)) : ℝ :=
      ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (r i).1 : ℝ)
    let term (r : (i : Fin K) → Fin (a i + 1)) (n : ℕ) : ℝ :=
      (β l / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → Torus l × Fin 3, Fr r (netEdge e)
    have hts : ∑' n : ℕ, ∑ r : (i : Fin K) → Fin (a i + 1), coeff r * term r n =
        ∑ r : (i : Fin K) → Fin (a i + 1), coeff r * ∑' n : ℕ, term r n := by
      have hs : ∀ r ∈ (Finset.univ : Finset ((i : Fin K) → Fin (a i + 1))),
          Summable (fun n : ℕ => coeff r * term r n) :=
        fun r _ => (hsm (Fr r)).mul_left (coeff r)
      have h1 := Summable.tsum_finsetSum hs
      rw [h1]
      exact Finset.sum_congr rfl fun r _ => tsum_mul_left
    have hrew : ∀ n : ℕ, (β l / 2) ^ n / (n.factorial : ℝ) *
        ∑ r : (i : Fin K) → Fin (a i + 1), coeff r * ∑ e : Fin n → Torus l × Fin 3, Fr r (netEdge e) =
        ∑ r : (i : Fin K) → Fin (a i + 1), coeff r * term r n := fun n => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by dsimp [term]; ring
    change Real.exp (-3 * (vol l : ℝ) * β l / 2) * ∑' n : ℕ, (β l / 2) ^ n / (n.factorial : ℝ) *
        ∑ r : (i : Fin K) → Fin (a i + 1), coeff r * ∑ e : Fin n → Torus l × Fin 3, Fr r (netEdge e) =
      ∑ r : (i : Fin K) → Fin (a i + 1), coeff r * (Real.exp (-3 * (vol l : ℝ) * β l / 2) * ∑' n : ℕ, term r n)
    simp_rw [hrew]; rw [hts, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  simp_rw [hbg_eq]
  have hlim_eq : ∏ i : Fin K, ((htTheta t (i.1 + 1) - 1) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i) =
      ∑ r : (i : Fin K) → Fin (a i + 1),
        (∏ i : Fin K, (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - (r i).1) * ((a i).choose (r i).1 : ℝ)) *
          ∏ i : Fin K, (htTheta t (i.1 + 1) / ((i.1 + 1 : ℕ) : ℝ)) ^ (r i).1 := by
    have hbin : ∀ i : Fin K, ((htTheta t (i.1 + 1) - 1) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i) =
        ∑ r : Fin (a i + 1),
          (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r.1) * ((a i).choose r.1 : ℝ) *
            (htTheta t (i.1 + 1) / ((i.1 + 1 : ℕ) : ℝ)) ^ r.1 := fun i => by
      rw [Fin.sum_univ_eq_sum_range (fun r => (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r) * ((a i).choose r : ℝ) *
        (htTheta t (i.1 + 1) / ((i.1 + 1 : ℕ) : ℝ)) ^ r) (a i + 1)]
      rw [show (htTheta t (i.1 + 1) - 1) / ((i.1 + 1 : ℕ) : ℝ) =
        htTheta t (i.1 + 1) / ((i.1 + 1 : ℕ) : ℝ) + (-1 / ((i.1 + 1 : ℕ) : ℝ)) by ring, add_pow]
      exact Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hbin]
    rw [Fintype.prod_sum]; exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib
  rw [hlim_eq]
  have hsum_t : ∀ s : Finset ((i : Fin K) → Fin (a i + 1)),
      Tendsto (fun l => ∑ r ∈ s, (∏ i : Fin K, (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - (r i).1) * ((a i).choose (r i).1 : ℝ)) *
        bg l (fun σ => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (r i).1 : ℝ)))
        atTop (nhds (∑ r ∈ s, (∏ i : Fin K, (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - (r i).1) * ((a i).choose (r i).1 : ℝ)) *
          ∏ i : Fin K, (htTheta t (i.1 + 1) / ((i.1 + 1 : ℕ) : ℝ)) ^ (r i).1)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert r s hr ih =>
      simp_rw [Finset.sum_insert hr]
      exact (tendsto_const_nhds.mul (tendsto_bg_descFactorial (fun i => (r i).1) hβ ht hlim)).add ih
  exact hsum_t Finset.univ

/-- `Q_1(L * g) = bg(g)` for any class function `g`! -/
lemma ewensE_one_symmAvg_mul {l : ℕ} (s : ℝ) {g : Equiv.Perm (Torus l) → ℝ} (hg : isClassFun g) :
    let raw := fun σ : Equiv.Perm (Torus l) =>
      ((vol l).factorial : ℝ) * Real.exp (-3 * (vol l : ℝ) * s / 2) *
        ∑' n : ℕ, (s / 2) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → Torus l × Fin 3, if netEdge e = σ then (1 : ℝ) else 0
    ewensE 1 (fun σ => symmAvg raw σ * g σ) =
      Real.exp (-3 * (vol l : ℝ) * s / 2) *
        ∑' n : ℕ, (s / 2) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → Torus l × Fin 3, g (netEdge e) := by
  intro raw
  have hwt1 : ∀ σ : Equiv.Perm (Torus l), ewensWt 1 σ = 1 := fun σ => by rw [ewensWt_eq_pow le_rfl]; simp
  unfold ewensE symmAvg
  simp_rw [hwt1, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_perm, card_torus,
    nsmul_eq_mul, mul_one, div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hinner : ∀ τ : Equiv.Perm (Torus l),
      ∑ σ : Equiv.Perm (Torus l), raw (τ * σ * τ⁻¹) * g σ = ∑ ρ : Equiv.Perm (Torus l), raw ρ * g ρ := by
    intro τ
    exact Fintype.sum_equiv
      { toFun := fun σ => τ * σ * τ⁻¹
        invFun := fun ρ => τ⁻¹ * ρ * τ
        left_inv := fun σ => by group
        right_inv := fun ρ => by group } _ _ fun σ => by simp [hg τ σ]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, card_torus, nsmul_eq_mul]
  have hfac_ne : ((vol l).factorial : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hfac_ne]
  have hraw : ∑ ρ : Equiv.Perm (Torus l), raw ρ * g ρ =
      ((vol l).factorial : ℝ) * (Real.exp (-3 * (vol l : ℝ) * s / 2) *
        ∑' n : ℕ, (s / 2) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → Torus l × Fin 3, g (netEdge e)) := by
    dsimp [raw]
    have hsm : ∀ ρ : Equiv.Perm (Torus l),
        Summable (fun n : ℕ => (s / 2) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → Torus l × Fin 3, if netEdge e = ρ then (1 : ℝ) else 0) :=
      fun ρ => heatOp_summable_net l (permAct l) s (deltaVec ρ) 1
    have hrew_n : ∀ (ρ : Equiv.Perm (Torus l)) (n : ℕ),
        (s / 2) ^ n / (n.factorial : ℝ) * (∑ e : Fin n → Torus l × Fin 3, if netEdge e = ρ then (1 : ℝ) else 0) * g ρ =
        (s / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → Torus l × Fin 3, (if netEdge e = ρ then g ρ else 0) :=
      fun ρ n => by
        rw [mul_assoc]
        refine congrArg ((s / 2) ^ n / (n.factorial : ℝ) * ·) ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs
        · exact one_mul _
        · exact zero_mul _
    have hpt : ∀ ρ : Equiv.Perm (Torus l),
      ((vol l).factorial : ℝ) * Real.exp (-3 * (vol l : ℝ) * s / 2) *
        (∑' n : ℕ, (s / 2) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → Torus l × Fin 3, if netEdge e = ρ then (1 : ℝ) else 0) * g ρ =
      ((vol l).factorial : ℝ) * Real.exp (-3 * (vol l : ℝ) * s / 2) *
        ∑' n : ℕ, (s / 2) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → Torus l × Fin 3, (if netEdge e = ρ then g ρ else 0) := fun ρ => by
      rw [mul_assoc]; congr 1; rw [← tsum_mul_right]
      exact tsum_congr fun n => hrew_n ρ n
    have hsm' : ∀ ρ ∈ (Finset.univ : Finset (Equiv.Perm (Torus l))),
        Summable (fun n : ℕ => (s / 2) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → Torus l × Fin 3, (if netEdge e = ρ then g ρ else 0)) := fun ρ _ =>
      ((hsm ρ).mul_right (g ρ)).congr fun n => hrew_n ρ n
    calc ∑ ρ : Equiv.Perm (Torus l),
            ((vol l).factorial : ℝ) * Real.exp (-3 * (vol l : ℝ) * s / 2) *
              (∑' n : ℕ, (s / 2) ^ n / (n.factorial : ℝ) *
                ∑ e : Fin n → Torus l × Fin 3, if netEdge e = ρ then (1 : ℝ) else 0) * g ρ
        = ∑ ρ : Equiv.Perm (Torus l),
            ((vol l).factorial : ℝ) * Real.exp (-3 * (vol l : ℝ) * s / 2) *
              ∑' n : ℕ, (s / 2) ^ n / (n.factorial : ℝ) *
                ∑ e : Fin n → Torus l × Fin 3, (if netEdge e = ρ then g ρ else 0) :=
          Finset.sum_congr rfl fun ρ _ => hpt ρ
      _ = ((vol l).factorial : ℝ) * Real.exp (-3 * (vol l : ℝ) * s / 2) *
            ∑ ρ : Equiv.Perm (Torus l), ∑' n : ℕ, (s / 2) ^ n / (n.factorial : ℝ) *
              ∑ e : Fin n → Torus l × Fin 3, (if netEdge e = ρ then g ρ else 0) :=
          (Finset.mul_sum _ _ _).symm
      _ = ((vol l).factorial : ℝ) * Real.exp (-3 * (vol l : ℝ) * s / 2) *
            ∑' n : ℕ, ∑ ρ : Equiv.Perm (Torus l), (s / 2) ^ n / (n.factorial : ℝ) *
              ∑ e : Fin n → Torus l × Fin 3, (if netEdge e = ρ then g ρ else 0) := by
          rw [Summable.tsum_finsetSum hsm']
      _ = ((vol l).factorial : ℝ) * (Real.exp (-3 * (vol l : ℝ) * s / 2) *
            ∑' n : ℕ, (s / 2) ^ n / (n.factorial : ℝ) *
              ∑ e : Fin n → Torus l × Fin 3, g (netEdge e)) := by
          rw [mul_assoc]; congr 2; refine tsum_congr fun n => ?_
          rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => by rw [Finset.sum_ite_eq]; simp
  rw [hraw, mul_div_cancel_left₀ _ hfac_ne]
  congr 1; exact tsum_congr fun n => by ring

end FerroWPD
