import Conjectures.TriangleLogSaving.Fb11.Basic

noncomputable section
namespace FB11
open Filter
open scoped Classical

-- Discrete summation by parts, following our PF17 Summation.
private theorem approx_parts {l r : ℕ} (s w : ℕ → ℂ) (hlr : l ≤ r) :
    (∑ x ∈ Finset.Ioc l r, s x * w x) =
      (∑ x ∈ Finset.Ioc l r, s x) * w r -
      ∑ x ∈ Finset.Ico l r, (∑ y ∈ Finset.Ioc l x, s y) * (w (x+1) - w x) := by
  induction r, hlr using Nat.le_induction with
  | base => simp
  | succ t hlt ih =>
    rw [Finset.sum_Ioc_succ_top hlt, Finset.sum_Ioc_succ_top hlt,
      Finset.sum_Ico_succ_top hlt, ih]
    ring

private theorem approx_unit (α : ℝ) : ‖e α‖ = 1 := by
  simp [e, Complex.norm_exp]

private theorem approx_add (x α β : ℝ) : e (x * (α+β)) = e (x*α) * e (x*β) := by
  rw [e, e, e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem approx_step (x : ℕ) (β : ℝ) :
    ‖e ((↑(x+1 : ℕ):ℝ)*β) - e ((x:ℝ)*β)‖ ≤ 8 * |β| := by
  have ht : e ((↑(x+1 : ℕ):ℝ)*β) =
      e ((x:ℝ)*β) * Complex.exp (Complex.I * ↑(2*Real.pi*β)) := by
    rw [e, e, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [ht, ← mul_sub_one, norm_mul, approx_unit, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

private theorem approx_abel {X l r : ℕ} (hlr : l ≤ r) (hr : r ≤ X)
    (s : ℕ → ℂ) (β B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ u ∈ Finset.Ioc l r, ‖∑ x ∈ Finset.Ioc l u, s x‖ ≤ B) :
    ‖∑ x ∈ Finset.Ioc l r, s x * e ((x:ℝ)*β)‖ ≤ B * (1 + 8 * X * |β|) := by
  have h : ∀ u : ℕ, l ≤ u → u ≤ r → ‖∑ x ∈ Finset.Ioc l u, s x‖ ≤ B := by
    intro u hu hv
    rcases hu.eq_or_lt with hu|hu
    · subst u
      simpa using hB
    exact hs u (Finset.mem_Ioc.mpr ⟨hu, hv⟩)
  rw [approx_parts s (fun x => e ((x:ℝ)*β)) hlr, mul_add, mul_one]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, approx_unit, mul_one]
    exact h r hlr le_rfl
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _x ∈ Finset.Ico l r, B * (8 * |β|) := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨hl,hr'⟩ := Finset.mem_Ico.mp hx
        rw [norm_mul]
        exact mul_le_mul (h x hl hr'.le) (approx_step x β) (norm_nonneg _) hB
      _ ≤ (X:ℝ) * (B * (8 * |β|)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le r l).trans hr))
          (by positivity)
      _ = _ := by ring

private theorem approx_box {X Y : ℕ} (b α β B : ℝ) (hv : valid X Y)
    (hB : 0 ≤ B)
    (hs : ∀ u ∈ box Y, ‖∑ x ∈ Finset.Ioc (Y/4) u,
      (f Y b x : ℂ) * e ((x:ℝ)*α)‖ ≤ B) :
    ‖F Y b (α+β)‖ ≤ B * (1 + 8 * X * |β|) := by
  have hr : Y/2 ≤ X := by have := hv.2; omega
  have he : F Y b (α+β) =
      ∑ x ∈ Finset.Ioc (Y/4) (Y/2), ((f Y b x : ℂ) * e ((x:ℝ)*α)) * e ((x:ℝ)*β) := by
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [approx_add, mul_assoc]
  rw [he]
  exact approx_abel (by omega) hr (fun x => (f Y b x:ℂ) * e ((x:ℝ)*α)) β B hB hs

private theorem approx_logs (C : ℝ) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, 2916 * C * (L X)^154 ≤ (X:ℝ)^(1/6:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop ((154:ℕ):ℝ)
    (show (0:ℝ) < 1/6 by norm_num)).def (by positivity : 0 < (2916*C)⁻¹)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hX
  have hl : 0 ≤ (Real.log X)^154 := by positivity
  have h' : (Real.log X)^154 ≤ (2916*C)⁻¹ * (X:ℝ)^(1/6:ℝ) := by
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg hl,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) (1/6:ℝ))] using hX
  exact (le_inv_mul_iff₀ (by positivity : 0 < 2916 * C)).mp h'

private theorem approx_modulus {X q : ℕ} (hl : 1 ≤ L X) (hq : q ≤ K X) :
    (q:ℝ) ≤ 2 * (L X)^10 := by
  have h : (q:ℝ) ≤ H X := Nat.cast_le.mpr (hq.trans (Nat.sqrt_le_self _))
  have h' : (H X:ℝ) < (L X)^10 + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [h, h', one_le_pow₀ hl (n:=10)]

private theorem approx_size {X Y q : ℕ} (hx : 1 ≤ X) (hl : 1 ≤ L X)
    (hv : valid X Y) (hq : q ≤ K X) {β C : ℝ}
    (hβ : |β| ≤ (L X)^40 / X) (hC : 0 < C)
    (hs : 2916 * C * (L X)^154 ≤ (X:ℝ)^(1/6:ℝ)) :
    ((q:ℝ) * (C * (Y:ℝ)^(5/6:ℝ) * (L Y)^4)) * (1 + 8 * X * |β|) ≤
      (X:ℝ) / (L X)^100 := by
  have hx' : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  have hl' : 0 < L X := by linarith
  have hy : 0 < (Y:ℝ) := Nat.cast_pos.mpr (hx.trans hv.1)
  have hy' : (Y:ℝ) ≤ 2 * X := by exact_mod_cast (show Y ≤ 2*X by have := hv.2; omega)
  have hly : 0 ≤ L Y := Real.log_natCast_nonneg Y
  have hlog : L Y ≤ 3 * L X := by
    have ht := Real.log_le_log hy hy'
    rw [Real.log_mul (by norm_num) hx'.ne'] at ht
    unfold L at *
    linarith only [ht, hl, Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)]
  have hpow : (Y:ℝ)^(5/6:ℝ) ≤ 2 * (X:ℝ)^(5/6:ℝ) := by
    refine (Real.rpow_le_rpow hy.le hy' (by norm_num : (0:ℝ) ≤ 5/6)).trans ?_
    rw [Real.mul_rpow (by norm_num) hx'.le]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (5/6:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) (by positivity)
  have hq' := approx_modulus hl hq
  have hv' : 1 + 8 * X * |β| ≤ 9 * (L X)^40 := by
    linarith only [(le_div_iff₀ hx').mp hβ, one_le_pow₀ hl (n:=40)]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((2 * (L X)^10) * (C * (2 * (X:ℝ)^(5/6:ℝ)) * (3 * L X)^4)) *
          (9 * (L X)^40) * (L X)^100 := by gcongr
    _ = 2916 * C * (L X)^154 * (X:ℝ)^(5/6:ℝ) := by ring
    _ ≤ (X:ℝ)^(1/6:ℝ) * (X:ℝ)^(5/6:ℝ) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by rw [← Real.rpow_add hx', show (1/6:ℝ)+5/6=1 by norm_num, Real.rpow_one]

theorem approx_F (b : ℝ) (_hb : exponent b) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y →
    ∀ q : ℕ, 1 ≤ q → q ≤ K X → ∀ (a : ℤ) (β : ℝ),
      |β| ≤ (L X)^40 / X →
      (∀ u ∈ box Y,
        ‖∑ x ∈ Finset.Ioc (Y/4) u, (f Y b x : ℂ) * e ((x:ℝ)*((a:ℝ)/q))‖ ≤
          (q:ℝ) * (C * (Y:ℝ)^(5/6:ℝ) * L Y ^ 4)) →
      ‖F Y b ((a:ℝ)/(q:ℝ) + β)‖ ≤ X / (L X)^100 := by
  have hL : ∀ᶠ X : ℕ in atTop, 1 ≤ L X :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 1, hL, approx_logs C hC] with X hx hl hs
  intro Y hv q _ hq a β hβ h
  have hly : 0 ≤ L Y := Real.log_natCast_nonneg Y
  exact (approx_box b ((a:ℝ)/q) β ((q:ℝ) * (C * (Y:ℝ)^(5/6:ℝ) * L Y ^ 4))
    hv (by positivity) h).trans (approx_size hx hl hv hq hβ hC hs)

end FB11
end
