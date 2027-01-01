import Conjectures.EdgePublic.FerroDisjointBlockDeficit.UpperIterate

noncomputable section
namespace FTOD.EndWindow
open Finset Matrix NormedSpace Patch
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {B G : Finset (X l)} {β τ s : ℝ} {q : ℕ}

namespace Upper

theorem gen_power (B G : Finset (X l)) (I : Finset ↥G) (n : ℕ) :
    ((gen B G ^ n) (fun _ => 1)) I =
      (Pulse.both (-ham 1 univ) (ham 1 (free B G I)) ^ n) 1 := by
  induction n with
  | zero => rw [pow_zero,pow_zero];rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    change Pulse.both (-ham 1 univ) (ham 1 (free B G I)) (((gen B G ^ n) (fun _ => 1)) I) = _
    rw [ih]

theorem evolution_sum (B G : Finset (X l)) (τ : ℝ) :
    HasSum (fun n : ℕ => (τ^n * (n.factorial:ℝ)⁻¹) •
      ((gen B G ^ n) (fun _ => 1)))
      (fun I => exp (τ • (-ham 1 univ)) * exp (τ • ham 1 (free B G I))) := by
  apply Pi.hasSum.mpr
  intro I
  have he := Pulse.exp_both (-ham 1 univ) (ham 1 (free B G I)) 1 τ
  simpa only [Pi.smul_apply,gen_power,mul_one] using he

theorem spin_cancel (l : ℕ) (β τ : ℝ) :
    exp (spinH l β) * exp (τ • (-ham 1 univ)) = exp ((β/2-τ) • ham 1 univ) := by
  have ht : spinH l β = (β/2) • ham 1 univ := by
    rw [spinH,ham,one_smul]
    rfl
  rw [ht,smul_neg,← neg_smul,← Matrix.exp_add_of_commute _ _
    (((Commute.refl _).smul_left _).smul_right _),← add_smul,sub_eq_add_neg]

theorem sum_window (B G : Finset (X l)) (β τ : ℝ) (q : ℕ) (s : ℝ) :
    HasSum (fun n : ℕ => (τ^n * (n.factorial:ℝ)⁻¹) *
      test B G β q s ((gen B G ^ n) (fun _ => 1))) (window B G β τ q s) := by
  let f := test B G β q s
  have h := (evolution_sum B G τ).map f f.continuous_of_finiteDimensional
  have he : f (fun I => exp (τ • (-ham 1 univ)) * exp (τ • ham 1 (free B G I))) =
      window B G β τ q s := by
    unfold f test window
    simp only [LinearMap.coe_mk,AddHom.coe_mk,← Matrix.mul_assoc,spin_cancel]
  rw [he] at h
  simpa only [Function.comp_def,map_smul,smul_eq_mul] using h

theorem geom_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) (M : ℕ) (hs : 0 ≤ s) :
    1 / (1-r)^(⌈(M:ℝ)*(2*s)⌉₊+1) ≤ Real.exp (4*r*(1+s*M)) := by
  have hp : 0 < 1-r := by linarith
  have hu : 1/(1-r) ≤ Real.exp (2*r) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    exact (div_le_iff₀ hp).mpr (by nlinarith)
  rw [one_div]
  rw [one_div] at hu
  rw [← inv_pow]
  refine (pow_le_pow_left₀ (by positivity) hu _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_succ]
  have hn := Nat.ceil_lt_add_one (show 0 ≤ (M:ℝ)*(2*s) by positivity)
  linarith only [mul_le_mul_of_nonneg_right hn.le hr]

theorem sum_bound (hG : Axis.Tiling B G) (hβ : 0 < β) (ht : 0 ≤ τ)
    (hc : cost B.card * τ ≤ 1/2) (hs : 0 ≤ s) (hs' : 2*s ≤ 1)
    (hq : 1 ≤ q) (m : ℝ) :
    |window B G β τ q s| ≤
      Real.exp (4 * cost B.card * τ * (1 + s*G.card)) * budget B G β q s m := by
  have hp := cost_pos B.card
  have hr : 0 ≤ cost B.card * τ := by positivity
  have hlt : ‖cost B.card * τ‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg hr]
    linarith
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (order G (2*s)) hlt).mul_right
    (budget B G β q s m)
  have hgeo := geom_bound hr hc G.card hs
  rw [mul_assoc (4:ℝ) (cost B.card) τ,← Real.norm_eq_abs]
  refine le_trans ((sum_window B G β τ q s).norm_le_of_bounded h ?_)
    (mul_le_mul_of_nonneg_right hgeo (budget_nn _ _ _ _ _ _))
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ τ^n*(n.factorial:ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (entry_bound hG hβ hs hs' hq m n)
    (by positivity)).trans_eq (major_term _ _ _ _ _ _)

end Upper

theorem window_bound (hG : Axis.Tiling B G) (hβ : 0 < β) (ht : 0 ≤ τ)
    (hc : cost B.card * τ ≤ 1/2) (hs : 0 ≤ s) (hs' : 2*s ≤ 1)
    (hq : 1 ≤ q) (m : ℝ) :
    window B G β τ q s ≤
      Real.exp (4 * cost B.card * τ * (1 + s*G.card)) *
      Real.sqrt (part l β 0 * (Real.exp (2*s*G.card*((q:ℝ)-1)*m^(2*q)) *
        Axis.raw l β (2*s*q*m^(2*(q-1))/B.card) (Axis.quad B G) 0)) :=
  (le_abs_self _).trans (Upper.sum_bound hG hβ ht hc hs hs' hq m)

end FTOD.EndWindow
