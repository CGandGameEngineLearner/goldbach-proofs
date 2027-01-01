import Conjectures.EdgePublic.FerroHalfCircleClockTail.PulseScalarJoin

noncomputable section
namespace FTOD.HalfPulse.Scalar
open Finset
open scoped Classical ComplexConjugate

variable {I : Type} [Fintype I]

lemma exists_angle (hn : 2 ≤ Fintype.card I) {κ : ℝ} (hk : 0 < κ)
    (hk' : κ ≤ 1) : ∃ s : ℂ, Angle I s κ := by
  have hn' : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have hn0 : (0:ℝ) < Fintype.card I := by linarith only [hn']
  let θ := Real.pi / (2 * Fintype.card I)
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hθ' : θ ≤ Real.pi / 3 := by
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith only [hn'])
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hθ
    (by linarith [Real.pi_pos] : Real.pi/3 ≤ Real.pi) hθ'
  rw [Real.cos_pi_div_three] at hc
  let α := min κ (κ/(4*tall I))
  have hi := tall_pos I
  have ha : 0 < α := by unfold α; positivity
  have hak : α ≤ κ := min_le_left _ _
  have hα1 := hak.trans hk'
  let s := (α:ℂ)*Complex.exp (θ*Complex.I)
  have hs : ‖s‖ = α := by
    rw [show s = _ from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ha, Complex.norm_exp_ofReal_mul_I,mul_one]
  have hs0 : (s^Fintype.card I).re = 0 := by
    have he : (Fintype.card I:ℂ) * (θ * Complex.I) = (↑(Real.pi/2:ℝ):ℂ) * Complex.I := by
      rw [← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul]
      congr 2
      unfold θ
      field_simp
    rw [show s = _ from rfl,mul_pow,← Complex.exp_nat_mul,he,← Complex.ofReal_pow]
    rw [Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
    simp
  refine ⟨s,?_,?_,?_,hs0,?_,?_,hk'⟩
  · rwa [hs]
  · rwa [hs]
  · rw [hs]
    have h := (le_div_iff₀ (by positivity : 0 < 4*tall I)).mp
      (show α ≤ κ/(4*tall I) from min_le_right _ _)
    linarith only [h]
  · rw [hs]
    simp only [s,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.exp_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,Real.exp_zero,
      one_mul,add_zero,sub_self]
    linarith only [mul_le_mul_of_nonneg_left hc ha.le]
  · rw [hs]
    exact (pow_le_pow_of_le_one ha.le hα1 (by omega : 1 ≤ Fintype.card I)).trans
      ((pow_one _).le.trans hak)

theorem parameters {ε R : ℝ} (he : 0 < ε) (hr : 0 < R) :
    ∃ x κ : ℝ, 0 < x ∧ x ≤ R / 2 ∧ 0 < κ ∧ κ ≤ 1 ∧
      215*κ + 10*x^2/R^2 ≤ ε*x/2 := by
  let x := min (R/2) (ε*R^2/40)
  have hx : 0 < x := by unfold x; positivity
  have hq : 10*x^2/R^2 ≤ ε*x/4 := by
    rw [div_le_iff₀ (by positivity : 0 < R^2)]
    linarith only [mul_le_mul_of_nonneg_right (show x ≤ ε*R^2/40 from min_le_right _ _) hx.le]
  exact ⟨x,min 1 (ε*x/860), hx,min_le_left _ _, by positivity, min_le_left _ _,
    by linarith only [hq,show min 1 (ε*x/860) ≤ ε*x/860 from min_le_right _ _]⟩

theorem amplitude {d a κ : ℝ} (hd : 0 < d) (ha : 0 < a) (hk : 0 < κ)
    (hak : a ≤ κ) (hk' : κ ≤ 1) (I : Type) [Fintype I] :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Budget a κ (ρ*t) ∧ goodRate I (ρ*t) (d*t) := by
  let ρ := min (min (1/20) (a*κ)) (d / (4*tall I))
  have hi := tall_pos I
  have hp : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,hp,?_⟩
  intro t ht ht'
  have hl := (mul_le_of_le_one_right hp.le ht').trans
    (show ρ ≤ min (1/20) (a*κ) from min_le_left _ _)
  refine ⟨⟨ha,hak,hk',mul_pos hp ht,hl.trans (min_le_left _ _),hl.trans (min_le_right _ _)⟩,?_⟩
  unfold goodRate
  rw [← mul_assoc,mul_comm _ ρ]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 4*tall I)).mp
    (show ρ ≤ d / (4*tall I) from min_le_right _ _)) ht.le

end FTOD.HalfPulse.Scalar
