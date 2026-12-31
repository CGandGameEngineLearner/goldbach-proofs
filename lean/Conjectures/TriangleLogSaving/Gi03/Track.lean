import Conjectures.TriangleLogSaving.Gi03.Packet
import Conjectures.TriangleLogSaving.Gi03.Rational

noncomputable section
open Finset Filter FB11
open scoped Classical
namespace GIB

private theorem anchor_even (Y : ℕ) : Even (anchor Y) := by
  unfold anchor
  split
  · assumption
  · exact (Nat.even_add_one).mpr (by assumption)

private theorem prior : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y →
    ∀ p ∈ FB.packet (K X), let a := FB.freq p; let n := anchor Y
      ‖signal (late n) a - ((cU/cE:ℝ):ℂ) * signal (early n) a‖ +
      ‖signal (comp n) a - ((cD/cE:ℝ):ℂ) * signal (early n) a‖ +
      ‖signal (early n) a - (cE:ℂ) * gs n a‖ ≤ C * X / (L X)^2 := by
  obtain ⟨A,hA,n₀,h⟩ := Rational.conclude
  refine ⟨2*A,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 1024, window_pos,
    log_grows.eventually (eventually_ge_atTop 1)] with X hx hX hh hl
  intro Y hv p hmem a n
  have hL : 0 < L X := by linarith
  have hn : X ≤ n := hv.1.trans (Move.anchor_low Y)
  have hu : n ≤ 2*X := (Move.anchor_high Y).trans
    ((Nat.add_le_add_left hh Y).trans hv.2)
  have hlog : L X ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (Nat.cast_le.mpr hn)
  obtain ⟨hq,hkt⟩ := mem_Icc.mp (mem_sigma.mp hmem).1
  have hq0 : (p.1:ℝ) ≠ 0 := by exact_mod_cast (show p.1 ≠ 0 by omega)
  have hq' : (p.1:ℝ) ≤ (Real.log n)^10 + 1 := by
    have h₁ : (p.1:ℝ) ≤ H X := by exact_mod_cast hkt.trans (Nat.sqrt_le_self _)
    have h₂ : (H X:ℝ) < (L X)^10 + 1 := Nat.ceil_lt_add_one (by positivity)
    exact h₁.trans (h₂.le.trans (add_le_add_left (pow_le_pow_left₀ hL.le hlog 10) 1))
  have ha : Rational.admissible n a :=
    ⟨p.1,hq,hq',p.2,by simp only [a,FB.freq,div_mul_cancel₀ _ hq0,Int.cast_natCast]⟩
  have raw := h n (hx.trans hn) (hX.trans hn) (anchor_even Y) a ha
  have he (x : ℕ) : Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) * (x:ℂ)) =
      PF.phase a x := by
    unfold PF.phase
    congr 1
    push_cast
    ring
  simp only [he] at raw
  apply (le_div_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hlog 2) (by positivity)).trans ?_
  refine le_trans raw ?_
  have hu' : (n:ℝ) ≤ 2 * X := by exact_mod_cast hu
  exact (mul_le_mul_of_nonneg_left hu' hA.le).trans_eq (by ring)

private theorem transfer {u : ℝ} (hp : 0 < cE)
    {r e g : ℂ} {B : ℝ} (hr : ‖r-((u/cE:ℝ):ℂ)*e‖ ≤ B)
    (he : ‖e-(cE:ℂ)*g‖ ≤ B) :
    ‖r-(u:ℂ)*g‖ ≤ (1+|u/cE|)*B := by
  have h : ((u/cE:ℝ):ℂ) * cE = (u:ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hp.ne']
  rw [show r - (u:ℂ)*g = (r-((u/cE:ℝ):ℂ)*e) + ((u/cE:ℝ):ℂ)*(e-cE*g) by
    rw [mul_sub, ← mul_assoc, h]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul, one_mul]
  exact add_le_add hr (mul_le_mul_of_nonneg_left he (abs_nonneg _))

theorem tracks_all (hp : PosBound) :
    Tracks early cE ∧ Tracks late cU ∧ Tracks comp cD := by
  obtain ⟨C,hC,htr⟩ := prior
  refine ⟨⟨C,hC,?_⟩,⟨(1+|cU/cE|)*C,by positivity,?_⟩,
    ⟨(1+|cD/cE|)*C,by positivity,?_⟩⟩
  · filter_upwards [htr] with X hx
    intro Y hv p hmem
    exact (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans (hx Y hv p hmem)
  · filter_upwards [htr] with X hx
    intro Y hv p hmem
    rw [mul_assoc, mul_div_assoc]
    exact transfer hp.1 ((le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hx Y hv p hmem)))
      ((le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans (hx Y hv p hmem))
  · filter_upwards [htr] with X hx
    intro Y hv p hmem
    rw [mul_assoc, mul_div_assoc]
    exact transfer hp.1 ((le_add_of_nonneg_left (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hx Y hv p hmem)))
      ((le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans (hx Y hv p hmem))

end GIB
end
