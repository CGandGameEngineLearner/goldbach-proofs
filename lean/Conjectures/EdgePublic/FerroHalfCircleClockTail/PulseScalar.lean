import Conjectures.EdgePublic.FerroHalfCircleClockTail.PulseScalarAngle

noncomputable section
namespace FTOD.HalfPulse
open Finset Scalar
open scoped Classical

theorem scalar {I : Type} [Fintype I] (hn : 2 ≤ Fintype.card I) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ d : ℝ, 0 < d → ∃ D : ℝ, 0 < D ∧
      ∀ {Ω J : Type} [Fintype Ω] [Fintype J] (w : Ω → ℝ) (y : Ω → J → I → Bool)
      (χ : Ω → J → ℝ) {t : ℝ}, 0 < t → t ≤ 1 → (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 →
      (∀ u j, |χ u j| ≤ 1) → Safe w y χ →
      (∀ A : Finset I, A ≠ univ → Calm w (fun u j => up A (y u j)) η (d*t)) →
      Calm w χ ε (D*t) := by
  obtain ⟨x,κ,hx,hx',hk,hk',hr⟩ := parameters he (radius_pos I)
  obtain ⟨s,hg⟩ := exists_angle hn hk hk'
  let a := ‖s‖^Fintype.card I
  have ha : 0 < a := pow_pos hg.pos _
  let η := κ*a / (8*tall I)
  have hi := tall_pos I
  have hη : 0 < η := by unfold η;positivity
  refine ⟨η,hη,?_⟩
  intro d hd
  obtain ⟨ρ,hρ,hb⟩ := amplitude hd ha hk hg.tiny hk' I
  refine ⟨ρ*a*x/2,by positivity,?_⟩
  intro Ω J hΩ hJ w y χ t ht ht' hw hs hχ hf hprev
  have h : Bound w y s κ η (d*t) (ρ*t) :=
    ⟨hg,hw,hs,hη,mul_pos hd ht,mul_pos hρ ht,(hb t ht ht').2,hprev⟩
  have hc : 8*tall I*η ≤ κ*a := by
    unfold η
    rw [mul_div_cancel₀ _ (by positivity : 8*tall I ≠ 0)]
  rw [show ρ*a*x/2*t = ρ*t*a*x/2 by ring]
  exact calming h hχ (hb t ht ht').1 hf hx.le hx' hc hr

end FTOD.HalfPulse
