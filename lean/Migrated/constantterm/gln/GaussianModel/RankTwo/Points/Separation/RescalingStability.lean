import GaussianModel.RankTwo.Points.Separation.Defs
import GaussianModel.RankTwo.GenericSurface.FunctionField.Rescale

namespace RankTwoForms.Points.Separate
open GaussianFoundations Maass Lattices Planes Filter
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Y : Rules W} {t : ℝ} {s w u : Leg}

theorem Follows.rescale {B P} (h : Follows W B (s / u) (w / u) P) : Follows W B s w fun q a => (P q a).scale u u := fun ε e => by
  have o := inv_pos.2 u.pos
  refine (h (ε / (1 + (u : ℝ)⁻¹)) (by positivity)).imp fun θ h => ⟨h.1, h.2.mono fun q h a => ?_⟩
  convert (h a).rescale u (c := 1 + (u : ℝ)⁻¹) (by linarith) (by field_simp; linarith [u.pos]) using 1
  · field_simp
  · simp

theorem leg_div_le (h : (w : ℝ) ≤ s) : ((w / u : Leg) : ℝ) ≤ (s / u : Leg) := by rw [Leg.coe_div, Leg.coe_div]; gcongr 1

set_option maxHeartbeats 450000 in
theorem Tells.rescale [Sheaves L] [Places L] {X B B'} : Tells Y X B B' → ∀ p : 0 < t, Tells (Y.rescale p) X B B' := by
  rintro ⟨s, w, lo, hi, b, c, h⟩ p
  simp only [Tells, Often, overlap, Rules.rescale_val]
  generalize Leg.real t = r
  refine ⟨s / r, w / r, lo, hi, leg_div_le (u := r) (s := s) (w := w) b, c, ?_⟩
  intro P P' x y
  exact h (fun q a => (P q a).scale r r) (fun q a => (P' q a).scale r r)
    (Follows.rescale (s := s) (w := w) (u := r) x) (Follows.rescale (s := s) (w := w) (u := r) y)

set_option maxHeartbeats 450000 in
theorem _root_.RankTwoForms.Planes.Rules.Faithful.rescale (h : Y.Faithful) (p : 0 < t) : (Y.rescale p).Faithful where
  moves := h.moves.rescale p
  differs k n := by
    simp only [Rules.rescale_ex, Rules.rescale_val]
    generalize Leg.real t = r
    obtain ⟨c, hc, ex⟩ := h.differs k n
    refine ⟨c, hc, fun ε e => ?_⟩
    obtain ⟨B, s, w, b, q⟩ := ex ε e
    exact ⟨B, s / r, w / r, leg_div_le (u := r) (s := s) (w := w) b, by simpa using q⟩
  apart := h.apart.imp fun _ h => ⟨fun g m => let ⟨X, B, h⟩ := h.1 g m; ⟨X, B, h.rescale p⟩, h.2⟩

end RankTwoForms.Points.Separate

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
