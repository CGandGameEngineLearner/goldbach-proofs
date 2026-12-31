-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Hecke.LFunctions.Growth
import GaussianModel.Foundations.Hecke.LFunctions.Perron

noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField Complex Filter HeckeCharacters₂ Finset
open scoped Classical

theorem norm_sum_primes_le_of_riemannHypothesis (ε : ℝ) (pos : 0 < ε) : ∃ C : ℝ, ∀ {K : Type} [Field K] [NumberField K] {ψ : Hecke K}, ψ.RiemannHypothesisForCharacter →
    (∀ s, ψ.IsPower s → s = 0) → ∀ x : ℕ, ‖∑ p ∈ Nat.primesLE x, Real.log p * ψ.coeff p - if ψ.IsPower 0 then (x : ℂ) else 0‖ ≤
      C * ψ.logCond 0 * (x : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨δ, p, l, u⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 3 * δ ≤ ε :=
    ⟨min (1 / 2) (ε / 3), by positivity, min_le_left .., by linarith [min_le_right (1 / 2) (ε / 3)]⟩
  obtain ⟨A, A₀, P⟩ := perron p l
  obtain ⟨B, B₀, D⟩ := logDeriv_le p l
  refine ⟨A * B * 2 ^ (1 / 2 + ε) + 1 + 4 / ε, fun {K _ _ ψ} rh pw x => ?_⟩
  have o := ψ.half_le_logCond 0
  have : 0 < ψ.logCond 0 := by linarith
  obtain rfl | hx := x.eq_zero_or_pos
  · exact le_trans (b := 0) (by simp) (by positivity)
  have x1 : (1 : ℝ) ≤ x := mod_cast hx
  obtain ⟨m, τ, E, h, D⟩ := D rh
  have z : m = 0 ∨ m = 1 ∧ τ = 0 :=
    (Nat.le_one_iff_eq_zero_or_eq_one.1 h.le).imp_right fun e => ⟨e, by simpa using pw _ (h.power (by omega))⟩
  have a : _ ≤ A * (B * ψ.logCond 0 * (2 * x : ℝ) ^ (1 / 2 + ε)) := (P (c := ψ.mangoldt) (m := m) (by simp [mangoldt])
    (ψ.summable_mangoldt (by simp)) ⟨by linarith, by linarith⟩
    ((h.mild.deriv.1.differentiableOn.div h.mild.1.differentiableOn fun s k => h.riemannHypothesis_iff_ne_zero.1 rh s (by linarith [k.1])).neg.sub_const _) D
    (fun s e => by
      have : s - 1 ≠ 0 := ne_zero_of_re_pos (by simp [e])
      change _ = _ + (-logDeriv E s - m)
      rw [h.logDeriv_eq (by linarith)]
      obtain rfl | ⟨rfl, rfl⟩ := z <;> simp
      field_simp; ring) x hx).trans <| by
        gcongr A * (_ * ?_)
        exact (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)).trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  have b : ‖(m / 2 : ℂ)‖ ≤ ψ.logCond 0 * (x : ℝ) ^ (1 / 2 + ε) :=
    le_trans (by simp; linarith [Nat.cast_le_one (α := ℝ).2 h.le]) (le_mul_of_one_le_right this.le (Real.one_le_rpow x1 (by positivity)))
  have c : _ ≤ 2 / ε * (2 * ψ.logCond 0) * (x : ℝ) ^ (1 / 2 + ε) := (ψ.rest_le pos x).trans <| by
    gcongr; linarith [ψ.finrank_le 0, Real.log_natCast_nonneg ψ.level]
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_sub_le_of_le (norm_add_le_of_le a b) ((norm_sum_le ..).trans c)).trans_eq ?_)
  · rw [show (if ψ.IsPower 0 then (x : ℂ) else 0) = m * x by obtain e | e := z <;> simp [h.isPower_iff, e]]
    simp only [Pi.sub_apply, sum_sub_distrib, mangoldt, primed, Nat.primesLE_eq_filter_Icc_one, sum_filter]; ring
  · rw [Real.mul_rpow (by simp) (by simp)]; ring

theorem abel {a : ℕ → ℂ} {w : ℕ → ℝ} {B : ℝ} (anti : Antitone w) (pos : 0 ≤ w) {x : ℕ} (h : ∀ y ≤ x, ‖∑ n ∈ Icc 1 y, a n‖ ≤ B) :
    ‖∑ n ∈ Icc 1 x, w n * a n‖ ≤ w 0 * B := by
  suffices ‖∑ n ∈ Icc 1 x, w n * a n - w x * ∑ n ∈ Icc 1 x, a n‖ ≤ (w 0 - w x) * B by
    simpa [sub_mul] using norm_add_le_of_le this (norm_mul_le_of_le (Complex.norm_of_nonneg (pos x)).le (h x le_rfl))
  induction x with
  | zero => simp
  | succ x ih =>
    refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_of_le (ih fun y l => h y (by omega))
      (norm_mul_le_of_le (Complex.norm_of_nonneg (sub_nonneg.2 (anti x.le_succ))).le (h x x.le_succ))).trans_eq (by ring))
    simp only [sum_Icc_succ_top (Nat.le_add_left 1 x)]; push_cast; ring

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K)

end GaussianFoundations.Statement.Hecke
