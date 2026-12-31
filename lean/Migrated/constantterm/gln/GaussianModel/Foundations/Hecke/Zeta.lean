-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import Main
import GaussianModel.Foundations.Hecke.Characters
import GaussianModel.Foundations.Hecke.Poles

set_option backward.isDefEq.respectTransparency false

namespace GaussianFoundations.HeckeCharacters₂
open NumberField Complex Filter Topology Statement Ideles

theorem idelic (rh : Statement.RiemannHypothesis) : IdelicRiemannHypothesis := fun K _ _ χ ϖ hϖ => by
  obtain ⟨ψ, same, unram⟩ := exists_hecke _ (pull_diag χ)
  obtain ⟨m, τ, E, h⟩ := ψ.exists_E
  refine ⟨E, m, τ, h.mild.1, h.le, h.riemannHypothesis_iff_ne_zero.1 (rh K ψ), fun s l => ?_⟩
  rw [h.eq l, mul_div_cancel_left₀ _ (Hecke.den_ne l.ne')]
  refine ((hasProd_subtype_iff_of_mulSupport_subset fun v n => ?_).2 (ψ.hasProd l)).congr_fun fun v => ?_
  · exact (unram v).2 (by_contra fun k => n (by simp [ψ.term_apply, ψ.eq_zero _ k]))
  · rw [Function.comp_apply, ψ.term_apply, ← same v _ ((unram v).1 v.2) (hϖ v)]
    rfl

theorem series_rat {s : ℂ} (h : 1 < s.re) : (1 : Hecke ℚ).series s = riemannZeta s := by
  have norm (n : ℕ) : (Ideal.span {(n : 𝓞 ℚ)}).absNorm = n := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ _), Algebra.norm_algebraMap, RingOfIntegers.rank]; simp
  rw [zeta_eq_tsum_one_div_nat_cpow h, Hecke.series, ← (Function.LeftInverse.injective norm).tsum_eq fun 𝔞 _ => ?_]
  · refine tsum_congr fun n => ?_
    rw [Hecke.term_apply, norm]
    rcases eq_or_ne n 0 with rfl | z
    · simp [zero_cpow (ne_zero_of_one_lt_re h)]
    · rw [Hecke.one_χ (by simpa)]
  · let e := Rat.ringOfIntegersEquiv.symm
    refine ⟨(𝔞.comap e).absNorm, .trans ?_ (Ideal.map_comap_of_surjective e e.surjective 𝔞)⟩
    conv_rhs => rw [← Int.ideal_span_absNorm_eq_self (𝔞.comap e), Ideal.map_span, Set.image_singleton, map_natCast]

-- Adapted for Goldbach Lean 4.36.0. Original gln revision 9924a353b78b2920c20fdf585ae0e302d6206451.
-- Use the two public Main results at the rational zeta factor only.
theorem zeta (rh : (1 : Hecke ℚ).RiemannHypothesisForCharacter) : _root_.RiemannHypothesis :=
  _root_.riemannHypothesis

private theorem poleClearedZeta_ne
    (grh : _root_.DirichletLNonvanishingRightOfHalf) {E : ℂ → ℂ} {m : ℕ} {τ : ℝ}
    (hE : Differentiable ℂ E)
    (he : ∀ {s : ℂ}, 1 < s.re → E s = (s - τ * I - 1) ^ m * riemannZeta s)
    {σ : ℝ} (lo : 1 / 2 < σ) (hi : σ < 1) : E σ ≠ 0 := by
  have n : (σ : ℂ) ≠ 1 := by exact_mod_cast hi.ne
  have hn : riemannZeta (σ : ℂ) ≠ 0 := by
    intro hz
    exact grh 1 1 σ lo (.inr n) (by simpa using hz)
  have d : DifferentiableOn ℂ (fun s => (s - τ * I - 1) ^ m * riemannZeta s) {1}ᶜ :=
    .mul (by fun_prop) fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
  have eq : E σ = (σ - τ * I - 1) ^ m * riemannZeta σ := by
    refine (hE.differentiableOn.analyticOnNhd isOpen_ne).eqOn_of_preconnected_of_eventuallyEq
      (d.analyticOnNhd isOpen_ne) (isConnected_compl_singleton_of_one_lt_rank (by simp) _).2
      (z₀ := 2) (by simp) ?_ n
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds (show 1 < re 2 by simp))]
      with z hz
    exact he hz
  apply eq.trans_ne
  refine mul_ne_zero (pow_ne_zero _ ?_) hn
  intro h
  exact hi.ne (by simpa [sub_eq_zero] using congrArg re h)

open Set in
theorem residue_rat (σ : ℝ) (mem : σ ∈ Ioo (1 / 2) 1) : (1 : Hecke ℚ).residue σ = 0 := by
  obtain ⟨m, τ, E, h⟩ := (1 : Hecke ℚ).exists_E
  apply (h.res_eq_zero (s := σ) mem.1 mem.2).2
  exact poleClearedZeta_ne (m := m) (τ := τ) _root_.LFunction_ne_zero_of_half_lt_re h.mild.1
    (fun {s} hs => by rw [h.eq hs, series_rat hs]) mem.1 mem.2

end GaussianFoundations.HeckeCharacters₂
