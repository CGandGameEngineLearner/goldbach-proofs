
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.MaassSelberg
import Mathlib.Analysis.Meromorphic.Order


/-! Divide by |M|² at height zero before passing to a putative pole.
This avoids assuming that core coordinates have Laurent expansions. -/
noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg
open Filter Topology Bornology
open scoped ComplexConjugate

variable {C : Type} [Fintype C] {J : Jacobi C} {u m : ℂ} {φ : Wave C}

def normalizedMass (z t : ℂ) : ℂ :=
  (z * conj z * (t * conj t) - 1) / (z * conj z - 1) +
    (conj t * conj z - t * z) / (conj z - z)

theorem Eisenstein.mass (h : Eisenstein J u m φ) (hm : m ≠ 0)
    (h₁ : u * conj u ≠ 1) (h₂ : u ≠ conj u) :
    normalizedMass u m⁻¹ = (m⁻¹ * conj (m⁻¹)) * pairing J.w 0 φ φ := by
  have hb : conj m ≠ 0 := by simpa using hm
  rw [h.pair h h₁ h₂]
  simp only [normalizedMass, maassSelberg, direct, mixed, map_inv₀,
    Nat.zero_add, pow_one, pow_zero, mul_one]
  have hd := sub_ne_zero.mpr h₁
  have he := sub_ne_zero.mpr h₂.symm
  field_simp

theorem Eisenstein.mass_nonneg (h : Eisenstein J u m φ) (hm : m ≠ 0)
    (h₁ : u * conj u ≠ 1) (h₂ : u ≠ conj u) :
    0 ≤ (normalizedMass u m⁻¹).re := by
  rw [h.mass hm h₁ h₂, Complex.mul_conj, pairing_norm J.pos, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)

theorem outside_norm (hu : 1 < ‖u‖) : 1 < Complex.normSq u := by
  rw [Complex.normSq_eq_norm_sq]
  nlinarith

theorem outside_product (hu : 1 < ‖u‖) : u * conj u ≠ 1 := by
  rw [Complex.mul_conj]
  exact_mod_cast (outside_norm hu).ne'

theorem outgoing_negative (hu : 1 < ‖u‖) : (normalizedMass u 0).re < 0 := by
  have h : normalizedMass u 0 = ((-1 / (Complex.normSq u - 1) : ℝ) : ℂ) := by
    simp [normalizedMass, Complex.mul_conj]
  rw [h, Complex.ofReal_re]
  exact div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (outside_norm hu))

theorem no_blowup {M : ℂ → ℂ} (hu : 1 < ‖u‖) (hn : u.im ≠ 0)
    (hf : ∀ᶠ z in 𝓝[≠] u, ∃ ψ, Eisenstein J z (M z) ψ) :
    ¬ Tendsto M (𝓝[≠] u) (cobounded ℂ) := by
  intro h
  have hi : Tendsto (fun z => (M z)⁻¹) (𝓝[≠] u) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp h
  have hz : Tendsto (fun z : ℂ => z) (𝓝[≠] u) (𝓝 u) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc : Tendsto (fun z => conj z) (𝓝[≠] u) (𝓝 (conj u)) :=
    Complex.continuous_conj.continuousAt.tendsto.comp hz
  have hj : Tendsto (fun z => conj ((M z)⁻¹)) (𝓝[≠] u) (𝓝 (conj 0)) :=
    Complex.continuous_conj.continuousAt.tendsto.comp hi
  have he : conj u ≠ u := mt Complex.conj_eq_iff_im.mp hn
  have hl : Tendsto (fun z => normalizedMass z (M z)⁻¹) (𝓝[≠] u)
      (𝓝 (normalizedMass u 0)) :=
    ((((hz.mul hc).mul (hi.mul hj)).sub_const 1).div ((hz.mul hc).sub_const 1)
      (sub_ne_zero.mpr (outside_product hu))).add
        (((hj.mul hc).sub (hi.mul hz)).div (hc.sub hz) (sub_ne_zero.mpr he))
  have hr : Tendsto (fun z => (normalizedMass z (M z)⁻¹).re) (𝓝[≠] u)
      (𝓝 (normalizedMass u 0).re) := Complex.continuous_re.continuousAt.tendsto.comp hl
  apply (outgoing_negative hu).not_ge
  apply ge_of_tendsto hr
  filter_upwards [hf, (hz.mul hc).eventually_ne (outside_product hu),
    (hc.sub hz).eventually_ne (sub_ne_zero.mpr he),
    (tendsto_norm_atTop_iff_cobounded.mpr h).eventually (eventually_gt_atTop 0)]
    with z hψ h₁ h₂ hm
  obtain ⟨ψ,hψ⟩ := hψ
  exact hψ.mass_nonneg (norm_pos_iff.mp hm) h₁ (sub_ne_zero.mp h₂).symm

/-- No pole of any order outside the circle off the real axis. -/
theorem pole_location {M : ℂ → ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] u, ∃ ψ, Eisenstein J z (M z) ψ)
    (hp : meromorphicOrderAt M u < 0) (hu : 1 < ‖u‖) : u.im = 0 := by
  by_contra hn
  exact no_blowup hu hn hf (tendsto_cobounded_of_meromorphicOrderAt_neg hp)

end LanglandsAutomorphic.TraceMaassSelberg
