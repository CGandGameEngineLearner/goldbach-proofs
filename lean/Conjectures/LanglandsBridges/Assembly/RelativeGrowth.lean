import Conjectures.LanglandsBridges.Assembly.CommonShellChart
import Conjectures.LanglandsBridges.Assembly.ExactInputPlaces

namespace LiuEisenstein
noncomputable section
open Finset

/-- Turn a compact-mod-centre estimate into the relative coefficient bound in
`commonShellChart`. Only the intercept depends on the seed and on g. -/
theorem relativeGrowth {P I G : Type} {n : ℕ} (Z : P → Fin n → ℤ) (c : P → ℂ)
    (p₀ : P) (nz : c p₀ ≠ 0) (h : I → ℕ) (supp : G → I → P → Prop)
    (D : G → ℝ) (L b M : ℝ) (hb : 0 ≤ b) (hM : 0 < M)
    (growth : ∀ p, ‖c p‖ ≤ M * Real.exp (b * ∑ j, |(Z p j : ℝ)|))
    (len : ∀ g i p, supp g i p →
      (∑ j, |((Z p j - Z p₀ j : ℤ) : ℝ)|) ≤ D g + L * h i) :
    ∃ A : G → ℝ, ∀ g i p, supp g i p →
      ‖c p / c p₀‖ ≤ Real.exp (A g + b * L * h i) := by
  let H := ∑ j, |(Z p₀ j : ℝ)|
  refine ⟨fun g => Real.log (M / ‖c p₀‖) + b * (D g + H), ?_⟩
  intro g i p hp
  have hc : 0 < ‖c p₀‖ := norm_pos_iff.mpr nz
  have hnorm : (∑ j, |(Z p j : ℝ)|) ≤ D g + L * h i + H := by
    refine le_trans ?_ (add_le_add_left (len g i p hp) H)
    unfold H
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [Int.cast_sub]
    simpa only [sub_add_cancel] using abs_add_le ((Z p j : ℝ) - Z p₀ j) (Z p₀ j : ℝ)
  rw [norm_div]
  calc
    _ ≤ (M * Real.exp (b * ∑ j, |(Z p j : ℝ)|)) / ‖c p₀‖ :=
      div_le_div_of_nonneg_right (growth p) hc.le
    _ = M / ‖c p₀‖ * Real.exp (b * ∑ j, |(Z p j : ℝ)|) := by ring
    _ ≤ M / ‖c p₀‖ * Real.exp (b * (D g + L * h i + H)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnorm hb)) (by positivity)
    _ = _ := by
      change _ = Real.exp (Real.log (M / ‖c p₀‖) + b * (D g + H) + b * L * h i)
      rw [add_assoc (Real.log _), Real.exp_add, Real.exp_log (div_pos hM hc)]
      congr 2
      ring

theorem compactRelativeGrowth {P V I G : Type} [Group P] [TopologicalSpace P]
    [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ P V) (ℓ : V →ₗ[ℂ] ℂ)
    (n : ℕ) (Z : P →* Multiplicative (Fin n → ℤ))
    (Q : P → Prop) (hQ : ∀ p, Q p → Z p = 1 ∧ ∀ v, ℓ (τ p v) = ℓ v)
    (hz : ∀ j, IsLocallyConstant (fun p : P => (Z p).toAdd j))
    (hτ : ∀ v, IsLocallyConstant (fun p : P => τ p v))
    (Z₀ : Subgroup P) (χ : Z₀ →* ℂˣ) (u : Fin n → ℝ)
    (hχ : ∀ z : Z₀, (∀ v, τ z.val v = (χ z : ℂ) • v) ∧
      ‖(χ z : ℂ)‖ = Real.exp (∑ j, u j * ((Z z.val).toAdd j : ℝ)))
    (v : V) (C : Set P) (hC : IsCompact C) (hv : ∀ p : P, ℓ (τ p v) ≠ 0 →
      ∃ (q : P) (z : Z₀) (a : P), Q q ∧ a ∈ C ∧ p = q*z.val*a)
    (p₀ : P) (nz : ℓ (τ p₀ v) ≠ 0) (h : I → ℕ) (supp : G → I → P → Prop)
    (D : G → ℝ) (L : ℝ)
    (len : ∀ g i p, supp g i p →
      (∑ j, |(((Z p).toAdd j - (Z p₀).toAdd j : ℤ) : ℝ)|) ≤ D g + L * h i) :
    ∃ A : G → ℝ, ∀ g i p, supp g i p →
      ‖ℓ (τ p v) / ℓ (τ p₀ v)‖ ≤ Real.exp (A g + (∑ j, |u j|) * L * h i) := by
  obtain ⟨M,hM,growth⟩ := fh_growth τ ℓ n Z Q hQ hz hτ Z₀ χ u hχ v C hC hv
  exact relativeGrowth (fun p => (Z p).toAdd) (fun p => ℓ (τ p v)) p₀ nz h supp D L
    (∑ j, |u j|) M (by positivity) hM growth len

#print axioms compactRelativeGrowth
#print axioms relativeGrowth
end
end LiuEisenstein
