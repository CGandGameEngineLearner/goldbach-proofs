import Conjectures.LanglandsBridges.Assembly.ExponentialShell
import Conjectures.LanglandsBridges.Assembly.LogTube

namespace LiuEisenstein
variable {G : Type} [Group G] {Γ M Q : Subgroup G} {n : ℕ}

/-- Select a single nonempty open chart before introducing the group argument.
The inputs on this chart concern only the untwisted coefficients, exponent lattice,
height counting and the degree comparison, not analytic continuation or series. -/
theorem commonShellChart (η : Fin n → ℝ) (hne : ∃ j, η j ≠ 0)
    (q : ℕ) (hq : 1 ≤ q) (B L : ℝ) :
    ∃ D : Chart n, ∀ (S : LeviSection D Γ M Q)
      (h : Cosets Γ Q → ℕ) (C : ℕ) (g₀ : G) (i₀ : Cosets Γ Q)
      (p₀ : Q) (δ : Q → ℂˣ) (Z : Q → Fin n → ℤ)
      (A D₀ : G → ℝ) (loss : G → ℕ),
      let c := fun p => (δ p : ℂ) * S.φ (S.proj p)
      (∀ x p, (S.twist x (S.proj p) : ℂ) = (δ p : ℂ) * ∏ j, x.val j ^ Z p j) →
      (∀ k, Set.Finite {i | h i = k} ∧ Set.ncard {i | h i = k} ≤ C * q ^ k) →
      (∀ i, h i = 0 ↔ i = i₀) → p₀.val⁻¹ * (i₀.out.val⁻¹ * g₀) ∈ M →
      S.φ (S.proj p₀) ≠ 0 → loss g₀ = 0 →
      (∀ g (i : Cosets Γ Q) (p : Q), p.val⁻¹ * (i.out.val⁻¹ * g) ∈ M →
        ‖c p / c p₀‖ ≤ Real.exp (A g + B * h i) ∧
        (∑ j, |((Z p j - Z p₀ j : ℤ) : ℝ)|) ≤ D₀ g + L * h i ∧
        (h i : ℝ)/2 - loss g ≤ ∑ j, η j * ((Z p j - Z p₀ j : ℤ) : ℝ)) →
      ∃ b : ∀ g, ShellBounds S g, ∃ g₀ i₀,
        (∀ i, (b g₀).h i = 0 ↔ i = i₀) ∧ (∀ x, (b g₀).term x i₀ = 1) ∧
        Continuous (b g₀).r ∧ ∀ ε : ℝ, 0 < ε → ∃ x, (b g₀).r x < ε := by
  obtain ⟨D,τ,_,pos,_,tube,cont,small,rad⟩ := LogTube.exists_chart η hne q (Real.exp (B+L)) hq (Real.exp_pos _)
  refine ⟨D,?_⟩
  intro S h C g₀ i₀ p₀ δ Z A D₀ loss c law cnt unique hp hn zero data
  have nz (x : D.Ω) : S.value x p₀ ≠ 0 := mul_ne_zero (Units.ne_zero _) hn
  let a := fun x => (Units.mk0 (S.value x p₀) (nz x))⁻¹
  have unit (x : D.Ω) : (a x : ℂ) * S.value x p₀ = 1 := inv_mul_cancel₀ (nz x)
  have atSeed (x : D.Ω) : (a x : ℂ) * S.induce x (i₀.out.val⁻¹ * g₀) = 1 := by
    have eq := S.formula x p₀ _ hp
    rw [mul_inv_cancel_left] at eq
    rw [eq,unit]
  exact S.ofExponential h C q hq cnt g₀ i₀ unique a atSeed A D₀ B L loss zero τ
    (fun x => (pos x).le) rad cont small (fun p => c p / c p₀)
    (fun p j => Z p j - Z p₀ j) η (S.relativeMonomial p₀ δ Z law a unit)
    (fun x => LogTube.monomial_bound D η x (τ x) (tube x)) data

#print axioms commonShellChart
end LiuEisenstein
