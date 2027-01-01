import Conjectures.LanglandsBridges.Assembly.RelativeGrowth

namespace LiuEisenstein
variable {G : Type} [Group G] [TopologicalSpace G] {Γ M Q : Subgroup G} {n : ℕ}

/-- The chamber is fixed before a section or an argument is given. No bound on
the normalized coefficient, convergence, or constant term is assumed. The
matrix coefficient must include the fixed part of the normalized twist. -/
theorem compactChamber (η u : Fin n → ℝ) (hne : ∃ j, η j ≠ 0)
    (q : ℕ) (hq : 1 ≤ q) (L : ℝ) :
    ∃ D : Chart n, ∀ (S : LeviSection D Γ M Q)
      (h : Cosets Γ Q → ℕ) (C : ℕ) (g₀ : G) (i₀ : Cosets Γ Q)
      (p₀ : Q) (δ : Q → ℂˣ) (Z : Q →* Multiplicative (Fin n → ℤ))
      (D₀ : G → ℝ) (loss : G → ℕ),
      (∀ x p, (S.twist x (S.proj p) : ℂ) = (δ p : ℂ) * ∏ j, x.val j ^ (Z p).toAdd j) →
      (∀ k, Set.Finite {i | h i = k} ∧ Set.ncard {i | h i = k} ≤ C * q ^ k) →
      (∀ i, h i = 0 ↔ i = i₀) → p₀.val⁻¹ * (i₀.out.val⁻¹ * g₀) ∈ M →
      S.φ (S.proj p₀) ≠ 0 → loss g₀ = 0 →
      (∀ g (i : Cosets Γ Q) (p : Q), p.val⁻¹ * (i.out.val⁻¹ * g) ∈ M →
        (∑ j, |(((Z p).toAdd j - (Z p₀).toAdd j : ℤ) : ℝ)|) ≤ D₀ g + L * h i ∧
        (h i : ℝ)/2 - loss g ≤ ∑ j, η j * (((Z p).toAdd j - (Z p₀).toAdd j : ℤ) : ℝ)) →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ Q V)
        (ℓ : V →ₗ[ℂ] ℂ) (v : V) (Z₀ : Subgroup Q) (χ : Z₀ →* ℂˣ) (A : Set Q),
      (∀ p : Q, ℓ (τ p v) = (δ p : ℂ) * S.φ (S.proj p)) →
      (∀ p : Q, p.val ∈ Γ → Z p = 1 ∧ ∀ w, ℓ (τ p w) = ℓ w) →
      (∀ j, IsLocallyConstant (fun p : Q => (Z p).toAdd j)) →
      (∀ w, IsLocallyConstant (fun p : Q => τ p w)) →
      (∀ z : Z₀, (∀ w, τ z.val w = (χ z : ℂ) • w) ∧
        ‖(χ z : ℂ)‖ = Real.exp (∑ j, u j * ((Z z.val).toAdd j : ℝ))) →
      IsCompact A → (∀ p : Q, ℓ (τ p v) ≠ 0 →
        ∃ (γ : Q) (z : Z₀) (a : Q), γ.val ∈ Γ ∧ a ∈ A ∧ p = γ*z.val*a) →
      (∀ x g, Summable (fun i : Cosets Γ Q => S.induce x (i.out.val⁻¹*g))) ∧
      (∃ U : Set (Fin n → ℂ), IsOpen U ∧ U.Nonempty ∧ U ⊆ D.Ω ∧
        ∀ x : D.Ω, x.val ∈ U → ∃ g, series Γ Q (S.induce x) g ≠ 0) := by
  obtain ⟨D,applyChart⟩ := commonShellChart (Γ := Γ) (Q := Q) (M := M) η hne q hq ((∑ j, |u j|) * L) L
  refine ⟨D,?_⟩
  intro S h C g₀ i₀ p₀ δ Z D₀ loss law cnt unique hp hn zero data V _ _ τ ℓ v Z₀ χ A coeff inv hz ht hχ hA supp
  have nz : ℓ (τ p₀ v) ≠ 0 := by rw [coeff]; exact mul_ne_zero (Units.ne_zero _) hn
  obtain ⟨c,hc⟩ := compactRelativeGrowth τ ℓ n Z (fun p => p.val ∈ Γ) inv hz ht Z₀ χ u hχ v A hA supp p₀ nz h
    (fun g i p => p.val⁻¹ * (i.out.val⁻¹ * g) ∈ M) D₀ L (fun g i p he => (data g i p he).1)
  have bounds := applyChart S h C g₀ i₀ p₀ δ (fun p => (Z p).toAdd) c D₀ loss law cnt unique hp hn zero
    (fun g i p he => ⟨by simpa only [coeff] using hc g i p he, data g i p he⟩)
  obtain ⟨b,y,j,hj,hu,cont,small⟩ := bounds
  exact ⟨fun x g => (b g).converges x, (b y).nonzeroOpen j hj hu cont small⟩

#print axioms compactChamber
end LiuEisenstein
