import Conjectures.LanglandsBridges.Assembly.DegreeLength

namespace LiuEisenstein
variable {G : Type} [Group G] [TopologicalSpace G] {Γ M Q : Subgroup G} {n : ℕ}

/-- Only scalar degree estimates are needed for the common analytic chamber.
The direction and both uniform slopes are selected from the character matrix,
independently of the eventual seed and of all right translates. -/
theorem degreeChamber {r : ℕ} (W : Matrix (Fin r) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin r) ℝ) (left : E * W = 1) (z : Fin n → ℝ)
    (witness : (∑ j, ∑ i, W j i * z i) ≠ 0) (u : Fin n → ℝ)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ D : Chart n, ∀ (S : LeviSection D Γ M Q)
      (h : Cosets Γ Q → ℕ) (C : ℕ) (g₀ : G) (i₀ : Cosets Γ Q)
      (p₀ : Q) (δ : Q → ℂˣ) (Z : Q →* Multiplicative (Fin n → ℤ))
      (A₀ : G → ℝ) (loss : G → ℕ),
      let deg := fun p j => ∑ l, W j l * (((Z p).toAdd l - (Z p₀).toAdd l : ℤ) : ℝ)
      (∀ x p, (S.twist x (S.proj p) : ℂ) = (δ p : ℂ) * ∏ j, x.val j ^ (Z p).toAdd j) →
      (∀ k, Set.Finite {i | h i = k} ∧ Set.ncard {i | h i = k} ≤ C * q ^ k) →
      (∀ i, h i = 0 ↔ i = i₀) → p₀.val⁻¹ * (i₀.out.val⁻¹ * g₀) ∈ M →
      S.φ (S.proj p₀) ≠ 0 → loss g₀ = 0 →
      (∀ g, 0 ≤ A₀ g) →
      (∀ g (i : Cosets Γ Q) (p : Q), p.val⁻¹ * (i.out.val⁻¹ * g) ∈ M →
        (∀ j, deg p j ≤ A₀ g) ∧
        -(∑ j, deg p j) ≤ (h i : ℝ) + A₀ g ∧
        (h i : ℝ)/2 - loss g ≤ -(∑ j, deg p j)) →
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
  let L := ∑ i, ∑ j, |E i j|
  obtain ⟨D,applyChart⟩ := compactChamber (Γ := Γ) (Q := Q) (M := M)
    (fun i => -(∑ j, W j i)) u (directionFromValue W z witness) q hq L
  refine ⟨D,?_⟩
  intro S h C g₀ i₀ p₀ δ Z A₀ loss deg law cnt unique hp hn zero hA data
  apply applyChart S h C g₀ i₀ p₀ δ Z (fun g => L * (((r : ℝ) + 1) * A₀ g)) loss law cnt unique hp hn zero
  intro g i p he
  obtain ⟨hi,lo,sl⟩ := data g i p he
  obtain ⟨len,dir⟩ := lengthFromTotal W E left
    (fun l => (((Z p).toAdd l - (Z p₀).toAdd l : ℤ) : ℝ)) (deg p) (fun _ => rfl)
    (h i : ℝ) (A₀ g) (by positivity) (hA g) hi lo
  exact ⟨len,sl.trans_eq dir.symm⟩

#print axioms degreeChamber
end LiuEisenstein
