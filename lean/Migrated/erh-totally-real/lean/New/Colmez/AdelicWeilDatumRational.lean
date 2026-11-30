import New.Colmez.AdelicThetaDiagonal

/-!
# Rational adelic Weil data with a discriminant exist

The hypotheses `AdelicWeilDatum.IsRational` (of `theta_ratN_mul`) and `AdelicWeilDatum.HasDisc`
(of `theta_ratM_mul`) hold for the positive definite diagonal forms over a totally real field:

* `isRational_ofPair`, `hasDisc_ofPair`: the binary form `s₁ x² + s₂ z²` with totally positive
  `s₁, s₂ ∈ K^×` (dimension `2`, discriminant `-s₂/s₁`);
* `IsRational.sum`, `HasDisc.sum`: orthogonal sums (discriminants multiply).

`exists_theta_borel_invariant`: for totally positive `s₁, …, s₄` the partial theta series of the
form `s₁ x₁² + s₂ x₂² + s₃ x₃² + s₄ x₄²` (dimension four, as for a quaternion algebra
`E ⊕ E j`) is invariant under the rational upper triangular subgroup of `SL₂`: nothing in the
hypotheses of `theta_ratN_mul` and `theta_ratM_mul` is left to supply.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K] [Algebra K Ω]

/-- The positive definite binary form `σ_v(s₁) x² + σ_v(s₂) z²` at a real place. -/
def realPair (s₁ s₂ : Kˣ) (h₁ : IsTotallyPositive s₁.val) (h₂ : IsTotallyPositive s₂.val)
    (v : InfinitePlace K) : RealWeilDatum (Fin 2) where
  s := ![realEmb K v s₁, realEmb K v s₂]
  pos i := by
    fin_cases i
    · exact h₁ _
    · exact h₂ _
  m := 1
  card := by simp

namespace AdelicWeilDatum

/-- The adelic Weil datum of the binary form `s₁ x² + s₂ z²`, `s₁, s₂` totally positive. -/
def ofPosPair (s₁ s₂ : Kˣ) (h₁ : IsTotallyPositive s₁.val) (h₂ : IsTotallyPositive s₂.val) :
    AdelicWeilDatum K (Fin 2) :=
  ofPair s₁ s₂ (realPair s₁ s₂ h₁ h₂)

theorem isRational_ofPosPair (s₁ s₂ : Kˣ) (h₁ : IsTotallyPositive s₁.val)
    (h₂ : IsTotallyPositive s₂.val) : (ofPosPair s₁ s₂ h₁ h₂).IsRational ![s₁, s₂] where
  fin w i := by fin_cases i <;> rfl
  real v i := by fin_cases i <;> rfl

theorem hasDisc_ofPosPair (s₁ s₂ : Kˣ) (h₁ : IsTotallyPositive s₁.val)
    (h₂ : IsTotallyPositive s₂.val) : (ofPosPair s₁ s₂ h₁ h₂).HasDisc 1 (-(s₂ * s₁⁻¹)) where
  fin_m _ := rfl
  real_m _ := rfl
  chi _ _ := rfl
  pos φ := by
    have h : ((-1 : K) ^ 1 * ((-(s₂ * s₁⁻¹) : Kˣ) : K)) = (s₂ : K) * (s₁ : K)⁻¹ := by
      simp
    rw [h, map_mul, map_inv₀]
    exact mul_pos (h₂ φ) (inv_pos.2 (h₁ φ))

variable {n n' : Type} [Fintype n] [Fintype n'] {𝒟 : AdelicWeilDatum K n}
  {𝒟' : AdelicWeilDatum K n'}

omit [Algebra K Ω] in
theorem IsRational.sum {s : n → Kˣ} {s' : n' → Kˣ} (h : 𝒟.IsRational s) (h' : 𝒟'.IsRational s')
    (hd : ∀ w, (𝒟'.fin w).d = (𝒟.fin w).d) : (𝒟.sum 𝒟' hd).IsRational (Sum.elim s s') where
  fin w i := by
    rcases i with i | i
    · exact h.fin w i
    · exact h'.fin w i
  real v i := by
    rcases i with i | i
    · exact h.real v i
    · exact h'.real v i

omit [NumberField.IsTotallyReal K] in
theorem HasDisc.sum {m m' : ℕ} {δ δ' : Kˣ} (h : 𝒟.HasDisc m δ) (h' : 𝒟'.HasDisc m' δ')
    (hd : ∀ w, (𝒟'.fin w).d = (𝒟.fin w).d) : (𝒟.sum 𝒟' hd).HasDisc (m + m') (δ * δ') where
  fin_m w := by
    change (𝒟.fin w).m + (𝒟'.fin w).m = _
    rw [h.fin_m, h'.fin_m]
  real_m v := by
    change (𝒟.real v).m + (𝒟'.real v).m = _
    rw [h.real_m, h'.real_m]
  chi w t := by
    change (𝒟.fin w).χ t * (𝒟'.fin w).χ t = _
    rw [h.chi, h'.chi, hilbertSymbol_mul_left]
  pos φ := by
    have h1 := mul_pos (h.pos φ) (h'.pos φ)
    rw [← map_mul] at h1
    have h2 : (-1 : K) ^ (m + m') * ((δ * δ' : Kˣ) : K) =
        (-1) ^ m * (δ : K) * ((-1) ^ m' * (δ' : K)) := by
      rw [Units.val_mul, pow_add]
      ring
    rw [h2]
    exact h1

/-- **The partial theta series of a positive definite diagonal form of dimension four is
invariant under the rational upper triangular subgroup of `SL₂`**: an adelic Weil datum exists
for which `θ(n(b) g, u, Φ) = θ(g, u, Φ)` and `θ(m(a) g, u, Φ) = θ(g, u, Φ)` for all `b ∈ K`,
`a ∈ K^×`. -/
theorem exists_theta_borel_invariant (s₁ s₂ s₃ s₄ : Kˣ) (h₁ : IsTotallyPositive s₁.val)
    (h₂ : IsTotallyPositive s₂.val) (h₃ : IsTotallyPositive s₃.val)
    (h₄ : IsTotallyPositive s₄.val) :
    ∃ 𝒟 : AdelicWeilDatum K (Fin 2 ⊕ Fin 2),
      𝒟.IsRational (Sum.elim ![s₁, s₂] ![s₃, s₄]) ∧
      (∀ (b : K) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (u : Kˣ) (Φ : 𝒟.schwartz),
        𝒟.theta (ratN K b * g) u Φ = 𝒟.theta g u Φ) ∧
      ∀ (a : Kˣ) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (u : Kˣ) (Φ : 𝒟.schwartz),
        𝒟.theta (ratM K a * g) u Φ = 𝒟.theta g u Φ := by
  have hrat := (isRational_ofPosPair s₁ s₂ h₁ h₂).sum (isRational_ofPosPair s₃ s₄ h₃ h₄)
    fun _ ↦ rfl
  have hdisc := (hasDisc_ofPosPair s₁ s₂ h₁ h₂).sum (hasDisc_ofPosPair s₃ s₄ h₃ h₄) fun _ ↦ rfl
  exact ⟨_, hrat, fun b g u Φ ↦ theta_ratN_mul hrat b g u Φ,
    fun a g u Φ ↦ theta_ratM_mul hdisc a g u Φ⟩

end AdelicWeilDatum

end ERH.Colmez
