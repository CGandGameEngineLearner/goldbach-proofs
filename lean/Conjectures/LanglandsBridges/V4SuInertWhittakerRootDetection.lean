import Conjectures.LanglandsBridges.V4SuInertWhittakerRootDetection.Root
import Conjectures.LanglandsBridges.V4SuInertWhittakerRootDetection.Finish

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V4SuInertWhittakerRootDetection : (by
  classical
  exact
    ∀ (E : Type) [Field E] (O : ValuationSubring E) (σ : E ≃+* E)
      (ϖ : Eˣ) (ψ : E → ℂˣ) (n : ℕ),
    let G := (Matrix (Fin n) (Fin n) E)ˣ
    let J := Matrix.of fun i j : Fin n =>
      if i.val + j.val + 1 = n then (-1 : E) ^ i.val else 0
    let U := fun g : G => (g.val.map σ).transpose * J * g.val = J
    let K := fun k : G => U k ∧ ∀ i j, k.val i j ∈ O ∧ (k⁻¹).val i j ∈ O
    let N := fun u : G => U u ∧ (∀ i j, j < i → u.val i j = 0) ∧ ∀ i, u.val i i = 1
    let θ := fun u : G => ψ (∑ i : Fin n, ∑ j : Fin n,
      if i.val + 1 = j.val then u.val i j else 0)
    let diag := fun (a : Fin n → ℤ) (d : G) =>
      (∀ i, a i.rev = -a i) ∧ d.val = Matrix.diagonal (fun i => ((ϖ ^ a i : Eˣ) : E))
    3 ≤ n → Function.Involutive σ → (∀ x ∈ O, σ x ∈ O) → σ ϖ.val = ϖ.val →
    (∃ c ∈ O, c + σ c = 1) →
    (∀ a : ℤ, ((ϖ ^ a : Eˣ) : E) ∈ O ↔ 0 ≤ a) →
    (∀ x y, ψ (x + y) = ψ x * ψ y) →
    (∀ x : E, σ x = x → ((∀ t ∈ O, σ t = t → ψ (x*t) = 1) ↔ x ∈ O)) →
    (∀ (a : Fin n → ℤ) (d : G), diag a d → ¬ Antitone a →
      ∃ u : G, N u ∧ θ u ≠ 1 ∧ K (d⁻¹ * u * d)) ∧
    ((∀ g : G, U g → ∃ (a : Fin n → ℤ) (d u k : G),
      diag a d ∧ N u ∧ K k ∧ g = u * d * k) →
      ∀ W : G → ℂ,
      (∀ u g k : G, N u → U g → K k → W (u * g * k) = (θ u : ℂ) * W g) →
      (∀ (a : Fin n → ℤ) (d : G), diag a d → Antitone a →
        ∃ (m : ℕ) (k : Fin m → G) (c : ℂ), 0 < m ∧ (∀ i, K (k i)) ∧
          (∃ i, k i = 1) ∧ (∀ g : G, U g → (∑ i, W (g * k i * d)) = c * W g)) →
      (∀ (a : Fin n → ℤ) (d : G), diag a d → W d ≠ 0 → Antitone a) ∧
      (W 1 = 0 ↔ (∀ g : G, U g → W g = 0)))) := by
  classical
  intro E _ O σ ϖ ψ n G J U K N θ diag hn hinv hO hϖ hc hv hadd hψ
  have hr := SU.root E O σ ϖ ψ n hn hinv hO hϖ hc hv hadd hψ
  exact ⟨hr,SU.finish E O σ ϖ ψ n hn hinv hO hϖ hc hv hadd hψ hr⟩
