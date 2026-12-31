import Mathlib
import Conjectures.Liuxiv.V1PolarizedWeilMultiplier.Weyl
import Conjectures.Liuxiv.V1PolarizedWeilMultiplier.Projective
import Conjectures.Liuxiv.V1PolarizedWeilMultiplier.FixedTrace

theorem Conjectures.Liuxiv.V1PolarizedWeilMultiplier : (∀ (k G : Type) [Field k] [Fintype k] [DecidableEq k] [Group G] (n : ℕ)
  (ψ : k → ℂˣ), (∀ a b, ψ (a + b) = ψ a * ψ b) → (∃ a, ψ a ≠ 1) →
  let X := Fin n → k
  let V := X × X
  let b := fun (x y : X) => ∑ i, x i * y i
  let c := fun (u v : V) => ψ (b u.1 v.2)
  let W : V → Matrix X X ℂ := fun u => Matrix.of fun x y =>
    if y = x + u.1 then (ψ (b x u.2) : ℂ) else 0
  ∀ (s : G →* (V ≃ₗ[k] V)) (a : G → V → ℂˣ),
    (∀ g u v, a g u * a g v * c (s g u) (s g v) = c u v * a g (u + v)) →
    (∀ g h v, a (g * h) v = a g (s h v) * a h v) →
    ∃ (U : G → Matrix.GeneralLinearGroup X ℂ) (m : G → G → ℂˣ),
      U 1 = 1 ∧
      (∀ g v, (U g).val * W v = (a g v : ℂ) • (W (s g v) * (U g).val)) ∧
      (∀ g h, (U g).val * (U h).val = (m g h : ℂ) • (U (g * h)).val) ∧
      (∀ g h l, m g h * m (g * h) l = m h l * m g (h * l)) ∧
      (∀ g h, (Fintype.card X : ℂ) * (m g h : ℂ) =
        Matrix.trace ((U g).val * (U h).val * ((U (g * h))⁻¹).val)) ∧
      ∀ g, Matrix.trace (U g).val * Matrix.trace ((U g)⁻¹).val =
        ∑ v : V, if s g v = v then (a g v : ℂ) else 0) := by
  intro k G _ _ _ _ n ψ ha hn X V b c W s a hc hm
  obtain ⟨B,hB⟩ := WeilPM.basis ψ ha hn n
  have hw : ∀ u v, W u * W v = (c u v : ℂ) • W (u+v) := WeilPM.product ψ ha
  obtain ⟨U,m,h1,hu,hM,he,hT⟩ := WeilPM.projective (W := W) B hB c
    (WeilPM.zeroOp ψ ha n) hw (fun g v => s g v)
    (by intro v; rw [map_one]; rfl)
    (by intro g h v; rw [map_mul]; rfl)
    (fun g => map_zero (s g)) (fun g => map_add (s g)) a hc hm
  exact ⟨U,m,h1,hu,hM,he,hT,fun g => WeilPM.fixedTrace (W := W) B hB (U g) (s g) (a g) (hu g)⟩
