import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity
import Conjectures.LanglandsBridges.V4SlAdelicRationalFourierDuality
import Conjectures.LanglandsBridges.V4SlGlobalCharacterConductorIdele

namespace LiuSlLink
open Conjectures.LanglandsBridges ResearchSupport.Defs.Ramanujan
set_option maxHeartbeats 1500000

/-- Nonvanishing for the actual global adeles in Liu v4, Prop. 5.5(b).
Only the representation, smoothness, rational invariance and vanishing
constant terms remain on the automorphic side. -/
theorem adelicGenericity :
  (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F],
    let A := Adeles F
    (∃ ψ : A → ℂˣ, Continuous ψ ∧ (∀ x y, ψ (x+y) = ψ x * ψ y) ∧
      (∀ a, ψ (globalDiagonal (F := F) k a) = 1) ∧ ∃ x, ψ x ≠ 1) ∧
    ∀ (p n : ℕ) [Fact p.Prime] [CharP F p] (V : Type) [AddCommGroup V] [Module ℂ V],
    let M := Matrix (Fin n) (Fin n) A
    let G := Mˣ
    let j := globalDiagonal (F := F) k
    let rat := fun g : G => ∀ i h, g.val i h ∈ Set.range j
    let N := fun g : G => ∀ i h, h ≤ i → g.val i h = (1 : M) i h
    let R := fun (r : ℕ) (g : G) => ∀ i h : Fin n,
      (r ≤ i.val ∨ h.val < r) → g.val i h = (1 : M) i h
    let avg := fun (H : G → Prop) (μ : (G → ℂ) →ₗ[ℂ] ℂ) =>
      μ (fun _ => 1) = 1 ∧ (∀ f, (∀ g, H g → f g = 0) → μ f = 0) ∧
      (∀ u, H u → ∀ f, μ (fun x => f (x*u)) = μ f)
    ∀ (ψ : A → ℂˣ) (π : Representation ℂ G V) (e : V →ₗ[ℂ] ℂ),
    let θ := fun u : G => ψ (∑ i : Fin n, ∑ h : Fin n,
      if i.val + 1 = h.val then u.val i h else 0)
    2 ≤ n → Continuous ψ → (∀ x y, ψ (x+y) = ψ x * ψ y) →
    (∀ a, ψ (j a) = 1) → (∃ x, ψ x ≠ 1) →
    (∀ v : V, ∃ B : Set M, IsOpen B ∧ 1 ∈ B ∧ ∀ u : G, N u → u.val ∈ B → π u v = v) →
    e ≠ 0 → (∀ g, rat g → ∀ v, e (π g v) = e v) →
    (∀ r : ℕ, 0 < r → r < n → ∃ μ, avg (R r) μ ∧ ∀ v, μ (fun u => e (π u v)) = 0) →
    ∃ L : V →ₗ[ℂ] ℂ, L ≠ 0 ∧ (∀ u, N u → ∀ v, L (π u v) = (θ u : ℂ) * L v) ∧
      (∃ μ, avg N μ) ∧
      ∀ μ, avg N μ → ∀ v, L v = μ (fun u => ((θ u)⁻¹ : ℂˣ).val * e (π u v))) := by
  classical
  intro k F _ _ _ _ _ A
  constructor
  · obtain ⟨d,hd,h,_⟩ := V4SlGlobalCharacterConductorIdele k F
    have e : d = globalDiagonal (F := F) k := by
      apply RingHom.ext
      intro x
      apply RestrictedProduct.ext
      exact fun v => hd x v
    subst d
    exact h
  intro p n _ _ V _ _ M G j rat N R avg ψ π e θ hn hc ha hrat hne hs he hq cusp
  have dual := V4SlAdelicRationalFourierDuality k F j ψ (fun _ _ => rfl) hc ha hrat hne
  letI : Algebra F A := j.toAlgebra
  obtain ⟨x,hx⟩ := hne
  have : Nontrivial A := ⟨x, 0, by intro h; apply hx; rw [h, ← map_zero j]; exact hrat 0⟩
  exact V4SlAdelicMirabolicGenericity p n F A V ψ π e hn
    (GRPeriods.additive_compact_cover (F := F) k) dual.1 ha dual.2.1 hs he hq cusp

#print axioms adelicGenericity
end LiuSlLink
