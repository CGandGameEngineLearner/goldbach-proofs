import ModelProduct136
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

namespace ModelSpace
open Reynolds
variable {X : Type} [TopologicalSpace X] [TopologicalSpace B.G]
  (K : Set B.G) (j : X → SL →* B.G)
variable (a : valid K j)

structure Family (K : Set B.G) (j : X → SL →* B.G) where
  compact : IsCompact K
  cont : ∀ s, Continuous fun x => j x s
  fibers : ∀ w, IsClosed {g : B.G | B.proj g = B.action w}
  coeff : ∀ l : Dual ℂ (End ℂ (Fin m → ℂ)), Continuous (fun g : B.G => l g.val.val)
  N : X → End ℂ (Fin m → ℂ)
  tangent : ∀ x, Tangent B.J (N x)
  exp : ∀ x, ∃ n : ℕ, 2 ≤ n ∧ (N x)^n = 0 ∧
    ∀ t, (j x (Integration.upper t)).val.val = truncated n (N x) t
  inside : ∀ x s, (j x s).val ∈ B.J
  alg : ∀ x (v : Fin m → ℂ) (l : Dual ℂ (Fin m → ℂ)), ∃ p : Poly, ∀ s,
    l ((j x s).val.val v) = MvPolynomial.eval (entries s) p

variable (H : Family K j)
include H in
theorem product_bound : BoundedWeil (B := B) (product K j a) := by
  intro v l
  have hc : Continuous (fun g : B.G => ‖l (g.val.val v)‖) :=
    (H.coeff (l.comp (LinearMap.applyₗ (R := ℂ) v))).norm
  obtain ⟨c,h⟩ := H.compact.bddAbove_image hc.continuousOn
  refine ⟨c,fun w => ?_⟩
  rw [left_value]
  exact h ⟨_,(a.val.2 w).property,rfl⟩

def slice (D : WeilFrame W) : BoundedSlice D B :=
  have he : ∃ n : ℕ, 2 ≤ n ∧ H.N a.val.1 ^ n = 0 ∧
      ∀ t, wdValue (product K j a) (1,Integration.upper t) = truncated n (H.N a.val.1) t := by
    obtain ⟨n,hn,hz,h⟩ := H.exp a.val.1
    refine ⟨n,hn,hz,fun t => ?_⟩
    change (product K j a (1,Integration.upper t)).val.val = _
    rw [right_value,h]
  { r := (product K j a).comp ((MonoidHom.id W).prod (diagonal.comp D.half))
    overAction := by
      intro w
      let _ := B.groupDelta
      change B.proj ((a.val.2 w).val * j a.val.1 (diagonal (D.half w))) = _
      rw [map_mul,(B.kernel _).mpr (H.inside _ _),mul_one]
      exact a.property.2.2.1 w
    N := H.N a.val.1
    tangent := H.tangent _
    covariance := fun w => upper_cov (product K j a) (H.N a.val.1) he w (D.half w)
    φ := product K j a
    realizes := ⟨fun _ => rfl, he⟩
    inside := fun s => by rw [right_value]; exact H.inside _ _
    algebraic := by
      intro v l
      obtain ⟨p,h⟩ := H.alg a.val.1 v l
      exact ⟨p,fun s => by rw [right_value];exact h s⟩
    bounded := product_bound K j a H }

#print axioms slice
