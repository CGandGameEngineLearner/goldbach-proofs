import CompactConsequence136
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

variable [TopologicalSpace (End ℂ (Fin m → ℂ))ˣ] (hc : ∀ l : Dual ℂ (End ℂ (Fin m → ℂ)), Continuous fun u : (End ℂ (Fin m → ℂ))ˣ => l u.val)
include hc in
theorem closed_neutral (B : DualFrame W (Fin m → ℂ)) : IsClosed (B.J : Set (End ℂ (Fin m → ℂ))ˣ) := by
  have h : (B.J : Set (End ℂ (Fin m → ℂ))ˣ) = {u | ∀ p : MatrixTest (Fin m → ℂ), Vanishes B.J p → test p u.val = 0} :=
    Set.ext fun u => ⟨fun hu p hp => hp u hu,B.closed u⟩
  rw [h]
  apply ModelSpace.closed_all
  intro p
  by_cases hp : Vanishes B.J p
  · simp only [hp,true_implies]
    exact isClosed_eq ((MvPolynomial.continuous_eval p).comp (continuous_pi hc)) continuous_const
  simp [hp]

include hc in
theorem closed_fiber [IsTopologicalGroup (End ℂ (Fin m → ℂ))ˣ] (B : DualFrame W (Fin m → ℂ)) (w : W) :
    IsClosed {g : B.G | B.proj g = B.action w} := by
  let _ := B.groupDelta
  by_cases h : ∃ x : B.G, B.proj x = B.action w
  · obtain ⟨x,hx⟩ := h
    have e : {g : B.G | B.proj g = B.action w} =
        (fun g : B.G => g.val * x.val⁻¹) ⁻¹' (B.J : Set (End ℂ (Fin m → ℂ))ˣ) := by
      ext g
      change B.proj g = B.action w ↔ (g*x⁻¹).val ∈ B.J
      rw [← B.kernel,map_mul,map_inv,mul_inv_eq_one,hx]
    rw [e]
    exact (closed_neutral hc B).preimage (continuous_subtype_val.mul continuous_const)
  push Not at h
  simp [h]

#print axioms closed_fiber
