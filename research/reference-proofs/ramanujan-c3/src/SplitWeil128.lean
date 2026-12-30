import Diagonal128
namespace ResearchSupport.Defs.Ramanujan.C3.SplitSatake
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V} (Q : LocalWD D B)
variable (φ : SL →* B.G) (u : B.G)

omit [FiniteDimensional ℂ V] in
theorem split_weil (hi : D.degree.ker ≤ Q.r.ker)
    (hc : ∀ s, Commute u (φ s))
    (hf : Q.r D.frob = u * φ (diagonal (D.half D.frob))) (w : W) :
    Q.r w = u ^ (D.degree w).toAdd * φ (diagonal (D.half w)) := by
  let k := (D.degree w).toAdd
  let i : D.degree.ker := ⟨w * (D.frob ^ k)⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow,mul_inv_eq_one]
    apply Multiplicative.toAdd.injective
    simp [D.degree_frob,k]⟩
  have h₁ : Q.r i.val = 1 := hi i.property
  have h₂ : D.half i.val = 1 := halfNorm_inertia _ _ _ i
  have hw : w = i.val * D.frob ^ k := (inv_mul_cancel_right _ _).symm
  change Q.r w = u^k * _
  rw [hw,map_mul,h₁,one_mul,map_zpow,hf,(hc _).mul_zpow,map_mul,h₂,one_mul,
    map_zpow,map_zpow,map_zpow]

omit [FiniteDimensional ℂ V] in
theorem split_upper (hi : D.degree.ker ≤ Q.r.ker)
    (hc : ∀ s, Commute u (φ s))
    (hf : Q.r D.frob = u * φ (diagonal (D.half D.frob))) (w : W) (t : ℂ) :
    Q.r w * φ (upper t) * (Q.r w)⁻¹ = φ (upper ((D.half w : ℂ)^2 * t)) := by
  rw [split_weil Q φ u hi hc hf,mul_inv_rev,← diagUpper,map_mul,map_mul,map_inv]
  rw [← mul_assoc, mul_assoc (u ^ _), mul_assoc (u ^ _),← map_inv,← map_mul,← map_mul]
  rw [((hc _).zpow_left _).eq,mul_inv_cancel_right]

#print axioms split_upper
