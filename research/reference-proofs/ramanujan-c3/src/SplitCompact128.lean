import FlipAxis128
namespace ResearchSupport.Defs.Ramanujan.C3.SplitSatake
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V} (Q : LocalWD D B)
variable (φ : SL →* B.G) (u : B.G)

theorem split_compact (op : Q.openOrbit) (hz : Q.N = 0) (hi : D.degree.ker ≤ Q.r.ker)
    (g : B.G) (hc : ∀ s, Commute u (φ s))
    (hf : Q.r D.frob = g * (u * φ (diagonal (D.half D.frob)⁻¹)) * g⁻¹)
    (hj : ∀ s, (φ s).val ∈ B.J) (ha : AlgebraicSL φ) :
    Q.r D.frob = g * u * g⁻¹ := by
  let v := g * φ reflectRoot
  let ψ := (MulAut.conj v).toMonoidHom.comp φ
  let b := MulAut.conj v u
  have e : b = g * u * g⁻¹ := by
    change g * φ reflectRoot * u * (g * φ reflectRoot)⁻¹ = _
    rw [mul_inv_rev,mul_assoc g,(hc _).eq.symm,← mul_assoc g,mul_assoc,
      ← mul_assoc (φ _),mul_inv_cancel,one_mul]
  have h (s) : Commute b (ψ s) := (hc s).map (MulAut.conj v)
  have hr : Q.r D.frob = b * ψ (diagonal (D.half D.frob)) := by
    rw [hf,e,← flip_axis,map_mul,map_mul,map_inv]
    change _ = _ * (g * φ reflectRoot * _ * (g * φ reflectRoot)⁻¹)
    group
  have hψ (s) : (ψ s).val ∈ B.J := B.normal v.val v.property _ (hj s)
  have hd := kill_triple Q ψ b op hz hi h hr hψ (conjugate_alg φ v ha)
  rw [hr,hd,mul_one,e]

#print axioms split_compact
