import DegreeTarget129
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
  (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))
  (z : B.G) (hc : ∀ a, Commute z a)

def correctedWD (hz : z.val ∈ B.J) (hn : ∀ a : ℤ, conjMap (z.val ^ a) Q.N = Q.N)
    (g : B.G) (hg : g.val ∈ B.J)
    (hs : End.IsSemisimple (conjMap g.val (z.val * (Q.r p.geometricFrob).val).val)) :
    LocalWD p.frame (localDual B p) where
  r := rebaseWeil g (degreeAction p z Q.r hc)
  overAction w := by
    let _ := B.groupDelta
    change B.proj (g * (z ^ (p.frame.degree w).toAdd * (show B.G from Q.r w)) * g⁻¹) = _
    rw [map_mul,map_mul,map_inv,(B.kernel g).mpr hg,map_mul,
      (B.kernel _).mpr (B.J.zpow_mem hz _),one_mul,one_mul,inv_one,mul_one]
    exact Q.overAction w
  inertiaFinite := by
    apply rebase_finite
    unfold inertiaImage
    erw [degree_inertia p Q z hc]
    exact Q.inertiaFinite
  inertiaSmooth := by
    erw [rebase_kernel,degree_inertia p Q z hc]
    exact Q.inertiaSmooth
  frobeniusSemisimple := by
    change End.IsSemisimple (conjMap g.val
      ((z ^ (p.frame.degree p.frame.frob).toAdd).val * (Q.r p.frame.frob).val).val)
    rw [p.frame.degree_frob,zpow_one]
    exact hs
  N := conjMap g.val Q.N
  tangent := TangentConjugation _ B.J g.val (B.normal _ g.property) Q.N Q.tangent
  nilpotent := by
    obtain ⟨n,h⟩ := Q.nilpotent
    exact ⟨n,by rw [← conjugate_power,h,map_zero]⟩
  covariance w := by
    apply rebase_covariance g.val (z.val ^ (p.frame.degree w).toAdd * (Q.r w).val)
    rw [← Integration.conj_mul,Q.covariance,map_smul,hn]

#print axioms correctedWD
