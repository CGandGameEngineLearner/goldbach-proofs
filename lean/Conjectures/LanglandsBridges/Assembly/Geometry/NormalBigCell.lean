import Conjectures.LanglandsBridges.Assembly.Geometry.PrimeParity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace LiuRoot
variable {Y X S : Scheme.{0}} {I : Type} {U : I → X.Opens}
attribute [local instance] ne_inf
theorem big_frame [IsIntegral Y] (D : Square U) (p : Y ⟶ X)
    (normal : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x))
    {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (W : Y.Opens) [Nonempty W] (hw : IsAffineOpen W)
    (e : Γ(Y,W) ≃+* MvPolynomial (Fin n) K) : TrivialFrame D p := by
  have cover (x : Y) : ∃ i, x ∈ p ⁻¹ᵁ U i := by
    have h : x ∈ (⨆ i, p ⁻¹ᵁ U i) := by rw [cov D.cover p]; trivial
    simpa using h
  obtain ⟨k,hk⟩ := cover (genericPoint Y)
  have nk : Nonempty (p ⁻¹ᵁ U k) := ⟨⟨_,hk⟩⟩
  have hf := functionField_isFractionRing_of_isAffineOpen Y W hw
  have hu : UniqueFactorizationMonoid Γ(Y,W) :=
    e.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have hq := (D.units k).2.map (gp p (U k))
  obtain ⟨r,hr⟩ := local_even_square _ hq.ne_zero (polynomial_square e) (by
    intro l hl
    let P : PrimeSpectrum Γ(Y,W) := ⟨Ideal.span {l},(Ideal.span_singleton_prime hl.ne_zero).mpr hl⟩
    obtain ⟨j,hj⟩ := cover (hw.fromSpec P)
    have nj : Nonempty (p ⁻¹ᵁ U j) := ⟨⟨_,hj⟩⟩
    obtain ⟨u,v,ha,hb,h⟩ := at_prime_unit hw P _ hj _ ((D.units j).2.map (p.app _).hom)
    refine ⟨gp p (U k ⊓ U j) (D.d k j),u,v,fun a => ha (Ideal.mem_span_singleton.mpr a),
      fun b => hb (Ideal.mem_span_singleton.mpr b),?_⟩
    rw [gen_sq D p k j,mul_assoc]
    exact congrArg (_ * ·) h)
  exact generic_frame D p normal k r hr

def RationalFiber (Y : Scheme.{0}) (K : Type) [Field K] : Prop :=
  IsIntegral Y ∧ (∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x)) ∧
  ∃ (W : Y.Opens) (n : ℕ), Nonempty W ∧ IsAffineOpen W ∧
    Nonempty (Γ(Y,W) ≃+* MvPolynomial (Fin n) K)

theorem rational_frame (D : Square U) (p : Y ⟶ X) {K : Type} [Field K] [IsAlgClosed K]
    (h : RationalFiber Y K) : TrivialFrame D p := by
  obtain ⟨hy,hn,W,n,hw,ha,⟨e⟩⟩ := h
  exact big_frame D p hn W ha e

theorem proper_big_cell {D : Square U} (f : X ⟶ S) [IsProper f] (b : S ⟶ X) (hb : b ≫ f = 𝟙 S)
    (z : Root D b) (a : S ⟶ Spec (.of ℂ))
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      RationalFiber (pullback f s) K) :
    ∃! y : Root D (𝟙 X), Over y b z := by
  apply proper_root f b hb z a
  intro K _ _ s
  have hi := (h K s).1
  exact ⟨inferInstance,inferInstance,rational_frame D _ (h K s)⟩

end LiuRoot
#print axioms LiuRoot.proper_big_cell
