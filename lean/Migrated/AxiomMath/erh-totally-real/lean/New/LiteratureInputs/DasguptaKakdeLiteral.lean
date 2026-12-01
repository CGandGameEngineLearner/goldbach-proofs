import New.LiteratureInputs.BrumerStarkTheta
import New.LiteratureInputs.FullDualAction
import New.Congruences.FirstOrder.LayerFieldCM
import New.Congruences.FirstOrder.DyadicSmoothness

/-! # Dasgupta–Kakde, Theorem 1.3, on the original smoothed layer

The source is the full contragredient Q/Z-dual of the divisor ray class group.
The minus part is formed by extending scalars to Z[1/2][G]/(1+c).
The analytic depletion contains all real places and all primes over the
coefficient prime. The smoothing contributes all primes above D.q to the
ray modulus. The declaration of the paper input below is a proposition.
-/

noncomputable section
open NumberField New New.OddPart New.OddPart.SelmerLayer New.BrumerStark
open New.OddPart.RitterWeiss.Tate
open scoped MonoidAlgebra TensorProduct

namespace ERH.LiteratureInputs

variable {ℓ b : ℕ} [ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω]
attribute [local instance] layerBaseAlgebra ribetLayerCommGroup

local notation "F" => maximalRealSubfield E
local notation "H" => layerField ℓ E b
local notation "G" => RibetLayerGroup ℓ E b

/-- Clᵀ(H) in DK §1. The finite splitting set is empty. -/
abbrev DKRayClass (q : FinPlace F) :=
  divisorsOff H (layerPlacesAbove ℓ E b q) ⧸ principalDivisors H (layerPlacesAbove ℓ E b q)

/-- The full Pontryagin dual, including its 2-primary part. -/
abbrev DKRayDual (q : FinPlace F) := DKRayClass (ℓ := ℓ) (b := b) q →+ QZ

private theorem smoothingStable (q : FinPlace F) (g : G) :
    ∀ w, w ∈ layerPlacesAbove ℓ E b q ↔ w.comap g.toRingEquiv.toRingHom ∈ layerPlacesAbove ℓ E b q := by
  obtain ⟨a, ε, rfl⟩ := exists_layerAction b g
  exact layerPlacesAbove_stable_twist b a ε q

private abbrev rayAut (q : FinPlace F) (g : G) :=
  brumerStarkRayClassAut g.toRingEquiv (smoothingStable q g)

private theorem rayAut_one (q : FinPlace F) (x : DKRayClass (ℓ := ℓ) (b := b) q) :
    rayAut q (1 : G) x = x := by
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change rayAut q (1 : G) (QuotientAddGroup.mk d) = QuotientAddGroup.mk d
  rw [rayAut, brumerStarkRayClassAut_mk]
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  have he : (1 : G).toRingEquiv = (1 : H ≃+* H) := RingEquiv.ext fun _ ↦ rfl
  change divAct (1 : G).toRingEquiv d.val w = d.val w
  rw [he]
  simpa only [primeAct_one] using divAct_apply (1 : H ≃+* H) d.val w

private theorem rayAut_mul (q : FinPlace F) (g h : G) (x : DKRayClass (ℓ := ℓ) (b := b) q) :
    rayAut q (g * h) x = rayAut q g (rayAut q h x) := by
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change rayAut q (g * h) (QuotientAddGroup.mk d) = rayAut q g (rayAut q h (QuotientAddGroup.mk d))
  simp only [rayAut, brumerStarkRayClassAut_mk]
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  obtain ⟨v,rfl⟩ := (primeAct (g.toRingEquiv * h.toRingEquiv)).surjective w
  change divAct (g.toRingEquiv * h.toRingEquiv) d.val _ = divAct g.toRingEquiv (divAct h.toRingEquiv d.val) _
  rw [divAct_apply, primeAct_mul, divAct_apply, divAct_apply]

/-- The integral Galois action of DK §1.1, before imposing the minus relation. -/
def dkRayDualRepresentation (q : FinPlace F) : Representation ℤ G (DKRayDual (ℓ := ℓ) (b := b) q) where
  toFun g := (AddMonoidHom.mk' (fun f : DKRayDual (ℓ := ℓ) (b := b) q ↦
    f.comp (rayAut q g⁻¹).toAddMonoidHom) (fun _ _ ↦ rfl)).toIntLinearMap
  map_one' := by
    ext f x
    change f (rayAut q (1 : G)⁻¹ x) = f x
    rw [inv_one, rayAut_one]
  map_mul' g h := by
    ext f x
    change f (rayAut q (g * h)⁻¹ x) = f (rayAut q h⁻¹ (rayAut q g⁻¹ x))
    rw [mul_inv_rev, rayAut_mul]

/-- Precomposition with the canonical idèle-to-divisor quotient identification. -/
def dkRayDualIdelicEquiv (q : FinPlace F) : DKRayDual (ℓ := ℓ) (b := b) q ≃+
    (Additive (IdeleRayClassGroup H ∅ (layerPlacesAbove ℓ E b q)) →+ QZ) where
  toFun f := f.comp (ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b q)).toAddMonoidHom
  invFun f := f.comp (ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b q)).symm.toAddMonoidHom
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' _ _ := rfl

/-- The action is contragredient for each actual finite-layer automorphism,
including its complex-conjugation component. Specify the lift of the inverse. -/
theorem dkRayDualIdelicEquiv_apply_inverse (q : FinPlace F) (g : G) (a : Gal(Ω/E)) (ε : Bool)
    (inverse : layerAction (ℓ := ℓ) b a ε = g⁻¹) (f : DKRayDual (ℓ := ℓ) (b := b) q)
    (x : Additive (IdeleRayClassGroup H ∅ (layerPlacesAbove ℓ E b q))) :
    dkRayDualIdelicEquiv q (dkRayDualRepresentation q g f) x =
      dkRayDualIdelicEquiv q f ((twistRayClassAut b a ε (empty_stable_twist b a ε)
        (layerPlacesAbove_stable_twist b a ε q)).toAdditive x) := by
  let e := ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove (ℓ := ℓ) (E := E) b q)
  change f (rayAut q g⁻¹ (e x)) = f (e _)
  rw [← inverse]
  exact congrArg f (ideleRayClassGroupEmptyEquivBrumerStark_twistRayClassAut
    a ε _ (layerPlacesAbove_stable_twist b a ε q) x).symm

/-- Restricting the paper action to a cyclotomic lift on an anti-invariant
character gives the already constructed action on the idèlic Pontryagin dual. -/
theorem dkRayDualIdelicEquiv_cyclic (q : FinPlace F) (a : Gal(Ω/E))
    (x : layerRayPontryaginMinus (ℓ := ℓ) (b := b) q) :
    dkRayDualIdelicEquiv q (dkRayDualRepresentation q (layerAction b a false)
      ((dkRayDualIdelicEquiv q).symm x.val)) =
      (fullRayDualCyclicRepresentation (b := b) q
        ((cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ^b)).rangeRestrict a) x).val := by
  let e := ERHLiteratureInputs.layerQuotientEquivRange ℓ E b
  have inverse : layerAction (ℓ := ℓ) b a⁻¹ false = (layerAction b a false)⁻¹ := by
    apply mul_eq_one_iff_eq_inv.mp
    rw [← layerAction_mul b a⁻¹ a false false, inv_mul_cancel]
    exact layerAction_one_false
  have label : (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ^b)).rangeRestrict a =
      e (QuotientGroup.mk a) := rfl
  apply AddMonoidHom.ext
  intro y
  rw [dkRayDualIdelicEquiv_apply_inverse q _ a⁻¹ false inverse, AddEquiv.apply_symm_apply]
  change _ = (fullRayDualLayerRepresentation (b := b) q
    (e.symm ((cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ^b)).rangeRestrict a)) x).val y
  rw [label, e.symm_apply_apply]
  rfl

open New.OddPart.SelmerLayer.LayerRibetDatum in
/-- The field and congruence conditions of DK §1 on the indicated sets.
The finite part of S contains the ramified places, the finite q lies outside S,
and the only torsion element congruent to one at every prime over q is one. -/
theorem dkLayerAdmissible [HasUnitSubStar E]
    (D : LayerRibetDatum (p := ℓ) (E := E) (b := b)) :
    IsTotallyReal F ∧ IsCMField H ∧ IsAbelianGalois F H ∧
    (∀ (φ : H →+* ℂ) (x : H), φ (layerConjugation ℓ E b x) = star (φ x)) ∧
    D.q ∉ layerPrimesOver ℓ E ∧
    (∀ v ∉ layerPrimesOver ℓ E, ∀ A : ClosurePlace, IsPlaceOver A v →
      ∀ τ ∈ inertiaGroup Gal(Ω/F) A, ∀ x : H, τ (x : Ω) = (x : Ω)) ∧
    (∀ u : BrumerStark.smoothUnits H (layerPlacesAbove ℓ E b D.q), ∀ n : ℕ, 0 < n → u ^ n = 1 → u = 1) := by
  refine ⟨inferInstance, isCMField_layerField b, isAbelianGalois_layer_over_real b,
    layerField_embedding_conj b, fun h ↦ D.away ((mem_layerPrimesOver_iff _).mp h), ?_, ?_⟩
  · intro v hv A hA τ hτ
    exact inertiaGroup_fixes_layerField_of_not_dvd_prime b
      (fun h ↦ hv ((mem_layerPrimesOver_iff _).mpr h)) hA hτ
  · exact smoothUnits_torsionFree_above_prime D.relative
      (fun h ↦ Units.ne_zero D.frob.2 (D.sign_frob.trans h)) D.large

/-- DK Theorem 1.3, equation (6), specialized to one admissible odd stage.
The coefficient ring inverts two, then kills 1+c on the full integral dual. -/
def DK13LayerStatement [Fact (ℓ ≠ 2)] [HasUnitSubStar E]
    (D : LayerRibetDatum (p := ℓ) (E := E) (b := b)) : Prop := by
  let K := Localization.Away (2 : ℤ)
  let R := minusGroupRing K G (layerConjugation ℓ E b)
  letI : Algebra ℤ[G] R := minusScalarAlgebra K _
  let V := (dkRayDualRepresentation (ℓ := ℓ) (b := b) D.q).asModule
  letI : Finite (DKRayClass (ℓ := ℓ) (b := b) D.q) :=
    finite_brumerStark_rayClassGroup (finite_layerPlacesAbove b D.q)
  letI : Finite V := Finite.of_equiv _ (dkRayDualRepresentation D.q).asModuleEquiv.toEquiv.symm
  letI : Module.Finite ℤ[G] V := Module.Finite.of_finite
  exact algebraMap ℤ[G] R (groupRingInvolution ℤ G (dkClassWord D)) ∈ New.Selmer.fitt R (R ⊗[ℤ[G]] V)

end ERH.LiteratureInputs
