import New.Derivatives.Vacuum.MarkedCMConjugation
import New.Derivatives.Divisibility.TateDivisionPairing

/-! # The idelic diagram on the marked CM fibres

The geometric ray class is read with the inverse of the frame idele.
The finite Weil pairings determine its Rosati norm. Together they give
one global scalar realizing the reflex norm in the actual torsion
diagram, simultaneously at every division level. -/

noncomputable section
set_option maxHeartbeats 100000
open CategoryTheory AlgebraicGeometry NumberField New New.Space New.Variety
namespace New
open stdLattice Matrix
variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- The signed geometric commutator on rational lifts of the two marked
division classes. Its order of arguments is that of the theta dictionary. -/
theorem ratPhase_eq_markedDivisionPair {N : ℕ} (hN : N ≠ 0) (x y : Ô E) (γ η : Unit → E)
    (hx : torsionClass (finiteImage γ) = torsionClass (fun _ : Unit ↦ (isUnit_natCast_finAdele hN).unit.inv * x.val))
    (hy : torsionClass (finiteImage η) = torsionClass (fun _ : Unit ↦ (isUnit_natCast_finAdele hN).unit.inv * y.val)) :
    ratPhase ((N : E) • η) γ = markedDivisionPair E N hN x y := by
  let n := (isUnit_natCast_finAdele (E := E) hN).unit
  let a : Ô E := ⟨_,torsionClass_eq_iff.mp hx ()⟩
  let b : Ô E := ⟨_,torsionClass_eq_iff.mp hy ()⟩
  have hγ : finiteImage γ () = n.inv * x.val + a.val := by
    change _ = _ + (finiteImage γ () - _)
    abel
  have hη : finiteImage η () = n.inv * y.val + b.val := by
    change _ = _ + (finiteImage η () - _)
    abel
  have hn : star n = n := Units.ext (star_natCast N)
  have hni : star n.inv = n.inv := congrArg Units.val (show star n⁻¹ = n⁻¹ by rw [star_inv,hn])
  let d := star x.val * b.val + star a.val * y.val + (N : 𝔸f E) * star a.val * b.val
  have hd : d ∈ Ô E := add_mem (add_mem (mul_mem (star_mem_Ô x.prop) b.prop)
    (mul_mem (star_mem_Ô a.prop) y.prop)) (mul_mem (mul_mem (N : Ô E).property (star_mem_Ô a.prop)) b.prop)
  have H : star (finiteImage γ ()) * (n.val * finiteImage η ()) =
      n.inv * star x.val * y.val + d := by
    rw [hγ,hη,star_add,star_mul',hni]
    change _ = _ + (star x.val * b.val + star a.val * y.val + n.val * star a.val * b.val)
    linear_combination (norm := ring) (n.inv * star x.val * y.val + star x.val * b.val + star a.val * y.val) * n.val_inv
  rw [ratPhase_eq]
  simp only [dotProduct,Fintype.sum_unique,Pi.star_apply,finiteImage_smul_apply,map_natCast]
  change selfDualAddChar E (star (finiteImage γ ()) * (n.val * finiteImage η ())) = _
  rw [H,AddChar.map_add_eq_mul,selfDualAddChar_eq_one_of_mem hd,mul_one]
  rfl

end New
namespace ERH.VacuumDescent.CubicalFibreModel
variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] [Algebra E Ω]
    {η : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))} [ModuleObj (𝓞 E) M.group]
local instance : Algebra (CMType.reflexField E) Ω := CMType.tateReflexAlgebra E

/-- After the prime-ideal and finite Weil-pairing comparisons, a fixed Artin
preimage determines the unique rational correction on every marked division
point of the given pair of uniformisations. -/
theorem existsUnique_reflexScalar_on_markedTorsion
    (σ : ℂ ≃+* ℂ) (hσ : ∀ x : CMType.reflexField E, σ (x.val : ℂ) = (x.val : ℂ))
    (j : E →ₐ[ℚ] galoisClosureC E) (s : (𝔸f (CMType.reflexField E))ˣ)
    (hs : artinMap Gal(Ω/(CMType.reflexField E)) s = CMType.tateRestrictReflex E σ hσ)
    {pe : PlaceEmbedding E} [W : WeilData (WithPlaceEmbedding E pe)] (C : GeometricFibreChart η M E)
    (D : GeometricFibreChart (σ.toRingHom.comp η) M (WithPlaceEmbedding E pe))
    (hC : C.IsCMMarked) (hD : D.IsCMMarked)
    (ray : ∀ (N : ℕ) [NeZero N], QuotientGroup.mk
      (markedPairFrame pe (existsUnique_conjugateTorsionUnit σ C D hC hD).choose)⁻¹ =
        CMType.reflexArithmeticClass E j N (CMType.tateRestrictReflex E σ hσ))
    (pairing : let a := (existsUnique_conjugateTorsionUnit σ C D hC hD).choose
      ∀ (N : ℕ) (hN : N ≠ 0) (r : 𝓞 E),
        σ (markedDivisionPair E N hN 1 (algebraMap (𝓞 E) (Ô E) r)) =
          markedDivisionPair (WithPlaceEmbedding E pe) N hN a.val (a.val * algebraMap (𝓞 E) (Ô E) r)) :
    let f := s.map (CMType.reflexFiniteNorm E j)
    ∃! q : Eˣ, ∀ y : Unit → 𝔸f E,
      specMap σ.toRingHom ≫ (markedTorsionPoint C.uniformization C.lattice_eq
        (torsionClass ((WeilData.α (E := E)).inv • y))).left =
      (markedTorsionPoint D.uniformization D.lattice_eq
        (torsionClass ((show 𝔸f E from W.α.inv) • ((principalIdele q * f).val • y)))).left := by
  intro f
  let a := (existsUnique_conjugateTorsionUnit σ C D hC hD).choose
  let b := markedPairFrame pe a
  let β : (𝔸f E)ˣ := W.α
  obtain ⟨q,hq,uniq⟩ := CMType.existsUnique_markedPairFrame_reflex j σ hσ s hs pe a ray pairing
  have hb (y : Unit → 𝔸f E) :
      specMap σ.toRingHom ≫ (markedTorsionPoint C.uniformization C.lattice_eq
        (torsionClass ((WeilData.α (E := E)).inv • y))).left =
      (markedTorsionPoint D.uniformization D.lattice_eq
        (torsionClass ((show 𝔸f E from W.α.inv) • (b.val • y)))).left := by
    have he : (show 𝔸f E from W.α.inv) * b.val = a.val.val * (WeilData.α (E := E)).inv := by
      change β.inv * (β.val * a.val.val * (WeilData.α (E := E)).inv) = _
      rw [← mul_assoc,← mul_assoc,β.inv_val,one_mul]
    rw [← mul_smul,he,mul_smul]
    exact (existsUnique_conjugateTorsionUnit σ C D hC hD).choose_spec.1 _
  refine ⟨q,fun y ↦ ?_,fun r hr ↦ ?_⟩
  · rw [← show b = principalIdele q * f from hq]
    exact hb y
  · obtain ⟨v,_,hv⟩ := existsUnique_conjugateFrameIdele σ C D hC hD
    exact uniq r ((hv b hb).trans (hv (principalIdele r * f) hr).symm)

end ERH.VacuumDescent.CubicalFibreModel
