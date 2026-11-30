import New.Derivatives.Sharpness.TameResidueDisplacements
import New.Derivatives.Vacuum.IntegralIdealTorsion

/-! # Integral labels of the signed Weil translations -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New New.Variety NumberField
open New.Space New.LevelPrimeJetImage
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel
variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {F : IntermediateField ℚ ℂ} [NumberField F]

/-- The signed rational representatives used by the Weil operators enumerate
the entire conjugate kernel on the actual integral stage. The marking is CM
antilinear and the projection tests each label on the prescribed complex exponential. -/
theorem MarkedPrincipalCMStage.integralWeilDisplacements (G : MarkedPrincipalCMStage P s F)
    (𝔪 : Modulus (P.E s)) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let R := embValRing (p := p)
    let M := G.principal.model G.parallelogram
    let b := integralBase F.val.toRingHom p
    let A := (Over.pullback b).obj M.group
    letI : ModuleObj (𝓞 (P.E s)) M.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := M.group) b
    let T := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of R))) ⟶ A) (starIdeal 𝔪.ideal)
    ∃ e : 𝔪.ResidueRing ≃+ T, (∀ a t, e (Ideal.Quotient.mk 𝔪.ideal a * t) = star a • e t) ∧
      ∀ t x, x = e t ↔
        let γ : Unit → P.E s := fun _ ↦
          -(tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪 (fun _ ↦ t) ((),()))
        ValuativeArc.genericPt (O := R) ≫ x.val.left ≫ pullback.fst M.group.hom b =
          (markedExpMap (M := M) G.uniformisation (realImage γ)).left := by
  intro R M b A
  let : ModuleObj (𝓞 (P.E s)) M.group := G.action
  let : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := M.group) b
  intro T
  obtain ⟨h, classEq, cm⟩ := exists_tameAdjointEquiv 𝔪
  obtain ⟨v, test⟩ := G.integralAdelicIdealTorsion p (starIdeal 𝔪.ideal) (starIdeal_ne_bot 𝔪.ne_bot)
  refine ⟨h.trans v.toAddEquiv, fun a t ↦ (congrArg v (cm a t)).trans (v.map_smul _ _), fun t x ↦ ?_⟩
  let S := stdSpace (P.E s) Unit
  let rep := tameRepresentative S S 𝔪 (fun _ ↦ t)
  let δ : Unit → P.E s := fun _ ↦ rep ((),())
  have eqn : torsionClass (finiteImage δ) = tameResidueClass 𝔪 (fun _ ↦ t) :=
    torsionClass_eq_iff.mpr fun _ ↦ (exists_finiteImage_approx (S.hom S).vacElem_mem_finitePart
      (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦ t))).choose_spec.1 ((),())
  have val : (h t).val = torsionClass (finiteImage (-δ)) := by
    rw [map_neg, map_neg, eqn, classEq]
  have read := (congrArg (markedTorsionPoint (M := M) G.uniformisation G.lattice) val).trans
    (markedTorsionPoint_apply (M := M) G.uniformisation G.lattice (-δ))
  have maps := congrArg CommaMorphism.left read
  exact ⟨fun h' ↦ ((test (h t) x).mp h').trans maps,
    fun hx ↦ (test (h t) x).mpr (hx.trans maps.symm)⟩

end ERH.VacuumDescent.CubicalFibreModel
