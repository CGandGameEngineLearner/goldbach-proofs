import New.Derivatives.Vacuum.MarkedProjectiveTangent
import New.Derivatives.Vacuum.MarkedConjugatePeriodIdeal

/-! # The conjugate CM exponential in an arbitrary marked Lie chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov New.Space Matrix
open scoped Classical nonZeroDivisors

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s}
local notation "I" => P.Φ s
local notation "Eₛ" => P.E s

/-- The actual scaled tangent matrix intertwines the CM characters with
the algebraic action in the original Lie coordinates. -/
theorem scaledTangent_action (S : MarkedPrincipalCMStage P s TM.K)
    {U : S.principal.group.left.Opens} {w : I → Γ(S.principal.group.left,U)}
    {m : 𝓞 Eₛ → Matrix I I (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    {B : Matrix I I ℂ}
    (basis : ∀ x : I → ℂ, B *ᵥ x = S.geometricChart.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1))
    (a : 𝓞 Eₛ) (x : I → ℂ) :
    B *ᵥ (fun j ↦ Φ j (a : Eₛ) * x j) = (m a).map TM.K.val *ᵥ (B *ᵥ x) := by
  let := S.action
  let : ModuleObj (𝓞 Eₛ) (S.principal.model S.parallelogram).group := S.action
  let G := S.geometricChart
  let v (p : I × Unit) := TM.s_upper p.1 * x p.1
  have cm (z : I × Unit → ℂ) : G.chart.expMap (cmActionFock Eₛ Unit a z) = a • G.chart.expMap z := S.cm_marked a z
  have h := fderiv_chart_of_equivariant hw TM.K.val.toRingHom G.chart.expMap
    (G.chart.holomorphic 0) a (cmActionFock Eₛ Unit a) cm v
  change G.chart.coordinateDeriv w (cmActionFock Eₛ Unit a v) =
    _ *ᵥ G.chart.coordinateDeriv w v at h
  rw [basis,basis]
  convert h using 2
  ext p
  simp [cmActionFock_apply,v,mul_left_comm]

private theorem map_mulVec {J F : Type} [Fintype J] [Field F] (τ : F →+* ℂ)
    (M : Matrix J J F) (x : J → F) :
    τ ∘ (M *ᵥ x) = M.map τ *ᵥ (τ ∘ x) := by
  ext j; simp [mulVec,dotProduct,map_sum]

/-- Transporting the native tangent matrix determines the CM action and
the fractional period ideal on the actual conjugate fibre. The same finite
coefficient field and native basis work for every complex automorphism. -/
theorem exists_scaledConjugatePeriodIdeal (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    (vac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac)
    {U : S.principal.group.left.Opens} {w : I → Γ(S.principal.group.left,U)}
    {m : 𝓞 Eₛ → Matrix I I (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ TM.K ≤ L ∧
      ∃ B : GL I L,
        (∀ x : I → ℂ, B.val.map L.val *ᵥ x =
          S.geometricChart.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1)) ∧
        ∀ σ : ℂ ≃+* ℂ,
          let η := σ.toRingHom.comp TM.K.val.toRingHom
          let M := S.principal.model S.parallelogram
          letI : ModuleObj (𝓞 Eₛ) M.group := S.action
          ∃ (u : Uniformisation ((Over.pullback (complexBase η)).obj M.group) (I → ℂ))
            (b : I → ℂ) (J : FractionalIdeal (𝓞 Eₛ)⁰ Eₛ),
            (∀ x, chartDeriv w η (markedExpMap (M := M) u) x = B.val.map (σ.toRingHom.comp L.val.toRingHom) *ᵥ x) ∧
            (∀ (a : 𝓞 Eₛ) (x : I → ℂ), markedExpMap (M := M) u (fun j ↦ σ (Φ j (a : Eₛ)) * x j) =
              a • markedExpMap u x) ∧ (∀ i, b i ≠ 0) ∧ 1 ∈ J ∧
              ∀ x, x ∈ u.lattice ↔ ∃ z ∈ J, x = fun i ↦ σ (Φ i z) * b i := by
  obtain ⟨L,hL,le,B,basis⟩ := S.exists_scaledTangentMatrix vac hw
  refine ⟨L,hL,le,B,basis,?_⟩
  intro σ η M
  let : ModuleObj (𝓞 Eₛ) M.group := S.action
  let θ := σ.toRingHom.comp L.val.toRingHom
  let A : GL I ℂ := Units.map θ.mapMatrix.toMonoidHom B
  let R := (GeneralLinearGroup.toLin A).toLinearEquiv.toContinuousLinearEquiv
  have evalR (x : I → ℂ) : R x = B.val.map θ *ᵥ x := rfl
  obtain ⟨u₀⟩ := powers.exists_conjugateUniformisation S.parallelogram η
  obtain ⟨u,du,cu⟩ := exists_chartNormalizedExponential (M := M) hw η u₀
  let u' := u.ofLinearEquiv R
  let e := markedExpMap (M := M) u
  have derivative (x : I → ℂ) : chartDeriv w η (markedExpMap (M := M) u') x = B.val.map θ *ᵥ x := by
    funext i
    change fderiv ℂ ((fun z ↦ PointFn.ofSection (w i) (of ℂ) (e z).left) ∘ R) 0 x = _
    rw [R.comp_right_fderiv,map_zero]
    exact (congrFun (du (R x)) i).trans (congrFun (evalR x) i)
  have cm (a : 𝓞 Eₛ) (x : I → ℂ) : markedExpMap (M := M) u' (fun j ↦ σ (Φ j (a : Eₛ)) * x j) =
        a • markedExpMap (M := M) u' x := by
    let y : I → ℂ := σ.symm ∘ x
    have h := congrArg (fun z : I → ℂ ↦ σ.toRingHom ∘ z) (S.scaledTangent_action hw basis a y)
    rw [map_mulVec,map_mulVec,map_mulVec] at h
    have eq1 : σ.toRingHom ∘ y = x := funext fun j ↦ σ.apply_symm_apply (x j)
    have eq2 : σ.toRingHom ∘ (fun j ↦ Φ j (a : Eₛ) * y j) = fun j ↦ σ (Φ j (a : Eₛ)) * x j :=
      funext fun j ↦ (map_mul σ _ _).trans (congrArg (_ * ·) (congrFun eq1 j))
    rw [eq1,eq2] at h
    change e (R _) = a • e (R x)
    rw [evalR,evalR]
    exact (congrArg e h).trans (cu a _)
  have kernel (x : I → ℂ) : markedExpMap (M := M) u' x = 0 ↔ x ∈ u'.lattice := markedExpMap_kernel η u' x
  let χ (i : I) : Eₛ →+* ℂ := σ.toRingHom.comp (Φ i)
  have dim : Module.finrank ℚ Eₛ = Module.finrank ℝ (I → ℂ) := by
    rw [finrank_real_of_complex, Module.finrank_fintype_fun_eq_card,finrank_eq_two_mul_card_infinitePlace]
  have closed (a : 𝓞 Eₛ) (v : I → ℂ) (hv : v ∈ u'.lattice) : (fun j ↦ χ j a * v j) ∈ u'.lattice :=
    (kernel _).mp ((cm a v).trans (by rw [(kernel v).mpr hv,smul_zero]))
  obtain ⟨b,J,ne,one,lat⟩ := exists_fractionalIdeal_of_stable_periods χ u'.lattice dim closed
  exact ⟨u',b,J,derivative,cm,ne,one,lat⟩

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage
