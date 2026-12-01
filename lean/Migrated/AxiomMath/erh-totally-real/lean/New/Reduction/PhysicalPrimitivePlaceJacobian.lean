import New.Reduction.PhysicalPrimitiveLocalColumn
import New.Derivatives.Divisibility.UnramifiedEmbeddingIndicators

/-! # The unramified Jacobian at the global primitive periods -/

noncomputable section

open Matrix Filter Topology CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space New.Variety
  New.MarkedFrame MvPowerSeries New.Arakelov
open scoped Classical MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
  (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]

private theorem primitive_columns_isUnit {E I : Type} [Field E] [NumberField E]
    [Fintype I] [DecidableEq I]
    (hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (φ : I ↪ (E →+* ℂ)) (B : Matrix I I (embValRing (p := p)))
    (extremal : ∀ i, ∃ j, IsUnit (B j i)) (m : 𝓞 E → Matrix I I (embValRing (p := p)))
    (eig : ∀ a i, (m a).map embValRing.subtype *ᵥ (fun j ↦ (B j i : ℂ)) =
      φ i (a : E) • (fun j ↦ (B j i : ℂ))) : IsUnit B := by
  classical
  choose j u using extremal
  have nz (i : I) : (fun j ↦ (B j i : ℂ)) ≠ 0 := by
    intro h
    exact (u i).ne_zero (Subtype.val_injective (congrFun h (j i)))
  obtain ⟨t,C,_,ic,hC⟩ := CMCartierParameters.integral_marked_tangent_basis E hu φ _ nz m eig
  let d (i : I) : embValRing (p := p) := C (j i) i * ↑(u i).unit⁻¹
  have coeff (i : I) : (d i : ℂ) = t i := by
    change (C (j i) i : ℂ) * ((↑(u i).unit⁻¹ : embValRing (p := p)) : ℂ) = t i
    rw [hC,mul_assoc]
    have cancel : (B (j i) i : ℂ) * ((↑(u i).unit⁻¹ : embValRing (p := p)) : ℂ) = 1 := by
      change (embValRing (p := p)).subtype (B (j i) i * ↑(u i).unit⁻¹) = 1
      exact (congrArg (embValRing (p := p)).subtype
        ((congrArg (fun r : embValRing (p := p) ↦ r * ↑(u i).unit⁻¹) (u i).unit_spec.symm).trans
          (u i).unit.mul_inv)).trans (map_one _)
    rw [cancel,mul_one]
  have factor : C = B * Matrix.diagonal d := by
    apply Matrix.ext
    intro l i
    apply Subtype.val_injective
    rw [Matrix.mul_diagonal]
    change (C l i : ℂ) = (B l i : ℂ) * (d i : ℂ)
    rw [hC,coeff,mul_comm]
  apply (Matrix.isUnit_iff_isUnit_det B).mpr
  have h := (Matrix.isUnit_iff_isUnit_det C).mp ic
  rw [factor,Matrix.det_mul] at h
  exact isUnit_of_mul_isUnit_left h

/-- At each unramified reading the actual primitive period vectors give an
integral basis of the tangent lattice. The coordinates are regular at the
local origin of the physical group and the Jacobian has unit determinant. -/
theorem physicalPrimitive_placeJacobian
    (hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let f := integralBase M.F.val.toRingHom p
    let c := (Over.mapPullbackAdj (complexBase M.F.val.toRingHom)).counit.app G.principal.group
    let I := Fin (Fintype.card (P.Φ s))
    let e := Fintype.equivFin (P.Φ s)
    ∃ (V : G.principal.group.left.Opens) (z : I → Γ(G.principal.group.left,V))
      (B : Matrix I I (embValRing (p := p))),
      LandsIn (0 : Over.mk f ⟶ G.principal.group).left V ∧
      IsEtaleChart G.principal.group.hom V z ∧ IsUnit B ∧
      ∀ j τ, (B j (e τ) : ℂ) = fderiv ℂ (fun a ↦ PointFn.ofSection (z j) _
        (atGeneric G.uniformisation.expMap a ≫ c.left)) 0
        (Pi.single (τ,()) ((physicalPrimitiveCoordinates P s).scale τ)) := by
  classical
  intro M G f c I e
  let := G.action
  obtain ⟨V,z,m,charts⟩ := exists_isLieChart (O := 𝓞 (P.E s)) M.dimension f
  have here := charts (φ := 𝟙 _) (t := f) (by simp)
  have overC : specMap (embValRing (p := p)).subtype ≫ f = complexBase M.F.val.toRingHom := (Spec.map_comp _ _).symm
  let F (a : 𝓞 (P.E s)) : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ Φ j.1 (a : P.E s) • ContinuousLinearMap.proj j
  let base := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) (complexBase M.F.val.toRingHom)
  obtain ⟨T,read,act⟩ := G.uniformisation.exists_lieChartDerivative
      (F := F) G.complexCM (charts overC) base (by simp)
  have localChart : IsLieChart G.principal.group f V z m := by simpa using here
  choose cols top col using fun τ ↦ physicalPrimitiveCoordinates_localColumn P s p τ z localChart
  let B : Matrix I I (embValRing (p := p)) := fun j i ↦ cols (e.symm i) j
  let v (i : I) : P.Φ s × Unit → ℂ := Pi.single (e.symm i,()) ((physicalPrimitiveCoordinates P s).scale (e.symm i))
  have column (i : I) : T (v i) = fun j ↦ (B j i : ℂ) := by
    funext j
    exact (read (v i) j).trans (col (e.symm i) j).symm
  let φ : I ↪ (P.E s →+* ℂ) := ⟨fun i ↦ Φ (e.symm i),
    fun a b h ↦ e.symm.injective (by simpa only [mk_Φ] using congrArg InfinitePlace.mk h)⟩
  have eig (a : 𝓞 (P.E s)) (i : I) : (m a).map embValRing.subtype *ᵥ (fun j ↦ (B j i : ℂ)) =
      φ i (a : P.E s) • (fun j ↦ (B j i : ℂ)) := by
    rw [← column]
    have h : F a (v i) = φ i (a : P.E s) • v i := by
      ext ⟨j,u⟩
      cases u
      by_cases hj : j = e.symm i
      · subst j; simp [F,φ,v]; exact Or.inl rfl
      · simp [F,φ,v,hj]
    exact (act a (v i)).symm.trans ((congrArg T h).trans (T.map_smul _ _))
  refine ⟨V,z,B,localChart.zero_landsIn (φ := 𝟙 _) (by simp),localChart.isEtaleChart,
    primitive_columns_isUnit p hu φ B (fun i ↦ top (e.symm i)) m eig,fun j τ ↦ ?_⟩
  simpa only [B,Equiv.symm_apply_apply] using col τ j

end ERH.VacuumDescent.CubicalFibreModel
