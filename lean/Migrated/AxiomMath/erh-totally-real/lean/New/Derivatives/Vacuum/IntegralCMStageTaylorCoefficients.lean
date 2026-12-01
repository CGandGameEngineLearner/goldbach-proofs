import New.Derivatives.Vacuum.IntegralCMStageRaynaud
import New.Derivatives.Vacuum.FockScalarCharacter

/-! # Divided-power coefficients on the chosen stage exponential -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space New.Raynaud Matrix MvPowerSeries New.PointFn
open CartesianMonoidalCategory New.MarkedFrame
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
    {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K] (M : IntegralCMStage P s K)

/-- Centred values of the original chart functions on its complex Taylor point. -/
def centeredParameter {I Λ : Type} {S : Scheme} {U : S.Opens}
    (z : I → Γ(S,U)) (x : Spec (of (MvPowerSeries Λ ℂ)) ⟶ S) (i : I) :
    MvPowerSeries Λ ℂ :=
  ofSection (z i) _ x - C (constantCoeff (ofSection (z i) _ x))

/-- The stage's scaled analytic exponential is the same exponential after passing
to its integral reading. Its Taylor chart therefore linearizes every Cartier character
with the multiplication-by-p equation. -/
theorem taylor_character_coefficients (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    letI := M.action
    letI := geometricChartAlgebra p
    let R := embValRing (p := p)
    let b := integralBase K.val.toRingHom p
    let A := M.principal.group
    let i := (Over.mapPullbackAdj b).counit.app A
    let c := (Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A
    ∀ {I : Type} [Fintype I] [DecidableEq I] {U : A.left.Opens} {z : I → Γ(A.left,U)}
      {m : 𝓞 (P.E s) → Matrix I I R}, IsLieChart A b U z m →
      ∀ q : P.Φ s → ℂ, ∀ {x : Spec (of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left},
      IsTaylorPoint (fun w ↦ atGeneric M.uniformisation.expMap (fun j ↦ q j.1 * w j.1) ≫ c.left) x →
      ∀ {Y : specOver R (MvPowerSeries I R) ⟶ (Over.pullback b).obj A}
        (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) (pullChart i z) Y)
        (G : MvPowerSeries I (valRingCp p)), constantCoeff G = 1 →
        formalOrderPullback hY (valRingCp p) (p : 𝓞 (P.E s)) G = G ^ p →
        let F := (G.map (valRingCp p).subtype).subst (fun j ↦ (centeredParameter z x j).map ιₚ)
        ∀ m : P.Φ s →₀ ℕ, coeff m F = (∏ l, coeff (Finsupp.single l 1) F ^ m l) /
          ((∏ l, (m l).factorial : ℕ) : ℂ_[p]) := by
  let := M.action
  let := geometricChartAlgebra p
  let R := embValRing (p := p)
  let b := integralBase K.val.toRingHom p
  let A := M.principal.group
  let i := (Over.mapPullbackAdj b).counit.app A
  let c := (Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A
  dsimp only
  intro I _ _ U z m chart q x hx Y hY G one pow
  obtain ⟨T,_,proj,_,_⟩ := M.overPlace p
  let Q : (P.Φ s → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ q j.1 • ContinuousLinearMap.proj j.1
  let e : (P.Φ s → ℂ) →+ (specOver R ℂ ⟶ (Over.pullback b).obj A) :=
    { toFun := fun v ↦ toUnit (specOver R ℂ) ≫ T.expMap (Q v)
      map_zero' := by rw [Q.map_zero,T.expMap.map_zero,comp_zero]
      map_add' := fun v w ↦ by rw [Q.map_add,T.expMap.map_add,comp_add] }
  have pe (w) : (e w).left ≫ i.left = atGeneric M.uniformisation.expMap (Q w) ≫ c.left :=
    (proj (Q w)).trans (complexPointEquiv_left _ _)
  have hol : HolomorphicAt (fun w ↦ (e w).left) 0 :=
    (show HolomorphicAt (atGeneric T.expMap) (Q 0) by simpa using T.holomorphicAt 0).comp (Q.analyticAt 0)
  obtain ⟨y,hy⟩ := exists_isTaylorPoint _ hol
  have orig : y ≫ i.left = x := by
    apply (hy.comp_hom i.left).unique
    simp only [pe]
    exact hx
  have back : IsLieChart A (𝟙 _ ≫ b) U z m := by rw [Category.id_comp]; exact chart
  have loc := IsLieChart.baseChange (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) b) back
  have land : LandsIn (e 0).left (i.left ⁻¹ᵁ U) := by
    rw [map_zero]
    exact loc.zero_landsIn (φ := ofHom (algebraMap R ℂ)) (Category.comp_id _)
  have read (j : I) : ofSection (pullChart i z j) _ y = ofSection (z j) _ x :=
    (ofSection_pull (p := i) (z j) _ y).trans (congrArg (ofSection (z j) _) orig)
  let Z (j : I) := ofSection (pullChart i z j) _ y - C (constantCoeff (ofSection (pullChart i z j) _ y))
  have parameters : (fun j ↦ (Z j).map (ιₚ (p := p))) =
      (fun j ↦ (centeredParameter z x j).map (ιₚ (p := p))) := by
    funext j
    dsimp only [Z,centeredParameter]
    rw [read j]
  let series : MvPowerSeries (P.Φ s) ℂ_[p] := (G.map (valRingCp p).subtype).subst (fun j ↦ (Z j).map ιₚ)
  have coefficients (a : P.Φ s →₀ ℕ) : coeff a series =
      (∏ l, coeff (Finsupp.single l 1) series ^ a l) / ((∏ l, (a l).factorial : ℕ) : ℂ_[p]) :=
    character_coefficients_at_taylor hY loc.isEtaleChart e land hy G one pow a
  rw [← parameters]
  exact coefficients

end ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage
