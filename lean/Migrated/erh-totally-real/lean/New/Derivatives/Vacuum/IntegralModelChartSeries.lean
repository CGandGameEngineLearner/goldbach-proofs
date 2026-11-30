import New.Derivatives.Vacuum.RationalLieFrame
import Lib.CM.Colmez.BaseChangeChart
import Lib.CM.Colmez.PeriodChartChange
import Lib.CM.Colmez.ChartScale
import Lib.Shimura.AbelianScheme.CMOrderCoefficients

/-!
# The chart series of the exponential on a model over the integers

Let `A` be a commutative group scheme over `Spec 𝓞 K`, `K` a number field with an embedding
`σ : K →+* ℂ`, whose complex fibre at `σ` is an abelian scheme `A'` uniformised by `u`, and let
`z` be étale coordinates of `A` on an open `V` that contains the zero point of the generic fibre
(a chart at the origin of the generic fibre). Suppose that the derivatives at `0` of the
coordinates along the exponential, in the scaled coordinate directions `t s • e_s`, are the
images `σ (c i s)` of elements of `K`. Then (`New.MarkedFrame.exists_series_of_chart_integralModel`)
the coordinates `z i`, read on the Taylor point of `w ↦ exp (t * w)` and centred at the origin,
are the images under `σ` of power series over `K`, without constant term, with linear terms
`c i s`.

The statement is the one of `New.MarkedFrame.exists_map_eq_rationalChartSeries_of_isRationalLieVector`
for the generic fibre of `A`; the proof transports the chart to the generic fibre
(`New.IsEtaleChart.baseChange`) and the complex fibre to a base change of the generic fibre
(`New.ModelDescent.factor_linear_base_change`).

In an eigen-chart (`New.Arakelov.exists_eigenChart`) with its scales `t`, the matrix `c` is the
identity: the coordinates of the eigen-chart along `exp (t * w)` are power series over `K` with
linear terms `X i`.
-/

noncomputable section

namespace New.MarkedFrame

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPowerSeries CommRingCat PointFn
  NumberField New.Arakelov New.ModelDescent Topology
open scoped MonoidalCategory

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {σ : K →+* ℂ} {A' : Over (Spec (of ℂ))} [IsAbelianScheme A']
  {p : (Over.map (complexBase σ)).obj A' ⟶ A}
  {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq X] {V : A.left.Opens} {z : ι → Γ(A.left, V)}

/-- **The chart series of the exponential over the field of the model.** -/
theorem exists_series_of_chart_integralModel
    (hp : AdditiveModelChange (complexBase σ) p) (u : Uniformisation A' (X → ℂ))
    (hz : IsEtaleChart A.hom V z)
    (h0 : LandsIn (0 : Over.mk (genericBase K) ⟶ A).left V)
    (hcard : Fintype.card ι = Fintype.card X) (t : X → ℂ) (ht : ∀ s, t s ≠ 0)
    (c : ι → X → K)
    (hder : ∀ i s, fderiv ℂ (fun v ↦ ofSection (z i) (of ℂ) (atGeneric u.expMap v ≫ p.left)) 0
      (Pi.single s (t s)) = σ (c i s))
    {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric u.expMap (t * w)) x) :
    ∃ T : ι → MvPowerSeries X K,
      (∀ i, (T i).map σ = ofSection (z i) _ (x ≫ p.left) -
        C (σ (ofSection (z i) (of K) (0 : Over.mk (genericBase K) ⟶ A).left))) ∧
      (∀ i, constantCoeff (T i) = 0) ∧ ∀ i s, coeff (Finsupp.single s 1) (T i) = c i s := by
  let _ : Algebra K ℂ := σ.toAlgebra
  have : Countable K := ((Module.Basis.ofVectorSpace ℚ K).equivFun.toEquiv.injective).countable
  let b : Spec (of ℂ) ⟶ Spec (of K) := specMap (algebraMap K ℂ)
  have hb : b ≫ genericBase K = complexBase σ := specMap_comp_genericBase σ
  -- the generic fibre, and the complex fibre as its base change
  obtain ⟨q, hq, hfac⟩ := factor_linear_base_change (O := ℤ) b (genericBase K) hb hp
  have hq' : AdditiveModelChange b q := AdditiveModelChange.of_linear hq
  let G : Over (Spec (of K)) := (Over.pullback (genericBase K)).obj A
  let qc : (Over.map (genericBase K)).obj G ⟶ A := (Over.mapPullbackAdj (genericBase K)).counit.app A
  have hc : IsGroupBaseChange (R := ℤ) (genericBase K) qc :=
    Variety.isGroupBaseChange_counit (O := ℤ) (A := A) (genericBase K)
  have hqp : q.left ≫ qc.left = p.left := hfac
  -- the chart on the generic fibre
  have hzG : IsEtaleChart G.hom (qc.left ⁻¹ᵁ V) (pullChart qc z) := IsEtaleChart.baseChange hc hz
  have hzeroG : (0 : 𝟙_ (Over (Spec (of K))) ⟶ G).left ≫ qc.left =
      (0 : Over.mk (genericBase K) ⟶ A).left :=
    congrArg CommaMorphism.left (hc.push_zero (u := 𝟙 _) (Category.id_comp (genericBase K)))
  have h₀G : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ G).left (qc.left ⁻¹ᵁ V) :=
    landsIn_preimage.2 (by rw [hzeroG]; exact h0)
  obtain ⟨W, hW, hxW, hWle⟩ := exists_isAffineOpen_mem_and_subset
    (x := (0 : 𝟙_ (Over (Spec (of K))) ⟶ G).left (IsLocalRing.closedPoint K))
    (landsIn_iff_mem.mp h₀G)
  have hWle' : W ≤ qc.left ⁻¹ᵁ V := hWle
  have hone {C : CommRingCat} {y : Spec C ⟶ G.left} (hy : LandsIn y W) :
      ofSection (1 : Γ(G.left, W)) C y = 1 := by
    rw [ofSection_eq hy]
    exact map_one (evalSection y hy).hom
  let zW : ι → Γ(G.left, W) := scaleChart hWle' (fun _ ↦ 1) (pullChart qc z)
  have hzW : IsEtaleChart G.hom W zW :=
    IsEtaleChart.scale hWle' hzG (fun _ ↦ isUnit_one)
      (fun _ C y y' hy hy' _ ↦ by rw [hone hy, hone hy'])
  have h₀W : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ G).left W := landsIn_iff_mem.mpr hxW
  -- the value of a coordinate of the generic fibre at a point of `W`
  have hval (i : ι) {C : CommRingCat} (y : Spec C ⟶ G.left) (hy : LandsIn y W) :
      ofSection (zW i) C y = ofSection (z i) C (y ≫ qc.left) := by
    change ofSection (scaleChart hWle' (fun _ ↦ 1) (pullChart qc z) i) C y = _
    rw [ofSection_scaleChart hWle' _ _ i hy, hone hy, one_mul]
    exact ofSection_pull (p := qc) (z i) C y
  -- the derivatives of the two charts along the exponential
  have hland0 : LandsIn (atGeneric u.expMap 0 ≫ q.left) W := landsIn_exp_zero_comp u hq' h₀W
  have hfun (i : ι) : (fun w ↦ ofSection (zW i) (of ℂ) (atGeneric u.expMap w ≫ q.left)) =ᶠ[𝓝 0]
      fun w ↦ ofSection (z i) (of ℂ) (atGeneric u.expMap w ≫ p.left) := by
    have hev := (((u.immersive 0).1.comp_hom q.left) (isRegularOn_ofSection (zW i)) hland0).1
    refine hev.mono fun w hw ↦ ?_
    change ofSection (zW i) (of ℂ) (atGeneric u.expMap w ≫ q.left) = _
    rw [hval i _ hw, Category.assoc, hqp]
  have hderG (i : ι) (s : X) : fderiv ℂ (fun w ↦ ofSection (zW i) (of ℂ)
      (atGeneric u.expMap w ≫ q.left)) 0 (Pi.single s (t s)) = algebraMap K ℂ (c i s) := by
    rw [(hfun i).fderiv_eq]
    exact hder i s
  have hv (s : X) : IsRationalLieVector u q (Pi.single s (t s)) :=
    isRationalLieVector_of_coords u hq' hzW h₀W _ (fun i ↦ c i s) fun i ↦ hderG i s
  obtain ⟨T, hT, hT0, -⟩ :=
    exists_map_eq_rationalChartSeries_of_isRationalLieVector u hq' hW hzW h₀W hcard t ht hv hx
  have hxW' : LandsIn (x ≫ q.left) W := landsIn_taylorPoint_comp u t hq' h₀W hx
  refine ⟨T, fun i ↦ ?_, hT0, fun i s ↦ ?_⟩
  · refine (hT i).trans ?_
    change ofSection (zW i) _ (x ≫ q.left) - C (algebraMap K ℂ (chartZero zW i)) = _
    have h1 : ofSection (zW i) _ (x ≫ q.left) = ofSection (z i) _ (x ≫ p.left) := by
      rw [hval i _ hxW', Category.assoc, hqp]
    have h2 : chartZero zW i = ofSection (z i) (of K) (0 : Over.mk (genericBase K) ⟶ A).left := by
      change ofSection (zW i) (of K) (0 : 𝟙_ (Over (Spec (of K))) ⟶ G).left = _
      rw [hval i _ h₀W, hzeroG]
    rw [h1, h2]
    rfl
  · apply σ.injective
    have h3 := congrArg (coeff (Finsupp.single s 1)) (hT i)
    rw [coeff_map, coeff_single_rationalChartSeries_eq_fderiv u t hq' h₀W hx i s, hderG i s] at h3
    exact h3

end New.MarkedFrame
