import New.Derivatives.Vacuum.ProductGerms
import Lib.Shimura.AbelianScheme.FormalPoint

/-!
# The matched formal point of an étale chart

Let `A` be an abelian scheme over a valuation ring `O` of `ℂ`, uniformised by `X → ℂ`, and let
`z` be étale coordinates on an affine open `V` containing the zero section. This file compares
the Taylor point of the exponential (`New.MarkedFrame.exists_isTaylorPoint`) with the integral
formal point along `z` (`New.existsUnique_formalPoint`): after base change to `ℂ_p` they are one
point, read in two systems of coordinates.

## Main results

* `New.MarkedFrame.comp_eq_comp_of_coords`: a complex formal point and an integral formal point
  with the same chart coordinates agree over `ℂ_p`.
* `New.MarkedFrame.chartParam`, `New.MarkedFrame.exists_compare_chartParam`: the coordinates `z`
  read on the Taylor point, as series over `ℂ_p` in the Lie coordinates, and the comparison of the
  two formal points through them.
* `New.MarkedFrame.taylorPoint_add`: the Taylor point of the exponential is additive: at the sum
  of two sets of variables it is the sum of the two points, in the group of points of `A`.
* `New.MarkedFrame.exists_matchedFormalPoint`: a `New.MarkedFrame.MatchedFormalPoint` of the chart,
  with the formal group law read off the sum of the two universal integral points. Its only
  hypothesis besides the chart is that the first derivatives of the chart parameter at `0` are
  `p`-integral.

## Relation to the literature

Known. This is the comparison of the complex exponential of an abelian variety with the formal
group of its integral model: the formal completion along the zero section is a formal Lie group,
and over `ℂ` the exponential identifies it with the additive formal group of the tangent space
(the logarithm of a formal group law in characteristic zero). The formal group law is obtained here
from uniqueness of formal points along étale coordinates, not from coordinates in projective space.
-/

noncomputable section

namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry MvPowerSeries CommRingCat PointFn
open scoped MonoidalCategory

/-! ### Comparison of a complex and an integral formal point -/

section Comparison

variable {σ τ Y O : Type} [CommRing O] [Algebra O ℂ] {S : Scheme.{0}}
  {f : S ⟶ Spec (CommRingCat.of O)} {V : S.Opens} {z : Y → Γ(S, V)}
  {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- **Comparison by coordinates.** Let `z` be étale coordinates on the affine open `V`. Let `x` be
a point of `S` with values in `ℂ[[σ]]` and `J` a point with values in the power series in `τ` over
the integers of `ℂ_p`, both over the constants and landing in `V`, with the same constant term over
`ℂ_p`. If a ring map `ρ` of the power series rings that respects constants and constant terms
sends the coordinates of `J` to those of `x`, then `x` over `ℂ_p` is `J` pulled back along `ρ`. -/
theorem comp_eq_comp_of_coords (hV : IsAffineOpen V) (hz : IsEtaleChart f V z)
    {x : Spec (of (MvPowerSeries σ ℂ)) ⟶ S}
    (hx_f : x ≫ f = specMap ((C (σ := σ) (R := ℂ)).comp (algebraMap O ℂ)))
    (hx_V : LandsIn x V)
    {J : Spec (of (MvPowerSeries τ (valRingCp p))) ⟶ S} {β : O →+* valRingCp p}
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    (hJ_f : J ≫ f = specMap ((C (σ := τ) (R := valRingCp p)).comp β))
    (hJ_V : LandsIn J V)
    (h_const : specMap (ιₚ (p := p)) ≫ specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x =
      specMap (valRingCp p).subtype ≫ specMap (constantCoeff (σ := τ) (R := valRingCp p)) ≫ J)
    (ρ : MvPowerSeries τ (valRingCp p) →+* MvPowerSeries σ ℂ_[p])
    (hρ_C : ∀ c : valRingCp p, ρ (C c) = C (c : ℂ_[p]))
    (hρ_const : ∀ F : MvPowerSeries τ (valRingCp p),
      constantCoeff (ρ F) = ((constantCoeff F : valRingCp p) : ℂ_[p]))
    (h_coords : ∀ y, ρ (ofSection (z y) _ J) = MvPowerSeries.map ιₚ (ofSection (z y) _ x)) :
    specMap (MvPowerSeries.map (σ := σ) (ιₚ (p := p))) ≫ x = specMap ρ ≫ J := by
  let b : of O ⟶ of ℂ_[p] := ofHom ((ιₚ (p := p)).comp (algebraMap O ℂ))
  let x₀ : Spec (of ℂ_[p]) ⟶ S :=
    specMap (ιₚ (p := p)) ≫ specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x
  have hx₀ : x₀ ≫ f = Spec.map b := by
    change (specMap (ιₚ (p := p)) ≫ specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x) ≫ f = _
    rw [Category.assoc, Category.assoc, hx_f, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_))
    simp [b]
  have h₀ : LandsIn x₀ V := (hx_V.comp _).comp _
  have h_val (y : Y) : ofSection (z y) _ x₀ = ιₚ (constantCoeff (ofSection (z y) _ x)) := by
    change ofSection (z y) _ (specMap (ιₚ (p := p)) ≫
      specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x) = _
    rw [isRegularOn_ofSection (z y) (ofHom (ιₚ (p := p))) _ (hx_V.comp _),
      isRegularOn_ofSection (z y) (ofHom (constantCoeff (σ := σ) (R := ℂ))) _ hx_V]
    rfl
  obtain ⟨_, -, h_unique⟩ := existsUnique_formalPoint_of_coords hV hz hx₀ h₀
    (fun y ↦ MvPowerSeries.map ιₚ (ofSection (z y) _ x)) fun y ↦ by
      rw [h_val, constantCoeff_map]
  refine (h_unique _ ⟨?_, hx_V.comp _, fun y ↦ ?_, ?_⟩).trans
    (h_unique _ ⟨?_, hJ_V.comp _, fun y ↦ ?_, ?_⟩).symm
  · rw [Category.assoc, hx_f, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_))
    simp [b]
  · exact isRegularOn_ofSection (z y) (ofHom (MvPowerSeries.map (σ := σ) (ιₚ (p := p)))) x hx_V
  · change _ = specMap (ιₚ (p := p)) ≫ specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg (· ≫ x) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_)))
    simp
  · rw [Category.assoc, hJ_f, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_))
    simp [b, hρ_C, hβ]
  · exact (isRegularOn_ofSection (z y) (ofHom ρ) J hJ_V).trans (h_coords y)
  · change _ = specMap (ιₚ (p := p)) ≫ specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x
    rw [h_const, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg (· ≫ J) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_)))
    simp [hρ_const]

end Comparison

/-! ### Substitution of centred series -/

section Subst

variable {σ τ R : Type} [CommRing R] [Finite σ]

/-- Substituting series without constant term does not change the constant term. -/
lemma constantCoeff_subst_centered {a : σ → MvPowerSeries τ R}
    (ha0 : ∀ i, constantCoeff (a i) = 0) (F : MvPowerSeries σ R) :
    constantCoeff (F.subst a) = constantCoeff F := by
  have ha := hasSubst_of_constantCoeff_zero ha0
  have h_sub : constantCoeff ((F - C (constantCoeff F)).subst a) = 0 :=
    constantCoeff_subst_eq_zero ha ha0 (by simp)
  rwa [subst_sub ha, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at h_sub

variable {X Y : Type} [Fintype X] [Fintype Y] {p : ℕ} [Fact p.Prime]
  (T : Y → MvPowerSeries X ℂ_[p]) (hT : ∀ y, constantCoeff (T y) = 0)

omit [Fintype X] in
lemma coordinatePullback_C (c : valRingCp p) :
    coordinatePullback T hT (C c) = C (c : ℂ_[p]) := by
  change (substAlgHom (hasSubst_of_constantCoeff_zero hT)) (seriesToCp (C c)) = _
  rw [seriesToCp, map_C, substAlgHom_apply, subst_C]
  rfl

omit [Fintype X] in
lemma coordinatePullback_X (y : Y) : coordinatePullback T hT (MvPowerSeries.X y) = T y := by
  change (substAlgHom (hasSubst_of_constantCoeff_zero hT)) (seriesToCp (MvPowerSeries.X y)) = _
  rw [seriesToCp, map_X, substAlgHom_apply, subst_X (hasSubst_of_constantCoeff_zero hT)]

omit [Fintype X] in
lemma constantCoeff_coordinatePullback (F : MvPowerSeries Y (valRingCp p)) :
    constantCoeff (coordinatePullback T hT F) = ((constantCoeff F : valRingCp p) : ℂ_[p]) := by
  change constantCoeff ((substAlgHom (hasSubst_of_constantCoeff_zero hT)) (seriesToCp F)) = _
  rw [substAlgHom_apply, constantCoeff_subst_centered hT, seriesToCp, constantCoeff_map]
  rfl

end Subst

/-! ### Linear changes of the parameters -/

section Reparam

variable {X I : Type} [Fintype X] [Fintype I] {S : Scheme.{0}}
  {e : (X → ℂ) → (Spec (of ℂ) ⟶ S)}

/-- The restriction to a line of a series pulled back along sums of increments. -/
lemma alongLine_pull (a : I → X → ℂ) (v : I × X → ℂ) (F : MvPowerSeries X ℂ) :
    alongLine v (pull a F) = alongLine (fun i ↦ ∑ k, a k i * v (k, i)) F := by
  have hb : HasSubst fun j : I × X ↦ linearSeries fun _ : Unit ↦ v j :=
    hasSubst_of_constantCoeff_zero fun j ↦ constantCoeff_linearSeries _
  have ha : HasSubst fun i : X ↦ ∑ k : I, a k i • (MvPowerSeries.X (k, i) : MvPowerSeries (I × X) ℂ) :=
    hasSubst_of_constantCoeff_zero (by simp)
  rw [alongLine_eq_subst, alongLine_eq_subst, pull, substAlgHom_apply,
    subst_comp_subst_apply ha hb]
  congr 1
  funext i
  have hb' : HasSubst fun j : I × X ↦ v j • (MvPowerSeries.X () : MvPowerSeries Unit ℂ) :=
    hasSubst_of_constantCoeff_zero (by simp)
  rw [← coe_substAlgHom hb, map_sum]
  simp only [map_smul, coe_substAlgHom, linearSeries, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_smul, mul_smul]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (a k i • ·) (subst_X hb' (k, i))

/-- The Taylor point of a family composed with sums of increments. -/
theorem IsTaylorPoint.pull {x : Spec (of (MvPowerSeries X ℂ)) ⟶ S} (hx : IsTaylorPoint e x)
    (a : I → X → ℂ) :
    IsTaylorPoint (fun w : I × X → ℂ ↦ e fun i ↦ ∑ k, a k i * w (k, i))
      (specMap (New.MarkedFrame.pull a).toRingHom ≫ x) := by
  intro U h0
  have h0' : LandsIn (e 0) U := by
    have h_eq : (fun i : X ↦ ∑ k, a k i * (0 : I × X → ℂ) (k, i)) = 0 := by
      funext i
      simp
    have h0'' : LandsIn (e fun i ↦ ∑ k, a k i * (0 : I × X → ℂ) (k, i)) U := h0
    rwa [h_eq] at h0''
  refine ⟨(hx h0').1.comp _, fun g hg v ↦ ?_⟩
  rw [hg (ofHom (New.MarkedFrame.pull a).toRingHom) x (hx h0').1]
  refine (alongLine_pull a v _).trans (((hx h0').2 g hg _).trans
    (congrArg taylorAtZero (funext fun c ↦ congrArg (g _) (congrArg e (funext fun i ↦ ?_)))))
  simp [Finset.mul_sum, mul_left_comm]

end Reparam

/-! ### Formal points over a local ring -/

section Local

variable {τ R : Type} [CommRing R] [IsLocalRing R] {S : Scheme.{0}} {V : S.Opens}

/-- A point with values in power series over a local ring lands in an open as soon as its constant
term does. -/
lemma landsIn_of_constantCoeff {y : Spec (of (MvPowerSeries τ R)) ⟶ S}
    (h : LandsIn (specMap (constantCoeff (σ := τ) (R := R)) ≫ y) V) : LandsIn y V := by
  have : IsLocalHom (ofHom (constantCoeff (σ := τ) (R := R))).hom :=
    ⟨fun F hF ↦ MvPowerSeries.isUnit_iff_constantCoeff.mpr hF⟩
  rw [landsIn_iff_mem] at h ⊢
  have h_pt := Spec_closedPoint (f := ofHom (constantCoeff (σ := τ) (R := R)))
  change y (Spec.map (ofHom (constantCoeff (σ := τ) (R := R))) (IsLocalRing.closedPoint R)) ∈ V at h
  rwa [h_pt] at h

end Local

/-! ### Sums of increments -/

section PullLemmas

variable {X R R' : Type} [CommRing R] [CommRing R'] [Fintype X]

lemma pull_C {I : Type} [Fintype I] (a : I → X → R) (r : R) :
    pull a (C r) = C r := by
  rw [pull, substAlgHom_apply, subst_C]

/-- Pulling a variable back to the `k`-th of two blocks of variables. -/
lemma pull_X_single (k : Fin 2) (i : X) :
    pull (fun (k' : Fin 2) (_ : X) ↦ if k' = k then (1 : R) else 0) (MvPowerSeries.X i) =
      MvPowerSeries.X (k, i) := by
  rw [pull, substAlgHom_apply, subst_X (hasSubst_of_constantCoeff_zero (by simp))]
  simp [ite_smul]

/-- A ring map of the coefficients commutes with sums of increments. -/
lemma map_pull {I : Type} [Fintype I] (φ : R →+* R') (a : I → X → R) (F : MvPowerSeries X R) :
    MvPowerSeries.map φ (pull a F) = pull (fun k i ↦ φ (a k i)) (MvPowerSeries.map φ F) := by
  rw [pull, pull, substAlgHom_apply, substAlgHom_apply,
    map_subst (hasSubst_of_constantCoeff_zero (by simp))]
  congr 1
  funext i
  simp [map_sum, smul_eq_C_mul]

end PullLemmas

/-! ### The chart parameter of an abelian scheme -/

section Chart

variable {X Y O : Type} [Fintype X] [Fintype Y] [CommRing O] [ValuativeArc O]
  {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] {p : ℕ} [Fact p.Prime] [PadicPlace p]
  (U : Uniformisation A (X → ℂ)) (t : X → ℂ)
  {V : A.left.Opens} {z : Y → Γ(A.left, V)} (β : O →+* valRingCp p)

/-- The zero section of `A` over the integers of `ℂ_p`, for a ring map `β` from `O`. -/
def integralZero : Spec (of (valRingCp p)) ⟶ A.left :=
  specMap β ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left

lemma atGeneric_expMap_zero :
    atGeneric U.expMap 0 = ValuativeArc.genericPt ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left := by
  simp only [atGeneric, map_zero, Over.comp_left]
  rfl

variable {β} in
/-- Over `ℂ_p`, the complex zero point and the integral zero point agree. -/
lemma specMap_comp_atGeneric_zero (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a)) :
    specMap (ιₚ (p := p)) ≫ atGeneric U.expMap 0 =
      specMap (valRingCp p).subtype ≫ integralZero (A := A) β := by
  rw [atGeneric_expMap_zero, ValuativeArc.genericPt_eq, integralZero, ← Category.assoc,
    ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg (· ≫ _) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)))
  exact (hβ a).symm

/-- The rescaled exponential `w ↦ exp (t * w)` is holomorphic at `0`. -/
lemma holomorphicAt_expMap_mul :
    HolomorphicAt (fun w : X → ℂ ↦ atGeneric U.expMap (t * w)) 0 :=
  (U.holomorphicAt (t * 0)).comp (g := fun w : X → ℂ ↦ t * w) (v₀ := 0) (by fun_prop)

/-- The coordinates `z` read on a complex formal point `x`, over `ℂ_p`, minus their values at
zero: series over `ℂ_p` in the Lie coordinates. -/
def chartParam (z : Y → Γ(A.left, V)) (β : O →+* valRingCp p)
    (x : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left) (y : Y) : MvPowerSeries X ℂ_[p] :=
  MvPowerSeries.map ιₚ (ofSection (z y) _ x) -
    C ((ofSection (z y) _ (integralZero (A := A) β) : valRingCp p) : ℂ_[p])

variable {U t β}

/-- **The comparison of the two formal points.** Let `x` be the Taylor point of the rescaled
exponential and `I` an integral formal point over the constants along the étale chart `z`, with
coordinates `z_y(0) + Y_y` and constant term the integral zero point. Then the chart parameter is
centred, and over `ℂ_p` the point `x` is `I` read through the chart parameter. -/
theorem exists_compare_chartParam (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left V)
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x)
    {I : Spec (of (MvPowerSeries Y (valRingCp p))) ⟶ A.left}
    (hI_f : I ≫ A.hom = specMap ((C (σ := Y) (R := valRingCp p)).comp β))
    (hI_V : LandsIn I V)
    (hI_coords : ∀ y, ofSection (z y) _ I =
      C (ofSection (z y) _ (integralZero (A := A) β)) + MvPowerSeries.X y)
    (hI_const : specMap (constantCoeff (σ := Y) (R := valRingCp p)) ≫ I = integralZero β) :
    ∃ centered : ∀ y, constantCoeff (chartParam z β x y) = 0,
      specMap (MvPowerSeries.map (σ := X) (ιₚ (p := p))) ≫ x =
        specMap (coordinatePullback (chartParam z β x) centered) ≫ I := by
  have h_zero : (fun w : X → ℂ ↦ atGeneric U.expMap (t * w)) 0 = atGeneric U.expMap 0 := by simp
  have hV0 : LandsIn ((fun w : X → ℂ ↦ atGeneric U.expMap (t * w)) 0) V := by
    rw [h_zero, atGeneric_expMap_zero]
    exact h₀.comp _
  have hx_V : LandsIn x V := (hx hV0).1
  have hx_f : x ≫ A.hom = specMap ((C (σ := X) (R := ℂ)).comp (algebraMap O ℂ)) := by
    rw [hx.comp_eq_of_forall (f := A.hom) (b := ValuativeArc.genericPt) fun w ↦ Over.w _,
      ValuativeArc.genericPt_eq, ← Spec.map_comp]
    rfl
  have h_const₀ : specMap (constantCoeff (σ := X) (R := ℂ)) ≫ x = atGeneric U.expMap 0 :=
    hx.constantCoeff_comp.trans h_zero
  -- the value of a coordinate at zero, read on the complex and on the integral side
  have hc (y : Y) : ιₚ (constantCoeff (ofSection (z y) _ x)) =
      ((ofSection (z y) _ (integralZero (A := A) β) : valRingCp p) : ℂ_[p]) := by
    have h1 : constantCoeff (ofSection (z y) _ x) = ofSection (z y) _ (atGeneric U.expMap 0) := by
      rw [← h_const₀]
      exact (isRegularOn_ofSection (z y) (ofHom (constantCoeff (σ := X) (R := ℂ))) x hx_V).symm
    have h0' : LandsIn (atGeneric U.expMap 0) V := h_zero ▸ hV0
    have h2 := isRegularOn_ofSection (z y) (ofHom (ιₚ (p := p))) (atGeneric U.expMap 0) h0'
    have h3 := isRegularOn_ofSection (z y) (ofHom (valRingCp p).subtype) (integralZero (A := A) β)
      (h₀.comp _)
    rw [h1]
    exact h2.symm.trans ((congrArg (ofSection (z y) _) (specMap_comp_atGeneric_zero U hβ)).trans h3)
  have centered (y : Y) : constantCoeff (chartParam z β x y) = 0 := by
    rw [chartParam, map_sub, constantCoeff_map, constantCoeff_C, hc, sub_self]
  refine ⟨centered, comp_eq_comp_of_coords hV hz hx_f hx_V hβ hI_f hI_V ?_ _
    (coordinatePullback_C (chartParam z β x) centered)
    (constantCoeff_coordinatePullback (chartParam z β x) centered) fun y ↦ ?_⟩
  · rw [h_const₀, specMap_comp_atGeneric_zero U hβ, hI_const]
  · rw [hI_coords, map_add, coordinatePullback_C, coordinatePullback_X, chartParam]
    ring

end Chart

/-! ### The Taylor point of the exponential is additive -/

section Addition

open CartesianMonoidalCategory

variable {X O : Type} [Fintype X] [CommRing O] [ValuativeArc O]
  {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]

omit [ValuativeArc O] in
/-- A point of `A ×_S A` composed with the addition is the sum of its two components. -/
lemma comp_add_left_eq_add {B : CommRingCat} {b : Spec B ⟶ Spec ⟨O⟩} (y₁ y₂ : Over.mk b ⟶ A)
    (P : Spec B ⟶ (A ⊗ A).left) (h₁ : P ≫ (fst A A).left = y₁.left)
    (h₂ : P ≫ (snd A A).left = y₂.left) :
    P ≫ (AddMonObj.add : A ⊗ A ⟶ A).left = (y₁ + y₂).left := by
  have hP : P ≫ (A ⊗ A).hom = b := by
    rw [← Over.w (fst A A), ← Category.assoc, h₁]
    exact Over.w y₁
  let P' : Over.mk b ⟶ A ⊗ A := Over.homMk P hP
  have hP' : P' = lift y₁ y₂ :=
    CartesianMonoidalCategory.hom_ext _ _ (by ext; simpa [P'] using h₁) (by ext; simpa [P'] using h₂)
  change (P' ≫ AddMonObj.add).left = _
  rw [hP']
  rfl

variable (U : Uniformisation A (X → ℂ)) (t : X → ℂ)

/-- **Additivity of the Taylor point.** Let `x` be the Taylor point of the rescaled exponential.
In two sets of variables, `x` at the sum of the variables is the sum, in the group of points of
`A`, of `x` at the first and `x` at the second variables. -/
theorem taylorPoint_add {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x)
    {b : Spec (of (MvPowerSeries (Fin 2 × X) ℂ)) ⟶ Spec ⟨O⟩} (x₁ x₂ : Over.mk b ⟶ A)
    (h₁ : x₁.left = specMap (pull fun (k : Fin 2) (_ : X) ↦ if k = 0 then (1 : ℂ) else 0).toRingHom ≫ x)
    (h₂ : x₂.left = specMap (pull fun (k : Fin 2) (_ : X) ↦ if k = 1 then (1 : ℂ) else 0).toRingHom ≫ x) :
    specMap (pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom ≫ x = (x₁ + x₂).left := by
  -- the pair of the two exponentials, as a family of points of `A ×_S A`
  let E (k : Fin 2) (w : Fin 2 × X → ℂ) : Over.mk (ValuativeArc.genericPt (O := O)) ⟶ A :=
    toUnit _ ≫ U.expMap (t * fun i ↦ w (k, i))
  have hE (k : Fin 2) (w : Fin 2 × X → ℂ) :
      (E k w).left = atGeneric U.expMap (t * fun i ↦ w (k, i)) := rfl
  let Φ (w : Fin 2 × X → ℂ) : Spec (of ℂ) ⟶ (A ⊗ A).left := (lift (E 0 w) (E 1 w)).left
  have hfst (w : Fin 2 × X → ℂ) : Φ w ≫ (fst A A).left = (E 0 w).left := by
    rw [← Over.comp_left, lift_fst]
  have hsnd (w : Fin 2 × X → ℂ) : Φ w ≫ (snd A A).left = (E 1 w).left := by
    rw [← Over.comp_left, lift_snd]
  have hol (k : Fin 2) : HolomorphicAt
      (fun w : Fin 2 × X → ℂ ↦ atGeneric U.expMap (t * fun i ↦ w (k, i))) 0 :=
    (U.holomorphicAt (t * fun i ↦ (0 : Fin 2 × X → ℂ) (k, i))).comp
      (g := fun w : Fin 2 × X → ℂ ↦ t * fun i ↦ w (k, i)) (v₀ := 0)
      (((ContinuousLinearMap.pi fun i : X ↦ t i • ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 2 × X ↦ ℂ) (k, i)).analyticAt 0).congr
        (.of_forall fun w ↦ funext fun i ↦ by simp))
  have H : IsPullback (fst A A).left (snd A A).left A.hom A.hom :=
    IsPullback.of_hasPullback A.hom A.hom
  have hΦ : HolomorphicAt Φ 0 :=
    HasGermAt.of_isPullback H
      ((funext fun w ↦ (hfst w).trans (hE 0 w) :
        (fun w ↦ Φ w ≫ (fst A A).left) = _) ▸ hol 0)
      ((funext fun w ↦ (hsnd w).trans (hE 1 w) :
        (fun w ↦ Φ w ≫ (snd A A).left) = _) ▸ hol 1)
  obtain ⟨P, hP⟩ := exists_isTaylorPoint Φ hΦ
  have h_sel (k : Fin 2) (w : Fin 2 × X → ℂ) :
      (fun i : X ↦ ∑ k' : Fin 2, (if k' = k then (1 : ℂ) else 0) * w (k', i)) =
        fun i ↦ w (k, i) := by
    funext i
    simp [ite_mul]
  -- its components are the Taylor points in the first and in the second variables
  have hP₁ : P ≫ (fst A A).left = x₁.left := by
    rw [h₁]
    refine IsTaylorPoint.unique ?_ (hx.pull _)
    have h := hP.comp_hom (fst A A).left
    have h_eq : (fun w ↦ Φ w ≫ (fst A A).left) = fun w : Fin 2 × X → ℂ ↦
        atGeneric U.expMap (t * fun i ↦ ∑ k' : Fin 2, (if k' = 0 then (1 : ℂ) else 0) * w (k', i)) :=
      funext fun w ↦ by rw [hfst, hE, h_sel]
    rwa [h_eq] at h
  have hP₂ : P ≫ (snd A A).left = x₂.left := by
    rw [h₂]
    refine IsTaylorPoint.unique ?_ (hx.pull _)
    have h := hP.comp_hom (snd A A).left
    have h_eq : (fun w ↦ Φ w ≫ (snd A A).left) = fun w : Fin 2 × X → ℂ ↦
        atGeneric U.expMap (t * fun i ↦ ∑ k' : Fin 2, (if k' = 1 then (1 : ℂ) else 0) * w (k', i)) :=
      funext fun w ↦ by rw [hsnd, hE, h_sel]
    rwa [h_eq] at h
  -- its sum is the Taylor point at the sum of the variables
  rw [← comp_add_left_eq_add x₁ x₂ P hP₁ hP₂]
  refine IsTaylorPoint.unique (hx.pull _) ?_
  have h := hP.comp_hom (AddMonObj.add : A ⊗ A ⟶ A).left
  have h_eq : (fun w ↦ Φ w ≫ (AddMonObj.add : A ⊗ A ⟶ A).left) = fun w : Fin 2 × X → ℂ ↦
      atGeneric U.expMap (t * fun i ↦ ∑ k' : Fin 2, (1 : ℂ) * w (k', i)) := by
    funext w
    have h_sum : (t * fun i ↦ ∑ k' : Fin 2, (1 : ℂ) * w (k', i)) =
        (t * fun i ↦ w (0, i)) + t * fun i ↦ w (1, i) := by
      funext i
      simp [Fin.sum_univ_two, mul_add]
    rw [h_sum]
    change (lift (E 0 w) (E 1 w) ≫ AddMonObj.add).left =
      (toUnit _ ≫ U.expMap ((t * fun i ↦ w (0, i)) + t * fun i ↦ w (1, i))).left
    rw [map_add, comp_add]
    rfl
  rwa [h_eq] at h

end Addition

/-! ### The matched formal point -/

section Matched

open CartesianMonoidalCategory

variable {X Y O : Type} [Fintype X] [Fintype Y] [CommRing O] [ValuativeArc O]
  {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] {p : ℕ} [Fact p.Prime] [PadicPlace p]
  (U : Uniformisation A (X → ℂ)) (t : X → ℂ)
  {V : A.left.Opens} {z : Y → Γ(A.left, V)} {β : O →+* valRingCp p}

/-- **The matched formal point of an étale chart.** Let `A` be an abelian scheme over a valuation
ring `O` of `ℂ` with a uniformisation, `z` étale coordinates on an affine open `V` containing the
zero section, and `β` a ring map from `O` to the integers of `ℂ_p` compatible with `ιₚ`. If the
chart parameter of the Taylor point of `w ↦ exp (t * w)` has `p`-integral first derivatives at `0`,
there is a matched formal point: the complex point is that Taylor point, the integral point is the
formal point along `z`, the parameter is the chart parameter, and the group law is read off the
sum of the two universal integral points. -/
theorem exists_matchedFormalPoint_over (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left V)
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    (htan : ∀ x : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left,
      IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x →
        ∀ i y, ‖constantCoeff (pderiv i (chartParam z β x y))‖ ≤ 1) :
    ∃ M : MatchedFormalPoint (atGeneric U.expMap) t p Y,
      IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) M.complexPoint ∧
        M.param = chartParam z β M.complexPoint ∧
        M.integralPoint ≫ A.hom = specMap ((C (σ := Y)).comp β) ∧
        specMap (constantCoeff (σ := Y)) ≫ M.integralPoint = integralZero (A := A) β := by
  classical
  obtain ⟨x, hx⟩ := exists_isTaylorPoint _ (holomorphicAt_expMap_mul U t)
  have h_zero : (fun w : X → ℂ ↦ atGeneric U.expMap (t * w)) 0 = atGeneric U.expMap 0 := by simp
  have hV0 : LandsIn ((fun w : X → ℂ ↦ atGeneric U.expMap (t * w)) 0) V := by
    rw [h_zero, atGeneric_expMap_zero]
    exact h₀.comp _
  have hx_V : LandsIn x V := (hx hV0).1
  have hx_f : x ≫ A.hom = specMap ((C (σ := X) (R := ℂ)).comp (algebraMap O ℂ)) := by
    rw [hx.comp_eq_of_forall (f := A.hom) (b := ValuativeArc.genericPt) fun w ↦ Over.w _,
      ValuativeArc.genericPt_eq, ← Spec.map_comp]
    rfl
  -- the integral formal point along the chart
  have hz_f : integralZero (A := A) β ≫ A.hom = Spec.map (ofHom β) := by
    rw [integralZero, Category.assoc, Over.w]
    exact Category.comp_id _
  have hz_V : LandsIn (integralZero (A := A) β) V := h₀.comp _
  obtain ⟨I, ⟨hI_f, hI_V, hI_coords, hI_const⟩, -⟩ :=
    existsUnique_formalPoint (ι := Y) hV hz hz_f hz_V
  have hI_f' : I ≫ A.hom = specMap ((C (σ := Y) (R := valRingCp p)).comp β) := hI_f
  obtain ⟨centered, hcmp⟩ :=
    exists_compare_chartParam hV hz h₀ hβ hx hI_f' hI_V hI_coords hI_const
  -- the two copies of the complex and of the integral point, and the integral sum
  let aC (k : Fin 2) : Fin 2 → X → ℂ := fun k' _ ↦ if k' = k then 1 else 0
  let aV (k : Fin 2) : Fin 2 → Y → valRingCp p := fun k' _ ↦ if k' = k then 1 else 0
  let bC : Spec (of (MvPowerSeries (Fin 2 × X) ℂ)) ⟶ Spec ⟨O⟩ :=
    specMap ((C (σ := Fin 2 × X) (R := ℂ)).comp (algebraMap O ℂ))
  let bV : Spec (of (MvPowerSeries (Fin 2 × Y) (valRingCp p))) ⟶ Spec ⟨O⟩ :=
    specMap ((C (σ := Fin 2 × Y) (R := valRingCp p)).comp β)
  have hxk (k : Fin 2) : (specMap (pull (aC k)).toRingHom ≫ x) ≫ A.hom = bC := by
    rw [Category.assoc, hx_f, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ pull_C _ _))
  let x' (k : Fin 2) : Over.mk bC ⟶ A := Over.homMk (specMap (pull (aC k)).toRingHom ≫ x) (hxk k)
  have hIk (k : Fin 2) : (specMap (pull (aV k)).toRingHom ≫ I) ≫ A.hom = bV := by
    rw [Category.assoc, hI_f', ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ pull_C _ _))
  let I' (k : Fin 2) : Over.mk bV ⟶ A := Over.homMk (specMap (pull (aV k)).toRingHom ≫ I) (hIk k)
  let sumI : Spec (of (MvPowerSeries (Fin 2 × Y) (valRingCp p))) ⟶ A.left := (I' 0 + I' 1).left
  let T := chartParam z β x
  let cz (y : Y) : valRingCp p := ofSection (z y) _ (integralZero (A := A) β)
  let law (y : Y) : MvPowerSeries (Fin 2 × Y) (valRingCp p) := ofSection (z y) _ sumI - C (cz y)
  have hblock (v : Fin 2 × Y) : constantCoeff (block T v) = 0 :=
    (origin_pull _ _).trans (centered v.2)
  let ρ₂ := coordinatePullback (block T) hblock
  have h_const₀ : specMap (constantCoeff (σ := X) (R := ℂ)) ≫ x = atGeneric U.expMap 0 :=
    hx.constantCoeff_comp.trans h_zero
  have h_const : specMap (ιₚ (p := p)) ≫ specMap (constantCoeff (σ := X) (R := ℂ)) ≫ x =
      specMap (valRingCp p).subtype ≫ specMap (constantCoeff (σ := Y) (R := valRingCp p)) ≫ I := by
    rw [h_const₀, specMap_comp_atGeneric_zero U hβ, hI_const]
  -- (i) each copy of the complex point is the corresponding copy of the integral point
  have h_i (k : Fin 2) :
      specMap (MvPowerSeries.map (σ := Fin 2 × X) (ιₚ (p := p))) ≫ (x' k).left =
        specMap (ρ₂.comp (pull (aV k)).toRingHom) ≫ I := by
    refine comp_eq_comp_of_coords hV hz (Over.w (x' k)) (hx_V.comp _) hβ hI_f' hI_V ?_ _
      (fun c ↦ ?_) (fun F ↦ ?_) fun y ↦ ?_
    · have h1 : specMap (constantCoeff (σ := Fin 2 × X) (R := ℂ)) ≫ (x' k).left =
          specMap (constantCoeff (σ := X) (R := ℂ)) ≫ x := by
        change specMap _ ≫ specMap _ ≫ x = _
        rw [← Category.assoc, ← Spec.map_comp]
        exact congrArg (· ≫ x) (congrArg Spec.map
          (CommRingCat.hom_ext (RingHom.ext fun F ↦ origin_pull _ F)))
      rw [h1]
      exact h_const
    · change ρ₂ (pull (aV k) (C c)) = _
      rw [pull_C]
      exact coordinatePullback_C _ _ c
    · change constantCoeff (ρ₂ (pull (aV k) F)) = _
      rw [constantCoeff_coordinatePullback, origin_pull]
    · change ρ₂ (pull (aV k) (ofSection (z y) _ I)) =
        MvPowerSeries.map ιₚ (ofSection (z y) _ (specMap (pull (aC k)).toRingHom ≫ x))
      rw [hI_coords, map_add, pull_C, pull_X_single, map_add, coordinatePullback_C,
        coordinatePullback_X, isRegularOn_ofSection (z y) (ofHom (pull (aC k)).toRingHom) x hx_V]
      change _ = MvPowerSeries.map ιₚ (pull (aC k) (ofSection (z y) _ x))
      rw [map_pull]
      have h_a : (fun (k' : Fin 2) (i : X) ↦ ιₚ (aC k k' i)) =
          fun (k' : Fin 2) (_ : X) ↦ if k' = k then (1 : ℂ_[p]) else 0 := by
        funext k' i
        simp [aC, apply_ite]
      rw [h_a]
      change C (cz y : ℂ_[p]) + pull (fun k' _ ↦ if k' = k then 1 else 0) (T y) = _
      rw [show T y = MvPowerSeries.map ιₚ (ofSection (z y) _ x) - C (cz y : ℂ_[p]) from rfl,
        map_sub, pull_C]
      ring
  -- (ii) hence the sum of the complex copies is the sum of the integral copies
  let bP : Spec (of (MvPowerSeries (Fin 2 × X) ℂ_[p])) ⟶ Spec ⟨O⟩ :=
    specMap ((C (σ := Fin 2 × X) (R := ℂ_[p])).comp ((ιₚ (p := p)).comp (algebraMap O ℂ)))
  let G : Over.mk bP ⟶ Over.mk bC :=
    Over.homMk (specMap (MvPowerSeries.map (σ := Fin 2 × X) (ιₚ (p := p)))) (by
      change specMap _ ≫ specMap _ = specMap _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp)))
  let H' : Over.mk bP ⟶ Over.mk bV :=
    Over.homMk (specMap ρ₂) (by
      change specMap _ ≫ specMap _ = specMap _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦
        (coordinatePullback_C (block T) hblock (β a)).trans (congrArg C (hβ a)))))
  have h_ii (k : Fin 2) : G ≫ x' k = H' ≫ I' k := by
    ext
    change specMap _ ≫ (x' k).left = specMap ρ₂ ≫ specMap (pull (aV k)).toRingHom ≫ I
    rw [h_i k, ← Category.assoc, ← Spec.map_comp]
    rfl
  have h_add : specMap (pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom ≫ x =
      (x' 0 + x' 1).left := taylorPoint_add U t hx (x' 0) (x' 1) rfl rfl
  have h_star : specMap (MvPowerSeries.map (σ := Fin 2 × X) (ιₚ (p := p))) ≫
      (specMap (pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom ≫ x) = specMap ρ₂ ≫ sumI := by
    rw [h_add]
    change (G ≫ (x' 0 + x' 1)).left = (H' ≫ (I' 0 + I' 1)).left
    rw [comp_add, comp_add, h_ii 0, h_ii 1]
  -- (iii) the integral sum lands in the chart: its constant term is zero
  have hsum_V : LandsIn sumI V := by
    refine landsIn_of_constantCoeff ?_
    let K : Over.mk (specMap β) ⟶ Over.mk bV :=
      Over.homMk (specMap (constantCoeff (σ := Fin 2 × Y) (R := valRingCp p))) (by
        change specMap _ ≫ specMap _ = specMap _
        rw [← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp)))
    have h0left : (0 : Over.mk (specMap β) ⟶ A).left = integralZero (A := A) β := by
      have h := congrArg (fun k ↦ k.left) (comp_zero (toUnit (Over.mk (specMap β))) :
        toUnit _ ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A) = 0)
      exact h.symm
    have hK (k : Fin 2) : K ≫ I' k = 0 := by
      ext
      change specMap _ ≫ specMap (pull (aV k)).toRingHom ≫ I = (0 : Over.mk (specMap β) ⟶ A).left
      rw [← Category.assoc, ← Spec.map_comp, h0left, ← hI_const]
      exact congrArg (· ≫ I) (congrArg Spec.map
        (CommRingCat.hom_ext (RingHom.ext fun F ↦ origin_pull _ F)))
    change LandsIn (K ≫ (I' 0 + I' 1)).left V
    rw [comp_add, hK, hK, add_zero, h0left]
    exact hz_V
  -- (iv) the addition formula
  have h_addition (y : Y) : pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ_[p])) (T y) =
      (seriesToCp (law y)).subst (block T) := by
    have hx_s_V : LandsIn (specMap (pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom ≫ x) V :=
      hx_V.comp _
    have e1 : (seriesToCp (law y)).subst (block T) = ρ₂ (law y) :=
      (substAlgHom_apply (hasSubst_of_constantCoeff_zero hblock) _).symm
    have e2 : ρ₂ (ofSection (z y) _ sumI) = MvPowerSeries.map ιₚ
        (pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)) (ofSection (z y) _ x)) :=
      ((isRegularOn_ofSection (z y) (ofHom ρ₂) sumI hsum_V).symm.trans
        (congrArg (ofSection (z y) _) h_star.symm)).trans
        ((isRegularOn_ofSection (z y)
          (ofHom (MvPowerSeries.map (σ := Fin 2 × X) (ιₚ (p := p)))) _ hx_s_V).trans
          (congrArg (MvPowerSeries.map ιₚ) (isRegularOn_ofSection (z y)
            (ofHom (pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom) x hx_V)))
    rw [e1]
    change _ = ρ₂ (ofSection (z y) _ sumI - C (cz y))
    rw [map_sub, e2, map_pull, coordinatePullback_C]
    have h_one : (fun (k : Fin 2) (i : X) ↦ ιₚ ((fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)) k i)) =
        fun _ _ ↦ (1 : ℂ_[p]) := by
      funext k i
      simp
    rw [h_one, show T y = MvPowerSeries.map ιₚ (ofSection (z y) _ x) - C (cz y : ℂ_[p]) from rfl,
      map_sub, pull_C]
  exact ⟨{ complexPoint := x
           reads := hx.readsMarkedGerms t
           integralPoint := I
           param := T
           centered := centered
           law := law
           addition := h_addition
           tangent := htan x hx
           compare := hcmp }, hx, rfl, hI_f', hI_const⟩

/-- The matched point reads the Taylor expansion in the given chart. -/
theorem exists_matchedFormalPoint (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left V)
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    (htan : ∀ x : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left,
      IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x →
        ∀ i y, ‖constantCoeff (pderiv i (chartParam z β x y))‖ ≤ 1) :
    ∃ M : MatchedFormalPoint (atGeneric U.expMap) t p Y,
      IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) M.complexPoint ∧
        M.param = chartParam z β M.complexPoint := by
  obtain ⟨M, hM, hparam, _, _⟩ := exists_matchedFormalPoint_over U t hV hz h₀ hβ htan
  exact ⟨M, hM, hparam⟩

end Matched

end New.MarkedFrame
