import New.Derivatives.Vacuum.EtaleMatchedPoint
import Lib.Shimura.AbelianScheme.DoublingRationality

/-!
# The exponential map in étale coordinates is rational over the field of the chart

Let `A` be a commutative group scheme over a countable field `K ⊆ ℂ` and `A'` its complex fibre,
uniformised by `U : X → ℂ ⟶ A'(ℂ)`. Let `z` be étale coordinates on an affine open `V` of `A`
containing the zero section, and `t` scales of the Lie coordinates. The coordinates `z i`, read on
the Taylor point of `w ↦ exp (t * w)`, are power series over `ℂ` in the Lie coordinates
(`New.MarkedFrame.rationalChartSeries`). If their linear terms have coefficients in `K` and are
linearly independent over `K` (the scaled coordinate vectors `t j • e_j` form a `K`-rational basis
of the tangent space), then all their coefficients lie in `K`
(`New.MarkedFrame.coeff_rationalChartSeries_mem_range`).

The proof reads the doubling equation on the two formal points: the Taylor point `x` satisfies
`x (2 X) = [2] ∘ x` (`New.MarkedFrame.taylorPoint_rescale_two`), it is the universal formal
point `I` of the chart over `K` pulled back along the substitution of its coordinates, and the
coordinates of `[2] ∘ I` are series over `K`. The statement then follows from
`New.coeff_mem_range_of_subst_doubling`.

## Relation to the literature

Known: the exponential of a commutative algebraic group over a field `K` of characteristic zero is
given, in `K`-rational formal coordinates and a `K`-rational basis of the Lie algebra, by power
series over `K` (the inverse of the formal logarithm; Bourbaki, *Groupes et algèbres de Lie*, III
§7; Serre, *Lie algebras and Lie groups*, LG 5).
-/

noncomputable section

namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry MvPowerSeries CommRingCat PointFn
open scoped MonoidalCategory

/-! ### Doubling of a Taylor point -/

section Doubling

variable {X : Type} [Fintype X] {S : Scheme.{0}} {e : (X → ℂ) → (Spec (of ℂ) ⟶ S)}

/-- The restriction to a line of the series `F (2 X)`. -/
lemma alongLine_rescale_two (v : X → ℂ) (F : MvPowerSeries X ℂ) :
    alongLine v (rescale (fun _ : X ↦ (2 : ℂ)) F) = alongLine ((2 : ℂ) • v) F := by
  simp only [alongLine, RingHom.comp_apply]
  rw [rescale_rescale]
  have h : (fun _ : X ↦ (2 : ℂ)) * v = (2 : ℂ) • v := by
    funext i
    simp
  rw [h]

/-- The restriction to a line of the series `F (ρ X)`. -/
lemma alongLine_rescale (ρ v : X → ℂ) (F : MvPowerSeries X ℂ) :
    alongLine v (rescale ρ F) = alongLine (ρ * v) F := by
  simp only [alongLine, RingHom.comp_apply]
  rw [rescale_rescale]

/-- The Taylor point of the family `w ↦ e (ρ * w)` is the Taylor point of `e` at `ρ X`. -/
theorem IsTaylorPoint.reparam {x : Spec (of (MvPowerSeries X ℂ)) ⟶ S}
    (hx : IsTaylorPoint e x) (ρ : X → ℂ) :
    IsTaylorPoint (fun w ↦ e (ρ * w)) (specMap (rescale ρ) ≫ x) := by
  intro U h0
  have h0' : LandsIn (e 0) U := by simpa using h0
  refine ⟨(hx h0').1.comp _, fun g hg v ↦ ?_⟩
  rw [hg (ofHom (rescale ρ)) x (hx h0').1]
  refine (alongLine_rescale ρ v _).trans (((hx h0').2 g hg _).trans ?_)
  refine congrArg taylorAtZero (funext fun c ↦ ?_)
  change g _ (e (c • (ρ * v))) = g _ (e (ρ * c • v))
  rw [mul_smul_comm]

/-- The Taylor point of the family `w ↦ e (2 w)` is the Taylor point of `e` at `2 X`. -/
theorem IsTaylorPoint.rescale_two {x : Spec (of (MvPowerSeries X ℂ)) ⟶ S}
    (hx : IsTaylorPoint e x) :
    IsTaylorPoint (fun w ↦ e ((2 : ℂ) • w))
      (specMap (rescale (fun _ : X ↦ (2 : ℂ))) ≫ x) := by
  intro U h0
  have h0' : LandsIn (e 0) U := by simpa using h0
  refine ⟨(hx h0').1.comp _, fun g hg v ↦ ?_⟩
  rw [hg (ofHom (rescale (fun _ : X ↦ (2 : ℂ)))) x (hx h0').1]
  refine (alongLine_rescale_two v _).trans (((hx h0').2 g hg _).trans ?_)
  refine congrArg taylorAtZero (funext fun c ↦ ?_)
  rw [smul_comm]

variable {A' : Over (Spec (of ℂ))} [IsAbelianScheme A'] (U : Uniformisation A' (X → ℂ))
  (t : X → ℂ)

/-- **The Taylor point of the exponential and an endomorphism.** If the endomorphism `r` of the
variety acts on the Lie coordinates by the multipliers `ρ`, the Taylor point of `w ↦ exp (t * w)`
at `ρ X` is its image under `r`. -/
theorem taylorPoint_rescale_of_comp {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x) (ρ : X → ℂ) (r : A' ⟶ A')
    (hr : ∀ v : X → ℂ, U.expMap (ρ * v) = U.expMap v ≫ r) :
    specMap (rescale ρ) ≫ x = x ≫ r.left := by
  refine (hx.reparam ρ).unique ?_
  have h := hx.comp_hom r.left
  have hfam : (fun w : X → ℂ ↦ atGeneric U.expMap (t * (ρ * w))) =
      fun w ↦ atGeneric U.expMap (t * w) ≫ r.left := by
    funext w
    rw [mul_left_comm, atGeneric_eq]
    change (U.expMap (ρ * (t * w))).left = (U.expMap (t * w) ≫ r).left
    rw [hr]
  rw [hfam]
  exact h

/-- **Doubling of the Taylor point of the exponential.** The Taylor point of `w ↦ exp (t * w)`
at `2 X` is its image under multiplication by `2`. -/
theorem taylorPoint_rescale_two {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x) :
    specMap (rescale (fun _ : X ↦ (2 : ℂ))) ≫ x = x ≫ (2 • 𝟙 A').left := by
  refine hx.rescale_two.unique ?_
  have h := hx.comp_hom (2 • 𝟙 A').left
  have hfam : (fun w : X → ℂ ↦ atGeneric U.expMap (t * (2 : ℂ) • w)) =
      fun w ↦ atGeneric U.expMap (t * w) ≫ (2 • 𝟙 A').left := by
    funext w
    have h2 : t * (2 : ℂ) • w = (2 : ℕ) • (t * w) := by
      funext i
      simp
      ring
    rw [h2, atGeneric_eq]
    change (U.expMap ((2 : ℕ) • (t * w))).left = (U.expMap (t * w) ≫ (2 • 𝟙 A')).left
    rw [map_nsmul, comp_nsmul, Category.comp_id]
  rw [hfam]
  exact h

end Doubling

/-! ### The coordinates of the Taylor point over the field of the chart -/

section Rational

variable {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (of K))} [AddObj A]
  {A' : Over (Spec (of ℂ))} [IsAbelianScheme A']
  {p : (Over.map (specMap (algebraMap K ℂ))).obj A' ⟶ A}
  {X ι : Type} [Fintype X] [Fintype ι] {V : A.left.Opens} (z : ι → Γ(A.left, V))

/-- The value of the coordinate `z i` at the zero section. -/
def chartZero (i : ι) : K := ofSection (z i) (of K) (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left

/-- The coordinates `z i` read on a complex formal point of the fibre, minus their values at the
zero section: power series over `ℂ` in the Lie coordinates. -/
def rationalChartSeries (p : (Over.map (specMap (algebraMap K ℂ))).obj A' ⟶ A)
    (x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left) (i : ι) : MvPowerSeries X ℂ :=
  ofSection (z i) _ (x ≫ p.left) - C (algebraMap K ℂ (chartZero z i))

variable {z} (U : Uniformisation A' (X → ℂ)) (t : X → ℂ)

omit [Fintype ι] in
/-- The chart series have no constant term. -/
lemma constantCoeff_rationalChartSeries
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V)
    {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x) (i : ι) :
    constantCoeff (rationalChartSeries z p x i) = 0 := by
  let b : of K ⟶ of ℂ := ofHom (algebraMap K ℂ)
  let x₀ : Spec (of K) ⟶ A.left := (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left
  let x₀' : Spec (of ℂ) ⟶ A.left := Spec.map b ≫ x₀
  have h₀' : LandsIn x₀' V := h₀.comp _
  have hzero : atGeneric U.expMap 0 ≫ p.left = x₀' := by
    rw [atGeneric_eq]
    change (U.expMap 0).left ≫ p.left = x₀'
    rw [map_zero]
    have := h.pullSection_comp (0 : 𝟙_ (Over (Spec (of K))) ⟶ A)
    rwa [map_zero] at this
  have hxK_const : specMap (constantCoeff (σ := X) (R := ℂ)) ≫ x ≫ p.left = x₀' := by
    rw [← Category.assoc, hx.constantCoeff_comp]
    simpa using hzero
  have hxK_V : LandsIn (x ≫ p.left) V :=
    landsIn_of_constantCoeff (by rw [hxK_const]; exact h₀')
  have h1 := isRegularOn_ofSection (z i) (ofHom (constantCoeff (σ := X) (R := ℂ))) (x ≫ p.left)
    hxK_V
  change ofSection (z i) _ (specMap (constantCoeff (σ := X) (R := ℂ)) ≫ x ≫ p.left) = _ at h1
  rw [hxK_const] at h1
  have h2 := isRegularOn_ofSection (z i) b x₀ h₀
  change constantCoeff (ofSection (z i) _ (x ≫ p.left) - C (algebraMap K ℂ (chartZero z i))) = 0
  rw [map_sub, constantCoeff_C, sub_eq_zero]
  exact h1.symm.trans h2

/-- **The equation of an endomorphism on the chart series.** Let `r` be an endomorphism of `A`
over `K` that fixes the zero section, `r'` an endomorphism of the complex fibre lying over it
that acts on the Lie coordinates by the multipliers `ρ`. Then the coordinates of `r` on the
universal formal point of the chart are series `d` over `K` without constant term, and the chart
series `c` of the exponential satisfy `d (c (X)) = c (ρ X)`. -/
theorem exists_subst_rationalChartSeries_eq_rescale
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V)
    {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x)
    (ρ : X → ℂ) (r : A ⟶ A) (r' : A' ⟶ A')
    (hr : ∀ v : X → ℂ, U.expMap (ρ * v) = U.expMap v ≫ r')
    (hrr : r'.left ≫ p.left = p.left ≫ r.left)
    (hr0 : (0 : 𝟙_ (Over (Spec (of K))) ⟶ A) ≫ r = 0) :
    ∃ d : ι → MvPowerSeries ι K, (∀ i, constantCoeff (d i) = 0) ∧
      ∀ i, subst (rationalChartSeries z p x) (d i) =
        rescale ρ (rationalChartSeries z p x i) := by
  classical
  let b : of K ⟶ of ℂ := ofHom (algebraMap K ℂ)
  let x₀ : Spec (of K) ⟶ A.left := (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left
  have hx₀ : x₀ ≫ A.hom = Spec.map (𝟙 (of K)) := by
    rw [Spec.map_id]
    exact Over.w (0 : 𝟙_ (Over (Spec (of K))) ⟶ A)
  -- the universal formal point of the chart over `K`
  obtain ⟨I, ⟨hI_f, hI_V, hI_coords, hI_const⟩, -⟩ :=
    existsUnique_formalPoint (ι := ι) hV hz hx₀ h₀
  -- the complex zero point of `A`, and the formal point `x` pushed to `A`
  let x₀' : Spec (of ℂ) ⟶ A.left := Spec.map b ≫ x₀
  have hx₀' : x₀' ≫ A.hom = Spec.map b := by
    change (Spec.map b ≫ x₀) ≫ A.hom = _
    rw [Category.assoc, hx₀, Spec.map_id, Category.comp_id]
  have h₀' : LandsIn x₀' V := h₀.comp _
  let xK : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left := x ≫ p.left
  -- the zero point of the fibre goes to the complex zero point of `A`
  have hzero : atGeneric U.expMap 0 ≫ p.left = x₀' := by
    rw [atGeneric_eq]
    change (U.expMap 0).left ≫ p.left = x₀'
    rw [map_zero]
    have := h.pullSection_comp (0 : 𝟙_ (Over (Spec (of K))) ⟶ A)
    rwa [map_zero] at this
  have hxK_const : specMap (constantCoeff (σ := X) (R := ℂ)) ≫ xK = x₀' := by
    change specMap _ ≫ x ≫ p.left = _
    rw [← Category.assoc, hx.constantCoeff_comp]
    simpa using hzero
  have hxK_V : LandsIn xK V := landsIn_of_constantCoeff (by rw [hxK_const]; exact h₀')
  have hxK_f : xK ≫ A.hom = Spec.map (b ≫ ofHom MvPowerSeries.C) := by
    have h1 : x ≫ A'.hom = specMap (C (σ := X) (R := ℂ)) ≫ 𝟙 _ :=
      hx.comp_eq_of_forall (b := 𝟙 _) fun w ↦ by
        rw [atGeneric_eq]
        exact Over.w (U.expMap (t * w))
    change (x ≫ p.left) ≫ A.hom = _
    rw [Category.assoc, Over.w p]
    change x ≫ A'.hom ≫ specMap (algebraMap K ℂ) = _
    rw [← Category.assoc, h1, Category.comp_id, Spec.map_comp]
  -- the coordinates of `xK`
  let l : ι → MvPowerSeries X ℂ := fun i ↦ ofSection (z i) _ xK
  have hl0 (i : ι) : constantCoeff (l i) = algebraMap K ℂ (chartZero z i) := by
    have h1 := isRegularOn_ofSection (z i) (ofHom (constantCoeff (σ := X) (R := ℂ))) xK hxK_V
    change ofSection (z i) _ (specMap (constantCoeff (σ := X) (R := ℂ)) ≫ xK) = _ at h1
    rw [hxK_const] at h1
    have h2 := isRegularOn_ofSection (z i) b x₀ h₀
    exact h1.symm.trans h2
  let c : ι → MvPowerSeries X ℂ := rationalChartSeries z p x
  have hc (i : ι) : constantCoeff (c i) = 0 := by
    change constantCoeff (l i - C (algebraMap K ℂ (chartZero z i))) = 0
    rw [map_sub, hl0, constantCoeff_C, sub_self]
  have hsc := hasSubst_of_constantCoeff_zero (S := ℂ) hc
  let φ : MvPowerSeries ι K →ₐ[K] MvPowerSeries X ℂ := substAlgHom hsc
  have hφC (r : K) : φ (C r) = C (algebraMap K ℂ r) := by
    have h1 := φ.commutes r
    rwa [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply] at h1
  have hφX (i : ι) : φ (MvPowerSeries.X i) = c i := substAlgHom_X hsc i
  have hφconst (f : MvPowerSeries ι K) : constantCoeff (φ f) = algebraMap K ℂ (constantCoeff f) := by
    have h1 : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
    have h2 : constantCoeff (φ (f - C (constantCoeff f))) = 0 := by
      rw [coe_substAlgHom]
      exact constantCoeff_subst_eq_zero hsc hc (by simp)
    rw [h1, map_add, map_add, hφC, constantCoeff_C, h2, add_zero]
    simp
  -- `xK` is the universal point pulled back along `φ`
  have hfac : xK = specMap φ.toRingHom ≫ I := by
    obtain ⟨y, -, huniq⟩ := existsUnique_formalPoint_of_coords (σ := X) hV hz hx₀' h₀' l
      fun i ↦ (hl0 i).trans (isRegularOn_ofSection (z i) b x₀ h₀).symm
    have h1 : xK = y := huniq xK ⟨hxK_f, hxK_V, fun _ ↦ rfl, hxK_const⟩
    have hV' : LandsIn (specMap φ.toRingHom ≫ I) V := hI_V.comp _
    have h2 : specMap φ.toRingHom ≫ I = y := by
      refine huniq _ ⟨?_, hV', fun i ↦ ?_, ?_⟩
      · rw [Category.assoc, hI_f, ← Spec.map_comp]
        refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
        exact hφC r
      · have h3 := isRegularOn_ofSection (z i) (ofHom φ.toRingHom) I hI_V
        change ofSection (z i) _ (specMap φ.toRingHom ≫ I) = φ (ofSection (z i) _ I) at h3
        rw [h3, hI_coords, map_add, hφC, hφX]
        change _ + (l i - C (algebraMap K ℂ (chartZero z i))) = l i
        exact add_sub_cancel _ _
      · rw [← Category.assoc, ← Spec.map_comp]
        have h4 : ofHom φ.toRingHom ≫ ofHom (constantCoeff (σ := X) (R := ℂ)) =
            ofHom (constantCoeff (σ := ι) (R := K)) ≫ b :=
          CommRingCat.hom_ext (RingHom.ext fun f ↦ hφconst f)
        rw [h4, Spec.map_comp, Category.assoc, hI_const]
    exact h1.trans h2.symm
  -- the coordinates of the image of the universal point under `r`
  let I2 : Spec (of (MvPowerSeries ι K)) ⟶ A.left := I ≫ r.left
  have hI2_const : specMap (constantCoeff (σ := ι) (R := K)) ≫ I2 = x₀ := by
    change specMap _ ≫ I ≫ r.left = _
    rw [← Category.assoc, hI_const]
    change ((0 : 𝟙_ (Over (Spec (of K))) ⟶ A) ≫ r).left = _
    rw [hr0]
  have hI2_V : LandsIn I2 V := landsIn_of_constantCoeff (by rw [hI2_const]; exact h₀)
  let d : ι → MvPowerSeries ι K := fun i ↦ ofSection (z i) _ I2 - C (chartZero z i)
  have hd (i : ι) : constantCoeff (d i) = 0 := by
    have h1 := isRegularOn_ofSection (z i) (ofHom (constantCoeff (σ := ι) (R := K))) I2 hI2_V
    change ofSection (z i) _ (specMap (constantCoeff (σ := ι) (R := K)) ≫ I2) = _ at h1
    rw [hI2_const] at h1
    change constantCoeff (ofSection (z i) _ I2 - C (chartZero z i)) = 0
    rw [map_sub, constantCoeff_C, sub_eq_zero]
    exact h1.symm
  -- the equation of `r`
  have hdouble : specMap (rescale ρ) ≫ xK = xK ≫ r.left := by
    change specMap _ ≫ x ≫ p.left = (x ≫ p.left) ≫ _
    rw [← Category.assoc, taylorPoint_rescale_of_comp U t hx ρ r' hr, Category.assoc,
      Category.assoc, hrr]
  refine ⟨d, hd, fun i ↦ ?_⟩
  have h1 := isRegularOn_ofSection (z i) (ofHom (rescale ρ)) xK hxK_V
  change ofSection (z i) _ (specMap (rescale ρ) ≫ xK) = rescale ρ (l i) at h1
  have h2 := isRegularOn_ofSection (z i) (ofHom φ.toRingHom) I2 hI2_V
  change ofSection (z i) _ (specMap φ.toRingHom ≫ I2) = φ (ofSection (z i) _ I2) at h2
  have h3 : specMap φ.toRingHom ≫ I2 = xK ≫ r.left := by
    change specMap φ.toRingHom ≫ I ≫ _ = _
    rw [← Category.assoc, ← hfac]
  rw [h3, ← hdouble, h1] at h2
  have h4 : ofSection (z i) _ I2 = d i + C (chartZero z i) := by
    change _ = (ofSection (z i) _ I2 - C (chartZero z i)) + C (chartZero z i)
    ring
  rw [h4, map_add, hφC] at h2
  have h5 : l i = c i + C (algebraMap K ℂ (chartZero z i)) := by
    change l i = (l i - C (algebraMap K ℂ (chartZero z i))) + C (algebraMap K ℂ (chartZero z i))
    ring
  rw [h5, map_add] at h2
  have h6 : rescale ρ (C (algebraMap K ℂ (chartZero z i))) =
      C (algebraMap K ℂ (chartZero z i)) := by
    ext n
    rw [coeff_rescale, coeff_C]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]
  rw [h6] at h2
  have h7 : φ (d i) = subst c (d i) := congrFun (coe_substAlgHom hsc) (d i)
  rw [← h7]
  exact (add_right_cancel h2).symm

/-- **The matrix of an endomorphism on the linear terms of the chart series.** In the situation
of `exists_subst_rationalChartSeries_eq_rescale`, there is a matrix `M` over `K` (the differential
of `r` at the origin in the chart) such that the linear terms `J` of the chart series satisfy
`M J = J diag ρ`: the columns of `J` are eigenvectors of `M` with the eigenvalues `ρ s`. -/
theorem exists_matrix_linear_rationalChartSeries
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V)
    {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x)
    (ρ : X → ℂ) (r : A ⟶ A) (r' : A' ⟶ A')
    (hr : ∀ v : X → ℂ, U.expMap (ρ * v) = U.expMap v ≫ r')
    (hrr : r'.left ≫ p.left = p.left ≫ r.left)
    (hr0 : (0 : 𝟙_ (Over (Spec (of K))) ⟶ A) ≫ r = 0) :
    ∃ M : ι → ι → K, ∀ i s,
      ∑ k, algebraMap K ℂ (M i k) * coeff (Finsupp.single s 1) (rationalChartSeries z p x k) =
        ρ s * coeff (Finsupp.single s 1) (rationalChartSeries z p x i) := by
  classical
  obtain ⟨d, hd, hdc⟩ :=
    exists_subst_rationalChartSeries_eq_rescale U t h hV hz h₀ hx ρ r r' hr hrr hr0
  refine ⟨fun i k ↦ coeff (Finsupp.single k 1) (d i), fun i s ↦ ?_⟩
  rw [← coeff_single_subst (constantCoeff_rationalChartSeries U t h h₀ hx) (d i) (hd i) s, hdc,
    coeff_rescale]
  have hprod : ((Finsupp.single s 1 : X →₀ ℕ).prod fun s m ↦ ρ s ^ m) = ρ s := by
    rw [Finsupp.prod_single_index (by simp)]
    exact pow_one _
  rw [hprod]

/-- **Rationality of the exponential in étale coordinates.** If the linear terms of the chart
coordinates along the scaled exponential have coefficients in `K` and are linearly independent
over `K`, then all the coefficients of the coordinates lie in `K`. -/
theorem coeff_rationalChartSeries_mem_range [Countable K]
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V)
    {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x)
    (hlin : ∀ i s, coeff (Finsupp.single s 1) (rationalChartSeries z p x i) ∈
      (algebraMap K ℂ).range)
    (hJ : ∀ a : ι → K, (∀ s : X, ∑ k, algebraMap K ℂ (a k) *
      coeff (Finsupp.single s 1) (rationalChartSeries z p x k) = 0) → a = 0)
    (i : ι) (e : X →₀ ℕ) :
    coeff e (rationalChartSeries z p x i) ∈ (algebraMap K ℂ).range := by
  have hr : ∀ v : X → ℂ, U.expMap ((fun _ : X ↦ (2 : ℂ)) * v) = U.expMap v ≫ (2 • 𝟙 A') := by
    intro v
    have h2 : (fun _ : X ↦ (2 : ℂ)) * v = (2 : ℕ) • v := by
      funext i
      simp
    rw [h2, map_nsmul, comp_nsmul, Category.comp_id]
  obtain ⟨d, hd, hdc⟩ := exists_subst_rationalChartSeries_eq_rescale U t h hV hz h₀ hx
    (fun _ : X ↦ (2 : ℂ)) (2 • 𝟙 A) (2 • 𝟙 A') hr (h.nsmul_id_comp 2) (by simp [comp_nsmul])
  exact coeff_mem_range_of_subst_doubling d hd _
    (constantCoeff_rationalChartSeries U t h h₀ hx) hdc hlin hJ i e

/-- **The chart series over the field of the chart.** Under the hypotheses of
`coeff_rationalChartSeries_mem_range` there are power series over `K`, without constant term,
whose images over `ℂ` are the coordinates of the chart along the scaled exponential. -/
theorem exists_map_eq_rationalChartSeries [Countable K]
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V)
    {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x)
    (hlin : ∀ i s, coeff (Finsupp.single s 1) (rationalChartSeries z p x i) ∈
      (algebraMap K ℂ).range)
    (hJ : ∀ a : ι → K, (∀ s : X, ∑ k, algebraMap K ℂ (a k) *
      coeff (Finsupp.single s 1) (rationalChartSeries z p x k) = 0) → a = 0) :
    ∃ T : ι → MvPowerSeries X K,
      (∀ i, (T i).map (algebraMap K ℂ) = rationalChartSeries z p x i) ∧
      ∀ i, constantCoeff (T i) = 0 := by
  choose a ha using fun (i : ι) (e : X →₀ ℕ) ↦
    coeff_rationalChartSeries_mem_range U t h hV hz h₀ hx hlin hJ i e
  let T : ι → MvPowerSeries X K := fun i e ↦ a i e
  have hT (i : ι) (e : X →₀ ℕ) : coeff e (T i) = a i e := rfl
  have hmap (i : ι) : (T i).map (algebraMap K ℂ) = rationalChartSeries z p x i := by
    ext e
    rw [coeff_map, hT, ha]
  refine ⟨T, hmap, fun i ↦ ?_⟩
  apply (algebraMap K ℂ).injective
  rw [map_zero, ← constantCoeff_map, hmap]
  exact constantCoeff_rationalChartSeries U t h h₀ hx i

end Rational

end New.MarkedFrame
