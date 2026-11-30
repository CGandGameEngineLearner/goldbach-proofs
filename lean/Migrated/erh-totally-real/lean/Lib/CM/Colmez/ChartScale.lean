import Lib.CM.Colmez.LieLattice

/-!
# Rescaling a chart at the origin by functions that are constant along the base

Let `A` be a commutative group scheme over `S` and `z` a chart at the origin over a point
`s : Spec B ⟶ S` (`New.IsLieChart`), on an open `V`. Let `V' ≤ V` be an open and `u i` unit
sections over `V'` that are **constant along the base** (`New.IsBaseConstant`): two points of
`V'` with the same image in `S` give `u i` the same value. Then

* `New.IsEtaleChart.scale`: the functions `u i * z i` are étale coordinates on `V'`;
* `New.IsLieChart.scale`: they are a chart at the origin over `s`, as soon as the zero points lie
  in `V'`; the matrices of the action are conjugated by the diagonal matrix of the values `G i`
  of the `u i` at the zero point over `s`, and on tangent vectors the new coordinates are `G i`
  times the old ones (`New.tangentCoords_scaleChart`);
* `New.Arakelov.mem_lieLattice_scaleChart_iff`: over the integers of a number field, the Lie
  lattice in the new chart is the Lie lattice in the old one, multiplied coordinatewise by `G`.

The use: the integral tangent vectors in one coordinate direction of a chart form a fractional
ideal; when it is principal, rescaling that coordinate by a generator makes the coordinate vector
a generator of the integral line.
-/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry CommRingCat

variable {S : Scheme.{0}} {A : Over S} {ι : Type} {V V' : A.left.Opens}

/-- The section `u` over `V'` is constant along the base: at two points of `V'` with the same
image in `S` it takes the same value. -/
def IsBaseConstant (u : Γ(A.left, V')) : Prop :=
  ∀ ⦃C : CommRingCat⦄ (x x' : Spec C ⟶ A.left), LandsIn x V' → LandsIn x' V' →
    x ≫ A.hom = x' ≫ A.hom → PointFn.ofSection u C x = PointFn.ofSection u C x'

/-- The chart `z` on `V`, restricted to `V' ≤ V` and multiplied coordinatewise by the sections
`u i` over `V'`. -/
def scaleChart (hV : V' ≤ V) (u : ι → Γ(A.left, V')) (z : ι → Γ(A.left, V)) :
    ι → Γ(A.left, V') :=
  fun i ↦ u i * A.left.presheaf.map (homOfLE hV).op (z i)

/-- The value of a rescaled coordinate at a point of `V'`. -/
lemma ofSection_scaleChart (hV : V' ≤ V) (u : ι → Γ(A.left, V')) (z : ι → Γ(A.left, V)) (i : ι)
    {C : CommRingCat} {x : Spec C ⟶ A.left} (hx : LandsIn x V') :
    PointFn.ofSection (scaleChart hV u z i) C x =
      PointFn.ofSection (u i) C x * PointFn.ofSection (z i) C x := by
  have h := congrFun (congrFun (map_mul (PointFn.ofSection (X := A.left) (U := V')) (u i)
    (A.left.presheaf.map (homOfLE hV).op (z i))) C) x
  rw [scaleChart, h, Pi.mul_apply, Pi.mul_apply,
    PointFn.ofSection_map (s := z i) (homOfLE hV).op hx]

/-- A unit section has unit values at the points of its open. -/
lemma isUnit_ofSection {u : Γ(A.left, V')} (hu : IsUnit u) {C : CommRingCat} {x : Spec C ⟶ A.left}
    (hx : LandsIn x V') : IsUnit (PointFn.ofSection u C x) := by
  rw [PointFn.ofSection_eq hx]
  exact hu.map (PointFn.evalSection x hx).hom

/-- **Rescaled étale coordinates are étale coordinates.** If `z` are étale coordinates on `V` and
`u i` are unit sections over `V' ≤ V` that are constant along the base, the functions
`u i * z i` are étale coordinates on `V'`. -/
theorem IsEtaleChart.scale (hV : V' ≤ V) {z : ι → Γ(A.left, V)} (hz : IsEtaleChart A.hom V z)
    {u : ι → Γ(A.left, V')} (hu : ∀ i, IsUnit (u i)) (hc : ∀ i, IsBaseConstant (u i)) :
    IsEtaleChart A.hom V' (scaleChart hV u z) := by
  intro C D ψ hψ t x l hx hxt hl
  have hxV : LandsIn x V := hx.mono hV
  -- a first lift of `x`, to read the values of the `u i` on the lifts
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ι → C, ψ ∘ l₀ = (fun s ↦ PointFn.ofSection s D x) ∘ z := by
    choose l₀ hl₀ using fun i ↦ hψ.coe_surjective (PointFn.ofSection (z i) D x)
    exact ⟨l₀, funext hl₀⟩
  obtain ⟨y₀, ⟨hy₀1, -⟩, -⟩ := hz x l₀ hxV hxt hl₀
  have hy₀V' : LandsIn y₀.left V' := hψ.landsIn_of_comp (hy₀1.symm ▸ hx)
  have hυ_unit (i : ι) : IsUnit (PointFn.ofSection (u i) C y₀.left) := isUnit_ofSection (hu i) hy₀V'
  have hυ (y : Over.mk t ⟶ Over.mk A.hom) (hy : Spec.map ψ ≫ y.left = x) (i : ι) :
      PointFn.ofSection (u i) C y.left = PointFn.ofSection (u i) C y₀.left :=
    hc i _ _ (hψ.landsIn_of_comp (hy.symm ▸ hx)) hy₀V' ((Over.w y).trans (Over.w y₀).symm)
  have hψυ (i : ι) : ψ (PointFn.ofSection (u i) C y₀.left) = PointFn.ofSection (u i) D x := by
    rw [← PointFn.isRegularOn_ofSection (u i) ψ y₀.left hy₀V', hy₀1]
  choose w hw using fun i ↦ (hυ_unit i).exists_left_inv
  have hl' : ψ ∘ (fun i ↦ w i * l i) = (fun s ↦ PointFn.ofSection s D x) ∘ z := by
    funext i
    have h1 := congrFun hl i
    simp only [Function.comp_apply] at h1 ⊢
    rw [ofSection_scaleChart hV u z i hx, ← hψυ i] at h1
    rw [map_mul, h1, ← mul_assoc, ← map_mul, hw i, map_one, one_mul]
  obtain ⟨y, ⟨hy1, hy2⟩, hyu⟩ := hz x _ hxV hxt hl'
  refine ⟨y, ⟨hy1, ?_⟩, fun y' ⟨hy'1, hy'2⟩ ↦ hyu y' ⟨hy'1, ?_⟩⟩
  · funext i
    have hyV' : LandsIn y.left V' := hψ.landsIn_of_comp (hy1.symm ▸ hx)
    have h2 := congrFun hy2 i
    simp only [Function.comp_apply] at h2 ⊢
    rw [ofSection_scaleChart hV u z i hyV', hυ y hy1 i, h2, ← mul_assoc,
      mul_comm (PointFn.ofSection (u i) C y₀.left), hw i, one_mul]
  · funext i
    have hy'V' : LandsIn y'.left V' := hψ.landsIn_of_comp (hy'1.symm ▸ hx)
    have h1 := congrFun hy'2 i
    simp only [Function.comp_apply] at h1 ⊢
    rw [ofSection_scaleChart hV u z i hy'V', hυ y' hy'1 i] at h1
    rw [← h1, ← mul_assoc, hw i, one_mul]

variable [AddObj A] {B : CommRingCat} {s : Spec B ⟶ S}

/-- The value at the zero point over `Spec φ ≫ s` of a section regular at the zero points is the
image under `φ` of its value at the zero point over `s`. -/
lemma ofSection_zero_comp (u : Γ(A.left, V')) (h0s : LandsIn (0 : Over.mk s ⟶ A).left V')
    {C : CommRingCat} {φ : B ⟶ C} {t : Spec C ⟶ S} (ht : Spec.map φ ≫ s = t) :
    PointFn.ofSection u C (0 : Over.mk t ⟶ A).left =
      φ (PointFn.ofSection u B (0 : Over.mk s ⟶ A).left) := by
  subst ht
  have h1 : (0 : Over.mk (Spec.map φ ≫ s) ⟶ A).left = Spec.map φ ≫ (0 : Over.mk s ⟶ A).left :=
    congrArg CommaMorphism.left
      (comp_zero (Over.homMk (Spec.map φ) : Over.mk (Spec.map φ ≫ s) ⟶ Over.mk s)).symm
  rw [h1, PointFn.isRegularOn_ofSection u φ _ h0s]

variable {O : Type} [Ring O] [ModuleObj O A] [Fintype ι] [DecidableEq ι]
  {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι B} {u : ι → Γ(A.left, V')}

omit [Fintype ι] [DecidableEq ι] in
/-- **The differentials of the rescaled chart.** On a point that vanishes modulo a square-zero
ideal, the coordinates in the rescaled chart are the coordinates in `z` multiplied by the values
of the `u i` at the zero point over `s`. -/
theorem tangentCoords_scaleChart (hV : V' ≤ V) (hc : ∀ i, IsBaseConstant (u i))
    (h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
      LandsIn (0 : Over.mk t ⟶ A).left V')
    {C : CommRingCat} {φ : B ⟶ C} {t : Spec C ⟶ S} (ht : Spec.map φ ≫ s = t)
    {D : CommRingCat} {ψ : C ⟶ D} [hψ : IsSqZeroExt ψ] {y : Over.mk t ⟶ A}
    (hy : IsInfinitesimal ψ y) (i : ι) :
    tangentCoords (scaleChart hV u z) y i =
      φ (PointFn.ofSection (u i) B (0 : Over.mk s ⟶ A).left) * tangentCoords z y i := by
  have hyV' : LandsIn y.left V' :=
    hψ.landsIn_of_comp (by rw [hy.map_comp_left]; exact (h0 ht).comp _)
  have h0s : LandsIn (0 : Over.mk s ⟶ A).left V' :=
    h0 (φ := 𝟙 B) (by rw [Spec.map_id, Category.id_comp])
  have e1 : PointFn.ofSection (u i) C y.left =
      PointFn.ofSection (u i) C (0 : Over.mk t ⟶ A).left :=
    hc i _ _ hyV' (h0 ht) ((Over.w y).trans (Over.w (0 : Over.mk t ⟶ A)).symm)
  simp only [tangentCoords]
  rw [ofSection_scaleChart hV u z i hyV', ofSection_scaleChart hV u z i (h0 ht), e1,
    ofSection_zero_comp (u i) h0s ht]
  ring

/-- **A rescaled chart at the origin is a chart at the origin.** Let `z` be a chart at the origin
over `s` with matrices `m`, and `u i` unit sections over `V' ≤ V`, constant along the base, with
the zero points in `V'`. With `G i` the value of `u i` at the zero point over `s`, the functions
`u i * z i` are a chart at the origin over `s` for every family of matrices `m'` with
`m' a * diag G = diag G * m a`. -/
theorem IsLieChart.scale (hV : V' ≤ V) (hz : IsLieChart A s V z m) (hu : ∀ i, IsUnit (u i))
    (hc : ∀ i, IsBaseConstant (u i))
    (h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
      LandsIn (0 : Over.mk t ⟶ A).left V')
    {m' : O → Matrix ι ι B}
    (hm' : ∀ a, m' a * Matrix.diagonal (fun i ↦ PointFn.ofSection (u i) B (0 : Over.mk s ⟶ A).left) =
      Matrix.diagonal (fun i ↦ PointFn.ofSection (u i) B (0 : Over.mk s ⟶ A).left) * m a) :
    IsLieChart A s V' (scaleChart hV u z) m' := by
  refine IsLieChart.of_isEtaleChart (hz.isEtaleChart.scale hV hu hc) h0 ?_ ?_
  · intro C φ t ht D ψ _ y hy a
    funext i
    rw [tangentCoords_scaleChart hV hc h0 ht (hy.smul a) i, hz.tangentCoords_smul ht hy a]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tangentCoords_scaleChart hV hc h0 ht hy j]
    have key := congrArg φ (congrFun (congrFun (hm' a) i) j)
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, map_mul] at key
    linear_combination (tangentCoords z y j) * key.symm
  · intro C φ t ht D ψ _ y x hy hx
    have hyx : IsInfinitesimal ψ (y + x) := by
      simp only [IsInfinitesimal, comp_add] at hy hx ⊢
      rw [hy, hx, add_zero]
    funext i
    rw [Pi.add_apply, tangentCoords_scaleChart hV hc h0 ht hyx i,
      tangentCoords_scaleChart hV hc h0 ht hy i, tangentCoords_scaleChart hV hc h0 ht hx i,
      hz.tangentCoords_add ht hy hx, Pi.add_apply, mul_add]

/-! ### Unit sections from the base ring -/

section BaseSections

variable {R : Type} [CommRing R] {A : Over (Spec (of R))}

/-- An element of the base ring, as a global function on a scheme over `Spec R`. -/
def baseSection (A : Over (Spec (of R))) (r : R) : Γ(A.left, ⊤) :=
  A.hom.appTop ((Scheme.ΓSpecIso (of R)).inv r)

/-- The value of an element of the base ring at a point over `Spec χ`. -/
lemma ofSection_baseSection (r : R) {C : CommRingCat} (x : Spec C ⟶ A.left) {χ : of R ⟶ C}
    (hx : x ≫ A.hom = Spec.map χ) : PointFn.ofSection (baseSection A r) C x = χ r := by
  rw [baseSection, PointFn.ofSection_appTop A.hom, hx, PointFn.ofSection_ΓSpecIso_inv]

/-- **Quotients of elements of the base ring as unit sections.** For elements `a i`, `b i` of
`R` and an open `V` of a scheme `A` over `Spec R`, there are an open `V' ≤ V` and unit sections
`u i` over `V'`, constant along the base, with `u i * b i = a i` at every point of `V'`; and
`V'` contains the points of `V` at which the product of the `a i * b i` is a unit. -/
theorem exists_unit_sections (V : A.left.Opens) {ι : Type} [Fintype ι] (a b : ι → R) :
    ∃ (V' : A.left.Opens) (_ : V' ≤ V) (u : ι → Γ(A.left, V')),
      (∀ i, IsUnit (u i)) ∧ (∀ i, IsBaseConstant (u i)) ∧
      (∀ ⦃C : CommRingCat⦄ (x : Spec C ⟶ A.left) (χ : of R ⟶ C), x ≫ A.hom = Spec.map χ →
        LandsIn x V → IsUnit (χ (∏ i, a i * b i)) → LandsIn x V') ∧
      ∀ (i : ι) ⦃C : CommRingCat⦄ (x : Spec C ⟶ A.left) (χ : of R ⟶ C),
        x ≫ A.hom = Spec.map χ → LandsIn x V' →
        PointFn.ofSection (u i) C x * χ (b i) = χ (a i) := by
  classical
  let f : R := ∏ i, a i * b i
  let F : Γ(A.left, ⊤) := baseSection A f
  let V' : A.left.Opens := V ⊓ A.left.basicOpen F
  let ρ : R →+* Γ(A.left, V') :=
    (A.left.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op).hom.comp
      (A.hom.appTop.hom.comp (Scheme.ΓSpecIso (of R)).inv.hom)
  have hρ (r : R) {C : CommRingCat} (x : Spec C ⟶ A.left) (χ : of R ⟶ C)
      (hx : x ≫ A.hom = Spec.map χ) (hxV' : LandsIn x V') :
      PointFn.ofSection (ρ r) C x = χ r := by
    have h1 : ρ r = A.left.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op (baseSection A r) := rfl
    rw [h1, PointFn.ofSection_map (s := baseSection A r) (homOfLE (le_top : V' ≤ ⊤)).op hxV',
      ofSection_baseSection r x hx]
  have hmul (s₁ s₂ : Γ(A.left, V')) {C : CommRingCat} (x : Spec C ⟶ A.left) :
      PointFn.ofSection (s₁ * s₂) C x = PointFn.ofSection s₁ C x * PointFn.ofSection s₂ C x :=
    congrFun (congrFun (map_mul (PointFn.ofSection (X := A.left) (U := V')) s₁ s₂) C) x
  -- `f` is a unit on `V'`
  have hf : IsUnit (ρ f) := by
    have h1 := A.left.toRingedSpace.isUnit_res_basicOpen F
    have h2 : ρ f = A.left.presheaf.map (homOfLE (inf_le_right : V' ≤ A.left.basicOpen F)).op
        (A.left.presheaf.map (homOfLE (A.left.basicOpen_le F)).op F) := by
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    rw [h2]
    exact h1.map (A.left.presheaf.map (homOfLE (inf_le_right : V' ≤ A.left.basicOpen F)).op).hom
  have hdvd (i : ι) : a i * b i ∣ f := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have ha (i : ι) : IsUnit (ρ (a i)) :=
    isUnit_of_dvd_unit (map_dvd ρ ((Dvd.intro _ rfl).trans (hdvd i))) hf
  have hb (i : ι) : IsUnit (ρ (b i)) :=
    isUnit_of_dvd_unit (map_dvd ρ ((Dvd.intro_left _ rfl).trans (hdvd i))) hf
  let u : ι → Γ(A.left, V') := fun i ↦ ρ (a i) * ((hb i).unit⁻¹ : (Γ(A.left, V'))ˣ)
  have hub (i : ι) : u i * ρ (b i) = ρ (a i) := by
    change ρ (a i) * ((hb i).unit⁻¹ : (Γ(A.left, V'))ˣ) * ρ (b i) = ρ (a i)
    rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hval (i : ι) {C : CommRingCat} (x : Spec C ⟶ A.left) (χ : of R ⟶ C)
      (hx : x ≫ A.hom = Spec.map χ) (hxV' : LandsIn x V') :
      PointFn.ofSection (u i) C x * χ (b i) = χ (a i) := by
    rw [← hρ (b i) x χ hx hxV', ← hmul, hub i, hρ (a i) x χ hx hxV']
  refine ⟨V', inf_le_left, u, fun i ↦ (ha i).mul (Units.isUnit _), fun i C x x' hx hx' hxx' ↦ ?_,
    fun C x χ hx hxV hχ ↦ ?_, fun i C x χ hx hxV' ↦ hval i x χ hx hxV'⟩
  · have hχ : x ≫ A.hom = Spec.map (Spec.preimage (x ≫ A.hom)) := (Spec.map_preimage _).symm
    have h1 := hval i x _ hχ hx
    have h2 := hval i x' _ (hxx'.symm.trans hχ) hx'
    have h3 : IsUnit ((Spec.preimage (x ≫ A.hom)) (b i)) := by
      rw [← hρ (b i) x _ hχ hx]
      exact isUnit_ofSection (hb i) hx
    exact h3.mul_right_cancel (h1.trans h2.symm)
  · rw [landsIn_inf]
    refine ⟨hxV, (PointFn.landsIn_basicOpen landsIn_top F).2 ?_⟩
    rw [ofSection_baseSection f x hx]
    exact hχ

end BaseSections

end New

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField TrivSqZeroExt

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A] {ι : Type} [Fintype ι] [DecidableEq ι]
  {V V' : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}
  {u : ι → Γ(A.left, V')}

omit [Fintype ι] [DecidableEq ι] in
/-- **The coordinates of an integral tangent vector in the rescaled chart** are its coordinates
in `z` multiplied by the values of the `u i` at the origin of the generic fibre. -/
theorem lieCoords_scaleChart (hV : V' ≤ V) (hc : ∀ i, IsBaseConstant (u i))
    (h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : of K ⟶ C⦄ ⦃t : Spec C ⟶ Spec (of (𝓞 K))⦄,
      Spec.map φ ≫ genericBase K = t → LandsIn (0 : Over.mk t ⟶ A).left V')
    {y : Over.mk (intDualBase K) ⟶ A} (hy : IsIntegralTangent A y) (i : ι) :
    lieCoords A (scaleChart hV u z) y i =
      PointFn.ofSection (u i) (of K) (0 : Over.mk (genericBase K) ⟶ A).left *
        lieCoords A z y i := by
  simp only [lieCoords]
  rw [tangentCoords_scaleChart hV hc h0 (inlHom_comp_genericBase K)
    hy.isInfinitesimal_genericTangent i]
  simp

omit [DecidableEq ι] in
/-- **The Lie lattice in the rescaled chart** is the Lie lattice in `z` multiplied coordinatewise
by the values `G i` of the `u i` at the origin of the generic fibre. -/
theorem mem_lieLattice_scaleChart_iff (hV : V' ≤ V) (hz : IsLieChart A (genericBase K) V z m)
    (hu : ∀ i, IsUnit (u i)) (hc : ∀ i, IsBaseConstant (u i))
    (h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : of K ⟶ C⦄ ⦃t : Spec C ⟶ Spec (of (𝓞 K))⦄,
      Spec.map φ ≫ genericBase K = t → LandsIn (0 : Over.mk t ⟶ A).left V')
    {m' : O → Matrix ι ι (of K)}
    (hz' : IsLieChart A (genericBase K) V' (scaleChart hV u z) m') (c : ι → K) :
    (fun i ↦ PointFn.ofSection (u i) (of K) (0 : Over.mk (genericBase K) ⟶ A).left * c i) ∈
        lieLattice A (scaleChart hV u z) ↔ c ∈ lieLattice A z := by
  have h0s : LandsIn (0 : Over.mk (genericBase K) ⟶ A).left V' :=
    h0 (φ := 𝟙 (of K)) (by rw [Spec.map_id, Category.id_comp])
  have hG (i : ι) : PointFn.ofSection (u i) (of K) (0 : Over.mk (genericBase K) ⟶ A).left ≠ 0 :=
    (isUnit_ofSection (hu i) h0s).ne_zero
  rw [mem_lieLattice_iff A _ hz', mem_lieLattice_iff A _ hz]
  constructor
  · rintro ⟨y, hy, h⟩
    refine ⟨y, hy, funext fun i ↦ ?_⟩
    have h1 := congrFun h i
    rw [lieCoords_scaleChart hV hc h0 hy i] at h1
    exact mul_left_cancel₀ (hG i) h1
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, funext fun i ↦ lieCoords_scaleChart hV hc h0 hy i⟩

end New.Arakelov
