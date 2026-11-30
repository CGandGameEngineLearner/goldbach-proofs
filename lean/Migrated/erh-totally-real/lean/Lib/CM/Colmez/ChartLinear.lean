import Lib.CM.Colmez.ChartScale

/-!
# Linear change of a chart at the origin by functions that are constant along the base

Let `A` be a commutative group scheme over `S` and `z` a chart at the origin over a point
`s : Spec B ⟶ S` (`New.IsLieChart`), on an open `V`. Let `V' ≤ V` be an open and `w i j` sections
over `V'`, **constant along the base** (`New.IsBaseConstant`), that form an invertible matrix: for
some sections `w' j i` over `V'`, the values of `w` and `w'` at every point of `V'` are inverse
matrices (`New.sum_ofSection_mul_ofSection`: this holds when `w * w' = 1` and `w' * w = 1` as
matrices of sections). Then

* `New.IsEtaleChart.linear`: the functions `∑ j, w i j * z j` are étale coordinates on `V'`;
* `New.tangentCoords_linearChart`: on tangent vectors the new coordinates are `W` times the old
  ones, `W` the matrix of the values of the `w i j` at the zero point over `s`;
* `New.IsLieChart.linear`: the new functions are a chart at the origin over `s`, as soon as the
  zero points lie in `V'`, for every family of matrices `m'` with `m' a * W = W * m a`.

This generalises the rescaling of `ChartScale.lean` (a diagonal matrix). The use: a chart in
which an action of a ring on the tangent space is given by matrices `m a` that are simultaneously
diagonalisable over `B` becomes, after the linear change by a matrix of eigenvectors, a chart in
which the action is diagonal.

* `New.exists_matrix_sections`: over a base `Spec R`, matrices of base-constant sections with
  the values `a i j / d` and `a' j i / d`, for matrices `a`, `a'` over `R` with `a * a' = d²` and
  `a' * a = d²`, on the part of `V` where `d` is invertible.
-/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry CommRingCat

variable {S : Scheme.{0}} {A : Over S} {ι ι' : Type} [Fintype ι] {V V' : A.left.Opens}

/-- The chart `z` on `V`, restricted to `V' ≤ V` and transformed by the matrix `w` of sections
over `V'`: the functions `∑ j, w i j * z j`. -/
def linearChart (hV : V' ≤ V) (w : ι' → ι → Γ(A.left, V')) (z : ι → Γ(A.left, V)) :
    ι' → Γ(A.left, V') :=
  fun i ↦ ∑ j, w i j * A.left.presheaf.map (homOfLE hV).op (z j)

/-- The value of a section at a point of its open is additive and multiplicative. -/
lemma ofSection_sum_mul {κ : Type} [Fintype κ] (a b : κ → Γ(A.left, V')) {C : CommRingCat}
    {x : Spec C ⟶ A.left} (hx : LandsIn x V') :
    PointFn.ofSection (∑ j, a j * b j) C x =
      ∑ j, PointFn.ofSection (a j) C x * PointFn.ofSection (b j) C x := by
  rw [PointFn.ofSection_eq hx]
  change (PointFn.evalSection x hx).hom (∑ j, a j * b j) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, PointFn.ofSection_eq hx, PointFn.ofSection_eq hx]

/-- The value of a transformed coordinate at a point of `V'`. -/
lemma ofSection_linearChart (hV : V' ≤ V) (w : ι' → ι → Γ(A.left, V')) (z : ι → Γ(A.left, V))
    (i : ι') {C : CommRingCat} {x : Spec C ⟶ A.left} (hx : LandsIn x V') :
    PointFn.ofSection (linearChart hV w z i) C x =
      ∑ j, PointFn.ofSection (w i j) C x * PointFn.ofSection (z j) C x := by
  rw [linearChart, ofSection_sum_mul _ _ hx]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PointFn.ofSection_map (s := z j) (homOfLE hV).op hx]

variable [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

/-- The values at a point of two matrices of sections that are inverse to each other are inverse
to each other. -/
lemma sum_ofSection_mul_ofSection {κ κ' : Type} [Fintype κ'] [DecidableEq κ]
    {a : κ → κ' → Γ(A.left, V')} {b : κ' → κ → Γ(A.left, V')}
    (hab : ∀ i i', ∑ j, a i j * b j i' = if i = i' then 1 else 0) {C : CommRingCat}
    {x : Spec C ⟶ A.left} (hx : LandsIn x V') (i i' : κ) :
    ∑ j, PointFn.ofSection (a i j) C x * PointFn.ofSection (b j i') C x =
      if i = i' then 1 else 0 := by
  rw [← ofSection_sum_mul _ _ hx, hab i i', PointFn.ofSection_eq hx]
  by_cases h : i = i'
  · subst h
    simp only [↓reduceIte]
    exact map_one (PointFn.evalSection x hx).hom
  · simp only [h, ↓reduceIte]
    exact map_zero (PointFn.evalSection x hx).hom

/-- **Linearly transformed étale coordinates are étale coordinates.** If `z` are étale
coordinates on `V` and `w` is a matrix of sections over `V' ≤ V`, constant along the base, with
a matrix `w'` of sections over `V'` whose values are inverse to those of `w` at every point of
`V'`, the functions `∑ j, w i j * z j` are étale coordinates on `V'`. -/
theorem IsEtaleChart.linear (hV : V' ≤ V) {z : ι → Γ(A.left, V)} (hz : IsEtaleChart A.hom V z)
    {w : ι' → ι → Γ(A.left, V')} {w' : ι → ι' → Γ(A.left, V')}
    (hc : ∀ i j, IsBaseConstant (w i j))
    (h1 : ∀ ⦃C : CommRingCat⦄ (x : Spec C ⟶ A.left), LandsIn x V' → ∀ i i',
      ∑ j, PointFn.ofSection (w i j) C x * PointFn.ofSection (w' j i') C x =
        if i = i' then 1 else 0)
    (h2 : ∀ ⦃C : CommRingCat⦄ (x : Spec C ⟶ A.left), LandsIn x V' → ∀ j j',
      ∑ i, PointFn.ofSection (w' j i) C x * PointFn.ofSection (w i j') C x =
        if j = j' then 1 else 0) :
    IsEtaleChart A.hom V' (linearChart hV w z) := by
  intro C D ψ hψ t x l hx hxt hl
  have hxV : LandsIn x V := hx.mono hV
  -- a first lift of `x`, to read the values of the `w i j` on the lifts
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ι → C, ψ ∘ l₀ = (fun s ↦ PointFn.ofSection s D x) ∘ z := by
    choose l₀ hl₀ using fun i ↦ hψ.coe_surjective (PointFn.ofSection (z i) D x)
    exact ⟨l₀, funext hl₀⟩
  obtain ⟨y₀, ⟨hy₀1, -⟩, -⟩ := hz x l₀ hxV hxt hl₀
  have hy₀V' : LandsIn y₀.left V' := hψ.landsIn_of_comp (hy₀1.symm ▸ hx)
  let υ : ι' → ι → C := fun i j ↦ PointFn.ofSection (w i j) C y₀.left
  let υ' : ι → ι' → C := fun j i ↦ PointFn.ofSection (w' j i) C y₀.left
  have hυ (y : Over.mk t ⟶ Over.mk A.hom) (hy : Spec.map ψ ≫ y.left = x) (i : ι') (j : ι) :
      PointFn.ofSection (w i j) C y.left = υ i j :=
    hc i j _ _ (hψ.landsIn_of_comp (hy.symm ▸ hx)) hy₀V' ((Over.w y).trans (Over.w y₀).symm)
  have hψυ (i : ι') (j : ι) : ψ (υ i j) = PointFn.ofSection (w i j) D x := by
    change ψ (PointFn.ofSection (w i j) C y₀.left) = _
    rw [← PointFn.isRegularOn_ofSection (w i j) ψ y₀.left hy₀V', hy₀1]
  have hυ1 (i i' : ι') : ∑ j, υ i j * υ' j i' = if i = i' then 1 else 0 := h1 y₀.left hy₀V' i i'
  have hυ2 (j j' : ι) : ∑ i, υ' j i * υ i j' = if j = j' then 1 else 0 := h2 y₀.left hy₀V' j j'
  -- the coordinates in `z` that correspond to `l`
  have hinv (c : ι → C) (j : ι) : ∑ i, υ' j i * ∑ k, υ i k * c k = c j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h3 (k : ι) : ∑ i, υ' j i * (υ i k * c k) = (if j = k then 1 else 0) * c k := by
      rw [← hυ2 j k, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [h3]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Ne.symm hk])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp
  have hinv' (c : ι' → C) (i : ι') : ∑ j, υ i j * ∑ k, υ' j k * c k = c i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h3 (k : ι') : ∑ j, υ i j * (υ' j k * c k) = (if i = k then 1 else 0) * c k := by
      rw [← hυ1 i k, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [h3]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Ne.symm hk])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  have hl' : ψ ∘ (fun j ↦ ∑ i, υ' j i * l i) = (fun s ↦ PointFn.ofSection s D x) ∘ z := by
    funext j
    have hlx (i : ι') : ψ (l i) = ∑ k, ψ (υ i k) * PointFn.ofSection (z k) D x := by
      have h3 := congrFun hl i
      simp only [Function.comp_apply] at h3
      rw [h3, ofSection_linearChart hV w z i hx]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hψυ]
    have h4 := congrArg ψ (hinv l₀ j)
    simp only [map_sum, map_mul] at h4
    have h5 (k : ι) : ψ (l₀ k) = PointFn.ofSection (z k) D x := congrFun hl₀ k
    simp only [h5] at h4
    simp only [Function.comp_apply, map_sum, map_mul, hlx]
    exact h4
  obtain ⟨y, ⟨hy1, hy2⟩, hyu⟩ := hz x _ hxV hxt hl'
  refine ⟨y, ⟨hy1, ?_⟩, fun y' ⟨hy'1, hy'2⟩ ↦ hyu y' ⟨hy'1, ?_⟩⟩
  · funext i
    have hyV' : LandsIn y.left V' := hψ.landsIn_of_comp (hy1.symm ▸ hx)
    simp only [Function.comp_apply]
    rw [ofSection_linearChart hV w z i hyV']
    have h3 (j : ι) : PointFn.ofSection (z j) C y.left = ∑ k, υ' j k * l k := congrFun hy2 j
    simp only [hυ y hy1, h3]
    exact hinv' l i
  · funext j
    have hy'V' : LandsIn y'.left V' := hψ.landsIn_of_comp (hy'1.symm ▸ hx)
    simp only [Function.comp_apply]
    have h3 (i : ι') : l i = ∑ k, υ i k * PointFn.ofSection (z k) C y'.left := by
      have h4 := congrFun hy'2 i
      simp only [Function.comp_apply] at h4
      rw [← h4, ofSection_linearChart hV w z i hy'V']
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hυ y' hy'1]
    simp only [h3]
    exact (hinv (fun k ↦ PointFn.ofSection (z k) C y'.left) j).symm

variable [AddObj A] {B : CommRingCat} {s : Spec B ⟶ S}
  {O : Type} [Ring O] [ModuleObj O A]
  {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι B} {w : ι' → ι → Γ(A.left, V')}

omit [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] in
/-- **The differentials of the transformed chart.** On a point that vanishes modulo a square-zero
ideal, the coordinates in the transformed chart are the matrix of the values of the `w i j` at
the zero point over `s`, applied to the coordinates in `z`. -/
theorem tangentCoords_linearChart (hV : V' ≤ V) (hc : ∀ i j, IsBaseConstant (w i j))
    (h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
      LandsIn (0 : Over.mk t ⟶ A).left V')
    {C : CommRingCat} {φ : B ⟶ C} {t : Spec C ⟶ S} (ht : Spec.map φ ≫ s = t)
    {D : CommRingCat} {ψ : C ⟶ D} [hψ : IsSqZeroExt ψ] {y : Over.mk t ⟶ A}
    (hy : IsInfinitesimal ψ y) (i : ι') :
    tangentCoords (linearChart hV w z) y i =
      ∑ j, φ (PointFn.ofSection (w i j) B (0 : Over.mk s ⟶ A).left) * tangentCoords z y j := by
  have hyV' : LandsIn y.left V' :=
    hψ.landsIn_of_comp (by rw [hy.map_comp_left]; exact (h0 ht).comp _)
  have h0s : LandsIn (0 : Over.mk s ⟶ A).left V' :=
    h0 (φ := 𝟙 B) (by rw [Spec.map_id, Category.id_comp])
  have e1 (j : ι) : PointFn.ofSection (w i j) C y.left =
      PointFn.ofSection (w i j) C (0 : Over.mk t ⟶ A).left :=
    hc i j _ _ hyV' (h0 ht) ((Over.w y).trans (Over.w (0 : Over.mk t ⟶ A)).symm)
  simp only [tangentCoords]
  rw [ofSection_linearChart hV w z i hyV', ofSection_linearChart hV w z i (h0 ht),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [e1 j, ofSection_zero_comp (w i j) h0s ht]
  ring

/-- **A linearly transformed chart at the origin is a chart at the origin.** Let `z` be a chart
at the origin over `s` with matrices `m`, and `w` a matrix of sections over `V' ≤ V`, constant
along the base, with an inverse matrix of sections, and with the zero points in `V'`. With `W`
the matrix of the values of `w` at the zero point over `s`, the functions `∑ j, w i j * z j` are
a chart at the origin over `s` for every family of matrices `m'` with `m' a * W = W * m a`. -/
theorem IsLieChart.linear (hV : V' ≤ V) (hz : IsLieChart A s V z m)
    {w' : ι → ι' → Γ(A.left, V')} (hc : ∀ i j, IsBaseConstant (w i j))
    (h1 : ∀ ⦃C : CommRingCat⦄ (x : Spec C ⟶ A.left), LandsIn x V' → ∀ i i',
      ∑ j, PointFn.ofSection (w i j) C x * PointFn.ofSection (w' j i') C x =
        if i = i' then 1 else 0)
    (h2 : ∀ ⦃C : CommRingCat⦄ (x : Spec C ⟶ A.left), LandsIn x V' → ∀ j j',
      ∑ i, PointFn.ofSection (w' j i) C x * PointFn.ofSection (w i j') C x =
        if j = j' then 1 else 0)
    (h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
      LandsIn (0 : Over.mk t ⟶ A).left V')
    {m' : O → Matrix ι' ι' B}
    (hm' : ∀ a, m' a *
        Matrix.of (fun i j ↦ PointFn.ofSection (w i j) B (0 : Over.mk s ⟶ A).left) =
      Matrix.of (fun i j ↦ PointFn.ofSection (w i j) B (0 : Over.mk s ⟶ A).left) * m a) :
    IsLieChart A s V' (linearChart hV w z) m' := by
  refine IsLieChart.of_isEtaleChart (hz.isEtaleChart.linear hV hc h1 h2) h0 ?_ ?_
  · intro C φ t ht D ψ _ y hy a
    funext i
    rw [tangentCoords_linearChart hV hc h0 ht (hy.smul a) i, hz.tangentCoords_smul ht hy a]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    have h3 (k : ι') : tangentCoords (linearChart hV w z) y k =
        ∑ j, φ (PointFn.ofSection (w k j) B (0 : Over.mk s ⟶ A).left) * tangentCoords z y j :=
      tangentCoords_linearChart hV hc h0 ht hy k
    simp only [h3, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have key := congrArg φ (congrFun (congrFun (hm' a) i) j)
    simp only [Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul] at key
    calc ∑ k, φ (PointFn.ofSection (w i k) B (0 : Over.mk s ⟶ A).left) *
          (φ (m a k j) * tangentCoords z y j)
        = (∑ k, φ (PointFn.ofSection (w i k) B (0 : Over.mk s ⟶ A).left) * φ (m a k j)) *
            tangentCoords z y j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ k, φ (m' a i k) * φ (PointFn.ofSection (w k j) B (0 : Over.mk s ⟶ A).left)) *
            tangentCoords z y j := by rw [key]
      _ = _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  · intro C φ t ht D ψ _ y x hy hx
    have hyx : IsInfinitesimal ψ (y + x) := by
      simp only [IsInfinitesimal, comp_add] at hy hx ⊢
      rw [hy, hx, add_zero]
    funext i
    rw [Pi.add_apply, tangentCoords_linearChart hV hc h0 ht hyx i,
      tangentCoords_linearChart hV hc h0 ht hy i, tangentCoords_linearChart hV hc h0 ht hx i,
      hz.tangentCoords_add ht hy hx, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.add_apply, mul_add]

/-! ### Matrices of sections from the base ring -/

section BaseMatrix

variable {R : Type} [CommRing R] {A : Over (Spec (of R))} {ι ι' : Type} [Fintype ι] [Fintype ι']
  [DecidableEq ι] [DecidableEq ι']

/-- The value of a product of two sections at a point of their open. -/
lemma ofSection_mul {V' : A.left.Opens} (a b : Γ(A.left, V')) {C : CommRingCat}
    {x : Spec C ⟶ A.left} (hx : LandsIn x V') :
    PointFn.ofSection (a * b) C x = PointFn.ofSection a C x * PointFn.ofSection b C x := by
  rw [PointFn.ofSection_eq hx, PointFn.ofSection_eq hx, PointFn.ofSection_eq hx]
  exact map_mul (PointFn.evalSection x hx).hom a b

/-- **Matrices of sections from matrices over the base ring with a common denominator.** Let `a`,
`a'` be matrices over `R` and `d` in `R` with `a * a' = d²` and `a' * a = d²`. On the part `V'`
of an open `V` of a scheme over `Spec R` where `d` is invertible there are matrices `w`, `w'` of
sections, constant along the base, with the values `a i j / d` and `a' j i / d`; their values at
every point of `V'` are inverse to each other. -/
theorem exists_matrix_sections (V : A.left.Opens) (a : ι' → ι → R) (a' : ι → ι' → R) (d : R)
    (h1 : ∀ i i', ∑ j, a i j * a' j i' = if i = i' then d * d else 0)
    (h2 : ∀ j j', ∑ i, a' j i * a i j' = if j = j' then d * d else 0) :
    ∃ (V' : A.left.Opens) (_ : V' ≤ V) (w : ι' → ι → Γ(A.left, V'))
      (w' : ι → ι' → Γ(A.left, V')),
      (∀ i j, IsBaseConstant (w i j)) ∧
      (∀ ⦃C : CommRingCat⦄ (x : Spec C ⟶ A.left) (χ : of R ⟶ C), x ≫ A.hom = Spec.map χ →
        LandsIn x V → IsUnit (χ d) → LandsIn x V') ∧
      (∀ (i : ι') (j : ι) ⦃C : CommRingCat⦄ (x : Spec C ⟶ A.left) (χ : of R ⟶ C),
        x ≫ A.hom = Spec.map χ → LandsIn x V' →
        PointFn.ofSection (w i j) C x * χ d = χ (a i j)) ∧
      (∀ ⦃C : CommRingCat⦄ (x : Spec C ⟶ A.left), LandsIn x V' → ∀ i i',
        ∑ j, PointFn.ofSection (w i j) C x * PointFn.ofSection (w' j i') C x =
          if i = i' then 1 else 0) ∧
      ∀ ⦃C : CommRingCat⦄ (x : Spec C ⟶ A.left), LandsIn x V' → ∀ j j',
        ∑ i, PointFn.ofSection (w' j i) C x * PointFn.ofSection (w i j') C x =
          if j = j' then 1 else 0 := by
  obtain ⟨V', hV, u, -, hc, hland, hval⟩ :=
    exists_unit_sections V (fun _ : Unit ↦ (1 : R)) (fun _ : Unit ↦ d)
  let ρ : R → Γ(A.left, V') := fun r ↦
    A.left.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op (baseSection A r)
  have hρ (r : R) {C : CommRingCat} (x : Spec C ⟶ A.left) (χ : of R ⟶ C)
      (hx : x ≫ A.hom = Spec.map χ) (hxV' : LandsIn x V') :
      PointFn.ofSection (ρ r) C x = χ r := by
    change PointFn.ofSection (A.left.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op
      (baseSection A r)) C x = _
    rw [PointFn.ofSection_map (s := baseSection A r) (homOfLE (le_top : V' ≤ ⊤)).op hxV',
      ofSection_baseSection r x hx]
  -- the value of `1 / d`
  have hυ {C : CommRingCat} (x : Spec C ⟶ A.left) (χ : of R ⟶ C)
      (hx : x ≫ A.hom = Spec.map χ) (hxV' : LandsIn x V') :
      PointFn.ofSection (u ()) C x * χ d = 1 := by
    have h3 := hval () x χ hx hxV'
    rwa [map_one] at h3
  have hχ {C : CommRingCat} (x : Spec C ⟶ A.left) :
      x ≫ A.hom = Spec.map (Spec.preimage (x ≫ A.hom)) := (Spec.map_preimage _).symm
  have hw (r : R) {C : CommRingCat} (x : Spec C ⟶ A.left) (χ : of R ⟶ C)
      (hx : x ≫ A.hom = Spec.map χ) (hxV' : LandsIn x V') :
      PointFn.ofSection (ρ r * u ()) C x = χ r * PointFn.ofSection (u ()) C x := by
    rw [ofSection_mul _ _ hxV', hρ r x χ hx hxV']
  have hconst (r : R) : IsBaseConstant (ρ r * u ()) := by
    intro C x x' hx hx' hxx'
    rw [hw r x _ (hχ x) hx, hw r x' _ (hxx'.symm.trans (hχ x)) hx', hc () x x' hx hx' hxx']
  have hinv {κ κ' : Type} [Fintype κ'] [DecidableEq κ] (b : κ → κ' → R) (b' : κ' → κ → R)
      (hb : ∀ i i', ∑ j, b i j * b' j i' = if i = i' then d * d else 0)
      {C : CommRingCat} (x : Spec C ⟶ A.left) (hxV' : LandsIn x V') (i i' : κ) :
      ∑ j, PointFn.ofSection (ρ (b i j) * u ()) C x * PointFn.ofSection (ρ (b' j i') * u ()) C x =
        if i = i' then 1 else 0 := by
    have h3 (j : κ') : PointFn.ofSection (ρ (b i j) * u ()) C x *
        PointFn.ofSection (ρ (b' j i') * u ()) C x =
        (Spec.preimage (x ≫ A.hom)) (b i j * b' j i') *
          (PointFn.ofSection (u ()) C x * PointFn.ofSection (u ()) C x) := by
      rw [hw _ x _ (hχ x) hxV', hw _ x _ (hχ x) hxV', map_mul]
      ring
    simp only [h3]
    rw [← Finset.sum_mul, ← map_sum, hb i i']
    by_cases h : i = i'
    · subst h
      simp only [↓reduceIte]
      rw [map_mul]
      have h4 := hυ x _ (hχ x) hxV'
      linear_combination (PointFn.ofSection (u ()) C x * (Spec.preimage (x ≫ A.hom)) d + 1) * h4
    · simp only [h, ↓reduceIte]
      rw [map_zero, zero_mul]
  refine ⟨V', hV, fun i j ↦ ρ (a i j) * u (), fun j i ↦ ρ (a' j i) * u (),
    fun i j ↦ hconst (a i j), fun C x χ hx hxV hd ↦ hland x χ hx hxV (by simpa using hd),
    fun i j C x χ hx hxV' ↦ ?_, fun C x hxV' i i' ↦ hinv a a' h1 x hxV' i i',
    fun C x hxV' j j' ↦ hinv a' a h2 x hxV' j j'⟩
  rw [hw _ x χ hx hxV', mul_assoc, hυ x χ hx hxV', mul_one]

end BaseMatrix

end New
