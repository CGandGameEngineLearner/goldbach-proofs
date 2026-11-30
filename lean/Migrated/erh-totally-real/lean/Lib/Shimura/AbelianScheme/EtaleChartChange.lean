import Lib.Shimura.AbelianScheme.TangentCoordinates

/-!
# The derivations of an étale chart and the first-order formula for lifts

Let `y` be étale coordinates for `f : X ⟶ S` on an affine open `V` (`New.IsEtaleChart`). Then the
functions on `V` have partial derivatives with respect to the coordinates: maps
`D j : Γ(X, V) → Γ(X, V)` such that, for two lifts `y₀`, `y₁` of one point of `V` along a
square-zero extension, and every function `b` on `V`,

> `b (y₁) = b (y₀) + ∑ j, (y j (y₁) - y j (y₀)) * (D j b) (y₀)`

(`New.IsEtaleChart.exists_gradient`); the `D j` are additive, satisfy the Leibniz rule, and
`D j (y k)` is `1` for `k = j` and `0` otherwise. The `D j b` are read on the universal first-order point of
the chart: the lift of the universal point of `V` over `Γ(X, V) ⊕ Γ(X, V)^ι` whose coordinates are
`y k + ε_k`.

This is the tool for changes of coordinates that are not linear: a family of functions on `V`
whose Jacobian matrix in the chart `y` is invertible at a point is again a system of étale
coordinates near that point.

## Relation to the literature

Known: for an étale map `S[y₁, …, y_d] → B` the module of differentials of `B` over `S` is free on
the `dy j` (EGA IV 17.11.4); the `D j` are the dual derivations.
-/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat PointFn

variable {S X : Scheme.{0}} {f : X ⟶ S} {V : X.Opens} {ι : Type} [Fintype ι] [DecidableEq ι]
  {y : ι → Γ(X, V)}

/-- **The partial derivatives in an étale chart, and the first-order formula.** -/
theorem IsEtaleChart.exists_gradient (hV : IsAffineOpen V) (hy : IsEtaleChart f V y) :
    ∃ D : ι → Γ(X, V) → Γ(X, V),
      (∀ j k, D j (y k) = if k = j then 1 else 0) ∧
      (∀ j a b, D j (a + b) = D j a + D j b) ∧
      (∀ j a b, D j (a * b) = a * D j b + b * D j a) ∧
      ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ] ⦃t : Spec C ⟶ S⦄
        (y₀ y₁ : Over.mk t ⟶ Over.mk f), LandsIn y₀.left V →
        Spec.map ψ ≫ y₁.left = Spec.map ψ ≫ y₀.left → ∀ b : Γ(X, V),
        ofSection b C y₁.left = ofSection b C y₀.left +
          ∑ j, (ofSection (y j) C y₁.left - ofSection (y j) C y₀.left) *
            ofSection (D j b) C y₀.left := by
  let B : CommRingCat := Γ(X, V)
  let R : CommRingCat := of (TrivSqZeroExt B (ι → B))
  let ψ₀ : R ⟶ B := ofHom (fstHom B B (ι → B)).toRingHom
  let i₀ : B ⟶ R := ofHom (inlHom B (ι → B))
  have hi₀ψ₀ : i₀ ≫ ψ₀ = 𝟙 B := CommRingCat.hom_ext (RingHom.ext fun b ↦ by
    change (inl b : TrivSqZeroExt B (ι → B)).fst = b
    exact fst_inl _ b)
  let u : Spec B ⟶ X := hV.fromSpec
  have hu_eq : Spec.map (𝟙 B) ≫ hV.fromSpec = u := by rw [Spec.map_id, Category.id_comp]
  have hu : LandsIn u V := hu_eq ▸ landsIn_fromSpec hV _
  have huval (b : Γ(X, V)) : ofSection b B u = b := by
    have h1 := ofSection_map_fromSpec hV b (𝟙 B)
    rwa [hu_eq] at h1
  -- the universal first-order point
  have hbase₀ : u ≫ f = Spec.map ψ₀ ≫ Spec.map i₀ ≫ u ≫ f := by
    rw [← Category.assoc, ← Spec.map_comp, hi₀ψ₀, Spec.map_id, Category.id_comp]
  obtain ⟨Y, ⟨hY1, hY2⟩, -⟩ := hy (ψ := ψ₀) (t := Spec.map i₀ ≫ u ≫ f) u
    (fun k ↦ (inl (y k) + inr (Pi.single k 1) : TrivSqZeroExt B (ι → B))) hu hbase₀
    (by
      funext k
      change (inl (y k) + inr (Pi.single k 1) : TrivSqZeroExt B (ι → B)).fst = ofSection (y k) B u
      rw [huval, fst_add, fst_inl, fst_inr, add_zero])
  have hYV : LandsIn Y.left V :=
    (isSqZeroExt_fstHom (R := B) (M := ι → B)).landsIn_of_comp (by
      change LandsIn (Spec.map ψ₀ ≫ Y.left) V
      rw [hY1]
      exact hu)
  obtain ⟨θ, hθ⟩ := landsIn_opensRange.mp
    (by rwa [hV.opensRange_fromSpec] : LandsIn Y.left hV.fromSpec.opensRange)
  have hθval (b : Γ(X, V)) : ofSection b R Y.left = θ b := by
    rw [← hθ]
    exact ofSection_map_fromSpec hV b θ
  have hθy (k : ι) : θ (y k) = inl (y k) + inr (Pi.single k 1) := by
    rw [← hθval]
    exact congrFun hY2 k
  have hθfst (b : Γ(X, V)) : (θ b).fst = b := by
    have h1 := isRegularOn_ofSection b ψ₀ Y.left hYV
    rw [hY1, huval, hθval] at h1
    exact h1.symm
  refine ⟨fun j b ↦ (θ b).snd j, fun j k ↦ ?_, fun j a b ↦ ?_, fun j a b ↦ ?_, ?_⟩
  · change (θ (y k)).snd j = _
    rw [hθy k, snd_add, snd_inl, snd_inr, zero_add, Pi.single_apply]
    by_cases h : k = j
    · subst h
      simp
    · simp [h, Ne.symm h]
  · change (θ (a + b)).snd j = (θ a).snd j + (θ b).snd j
    rw [map_add, snd_add]
    rfl
  · change (θ (a * b)).snd j = a * (θ b).snd j + b * (θ a).snd j
    rw [map_mul, snd_mul, hθfst, hθfst]
    simp [smul_eq_mul]
  intro C C' ψ hψ t y₀ y₁ hy₀V hred b
  have hy₁V : LandsIn y₁.left V := hψ.landsIn_of_comp (by
    rw [hred]
    exact hy₀V.comp _)
  obtain ⟨φ₀, hφ₀⟩ := landsIn_opensRange.mp
    (by rwa [hV.opensRange_fromSpec] : LandsIn y₀.left hV.fromSpec.opensRange)
  obtain ⟨φ₁, hφ₁⟩ := landsIn_opensRange.mp
    (by rwa [hV.opensRange_fromSpec] : LandsIn y₁.left hV.fromSpec.opensRange)
  have hval₀ (b : Γ(X, V)) : ofSection b C y₀.left = φ₀ b := by
    rw [← hφ₀]
    exact ofSection_map_fromSpec hV b φ₀
  have hval₁ (b : Γ(X, V)) : ofSection b C y₁.left = φ₁ b := by
    rw [← hφ₁]
    exact ofSection_map_fromSpec hV b φ₁
  have hψφ (b : Γ(X, V)) : ψ (φ₁ b) = ψ (φ₀ b) := by
    have h1 := isRegularOn_ofSection b ψ y₁.left hy₁V
    have h0 := isRegularOn_ofSection b ψ y₀.left hy₀V
    rw [hval₁] at h1
    rw [hval₀] at h0
    rw [← h1, ← h0, hred]
  let η : ι → C := fun k ↦ φ₁ (y k) - φ₀ (y k)
  have hη (k : ι) : ψ (η k) = 0 := by
    change ψ (φ₁ (y k) - φ₀ (y k)) = 0
    rw [map_sub, hψφ, sub_self]
  -- the ring map `b + ∑ ε_k v_k ↦ φ₀ b + ∑ η_k φ₀ (v_k)`
  algebraize [φ₀.hom]
  have halg (b : B) : algebraMap B C b = φ₀ b := rfl
  let g : (ι → B) →ₗ[B] C := Fintype.linearCombination B η
  have hgv (v : ι → B) : g v = ∑ k, φ₀ (v k) * η k := by
    change Fintype.linearCombination B η v = _
    rw [Fintype.linearCombination_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.smul_def, halg]
  have hψg (v : ι → B) : ψ (g v) = 0 := by
    rw [hgv, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [map_mul, hη, mul_zero]
  let ρ : TrivSqZeroExt B (ι → B) →ₐ[B] C :=
    liftEquivOfComm ⟨g, fun v v' ↦ hψ.mul_eq_zero (hψg v) (hψg v')⟩
  have hρinl (b : B) : ρ (inl b) = φ₀ b := by
    change (liftEquivOfComm ⟨g, _⟩ : TrivSqZeroExt B (ι → B) →ₐ[B] C) (inl b) = _
    simp [liftEquivOfComm, halg, Algebra.ofId_apply]
  have hρinr (v : ι → B) : ρ (inr v) = ∑ k, φ₀ (v k) * η k := by
    change (liftEquivOfComm ⟨g, _⟩ : TrivSqZeroExt B (ι → B) →ₐ[B] C) (inr v) = _
    simp [liftEquivOfComm, hgv]
  have hρθ (b : Γ(X, V)) : ρ (θ b) = φ₀ b + ∑ k, φ₀ ((θ b).snd k) * η k := by
    calc ρ (θ b) = ρ (inl (θ b).fst + inr (θ b).snd) := by rw [inl_fst_add_inr_snd_eq]
      _ = φ₀ b + ∑ k, φ₀ ((θ b).snd k) * η k := by rw [map_add, hρinl, hρinr, hθfst]
  let ρ' : R ⟶ C := ofHom ρ.toRingHom
  have hρ' (r : R) : ρ' r = ρ r := rfl
  -- the candidate lift and its properties
  let y' : Spec C ⟶ X := Spec.map (θ ≫ ρ') ≫ hV.fromSpec
  have hy'val (b : Γ(X, V)) : ofSection b C y' = ρ (θ b) :=
    ofSection_map_fromSpec hV b (θ ≫ ρ')
  have hi₀ρ : i₀ ≫ ρ' = φ₀ := CommRingCat.hom_ext (RingHom.ext fun b ↦ hρinl b)
  have hy'base : y' ≫ f = t := by
    change (Spec.map (θ ≫ ρ') ≫ hV.fromSpec) ≫ f = t
    rw [Spec.map_comp, Category.assoc, Category.assoc, ← Category.assoc (Spec.map θ), hθ]
    have hYw : Y.left ≫ f = Spec.map i₀ ≫ u ≫ f := Over.w Y
    rw [hYw, ← Category.assoc, ← Spec.map_comp, hi₀ρ]
    change Spec.map φ₀ ≫ hV.fromSpec ≫ f = t
    rw [← Category.assoc, hφ₀]
    exact Over.w y₀
  have hy'red : Spec.map ψ ≫ y' = Spec.map ψ ≫ y₁.left := by
    change Spec.map ψ ≫ Spec.map (θ ≫ ρ') ≫ hV.fromSpec = _
    rw [← hφ₁, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg (· ≫ hV.fromSpec) (congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun b ↦ ?_)))
    change ψ (ρ (θ b)) = ψ (φ₁ b)
    rw [hρθ, map_add, map_sum, hψφ]
    have h0 : ∑ k, ψ (φ₀ ((θ b).snd k) * η k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [map_mul, hη, mul_zero]
    rw [h0, add_zero]
  have hy'coords (k : ι) : ofSection (y k) C y' = ofSection (y k) C y₁.left := by
    rw [hy'val, hval₁, hθy k, map_add, hρinl, hρinr]
    have h1 : ∑ j, φ₀ ((Pi.single k (1 : B) : ι → B) j) * η j = η k := by
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ k) h), Pi.single_eq_same, map_one, one_mul]
    rw [h1]
    change φ₀ (y k) + (φ₁ (y k) - φ₀ (y k)) = φ₁ (y k)
    ring
  -- uniqueness of the lift with the coordinates of `y₁`
  obtain ⟨_, -, huniq⟩ := hy (ψ := ψ) (t := t) (Spec.map ψ ≫ y₁.left)
    (fun k ↦ ofSection (y k) C y₁.left) (hy₁V.comp _)
    (by rw [Category.assoc]; exact congrArg (Spec.map ψ ≫ ·) (Over.w y₁))
    (funext fun k ↦ (isRegularOn_ofSection (y k) ψ y₁.left hy₁V).symm)
  have h1 := huniq (Over.homMk y' hy'base) ⟨hy'red, funext hy'coords⟩
  have h2 := huniq y₁ ⟨rfl, rfl⟩
  have hyy : y' = y₁.left := congrArg CommaMorphism.left (h1.trans h2.symm)
  rw [← hyy, hy'val, hρθ, hval₀]
  refine congrArg (φ₀ b + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [hy'coords k, hval₁, hval₀, hval₀]
  change φ₀ ((θ b).snd k) * (φ₁ (y k) - φ₀ (y k)) = _
  ring

/-- The partial derivatives of the functions on `V` in the étale chart `y`. -/
def IsEtaleChart.gradient (hV : IsAffineOpen V) (hy : IsEtaleChart f V y) :
    ι → Γ(X, V) → Γ(X, V) :=
  (hy.exists_gradient hV).choose

/-- The first-order formula for the partial derivatives `hy.gradient hV`. -/
theorem IsEtaleChart.ofSection_eq_add_gradient (hV : IsAffineOpen V) (hy : IsEtaleChart f V y)
    {C C' : CommRingCat} {ψ : C ⟶ C'} [IsSqZeroExt ψ] {t : Spec C ⟶ S}
    (y₀ y₁ : Over.mk t ⟶ Over.mk f) (h₀ : LandsIn y₀.left V)
    (hred : Spec.map ψ ≫ y₁.left = Spec.map ψ ≫ y₀.left) (b : Γ(X, V)) :
    ofSection b C y₁.left = ofSection b C y₀.left +
      ∑ j, (ofSection (y j) C y₁.left - ofSection (y j) C y₀.left) *
        ofSection (hy.gradient hV j b) C y₀.left :=
  (hy.exists_gradient hV).choose_spec.2.2.2 y₀ y₁ h₀ hred b

/-- The partial derivatives of the coordinates. -/
lemma IsEtaleChart.gradient_coord (hV : IsAffineOpen V) (hy : IsEtaleChart f V y) (j k : ι) :
    hy.gradient hV j (y k) = if k = j then 1 else 0 :=
  (hy.exists_gradient hV).choose_spec.1 j k

/-- The partial derivatives are additive. -/
lemma IsEtaleChart.gradient_add (hV : IsAffineOpen V) (hy : IsEtaleChart f V y) (j : ι)
    (a b : Γ(X, V)) : hy.gradient hV j (a + b) = hy.gradient hV j a + hy.gradient hV j b :=
  (hy.exists_gradient hV).choose_spec.2.1 j a b

/-- The partial derivatives satisfy the Leibniz rule. -/
lemma IsEtaleChart.gradient_mul (hV : IsAffineOpen V) (hy : IsEtaleChart f V y) (j : ι)
    (a b : Γ(X, V)) :
    hy.gradient hV j (a * b) = a * hy.gradient hV j b + b * hy.gradient hV j a :=
  (hy.exists_gradient hV).choose_spec.2.2.1 j a b

/-- **The partial derivatives of a function that is constant along the base vanish.** If a
function `c` on `V` takes the same value at any two points of `V` with the same image in `S`,
all its partial derivatives in the chart `y` are zero. -/
theorem IsEtaleChart.gradient_eq_zero_of_const (hV : IsAffineOpen V) (hy : IsEtaleChart f V y)
    (c : Γ(X, V))
    (hc : ∀ ⦃C : CommRingCat⦄ (x x' : Spec C ⟶ X), LandsIn x V → LandsIn x' V →
      x ≫ f = x' ≫ f → ofSection c C x = ofSection c C x') (j : ι) :
    hy.gradient hV j c = 0 := by
  let B : CommRingCat := Γ(X, V)
  let R : CommRingCat := of (TrivSqZeroExt B (ι → B))
  let ψ₀ : R ⟶ B := ofHom (fstHom B B (ι → B)).toRingHom
  let i₀ : B ⟶ R := ofHom (inlHom B (ι → B))
  have hi₀ψ₀ : i₀ ≫ ψ₀ = 𝟙 B := CommRingCat.hom_ext (RingHom.ext fun b ↦ by
    change (inl b : TrivSqZeroExt B (ι → B)).fst = b
    exact fst_inl _ b)
  let u : Spec B ⟶ X := hV.fromSpec
  have hu_eq : Spec.map (𝟙 B) ≫ hV.fromSpec = u := by rw [Spec.map_id, Category.id_comp]
  have hu : LandsIn u V := hu_eq ▸ landsIn_fromSpec hV _
  have huval (b : Γ(X, V)) : ofSection b B u = b := by
    have h1 := ofSection_map_fromSpec hV b (𝟙 B)
    rwa [hu_eq] at h1
  have hψ₀u : Spec.map ψ₀ ≫ Spec.map i₀ ≫ u = u := by
    rw [← Category.assoc, ← Spec.map_comp, hi₀ψ₀, Spec.map_id, Category.id_comp]
  have hbase₀ : u ≫ f = Spec.map ψ₀ ≫ Spec.map i₀ ≫ u ≫ f := by
    rw [← Category.assoc, ← Spec.map_comp, hi₀ψ₀, Spec.map_id, Category.id_comp]
  -- the constant point and the universal first-order point
  let y₀ : Over.mk (Spec.map i₀ ≫ u ≫ f) ⟶ Over.mk f :=
    Over.homMk (Spec.map i₀ ≫ u) (Category.assoc _ _ _)
  have hy₀V : LandsIn y₀.left V := hu.comp _
  have hy₀val (b : Γ(X, V)) : ofSection b R y₀.left = inl b := by
    have h1 := isRegularOn_ofSection b i₀ u hu
    rw [huval] at h1
    exact h1
  obtain ⟨Y, ⟨hY1, hY2⟩, -⟩ := hy (ψ := ψ₀) (t := Spec.map i₀ ≫ u ≫ f) u
    (fun k ↦ (inl (y k) + inr (Pi.single k 1) : TrivSqZeroExt B (ι → B))) hu hbase₀
    (by
      funext k
      change (inl (y k) + inr (Pi.single k 1) : TrivSqZeroExt B (ι → B)).fst = ofSection (y k) B u
      rw [huval, fst_add, fst_inl, fst_inr, add_zero])
  have hYV : LandsIn Y.left V :=
    (isSqZeroExt_fstHom (R := B) (M := ι → B)).landsIn_of_comp (by
      change LandsIn (Spec.map ψ₀ ≫ Y.left) V
      rw [hY1]
      exact hu)
  have hred : Spec.map ψ₀ ≫ Y.left = Spec.map ψ₀ ≫ y₀.left := hY1.trans hψ₀u.symm
  have h1 := hy.ofSection_eq_add_gradient hV y₀ Y hy₀V hred c
  have h2 : ofSection c R Y.left = ofSection c R y₀.left :=
    hc Y.left y₀.left hYV hy₀V ((Over.w Y).trans (Over.w y₀).symm)
  rw [h2, left_eq_add] at h1
  have h3 (k : ι) : ofSection (y k) R Y.left - ofSection (y k) R y₀.left =
      inr (Pi.single k 1) := by
    have h4 : ofSection (y k) R Y.left = inl (y k) + inr (Pi.single k 1) := congrFun hY2 k
    rw [h4, hy₀val, add_sub_cancel_left]
  have h6 : ∑ k, (ofSection (y k) R Y.left - ofSection (y k) R y₀.left) *
      ofSection (hy.gradient hV k c) R y₀.left =
      ∑ k, (inr (Pi.single k 1) : TrivSqZeroExt B (ι → B)) * inl (hy.gradient hV k c) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [h3 k, hy₀val]
  rw [h6] at h1
  have h7 (k : ι) : ((inr (Pi.single k 1) : TrivSqZeroExt B (ι → B)) *
      inl (hy.gradient hV k c)).snd j = if j = k then hy.gradient hV k c else 0 := by
    rw [inr_mul_inl, snd_inr]
    by_cases hjk : j = k
    · subst hjk
      simp
    · simp [hjk]
  have h5 : (∑ k, (inr (Pi.single k 1) : TrivSqZeroExt B (ι → B)) *
      inl (hy.gradient hV k c)).snd j = 0 := by
    rw [h1]
    rfl
  rw [snd_sum, Finset.sum_apply] at h5
  simp only [h7] at h5
  rw [Finset.sum_ite_eq Finset.univ j fun k ↦ hy.gradient hV k c] at h5
  simpa using h5

/-- **The Jacobian criterion for a change of étale coordinates.** Let `y` be étale coordinates on
an affine open `V` and `z` functions on `V`. On an open `V' ≤ V` at every point of which the
Jacobian matrix `(∂ z i / ∂ y j)` is invertible, the functions `z i` are étale coordinates. -/
theorem IsEtaleChart.of_isUnit_jacobian (hV : IsAffineOpen V) (hy : IsEtaleChart f V y)
    (z : ι → Γ(X, V)) {V' : X.Opens} (hV' : V' ≤ V)
    (hJ : ∀ ⦃C : CommRingCat⦄ (x : Spec C ⟶ X), LandsIn x V' →
      IsUnit (Matrix.of fun i j ↦ ofSection (hy.gradient hV j (z i)) C x).det) :
    IsEtaleChart f V' (fun i ↦ X.presheaf.map (homOfLE hV').op (z i)) := by
  intro C C' ψ hψ t x l hx hxt hl
  have hxV : LandsIn x V := hx.mono hV'
  have hzres (i : ι) {C₁ : CommRingCat} {w : Spec C₁ ⟶ X} (hw : LandsIn w V') :
      ofSection (X.presheaf.map (homOfLE hV').op (z i)) C₁ w = ofSection (z i) C₁ w :=
    ofSection_map (s := z i) (homOfLE hV').op hw
  -- a first lift, in the chart `y`
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ι → C, ψ ∘ l₀ = (fun s ↦ ofSection s C' x) ∘ y := by
    choose l₀ hl₀ using fun i ↦ hψ.coe_surjective (ofSection (y i) C' x)
    exact ⟨l₀, funext hl₀⟩
  obtain ⟨y₀, ⟨hy₀1, hy₀2⟩, -⟩ := hy x l₀ hxV hxt hl₀
  have hy₀V' : LandsIn y₀.left V' := hψ.landsIn_of_comp (hy₀1.symm ▸ hx)
  have hy₀V : LandsIn y₀.left V := hy₀V'.mono hV'
  let J₀ : Matrix ι ι C := Matrix.of fun i j ↦ ofSection (hy.gradient hV j (z i)) C y₀.left
  have hJ₀ : IsUnit J₀.det := hJ y₀.left hy₀V'
  -- the correction of the coordinates
  let δ : ι → C := fun i ↦ l i - ofSection (z i) C y₀.left
  have hδ (i : ι) : ψ (δ i) = 0 := by
    have h1 := congrFun hl i
    simp only [Function.comp_apply] at h1
    have h2 := isRegularOn_ofSection (z i) ψ y₀.left hy₀V
    rw [hy₀1] at h2
    change ψ (l i - ofSection (z i) C y₀.left) = 0
    rw [map_sub, h1, hzres i hx, h2, sub_self]
  let η : ι → C := J₀⁻¹.mulVec δ
  have hη (j : ι) : ψ (η j) = 0 := by
    change ψ (∑ i, J₀⁻¹ j i * δ i) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_mul, hδ, mul_zero]
  have hl₁ : ψ ∘ (fun j ↦ l₀ j + η j) = (fun s ↦ ofSection s C' x) ∘ y := by
    funext j
    have h1 := congrFun hl₀ j
    simp only [Function.comp_apply] at h1 ⊢
    rw [map_add, hη, add_zero, h1]
  obtain ⟨y₁, ⟨hy₁1, hy₁2⟩, -⟩ := hy x _ hxV hxt hl₁
  have hy₁V' : LandsIn y₁.left V' := hψ.landsIn_of_comp (hy₁1.symm ▸ hx)
  have hz₁ (i : ι) : ofSection (z i) C y₁.left = l i := by
    rw [hy.ofSection_eq_add_gradient hV y₀ y₁ hy₀V (hy₁1.trans hy₀1.symm) (z i)]
    have h1 (j : ι) : ofSection (y j) C y₁.left - ofSection (y j) C y₀.left = η j := by
      have h2 := congrFun hy₁2 j
      have h3 := congrFun hy₀2 j
      simp only [Function.comp_apply] at h2 h3
      rw [h2, h3, add_sub_cancel_left]
    simp only [h1]
    have h4 : ∑ j, η j * ofSection (hy.gradient hV j (z i)) C y₀.left = (J₀.mulVec η) i := by
      change _ = ∑ j, J₀ i j * η j
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [h4]
    change _ + (J₀.mulVec (J₀⁻¹.mulVec δ)) i = l i
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J₀ hJ₀, Matrix.one_mulVec]
    change ofSection (z i) C y₀.left + (l i - ofSection (z i) C y₀.left) = l i
    ring
  refine ⟨y₁, ⟨hy₁1, funext fun i ↦ ?_⟩, fun y₂ ⟨hy₂1, hy₂2⟩ ↦ ?_⟩
  · simp only [Function.comp_apply]
    rw [hzres i hy₁V', hz₁ i]
  · -- uniqueness: the coordinates `y` of the two lifts agree
    have hy₂V' : LandsIn y₂.left V' := hψ.landsIn_of_comp (hy₂1.symm ▸ hx)
    have hy₁V : LandsIn y₁.left V := hy₁V'.mono hV'
    let J₁ : Matrix ι ι C := Matrix.of fun i j ↦ ofSection (hy.gradient hV j (z i)) C y₁.left
    have hJ₁ : IsUnit J₁.det := hJ y₁.left hy₁V'
    let ζ : ι → C := fun j ↦ ofSection (y j) C y₂.left - ofSection (y j) C y₁.left
    have hζ : J₁.mulVec ζ = 0 := by
      funext i
      have h1 := hy.ofSection_eq_add_gradient hV y₁ y₂ hy₁V (hy₂1.trans hy₁1.symm) (z i)
      have h2 := congrFun hy₂2 i
      simp only [Function.comp_apply] at h2
      rw [hzres i hy₂V'] at h2
      rw [h2, hz₁ i] at h1
      have h3 : ∑ j, (ofSection (y j) C y₂.left - ofSection (y j) C y₁.left) *
          ofSection (hy.gradient hV j (z i)) C y₁.left = 0 := by
        have h4 := h1
        rw [left_eq_add] at h4
        exact h4
      change ∑ j, J₁ i j * ζ j = 0
      rw [← h3]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hζ0 : ζ = 0 := by
      have h1 : J₁⁻¹.mulVec (J₁.mulVec ζ) = ζ := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J₁ hJ₁, Matrix.one_mulVec]
      rw [← h1, hζ, Matrix.mulVec_zero]
    obtain ⟨_, -, huniq⟩ := hy x (fun j ↦ ofSection (y j) C y₁.left) hxV hxt
      (funext fun j ↦ by
        have h1 := isRegularOn_ofSection (y j) ψ y₁.left hy₁V
        rw [hy₁1] at h1
        exact h1.symm)
    have h5 := huniq y₂ ⟨hy₂1, funext fun j ↦ sub_eq_zero.1 (congrFun hζ0 j)⟩
    have h6 := huniq y₁ ⟨hy₁1, rfl⟩
    exact h5.trans h6.symm

/-- **The Jacobian criterion on the locus where the Jacobian determinant is invertible.** For
étale coordinates `y` on an affine open `V` and functions `z` on `V`, the `z i` are étale
coordinates on the basic open of the determinant of the matrix `(∂ z i / ∂ y j)`. -/
theorem IsEtaleChart.of_basicOpen_jacobian (hV : IsAffineOpen V) (hy : IsEtaleChart f V y)
    (z : ι → Γ(X, V)) :
    IsEtaleChart f (X.basicOpen (Matrix.of fun i j ↦ hy.gradient hV j (z i)).det)
      (fun i ↦ X.presheaf.map (homOfLE (X.basicOpen_le _)).op (z i)) := by
  refine hy.of_isUnit_jacobian hV z (X.basicOpen_le _) fun C x hx ↦ ?_
  have hxV : LandsIn x V := hx.mono (X.basicOpen_le _)
  have h1 := (landsIn_basicOpen hxV _).1 hx
  rw [ofSection_eq hxV] at h1
  have h2 := RingHom.map_det (evalSection x hxV).hom (Matrix.of fun i j ↦ hy.gradient hV j (z i))
  have h3 : (Matrix.of fun i j ↦ ofSection (hy.gradient hV j (z i)) C x) =
      (evalSection x hxV).hom.mapMatrix (Matrix.of fun i j ↦ hy.gradient hV j (z i)) := by
    ext i j
    rw [Matrix.of_apply, ofSection_eq hxV]
    rfl
  rw [h3, ← h2]
  exact h1

/-! ### Polynomial changes of coordinates -/

section Polynomial

variable {R : Type} [CommRing R]

/-- **The partial derivatives of a polynomial in the coordinates.** For a ring map `ρ` from `R`
to the functions on `V` whose values are constant along the base, the partial derivative of the
polynomial `Q (y)` with respect to `y j` is `(∂Q/∂X j) (y)`. -/
theorem IsEtaleChart.gradient_eval₂ (hV : IsAffineOpen V) (hy : IsEtaleChart f V y)
    (ρ : R →+* Γ(X, V))
    (hρ : ∀ (r : R) ⦃C : CommRingCat⦄ (x x' : Spec C ⟶ X), LandsIn x V → LandsIn x' V →
      x ≫ f = x' ≫ f → ofSection (ρ r) C x = ofSection (ρ r) C x')
    (Q : MvPolynomial ι R) (j : ι) :
    hy.gradient hV j (MvPolynomial.eval₂ ρ y Q) =
      MvPolynomial.eval₂ ρ y (MvPolynomial.pderiv j Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.eval₂_C, hy.gradient_eq_zero_of_const hV (ρ r) (hρ r) j,
      MvPolynomial.pderiv_C, MvPolynomial.eval₂_zero]
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, hy.gradient_add hV, hp, hq, map_add, MvPolynomial.eval₂_add]
  | mul_X p k hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hy.gradient_mul hV, hp,
      hy.gradient_coord hV, Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.eval₂_add,
      smul_eq_mul, smul_eq_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X]
    by_cases h : k = j
    · subst h
      simp
    · simp [h]

/-- **A polynomial change of étale coordinates.** For étale coordinates `y` on an affine open
`V` and polynomials `Q i` with coefficients constant along the base, the functions `Q i (y)`
are étale coordinates on the basic open of the determinant of the formal Jacobian matrix
`(∂ Q i / ∂ X j) (y)`. -/
theorem IsEtaleChart.of_polynomial (hV : IsAffineOpen V) (hy : IsEtaleChart f V y)
    (ρ : R →+* Γ(X, V))
    (hρ : ∀ (r : R) ⦃C : CommRingCat⦄ (x x' : Spec C ⟶ X), LandsIn x V → LandsIn x' V →
      x ≫ f = x' ≫ f → ofSection (ρ r) C x = ofSection (ρ r) C x')
    (Q : ι → MvPolynomial ι R) :
    IsEtaleChart f
      (X.basicOpen (Matrix.of fun i j ↦
        MvPolynomial.eval₂ ρ y (MvPolynomial.pderiv j (Q i))).det)
      (fun i ↦ X.presheaf.map (homOfLE (X.basicOpen_le _)).op (MvPolynomial.eval₂ ρ y (Q i))) := by
  have h := hy.of_basicOpen_jacobian hV fun i ↦ MvPolynomial.eval₂ ρ y (Q i)
  have key : ∀ M' : Matrix ι ι Γ(X, V),
      M' = (Matrix.of fun i j ↦ hy.gradient hV j (MvPolynomial.eval₂ ρ y (Q i))) →
      IsEtaleChart f (X.basicOpen M'.det)
        (fun i ↦ X.presheaf.map (homOfLE (X.basicOpen_le _)).op
          (MvPolynomial.eval₂ ρ y (Q i))) := by
    rintro _ rfl
    exact h
  exact key _ (Matrix.ext fun i j ↦ (hy.gradient_eval₂ hV ρ hρ (Q i) j).symm)

end Polynomial

end New
