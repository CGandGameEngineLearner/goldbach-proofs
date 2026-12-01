import New.Derivatives.Vacuum.TaylorPoint

/-!
# Germs of families of points of a fibre product

A family of complex points of a fibre product `X ×_S T` over an affine scheme `S` is holomorphic
at a point (more generally, has a germ there in a class `Q` of functions closed under analytic
operations) as soon as its two projections are. No projective embedding is needed: on a product of
affine opens every function is a polynomial in functions of the two factors.

## Main results

* `New.HasGermAt.of_isPullback`: a family of points of a fibre product over an affine base has a
  germ of class `Q` if its two projections have one.
-/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry Limits PointFn Filter
open scoped Topology

variable {X Y S T : Scheme.{0}} {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}
  {W : Type*} [TopologicalSpace W] {Q : (W → ℂ) → Prop} {w₀ : W}

/-- A function that agrees near `w₀` with a function of the class `Q` is in the class. -/
lemma GermClass.congr [hQ : GermClass Q w₀] {u v : W → ℂ} (hu : Q u) (h : u =ᶠ[𝓝 w₀] v) :
    Q v :=
  (hQ.comp (p := fun w (_ : Fin 1) ↦ u w) fun _ ↦ hu).2 (g := fun q ↦ q 0)
    (ContDiffAt.analyticAt (by fun_prop)) h

/-- **Germs on a fibre product.** Let `Y = X ×_S T` with `S` affine. A family of complex points of
`Y` has a germ of class `Q` at `w₀` if its projections to `X` and to `T` have one. -/
theorem HasGermAt.of_isPullback [hQ : GermClass Q w₀] (H : IsPullback g iY iX f) [IsAffine S]
    {φ : W → (Spec (CommRingCat.of ℂ) ⟶ Y)}
    (hX : HasGermAt Q (fun w ↦ φ w ≫ g) w₀) (hT : HasGermAt Q (fun w ↦ φ w ≫ iY) w₀) :
    HasGermAt Q φ w₀ := by
  obtain ⟨UX, hUX, hx⟩ := exists_isAffineOpen_landsIn (φ w₀ ≫ g)
  obtain ⟨UT, hUT, ht⟩ := exists_isAffineOpen_landsIn (φ w₀ ≫ iY)
  have hUS : IsAffineOpen (⊤ : S.Opens) := isAffineOpen_top S
  have hUST : UT ≤ f ⁻¹ᵁ (⊤ : S.Opens) := by simp
  have hUSX : UX ≤ iX ⁻¹ᵁ (⊤ : S.Opens) := by simp
  let UY : Y.Opens := g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT
  have hUY_eq : UY = g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT := rfl
  have h_push := (isIso_pushoutSection_iff H hUST hUSX hUY_eq).mp
    (isIso_pushoutSection_of_isAffineOpen H hUST hUSX hUY_eq hUS hUT hUX)
  have hUY : IsAffineOpen UY := by
    have : IsAffine (⊤ : S.Opens) := hUS
    have : IsAffine UT := hUT
    have : IsAffine UX := hUX
    exact .of_isIso (Scheme.Hom.isPullback_resLE H hUST hUSX hUY_eq).isoPullback.hom
  have h_near : ∀ᶠ w : W in 𝓝 w₀, LandsIn (φ w) UY := by
    filter_upwards [(hX (isRegularOn_ofSection 0) hx).1, (hT (isRegularOn_ofSection 0) ht).1]
      with w h1 h2
    exact landsIn_inf.2 ⟨landsIn_preimage.2 h1, landsIn_preimage.2 h2⟩
  -- the sections over `UY` with a germ of class `Q` along `φ` form a subring
  let P (s : Γ(Y, UY)) : Prop := Q fun w ↦ ofSection s _ (φ w)
  have hP_add {a b : Γ(Y, UY)} (ha : P a) (hb : P b) : P (a + b) :=
    (hQ.comp (p := fun w (i : Fin 2) ↦ ofSection (![a, b] i) _ (φ w))
      (fun i ↦ by fin_cases i <;> assumption)).2 (g := fun q ↦ q 0 + q 1)
      (ContDiffAt.analyticAt (by fun_prop)) (.of_forall fun w ↦ by simp [map_add])
  have hP_mul {a b : Γ(Y, UY)} (ha : P a) (hb : P b) : P (a * b) :=
    (hQ.comp (p := fun w (i : Fin 2) ↦ ofSection (![a, b] i) _ (φ w))
      (fun i ↦ by fin_cases i <;> assumption)).2 (g := fun q ↦ q 0 * q 1)
      (ContDiffAt.analyticAt (by fun_prop)) (.of_forall fun w ↦ by simp [map_mul])
  have hP_const (c : ℂ) : Q fun _ : W ↦ c :=
    (hQ.comp (p := fun _ (i : Fin 0) ↦ i.elim0) fun i ↦ i.elim0).2 (g := fun _ ↦ c)
      analyticAt_const (.of_forall fun _ ↦ rfl)
  have hP_zero : P 0 := by
    change Q fun w ↦ ofSection (0 : Γ(Y, UY)) _ (φ w)
    simpa using hP_const 0
  have hP_one : P 1 :=
    GermClass.congr (hP_const 1) (h_near.mono fun w hw ↦ by simp [ofSection_eq hw])
  have hP_neg {a : Γ(Y, UY)} (ha : P a) : P (-a) :=
    (hQ.comp (p := fun w (_ : Fin 1) ↦ ofSection a _ (φ w)) fun _ ↦ ha).2 (g := fun q ↦ -q 0)
      (ContDiffAt.analyticAt (by fun_prop)) (.of_forall fun w ↦ by simp [map_neg])
  let 𝔅 : Subring Γ(Y, UY) :=
    { carrier := {s | P s}
      mul_mem' := hP_mul
      one_mem' := hP_one
      add_mem' := hP_add
      zero_mem' := hP_zero
      neg_mem' := hP_neg }
  -- it contains the functions of the two factors
  have h₁ (a : Γ(X, UX)) : g.appLE UX UY (by simp [UY]) a ∈ 𝔅 :=
    GermClass.congr (hX (isRegularOn_ofSection a) hx).2
      (h_near.mono fun w hw ↦ (ofSection_appLE g _ a hw).symm)
  have h₂ (a : Γ(T, UT)) : iY.appLE UT UY (by simp [UY]) a ∈ 𝔅 :=
    GermClass.congr (hT (isRegularOn_ofSection a) ht).2
      (h_near.mono fun w hw ↦ (ofSection_appLE iY _ a hw).symm)
  -- hence everything, since the sections over `UY` are the push-out of those of the factors
  let ι : CommRingCat.of 𝔅 ⟶ Γ(Y, UY) := CommRingCat.ofHom 𝔅.subtype
  let j₁ : Γ(X, UX) ⟶ CommRingCat.of 𝔅 :=
    CommRingCat.ofHom ((g.appLE UX UY (by simp [UY])).hom.codRestrict 𝔅 h₁)
  let j₂ : Γ(T, UT) ⟶ CommRingCat.of 𝔅 :=
    CommRingCat.ofHom ((iY.appLE UT UY (by simp [UY])).hom.codRestrict 𝔅 h₂)
  have hj₁ : j₁ ≫ ι = g.appLE UX UY (by simp [UY]) := rfl
  have hj₂ : j₂ ≫ ι = iY.appLE UT UY (by simp [UY]) := rfl
  have h_compat : iX.appLE ⊤ UX hUSX ≫ j₁ = f.appLE ⊤ UT hUST ≫ j₂ :=
    CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext
      (congrArg (fun k ↦ k.hom r) h_push.w))
  let d := h_push.desc j₁ j₂ h_compat
  have hd : d ≫ ι = 𝟙 _ := by
    refine h_push.hom_ext ?_ ?_
    · rw [← Category.assoc, h_push.inl_desc, hj₁, Category.comp_id]
    · rw [← Category.assoc, h_push.inr_desc, hj₂, Category.comp_id]
  refine HasGermAt.of_affine hUY h_near fun s ↦ ?_
  have hs : ((d.hom s : 𝔅) : Γ(Y, UY)) = s := congrArg (fun k ↦ k.hom s) hd
  exact hs ▸ (d.hom s).property

end New
