import Lib.Shimura.ThetaModuli.FamilyFromPoints

/-!
# The closed subgroup of `A × A` spanned by a line of points

Let `A` be an abelian scheme over `ℂ` with an action of a commutative ring `O`, and let
`E : V → A(ℂ)` be a surjective homomorphism from a complex vector space on which `O` acts
compatibly. For `c₀, c₁` in `O`, the points `(E (c₀ z), E (c₁ z))`, `z` in `V`, form a subgroup of
`(A × A)(ℂ)`. This file shows that their reduced closure `K` in `A × A` is an abelian scheme with
an action of `O`, and that, when the pair `(c₀, c₁)` is fixed by a matrix `r` over `O` of the
shape `r i j = c i · b j` (the `b j` acting on `V` only), these points are all the complex points
of `K`. With `O` the integers of a number field and `c₀, c₁` generators of an ideal `I`, this is
the quotient of `A` by its `I`-torsion, realised inside `A × A` with no quotient construction: the
kernel of `z ↦ (E (c₀ z), E (c₁ z))` is the set of `z` with `c₀ z` and `c₁ z` in the kernel of `E`.

The scheme `K` is built with the constructor of abelian schemes from dense complex points,
`New.exists_isAbelianScheme`: the addition, the zero and the action of `A × A` restrict to `K`
because they do so on the dense points.

## Main statements

* `New.exists_closedSubgroup_of_pair`: the abelian scheme `K`, its closed immersion into `A ⊗ A`,
  and the surjective, `O`-equivariant homomorphism `V → K(ℂ)`.
* `New.exists_closedSubgroup_projective`: in addition the Segre projective embedding of `K` by its
  two projections to `A`, the homogeneous coordinates of the points, and the holomorphy of the
  homomorphism.
-/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
  LineBundle PointFn AddObj Variety Scheme Category Over IsLocalRing

local notation "ℂS" => Spec (CommRingCat.of ℂ)

/-- A separating family stays separating after an isomorphism of schemes. -/
lemma IsSeparatingFamily.comp_iso {Z : Type} {X Y : Scheme} {ξ : Z → (ℂS ⟶ X)}
    (hξ : IsSeparatingFamily ξ) (f : X ⟶ Y) [IsIso f] :
    IsSeparatingFamily fun z ↦ ξ z ≫ f := by
  obtain ⟨h_red, h_dense⟩ := hξ
  refine ⟨isReduced_of_isOpenImmersion (inv f), ?_⟩
  have h_surj : Function.Surjective f := (f.homeomorph).surjective
  exact (h_surj.denseRange.comp h_dense f.continuous :)

/-- The reduced closure, as a scheme over `ℂ`, of a family of complex points. -/
lemma exists_closure_of_points {B : Over ℂS} {Z : Type} (ξ : Z → ComplexPoint B) :
    ∃ (K : Over ℂS) (i : K ⟶ B) (e : Z → ComplexPoint K), IsClosedImmersion i.left ∧
      (∀ z, e z ≫ i = ξ z) ∧ IsSeparatingFamily fun z ↦ (e z).left := by
  obtain ⟨Y, i, e, hi, he, h_sep⟩ := exists_reduced_closure fun z ↦ (ξ z).left
  refine ⟨Over.mk (i ≫ B.hom), Over.homMk i, fun z ↦ Over.homMk (e z) ?_, hi, fun z ↦ ?_, h_sep⟩
  · simp [reassoc_of% he z]
  · ext1
    exact he z

/-- A morphism to `B` from a scheme with a separating family of complex points whose images lie in
the closed subscheme `K` factors through `K`. -/
lemma exists_factor_of_points {B K X : Over ℂS} (i : K ⟶ B) [IsClosedImmersion i.left]
    {W : Type} {x : W → ComplexPoint X} (hx : IsSeparatingFamily fun w ↦ (x w).left)
    (f : X ⟶ B) (h : ∀ w, ∃ p : ComplexPoint K, p ≫ i = x w ≫ f) :
    ∃ g : X ⟶ K, g ≫ i = f := by
  obtain ⟨h_red, h_dense⟩ := hx
  obtain ⟨g, hg⟩ := exists_lift_of_dense_preimage i.left f.left (h_dense.mono (by
    rintro _ ⟨w, rfl⟩
    obtain ⟨p, hp⟩ := h w
    have h_pt : (p ≫ i).left (closedPoint ℂ) = (x w ≫ f).left (closedPoint ℂ) := by rw [hp]
    exact ⟨p.left (closedPoint ℂ), h_pt⟩))
  refine ⟨Over.homMk g ?_, by ext1; exact hg⟩
  rw [← Over.w i, reassoc_of% hg, Over.w f]

/-- The pull-back along a homomorphism of a class with the parallelogram law has the
parallelogram law. -/
lemma Pic.ParallelogramLaw.pull {S : Scheme} {A B : Over S} [AddObj A] [AddObj B]
    {c : Pic A.left} (hc : c.ParallelogramLaw) (f : B ⟶ A) [IsAdditive f] :
    (Pic.pull f.left c).ParallelogramLaw := by
  intro T x y
  have key (z : T ⟶ B) : (Pic.pull f.left c).atPoint z = c.atPoint (z ≫ f) :=
    (Pic.pull_comp (q := z.left) (p := f.left) c).symm
  have h := hc (x ≫ f) (y ≫ f)
  rw [key, key, key, key, key]
  simpa [add_comp, AddGrpObj.sub_comp, AddMonObj.zero_comp] using h

/-- A finite sum of classes with the parallelogram law has the parallelogram law. -/
lemma Pic.ParallelogramLaw.sum {S : Scheme} {A : Over S} [AddObj A] {ι : Type} (s : Finset ι)
    (c : ι → Pic A.left) (h : ∀ i ∈ s, (c i).ParallelogramLaw) :
    (∑ i ∈ s, c i).ParallelogramLaw := by
  refine Finset.sum_induction c Pic.ParallelogramLaw (fun a b ha hb T x y ↦ ?_)
    (fun T x y ↦ by simp [Pic.atPoint]) h
  have h1 := ha x y
  have h2 := hb x y
  simp only [Pic.atPoint, map_add] at h1 h2 ⊢
  linear_combination (norm := module) h1 + h2

variable {O : Type} [CommRing O] {V : Type} [FinComplexSpace V] {A : Over ℂS} [IsAbelianScheme A]
  [ModuleObj O A]

/-- **The closed subgroup spanned by a line of points.** Let `E : V → A(ℂ)` be a surjective
homomorphism, equivariant for the actions of `O` (`F` on `V`). Let `c 0`, `c 1` be in `O`, and let
`r` be a matrix over `O` that fixes the pair `c` (`hrc`) and acts on `V` by
`F (r i j) = F (c i) ∘ β j` for linear maps `β j` of `V` (`hr`). Then the reduced closure `K` in
`A ⊗ A` of the points `(E (c 0 z), E (c 1 z))` is an abelian scheme with an action of `O`, and
`z ↦ (E (c 0 z), E (c 1 z))` is a surjective `O`-equivariant homomorphism from `V` to the complex
points of `K`; the two projections of `K` to `A` are homomorphisms. -/
theorem exists_closedSubgroup_of_pair (E : V →+ ComplexPoint A) (hE : Function.Surjective E)
    (F : O →+* V →L[ℂ] V) (hF : ∀ (d : O) (z : V), E (F d z) = d • E z)
    (c : Fin 2 → O) (r : Fin 2 → Fin 2 → O) (β : Fin 2 → V →ₗ[ℂ] V)
    (hr : ∀ (i j : Fin 2) (z : V), F (r i j) z = F (c i) (β j z))
    (hrc : ∀ i : Fin 2, r i 0 * c 0 + r i 1 * c 1 = c i) :
    ∃ (K : Over ℂS) (_ : IsAbelianScheme K) (_ : ModuleObj O K) (i : K ⟶ A ⊗ A)
      (e : V →+ ComplexPoint K), IsClosedImmersion i.left ∧
      (∀ z : V, e z ≫ i = lift (E (F (c 0) z)) (E (F (c 1) z))) ∧
      Function.Surjective e ∧ (∀ (d : O) (z : V), e (F d z) = d • e z) ∧
      IsAdditive (i ≫ fst A A) ∧ IsAdditive (i ≫ snd A A) := by
  have h_one : Subsingleton ℂS := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  -- the points, and the three morphisms of `A ⊗ A`
  let ξ : V → ComplexPoint (A ⊗ A) := fun z ↦ lift (E (F (c 0) z)) (E (F (c 1) z))
  let addB : (A ⊗ A) ⊗ (A ⊗ A) ⟶ A ⊗ A :=
    lift (fst (A ⊗ A) (A ⊗ A) ≫ fst A A + snd (A ⊗ A) (A ⊗ A) ≫ fst A A)
      (fst (A ⊗ A) (A ⊗ A) ≫ snd A A + snd (A ⊗ A) (A ⊗ A) ≫ snd A A)
  let actB (d : O) : A ⊗ A ⟶ A ⊗ A := lift (d • fst A A) (d • snd A A)
  let idem : A ⊗ A ⟶ A ⊗ A :=
    lift (r 0 0 • fst A A + r 0 1 • snd A A) (r 1 0 • fst A A + r 1 1 • snd A A)
  have hF_mul (a b : O) (z : V) : F a (F b z) = F (a * b) z := by
    rw [map_mul]
    rfl
  have hξ_add (y z : V) : ξ (y + z) = lift (ξ y) (ξ z) ≫ addB := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [ξ, addB, comp_add, map_add]
  have hξ_act (d : O) (z : V) : ξ z ≫ actB d = ξ (F d z) := by
    have h_comm (a : O) : d • E (F a z) = E (F a (F d z)) := by
      rw [← hF, hF_mul, mul_comm, ← hF_mul]
    apply CartesianMonoidalCategory.hom_ext <;> simp [ξ, actB, ModuleObj.comp_smul, h_comm]
  have hξ_idem (z : V) : ξ z ≫ idem = ξ z := by
    have h (i : Fin 2) : r i 0 • E (F (c 0) z) + r i 1 • E (F (c 1) z) = E (F (c i) z) := by
      rw [← hF, ← hF, hF_mul, hF_mul, ← map_add, ← hrc i, map_add]
      simp
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [ξ, idem, comp_add, ModuleObj.comp_smul, h]
  obtain ⟨K, i, e, hi, he, h_sep⟩ := exists_closure_of_points ξ
  have h_cancel {T : Over ℂS} {a b : T ⟶ K} (h : a ≫ i = b ≫ i) : a = b := by
    ext1
    exact (cancel_mono i.left).1 (by rw [← Over.comp_left, ← Over.comp_left, h])
  -- `K` is proper, flat and reduced over `ℂ`
  have hB_proper : IsProper (A ⊗ A).hom :=
    (inferInstance : IsProper (pullback.fst A.hom A.hom ≫ A.hom))
  have hK_proper : IsProper K.hom := by
    rw [← Over.w i]
    infer_instance
  have hK_red : IsReduced K.left := h_sep.1
  have hK_flat : Flat K.hom := inferInstance
  have h_base : IsDenseFamily fun _ : Unit ↦ 𝟙 ℂS := fun p ↦ by
    rw [Subsingleton.elim p ((𝟙 ℂS : ℂS ⟶ ℂS) (closedPoint ℂ))]
    exact subset_closure ⟨(), rfl⟩
  -- the action and the addition restrict to `K`
  have h_act (d : O) : ∃ f : K ⟶ K, f ≫ i = i ≫ actB d :=
    exists_factor_of_points i h_sep (i ≫ actB d) fun z ↦
      ⟨e (F d z), by rw [he, ← Category.assoc, he, hξ_act]⟩
  choose f hf using h_act
  have h_pairs : IsSeparatingFamily fun s : V × V ↦
      (lift (e s.2) (e s.1) : ComplexPoint (K ⊗ K)).left :=
    IsSeparatingFamily.prod (S := ℂS) (A := K) (B := K) (ξ := fun _ : Unit ↦ 𝟙 ℂS)
      (η := fun _ : V ↦ 𝟙 ℂS) (y := fun w ↦ e w) (e := fun _ v ↦ e v) h_sep h_base h_sep.1
      fun w ↦ by
        have h := (h_sep.comp_iso (inv (pullback.fst K.hom (𝟙 ℂS)))).2
        convert h using 2 with v
        exact (IsIso.eq_comp_inv _).2 (pullback.lift_fst ..)
  have h_add : ∃ m : K ⊗ K ⟶ K, m ≫ i = (i ⊗ₘ i) ≫ addB :=
    exists_factor_of_points i h_pairs ((i ⊗ₘ i) ≫ addB) fun s ↦
      ⟨e (s.2 + s.1), by rw [he, hξ_add, ← Category.assoc, CartesianMonoidalCategory.lift_map, he, he]⟩
  obtain ⟨m, hm⟩ := h_add
  -- `K` is an abelian scheme
  obtain ⟨hK, hO, ε, h_eq, h_smul⟩ :=
    exists_isAbelianScheme (ι := Unit) (κ := Unit) (S := ℂS) (η := fun _ ↦ 𝟙 ℂS) id h_base
      (O := O) (A := K) (e := fun _ z ↦ e z)
      (fun _ ↦ by
        have h := h_sep.comp_iso (ρ_ K).inv.left
        have h_fun : (fun v : V ↦ (lift (e v) (𝟙 (Over.mk (𝟙 ℂS)))).left) =
            fun v ↦ (e v).left ≫ (ρ_ K).inv.left := by
          funext v
          rw [← Over.comp_left]
          congr 1
          apply CartesianMonoidalCategory.hom_ext
          · exact (by simp : lift (e v) (𝟙 (𝟙_ (Over ℂS))) ≫ fst K (𝟙_ (Over ℂS)) =
              (e v ≫ (ρ_ K).inv) ≫ fst K (𝟙_ (Over ℂS)))
          · exact toUnit_unique (X := 𝟙_ (Over ℂS)) _ _
        show IsSeparatingFamily fun v : V ↦ (lift (e v) (𝟙 (Over.mk (𝟙 ℂS)))).left
        rw [h_fun]
        exact h)
      ⟨h_sep.1, h_sep.2.mono (by rintro _ ⟨v, rfl⟩; exact ⟨((), v), rfl⟩)⟩
      (fun s ↦ ⟨ℂ, inferInstance, inferInstance, 𝟙 _, specializes_of_eq (Subsingleton.elim _ _),
        isReduced_of_isOpenImmersion (pullback.fst K.hom (𝟙 ℂS))⟩)
      (f := f) (F := fun _ ↦ F)
      (fun d _ z ↦ h_cancel (by rw [Category.assoc, hf, ← Category.assoc, he, hξ_act, he]))
      m (e 0)
      (fun _ y z ↦ h_cancel (by rw [Category.assoc, hm, ← Category.assoc, CartesianMonoidalCategory.lift_map, he, he, he,
        hξ_add]))
      (fun _ ↦ (congrArg (· ≫ e 0) (toUnit_unique (toUnit (𝟙_ (Over ℂS))) (𝟙 _))).trans
        (Category.id_comp _))
  have h_e (z : V) : ε () z = e z := (congrFun (congrFun h_eq ()) z).symm
  -- the two projections of `K` are homomorphisms: checked on the dense pairs of points
  have h_additive (π : A ⊗ A ⟶ A) (hπ : ∀ y z : V, ξ (y + z) ≫ π = ξ y ≫ π + ξ z ≫ π) :
      IsAdditive (i ≫ π) := by
    refine isAdditive_of_universal (IsSeparatingFamily.hom_ext (η := fun _ : V × V ↦ 𝟙 ℂS)
      (e := fun s ↦ lift (e s.2) (e s.1)) h_pairs fun s ↦ ?_)
    have h1 : lift (e s.2) (e s.1) ≫ (fst K K + snd K K) = e (s.2 + s.1) := by
      rw [comp_add, lift_fst, lift_snd, ← h_e, ← h_e, ← h_e, map_add]
    have h2 : lift (e s.2) (e s.1) ≫ (fst K K ≫ i ≫ π + snd K K ≫ i ≫ π) =
        ξ s.2 ≫ π + ξ s.1 ≫ π := by
      rw [comp_add, lift_fst_assoc, lift_snd_assoc, ← Category.assoc, ← Category.assoc, he, he]
    rw [← Category.assoc, h1, ← Category.assoc, he, h2]
    exact hπ _ _
  refine ⟨K, hK, hO, i, ε (), hi, fun z ↦ by rw [h_e, he], fun p ↦ ?_, fun d z ↦ by
    rw [h_e, h_e]
    exact (h_smul d () z).symm,
    h_additive _ fun y z ↦ by simp [ξ, map_add], h_additive _ fun y z ↦ by simp [ξ, map_add]⟩
  -- every complex point of `K` is fixed by the idempotent, hence is one of the points
  have h_fix : i ≫ idem = i :=
    IsSeparatingFamily.hom_ext (η := fun _ : V ↦ 𝟙 ℂS) (e := fun z ↦ e z) h_sep fun z ↦ by
      rw [← Category.assoc, he, hξ_idem]
  obtain ⟨v₀, hv₀⟩ := hE (p ≫ i ≫ fst A A)
  obtain ⟨v₁, hv₁⟩ := hE (p ≫ i ≫ snd A A)
  refine ⟨β 0 v₀ + β 1 v₁, h_cancel ?_⟩
  have h_coord (k : Fin 2) : r k 0 • E v₀ + r k 1 • E v₁ = E (F (c k) (β 0 v₀ + β 1 v₁)) := by
    rw [← hF, ← hF, hr, hr, ← map_add, ← map_add]
  rw [h_e, he, ← h_fix, ← Category.assoc]
  apply CartesianMonoidalCategory.hom_ext
  · have h : ((p ≫ i) ≫ idem) ≫ fst A A = r 0 0 • E v₀ + r 0 1 • E v₁ := by
      simp [idem, comp_add, ModuleObj.comp_smul, hv₀, hv₁]
    rw [h, h_coord]
    simp [ξ]
  · have h : ((p ≫ i) ≫ idem) ≫ snd A A = r 1 0 • E v₀ + r 1 1 • E v₁ := by
      simp [idem, comp_add, ModuleObj.comp_smul, hv₀, hv₁]
    rw [h, h_coord]
    simp [ξ]

/-- **The closed subgroup with its Segre embedding.** In the situation of
`New.exists_closedSubgroup_of_pair`, let `N` embed `A` in projective space and let the points
`E z` have homogeneous coordinates `θ k z`, analytic in `z`. Then the product of the pull-backs of
`N` along the two projections embeds `K` in projective space, its class satisfies the
parallelogram law if the class of `N` does, the point of `K` at `z` has the
homogeneous coordinates `θ (μ 0) (c 0 z) * θ (μ 1) (c 1 z)`, and the homomorphism from `V` to the
complex points of `K` is holomorphic. -/
theorem exists_closedSubgroup_projective {ι : Type} [Finite ι] {N : LineBundle A.left ι}
    (hN : N.IsProjEmbedding A.hom) (hN_par : N.picClass.ParallelogramLaw)
    (E : V →+ ComplexPoint A) (hE : Function.Surjective E)
    (F : O →+* V →L[ℂ] V) (hF : ∀ (d : O) (z : V), E (F d z) = d • E z)
    (c : Fin 2 → O) (r : Fin 2 → Fin 2 → O) (β : Fin 2 → V →ₗ[ℂ] V)
    (hr : ∀ (i j : Fin 2) (z : V), F (r i j) z = F (c i) (β j z))
    (hrc : ∀ i : Fin 2, r i 0 * c 0 + r i 1 * c 1 = c i)
    (θ : ι → V → ℂ) (hθ : ∀ (k : ι) (z : V), AnalyticAt ℂ (θ k) z)
    (hE_coords : ∀ z : V, N.IsHomogeneousCoords (E z).left fun k : ι ↦ θ k z) :
    ∃ (K : Over ℂS) (_ : IsAbelianScheme K) (_ : ModuleObj O K) (i : K ⟶ A ⊗ A)
      (e : V →+ ComplexPoint K) (M : LineBundle K.left (Fin 2 → ι)), IsClosedImmersion i.left ∧
      (∀ z : V, e z ≫ i = lift (E (F (c 0) z)) (E (F (c 1) z))) ∧
      Function.Surjective e ∧ (∀ (d : O) (z : V), e (F d z) = d • e z) ∧
      M.IsProjEmbedding K.hom ∧ M.picClass.ParallelogramLaw ∧
      (∀ z : V, M.IsHomogeneousCoords (e z).left
        fun μ : Fin 2 → ι ↦ ∏ l : Fin 2, θ (μ l) (F (c l) z)) ∧
      ∀ z : V, HolomorphicAt (atGeneric e) z := by
  classical
  obtain ⟨K, hK, hO, i, e, hi, he, he_surj, he_smul, h_fst, h_snd⟩ :=
    exists_closedSubgroup_of_pair E hE F hF c r β hr hrc
  have h_cancel {T : Over ℂS} {a b : T ⟶ K} (h : a ≫ i = b ≫ i) : a = b := by
    ext1
    exact (cancel_mono i.left).1 (by rw [← Over.comp_left, ← Over.comp_left, h])
  -- the two projections of `K` and the Segre embedding
  let π (l : Fin 2) : K ⟶ A := i ≫ ![fst A A, snd A A] l
  have hπ (l : Fin 2) (z : V) : e z ≫ π l = E (F (c l) z) := by
    fin_cases l <;> simp [π, reassoc_of% he z]
  have hM : (LineBundle.pi fun l : Fin 2 ↦ N.pull (π l).left).IsProjEmbedding K.hom :=
    isProjEmbedding_pi (W := K) (Z := fun _ ↦ A) π (N := fun _ ↦ N) (fun _ ↦ hN) fun {T x y} h ↦
      h_cancel (CartesianMonoidalCategory.hom_ext _ _
        (by simpa [π] using h 0) (by simpa [π] using h 1))
  have h_coords (z : V) : (LineBundle.pi fun l : Fin 2 ↦ N.pull (π l).left).IsHomogeneousCoords
      (e z).left fun μ : Fin 2 → ι ↦ ∏ l : Fin 2, θ (μ l) (F (c l) z) :=
    IsHomogeneousCoords.pi (M := fun l : Fin 2 ↦ N.pull (π l).left) (θ := θ)
      (w := fun l ↦ F (c l) z) fun l ↦ by
        rw [IsHomogeneousCoords.pull_iff, ← Over.comp_left, hπ]
        exact hE_coords _
  have hπ_add (l : Fin 2) : IsAdditive (π l) := by fin_cases l <;> assumption
  have hM_par : (LineBundle.pi fun l : Fin 2 ↦ N.pull (π l).left).picClass.ParallelogramLaw := by
    rw [LineBundle.picClass_pi]
    exact Pic.ParallelogramLaw.sum _ _ fun l _ ↦
      have := hπ_add l
      hN_par.pull (π l)
  refine ⟨K, hK, hO, i, e, _, hi, he, he_surj, he_smul, hM, hM_par, h_coords, fun z ↦ ?_⟩
  refine HasGermAt.of_isHomogeneousCoords (b := 𝟙 ℂS) hM (fun μ ↦ ?_) (.of_forall h_coords)
    fun w ↦ Over.w _
  exact Finset.analyticAt_fun_prod _ fun l _ ↦
    (hθ (μ l) _).comp ((F (c l)).analyticAt z)

end New
