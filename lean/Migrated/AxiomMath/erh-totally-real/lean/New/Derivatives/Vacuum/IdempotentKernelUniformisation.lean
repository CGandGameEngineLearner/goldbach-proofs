import New.Derivatives.Vacuum.AbelianPower
import New.Derivatives.Vacuum.ClosedSubgroupUniformisation
import Lib.Shimura.Uniformisation.HolomorphicPair

/-!
# The uniformisation of the kernel of an idempotent matrix on a power of an abelian variety

Let `A` be an abelian scheme over `ℂ` with an action of a ring `O`, a projective embedding and a
surjective homomorphism `E : V → A(ℂ)` with discrete kernel `Λ`, equivariant for an action `F` of
`O` on the complex vector space `V`. Let `r : R → M_{m+1}(O)` be additive and multiplicative, so
that `r 1` is an idempotent matrix, and let `B` be the kernel of the idempotent `matEnd (r 1)` of
the power `A^(m+1)` (`New.exists_idempotentKernel_action`): the tensor product of `A` with the
projective `O`-module that is the image of `r 1`, with its action of `R`.

If a complex vector space `V'` is identified with the image of `r 1` acting on `V^(m+1)` — by
linear maps `T j : V' → V` and a map `S' : V^(m+1) → V'` with `S' ∘ T = id` and
`T ∘ S' = r 1` — then `B` is uniformised by `V'`: the exponential map is `z ↦ (E (T j z))_j`, the
period lattice is the set of `z` with all `T j z` in `Λ`, the Segre embedding by the components
embeds `B` in projective space, and the dimension of `B` is the dimension of `V'`.

Unlike `New.exists_closedSubgroup_uniformisation`, the scheme `B` here is defined by equations (an
equalizer), not as a closure of points, so the same construction applies to a model of `A` over
any locally noetherian base and commutes with base change.

## Main statements

* `New.exists_idempotentKernel_uniformisation_of_holomorphic`: for a holomorphic `E`; the
  embedding of `B` is the Segre system of the components.
* `New.exists_idempotentKernel_uniformisation`: for `E` with analytic homogeneous coordinates,
  with the homogeneous coordinates of the points of `B`.
-/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
  LineBundle PointFn AddObj Variety Scheme Category Over IsLocalRing

local notation "ℂS" => Spec (CommRingCat.of ℂ)

variable {O : Type} [Ring O] {R : Type} [Ring R] {V V' : Type} [FinComplexSpace V]
  [FinComplexSpace V'] {A : Over ℂS} [IsAbelianScheme A] [ModuleObj O A]

/-- A holomorphic family of complex points, followed by a morphism of schemes, is holomorphic. -/
lemma HolomorphicAt.comp_hom {P : Type} [FinComplexSpace P] {X Y : Scheme}
    {φ : P → (ℂS ⟶ X)} {w₀ : P} (hφ : HolomorphicAt φ w₀) (p : X ⟶ Y) :
    HolomorphicAt (fun w ↦ φ w ≫ p) w₀ :=
  fun _ _ hf hU ↦ hφ (hf.pull p) (landsIn_preimage.2 hU)

/-- A tuple of holomorphic families of complex points is a holomorphic family of points of the
power. -/
lemma holomorphicAt_powTuple {P : Type} [FinComplexSpace P] {X : Over ℂS} {w₀ : P} :
    ∀ (m : ℕ) (f : Fin (m + 1) → P → ComplexPoint X),
      (∀ j, HolomorphicAt (fun w ↦ (f j w).left) w₀) →
      HolomorphicAt (fun w ↦ (powTuple m fun j ↦ f j w).left) w₀
  | 0, _, h => h 0
  | m + 1, f, h =>
    HolomorphicAt.pair (φ := fun w ↦ f 0 w) (ψ := fun w ↦ powTuple m fun j ↦ f j.succ w) (h 0)
      (holomorphicAt_powTuple m (fun j ↦ f j.succ) fun j ↦ h j.succ)

/-- **The uniformisation of the kernel of an idempotent matrix, for a holomorphic exponential.**
Let `E : V → A(ℂ)` be a surjective homomorphism with discrete kernel `Λ`, holomorphic at every
point and equivariant for the actions of `O` (`F` on `V`), and let `N` embed `A` in projective
space. Let `r : R → M_{m+1}(O)` be additive and multiplicative. Let `T j : V' → V` be linear maps
and `S' : V^(m+1) → V'` a map with `S' (T z) = z` and `T i (S' v) = ∑ j, r 1 i j · v j`, and let
`F' c` be maps of `V'` with `T i (F' c z) = ∑ j, r c i j · T j z`. Then the kernel `B` of the
idempotent `matEnd (r 1)` of `A^(m+1)` is an abelian scheme with an action of `R`, of relative
dimension `dim V'`, embedded in projective space by the Segre system of its components, with a
uniformisation `u` by `V'`: `u.expMap z` is the point `(E (T j z))_j`, it intertwines `F' c` with
the action of `c`, and its lattice is the set of `z` with all `T j z` in `Λ`. -/
theorem exists_idempotentKernel_uniformisation_of_holomorphic {κ : Type} [Finite κ]
    {N : LineBundle A.left κ} (hN : N.IsProjEmbedding A.hom)
    (hN_par : N.picClass.ParallelogramLaw)
    (E : V →+ ComplexPoint A) (hE : Function.Surjective E)
    (hE_hol : ∀ z : V, HolomorphicAt (atGeneric E) z)
    (F : O →+* V →L[ℂ] V) (hF : ∀ (d : O) (z : V), E (F d z) = d • E z)
    (Λ : Submodule ℤ V) [DiscreteTopology Λ] (hΛ : ∀ z : V, E z = 0 ↔ z ∈ Λ)
    {m : ℕ} (r : R → Matrix (Fin (m + 1)) (Fin (m + 1)) O)
    (hr_add : ∀ c c', r (c + c') = r c + r c') (hr_mul : ∀ c c', r (c * c') = r c * r c')
    (T : Fin (m + 1) → V' →L[ℂ] V) (S' : (Fin (m + 1) → V) → V')
    (hST : ∀ z : V', S' (fun j ↦ T j z) = z)
    (hTS : ∀ (v : Fin (m + 1) → V) (i : Fin (m + 1)), T i (S' v) = ∑ j, F (r 1 i j) (v j))
    (F' : R → V' → V')
    (hF' : ∀ (c : R) (z : V') (i : Fin (m + 1)), T i (F' c z) = ∑ j, F (r c i j) (T j z)) :
    ∃ (B : Over ℂS) (_ : IsAbelianScheme B) (_ : ModuleObj R B) (i : B ⟶ powObj A m)
      (ρ : powObj A m ⟶ B) (u : Uniformisation B V'),
      IsClosedImmersion i.left ∧ IsAdditive i ∧ IsAdditive ρ ∧ ρ ≫ i = matEnd (r 1) ∧
      i ≫ ρ = 𝟙 B ∧
      (∀ {T' : Over ℂS} (c : R) (x : T' ⟶ B), (c • x) ≫ i = x ≫ i ≫ matEnd (r c)) ∧
      (LineBundle.pi fun l : Fin (m + 1) ↦ N.pull (i ≫ powProj m l).left).IsProjEmbedding B.hom ∧
      (LineBundle.pi fun l : Fin (m + 1) ↦
        N.pull (i ≫ powProj m l).left).picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Module.finrank ℂ V') B.hom ∧
      (∀ z : V', u.expMap z ≫ i = powTuple m fun j ↦ E (T j z)) ∧
      (∀ (c : R) (z : V'), u.expMap (F' c z) = c • u.expMap z) ∧
      ∀ z : V', z ∈ u.lattice ↔ ∀ j, T j z ∈ Λ := by
  classical
  have h_noeth : IsLocallyNoetherian ℂS := inferInstance
  obtain ⟨B, hB, hR, i, ρ, hi, hi_add, hρ_add, hρi, hiρ, h_act⟩ :=
    exists_idempotentKernel_action (X := powObj A m) (fun c : R ↦ matEnd (r c))
      (fun c c' ↦ by rw [hr_add, matEnd_add]) (fun c c' ↦ by rw [hr_mul, matEnd_mul])
  have h_cancel {T' : Over ℂS} {a b : T' ⟶ B} (h : a ≫ i = b ≫ i) : a = b := by
    have h' := congrArg (· ≫ ρ) h
    simpa [hiρ] using h'
  have hiε : i ≫ matEnd (r 1) = i := by rw [← hρi, ← Category.assoc, hiρ, Category.id_comp]
  -- the tuples of points
  let ξ : V' → ComplexPoint (powObj A m) := fun z ↦ powTuple m fun j ↦ E (T j z)
  have hE_sum (a : Fin (m + 1) → O) (v : Fin (m + 1) → V) :
      ∑ j, a j • E (v j) = E (∑ j, F (a j) (v j)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (hF _ _).symm
  have hξ_mat (c : R) (z : V') : ξ z ≫ matEnd (r c) = ξ (F' c z) := by
    change powTuple m (fun j ↦ E (T j z)) ≫ matEnd (r c) = powTuple m fun j ↦ E (T j (F' c z))
    rw [powTuple_comp_matEnd]
    congr 1
    funext k
    rw [hE_sum, hF']
  have hF'_one (z : V') : F' 1 z = z := by
    have h : (fun j ↦ T j (F' 1 z)) = fun j ↦ T j (S' fun j ↦ T j z) := by
      funext k
      rw [hF', hTS]
    rw [← hST (F' 1 z), h, hST, hST]
  have hξ_add (y z : V') : ξ (y + z) = ξ y + ξ z := by
    change powTuple m (fun j ↦ E (T j (y + z))) = _
    rw [← powTuple_add]
    congr 1
    funext k
    simp
  let e : V' →+ ComplexPoint B := AddMonoidHom.mk' (fun z ↦ ξ z ≫ ρ) fun y z ↦ by
    rw [hξ_add, add_comp]
  have he (z : V') : e z ≫ i = ξ z := by
    change (ξ z ≫ ρ) ≫ i = ξ z
    rw [Category.assoc, hρi, hξ_mat, hF'_one]
  have he_smul (c : R) (z : V') : e (F' c z) = c • e z :=
    h_cancel (by rw [he, h_act, ← Category.assoc, he, hξ_mat])
  have he_surj : Function.Surjective e := fun p ↦ by
    choose v hv using fun j ↦ hE (p ≫ i ≫ powProj m j)
    refine ⟨S' v, h_cancel ?_⟩
    have h1 : p ≫ i = powTuple m fun j ↦ E (v j) := by
      rw [← powTuple_comp_proj (p ≫ i)]
      congr 1
      funext j
      rw [hv, Category.assoc]
    rw [he, ← hiε, ← Category.assoc, h1, powTuple_comp_matEnd]
    change powTuple m (fun j ↦ E (T j (S' v))) = _
    congr 1
    funext k
    rw [hE_sum, hTS]
  -- the components of `B` and the Segre embedding
  let π (l : Fin (m + 1)) : B ⟶ A := i ≫ powProj m l
  have hπ (l : Fin (m + 1)) (z : V') : e z ≫ π l = E (T l z) := by
    change e z ≫ i ≫ powProj m l = _
    rw [← Category.assoc, he]
    exact powTuple_proj m _ l
  have hM : (LineBundle.pi fun l : Fin (m + 1) ↦ N.pull (π l).left).IsProjEmbedding B.hom :=
    isProjEmbedding_pi (W := B) (Z := fun _ ↦ A) π (N := fun _ ↦ N) (fun _ ↦ hN) fun {T' x y} h ↦
      h_cancel (pow_hom_ext m fun j ↦ by simpa [π] using h j)
  have hπ_add (l : Fin (m + 1)) : IsAdditive (π l) := inferInstanceAs (IsAdditive (i ≫ powProj m l))
  have hM_par :
      (LineBundle.pi fun l : Fin (m + 1) ↦ N.pull (π l).left).picClass.ParallelogramLaw := by
    rw [LineBundle.picClass_pi]
    exact Pic.ParallelogramLaw.sum _ _ fun l _ ↦
      have := hπ_add l
      hN_par.pull (π l)
  have he_hol (z : V') : HolomorphicAt (atGeneric e) z := by
    have h_tuple : HolomorphicAt (fun w ↦ (powTuple m fun j ↦ E (T j w)).left) z :=
      holomorphicAt_powTuple m (fun j w ↦ E (T j w)) fun j ↦
        HolomorphicAt.comp (φ := atGeneric E) (g := fun w ↦ T j w) (hE_hol (T j z))
          ((T j).analyticAt z)
    exact h_tuple.comp_hom ρ.left
  -- the kernel of `e`
  let L : Submodule ℤ V' := ⨅ j, Λ.comap ((T j).toLinearMap.restrictScalars ℤ)
  have hL_mem (z : V') : z ∈ L ↔ ∀ j, T j z ∈ Λ := by simp [L]
  have hT_inj {y z : V'} (h : ∀ j, T j y = T j z) : y = z := by
    rw [← hST y, ← hST z]
    exact congrArg S' (funext h)
  have hL_discrete : DiscreteTopology L := by
    let φ : L → (Fin (m + 1) → Λ) := fun z j ↦ ⟨T j z, (hL_mem z).1 z.2 j⟩
    have hφ : Continuous φ := by fun_prop
    exact DiscreteTopology.of_continuous_injective hφ fun a b h ↦
      Subtype.ext (hT_inj fun j ↦ congrArg Subtype.val (congrFun h j))
  have hk (z : V') : e z = 0 ↔ z ∈ L := by
    rw [hL_mem]
    have h0 : (0 : ComplexPoint B) ≫ i = 0 := AddMonObj.zero_comp _
    constructor
    · intro h j
      rw [← hΛ, ← hπ, h]
      change (0 : ComplexPoint B) ≫ i ≫ powProj m j = 0
      rw [← Category.assoc, h0, AddMonObj.zero_comp]
    · intro h
      refine h_cancel ?_
      rw [he, h0]
      change powTuple m (fun j ↦ E (T j z)) = 0
      rw [← powTuple_zero']
      congr 1
      funext j
      exact (hΛ _).2 (h j)
  -- the dimension of `B`
  have h_dense : IsDenseFamily fun z : V' ↦ (e z).left :=
    (isSeparatingFamily_atGeneric_of_surjective (O := ℂ) he_surj).2
  have h_dim : SmoothOfRelativeDimension (Module.finrank ℂ V') B.hom := by
    refine smoothOfRelativeDimension_of_fibres (η := fun _ : V' ↦ 𝟙 ℂS) (y := fun z ↦ e z) h_dense
      fun _ n hn ↦ ?_
    have h_eq : B.hom = inv (pullback.fst B.hom (𝟙 ℂS)) ≫ pullback.snd B.hom (𝟙 ℂS) := by
      rw [IsIso.eq_inv_comp, pullback.condition, Category.comp_id]
    have hn' : SmoothOfRelativeDimension n B.hom :=
      (smoothOfRelativeDimension_isStableUnderBaseChange n).1
        (IsPullback.of_horiz_isIso (fst := inv (pullback.fst B.hom (𝟙 ℂS))) (g := 𝟙 ℂS)
          ⟨(Category.comp_id B.hom).symm ▸ h_eq.symm⟩) hn
    obtain ⟨u⟩ := hM.nonempty_uniformisation hn'
    obtain ⟨T₀, -⟩ := u.exists_linearEquiv_of_exponential e (he_hol 0) he_surj L hk
    simpa using T₀.toLinearEquiv.finrank_eq.symm
  obtain ⟨u₀⟩ := hM.nonempty_uniformisation h_dim
  obtain ⟨u, hu_e, hu_L⟩ := u₀.exists_with_exponential e (he_hol 0) he_surj L hk
  exact ⟨B, hB, hR, i, ρ, u, hi, hi_add, hρ_add, hρi, hiρ, fun c x ↦ h_act c x, hM, hM_par,
    h_dim, by simpa [hu_e] using he, by simpa [hu_e] using he_smul,
    fun z ↦ by rw [hu_L]; exact hL_mem z⟩

/-- **The uniformisation of the kernel of an idempotent matrix.** Let `E : V → A(ℂ)` be a
surjective homomorphism with discrete kernel `Λ`, equivariant for the actions of `O` (`F` on `V`),
and let `N` embed `A` in projective space, the point `E z` having the homogeneous coordinates
`θ k z`, analytic in `z`. Let `r : R → M_{m+1}(O)` be additive and multiplicative. Let
`T j : V' → V` be linear maps and `S' : V^(m+1) → V'` a map with `S' (T z) = z` and
`T i (S' v) = ∑ j, r 1 i j · v j`, and let `F' c` be maps of `V'` with
`T i (F' c z) = ∑ j, r c i j · T j z`. Then the kernel `B` of the idempotent `matEnd (r 1)` of
`A^(m+1)` is an abelian scheme with an action of `R`, of relative dimension `dim V'`, embedded in
projective space by the Segre system `M` of its components, with a uniformisation `u` by `V'`:
`u.expMap z` is the point `(E (T j z))_j`, it intertwines `F' c` with the action of `c`, its
lattice is the set of `z` with all `T j z` in `Λ`, and its points have the homogeneous coordinates
`∏ l, θ (μ l) (T l z)`. -/
theorem exists_idempotentKernel_uniformisation {κ : Type} [Finite κ] {N : LineBundle A.left κ}
    (hN : N.IsProjEmbedding A.hom) (hN_par : N.picClass.ParallelogramLaw)
    (E : V →+ ComplexPoint A) (hE : Function.Surjective E)
    (F : O →+* V →L[ℂ] V) (hF : ∀ (d : O) (z : V), E (F d z) = d • E z)
    (θ : κ → V → ℂ) (hθ : ∀ (k : κ) (z : V), AnalyticAt ℂ (θ k) z)
    (hE_coords : ∀ z : V, N.IsHomogeneousCoords (E z).left fun k : κ ↦ θ k z)
    (Λ : Submodule ℤ V) [DiscreteTopology Λ] (hΛ : ∀ z : V, E z = 0 ↔ z ∈ Λ)
    {m : ℕ} (r : R → Matrix (Fin (m + 1)) (Fin (m + 1)) O)
    (hr_add : ∀ c c', r (c + c') = r c + r c') (hr_mul : ∀ c c', r (c * c') = r c * r c')
    (T : Fin (m + 1) → V' →L[ℂ] V) (S' : (Fin (m + 1) → V) → V')
    (hST : ∀ z : V', S' (fun j ↦ T j z) = z)
    (hTS : ∀ (v : Fin (m + 1) → V) (i : Fin (m + 1)), T i (S' v) = ∑ j, F (r 1 i j) (v j))
    (F' : R → V' → V')
    (hF' : ∀ (c : R) (z : V') (i : Fin (m + 1)), T i (F' c z) = ∑ j, F (r c i j) (T j z)) :
    ∃ (B : Over ℂS) (_ : IsAbelianScheme B) (_ : ModuleObj R B) (i : B ⟶ powObj A m)
      (ρ : powObj A m ⟶ B) (M : LineBundle B.left (Fin (m + 1) → κ)) (u : Uniformisation B V'),
      IsClosedImmersion i.left ∧ IsAdditive i ∧ IsAdditive ρ ∧ ρ ≫ i = matEnd (r 1) ∧
      i ≫ ρ = 𝟙 B ∧
      (∀ {T' : Over ℂS} (c : R) (x : T' ⟶ B), (c • x) ≫ i = x ≫ i ≫ matEnd (r c)) ∧
      M.IsProjEmbedding B.hom ∧ M.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Module.finrank ℂ V') B.hom ∧
      (∀ z : V', u.expMap z ≫ i = powTuple m fun j ↦ E (T j z)) ∧
      (∀ (c : R) (z : V'), u.expMap (F' c z) = c • u.expMap z) ∧
      (∀ z : V', z ∈ u.lattice ↔ ∀ j, T j z ∈ Λ) ∧
      ∀ z : V', M.IsHomogeneousCoords (u.expMap z).left
        fun μ : Fin (m + 1) → κ ↦ ∏ l, θ (μ l) (T l z) := by
  have hE_hol (z : V) : HolomorphicAt (atGeneric E) z :=
    HasGermAt.of_isHomogeneousCoords (b := 𝟙 ℂS) hN (fun k ↦ hθ k z) (.of_forall hE_coords)
      fun w ↦ Over.w _
  obtain ⟨B, hB, hR, i, ρ, u, hi, hi_add, hρ_add, hρi, hiρ, h_act, hM, hM_par, h_dim, hu, hu_smul,
      hu_L⟩ :=
    exists_idempotentKernel_uniformisation_of_holomorphic hN hN_par E hE hE_hol F hF Λ hΛ r hr_add
      hr_mul T S' hST hTS F' hF'
  refine ⟨B, hB, hR, i, ρ, _, u, hi, hi_add, hρ_add, hρi, hiρ, fun c x ↦ h_act c x, hM, hM_par,
    h_dim, hu, hu_smul, hu_L, fun z ↦ ?_⟩
  refine IsHomogeneousCoords.pi (M := fun l : Fin (m + 1) ↦ N.pull (i ≫ powProj m l).left)
    (θ := θ) (w := fun l ↦ T l z) fun l ↦ ?_
  rw [IsHomogeneousCoords.pull_iff, ← Over.comp_left, ← Category.assoc, hu]
  have h : (powTuple m fun j ↦ E (T j z)) ≫ powProj m l = E (T l z) := powTuple_proj m _ l
  rw [h]
  exact hE_coords _

end New
