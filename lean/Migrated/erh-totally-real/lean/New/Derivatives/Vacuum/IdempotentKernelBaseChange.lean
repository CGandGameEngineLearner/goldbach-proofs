import New.Derivatives.Vacuum.AbelianPower
import Lib.Shimura.AbelianScheme.Pairings

/-!
# The kernel of an idempotent matrix commutes with base change

Let `A₀` be an abelian scheme over a locally noetherian scheme `S` with an action of a ring `O`,
and `r : R → M_{m+1}(O)` an additive and multiplicative map, so that `r 1` is an idempotent matrix.
The kernel `B` of the idempotent `matEnd (r 1)` of the power `A₀^(m+1)` is an abelian scheme over
`S` with an action of `R` (`New.exists_idempotentKernel_action`): the tensor product of `A₀` with
the projective module that is the image of `r 1`.

This file compares `B` with the same construction after a base change `b : S' → S`. If `X` over
`S'` is identified, compatibly with `O`, with the base change of `A₀`, then any kernel `K` of
`matEnd (r 1)` on `X^(m+1)` — with inclusion `i`, retraction `ρ` and `R` acting through
`matEnd (r c)` — is isomorphic to the base change of `B`, compatibly with `R` and with the
components of the inclusions. So a model of `X` over `S` yields a model of `K` over `S`.

## Main statement

* `New.exists_idempotentKernel_baseChange`.
-/

noncomputable section

namespace New

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

variable {S S' : Scheme} (b : S' ⟶ S)

section Transpose

variable {Y Y' : Over S} {T T' : Over S'}

/-- The transpose of a point of a base change: a morphism `T ⟶ Y_{S'}` over `S'` as a morphism
`T ⟶ Y` over `S`. -/
def pbFlat (x : T ⟶ (Over.pullback b).obj Y) : (Over.map b).obj T ⟶ Y :=
  (Over.map b).map x ≫ (Over.mapPullbackAdj b).counit.app Y

lemma pbFlat_injective : Function.Injective (pbFlat b (Y := Y) (T := T)) := fun x y h ↦
  ((Over.mapPullbackAdj b).homEquiv T Y).symm.injective (by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    exact h)

lemma pbFlat_comp_map (x : T ⟶ (Over.pullback b).obj Y) (h : Y ⟶ Y') :
    pbFlat b (x ≫ (Over.pullback b).map h) = pbFlat b x ≫ h := by
  unfold pbFlat
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg ((Over.map b).map x ≫ ·) ((Over.mapPullbackAdj b).counit.naturality h)

variable [AddObj Y] {O : Type} [Ring O] [ModuleObj O Y]

lemma pbFlat_add (x y : T ⟶ (Over.pullback b).obj Y) :
    pbFlat b (x + y) = pbFlat b x + pbFlat b y :=
  ((Variety.isGroupBaseChange_counit (O := ℤ) (A := Y) b).pointEquiv (T := T)).map_add x y

lemma pbFlat_smul (c : O) (x : T ⟶ (Over.pullback b).obj Y) :
    pbFlat b (c • x) = c • pbFlat b x :=
  ((Variety.isGroupBaseChange_counit (O := O) (A := Y) b).pointEquiv (T := T)).map_smul c x

lemma pbFlat_sum {ι : Type*} (s : Finset ι) (c : ι → O) (x : ι → (T ⟶ (Over.pullback b).obj Y)) :
    pbFlat b (∑ j ∈ s, c j • x j) = ∑ j ∈ s, c j • pbFlat b (x j) := by
  have h := map_sum ((Variety.isGroupBaseChange_counit (O := O) (A := Y) b).pointEquiv (T := T))
    (fun j ↦ c j • x j) s
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact pbFlat_smul b (c j) (x j)

/-- A morphism to a group object that is a combination `∑ c_k • f_k`, base-changed and applied to
a point, is the combination of the base changes. -/
lemma comp_pullback_map_sum {W : Over S} {ι : Type*} (s : Finset ι) (c : ι → O)
    (f : ι → (W ⟶ Y)) (u : T ⟶ (Over.pullback b).obj W) :
    u ≫ (Over.pullback b).map (∑ k ∈ s, c k • f k) =
      ∑ k ∈ s, c k • (u ≫ (Over.pullback b).map (f k)) := by
  refine pbFlat_injective b ?_
  rw [pbFlat_comp_map, pbFlat_sum]
  simp only [pbFlat_comp_map]
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonObj.comp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonObj.comp_add, ih, ModuleObj.comp_smul]

/-- The base change of a homomorphism is additive on points. -/
lemma add_comp_pullback_map [AddObj Y'] (f : Y' ⟶ Y) [IsAdditive f]
    (u v : T ⟶ (Over.pullback b).obj Y') :
    (u + v) ≫ (Over.pullback b).map f =
      u ≫ (Over.pullback b).map f + v ≫ (Over.pullback b).map f := by
  refine pbFlat_injective b ?_
  rw [pbFlat_add, pbFlat_comp_map, pbFlat_comp_map, pbFlat_comp_map, pbFlat_add,
    AddMonObj.add_comp]

end Transpose

section Sums

variable {X Y : Over S} [AddObj X] [AddObj Y]

/-- A finite sum of points followed by a homomorphism is the sum of the composites. -/
lemma finsetSum_comp {T : Over S} {ι : Type*} (s : Finset ι) (x : ι → (T ⟶ X)) (f : X ⟶ Y)
    [IsAdditive f] : (∑ j ∈ s, x j) ≫ f = ∑ j ∈ s, x j ≫ f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonObj.zero_comp]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonObj.add_comp, ih]

end Sums

variable [IsLocallyNoetherian S] {O R : Type} [Ring O] [Ring R]

/-- **The kernel of an idempotent matrix commutes with base change.** Let `A₀` be an abelian
scheme over a locally noetherian `S` with an action of `O`, `b : S' → S`, and `e₀` an `O`-linear
isomorphism of an abelian scheme `X` over `S'` with the base change of `A₀`. Let
`r : R → M_{m+1}(O)` be additive and multiplicative, and let `K` over `S'` be a kernel of the
idempotent `matEnd (r 1)` of `X^(m+1)`: `i : K ⟶ X^(m+1)` and `ρ` with `ρ ≫ i = matEnd (r 1)`,
`i ≫ ρ = 𝟙`, the ring `R` acting on `K` through `matEnd (r c)`. Then there are an abelian scheme
`B` over `S` with an action of `R`, a closed immersion `ι : B ⟶ A₀^(m+1)` and a retraction `π`,
both homomorphisms, with `π ≫ ι = matEnd (r 1)`, `ι ≫ π = 𝟙`, `R` acting through `matEnd (r c)`,
and an `R`-linear isomorphism `e` of `K` with the base change of `B` that matches the components
of the inclusions. -/
theorem exists_idempotentKernel_baseChange (A₀ : Over S) [IsAbelianScheme A₀] [ModuleObj O A₀]
    {X : Over S'} [IsAbelianScheme X] [ModuleObj O X] (e₀ : X ≅ (Over.pullback b).obj A₀)
    [IsLinear (R := O) e₀.hom] {m : ℕ} (r : R → Matrix (Fin (m + 1)) (Fin (m + 1)) O)
    (hr_add : ∀ c c', r (c + c') = r c + r c') (hr_mul : ∀ c c', r (c * c') = r c * r c')
    {K : Over S'} [IsAbelianScheme K] [ModuleObj R K] (i : K ⟶ powObj X m) [IsAdditive i]
    (ρ : powObj X m ⟶ K) (hρi : ρ ≫ i = matEnd (r 1)) (hiρ : i ≫ ρ = 𝟙 K)
    (h_act : ∀ {T : Over S'} (c : R) (x : T ⟶ K), (c • x) ≫ i = x ≫ i ≫ matEnd (r c)) :
    ∃ (B : Over S) (_ : IsAbelianScheme B) (_ : ModuleObj R B) (ι : B ⟶ powObj A₀ m)
      (π : powObj A₀ m ⟶ B) (e : K ≅ (Over.pullback b).obj B),
      IsClosedImmersion ι.left ∧ IsAdditive ι ∧ IsAdditive π ∧ π ≫ ι = matEnd (r 1) ∧
      ι ≫ π = 𝟙 B ∧
      (∀ {T : Over S} (c : R) (x : T ⟶ B), (c • x) ≫ ι = x ≫ ι ≫ matEnd (r c)) ∧
      IsLinear (R := R) e.hom ∧
      ∀ j : Fin (m + 1),
        e.hom ≫ (Over.pullback b).map (ι ≫ powProj m j) = i ≫ powProj m j ≫ e₀.hom := by
  classical
  obtain ⟨B, hB, hRB, ι, π, hι, hι_add, hπ_add, hπι, hιπ, h_actB⟩ :=
    exists_idempotentKernel_action (X := powObj A₀ m) (fun c : R ↦ matEnd (r c))
      (fun c c' ↦ by rw [hr_add, matEnd_add]) (fun c c' ↦ by rw [hr_mul, matEnd_mul])
  -- morphisms to the base change of a power are determined by their components
  have h_ext {T : Over S'} {x y : T ⟶ (Over.pullback b).obj (powObj A₀ m)}
      (h : ∀ j, x ≫ (Over.pullback b).map (powProj m j) = y ≫ (Over.pullback b).map (powProj m j)) : x = y := by
    refine pbFlat_injective b (pow_hom_ext m fun j ↦ ?_)
    rw [← pbFlat_comp_map, ← pbFlat_comp_map]
    exact congrArg (pbFlat b) (h j)
  -- the comparison of the powers
  let φhom : powObj X m ⟶ (Over.pullback b).obj (powObj A₀ m) :=
    (Over.mapPullbackAdj b).homEquiv _ _ (powTuple m fun j ↦ pbFlat b (powProj m j ≫ e₀.hom))
  have hφhom (j : Fin (m + 1)) : φhom ≫ (Over.pullback b).map (powProj m j) = powProj m j ≫ e₀.hom := by
    refine pbFlat_injective b ?_
    rw [pbFlat_comp_map]
    have h1 : ((Over.mapPullbackAdj b).homEquiv _ _).symm φhom = pbFlat b φhom :=
      Adjunction.homEquiv_counit (Over.mapPullbackAdj b) _ _ φhom
    have h : pbFlat b φhom = powTuple m fun j ↦ pbFlat b (powProj m j ≫ e₀.hom) :=
      h1.symm.trans (Equiv.symm_apply_apply _ _)
    rw [h, powTuple_proj]
  let φinv : (Over.pullback b).obj (powObj A₀ m) ⟶ powObj X m :=
    powTuple m fun j ↦ (Over.pullback b).map (powProj m j) ≫ e₀.inv
  let φ : powObj X m ≅ (Over.pullback b).obj (powObj A₀ m) :=
    { hom := φhom
      inv := φinv
      hom_inv_id := pow_hom_ext m fun j ↦ by
        rw [Category.assoc, powTuple_proj, ← Category.assoc, hφhom, Category.assoc,
          e₀.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := h_ext fun j ↦ by
        rw [Category.assoc, hφhom, ← Category.assoc, powTuple_proj, Category.assoc,
          e₀.inv_hom_id, Category.comp_id, Category.id_comp] }
  -- the comparison intertwines the matrices
  have hφ_mat (a : Matrix (Fin (m + 1)) (Fin (m + 1)) O) :
      matEnd a ≫ φ.hom = φ.hom ≫ (Over.pullback b).map (matEnd a) := by
    refine h_ext fun j ↦ ?_
    change (matEnd a ≫ φhom) ≫ (Over.pullback b).map (powProj m j) = (φhom ≫ (Over.pullback b).map (matEnd a)) ≫ _
    rw [Category.assoc, hφhom, ← Category.assoc, matEnd_proj, Category.assoc, ← (Over.pullback b).map_comp,
      matEnd_proj, comp_pullback_map_sum, finsetSum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [IsLinear.smul_comp, hφhom]
  -- the splitting of the base change
  have h₂ : (Over.pullback b).map π ≫ (Over.pullback b).map ι = (Over.pullback b).map (matEnd (r 1)) := by rw [← (Over.pullback b).map_comp, hπι]
  have h₂' : (Over.pullback b).map ι ≫ (Over.pullback b).map π = 𝟙 ((Over.pullback b).obj B) := by rw [← (Over.pullback b).map_comp, hιπ, (Over.pullback b).map_id]
  let e : K ≅ (Over.pullback b).obj B := splitIdempotentIso φ (hφ_mat (r 1)) hρi hiρ h₂ h₂'
  have he_comp : e.hom ≫ (Over.pullback b).map ι = i ≫ φ.hom :=
    splitIdempotentIso_hom_comp φ (hφ_mat (r 1)) hρi hiρ h₂ h₂'
  have he (j : Fin (m + 1)) :
      e.hom ≫ (Over.pullback b).map (ι ≫ powProj m j) = i ≫ powProj m j ≫ e₀.hom := by
    rw [(Over.pullback b).map_comp, ← Category.assoc, he_comp, Category.assoc]
    change i ≫ φhom ≫ (Over.pullback b).map (powProj m j) = _
    rw [hφhom]
  have h_extB {T : Over S'} {x y : T ⟶ (Over.pullback b).obj B}
      (h : ∀ j, x ≫ (Over.pullback b).map (ι ≫ powProj m j) = y ≫ (Over.pullback b).map (ι ≫ powProj m j)) : x = y := by
    have h1 : x ≫ (Over.pullback b).map ι = y ≫ (Over.pullback b).map ι := h_ext fun j ↦ by
      rw [Category.assoc, Category.assoc, ← (Over.pullback b).map_comp]
      exact h j
    have h2 := congrArg (· ≫ (Over.pullback b).map π) h1
    simpa [h₂'] using h2
  have hπj_add (j : Fin (m + 1)) : IsAdditive (ι ≫ powProj m j) := inferInstance
  -- the action of `R` on the components of the points of the base change of `B`
  have h_smulB {T : Over S'} (c : R) (u : T ⟶ (Over.pullback b).obj B) (j : Fin (m + 1)) :
      (c • u) ≫ (Over.pullback b).map (ι ≫ powProj m j) =
        ∑ k, r c j k • (u ≫ (Over.pullback b).map (ι ≫ powProj m k)) := by
    refine pbFlat_injective b ?_
    rw [pbFlat_comp_map, pbFlat_smul, ← Category.assoc, h_actB, pbFlat_sum]
    simp only [pbFlat_comp_map]
    rw [Category.assoc, Category.assoc, matEnd_proj, comp_finsetSum, comp_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ModuleObj.comp_smul, ModuleObj.comp_smul]
  have he_add : IsAdditive e.hom := by
    refine isAdditive_of_universal (h_extB fun j ↦ ?_)
    have := hπj_add j
    rw [Category.assoc, he, add_comp_pullback_map, Category.assoc, Category.assoc, he,
      AddMonObj.add_comp]
  refine ⟨B, hB, hRB, ι, π, e, hι, hι_add, hπ_add, hπι, hιπ, fun c x ↦ h_actB c x,
    { he_add with smul_id_comp := fun c ↦ h_extB fun j ↦ ?_ }, he⟩
  rw [Category.assoc, he, ← Category.assoc, h_act, Category.id_comp, Category.assoc,
    ← Category.assoc (matEnd (r c)), matEnd_proj, h_smulB, finsetSum_comp, comp_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [IsLinear.smul_comp, ModuleObj.comp_smul, he]

end New
