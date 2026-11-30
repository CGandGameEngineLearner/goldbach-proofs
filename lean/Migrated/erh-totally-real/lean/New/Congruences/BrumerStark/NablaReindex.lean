import New.Congruences.BrumerStark.NablaChangeOfPlaces
import New.Congruences.FirstOrder.RitterWeissAssembly

/-!
# Isomorphic local complexes give the same `∇`; reindexing the roster of an assembled square

* `nablaMap_injective_of_surjective`, `nablaMap_surjective_of_surjective`,
  `nablaEquivOfBijective`: a map of Tate squares with the same global complex (`LocalMap`) whose
  degree-zero map is onto and whose degree-one map is bijective induces an isomorphism on `∇`.
* `reindexLocalMap`, `nablaReindexEquiv`: for an equivalence `e : J ≃ J'` of index sets, the
  assembled square of the family `j ↦ (l (e j) : L (e j) → B (e j))` over `J` and the assembled
  square of `l` over `J'` have the same `∇`.

Use: when a place is added to the marked set of the arithmetic Ritter–Weiss square, the old
roster of orbits is in bijection with the complement of the new orbit in the new roster, with
the same local data at corresponding indices; this identifies the cone of the old roster with
the cone of the new roster restricted to that complement.
-/

noncomputable section

namespace New.OddPart.RitterWeiss

open LinearMap

section General

variable {R L₀ L₁ L₀' L₁' G₀ G₁ : Type*} [Ring R]
  [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup L₀'] [Module R L₀'] [AddCommGroup L₁'] [Module R L₁']
  [AddCommGroup G₀] [Module R G₀] [AddCommGroup G₁] [Module R G₁]
  {P : TateSquare R L₀ L₁ G₀ G₁} {P' : TateSquare R L₀' L₁' G₀ G₁} (f : LocalMap P P')

/-- The map on `∇` is injective when the degree-zero map is onto and the degree-one map is
injective. -/
theorem nablaMap_injective_of_surjective (h₀ : Function.Surjective f.i₀)
    (h₁ : Function.Injective f.i₁) : Function.Injective (nablaMap f) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro t ht
  obtain ⟨c, rfl⟩ := (range (boundary P)).mkQ_surjective t
  have h2 : f.cyclesMap c ∈ range (boundary P') := (Submodule.Quotient.mk_eq_zero _).1 ht
  obtain ⟨x', hx'⟩ := h2
  obtain ⟨x, rfl⟩ := h₀ x'
  have hloc : P'.loc (f.i₀ x) = f.i₁ c.val.1 := congrArg (fun z : cycles P' => z.val.1) hx'
  have hv : P'.v (f.i₀ x) = c.val.2 := congrArg (fun z : cycles P' => z.val.2) hx'
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨x, Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact h₁ ((f.loc_comm x).symm.trans hloc)
  · exact (f.v_comm x).symm.trans hv

/-- The map on `∇` is onto when the degree-one map is onto. -/
theorem nablaMap_surjective_of_surjective (h₁ : Function.Surjective f.i₁) :
    Function.Surjective (nablaMap f) := by
  intro t
  obtain ⟨c', rfl⟩ := (range (boundary P')).mkQ_surjective t
  obtain ⟨y, hy⟩ := h₁ c'.val.1
  have hc : (y, c'.val.2) ∈ cycles P := by
    rw [mem_cycles]
    change P.b y = P.glob c'.val.2
    rw [← f.b_comm, hy, ← f.glob_eq]
    exact (mem_cycles P' _).1 c'.property
  refine ⟨(range (boundary P)).mkQ ⟨(y, c'.val.2), hc⟩, ?_⟩
  change (range (boundary P')).mkQ (f.cyclesMap ⟨(y, c'.val.2), hc⟩) = _
  exact congrArg _ (Subtype.ext (Prod.ext hy rfl))

/-- A map of Tate squares that is onto in degree zero and bijective in degree one induces an
isomorphism on `∇`. -/
def nablaEquivOfBijective (h₀ : Function.Surjective f.i₀) (h₁ : Function.Bijective f.i₁) :
    Nabla P ≃ₗ[R] Nabla P' :=
  LinearEquiv.ofBijective (nablaMap f)
    ⟨nablaMap_injective_of_surjective f h₀ h₁.1, nablaMap_surjective_of_surjective f h₁.2⟩

@[simp]
theorem nablaEquivOfBijective_apply (h₀ : Function.Surjective f.i₀)
    (h₁ : Function.Bijective f.i₁) (t : Nabla P) :
    nablaEquivOfBijective f h₀ h₁ t = nablaMap f t := rfl

end General

section Reindex

variable {R : Type*} [Ring R] {J J' : Type*} [Fintype J] [Fintype J'] (e : J ≃ J')
  {L B : J' → Type*} [∀ j, AddCommGroup (L j)] [∀ j, Module R (L j)]
  [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
  {V E U : Type*} [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]
  [AddCommGroup U] [Module R U] (d : V →ₗ[R] E)
  (l : ∀ j, L j →ₗ[R] B j) (a : ∀ j, L j →ₗ[R] V) (b : ∀ j, B j →ₗ[R] E)
  (h : ∀ j x, b j (l j x) = d (a j x)) (u : U →ₗ[R] ker d)

omit [Fintype J] [Fintype J'] in
theorem piCongrLeft_apply_apply {A : J' → Type*} [∀ j, AddCommGroup (A j)]
    [∀ j, Module R (A j)] (x : ∀ j, A (e j)) (j : J) :
    LinearEquiv.piCongrLeft R A e x (e j) = x j :=
  Equiv.piCongrLeft_apply_apply A e x j

theorem sumLocal_piCongrLeft {A : J' → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Module R (A j)]
    {W : Type*} [AddCommGroup W] [Module R W] (v : ∀ j, A j →ₗ[R] W) (x : ∀ j, A (e j)) :
    sumLocal v (LinearEquiv.piCongrLeft R A e x) = sumLocal (fun j : J ↦ v (e j)) x := by
  rw [sumLocal_apply, sumLocal_apply]
  exact (Fintype.sum_equiv e _ _ fun j ↦ by rw [piCongrLeft_apply_apply]).symm

/-- The assembled square of the family reindexed along `e`. -/
abbrev reindexSquare : TateSquare R (U × ∀ j : J, L (e j)) (∀ j : J, B (e j)) V E :=
  assemble (L := fun j : J ↦ L (e j)) (B := fun j : J ↦ B (e j)) d (fun j ↦ l (e j))
    (fun j ↦ a (e j)) (fun j ↦ b (e j)) (fun j ↦ h (e j)) u

/-- The map of Tate squares from the reindexed square to the original one. -/
def reindexLocalMap : LocalMap (reindexSquare e d l a b h u) (assemble d l a b h u) where
  i₀ := LinearMap.id.prodMap (LinearEquiv.piCongrLeft R L e).toLinearMap
  i₁ := (LinearEquiv.piCongrLeft R B e).toLinearMap
  glob_eq _ := rfl
  loc_comm x := by
    funext j'
    obtain ⟨j, rfl⟩ := e.surjective j'
    change l (e j) (LinearEquiv.piCongrLeft R L e x.2 (e j)) =
      LinearEquiv.piCongrLeft R B e (fun i : J ↦ l (e i) (x.2 i)) (e j)
    rw [piCongrLeft_apply_apply, piCongrLeft_apply_apply]
  v_comm x := by
    change ((u x.1 : ker d) : V) + sumLocal a (LinearEquiv.piCongrLeft R L e x.2) =
      ((u x.1 : ker d) : V) + sumLocal (fun j : J ↦ a (e j)) x.2
    rw [sumLocal_piCongrLeft]
  b_comm y := sumLocal_piCongrLeft e b y

/-- **Reindexing the roster does not change `∇`.** -/
def nablaReindexEquiv :
    Nabla (reindexSquare e d l a b h u) ≃ₗ[R] Nabla (assemble d l a b h u) :=
  nablaEquivOfBijective (reindexLocalMap e d l a b h u)
    (fun x ↦ ⟨(x.1, (LinearEquiv.piCongrLeft R L e).symm x.2),
      Prod.ext rfl ((LinearEquiv.piCongrLeft R L e).apply_symm_apply x.2)⟩)
    (LinearEquiv.piCongrLeft R B e).bijective

end Reindex

end New.OddPart.RitterWeiss
