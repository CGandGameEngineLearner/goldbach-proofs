import New.Derivatives.Vacuum.IdempotentKernelBaseChange

/-!
# The kernel of an idempotent matrix is stably a power

Let `X` be an abelian scheme over `S` with an action of a ring `O`, `a` an idempotent matrix of
size `m + 1` over `O`, and `B` the kernel of `matEnd a` on `X^(m+1)` (with inclusion `ι` and
retraction `π`): the tensor product of `X` with the projective module `M` that is the image of
`a`. If `M^h` is free of rank `b` — in matrix form: there are rectangular matrices `U k`, `W k`
over `O`, `k < h`, with `∑ k, W k * U k = 1` and `U k * W l = δ_{kl} · a` — then `B^h ≅ X^b`, by a
homomorphism over `S`. No hypothesis on `S` is used, and no analysis: the isomorphism is
`∑ k, proj_k ≫ ι ≫ matHom (W k)` with inverse `(matHom (U k) ≫ π)_k`.

## Main definitions and statements

* `New.matHom c`: the homomorphism `X^(q+1) ⟶ X^(p+1)` of a rectangular matrix over `O`.
* `New.exists_stableMatrices`: the matrices `U k`, `W k` of a linear isomorphism `M^h ≃ O^b`, for a
  module `M` presented as the image of an idempotent matrix.
* `New.exists_powObj_kernel_iso`: `B^(h'+1) ≅ X^(b'+1)`.
-/

noncomputable section

namespace New

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

variable {S : Scheme} {X : Over S} [IsAbelianScheme X]

section Sums

variable {Y : Over S} [AddObj Y]

/-- A finite sum of homomorphisms is a homomorphism. -/
lemma isAdditive_finsetSum {ι : Type*} (s : Finset ι) (f : ι → (Y ⟶ X))
    (hf : ∀ k ∈ s, IsAdditive (f k)) : IsAdditive (∑ k ∈ s, f k) := by
  refine isAdditive_of_universal ?_
  rw [comp_finsetSum, comp_finsetSum, comp_finsetSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have := hf k hk
  exact AddMonObj.add_comp _ _ _

end Sums

section MatHom

variable {O : Type} [Ring O] [ModuleObj O X] {p q t : ℕ}

/-- The homomorphism `X^(q+1) ⟶ X^(p+1)` given by a rectangular matrix over a ring acting on
`X`: on points, `(x_j)` goes to `(∑ j, c i j • x_j)_i`. -/
def matHom (c : Matrix (Fin (p + 1)) (Fin (q + 1)) O) : powObj X q ⟶ powObj X p :=
  powTuple p fun i ↦ ∑ j, c i j • powProj q j

@[simp]
lemma matHom_proj (c : Matrix (Fin (p + 1)) (Fin (q + 1)) O) (i : Fin (p + 1)) :
    matHom (X := X) c ≫ powProj p i = ∑ j, c i j • powProj q j :=
  powTuple_proj p _ i

lemma comp_matHom_proj {T : Over S} (x : T ⟶ powObj X q)
    (c : Matrix (Fin (p + 1)) (Fin (q + 1)) O) (i : Fin (p + 1)) :
    (x ≫ matHom c) ≫ powProj p i = ∑ j, c i j • (x ≫ powProj q j) := by
  rw [Category.assoc, matHom_proj, comp_finsetSum]
  simp

/-- The homomorphism of a square matrix is the endomorphism `matEnd`. -/
lemma matHom_eq_matEnd (a : Matrix (Fin (p + 1)) (Fin (p + 1)) O) :
    matHom (X := X) a = matEnd a := rfl

/-- The homomorphism of a product of matrices is the composite, in the order of the action on
points. -/
lemma matHom_mul (c : Matrix (Fin (p + 1)) (Fin (q + 1)) O)
    (d : Matrix (Fin (q + 1)) (Fin (t + 1)) O) :
    matHom (X := X) (c * d) = matHom d ≫ matHom c := by
  refine pow_hom_ext p fun i ↦ ?_
  rw [matHom_proj, comp_matHom_proj]
  simp only [matHom_proj, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

@[simp]
lemma matHom_one : matHom (X := X) (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) O) = 𝟙 _ :=
  matEnd_one

instance isAdditive_matHom (c : Matrix (Fin (p + 1)) (Fin (q + 1)) O) :
    IsAdditive (matHom (X := X) c) := by
  refine isAdditive_of_universal (pow_hom_ext p fun i ↦ ?_)
  rw [comp_matHom_proj, AddMonObj.add_comp, comp_matHom_proj, comp_matHom_proj]
  simp [AddMonObj.add_comp, smul_add, Finset.sum_add_distrib]

lemma matHom_add (c d : Matrix (Fin (p + 1)) (Fin (q + 1)) O) :
    matHom (X := X) (c + d) = matHom c + matHom d := by
  refine pow_hom_ext p fun i ↦ ?_
  rw [AddMonObj.add_comp, matHom_proj, matHom_proj, matHom_proj]
  simp [add_smul, Finset.sum_add_distrib]

lemma matHom_zero : matHom (X := X) (0 : Matrix (Fin (p + 1)) (Fin (q + 1)) O) = 0 := by
  refine pow_hom_ext p fun i ↦ ?_
  rw [matHom_proj, AddMonObj.zero_comp]
  simp

lemma matHom_sum {ι : Type*} (s : Finset ι) (c : ι → Matrix (Fin (p + 1)) (Fin (q + 1)) O) :
    matHom (X := X) (∑ k ∈ s, c k) = ∑ k ∈ s, matHom (c k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matHom_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, matHom_add, ih]

end MatHom

section Module

variable {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] {n h b : ℕ}

/-- **The matrices of a stable freeness.** Let the `O`-module `M` be presented as the image of
the idempotent `i ∘ p` of `O^n` (`p ∘ i = id`), and let `φ : M^h ≃ O^b` be linear. Then there are
matrices `U k` (`n × b`) and `W k` (`b × n`), `k < h`, with `∑ k, W k * U k = 1` and
`U k * W l` the matrix of `i ∘ p` for `k = l`, zero otherwise. -/
theorem exists_stableMatrices (i : M →ₗ[O] (Fin n → O)) (p : (Fin n → O) →ₗ[O] M)
    (hpi : ∀ y, p (i y) = y) (φ : (Fin h → M) ≃ₗ[O] (Fin b → O)) :
    ∃ (U : Fin h → Matrix (Fin n) (Fin b) O) (W : Fin h → Matrix (Fin b) (Fin n) O),
      ∑ k, W k * U k = 1 ∧
        ∀ k l, U k * W l = if k = l then LinearMap.toMatrix' (i ∘ₗ p) else 0 := by
  classical
  let Uₗ (k : Fin h) : (Fin b → O) →ₗ[O] (Fin n → O) :=
    i ∘ₗ LinearMap.proj k ∘ₗ φ.symm.toLinearMap
  let Wₗ (k : Fin h) : (Fin n → O) →ₗ[O] (Fin b → O) :=
    φ.toLinearMap ∘ₗ LinearMap.single O (fun _ : Fin h ↦ M) k ∘ₗ p
  have hU (k : Fin h) (y : Fin b → O) : Uₗ k y = i (φ.symm y k) := rfl
  have hW (k : Fin h) (x : Fin n → O) : Wₗ k x = φ (Pi.single k (p x)) := rfl
  refine ⟨fun k ↦ LinearMap.toMatrix' (Uₗ k), fun k ↦ LinearMap.toMatrix' (Wₗ k), ?_,
    fun k l ↦ ?_⟩
  · simp only [← LinearMap.toMatrix'_comp]
    rw [← map_sum, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun y ↦ ?_
    rw [LinearMap.sum_apply, LinearMap.id_apply]
    simp only [LinearMap.comp_apply, hU, hW, hpi]
    rw [← map_sum, Finset.univ_sum_single, LinearEquiv.apply_symm_apply]
  · rw [← LinearMap.toMatrix'_comp]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
      congr 1
      refine LinearMap.ext fun x ↦ ?_
      rw [LinearMap.comp_apply, hU, hW, LinearEquiv.symm_apply_apply, Pi.single_eq_same]
      rfl
    · simp only [hkl, ↓reduceIte]
      have h0 : Uₗ k ∘ₗ Wₗ l = 0 := LinearMap.ext fun x ↦ by
        rw [LinearMap.comp_apply, hU, hW, LinearEquiv.symm_apply_apply,
          Pi.single_eq_of_ne hkl, map_zero]
        rfl
      rw [h0, map_zero]

end Module

variable {O : Type} [Ring O] [ModuleObj O X] {m : ℕ}

/-- **The kernel of an idempotent matrix is stably a power.** Let `B`, with a homomorphism
`ι : B ⟶ X^(m+1)` and a homomorphism `π` back, split the idempotent `matEnd a`:
`π ≫ ι = matEnd a`, `ι ≫ π = 𝟙`. Let `U k`, `W k`, `k < h' + 1`, be matrices over `O` of sizes
`(m+1) × (b'+1)` and `(b'+1) × (m+1)` with `∑ k, W k * U k = 1` and `U k * W l = a` for `k = l`,
`0` otherwise. Then `B^(h'+1)` and `X^(b'+1)` are isomorphic by a homomorphism. -/
theorem exists_powObj_kernel_iso {a : Matrix (Fin (m + 1)) (Fin (m + 1)) O} {B : Over S}
    [IsAbelianScheme B] (ι : B ⟶ powObj X m) [IsAdditive ι] (π : powObj X m ⟶ B) [IsAdditive π]
    (hπι : π ≫ ι = matEnd a) (hιπ : ι ≫ π = 𝟙 B) {h' b' : ℕ}
    (U : Fin (h' + 1) → Matrix (Fin (m + 1)) (Fin (b' + 1)) O)
    (W : Fin (h' + 1) → Matrix (Fin (b' + 1)) (Fin (m + 1)) O)
    (hWU : ∑ k, W k * U k = 1) (hUW : ∀ k l, U k * W l = if k = l then a else 0) :
    ∃ e : powObj B h' ≅ powObj X b', IsAdditive e.hom := by
  classical
  have haU (k : Fin (h' + 1)) : a * U k = U k := by
    have h : U k * ∑ l, W l * U l = ∑ l, (U k * W l) * U l := by
      rw [Matrix.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ (Matrix.mul_assoc _ _ _).symm
    rw [hWU, Matrix.mul_one] at h
    conv_rhs => rw [h]
    simp only [hUW]
    rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [Ne.symm hl]) (by simp)]
    simp
  let hom : powObj B h' ⟶ powObj X b' := ∑ k, powProj h' k ≫ ι ≫ matHom (W k)
  let inv : powObj X b' ⟶ powObj B h' := powTuple h' fun k ↦ matHom (U k) ≫ π
  have h_hom_add : IsAdditive hom := isAdditive_finsetSum _ _ fun k _ ↦ inferInstance
  have h_term (k l : Fin (h' + 1)) :
      (powProj h' k ≫ ι ≫ matHom (W k)) ≫ matHom (U l) ≫ π =
        if k = l then powProj h' l else 0 := by
    have h1 : matHom (X := X) (W k) ≫ matHom (U l) = matHom (U l * W k) := (matHom_mul _ _).symm
    rw [Category.assoc, Category.assoc, ← Category.assoc (matHom (W k)), h1, hUW]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
      rw [matHom_eq_matEnd, ← hπι, Category.assoc, hιπ, Category.comp_id, hιπ, Category.comp_id]
    · have hlk : ¬l = k := fun h ↦ hkl h.symm
      simp only [hkl, hlk, ↓reduceIte]
      rw [matHom_zero, AddMonObj.zero_comp, AddMonObj.comp_zero, AddMonObj.comp_zero]
  refine ⟨{ hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }, h_hom_add⟩
  · refine pow_hom_ext h' fun l ↦ ?_
    rw [Category.assoc, powTuple_proj, Category.id_comp]
    change (∑ k, powProj h' k ≫ ι ≫ matHom (W k)) ≫ matHom (U l) ≫ π = _
    rw [finsetSum_comp]
    simp only [h_term]
    simp
  · change inv ≫ ∑ k, powProj h' k ≫ ι ≫ matHom (W k) = _
    rw [comp_finsetSum]
    have h_k (k : Fin (h' + 1)) :
        inv ≫ powProj h' k ≫ ι ≫ matHom (W k) = matHom (X := X) (W k * U k) := by
      rw [← Category.assoc, powTuple_proj, Category.assoc, ← Category.assoc π, hπι,
        ← matHom_eq_matEnd, ← matHom_mul, ← matHom_mul, Matrix.mul_assoc, haU]
    simp only [h_k]
    rw [← matHom_sum, hWU, matHom_one]

end New
