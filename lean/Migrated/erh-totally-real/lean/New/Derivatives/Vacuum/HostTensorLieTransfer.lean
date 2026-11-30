import New.Derivatives.Vacuum.AbelianPower
import Lib.CM.Colmez.TangentMatrixAlgebra
import Lib.CM.Colmez.LieChartInt

/-!
# The Lie lattices of an idempotent kernel in a power and of the factor, through stable matrices

Let `A` be an abelian scheme with an action of a commutative ring `O₀`, and `B` an abelian scheme
with an action of a ring `O₁`, given as a direct factor of the power `A^(m+1)`: homomorphisms
`ι : B ⟶ A^(m+1)`, `π : A^(m+1) ⟶ B` with `ι ≫ π = 𝟙`, `π ≫ ι = matEnd (r 1)`, the ring `O₁`
acting through `matEnd (r c)` for matrices `r c` over `O₀`, with `r (φ a) = a • r 1` for a ring
homomorphism `φ : O₀ →+* O₁`. Let `U k`, `W k` be stable matrices over `O₀`:
`∑ k, W k * U k = 1`, `U k * W l = r 1` for `k = l` and `0` otherwise.

* `New.HostTensor.toHost`, `New.HostTensor.ofHost`: the homomorphisms
  `τ c d = ∑ i, W c d i • (ι ≫ powProj i) : B ⟶ A` and
  `σ c d = powTuple (i ↦ U c i d • 𝟙) ≫ π : A ⟶ B`, with
  `∑ c, σ c d' ≫ τ c d = (1 d d') • 𝟙` (`sum_ofHost_comp_toHost`) and
  `(φ a • 𝟙) ≫ τ c d = τ c d ≫ (a • 𝟙)` (`smul_comp_toHost`).

* `New.HostTensor.exists_lieLattice_transfer`: over the integers of a number field, in charts of
  `A` and `B`, matrices `T c d`, `S c d` over the field with: `T c d` carries the Lie lattice of
  `B` into that of `A`, `S c d` the other way, `T c d` intertwines the action of `φ a` on `B` with
  that of `a` on `A`, and `∑ c, T c d * S c d'` is the matrix of the action of the entry
  `(1 : Matrix) d d'` on `A`.

Use: the stage variety in a power of the host variety
(`New.Parameters.exists_stageModel_of_hostModel_linear`); `B^(h'+1)` and `A^(b'+1)` have
corresponding Lie lattices, compatibly with `O₀`, without any chart on a product.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField MonoidalCategory
  CartesianMonoidalCategory New New.Arakelov

namespace New.HostTensor

section Morphisms

variable {S : Scheme.{0}} {A B : Over S} [IsAbelianScheme A] [IsAbelianScheme B]
  {O₀ : Type} [CommRing O₀] [ModuleObj O₀ A] {O₁ : Type} [Ring O₁] [ModuleObj O₁ B]
  {m h' b' : ℕ}

omit [ModuleObj O₀ A] in
/-- A tuple of homomorphisms is a homomorphism to the power. -/
lemma isAdditive_powTuple (f : Fin (m + 1) → (A ⟶ A)) [∀ i, IsAdditive (f i)] :
    IsAdditive (powTuple m f) := by
  refine isAdditive_of_universal (pow_hom_ext m fun j ↦ ?_)
  simp only [Category.assoc, add_comp, powTuple_proj]

variable (ι : B ⟶ powObj A m) (π : powObj A m ⟶ B)
  (U : Fin (h' + 1) → Matrix (Fin (m + 1)) (Fin (b' + 1)) O₀)
  (W : Fin (h' + 1) → Matrix (Fin (b' + 1)) (Fin (m + 1)) O₀)

/-- The component `(c, d)` of the stable map from the factor `B` to `A`. -/
def toHost (c : Fin (h' + 1)) (d : Fin (b' + 1)) : B ⟶ A := ∑ i, W c d i • (ι ≫ powProj m i)

/-- The component `(c, d)` of the stable map from `A` to the factor `B`. -/
def ofHost (c : Fin (h' + 1)) (d : Fin (b' + 1)) : A ⟶ B :=
  powTuple m (fun i ↦ U c i d • 𝟙 A) ≫ π

instance isAdditive_toHost [IsAdditive ι] (c : Fin (h' + 1)) (d : Fin (b' + 1)) :
    IsAdditive (toHost ι W c d) :=
  isAdditive_finsetSum _ _ fun _ _ ↦ inferInstance

instance isAdditive_ofHost [IsAdditive π] (c : Fin (h' + 1)) (d : Fin (b' + 1)) :
    IsAdditive (ofHost π U c d) := by
  have := isAdditive_powTuple (m := m) fun i ↦ U c i d • 𝟙 A
  exact inferInstanceAs (IsAdditive (powTuple m (fun i ↦ U c i d • 𝟙 A) ≫ π))

omit [IsAbelianScheme A] [IsAbelianScheme B] [ModuleObj O₀ A] in
/-- The stable relations give `r 1 * U c = U c`. -/
lemma idem_mul_stable {r1 : Matrix (Fin (m + 1)) (Fin (m + 1)) O₀} (hWU : ∑ k, W k * U k = 1)
    (hUW : ∀ k l, U k * W l = if k = l then r1 else 0) (c : Fin (h' + 1)) : r1 * U c = U c := by
  have h : U c = ∑ l, (U c * W l) * U l := by
    conv_lhs => rw [← Matrix.mul_one (U c), ← hWU, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ (Matrix.mul_assoc _ _ _).symm
  conv_rhs => rw [h]
  simp only [hUW]
  rw [Finset.sum_eq_single c (fun l _ hl ↦ by simp [Ne.symm hl])
    (fun h ↦ absurd (Finset.mem_univ c) h)]
  simp

omit [IsAbelianScheme B] in
/-- `σ c d' ≫ τ c d` is the action of the entry `(W c * U c) d d'`. -/
lemma ofHost_comp_toHost {r1 : Matrix (Fin (m + 1)) (Fin (m + 1)) O₀} (hπι : π ≫ ι = matEnd r1)
    (hU : ∀ c, r1 * U c = U c) (c : Fin (h' + 1)) (d d' : Fin (b' + 1)) :
    ofHost π U c d' ≫ toHost ι W c d = ((W c * U c) d d') • 𝟙 A := by
  have h1 (i : Fin (m + 1)) : ofHost π U c d' ≫ ι ≫ powProj m i = U c i d' • 𝟙 A := by
    unfold ofHost
    rw [Category.assoc, ← Category.assoc π, hπι, ← Category.assoc, comp_matEnd_proj]
    simp only [powTuple_proj, smul_smul, ← Finset.sum_smul]
    rw [← Matrix.mul_apply, hU]
  unfold toHost
  rw [comp_finsetSum]
  simp only [ModuleObj.comp_smul, h1, smul_smul, ← Finset.sum_smul, ← Matrix.mul_apply]

omit [IsAbelianScheme B] in
/-- **The stable maps compose to the identity matrix.** -/
theorem sum_ofHost_comp_toHost {r1 : Matrix (Fin (m + 1)) (Fin (m + 1)) O₀}
    (hπι : π ≫ ι = matEnd r1) (hWU : ∑ k, W k * U k = 1)
    (hUW : ∀ k l, U k * W l = if k = l then r1 else 0) (d d' : Fin (b' + 1)) :
    ∑ c, ofHost π U c d' ≫ toHost ι W c d =
      ((1 : Matrix (Fin (b' + 1)) (Fin (b' + 1)) O₀) d d') • 𝟙 A := by
  simp only [ofHost_comp_toHost ι π U W hπι (idem_mul_stable U W hWU hUW), ← Finset.sum_smul,
    ← Matrix.sum_apply, hWU]

/-- **The stable map from the factor is linear over `O₀`.** -/
theorem smul_comp_toHost (φ : O₀ →+* O₁) (r : O₁ → Matrix (Fin (m + 1)) (Fin (m + 1)) O₀)
    (hπι : π ≫ ι = matEnd (r 1)) (hιπ : ι ≫ π = 𝟙 B)
    (h_act : ∀ c : O₁, (c • 𝟙 B) ≫ ι = ι ≫ matEnd (r c)) (hr_alg : ∀ a, r (φ a) = a • r 1)
    (a : O₀) (c : Fin (h' + 1)) (d : Fin (b' + 1)) :
    (φ a • 𝟙 B) ≫ toHost ι W c d = toHost ι W c d ≫ (a • 𝟙 A) := by
  have h1 (i : Fin (m + 1)) : (φ a • 𝟙 B) ≫ ι ≫ powProj m i = a • (ι ≫ powProj m i) := by
    have h2 : ι ≫ powProj m i = (ι ≫ matEnd (r 1)) ≫ powProj m i := by
      rw [← hπι, ← Category.assoc ι, hιπ, Category.id_comp]
    rw [← Category.assoc, h_act, hr_alg, comp_matEnd_proj]
    conv_rhs => rw [h2, comp_matEnd_proj, Finset.smul_sum]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul]
  unfold toHost
  rw [comp_finsetSum]
  simp only [ModuleObj.comp_smul, Category.comp_id, h1, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

end Morphisms

section Core

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A]
  [AddObj B] [ModuleObj ℤ A] [ModuleObj ℤ B] {ιA ιB : Type} [Fintype ιA] [Fintype ιB]
  [DecidableEq ιA] [DecidableEq ιB] {VA : A.left.Opens} {zA : ιA → Γ(A.left, VA)}
  {VB : B.left.Opens} {zB : ιB → Γ(B.left, VB)} {nA : ℤ → Matrix ιA ιA (of K)}
  {nB : ℤ → Matrix ιB ιB (of K)}

/-- The transfer of Lie lattices from identities between homomorphisms: no ring of operators. -/
theorem exists_lieLattice_transfer_core (czA : IsLieChart A (genericBase K) VA zA nA)
    (czB : IsLieChart B (genericBase K) VB zB nB) {O₀ O₁ I J : Type} [Fintype I] (φ : O₀ → O₁)
    (α : O₀ → (A ⟶ A)) (β : O₁ → (B ⟶ B)) (τ : I → J → (B ⟶ A)) (σ : I → J → (A ⟶ B))
    (addα : ∀ a, IsAdditive (α a)) (addβ : ∀ c, IsAdditive (β c))
    (addτ : ∀ c d, IsAdditive (τ c d)) (addσ : ∀ c d, IsAdditive (σ c d))
    (mA : O₀ → Matrix ιA ιA K) (mB : O₁ → Matrix ιB ιB K)
    (hsA : ∀ a, HasTangentMatrix zA zA (α a) (mA a))
    (hsB : ∀ c, HasTangentMatrix zB zB (β c) (mB c))
    (hlin : ∀ a c d, β (φ a) ≫ τ c d = τ c d ≫ α a) (e : J → J → O₀)
    (hsum : ∀ d d', ∑ c, σ c d' ≫ τ c d = α (e d d')) :
    ∃ (T : I → J → Matrix ιA ιB K) (S : I → J → Matrix ιB ιA K),
      (∀ c d x, x ∈ lieLattice B zB → (T c d).mulVec x ∈ lieLattice A zA) ∧
      (∀ c d x, x ∈ lieLattice A zA → (S c d).mulVec x ∈ lieLattice B zB) ∧
      (∀ c d a, T c d * mB (φ a) = mA a * T c d) ∧
      ∀ d d', ∑ c, T c d * S c d' = mA (e d d') := by
  have hT (c : I) (d : J) : ∃ T : Matrix ιA ιB K, HasTangentMatrix zB zA (τ c d) T :=
    have := addτ c d
    ⟨_, (hasTangentMatrix_iff (τ c d) czB czA _).mpr rfl⟩
  have hS (c : I) (d : J) : ∃ S : Matrix ιB ιA K, HasTangentMatrix zA zB (σ c d) S :=
    have := addσ c d
    ⟨_, (hasTangentMatrix_iff (σ c d) czA czB _).mpr rfl⟩
  choose T hT using hT
  choose S hS using hS
  refine ⟨T, S, fun c d x hx ↦ ?_, fun c d x hx ↦ ?_, fun c d a ↦ ?_, fun d d' ↦ ?_⟩
  · have := addτ c d
    exact (hT c d).mulVec_mem_lieLattice czB czA hx
  · have := addσ c d
    exact (hS c d).mulVec_mem_lieLattice czA czB hx
  · have := addβ (φ a)
    have := addτ c d
    have h1 : HasTangentMatrix zB zA (β (φ a) ≫ τ c d) (T c d * mB (φ a)) :=
      (hsB (φ a)).comp (hT c d)
    have h2 : HasTangentMatrix zB zA (τ c d ≫ α a) (mA a * T c d) := (hT c d).comp (hsA a)
    rw [← hlin a c d] at h2
    have : IsAdditive (β (φ a) ≫ τ c d) := inferInstance
    exact HasTangentMatrix.unique czB czA h1 h2
  · have := addα (e d d')
    have h1 : HasTangentMatrix zA zA (∑ c, σ c d' ≫ τ c d) (∑ c, T c d * S c d') :=
      HasTangentMatrix.sum czA Finset.univ _
        (fun c _ ↦ by
          have := addσ c d'
          have := addτ c d
          infer_instance) _
        fun c _ ↦
          have := addσ c d'
          (hS c d').comp (hT c d)
    rw [hsum d d'] at h1
    exact HasTangentMatrix.unique czA czA h1 (hsA (e d d'))

end Core

section Lattice

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A]
  [IsAbelianScheme B] {O₀ : Type} [CommRing O₀] [ModuleObj O₀ A] {O₁ : Type} [Ring O₁]
  [ModuleObj O₁ B] {m h' b' : ℕ} {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA]
  [DecidableEq ιB] {VA : A.left.Opens} {zA : ιA → Γ(A.left, VA)} {VB : B.left.Opens}
  {zB : ιB → Γ(B.left, VB)} {mA : O₀ → Matrix ιA ιA (of K)} {mB : O₁ → Matrix ιB ιB (of K)}

/-- **The transfer of Lie lattices from homomorphisms `τ c d : B ⟶ A`, `σ c d : A ⟶ B`** that are
linear over `O₀` (`(φ a • 𝟙) ≫ τ c d = τ c d ≫ (a • 𝟙)`) and satisfy
`∑ c, σ c d' ≫ τ c d = e d d' • 𝟙`: matrices `T c d`, `S c d` over `K` carrying the Lie lattices
into each other, with `T c d * mB (φ a) = mA a * T c d` and `∑ c, T c d * S c d' = mA (e d d')`. -/
theorem exists_lieLattice_transfer_of_homs {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
    {O₀ : Type} [Ring O₀] [ModuleObj O₀ A] {O₁ : Type} [Ring O₁] [ModuleObj O₁ B]
    {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    {VA : A.left.Opens} {zA : ιA → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ιB → Γ(B.left, VB)}
    {mA : O₀ → Matrix ιA ιA (of K)} {mB : O₁ → Matrix ιB ιB (of K)}
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    {I J : Type} [Fintype I] (φ : O₀ → O₁) (τ : I → J → (B ⟶ A)) (σ : I → J → (A ⟶ B))
    (addτ : ∀ c d, IsAdditive (τ c d)) (addσ : ∀ c d, IsAdditive (σ c d))
    (hlin : ∀ a c d, (φ a • 𝟙 B) ≫ τ c d = τ c d ≫ (a • 𝟙 A)) (e : J → J → O₀)
    (hsum : ∀ d d', ∑ c, σ c d' ≫ τ c d = e d d' • 𝟙 A) :
    ∃ (T : I → J → Matrix ιA ιB K) (S : I → J → Matrix ιB ιA K),
      (∀ c d x, x ∈ lieLattice B zB → (T c d).mulVec x ∈ lieLattice A zA) ∧
      (∀ c d x, x ∈ lieLattice A zA → (S c d).mulVec x ∈ lieLattice B zB) ∧
      (∀ c d a, T c d * mB (φ a) = mA a * T c d) ∧
      ∀ d d', ∑ c, T c d * S c d' = mA (e d d') := by
  -- facts that use the two rings of operators, stated without them
  have hsA (a : O₀) : HasTangentMatrix zA zA (a • 𝟙 A) (mA a) := HasTangentMatrix.smul_id hzA a
  have hsB (c : O₁) : HasTangentMatrix zB zB (c • 𝟙 B) (mB c) := HasTangentMatrix.smul_id hzB c
  have addA (a : O₀) : IsAdditive (a • 𝟙 A) := inferInstance
  have addB (c : O₁) : IsAdditive (c • 𝟙 B) := inferInstance
  have czA := isLieChart_int hzA.isEtaleChart (fun _ _ _ ht ↦ hzA.zero_landsIn ht)
    (fun _ _ _ ht _ _ _ _ _ hy hx ↦ hzA.tangentCoords_add ht hy hx)
  have czB := isLieChart_int hzB.isEtaleChart (fun _ _ _ ht ↦ hzB.zero_landsIn ht)
    (fun _ _ _ ht _ _ _ _ _ hy hx ↦ hzB.tangentCoords_add ht hy hx)
  exact @exists_lieLattice_transfer_core K _ _ A B _ _ New.instModuleObjInt New.instModuleObjInt
    ιA ιB _ _ _ _ VA zA VB zB _ _ czA czB O₀ O₁ _ _ _ φ (fun a ↦ a • 𝟙 A) (fun c ↦ c • 𝟙 B)
    τ σ addA addB addτ addσ mA mB hsA hsB hlin e hsum

/-- **The Lie lattices of a direct factor of a power and of the factor of the power correspond
through the stable matrices.** -/
theorem exists_lieLattice_transfer (hzA : IsLieChart A (genericBase K) VA zA mA)
    (hzB : IsLieChart B (genericBase K) VB zB mB) (ι : B ⟶ powObj A m) (π : powObj A m ⟶ B)
    [IsAdditive ι] [IsAdditive π] (φ : O₀ →+* O₁)
    (r : O₁ → Matrix (Fin (m + 1)) (Fin (m + 1)) O₀) (hπι : π ≫ ι = matEnd (r 1))
    (hιπ : ι ≫ π = 𝟙 B) (h_act : ∀ c : O₁, (c • 𝟙 B) ≫ ι = ι ≫ matEnd (r c))
    (hr_alg : ∀ a, r (φ a) = a • r 1)
    (U : Fin (h' + 1) → Matrix (Fin (m + 1)) (Fin (b' + 1)) O₀)
    (W : Fin (h' + 1) → Matrix (Fin (b' + 1)) (Fin (m + 1)) O₀) (hWU : ∑ k, W k * U k = 1)
    (hUW : ∀ k l, U k * W l = if k = l then r 1 else 0) :
    ∃ (T : Fin (h' + 1) → Fin (b' + 1) → Matrix ιA ιB K)
      (S : Fin (h' + 1) → Fin (b' + 1) → Matrix ιB ιA K),
      (∀ c d x, x ∈ lieLattice B zB → (T c d).mulVec x ∈ lieLattice A zA) ∧
      (∀ c d x, x ∈ lieLattice A zA → (S c d).mulVec x ∈ lieLattice B zB) ∧
      (∀ c d a, T c d * mB (φ a) = mA a * T c d) ∧
      ∀ d d', ∑ c, T c d * S c d' = mA ((1 : Matrix (Fin (b' + 1)) (Fin (b' + 1)) O₀) d d') :=
  exists_lieLattice_transfer_of_homs hzA hzB φ (toHost ι W) (ofHost π U)
    (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance)
    (smul_comp_toHost ι π W φ r hπι hιπ h_act hr_alg) _
    (sum_ofHost_comp_toHost ι π U W hπι hWU hUW)

end Lattice

end New.HostTensor
