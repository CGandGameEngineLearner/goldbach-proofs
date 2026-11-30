
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.NoncommRing

/-!
# Putting one factor of a product ring into `GL n`, and a density criterion

Tools for the adelic form of the key lemma on pseudo-theta series (Yuan–Zhang, *On the averaged
Colmez conjecture*, Ann. of Math. 187 (2018), Lemma 6.1): the step "it suffices to show
`fₖ(g₀) = 0` for all `g₀ ∈ GL₂(A_f^S)`, since `GL₂(F) GL₂(A_f^S)` is dense in `GL₂(A)`".

* `inclGL σ : GL n A →* GL n B` for a non-unital ring homomorphism `σ : A →ₙ+* B`
  (`h ↦ 1 + σ(h - 1)`): for `σ` the inclusion of the completion at one place into the adeles
  (extension by zero), this is the inclusion of `GL n` of that completion into `GL n` of the adeles
  (extension by one). `continuous_inclGL`, and the compatibility with a ring homomorphism out of
  `B`: `map_inclGL_of_comp_eq` (the place itself) and `map_inclGL_of_comp_eq_zero` (another place).
* `dense_mul_of_forall_nhds_one`: if every `g` can be moved into `D` by a left translation from
  `Γ` and a right translation from any neighbourhood of `1`, then `Γ · D` is dense.
-/

noncomputable section

namespace ERH.Colmez

open Matrix Topology

section Algebra

variable {n : Type*} [Fintype n] [DecidableEq n] {A B C : Type*} [CommRing A] [CommRing B]
  [CommRing C]

/-- `X ↦ 1 + σ(X - 1)` on matrices, for a non-unital ring homomorphism `σ`. -/
def inclMatrix (σ : A →ₙ+* B) (X : Matrix n n A) : Matrix n n B := 1 + (X - 1).map σ

omit [Fintype n] in
lemma inclMatrix_one (σ : A →ₙ+* B) : inclMatrix σ (1 : Matrix n n A) = 1 := by
  rw [inclMatrix, sub_self, Matrix.map_zero _ (map_zero σ), add_zero]

lemma inclMatrix_mul (σ : A →ₙ+* B) (X Y : Matrix n n A) :
    inclMatrix σ (X * Y) = inclMatrix σ X * inclMatrix σ Y := by
  have h : X * Y - 1 = (X - 1) + (Y - 1) + (X - 1) * (Y - 1) := by noncomm_ring
  rw [inclMatrix, inclMatrix, inclMatrix, h, Matrix.map_add _ (map_add σ),
    Matrix.map_add _ (map_add σ), Matrix.map_mul]
  noncomm_ring

/-- `inclMatrix σ` as a monoid homomorphism. -/
def inclMatrixHom (σ : A →ₙ+* B) : Matrix n n A →* Matrix n n B where
  toFun := inclMatrix σ
  map_one' := inclMatrix_one σ
  map_mul' := inclMatrix_mul σ

/-- The homomorphism `GL n A →* GL n B`, `h ↦ 1 + σ(h - 1)`, of a non-unital ring homomorphism
`σ : A →ₙ+* B`. -/
def inclGL (σ : A →ₙ+* B) : GL n A →* GL n B := Units.map (inclMatrixHom σ)

@[simp]
lemma inclGL_val (σ : A →ₙ+* B) (h : GL n A) :
    (inclGL σ h : Matrix n n B) = 1 + ((h : Matrix n n A) - 1).map σ := rfl

/-- If the ring homomorphism `ev` restricts on the image of `σ` to a ring homomorphism `τ`, then
`ev` maps `inclGL σ h` to the image of `h` under `τ`. -/
lemma map_inclGL_of_comp_eq (σ : A →ₙ+* B) (ev : B →+* C) (τ : A →+* C)
    (h_comp : ∀ a, ev (σ a) = τ a) (h : GL n A) :
    Matrix.GeneralLinearGroup.map ev (inclGL σ h) = Matrix.GeneralLinearGroup.map τ h := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply, inclGL_val,
    Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply, map_add, h_comp, map_sub]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

/-- If the ring homomorphism `ev` kills the image of `σ`, then it maps `inclGL σ h` to `1`. -/
lemma map_inclGL_of_comp_eq_zero (σ : A →ₙ+* B) (ev : B →+* C)
    (h_comp : ∀ a, ev (σ a) = 0) (h : GL n A) :
    Matrix.GeneralLinearGroup.map ev (inclGL σ h) = 1 := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, inclGL_val, Matrix.add_apply, Matrix.map_apply,
    map_add, h_comp, add_zero]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

variable [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalRing A] [IsTopologicalRing B]

omit [Fintype n] in
lemma continuous_inclMatrix (σ : A →ₙ+* B) (hσ : Continuous σ) :
    Continuous (inclMatrix σ : Matrix n n A → Matrix n n B) := by
  unfold inclMatrix
  exact continuous_const.add ((continuous_id.sub continuous_const).matrix_map hσ)

/-- `inclGL σ` is continuous when `σ` is. -/
lemma continuous_inclGL (σ : A →ₙ+* B) (hσ : Continuous σ) :
    Continuous (inclGL σ : GL n A → GL n B) := by
  have h : Continuous (inclMatrixHom σ : Matrix n n A → Matrix n n B) :=
    continuous_inclMatrix σ hσ
  exact Units.continuous_map h

end Algebra

section Density

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- A density criterion: if for every `g` and every neighbourhood `W` of `1` there are `γ ∈ Γ` and
`w ∈ W` with `γ⁻¹ g w ∈ D`, then the set `Γ · D` is dense. -/
theorem dense_mul_of_forall_nhds_one (Γ : Subgroup G) (D : Set G)
    (h : ∀ g : G, ∀ W ∈ 𝓝 (1 : G), ∃ γ ∈ Γ, ∃ w ∈ W, γ⁻¹ * g * w ∈ D) :
    Dense {g : G | ∃ γ ∈ Γ, ∃ g₀ ∈ D, g = γ * g₀} := by
  intro g
  rw [mem_closure_iff_nhds]
  intro V hV
  have hW : (fun w : G ↦ g * w) ⁻¹' V ∈ 𝓝 (1 : G) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨γ, hγ, w, hw, hD⟩ := h g _ hW
  exact ⟨g * w, hw, γ, hγ, γ⁻¹ * g * w, hD, by group⟩

end Density

end ERH.Colmez
