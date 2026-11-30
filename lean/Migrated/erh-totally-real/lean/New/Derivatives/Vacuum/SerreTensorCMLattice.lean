import New.Derivatives.Vacuum.IntegralVacuum
import New.Derivatives.Vacuum.SerreTensorLinearAlgebra

/-!
# The dictionary lattice of a CM field as a tensor product over a CM subfield

Let `E` be a CM field with Weil data and `E₀ ⊆ E` a number field with a family of complex
embeddings to which the CM type of `E` restricts. The dictionary lattice of `E` (the image
`realLattice E Unit` of `𝔞₀ = idealLattice E Unit` in `ℂ^Φ`) is a finitely generated torsion-free
module over the Dedekind domain `𝓞 E₀`, hence projective: the image of an idempotent matrix `r 1`
of some size `m + 1` over `𝓞 E₀`, and `c ↦ r c` extends this to the action of `𝓞 E`. This file
produces, from a presentation of that module, the data that identify the complex torus
`ℂ^Φ / realLattice E Unit` with the kernel of the idempotent `r 1` on the `(m+1)`-st power of the
torus `ℂ^Φ₀ / Φ₀(𝓞 E₀)`: the hypotheses of `New.exists_idempotentKernel_uniformisation`. The
bottom torus is `ℂ^X₀` modulo the lattice of the vectors `(c₀ x · ψ x γ)_x`, for any family
`ψ x : E₀ →+* ℂ` of embeddings to which the CM type of `E` restricts and any nonzero constants
`c₀ x`; no Weil data on `E₀` are needed, so `E₀` can be the host field of a cyclotomic tower.

## Main statements

* `New.exists_serreTensor_presentation`: the general bottom, with the presentation of the lattice
  as the image of the idempotent `r 1`.
* `New.exists_serreTensor_data_of_embeddings`: the same without the presentation.
* `New.exists_serreTensor_data`: the bottom `ℂ^(Φ₀ × Unit)` modulo the images of the integers of a
  CM field `E₀` with Weil data.
-/

noncomputable section

namespace New

open NumberField WeilData Space Module

section DiagAction

variable {E₀ X₀ : Type} [Field E₀]

/-- The diagonal action of the integers of a field `E₀` on `ℂ^X₀` through a family
`ψ x : E₀ →+* ℂ` of embeddings: `a` multiplies the coordinate at `x` by `ψ x a`. -/
def diagAction (ψ : X₀ → E₀ →+* ℂ) : 𝓞 E₀ →+* (X₀ → ℂ) →L[ℂ] (X₀ → ℂ) where
  toFun a := ContinuousLinearMap.pi fun x ↦ (ψ x (a : E₀)) • ContinuousLinearMap.proj x
  map_one' := by ext u x; simp
  map_mul' a b := by ext u x; simp [mul_assoc]
  map_zero' := by ext u x; simp
  map_add' a b := by ext u x; simp [add_mul]

@[simp]
lemma diagAction_apply (ψ : X₀ → E₀ →+* ℂ) (a : 𝓞 E₀) (u : X₀ → ℂ) (x : X₀) :
    diagAction ψ a u x = ψ x (a : E₀) * u x := rfl

end DiagAction

section General

variable {E₀ E : Type} [Field E₀] [NumberField E₀] [Field E] [CMType E] [WeilData E]
  [Algebra E₀ E]

/-- The lattice `𝔞₀` of `E`, stable under the integers of `E`, as a module over the integers of
a subfield `E₀`. -/
def latticeSubmodule (E₀ : Type) {E : Type} [Field E₀] [NumberField E₀] [Field E] [CMType E]
    [WeilData E] [Algebra E₀ E]
    (h_int : ∀ (c : 𝓞 E) (γ : Unit → E), γ ∈ idealLattice E Unit →
      (c : E) • γ ∈ idealLattice E Unit) : Submodule (𝓞 E₀) E where
  carrier := {x | (fun _ : Unit ↦ x) ∈ idealLattice E Unit}
  add_mem' := fun ha hb ↦ (idealLattice E Unit).add_mem ha hb
  zero_mem' := (idealLattice E Unit).zero_mem
  smul_mem' := fun d x hx ↦ by
    have h := h_int (algebraMap (𝓞 E₀) (𝓞 E) d) (fun _ : Unit ↦ x) hx
    have h_eq : (fun _ : Unit ↦ d • x) =
        ((algebraMap (𝓞 E₀) (𝓞 E) d : 𝓞 E) : E) • fun _ : Unit ↦ x := by
      funext _
      rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def,
        IsScalarTower.algebraMap_apply (𝓞 E₀) (𝓞 E) E]
    change (fun _ : Unit ↦ d • x) ∈ idealLattice E Unit
    rw [h_eq]
    exact h

/-- **The dictionary lattice as a tensor product over a subfield, with its presentation.** Let
`E` be a CM field with Weil data and `E₀ ⊆ E` a number field with a family `ψ x : E₀ →+* ℂ` of
embeddings, indexed by `X₀`, to which the CM type of `E` restricts (`hΦ`). Let the lattice `𝔞₀` of
`E` be stable under the integers of `E` (`h_int`), let `M` be the submodule of `E` over `𝓞 E₀`
with the elements of `𝔞₀` (`hM`), and let `Λ₀ ⊆ ℂ^X₀` be the lattice of the vectors
`(c₀ x · ψ x γ)_x`, `γ` an integer of `E₀`. Then there are a size `m + 1`, an additive and
multiplicative map `r` from `𝓞 E` to the matrices over `𝓞 E₀`, complex linear maps
`T j : ℂ^Φ → ℂ^X₀` and a map `S' : (ℂ^X₀)^(m+1) → ℂ^Φ` with `S' ∘ T = id`, `T ∘ S' = r 1`,
`T (c z) = r c · T z`, such that `realLattice E Unit` is the set of `z` with all `T j z` in `Λ₀`;
and `r 1` is the matrix of `i ∘ p` for linear maps `i : M → (𝓞 E₀)^(m+1)`, `p` back with
`p ∘ i = id`: the module `M` is the image of the idempotent `r 1`. -/
theorem exists_serreTensor_presentation {X₀ : Type} [Fintype X₀] (ψ : X₀ → E₀ →+* ℂ)
    (c₀ : X₀ → ℂ) (hc₀ : ∀ x, c₀ x ≠ 0) (res : InfinitePlace E → X₀)
    (hΦ : ∀ (w : InfinitePlace E) (x : E₀), Φ w (algebraMap E₀ E x) = ψ (res w) x)
    (h_int : ∀ (c : 𝓞 E) (γ : Unit → E), γ ∈ idealLattice E Unit →
      (c : E) • γ ∈ idealLattice E Unit)
    (M : Submodule (𝓞 E₀) E) (hM : ∀ x, x ∈ M ↔ (fun _ : Unit ↦ x) ∈ idealLattice E Unit)
    (Λ₀ : Submodule ℤ (X₀ → ℂ)) [DiscreteTopology Λ₀] [IsZLattice ℝ Λ₀]
    (hΛ₀ : ∀ z, z ∈ Λ₀ ↔ ∃ γ : 𝓞 E₀, (fun x ↦ c₀ x * ψ x (γ : E₀)) = z) :
    ∃ (m : ℕ) (r : 𝓞 E → Matrix (Fin (m + 1)) (Fin (m + 1)) (𝓞 E₀))
      (T : Fin (m + 1) → (InfinitePlace E × Unit → ℂ) →L[ℂ] (X₀ → ℂ))
      (S' : (Fin (m + 1) → X₀ → ℂ) → (InfinitePlace E × Unit → ℂ)),
      (∀ c c', r (c + c') = r c + r c') ∧ (∀ c c', r (c * c') = r c * r c') ∧
      (∀ z, S' (fun j ↦ T j z) = z) ∧
      (∀ v i, T i (S' v) = ∑ j, diagAction ψ (r 1 i j) (v j)) ∧
      (∀ c z i, T i (cmActionFock E Unit c z) = ∑ j, diagAction ψ (r c i j) (T j z)) ∧
      (∀ z, z ∈ realLattice E Unit ↔ ∀ j, T j z ∈ Λ₀) ∧
      ∃ (i : M →ₗ[𝓞 E₀] (Fin (m + 1) → 𝓞 E₀)) (p : (Fin (m + 1) → 𝓞 E₀) →ₗ[𝓞 E₀] M),
        (∀ y, p (i y) = y) ∧ r 1 = LinearMap.toMatrix' (i ∘ₗ p) := by
  classical
  have hM_int (c : 𝓞 E) (x : E) (hx : x ∈ M) : (c : E) * x ∈ M := by
    have h := h_int c (fun _ : Unit ↦ x) ((hM x).1 hx)
    have h_eq : (fun _ : Unit ↦ (c : E) * x) = (c : E) • fun _ : Unit ↦ x := rfl
    rw [hM, h_eq]
    exact h
  have h_alg (d : 𝓞 E₀) (x : E) : d • x = algebraMap E₀ E (d : E₀) * x := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 E₀) E₀ E]
  -- it is finitely generated and projective
  have hM_fin_ℤ : Module.Finite ℤ M := by
    have h_fin : Module.Finite ℤ (realLattice E Unit) := ZLattice.module_finite ℝ _
    let f : M →ₗ[ℤ] realLattice E Unit :=
      (AddMonoidHom.mk' (fun x : M ↦ (⟨realImage fun _ : Unit ↦ (x : E),
        mem_realLattice.2 ⟨_, (hM _).1 x.2, rfl⟩⟩ : realLattice E Unit))
        fun a b ↦ Subtype.ext (realImage_add _ _)).toIntLinearMap
    refine Module.Finite.of_injective f fun a b h ↦ Subtype.ext ?_
    have h' : realImageHom (fun _ : Unit ↦ (a : E)) = realImageHom fun _ : Unit ↦ (b : E) :=
      congrArg Subtype.val h
    exact congrFun (injective_realImageHom h') ()
  have hM_fin : Module.Finite (𝓞 E₀) M := Module.Finite.of_restrictScalars_finite ℤ (𝓞 E₀) M
  have hM_fp : Module.FinitePresentation (𝓞 E₀) M := Module.finitePresentation_of_finite _ _
  have hM_proj : Module.Projective (𝓞 E₀) M := Module.Flat.projective_of_finitePresentation
  obtain ⟨m, p₀, i₀, -, -, hpi₀⟩ := Module.Finite.exists_comp_eq_id_of_projective (𝓞 E₀) M
  -- one more coordinate, so that the size is positive
  let p : (Fin (m + 1) → 𝓞 E₀) →ₗ[𝓞 E₀] M := p₀ ∘ₗ LinearMap.funLeft (𝓞 E₀) (𝓞 E₀) Fin.succ
  let i : M →ₗ[𝓞 E₀] (Fin (m + 1) → 𝓞 E₀) :=
    LinearMap.pi fun j ↦ Fin.cases 0 (fun j' ↦ LinearMap.proj j' ∘ₗ i₀) j
  have hpi (y : M) : p (i y) = y := by
    have h : LinearMap.funLeft (𝓞 E₀) (𝓞 E₀) Fin.succ (i y) = i₀ y := by
      funext j'
      rfl
    change p₀ (LinearMap.funLeft (𝓞 E₀) (𝓞 E₀) Fin.succ (i y)) = y
    rw [h]
    exact congr($hpi₀ y)
  -- the generators and the expansion of an element
  let g : Fin (m + 1) → E := fun j ↦ (p fun j' ↦ if j = j' then 1 else 0 : M)
  have hg (j : Fin (m + 1)) : g j ∈ M := (p _).2
  have hp (v : Fin (m + 1) → 𝓞 E₀) : (p v : E) = ∑ j, algebraMap E₀ E (v j : E₀) * g j := by
    rw [LinearMap.pi_apply_eq_sum_univ p v, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ h_alg _ _
  have h_expand (y : M) : (y : E) = ∑ j, algebraMap E₀ E (i y j : E₀) * g j := by
    rw [← hp, hpi]
  let y (c : 𝓞 E) (j : Fin (m + 1)) : M := ⟨(c : E) * g j, hM_int c _ (hg j)⟩
  have hy_expand (c : 𝓞 E) (z : M) (hz : (c : E) * (z : E) ∈ M) :
      (⟨(c : E) * z, hz⟩ : M) = ∑ j, i z j • y c j := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    change (c : E) * (z : E) = ∑ j, (i z j • (y c j : E))
    conv_lhs => rw [h_expand z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h_alg]
    change _ = algebraMap E₀ E (i z j : E₀) * ((c : E) * g j)
    ring
  -- the matrices
  let r : 𝓞 E → Matrix (Fin (m + 1)) (Fin (m + 1)) (𝓞 E₀) := fun c ↦
    Matrix.of fun i' j ↦ i (y c j) i'
  have hr (c : 𝓞 E) (i' j : Fin (m + 1)) : r c i' j = i (y c j) i' := rfl
  have hr_add (c c' : 𝓞 E) : r (c + c') = r c + r c' := by
    refine Matrix.ext fun i' j ↦ ?_
    have h : y (c + c') j = y c j + y c' j := Subtype.ext (by
      change ((c + c' : 𝓞 E) : E) * g j = (c : E) * g j + (c' : E) * g j
      push_cast
      ring)
    rw [Matrix.add_apply, hr, hr, hr, h, map_add]
    rfl
  have hr_mul (c c' : 𝓞 E) : r (c * c') = r c * r c' := by
    refine Matrix.ext fun i' k ↦ ?_
    have h : y (c * c') k = ∑ j, i (y c' k) j • y c j := by
      rw [← hy_expand c (y c' k) (hM_int c _ (y c' k).2)]
      refine Subtype.ext ?_
      change ((c * c' : 𝓞 E) : E) * g k = (c : E) * ((c' : E) * g k)
      push_cast
      ring
    rw [Matrix.mul_apply, hr, h, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hr, hr]
    exact mul_comm _ _
  have hr_one_mulVec (v : Fin (m + 1) → 𝓞 E₀) (i' : Fin (m + 1)) :
      ∑ j, r 1 i' j * v j = i (p v) i' := by
    have h (j : Fin (m + 1)) : y 1 j = p fun j' ↦ if j = j' then 1 else 0 :=
      Subtype.ext (by
        change ((1 : 𝓞 E) : E) * g j = g j
        push_cast
        ring)
    rw [LinearMap.pi_apply_eq_sum_univ p v, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hr, h]
    exact mul_comm _ _
  -- the map `S'`
  let κ : InfinitePlace E → ℂ := fun w ↦ ((scaleIdele E : 𝔸 E).1 w * c₀ (res w))⁻¹
  let S' : (Fin (m + 1) → X₀ → ℂ) →ₗ[ℂ] (InfinitePlace E × Unit → ℂ) :=
    { toFun := fun u q ↦ ∑ j, Φ q.1 (g j) * u j (res q.1) * κ q.1
      map_add' := fun u u' ↦ by
        funext q
        simp [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by
        funext q
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hS' (u : Fin (m + 1) → X₀ → ℂ) (q : InfinitePlace E × Unit) :
      S' u q = ∑ j, Φ q.1 (g j) * u j (res q.1) * κ q.1 := rfl
  let img (v : Fin (m + 1) → 𝓞 E₀) : Fin (m + 1) → X₀ → ℂ :=
    fun j x ↦ c₀ x * ψ x (v j : E₀)
  have hS'_img (v : Fin (m + 1) → 𝓞 E₀) : S' (img v) = realImage fun _ : Unit ↦ (p v : E) := by
    funext q
    rw [hS', realImage_apply, hp, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change Φ q.1 (g j) * (c₀ (res q.1) * ψ (res q.1) (v j : E₀)) *
      ((scaleIdele E : 𝔸 E).1 q.1 * c₀ (res q.1))⁻¹ = _
    rw [map_mul, hΦ]
    have h1 := scaleIdele_fst_ne_zero (E := E) q.1
    have h2 := hc₀ (res q.1)
    field_simp
  have h_img (u : Fin (m + 1) → X₀ → ℂ) (hu : ∀ j, u j ∈ Λ₀) :
      ∃ v : Fin (m + 1) → 𝓞 E₀, u = img v := by
    choose v hv using fun j ↦ (hΛ₀ (u j)).1 (hu j)
    exact ⟨v, funext fun j ↦ (hv j).symm⟩
  have h_mat_img (c : 𝓞 E) (v : Fin (m + 1) → 𝓞 E₀) :
      matSpace (diagAction ψ) (r c) (img v) = img fun i' ↦ ∑ j, r c i' j * v j := by
    funext i' x
    rw [matSpace_apply, Finset.sum_apply]
    change ∑ j, ψ x (r c i' j : E₀) * (c₀ x * ψ x (v j : E₀)) =
      c₀ x * ψ x ((∑ j, r c i' j * v j : 𝓞 E₀) : E₀)
    push_cast
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul]
    ring
  -- the relation of `S'` with the actions
  have h_coeff (c : 𝓞 E) (w : InfinitePlace E) (k : Fin (m + 1)) :
      ∑ j, Φ w (g j) * ψ (res w) (r c j k : E₀) = Φ w (c : E) * Φ w (g k) := by
    have h := congrArg (Φ w) (h_expand (y c k))
    change Φ w ((c : E) * g k) = _ at h
    rw [map_mul, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, hΦ, hr]
    exact mul_comm _ _
  have hF' (c : 𝓞 E) (u : Fin (m + 1) → X₀ → ℂ) :
      cmActionFock E Unit c (S' u) = S' (matSpace (diagAction ψ) (r c) u) := by
    funext q
    rw [cmActionFock_apply, hS', hS', Finset.mul_sum]
    simp only [matSpace_apply, diagAction_apply, Finset.sum_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h := congrArg (· * (u k (res q.1) * κ q.1)) (h_coeff c q.1 k)
    simp only [Finset.sum_mul] at h
    rw [show Φ q.1 (c : E) * (Φ q.1 (g k) * u k (res q.1) * κ q.1) =
      Φ q.1 (c : E) * Φ q.1 (g k) * (u k (res q.1) * κ q.1) by ring, ← h]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨T, hST, hTS, hF'T, hΛ⟩ := exists_sections_of_latticeIdempotent Λ₀ (realLattice E Unit)
    (diagAction ψ)
    (fun d z hz ↦ by
      obtain ⟨γ, rfl⟩ := (hΛ₀ z).1 hz
      refine (hΛ₀ _).2 ⟨d * γ, ?_⟩
      funext x
      rw [diagAction_apply]
      push_cast
      rw [map_mul]
      ring)
    r hr_mul S' (fun c ↦ cmActionFock E Unit c) hF'
    (fun z ↦ by
      funext q
      simp)
    (fun u hu ↦ by
      obtain ⟨v, rfl⟩ := h_img u hu
      rw [hS'_img]
      exact mem_realLattice.2 ⟨_, (hM _).1 (p v).2, rfl⟩)
    (fun z hz ↦ by
      obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 hz
      refine ⟨img (i ⟨γ (), (hM (γ ())).2 hγ⟩), fun j ↦ (hΛ₀ _).2 ⟨_, rfl⟩, ?_⟩
      rw [hS'_img, hpi])
    (fun u hu hS ↦ by
      obtain ⟨v, rfl⟩ := h_img u hu
      rw [hS'_img] at hS
      have h0 : (fun _ : Unit ↦ (p v : E)) = 0 :=
        injective_realImageHom (hS.trans realImage_zero.symm)
      have hpv : p v = 0 := Subtype.ext (congrFun h0 ())
      rw [h_mat_img]
      funext i' x
      change c₀ x * ψ x ((∑ j, r 1 i' j * v j : 𝓞 E₀) : E₀) = 0
      rw [hr_one_mulVec, hpv, map_zero]
      simp)
  have h_r_one : r 1 = LinearMap.toMatrix' (i ∘ₗ p) := by
    refine Matrix.ext fun i' j ↦ ?_
    have h_fun : (Pi.single j (1 : 𝓞 E₀) : Fin (m + 1) → 𝓞 E₀) =
        fun j' ↦ if j = j' then 1 else 0 := funext fun j' ↦ by
      simp only [Pi.single_apply, eq_comm]
    have h : y 1 j = p fun j' ↦ if j = j' then 1 else 0 := Subtype.ext (by
      change ((1 : 𝓞 E) : E) * g j = g j
      push_cast
      ring)
    rw [LinearMap.toMatrix'_apply, hr, h_fun, h]
    rfl
  exact ⟨m, r, T, S', hr_add, hr_mul, hST, hTS, hF'T, hΛ, i, p, hpi, h_r_one⟩

/-- **The dictionary lattice as a tensor product over a subfield.** Let `E` be a CM field with
Weil data and `E₀ ⊆ E` a number field with a family `ψ x : E₀ →+* ℂ` of embeddings, indexed by
`X₀`, to which the CM type of `E` restricts: `Φ w` restricted to `E₀` is `ψ (res w)` (`hΦ`). Let
the lattice `𝔞₀` of `E` be stable under the integers of `E` (`h_int`), and let `Λ₀ ⊆ ℂ^X₀` be the
lattice of the vectors `(c₀ x · ψ x γ)_x`, `γ` an integer of `E₀`, for nonzero constants `c₀ x`.
Then there are a size `m + 1`, an additive and multiplicative map `r` from `𝓞 E` to the matrices
over `𝓞 E₀`, complex linear maps `T j : ℂ^Φ → ℂ^X₀` and a map `S' : (ℂ^X₀)^(m+1) → ℂ^Φ` with
`S' ∘ T = id`, `T ∘ S' = r 1`, `T (c z) = r c · T z`, and such that `realLattice E Unit` is the set
of `z` with all `T j z` in `Λ₀`. -/
theorem exists_serreTensor_data_of_embeddings {X₀ : Type} [Fintype X₀] (ψ : X₀ → E₀ →+* ℂ)
    (c₀ : X₀ → ℂ) (hc₀ : ∀ x, c₀ x ≠ 0) (res : InfinitePlace E → X₀)
    (hΦ : ∀ (w : InfinitePlace E) (x : E₀), Φ w (algebraMap E₀ E x) = ψ (res w) x)
    (h_int : ∀ (c : 𝓞 E) (γ : Unit → E), γ ∈ idealLattice E Unit →
      (c : E) • γ ∈ idealLattice E Unit)
    (Λ₀ : Submodule ℤ (X₀ → ℂ)) [DiscreteTopology Λ₀] [IsZLattice ℝ Λ₀]
    (hΛ₀ : ∀ z, z ∈ Λ₀ ↔ ∃ γ : 𝓞 E₀, (fun x ↦ c₀ x * ψ x (γ : E₀)) = z) :
    ∃ (m : ℕ) (r : 𝓞 E → Matrix (Fin (m + 1)) (Fin (m + 1)) (𝓞 E₀))
      (T : Fin (m + 1) → (InfinitePlace E × Unit → ℂ) →L[ℂ] (X₀ → ℂ))
      (S' : (Fin (m + 1) → X₀ → ℂ) → (InfinitePlace E × Unit → ℂ)),
      (∀ c c', r (c + c') = r c + r c') ∧ (∀ c c', r (c * c') = r c * r c') ∧
      (∀ z, S' (fun j ↦ T j z) = z) ∧
      (∀ v i, T i (S' v) = ∑ j, diagAction ψ (r 1 i j) (v j)) ∧
      (∀ c z i, T i (cmActionFock E Unit c z) = ∑ j, diagAction ψ (r c i j) (T j z)) ∧
      ∀ z, z ∈ realLattice E Unit ↔ ∀ j, T j z ∈ Λ₀ := by
  obtain ⟨m, r, T, S', hr_add, hr_mul, hST, hTS, hF'T, hΛ, -⟩ :=
    exists_serreTensor_presentation ψ c₀ hc₀ res hΦ h_int (latticeSubmodule E₀ h_int)
      (fun _ ↦ Iff.rfl) Λ₀ hΛ₀
  exact ⟨m, r, T, S', hr_add, hr_mul, hST, hTS, hF'T, hΛ⟩

end General

section WeilBottom

variable {E₀ E : Type} [Field E₀] [CMType E₀] [WeilData E₀] [Field E] [CMType E] [WeilData E]
  [Algebra E₀ E]

/-- **The dictionary lattice as a tensor product over a CM subfield with Weil data.** The case of
`New.exists_serreTensor_data_of_embeddings` in which `E₀` is a CM field with Weil data, the CM
type of `E` restricts to that of `E₀` (`hΦ`), and `Λ₀ ⊆ ℂ^(Φ₀ × Unit)` is the lattice of the
images `realImage γ` of the integers of `E₀`. -/
theorem exists_serreTensor_data
    (hΦ : ∀ (w : InfinitePlace E) (x : E₀),
      Φ w (algebraMap E₀ E x) = Φ (w.comap (algebraMap E₀ E)) x)
    (h_int : ∀ (c : 𝓞 E) (γ : Unit → E), γ ∈ idealLattice E Unit →
      (c : E) • γ ∈ idealLattice E Unit)
    (Λ₀ : Submodule ℤ (InfinitePlace E₀ × Unit → ℂ)) [DiscreteTopology Λ₀] [IsZLattice ℝ Λ₀]
    (hΛ₀ : ∀ z, z ∈ Λ₀ ↔ ∃ γ : 𝓞 E₀, realImage (fun _ : Unit ↦ (γ : E₀)) = z) :
    ∃ (m : ℕ) (r : 𝓞 E → Matrix (Fin (m + 1)) (Fin (m + 1)) (𝓞 E₀))
      (T : Fin (m + 1) → (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E₀ × Unit → ℂ))
      (S' : (Fin (m + 1) → InfinitePlace E₀ × Unit → ℂ) → (InfinitePlace E × Unit → ℂ)),
      (∀ c c', r (c + c') = r c + r c') ∧ (∀ c c', r (c * c') = r c * r c') ∧
      (∀ z, S' (fun j ↦ T j z) = z) ∧
      (∀ v i, T i (S' v) = ∑ j, cmActionFock E₀ Unit (r 1 i j) (v j)) ∧
      (∀ c z i, T i (cmActionFock E Unit c z) = ∑ j, cmActionFock E₀ Unit (r c i j) (T j z)) ∧
      ∀ z, z ∈ realLattice E Unit ↔ ∀ j, T j z ∈ Λ₀ :=
  exists_serreTensor_data_of_embeddings (E₀ := E₀) (E := E)
    (fun q : InfinitePlace E₀ × Unit ↦ Φ q.1)
    (fun q ↦ ((scaleIdele E₀ : 𝔸 E₀).1 q.1)⁻¹)
    (fun q ↦ inv_ne_zero (scaleIdele_fst_ne_zero q.1))
    (fun w ↦ (w.comap (algebraMap E₀ E), ())) hΦ h_int Λ₀ fun z ↦ by
      rw [hΛ₀]
      refine exists_congr fun γ ↦ ?_
      have h : (realImage fun _ : Unit ↦ (γ : E₀)) =
          fun q : InfinitePlace E₀ × Unit ↦ ((scaleIdele E₀ : 𝔸 E₀).1 q.1)⁻¹ * Φ q.1 (γ : E₀) := by
        funext q
        rw [realImage_apply, div_eq_inv_mul]
      rw [h]

end WeilBottom

end New
