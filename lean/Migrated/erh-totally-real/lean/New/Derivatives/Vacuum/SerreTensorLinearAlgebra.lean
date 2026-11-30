import Lib.Shimura.ComplexTheta.AppellHumbertData

/-!
# The complex space of the image of an idempotent matrix acting on a power of a lattice

Let `Λ₀` be a lattice of full rank in a complex vector space `V₀`, stable under an action `F` of a
ring `O`, and let `r 1` be an idempotent matrix of size `N` over `O`. The image of `r 1` on `Λ₀^N`
is a lattice in the image of `r 1` on `V₀^N`. This file identifies that pair with a given lattice
`Λ'` of full rank in a complex space `V'`, from a complex linear map `S' : V₀^N → V'` that carries
`Λ₀^N` onto `Λ'` and is injective on the image of `r 1` on `Λ₀^N`: there are complex linear maps
`T j : V' → V₀` with `S' ∘ T = id` and `T ∘ S' = r 1`, and `Λ'` is the set of `z` with all `T j z`
in `Λ₀`. No trace form and no embeddings are used: `T` is defined on a `ℤ`-basis of `Λ'`, and its
complex linearity follows from that of `S'`.

This is the linear algebra behind the tensor product of a complex torus `V₀ / Λ₀` with a
projective module, presented as the image of an idempotent matrix
(`New.exists_idempotentKernel_uniformisation`).

## Main definitions and statements

* `New.matSpace F a`: the action of a matrix `a` over `O` on `V₀^N`.
* `New.exists_sections_of_latticeIdempotent`: the maps `T j`.
-/

noncomputable section

namespace New

open Module

section MatSpace

variable {O : Type*} [Ring O] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {N : ℕ}

/-- The action of a square matrix over `O` on the tuples of vectors of a space `V` on which `O`
acts by `F`: the tuple `u` goes to `(∑ j, F (a i j) (u j))_i`. -/
def matSpace (F : O →+* V →L[ℂ] V) (a : Matrix (Fin N) (Fin N) O) :
    (Fin N → V) →ₗ[ℂ] (Fin N → V) :=
  LinearMap.pi fun i ↦ ∑ j, (F (a i j)).toLinearMap ∘ₗ LinearMap.proj j

@[simp]
lemma matSpace_apply (F : O →+* V →L[ℂ] V) (a : Matrix (Fin N) (Fin N) O) (u : Fin N → V)
    (i : Fin N) : matSpace F a u i = ∑ j, F (a i j) (u j) := by
  simp [matSpace, LinearMap.sum_apply]

/-- The action of a product of matrices is the composite of the actions. -/
lemma matSpace_mul (F : O →+* V →L[ℂ] V) (a b : Matrix (Fin N) (Fin N) O) (u : Fin N → V) :
    matSpace F (a * b) u = matSpace F a (matSpace F b u) := by
  funext i
  simp only [matSpace_apply, Matrix.mul_apply, map_sum, map_mul, FunLike.coe_sum,
    Finset.sum_apply]
  exact Finset.sum_comm

/-- A complex scalar is its real part plus `i` times its imaginary part, on a vector. -/
lemma smul_eq_re_add_im_smul (a : ℂ) (z : V) : a • z = a.re • z + a.im • Complex.I • z := by
  match_scalars
  simp

end MatSpace

variable {V₀ V' : Type} [FinComplexSpace V₀] [FinComplexSpace V'] {O R : Type} [Ring O] [Ring R]
  {N : ℕ}

/-- **The complex space of the image of an idempotent matrix on a power of a lattice.** Let `Λ₀`
be a lattice of full rank in `V₀`, stable under the action `F` of `O`, and `Λ'` a lattice of full
rank in `V'`. Let `r : R → M_N(O)` be multiplicative, `S' : V₀^N → V'` complex linear and `F' c`
maps of `V'` with `F' c ∘ S' = S' ∘ r c` and `F' 1 = id`. Suppose `S'` maps `Λ₀^N` onto `Λ'` and
`r 1` kills the elements of `Λ₀^N` killed by `S'`. Then there are complex linear maps
`T j : V' → V₀` with `S' (T z) = z`, `T (S' v) = r 1 · v` and `T (F' c z) = r c · T z`, and `Λ'` is
the set of `z` with all `T j z` in `Λ₀`. -/
theorem exists_sections_of_latticeIdempotent (Λ₀ : Submodule ℤ V₀) [DiscreteTopology Λ₀]
    [IsZLattice ℝ Λ₀]
    (Λ' : Submodule ℤ V') [DiscreteTopology Λ'] [IsZLattice ℝ Λ']
    (F : O →+* V₀ →L[ℂ] V₀) (hFΛ : ∀ (d : O), ∀ z ∈ Λ₀, F d z ∈ Λ₀)
    (r : R → Matrix (Fin N) (Fin N) O) (hr_mul : ∀ c c', r (c * c') = r c * r c')
    (S' : (Fin N → V₀) →ₗ[ℂ] V') (F' : R → V' → V')
    (hF' : ∀ (c : R) (u : Fin N → V₀), F' c (S' u) = S' (matSpace F (r c) u))
    (hF'_one : ∀ z : V', F' 1 z = z)
    (h_mem : ∀ u : Fin N → V₀, (∀ j, u j ∈ Λ₀) → S' u ∈ Λ')
    (h_surj : ∀ z ∈ Λ', ∃ u : Fin N → V₀, (∀ j, u j ∈ Λ₀) ∧ S' u = z)
    (h_inj : ∀ u : Fin N → V₀, (∀ j, u j ∈ Λ₀) → S' u = 0 → matSpace F (r 1) u = 0) :
    ∃ T : Fin N → V' →L[ℂ] V₀, (∀ z : V', S' (fun j ↦ T j z) = z) ∧
      (∀ (v : Fin N → V₀) (i : Fin N), T i (S' v) = ∑ j, F (r 1 i j) (v j)) ∧
      (∀ (c : R) (z : V') (i : Fin N), T i (F' c z) = ∑ j, F (r c i j) (T j z)) ∧
      ∀ z : V', z ∈ Λ' ↔ ∀ j, T j z ∈ Λ₀ := by
  classical
  have hr_idem : r 1 * r 1 = r 1 := by rw [← hr_mul, mul_one]
  have hS_one (u : Fin N → V₀) : S' (matSpace F (r 1) u) = S' u := by rw [← hF', hF'_one]
  have h_matΛ (c : R) (u : Fin N → V₀) (hu : ∀ j, u j ∈ Λ₀) (i : Fin N) :
      matSpace F (r c) u i ∈ Λ₀ := by
    rw [matSpace_apply]
    exact Submodule.sum_mem _ fun j _ ↦ hFΛ _ _ (hu j)
  -- a `ℤ`-basis of `Λ'`, which is a real basis of `V'`, and lifts of its vectors
  have h_free : Free ℤ Λ' := ZLattice.module_free ℝ Λ'
  let b := Free.chooseBasis ℤ Λ'
  let B := b.ofZLatticeBasis ℝ Λ'
  have hB (k : Free.ChooseBasisIndex ℤ Λ') : B k ∈ Λ' := by
    rw [Basis.ofZLatticeBasis_apply]
    exact (b k).2
  choose lam hlam_mem hlam using fun k ↦ h_surj (B k) (hB k)
  let μ := fun k ↦ matSpace F (r 1) (lam k)
  have hμ_mem (k : Free.ChooseBasisIndex ℤ Λ') (j : Fin N) : μ k j ∈ Λ₀ :=
    h_matΛ 1 _ (hlam_mem k) j
  have hSμ (k : Free.ChooseBasisIndex ℤ Λ') : S' (μ k) = B k := by rw [hS_one, hlam]
  have haμ (k : Free.ChooseBasisIndex ℤ Λ') : matSpace F (r 1) (μ k) = μ k := by
    change matSpace F (r 1) (matSpace F (r 1) (lam k)) = matSpace F (r 1) (lam k)
    rw [← matSpace_mul, hr_idem]
  let Tr : V' →ₗ[ℝ] (Fin N → V₀) := B.constr ℝ μ
  have hTr (k : Free.ChooseBasisIndex ℤ Λ') : Tr (B k) = μ k := B.constr_basis ℝ μ k
  have hST (z : V') : S' (Tr z) = z := by
    have h : (S'.restrictScalars ℝ) ∘ₗ Tr = LinearMap.id := B.ext fun k ↦ by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hTr, hSμ,
        LinearMap.id_apply]
    exact congr($h z)
  have haT (z : V') : matSpace F (r 1) (Tr z) = Tr z := by
    have h : ((matSpace F (r 1)).restrictScalars ℝ) ∘ₗ Tr = Tr := B.ext fun k ↦ by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hTr, haμ]
    exact congr($h z)
  -- `Tr` maps `Λ'` into `Λ₀^N`
  let Λ₀N : Submodule ℤ (Fin N → V₀) := Submodule.pi Set.univ fun _ ↦ Λ₀
  have hΛ₀N (u : Fin N → V₀) : u ∈ Λ₀N ↔ ∀ j, u j ∈ Λ₀ := by simp [Λ₀N]
  have hTΛ (z : V') (hz : z ∈ Λ') (j : Fin N) : Tr z j ∈ Λ₀ := by
    have h_le : Λ' ≤ Λ₀N.comap (Tr.restrictScalars ℤ) := by
      conv_lhs => rw [← b.ofZLatticeBasis_span ℝ Λ']
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine (hΛ₀N _).2 fun j ↦ ?_
      change Tr (B k) j ∈ Λ₀
      rw [hTr]
      exact hμ_mem k j
    exact (hΛ₀N _).1 (h_le hz) j
  -- `Tr ∘ S'` is the action of `r 1`: on `Λ₀^N` by the injectivity, then by real linearity
  have hTS (u : Fin N → V₀) : Tr (S' u) = matSpace F (r 1) u := by
    have h_lat (u : Fin N → V₀) (hu : ∀ j, u j ∈ Λ₀) : Tr (S' u) = matSpace F (r 1) u := by
      have h1 (j : Fin N) : (Tr (S' u) - u) j ∈ Λ₀ :=
        Λ₀.sub_mem (hTΛ _ (h_mem u hu) j) (hu j)
      have h2 : S' (Tr (S' u) - u) = 0 := by rw [map_sub, hST, sub_self]
      have h3 := h_inj _ h1 h2
      rwa [map_sub, haT, sub_eq_zero] at h3
    have h_eq : Tr ∘ₗ (S'.restrictScalars ℝ) = (matSpace F (r 1)).restrictScalars ℝ := by
      refine LinearMap.pi_ext fun j v ↦ ?_
      have h := LinearMap.eqOn_span (R := ℝ)
        (f := (Tr ∘ₗ S'.restrictScalars ℝ) ∘ₗ LinearMap.single ℝ (fun _ : Fin N ↦ V₀) j)
        (g := ((matSpace F (r 1)).restrictScalars ℝ) ∘ₗ LinearMap.single ℝ (fun _ : Fin N ↦ V₀) j)
        (s := (Λ₀ : Set V₀)) fun v hv ↦
          show Tr (S' (Pi.single j v)) = matSpace F (r 1) (Pi.single j v) from
            h_lat _ fun j' ↦ by
              rw [Pi.single_apply]
              split_ifs
              · exact hv
              · exact Λ₀.zero_mem
      exact h (by rw [IsZLattice.span_top]; trivial)
    exact congr($h_eq u)
  -- complex linearity
  have hT_I (z : V') : Tr (Complex.I • z) = Complex.I • Tr z :=
    calc Tr (Complex.I • z) = Tr (Complex.I • S' (Tr z)) := by rw [hST]
      _ = Tr (S' (Complex.I • Tr z)) := by rw [S'.map_smul]
      _ = Complex.I • Tr z := by rw [hTS, (matSpace F (r 1)).map_smul, haT]
  let Tc : V' →ₗ[ℂ] (Fin N → V₀) :=
    { toFun := Tr
      map_add' := Tr.map_add
      map_smul' := fun c z ↦ by
        rw [smul_eq_re_add_im_smul c z, map_add, map_smul, map_smul, hT_I, RingHom.id_apply,
          smul_eq_re_add_im_smul c (Tr z)] }
  let T : Fin N → V' →L[ℂ] V₀ := fun j ↦ LinearMap.toContinuousLinearMap (LinearMap.proj j ∘ₗ Tc)
  have hT (j : Fin N) (z : V') : T j z = Tr z j := rfl
  have hF'T (c : R) (z : V') : Tr (F' c z) = matSpace F (r c) (Tr z) :=
    calc Tr (F' c z) = Tr (F' c (S' (Tr z))) := by rw [hST]
      _ = matSpace F (r c) (Tr z) := by rw [hF', hTS, ← matSpace_mul, ← hr_mul, one_mul]
  refine ⟨T, fun z ↦ hST z, fun v i ↦ ?_, fun c z i ↦ ?_, fun z ↦ ⟨fun hz j ↦ hTΛ z hz j,
    fun h ↦ ?_⟩⟩
  · rw [hT, hTS, matSpace_apply]
  · rw [hT, hF'T, matSpace_apply]
    rfl
  · have h' := h_mem (Tr z) h
    rwa [hST] at h'

end New
