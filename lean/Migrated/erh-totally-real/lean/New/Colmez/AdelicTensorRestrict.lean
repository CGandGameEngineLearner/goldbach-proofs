import New.Colmez.LocalWeilTensorGL
import New.Colmez.RealStandardValue
import New.Colmez.AdelicTheta

/-!
# The adelic Weil representation of an orthogonal sum, restricted to the first summand

Yuan–Zhang, *On the averaged Colmez conjecture*, §6.2: the comparison of `r_V(g) φ (x, u)` and
`r_{V₁}(g) φ (x, u)` for `x ∈ V₁ ⊂ V = V₁ ⊕ V₂`, place by place, and its product over the places
at a rational point.

* `RestrictedTensor.pureTensor_eq_finprod_mul`: if the factors of two pure tensors differ by
  scalars `c v` (almost all `1`), the pure tensors differ by `∏ᶠ v, c v`;
* `WeilDatum.simRepGL_stdSim_sum_restrict`: at a finite place with `V₂` unramified, for the
  standard functions, `r_V(g) φ⁰ ((x, 0), u) = ε_{V₂}(g) δ_w(g)^{m₂} r_{V₁}(g) φ⁰ (x, u)` for
  every `u` (both sides vanish unless `u / det g` is a unit);
* **`AdelicWeilDatum.weilRep_ptVec_sum_restrict`**: for adelic data `𝒟₁`, `𝒟₂`, pure tensors
  `Φ = ⊗ φ_v` on `V = V₁ ⊕ V₂` and `Φ₁ = ⊗ φ₁_v` on `V₁`, `g ∈ GL₂(𝔸)`, `x ∈ V₁(K)`, `u ∈ K^×`:
  if `r_V(g_v) φ_v ((x, 0), u) = c_v · r_{V₁}(g_v) φ₁_v (x, u)` at every place, with almost all
  `c_v = 1`, then `r_V(g) Φ ((x, 0), u) = (∏ᶠ v, c_v) · r_{V₁}(g) Φ₁ (x, u)`.

Consumer: the approximation (6.2.1) of a pseudo-theta series (`PseudoThetaSeries.lean`).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField Matrix Filter Complex Function

namespace RestrictedTensor

open scoped Classical in
/-- If the factors of two pure tensors, at the points `x'` and `x`, differ by scalars `c v`
(almost all equal to `1`), the pure tensors differ by the product of the `c v`. The index spaces
of the two tensors may be different. -/
lemma pureTensor_eq_finprod_mul {ι : Type*} {X X' : ι → Type*} {φ : ∀ v, X v → ℂ}
    {φ' : ∀ v, X' v → ℂ} {x : ∀ v, X v} {x' : ∀ v, X' v} (c : ι → ℂ)
    (h : ∀ v, φ' v (x' v) = c v * φ v (x v)) (hc : (mulSupport c).Finite) :
    pureTensor φ' x' = (∏ᶠ v, c v) * pureTensor φ x := by
  unfold pureTensor
  have hfun : (fun v ↦ φ' v (x' v)) = fun v ↦ c v * φ v (x v) := funext h
  by_cases hf : (mulSupport fun v ↦ φ v (x v)).Finite
  · have hf' : (mulSupport fun v ↦ φ' v (x' v)).Finite := by
      rw [hfun]
      exact (hc.union hf).subset (mulSupport_mul c fun v ↦ φ v (x v))
    simp only [hf, hf', ↓reduceIte]
    rw [hfun, finprod_mul_distrib hc hf]
  · have hf' : ¬ (mulSupport fun v ↦ φ' v (x' v)).Finite := fun hf' ↦ hf <| by
      refine (hc.union hf').subset fun v hv ↦ ?_
      by_cases hcv : c v = 1
      · right
        rw [mem_mulSupport, h v, hcv, one_mul]
        exact hv
      · left
        exact hcv
    simp only [hf, hf', ↓reduceIte, mul_zero]

end RestrictedTensor

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n n' : Type*} [Fintype n]
  [Fintype n']

/-- The standard function of an orthogonal sum is the tensor product of the standard
functions. -/
lemma stdSim_sum : stdSim K w (n ⊕ n') = tsim (stdSim K w n) (stdSim K w n') := by
  classical
  refine Subtype.ext (funext fun p ↦ ?_)
  change (if Valued.v (p.2 : LocField w) = 1 then stdSchwartz K w (n ⊕ n') p.1 else 0) =
    (if Valued.v (p.2 : LocField w) = 1 then stdSchwartz K w n (fun i ↦ p.1 (Sum.inl i)) else 0) *
      (if Valued.v (p.2 : LocField w) = 1 then stdSchwartz K w n' (fun j ↦ p.1 (Sum.inr j))
        else 0)
  by_cases hu : Valued.v (p.2 : LocField w) = 1
  · simp only [hu, ↓reduceIte]
    rw [stdSchwartz_apply, stdSchwartz_apply, stdSchwartz_apply]
    by_cases h1 : ∀ i, p.1 (Sum.inl i) ∈ LocInt w
    · by_cases h2 : ∀ j, p.1 (Sum.inr j) ∈ LocInt w
      · have h12 : ∀ k, p.1 k ∈ LocInt w := fun k ↦ by
          rcases k with i | j
          · exact h1 i
          · exact h2 j
        simp [h1, h2, h12]
      · simp [h2]
    · simp [h1]
  · simp [hu]

variable (D : WeilDatum K w n) (D' : WeilDatum K w n') (h : D'.d = D.d)

/-- `r(g) φ⁰ (x, u) = 0` unless `u / det g` is a unit. -/
lemma simRepGL_stdSim_apply_of_not_unit (g : GL (Fin 2) (LocField w)) (x : n → LocField w)
    {u : (LocField w)ˣ}
    (hu : ¬ Valued.v ((((GeneralLinearGroup.det g)⁻¹ * u : (LocField w)ˣ)) : LocField w) = 1) :
    (D.simRepGL g (stdSim K w n) : (n → LocField w) × (LocField w)ˣ → ℂ) (x, u) = 0 := by
  rw [simRepGL_apply]
  change ((D.scale u).weilRep (gl2ToSL g)
    (simSlice (D.RD (GeneralLinearGroup.det g) (stdSim K w n)) u) : (n → LocField w) → ℂ) x = 0
  rw [slice_RD, simSlice_stdSim_of_not_unit hu, smul_zero, map_zero]
  rfl

/-- **Yuan–Zhang (6.2.1) at an unramified finite place, for the standard functions**: for
`V = V₁ ⊕ V₂` with `V₂` unramified, `g ∈ GL₂(K_w)`, `x ∈ V₁` and every `u ∈ K_w^×`,
`r_V(g) φ⁰_V ((x, 0), u) = ε_{V₂}(g) δ_w(g)^{m₂} · r_{V₁}(g) φ⁰_{V₁} (x, u)`. -/
theorem simRepGL_stdSim_sum_restrict (hD' : D'.IsUnramified) (g : GL (Fin 2) (LocField w))
    (x : n → LocField w) (u : (LocField w)ˣ) :
    ((D.sum D' h).simRepGL g (stdSim K w (n ⊕ n')) :
        (n ⊕ n' → LocField w) × (LocField w)ˣ → ℂ) (Sum.elim x 0, u) =
      D'.unramSign g * ((nonarchDelta g.1 : ℝ) : ℂ) ^ D'.m *
        (D.simRepGL g (stdSim K w n) : (n → LocField w) × (LocField w)ˣ → ℂ) (x, u) := by
  rw [stdSim_sum, simRepGL_tsim_stdSim_restrict D D' h hD']
  by_cases hu :
      Valued.v ((((GeneralLinearGroup.det g)⁻¹ * u : (LocField w)ˣ)) : LocField w) = 1
  · rw [ite_eq_left hu]
  · rw [ite_eq_right hu, D.simRepGL_stdSim_apply_of_not_unit g x hu, zero_mul, mul_zero]

end WeilDatum

namespace AdelicWeilDatum

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K] {n₁ n₂ : Type}
  [Fintype n₁] [Fintype n₂] (𝒟₁ : AdelicWeilDatum K n₁) (𝒟₂ : AdelicWeilDatum K n₂)
  (hd : ∀ w, (𝒟₂.fin w).d = (𝒟₁.fin w).d)

/-- **The adelic Weil representation of `V = V₁ ⊕ V₂` at a rational point of `V₁`**: if at
every place `r_V(g_v) φ_v ((x, 0), u) = c_v · r_{V₁}(g_v) φ₁_v (x, u)`, with almost all `c_v = 1`,
then `r_V(g) (⊗ φ_v) ((x, 0), u) = (∏ᶠ v, c_v) · r_{V₁}(g) (⊗ φ₁_v) (x, u)`. -/
theorem weilRep_ptVec_sum_restrict (g : GL (Fin 2) (AdeleRing (𝓞 K) K))
    {φ : ∀ v, (𝒟₁.sum 𝒟₂ hd).space v} (hφ : ∀ᶠ v in cofinite, φ v = (𝒟₁.sum 𝒟₂ hd).std v)
    {φ₁ : ∀ v, 𝒟₁.space v} (hφ₁ : ∀ᶠ v in cofinite, φ₁ v = 𝒟₁.std v)
    (x : n₁ → K) (u : Kˣ) (c : Place K → ℂ) (hc : (mulSupport c).Finite)
    (hloc : ∀ v : Place K,
      ((𝒟₁.sum 𝒟₂ hd).locRep v (placeProj K v g) (φ v) : placeVar K (n₁ ⊕ n₂) v → ℂ)
          (ratPoint (Sum.elim x 0) u v) =
        c v * (𝒟₁.locRep v (placeProj K v g) (φ₁ v) : placeVar K n₁ v → ℂ) (ratPoint x u v)) :
    ((𝒟₁.sum 𝒟₂ hd).weilRep g (RestrictedTensor.ptVec hφ) :
        (∀ v : Place K, placeVar K (n₁ ⊕ n₂) v) → ℂ) (ratPoint (Sum.elim x 0) u) =
      (∏ᶠ v, c v) * (𝒟₁.weilRep g (RestrictedTensor.ptVec hφ₁) :
        (∀ v : Place K, placeVar K n₁ v) → ℂ) (ratPoint x u) := by
  rw [weilRep_ptVec, weilRep_ptVec]
  exact RestrictedTensor.pureTensor_eq_finprod_mul c hloc hc

end AdelicWeilDatum

end ERH.Colmez
