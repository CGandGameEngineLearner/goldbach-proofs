import New.Colmez.RestrictedTensorRep
import New.Colmez.LocalWeilGL2Unramified
import New.Colmez.RealWeilGL2
import New.Colmez.AdelicDensity
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# The Weil representation of `GL₂(𝔸_K)` on the restricted tensor product

For a totally real number field `K` and an *adelic Weil datum* `𝒟` — a local Weil datum at every
finite place (`WeilDatum K w n`), unramified at all but finitely many places, and a positive
definite real datum at every real place — the local Weil representations

* `WeilDatum.simRepGL : GL₂(K_w) →* End (simSpace K w n)` (finite places),
* `RealWeilDatum.simRepGL : GL₂(ℝ) →* End (simSpace)` (real places)

assemble into **one homomorphism**

`AdelicWeilDatum.weilRep 𝒟 : GL (Fin 2) (AdeleRing (𝓞 K) K) →* Module.End ℂ 𝒟.schwartz`

on the restricted tensor product `𝒟.schwartz` of the local spaces with respect to the standard
functions `1_{O_w^n}(x) · 1_{O_w^×}(u)`, realised as a space of functions `Φ(x, u)` of the
components `(x_v, u_v)` at all places.  On pure tensors
`r(g) (⊗ φ_v) = ⊗ r_v(g_v) φ_v` (`weilRep_ptVec`).

This is the Weil representation `r` of `GL₂(𝔸)` on `S(V(𝔸) × 𝔸^×)` of Yuan–Zhang §6.1
(YZZ §2.1.3) for a diagonal form of even dimension; the inputs are
`IsUnramified.simRepGL_stdSim` (the standard function is fixed by `GL₂(O_w)`) and the fact that an
element of `GL₂(𝔸)` is in `GL₂(O_w)` at all but finitely many places (`finite_not_integralGL`).
The orthogonal group `GO(V)`, the conditions in `u` and the theta series are not in this file.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix Filter RestrictedTensor

section Integral

variable (K : Type*) [Field K] [NumberField K]

/-- The component at `v` of `g ∈ GL₂(𝔸)` is in `GL₂(O_v)`: integral entries and unit
determinant. -/
def IsIntegralAt (v : HeightOneSpectrum (𝓞 K)) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) : Prop :=
  (∀ i j, (evalFiniteGL K v g).1 i j ∈ LocInt v) ∧
    Valued.v ((GeneralLinearGroup.det (evalFiniteGL K v g) : (LocField v)ˣ) : LocField v) = 1

/-- **An element of `GL₂(𝔸)` is in `GL₂(O_v)` at all but finitely many places.** -/
theorem finite_not_integralGL (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    {v : HeightOneSpectrum (𝓞 K) | ¬ IsIntegralAt K v g}.Finite := by
  classical
  have hB : (⋃ i : Fin 2, ⋃ j : Fin 2,
      ({v : HeightOneSpectrum (𝓞 K) | 1 < Valued.v (evalFinite K v (g.1 i j))} ∪
        {v : HeightOneSpectrum (𝓞 K) | 1 < Valued.v (evalFinite K v (g⁻¹.1 i j))})).Finite :=
    Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦
      (FiniteAdeleRing.finite_valued_one_lt (g.1 i j).2).union
        (FiniteAdeleRing.finite_valued_one_lt (g⁻¹.1 i j).2)
  refine hB.subset fun v hv ↦ ?_
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_lt]
    at hcon
  have hint : ∀ h : GL (Fin 2) (AdeleRing (𝓞 K) K),
      (∀ i j, Valued.v (evalFinite K v (h.1 i j)) ≤ 1) →
      (∀ i j, (evalFiniteGL K v h).1 i j ∈ LocInt v) ∧
        Valued.v ((GeneralLinearGroup.det (evalFiniteGL K v h) : (LocField v)ˣ) : LocField v)
          ≤ 1 := by
    intro h hh
    have h1 : ∀ i j, (evalFiniteGL K v h).1 i j ∈ LocInt v := fun i j ↦ hh i j
    refine ⟨h1, ?_⟩
    have h2 : ((GeneralLinearGroup.det (evalFiniteGL K v h) : (LocField v)ˣ) : LocField v) ∈
        LocInt v := by
      rw [GeneralLinearGroup.val_det_apply, det_fin_two]
      exact sub_mem (mul_mem (h1 0 0) (h1 1 1)) (mul_mem (h1 0 1) (h1 1 0))
    exact h2
  obtain ⟨h1, h2⟩ := hint g fun i j ↦ (hcon i j).1
  obtain ⟨-, h3⟩ := hint g⁻¹ fun i j ↦ (hcon i j).2
  refine hv ⟨h1, le_antisymm h2 ?_⟩
  have hmul : ((GeneralLinearGroup.det (evalFiniteGL K v g) : (LocField v)ˣ) : LocField v) *
      ((GeneralLinearGroup.det (evalFiniteGL K v g⁻¹) : (LocField v)ˣ) : LocField v) = 1 := by
    rw [← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, Units.val_one]
  have h4 := congrArg (Valued.v : LocField v → _) hmul
  rw [map_mul, map_one] at h4
  calc (1 : _) = _ := h4.symm
    _ ≤ _ := mul_le_of_le_one_right' h3

end Integral

variable (K : Type) [Field K] [NumberField K] (n : Type) [Fintype n]

/-- The places of `K`: finite and infinite. -/
abbrev Place : Type := FinPlace K ⊕ InfinitePlace K

/-- The local variable space `V(K_v) × K_v^×` at a place (`K_v = ℝ` at the infinite places of a
totally real field). -/
def placeVar : Place K → Type
  | .inl w => (n → LocField w) × (LocField w)ˣ
  | .inr _ => (n → ℝ) × ℝˣ

/-- The local group `GL₂(K_v)`. -/
def placeGL : Place K → Type
  | .inl w => GL (Fin 2) (LocField w)
  | .inr _ => GL (Fin 2) ℝ

instance placeGL.group : ∀ v : Place K, Group (placeGL K v)
  | .inl w => inferInstanceAs (Group (GL (Fin 2) (LocField w)))
  | .inr _ => inferInstanceAs (Group (GL (Fin 2) ℝ))

/-- The projection `GL₂(𝔸_K) → GL₂(K_v)`; at a real place the completion is identified with
`ℝ`. -/
def placeProj [NumberField.IsTotallyReal K] :
    ∀ v : Place K, GL (Fin 2) (AdeleRing (𝓞 K) K) →* placeGL K v
  | .inl w => evalFiniteGL K w
  | .inr v => (GeneralLinearGroup.map (InfinitePlace.Completion.extensionEmbeddingOfIsReal
      (NumberField.IsTotallyReal.isReal v))).comp (evalInfiniteGL K v)

/-- An adelic Weil datum: local Weil data at all places of a totally real field, unramified at
almost all finite places. -/
structure AdelicWeilDatum where
  /-- the data at the finite places -/
  fin : ∀ w : FinPlace K, WeilDatum K w n
  unram : {w : FinPlace K | ¬ (fin w).IsUnramified}.Finite
  /-- the data at the real places -/
  real : InfinitePlace K → RealWeilDatum n

namespace AdelicWeilDatum

variable {K n} (𝒟 : AdelicWeilDatum K n)

/-- The local space at a place. -/
def space : ∀ v : Place K, Submodule ℂ (placeVar K n v → ℂ)
  | .inl w => simSpace K w n
  | .inr v => (𝒟.real v).simSpace

/-- The distinguished vector at a place: the standard function at a finite place (at the
finitely many infinite places the choice is immaterial). -/
def std : ∀ v : Place K, 𝒟.space v
  | .inl w => stdSim K w n
  | .inr _ => 0

/-- The local Weil representation at a place. -/
def locRep : ∀ v : Place K, placeGL K v →* Module.End ℂ (𝒟.space v)
  | .inl w => (𝒟.fin w).simRepGL
  | .inr v => (𝒟.real v).simRepGL

/-- The space `S(V(𝔸) × 𝔸^×)`: the restricted tensor product of the local spaces. -/
abbrev schwartz : Submodule ℂ ((∀ v : Place K, placeVar K n v) → ℂ) :=
  globalSpace 𝒟.space 𝒟.std

variable [NumberField.IsTotallyReal K]

/-- Every element of `GL₂(𝔸)` fixes the distinguished vector at all but finitely many places. -/
theorem finite_moved (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    {v : Place K | 𝒟.locRep v (placeProj K v g) (𝒟.std v) ≠ 𝒟.std v}.Finite := by
  refine ((𝒟.unram.union (finite_not_integralGL K g)).image Sum.inl).subset ?_
  rintro (w | v) hv
  · refine ⟨w, ?_, rfl⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
    exact hv (hcon.1.simRepGL_stdSim _ hcon.2.1 hcon.2.2)
  · exact absurd (map_zero _) hv

/-- **The Weil representation of `GL₂(𝔸_K)`** on the restricted tensor product of the local
spaces. -/
def weilRep : GL (Fin 2) (AdeleRing (𝓞 K) K) →* Module.End ℂ 𝒟.schwartz :=
  restrictedRep (placeProj K) 𝒟.locRep 𝒟.finite_moved

/-- The Weil representation of `GL₂(𝔸_K)` acts factor by factor on pure tensors:
`r(g) (⊗ φ_v) = ⊗ r_v(g_v) φ_v`. -/
theorem weilRep_ptVec (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) {φ : ∀ v, 𝒟.space v}
    (hφ : ∀ᶠ v in cofinite, φ v = 𝒟.std v) :
    𝒟.weilRep g (ptVec hφ) =
      ptVec (eventually_rep (placeProj K) 𝒟.locRep 𝒟.finite_moved g hφ) :=
  restrictedRep_ptVec _ _ _ g hφ

end AdelicWeilDatum

end ERH.Colmez
