import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Algebra.Basic

/-!
# The cyclicity of a lattice modulo an ideal under rescaling and under base change

A lattice `𝓛 ⊆ K^ι` over a ring `O`, with operators acting coordinatewise by `act a i ∈ K`, is
*cyclic modulo* an ideal `Q` of `O` if `∃ m ∈ 𝓛, 𝓛 ≤ span_O {act a · m} ⊔ Q • 𝓛` (the hypothesis
`h_cyc` of `New.Colmez.relIndex_coordLattice_sq_of_cyclic`).

* `exists_generator_of_scale`: if `𝓛₂ = {c | β · c ∈ 𝓛₁}` for scalars `β i ≠ 0` (the Lie lattice
  in a chart rescaled coordinatewise, as for a primitive chart), cyclicity of `𝓛₁` modulo `Q`
  gives that of `𝓛₂`.
* `exists_generator_of_baseChange`: if `𝓛′` is the `O′`-span of the image of `𝓛` in `K′^ι` (the Lie
  lattice of a base change), and `Q′` is an ideal of `O′` over `Q`, cyclicity of `𝓛` modulo `Q`
  gives that of `𝓛′` modulo `Q′`.
-/

namespace New.Colmez

variable {A O K ι : Type*} [CommRing O] [Field K] [Algebra O K]

/-- **Cyclicity modulo an ideal is invariant under a coordinatewise rescaling of the lattice.** -/
theorem exists_generator_of_scale (act : A → ι → K) (𝓛₁ 𝓛₂ : Submodule O (ι → K)) (β : ι → K)
    (hβ : ∀ i, β i ≠ 0) (h₂ : ∀ c : ι → K, c ∈ 𝓛₂ ↔ (fun i ↦ β i * c i) ∈ 𝓛₁) (Q : Ideal O)
    (h : ∃ m ∈ 𝓛₁, 𝓛₁ ≤ Submodule.span O (Set.range fun a : A ↦ fun i ↦ act a i * m i) ⊔ Q • 𝓛₁) :
    ∃ m ∈ 𝓛₂, 𝓛₂ ≤ Submodule.span O (Set.range fun a : A ↦ fun i ↦ act a i * m i) ⊔ Q • 𝓛₂ := by
  obtain ⟨m₁, hm₁, hle⟩ := h
  -- multiplication by `β⁻¹`, an `O`-linear map
  let σ : (ι → K) →ₗ[O] (ι → K) :=
    { toFun := fun c i ↦ (β i)⁻¹ * c i
      map_add' := fun c c' ↦ funext fun i ↦ mul_add _ _ _
      map_smul' := fun r c ↦ funext fun i ↦ by
        change (β i)⁻¹ * (r • c i) = r • ((β i)⁻¹ * c i)
        rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm] }
  have hσβ (c : ι → K) : σ (fun i ↦ β i * c i) = c := funext fun i ↦ by
    change (β i)⁻¹ * (β i * c i) = c i
    rw [inv_mul_cancel_left₀ (hβ i)]
  have hβσ (c : ι → K) : (fun i ↦ β i * σ c i) = c := funext fun i ↦ by
    change β i * ((β i)⁻¹ * c i) = c i
    rw [mul_inv_cancel_left₀ (hβ i)]
  have hσ_mem {c : ι → K} (hc : c ∈ 𝓛₁) : σ c ∈ 𝓛₂ := (h₂ _).2 (by rw [hβσ]; exact hc)
  refine ⟨σ m₁, hσ_mem hm₁, fun c hc ↦ ?_⟩
  have hc₁ : (fun i ↦ β i * c i) ∈ 𝓛₁ := (h₂ c).1 hc
  have h_map := Submodule.mem_map_of_mem (f := σ) (hle hc₁)
  rw [hσβ, Submodule.map_sup, Submodule.map_span, Submodule.map_smul''] at h_map
  have h1 : Submodule.span O (σ '' Set.range fun a : A ↦ fun i ↦ act a i * m₁ i) ≤
      Submodule.span O (Set.range fun a : A ↦ fun i ↦ act a i * σ m₁ i) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    refine ⟨a, funext fun i ↦ ?_⟩
    change act a i * ((β i)⁻¹ * m₁ i) = (β i)⁻¹ * (act a i * m₁ i)
    rw [mul_left_comm]
  have h2 : Q • Submodule.map σ 𝓛₁ ≤ Q • 𝓛₂ := by
    refine Submodule.smul_mono (le_refl Q) ?_
    rintro _ ⟨c', hc', rfl⟩
    exact hσ_mem hc'
  exact sup_le_sup h1 h2 h_map

variable {O' K' : Type*} [CommRing O'] [Field K'] [Algebra O' K'] [Algebra O O']

/-- **Cyclicity modulo an ideal passes to the span of the image over a larger ring.** -/
theorem exists_generator_of_baseChange (φ : K →+* K')
    (hφ : ∀ r : O, φ (algebraMap O K r) = algebraMap O' K' (algebraMap O O' r))
    (act : A → ι → K) (𝓛 : Submodule O (ι → K)) (𝓛' : Submodule O' (ι → K'))
    (h𝓛' : 𝓛' = Submodule.span O' ((fun c : ι → K ↦ φ ∘ c) '' (𝓛 : Set (ι → K))))
    (Q' : Ideal O')
    (h : ∃ m ∈ 𝓛, 𝓛 ≤ Submodule.span O (Set.range fun a : A ↦ fun i ↦ act a i * m i) ⊔
      (Ideal.comap (algebraMap O O') Q') • 𝓛) :
    ∃ m ∈ 𝓛', 𝓛' ≤ Submodule.span O' (Set.range fun a : A ↦ fun i ↦ φ (act a i) * m i) ⊔
      Q' • 𝓛' := by
  obtain ⟨m, hm, hle⟩ := h
  have h_img {c : ι → K} (hc : c ∈ 𝓛) : φ ∘ c ∈ 𝓛' := by
    rw [h𝓛']
    exact Submodule.subset_span ⟨c, hc, rfl⟩
  have h_smul (r : O) (c : ι → K) : φ ∘ (r • c) = algebraMap O O' r • (φ ∘ c) := funext fun i ↦ by
    change φ (r • c i) = algebraMap O O' r • φ (c i)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hφ]
  have h_add (c c' : ι → K) : φ ∘ (c + c') = φ ∘ c + φ ∘ c' := funext fun i ↦ map_add φ _ _
  have h_zero : φ ∘ (0 : ι → K) = 0 := funext fun i ↦ map_zero φ
  -- the image of the span of the translates of `m`
  have h_span : ∀ y ∈ Submodule.span O (Set.range fun a : A ↦ fun i ↦ act a i * m i),
      φ ∘ y ∈ Submodule.span O' (Set.range fun a : A ↦ fun i ↦ φ (act a i) * (φ ∘ m) i) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      refine Submodule.subset_span ⟨a, funext fun i ↦ ?_⟩
      change φ (act a i) * φ (m i) = φ (act a i * m i)
      rw [map_mul]
    | zero =>
      rw [h_zero]
      exact zero_mem _
    | add y y' _ _ h h' =>
      rw [h_add]
      exact add_mem h h'
    | smul r y _ h =>
      rw [h_smul]
      exact Submodule.smul_mem _ _ h
  -- the image of `Q • 𝓛`
  have h_Q : ∀ z ∈ (Ideal.comap (algebraMap O O') Q') • 𝓛, φ ∘ z ∈ Q' • 𝓛' := by
    intro z hz
    refine Submodule.smul_induction_on hz (fun q hq l hl ↦ ?_) fun y y' h h' ↦ ?_
    · rw [h_smul]
      exact Submodule.smul_mem_smul hq (h_img hl)
    · rw [h_add]
      exact add_mem h h'
  refine ⟨φ ∘ m, h_img hm, ?_⟩
  rw [h𝓛']
  refine Submodule.span_le.2 ?_
  rintro _ ⟨c, hc, rfl⟩
  rw [← h𝓛']
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hle hc)
  change φ ∘ (y + z) ∈ _
  rw [h_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (h_span y hy))
    (Submodule.mem_sup_right (h_Q z hz))

end New.Colmez
