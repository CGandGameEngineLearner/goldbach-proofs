import Lib.General.NumberTheory.HermitianLattices

/-!
# Full lattices in `K^ι`

Two criteria for an `𝓞 K`-submodule `L` of `ι → K`, `K` a number field:

* if some `d ≠ 0` in `𝓞 K` multiplies `L` into the vectors with integral coordinates, `L` is
  finitely generated (`fg_of_smul_integral`);
* if `L` contains the vectors `d e_i` for some `d ≠ 0`, every frame of `L` has `#ι` vectors
  (`card_eq_of_isFrame_of_single_mem`).

They are used for the Lie lattice of a smooth group scheme over `Spec 𝓞 K`.
-/

noncomputable section

namespace New.Arakelov

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
  (L : Submodule (𝓞 K) (ι → K))

/-- A submodule of `K^ι` that some non-zero `d` multiplies into `𝓞_K^ι` is finitely
generated. -/
theorem fg_of_smul_integral {d : 𝓞 K} (hd : d ≠ 0)
    (h : ∀ c ∈ L, ∀ i, (d : K) * c i ∈ Set.range (algebraMap (𝓞 K) K)) : L.FG := by
  classical
  -- the lattice of integral vectors
  let N : Submodule (𝓞 K) (ι → K) :=
    LinearMap.range ((Algebra.linearMap (𝓞 K) K).compLeft ι)
  have hN : N.FG := by
    simp only [N, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := 𝓞 K) (M := ι → 𝓞 K)).map _
  have : IsNoetherian (𝓞 K) N := isNoetherian_of_fg_of_noetherian N hN
  -- multiplication by `d`
  let μ : (ι → K) →ₗ[𝓞 K] (ι → K) := d • LinearMap.id
  have hμ : Function.Injective μ := fun x y hxy ↦ by
    have hd' : (d : K) ≠ 0 := by simpa using hd
    funext i
    have := congrFun hxy i
    simp only [μ, Algebra.smul_def] at this
    exact mul_left_cancel₀ (show algebraMap (𝓞 K) K d ≠ 0 from hd') this
  have h_le : L.map μ ≤ N := by
    rintro _ ⟨c, hc, rfl⟩
    choose a ha using fun i ↦ h c hc i
    refine ⟨a, funext fun i ↦ ?_⟩
    simp only [μ, LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply,
      Algebra.smul_def, ha i]
    rfl
  have h_fg : (L.map μ).FG := by
    have h1 : (Submodule.comap N.subtype (L.map μ)).FG := IsNoetherian.noetherian _
    have h2 := h1.map N.subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.2 h_le] at h2
  exact Submodule.fg_of_fg_map_injective μ hμ h_fg

omit [NumberField K] in
/-- If a submodule of `K^ι` contains `d e_i` for every `i`, with `d ≠ 0`, each of its frames
has `#ι` vectors. -/
theorem card_eq_of_isFrame_of_single_mem [DecidableEq ι] {d : 𝓞 K} (hd : d ≠ 0)
    (h : ∀ i, Pi.single i (d : K) ∈ L) {r : ℕ} (v : Fin r → ι → K) (hv : IsFrame K L v) :
    r = Fintype.card ι := by
  obtain ⟨-, h_ind, h_span⟩ := hv
  have hd' : (d : K) ≠ 0 := by simpa using hd
  have h_top : ⊤ ≤ Submodule.span K (Set.range v) := by
    rw [← (Pi.basisFun K ι).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : Pi.single i (d : K) ∈ Submodule.span K (Set.range v) := h_span (h i)
    have h2 := Submodule.smul_mem _ (d : K)⁻¹ h1
    have h3 : (d : K)⁻¹ • Pi.single i (d : K) = Pi.basisFun K ι i := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp [hd']
      · simp [hk]
    rwa [h3] at h2
  have hb := Module.finrank_eq_card_basis (Basis.mk h_ind h_top)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hb
  exact hb.symm

end New.Arakelov
