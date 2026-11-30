import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# An endomorphism with a cyclic covector has a cyclic vector

Let `T` be an endomorphism of a finite-dimensional vector space `V` over a field `k`. If the dual
space is spanned by the covectors `ξ ∘ T^j` for some `ξ` (the transpose of `T` has a cyclic
vector), then `V` is spanned by the vectors `T^j v` for some `v`
(`New.Colmez.exists_cyclic_of_dual_cyclic`).

Proof (Hankel matrix). With `d = dim V`, the covectors `b_j = ξ ∘ T^j`, `j < d`, are a basis of
the dual (Cayley–Hamilton: `span_pow_apply_le_span_fin`). Let `v` be the vector with
`b_j(v) = 0` for `j < d − 1` and `b_{d−1}(v) = 1`. Then `b_j(T^i v) = b_{i+j}(v)` is `0` for
`i + j < d − 1` and `1` for `i + j = d − 1`, so the vectors `T^i v`, `i < d`, are linearly
independent.

Used for the Lie algebra of an abelian scheme with complex multiplication: Raynaud's presentation
of the cotangent space of the kernel of a prime gives a cyclic cotangent space; this lemma passes
to the tangent space.
-/

noncomputable section

namespace New.Colmez

open Module Polynomial

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- **Cayley–Hamilton for orbits**: every `S^j w` lies in the span of the `S^i w` with
`i < dim`. -/
theorem pow_apply_mem_span_fin (S : End k V) (w : V) (j : ℕ) :
    (S ^ j) w ∈ Submodule.span k (Set.range fun i : Fin (finrank k V) ↦ (S ^ (i : ℕ)) w) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j < finrank k V
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · rw [not_lt] at hj
      -- `S^d = -∑_{i<d} c_i S^i` by Cayley–Hamilton
      have h_monic : S.charpoly.Monic := S.charpoly_monic
      have h_deg : S.charpoly.natDegree = finrank k V := S.charpoly_natDegree
      have h_ch : aeval S S.charpoly = 0 := S.aeval_self_charpoly
      rw [h_monic.as_sum, h_deg, map_add, map_pow, aeval_X, map_sum] at h_ch
      have h_top : S ^ finrank k V =
          -∑ i ∈ Finset.range (finrank k V), aeval S (C (S.charpoly.coeff i) * X ^ i) :=
        eq_neg_of_add_eq_zero_left h_ch
      have h_eq : (S ^ j) w = -∑ i ∈ Finset.range (finrank k V),
          S.charpoly.coeff i • (S ^ (j - finrank k V + i)) w := by
        conv_lhs => rw [← Nat.sub_add_cancel hj, pow_add, h_top]
        rw [mul_neg, LinearMap.neg_apply, Finset.mul_sum, LinearMap.sum_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, aeval_C, map_pow, aeval_X, Module.algebraMap_end_eq_smul_id]
        simp only [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
        rw [← mul_apply_eq_comp, ← pow_add]
      rw [h_eq]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_)
      exact ih _ (by have := Finset.mem_range.1 hi; omega)

/-- If the orbit of `w` under `S` spans the space, the first `dim` vectors of the orbit do. -/
theorem span_fin_pow_apply_eq_top (S : End k V) (w : V)
    (h : Submodule.span k (Set.range fun j : ℕ ↦ (S ^ j) w) = ⊤) :
    Submodule.span k (Set.range fun i : Fin (finrank k V) ↦ (S ^ (i : ℕ)) w) = ⊤ := by
  rw [eq_top_iff, ← h]
  apply Submodule.span_le.2
  rintro _ ⟨j, rfl⟩
  exact pow_apply_mem_span_fin S w j

/-- **An endomorphism whose transpose has a cyclic vector has a cyclic vector.** -/
theorem exists_cyclic_of_dual_cyclic (T : End k V) (ξ : Dual k V)
    (hξ : Submodule.span k (Set.range fun j : ℕ ↦ ξ ∘ₗ T ^ j) = ⊤) :
    ∃ v : V, Submodule.span k (Set.range fun j : ℕ ↦ (T ^ j) v) = ⊤ := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, finrank k V = d := ⟨_, rfl⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · -- the zero space
    have : Subsingleton V := Module.finrank_zero_iff.1 hd
    exact ⟨0, Subsingleton.elim _ _⟩
  -- the covectors `ξ ∘ T^j`, `j < d`, are a basis of the dual
  have h_dual_dim : finrank k (Dual k V) = d := by rw [Subspace.dual_finrank_eq, hd]
  have h_pow (j : ℕ) : (T.dualMap ^ j) ξ = ξ ∘ₗ T ^ j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ]
      rfl
  have h_span : Submodule.span k (Set.range fun i : Fin d ↦ ξ ∘ₗ T ^ (i : ℕ)) = ⊤ := by
    have h1 : Submodule.span k (Set.range fun j : ℕ ↦ (T.dualMap ^ j) ξ) = ⊤ := by
      simp_rw [h_pow]
      exact hξ
    have h2 := span_fin_pow_apply_eq_top T.dualMap ξ h1
    rw [h_dual_dim] at h2
    simp_rw [h_pow] at h2
    exact h2
  let B : Basis (Fin d) k (Dual k V) :=
    basisOfTopLeSpanOfCardEqFinrank (fun i : Fin d ↦ ξ ∘ₗ T ^ (i : ℕ)) h_span.ge
      (by rw [Fintype.card_fin, h_dual_dim])
  have hB (i : Fin d) : B i = ξ ∘ₗ T ^ (i : ℕ) := by
    simp only [B, coe_basisOfTopLeSpanOfCardEqFinrank]
  -- the vector dual to the last covector
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd_pos Nat.one_pos⟩
  let v : V := (Module.evalEquiv k V).symm (B.dualBasis last)
  have hv (j : Fin d) : ξ ((T ^ (j : ℕ)) v) = if j = last then 1 else 0 := by
    have h1 : B.dualBasis last (B j) = if j = last then 1 else 0 := by
      rw [Basis.dualBasis_apply_self]
    have h2 : B.dualBasis last (B j) = B j v := by
      have h3 : Module.evalEquiv k V v = B.dualBasis last := LinearEquiv.apply_symm_apply _ _
      rw [← h3]
      rfl
    rw [← h1, h2, hB]
    rfl
  have hv_last : ξ ((T ^ (d - 1)) v) = 1 := by
    have h := hv last
    simpa using h
  have hv_lt (j : ℕ) (hj : j < d - 1) : ξ ((T ^ j) v) = 0 := by
    have h := hv ⟨j, by omega⟩
    have hne : (⟨j, by omega⟩ : Fin d) ≠ last := fun h' ↦ by
      have := congrArg Fin.val h'
      simp only [last] at this
      omega
    simpa [hne] using h
  -- the vectors `T^i v`, `i < d`, are linearly independent
  have h_li : LinearIndependent k fun i : Fin d ↦ (T ^ (i : ℕ)) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- `c (d - 1 - j) = 0` by induction on `j`
    have h_ind : ∀ j : ℕ, ∀ hj : j < d, c ⟨d - 1 - j, by omega⟩ = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj
        have h_app := congrArg (fun x ↦ ξ ((T ^ j) x)) hc
        simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h_app
        rw [Finset.sum_eq_single ⟨d - 1 - j, by omega⟩] at h_app
        · have h_one : ξ ((T ^ j) ((T ^ (d - 1 - j)) v)) = 1 := by
            rw [← mul_apply_eq_comp, ← pow_add, show j + (d - 1 - j) = d - 1 by omega]
            exact hv_last
          rw [h_one, mul_one] at h_app
          exact h_app
        · intro i _ hi
          rcases lt_or_gt_of_ne (fun h ↦ hi (Fin.ext h) : (i : ℕ) ≠ d - 1 - j) with h_lt | h_gt
          · -- `i + j < d - 1`: the covector vanishes
            have h_zero : ξ ((T ^ j) ((T ^ (i : ℕ)) v)) = 0 := by
              rw [← mul_apply_eq_comp, ← pow_add]
              exact hv_lt _ (by omega)
            rw [h_zero, mul_zero]
          · -- `i > d - 1 - j`: the coefficient vanishes by induction
            have h_ci : c i = 0 := by
              have h := ih (d - 1 - i) (by omega) (by omega)
              have h_eq : (⟨d - 1 - (d - 1 - i), by omega⟩ : Fin d) = i :=
                Fin.ext (by have := i.2; simp only; omega)
              rwa [h_eq] at h
            rw [h_ci, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
    intro i
    have h := h_ind (d - 1 - i) (by omega)
    have h_eq : (⟨d - 1 - (d - 1 - i), by omega⟩ : Fin d) = i :=
      Fin.ext (by have := i.2; simp only; omega)
    rwa [h_eq] at h
  refine ⟨v, ?_⟩
  have h_top : Submodule.span k (Set.range fun i : Fin d ↦ (T ^ (i : ℕ)) v) = ⊤ :=
    h_li.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hd])
  rw [eq_top_iff, ← h_top]
  apply Submodule.span_le.2
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨(i : ℕ), rfl⟩

end New.Colmez
