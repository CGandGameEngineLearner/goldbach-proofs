import Lib.Shimura.Uniformisation.HolomorphicFamilies
import New.Spanning.SecondMoment.PositiveType

/-!
# Few translates fill

Let a finite group act unitarily on `T`, let `pr₀` be the projection onto a stable subspace `T₀`,
and let `B : S → T` be linear. Suppose that `pr₀ B` is almost an isometry from below in mean square
and that the second moment of the operators `B* s B` is nearly as small as Cauchy–Schwarz allows.
Then a few translates `s pr₀ B` span almost all of `T₀`. In this file `‖A‖`, written of a linear map
`A`, is its Hilbert–Schmidt norm.

* `New.hilbertSchmidtNorm`, `New.IsNearIsometry`: the Hilbert–Schmidt norm, and the first
  hypothesis.
* `New.isSpread_of_second_moment`: for any subspace `W` of `T₀`, the preimage of `W` under some
  translate `s pr₀ B` is small, in terms of the share of `W` in `T₀` (`New.IsSpread`).
* `New.IsSpread.exists_few_le_finrank_iSup_range`: a logarithm times `dim T₀ / dim S` translates
  span almost all of `T₀`.

## Relation to the literature

Rank bounds from second moments: Welch 1974. Greedy covering with a logarithmic loss: Wolsey, Greedy
algorithm for the submodular set covering problem, 1982.
-/

open Module LinearMap Finset

open scoped InnerProductSpace

namespace New

section Spread

open Submodule

variable {Θ V : Type} [AddCommGroup V] [Module ℂ V]

/-- The maps `B s` spread: for every subspace `F` of `W`, with share `α` of the dimension, the
preimage of `F` under one of them has dimension at most `((1 + α) / 2 + η) dim V`. The share is the
quotient of the two values of `finrank`, so it is `0` if `finrank W = 0`. -/
def IsSpread {W : Type*} [AddCommMonoid W] [Module ℂ W] (B : Θ → V →ₗ[ℂ] W) (η : ℝ) : Prop :=
  ∀ F : Submodule ℂ W, let α : ℝ := finrank ℂ F / finrank ℂ W
  ∃ s : Θ, finrank ℂ (comap (B s) F) ≤ ((1 + α) / 2 + η) * finrank ℂ V

end Spread

section HilbertSchmidt

open Complex

variable {S T T' : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  [NormedAddCommGroup T'] [InnerProductSpace ℂ T'] [FiniteDimensional ℂ T']

/-- The values of a linear map on an orthonormal basis of the source, as one vector of a Hilbert
space. Its inner product is the Hilbert–Schmidt inner product of maps. -/
noncomputable def hilbertSchmidtVector : (S →ₗ[ℂ] T) →ₗ[ℂ] PiLp 2 fun _ : Fin (finrank ℂ S) ↦
  T where
  toFun A := WithLp.toLp 2 fun i ↦ A (stdOrthonormalBasis ℂ S i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Hilbert–Schmidt norm of a linear map. -/
noncomputable def hilbertSchmidtNorm (A : S →ₗ[ℂ] T) : ℝ := ‖hilbertSchmidtVector A‖

omit [FiniteDimensional ℂ T] in
lemma hilbertSchmidtNorm_nonneg (A : S →ₗ[ℂ] T) : 0 ≤ hilbertSchmidtNorm A := norm_nonneg _

/-- The inner product of `hilbertSchmidtVector A` and `hilbertSchmidtVector B`, the vectors of the
values of `A` and `B` on an orthonormal basis, is the trace of `A* B`: the Hilbert–Schmidt inner
product. -/
lemma inner_hilbertSchmidtVector (A B : S →ₗ[ℂ] T) :
    ⟪hilbertSchmidtVector A, hilbertSchmidtVector B⟫_ℂ = trace ℂ S (A.adjoint ∘ₗ B) := by
  rw [trace_eq_sum_inner _ (stdOrthonormalBasis ℂ S), PiLp.inner_apply]
  exact sum_congr rfl fun i _ ↦ (adjoint_inner_right A _ _).symm

lemma hilbertSchmidtNorm_sq_eq_trace (A : S →ₗ[ℂ] T) :
    ((hilbertSchmidtNorm A ^ 2 : ℝ) : ℂ) = trace ℂ S (A.adjoint ∘ₗ A) := by
  simp [← inner_hilbertSchmidtVector, hilbertSchmidtNorm, inner_self_eq_norm_sq_to_K]

omit [FiniteDimensional ℂ T] in
/-- The squared Hilbert–Schmidt norm of `A` is the sum of `‖A (b i)‖ ^ 2` over the vectors `b i` of
any orthonormal basis `b` of `S`. -/
lemma hilbertSchmidtNorm_sq_eq_sum {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ S)
    (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm A ^ 2 = ∑ i : ι, ‖A (b i)‖ ^ 2 := by
  classical
  let b₀ := stdOrthonormalBasis ℂ S
  have h_std : hilbertSchmidtNorm A ^ 2 = ∑ j, ‖A (b₀ j)‖ ^ 2 := by
    rw [hilbertSchmidtNorm, PiLp.norm_sq_eq_of_L2]
    rfl
  apply ofReal_injective
  rw [h_std, ofReal_sum, ofReal_sum]
  have h_sq (x : T) : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
  simp_rw [h_sq]
  have h_exp (j : Fin (finrank ℂ S)) :
      ⟪A (b₀ j), A (b₀ j)⟫_ℂ =
        ∑ i₁ : ι, ∑ i₂ : ι, starRingEnd ℂ ⟪b i₁, b₀ j⟫_ℂ * ⟪b i₂, b₀ j⟫_ℂ *
          ⟪A (b i₁), A (b i₂)⟫_ℂ := by
    conv_lhs => rw [← b.sum_repr' (b₀ j)]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    ring
  simp_rw [h_exp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]
  calc ∑ i₂ : ι, ∑ j : Fin (finrank ℂ S),
          starRingEnd ℂ ⟪b i₁, b₀ j⟫_ℂ * ⟪b i₂, b₀ j⟫_ℂ * ⟪A (b i₁), A (b i₂)⟫_ℂ
      = ∑ i₂ : ι, (∑ j : Fin (finrank ℂ S), ⟪b i₂, b₀ j⟫_ℂ * ⟪b₀ j, b i₁⟫_ℂ) *
          ⟪A (b i₁), A (b i₂)⟫_ℂ := by
        refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [← Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_conj_symm, mul_comm]
    _ = ∑ i₂ : ι, ⟪b i₂, b i₁⟫_ℂ * ⟪A (b i₁), A (b i₂)⟫_ℂ := by
        refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [b₀.sum_inner_mul_inner]
    _ = ⟪A (b i₁), A (b i₁)⟫_ℂ := by
        simp only [orthonormal_iff_ite.1 b.orthonormal, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [FiniteDimensional ℂ T] in
/-- The squared Hilbert–Schmidt norm is the sum of the squared moduli of the matrix entries. -/
lemma hilbertSchmidtNorm_sq_eq_sum_entries {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℂ S) (c : OrthonormalBasis κ ℂ T) (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm A ^ 2 = ∑ j : κ, ∑ i : ι, ‖⟪A (b i), c j⟫_ℂ‖ ^ 2 := by
  rw [hilbertSchmidtNorm_sq_eq_sum b, sum_comm]
  exact sum_congr rfl fun i _ ↦ (c.sum_sq_norm_inner_left _).symm

lemma hilbertSchmidtNorm_adjoint (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm A.adjoint = hilbertSchmidtNorm A := by
  rw [← sq_eq_sq₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _), ← ofReal_inj,
    hilbertSchmidtNorm_sq_eq_trace,
    hilbertSchmidtNorm_sq_eq_trace, adjoint_adjoint, trace_comp_comm']

omit [FiniteDimensional ℂ T] [FiniteDimensional ℂ T'] in
/-- If `‖A x‖ ≤ ‖B x‖` for all `x`, then the Hilbert–Schmidt norm of `A` is at most that of `B`. -/
lemma hilbertSchmidtNorm_le_of_norm_le {A : S →ₗ[ℂ] T} {B : S →ₗ[ℂ] T'}
    (h_le : ∀ x : S, ‖A x‖ ≤ ‖B x‖) :
    hilbertSchmidtNorm A ≤ hilbertSchmidtNorm B := by
  rw [← sq_le_sq₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _),
    hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ S),
      hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ S)]
  exact sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h_le _) 2

/-- The orthogonal projection onto a subspace, as the linear map under `starProjection`. -/
noncomputable def orthoProj (U : Submodule ℂ S) : S →ₗ[ℂ] S := U.starProjection

lemma adjoint_orthoProj (U : Submodule ℂ S) : (orthoProj U).adjoint = orthoProj U :=
  U.starProjection_isSymmetric.adjoint_eq

lemma orthoProj_comp_self (U : Submodule ℂ S) : orthoProj U ∘ₗ orthoProj U = orthoProj U :=
  LinearMap.ext fun x ↦ Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem x)

/-- The squared Hilbert–Schmidt norm of the orthogonal projection onto `U` is `dim U`. -/
lemma hilbertSchmidtNorm_orthoProj_sq (U : Submodule ℂ S) :
    hilbertSchmidtNorm (orthoProj U) ^ 2 = finrank ℂ U := by
  have h_proj : IsProj U (orthoProj U) :=
    ⟨U.starProjection_apply_mem, fun _ ↦ Submodule.starProjection_eq_self_iff.2⟩
  apply ofReal_injective
  rw [hilbertSchmidtNorm_sq_eq_trace, adjoint_orthoProj, orthoProj_comp_self, h_proj.trace,
    ofReal_natCast]

omit [FiniteDimensional ℂ T] in
lemma hilbertSchmidtNorm_comp_orthoProj_le (A : S →ₗ[ℂ] T) (U : Submodule ℂ S) :
    hilbertSchmidtNorm (A ∘ₗ orthoProj U) ≤ hilbertSchmidtNorm A := by
  let bU := stdOrthonormalBasis ℂ U
  let bV := stdOrthonormalBasis ℂ Uᗮ
  let v : Fin (finrank ℂ U) ⊕ Fin (finrank ℂ Uᗮ) → S :=
    Sum.elim (fun i ↦ (bU i : S)) (fun j ↦ (bV j : S))
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro (i | j) (i' | j')
    · simpa [v] using orthonormal_iff_ite.1 bU.orthonormal i i'
    · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact (bV j').2 (bU i) (bU i).2
    · simp only [v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_symm.1 ((bV j).2 (bU i') (bU i').2)
    · simpa [v] using orthonormal_iff_ite.1 bV.orthonormal j j'
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    have h_sup : U ⊔ Uᗮ = ⊤ := by
      refine eq_top_iff.2 fun x _ ↦ ?_
      have h_orth : x - U.starProjection x ∈ Uᗮ := fun u hu ↦ by
        have h_sym : ⟪U.starProjection u, x⟫_ℂ = ⟪u, U.starProjection x⟫_ℂ :=
          U.starProjection_isSymmetric u x
        rw [inner_sub_right, ← h_sym, Submodule.starProjection_eq_self_iff.2 hu, sub_self]
      have h_add : U.starProjection x + (x - U.starProjection x) = x := add_sub_cancel _ _
      rw [← h_add]
      exact Submodule.add_mem_sup (U.starProjection_apply_mem x) h_orth
    rw [← h_sup]
    refine sup_le ?_ ?_
    · intro x hx
      have hx' : (⟨x, hx⟩ : U) ∈ Submodule.span ℂ (Set.range bU) := by
        rw [← OrthonormalBasis.coe_toBasis, bU.toBasis.span_eq]; trivial
      have h_map := Submodule.apply_mem_span_image_of_mem_span U.subtype hx'
      refine Submodule.span_mono ?_ h_map
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
    · intro x hx
      have hx' : (⟨x, hx⟩ : Uᗮ) ∈ Submodule.span ℂ (Set.range bV) := by
        rw [← OrthonormalBasis.coe_toBasis, bV.toBasis.span_eq]; trivial
      have h_map := Submodule.apply_mem_span_image_of_mem_span Uᗮ.subtype hx'
      refine Submodule.span_mono ?_ h_map
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨Sum.inr j, rfl⟩
  let b : OrthonormalBasis (Fin (finrank ℂ U) ⊕ Fin (finrank ℂ Uᗮ)) ℂ S :=
    OrthonormalBasis.mk hv_orth hv_span
  rw [← sq_le_sq₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _),
    hilbertSchmidtNorm_sq_eq_sum b, hilbertSchmidtNorm_sq_eq_sum b]
  refine sum_le_sum fun x _ ↦ ?_
  cases x with
  | inl i =>
    have hb : b (Sum.inl i) = (bU i : S) := by
      simp [b, OrthonormalBasis.coe_mk, v]
    have h_eq : orthoProj U (b (Sum.inl i)) = b (Sum.inl i) := by
      rw [hb]
      exact Submodule.starProjection_eq_self_iff.2 (bU i).2
    simp [h_eq]
  | inr j =>
    have hb : b (Sum.inr j) = (bV j : S) := by
      simp [b, OrthonormalBasis.coe_mk, v]
    have h_eq : orthoProj U (b (Sum.inr j)) = 0 := by
      rw [hb]
      exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero U.zero_mem fun w hw ↦ by
        simpa using inner_eq_zero_symm.1 ((bV j).2 w hw)
    simp [h_eq]

/-- The squared Hilbert–Schmidt norm of `pr_W A` is the real part of the inner product of
`pr_W` with `A A*`, where `hilbertSchmidtVector` carries the Hilbert–Schmidt inner product of
maps. -/
lemma hilbertSchmidtNorm_orthoProj_comp_sq (W : Submodule ℂ T) (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm (orthoProj W ∘ₗ A) ^ 2 = re ⟪hilbertSchmidtVector (orthoProj W),
      hilbertSchmidtVector (A ∘ₗ A.adjoint)⟫_ℂ := by
  set p : T →ₗ[ℂ] T := orthoProj W
  have h_adjoint : (p ∘ₗ A).adjoint ∘ₗ (p ∘ₗ A) = A.adjoint ∘ₗ p ∘ₗ A := by
    rw [adjoint_comp, adjoint_orthoProj, comp_assoc, ← comp_assoc A p, orthoProj_comp_self]
  rw [inner_hilbertSchmidtVector, adjoint_orthoProj, ← comp_assoc, trace_comp_comm', ← h_adjoint,
    ← hilbertSchmidtNorm_sq_eq_trace, ofReal_re]

/-- `A` is almost an isometry from below in mean square, with the error `ε`: on every subspace `U`
its squared Hilbert–Schmidt norm `‖A pr_U‖²` is at least `dim U - ε dim S`. -/
def IsNearIsometry (A : S →ₗ[ℂ] T) (ε : ℝ) : Prop :=
  ∀ U : Submodule ℂ S, finrank ℂ U - ε * finrank ℂ S ≤ hilbertSchmidtNorm (A ∘ₗ orthoProj U) ^ 2

/-- If the squared Hilbert–Schmidt norm of `A* A - 1` is at most `ε² dim S`, then
`IsNearIsometry A ε`: on every subspace `U` the squared Hilbert–Schmidt norm of `A` is at least
`dim U - ε dim S`. -/
lemma isNearIsometry_of_hilbertSchmidtNorm_le {A : S →ₗ[ℂ] T} {ε : ℝ} (hε : 0 ≤ ε)
    (h_defect : hilbertSchmidtNorm (A.adjoint ∘ₗ A - 1) ^ 2 ≤ ε ^ 2 * finrank ℂ S) :
      IsNearIsometry A ε := by
  intro U
  set p : S →ₗ[ℂ] S := orthoProj U
  have h_norm : hilbertSchmidtNorm (A ∘ₗ p) ^ 2 = re ⟪hilbertSchmidtVector p,
    hilbertSchmidtVector (A.adjoint ∘ₗ A)⟫_ℂ := by
    rw [← hilbertSchmidtNorm_adjoint, adjoint_comp, adjoint_orthoProj,
      hilbertSchmidtNorm_orthoProj_comp_sq,
      adjoint_adjoint]
  have h_dim : (finrank ℂ U : ℝ) = re ⟪hilbertSchmidtVector p,
    hilbertSchmidtVector (1 : S →ₗ[ℂ] S)⟫_ℂ := by
    simpa [hilbertSchmidtNorm_orthoProj_sq, End.one_eq_id] using
      hilbertSchmidtNorm_orthoProj_comp_sq U (1 : S →ₗ[ℂ] S)
  have h_diff : hilbertSchmidtNorm (A ∘ₗ p) ^ 2 - finrank ℂ U =
      re ⟪hilbertSchmidtVector p, hilbertSchmidtVector (A.adjoint ∘ₗ A - 1)⟫_ℂ := by
    rw [map_sub, inner_sub_right, sub_re, h_norm, h_dim]
  have h_bound : hilbertSchmidtNorm p * hilbertSchmidtNorm (A.adjoint ∘ₗ A - 1) ≤ ε * finrank ℂ
    S := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (hilbertSchmidtNorm p * hilbertSchmidtNorm (A.adjoint ∘ₗ A - 1)) ^ 2
        ≤ finrank ℂ S * (ε ^ 2 * finrank ℂ S) := by
          rw [mul_pow, hilbertSchmidtNorm_orthoProj_sq]
          gcongr
          exact U.finrank_le
      _ = (ε * finrank ℂ S) ^ 2 := by ring
  have h_cs : |re ⟪hilbertSchmidtVector p,
    hilbertSchmidtVector (A.adjoint ∘ₗ A - 1)⟫_ℂ| ≤ ε * finrank ℂ S :=
    (abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans h_bound)
  linarith [(abs_le.1 h_cs).1]

omit [FiniteDimensional ℂ T] in
/-- A near isometry with the error `ε` is one with any larger error. -/
lemma IsNearIsometry.mono {A : S →ₗ[ℂ] T} {ε ε' : ℝ} (hA : IsNearIsometry A ε) (h_le : ε ≤ ε') :
    IsNearIsometry A ε' :=
  fun U ↦ le_trans (by gcongr) (hA U)

/-- Let `pr₀` be any endomorphism. If `pr₀ B` is almost an isometry from below in mean square, with
an error `ε` below `1`, and the source `S` is not zero, then the range of `pr₀` is not zero. -/
lemma IsNearIsometry.finrank_range_pos [Nontrivial S] {pr₀ : T →ₗ[ℂ] T} {B : S →ₗ[ℂ] T} {ε : ℝ}
    (h_isom : IsNearIsometry (pr₀ ∘ₗ B) ε) (hε : ε < 1) : 0 < finrank ℂ (range pr₀) := by
  -- Otherwise `pr₀ = 0`, and the hypothesis for the whole of `S` reads `(1 - ε) dim S ≤ 0`.
  refine Nat.pos_of_ne_zero fun h_zero ↦ ?_
  obtain rfl : pr₀ = 0 := range_eq_bot.1 (Submodule.finrank_eq_zero.1 h_zero)
  have h_top : finrank ℂ S - ε * finrank ℂ S ≤ 0 := by simpa [hilbertSchmidtNorm] using h_isom ⊤
  have h_pos : (0 : ℝ) < finrank ℂ S := by exact_mod_cast finrank_pos
  nlinarith

omit [FiniteDimensional ℂ T] in
/-- An orthogonal projection `pr` splits `y` orthogonally: `‖y‖² = ‖pr y‖² + ‖(1 - pr) y‖²`. -/
lemma norm_sq_eq_add_of_isSymmetricProjection {pr : T →ₗ[ℂ] T} (hpr : pr.IsSymmetricProjection)
    (y : T) : ‖y‖ ^ 2 = ‖pr y‖ ^ 2 + ‖(1 - pr) y‖ ^ 2 := by
  have h_orth : ⟪pr y, (1 - pr) y⟫_ℂ = 0 := by
    rw [hpr.isSymmetric, ← mul_apply_eq_comp, hpr.isIdempotentElem.mul_one_sub_self,
      LinearMap.zero_apply, inner_zero_right]
  simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h_orth

omit [FiniteDimensional ℂ T] in
/-- For an orthogonal projection `p` and any `q`: in squared Hilbert–Schmidt norm, the part
`(1 - p q) A` that `p q` misses is at most the sum of the parts that `p` and `q` miss. -/
lemma hilbertSchmidtNorm_one_sub_mul_comp_sq_le {p : T →ₗ[ℂ] T} (hp : p.IsSymmetricProjection)
    (q : T →ₗ[ℂ] T) (A : S →ₗ[ℂ] T) : hilbertSchmidtNorm ((1 - p * q) ∘ₗ A) ^ 2 ≤
      hilbertSchmidtNorm ((1 - p) ∘ₗ A) ^ 2 + hilbertSchmidtNorm ((1 - q) ∘ₗ A) ^ 2 := by
  simp only [hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ S), ← sum_add_distrib, comp_apply]
  refine sum_le_sum fun i _ ↦ ?_
  -- The inequality holds for the value `y` of `A` at each basis vector.
  generalize A (stdOrthonormalBasis ℂ S i) = y
  -- Split `1 - p q` into the orthogonal parts `p (1 - q)` and `1 - p`.
  have h_range : p * (1 - p * q) = p * (1 - q) := by
    simp [mul_sub, ← mul_assoc, hp.isIdempotentElem.eq]
  have h_ker : (1 - p) * (1 - p * q) = 1 - p := by
    simp [mul_sub, ← mul_assoc, hp.isIdempotentElem.one_sub_mul_self]
  have h_split : ‖(1 - p * q) y‖ ^ 2 = ‖p ((1 - q) y)‖ ^ 2 + ‖(1 - p) y‖ ^ 2 := by
    rw [norm_sq_eq_add_of_isSymmetricProjection hp, ← mul_apply_eq_comp, ← mul_apply_eq_comp (1 - p),
      h_range, h_ker, mul_apply_eq_comp]
  have h_contract : ‖p ((1 - q) y)‖ ^ 2 ≤ ‖(1 - q) y‖ ^ 2 := by
    linarith [norm_sq_eq_add_of_isSymmetricProjection hp ((1 - q) y),
      sq_nonneg ‖(1 - p) ((1 - q) y)‖]
  linarith

omit [FiniteDimensional ℂ T] in
/-- Let `IsNearIsometry A ε`: `dim U - ε dim S ≤ ‖A pr_U‖²` in Hilbert–Schmidt norm for all
subspaces `U`. If an orthogonal projection `pr` misses at most `δ dim S` of the squared norm of
`A`, then `IsNearIsometry (pr A) (ε + δ)`. -/
lemma IsNearIsometry.proj_comp {A : S →ₗ[ℂ] T} {ε δ : ℝ} (hA : IsNearIsometry A ε)
    {pr : T →ₗ[ℂ] T} (hpr : pr.IsSymmetricProjection)
    (h_rest : hilbertSchmidtNorm ((1 - pr) ∘ₗ A) ^ 2 ≤ δ * finrank ℂ S) :
    IsNearIsometry (pr ∘ₗ A) (ε + δ) := by
  intro U
  have h_split : hilbertSchmidtNorm (A ∘ₗ orthoProj U) ^ 2 = hilbertSchmidtNorm
    ((pr ∘ₗ A) ∘ₗ orthoProj U) ^ 2 +
      hilbertSchmidtNorm (((1 - pr) ∘ₗ A) ∘ₗ orthoProj U) ^ 2 := by
    simp only [hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ S), ← sum_add_distrib,
      comp_apply]
    exact sum_congr rfl fun i _ ↦ norm_sq_eq_add_of_isSymmetricProjection hpr _
  have h_cut : hilbertSchmidtNorm (((1 - pr) ∘ₗ A) ∘ₗ orthoProj U) ^ 2 ≤ hilbertSchmidtNorm
    ((1 - pr) ∘ₗ A) ^ 2 :=
    pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_comp_orthoProj_le _ U) 2
  linarith [hA U]

variable {Γ : Type} [Group Γ] {ρ : Representation ℂ Γ T}

lemma adjoint_rep_of_unitary (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) (s : Γ) :
    (ρ s).adjoint = ρ s⁻¹ := by
  refine ((eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  rw [← hρ s, ρ.self_inv_apply]

/-- Let `ρ` be a unitary representation of `Γ` on `T`. The vector `hilbertSchmidtVector X` lists the
values of a map `X` on an orthonormal basis, so `⟪hilbertSchmidtVector X, hilbertSchmidtVector Y⟫`
is the Hilbert–Schmidt inner product `tr (X* Y)`. This product of `s B B* s⁻¹` and `t B B* t⁻¹` is
the squared Hilbert–Schmidt norm of `B* s⁻¹ t B`. So `s ↦ ‖B* s B‖²` has positive type in this
norm. -/
lemma inner_hilbertSchmidtVector_translate (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    (B : S →ₗ[ℂ] T) (s t : Γ) :
    ⟪hilbertSchmidtVector ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint),
      hilbertSchmidtVector ((ρ t ∘ₗ B) ∘ₗ (ρ t ∘ₗ B).adjoint)⟫_ℂ =
      (hilbertSchmidtNorm (B.adjoint ∘ₗ ρ (s⁻¹ * t) ∘ₗ B) ^ 2 : ℝ) := by
  set X : S →ₗ[ℂ] T := ρ s ∘ₗ B with hX
  set Y : S →ₗ[ℂ] T := ρ t ∘ₗ B with hY
  have h_factor : B.adjoint ∘ₗ ρ (s⁻¹ * t) ∘ₗ B = X.adjoint ∘ₗ Y := by
    simp [hX, hY, adjoint_comp, adjoint_rep_of_unitary hρ, End.mul_eq_comp, comp_assoc]
  rw [h_factor, hilbertSchmidtNorm_sq_eq_trace, inner_hilbertSchmidtVector]
  calc trace ℂ T ((X ∘ₗ X.adjoint).adjoint ∘ₗ Y ∘ₗ Y.adjoint)
      = trace ℂ T (((X ∘ₗ X.adjoint) ∘ₗ Y) ∘ₗ Y.adjoint) := by
        rw [adjoint_comp, adjoint_adjoint, comp_assoc _ Y]
    _ = trace ℂ S (Y.adjoint ∘ₗ (X ∘ₗ X.adjoint) ∘ₗ Y) := trace_comp_comm' _ _
    _ = trace ℂ S ((X.adjoint ∘ₗ Y).adjoint ∘ₗ X.adjoint ∘ₗ Y) := by
        simp only [adjoint_comp, adjoint_adjoint, comp_assoc]

/-- Cauchy–Schwarz for the projection onto `W` and the sum of the operators `s B B* s⁻¹`, where
`s` runs through a finite group that acts unitarily: the sum of the squared Hilbert–Schmidt norms
`‖pr_W s B‖²` has square at most `dim W` times the order of the group times the sum of
`‖B* s B‖²`. -/
lemma sq_sum_hilbertSchmidtNorm_orthoProj_comp_le [Fintype Γ]
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) (B : S →ₗ[ℂ] T) (W : Submodule ℂ T) :
    (∑ s : Γ, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2) ^ 2 ≤
      finrank ℂ W * (Fintype.card Γ * ∑ s : Γ, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2) := by
  set sumBB : PiLp 2 fun _ : Fin (finrank ℂ T) ↦ T :=
    ∑ s : Γ, hilbertSchmidtVector ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint)
  have h_norm : ‖sumBB‖ ^ 2 = Fintype.card Γ * ∑ s,
    hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sum_sum_eq_card_mul
      (fun s ↦ ((hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 : ℝ) : ℂ))
        (inner_hilbertSchmidtVector_translate hρ B),
      ← ofReal_sum, ← ofReal_natCast, ← ofReal_mul]
    exact ofReal_re _
  have h_inner : ∑ s, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 =
      re ⟪hilbertSchmidtVector (orthoProj W), sumBB⟫_ℂ := by
    simp only [sumBB, hilbertSchmidtNorm_orthoProj_comp_sq, inner_sum, re_sum]
  have h_cs : re ⟪hilbertSchmidtVector (orthoProj W),
    sumBB⟫_ℂ ≤ hilbertSchmidtNorm (orthoProj W) * ‖sumBB‖ :=
    (re_le_norm _).trans (norm_inner_le_norm _ _)
  calc (∑ s : Γ, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2) ^ 2
      ≤ (hilbertSchmidtNorm (orthoProj W) * ‖sumBB‖) ^ 2 :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ sq_nonneg _) (h_inner.trans_le h_cs) 2
    _ = finrank ℂ W * (Fintype.card Γ * ∑ s : Γ,
      hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2) := by
        rw [mul_pow, hilbertSchmidtNorm_orthoProj_sq, h_norm]

/-- **One translate.** Let a finite group `Γ` act unitarily on `T` by `ρ`, and let `pr₀` be the
orthogonal projection onto a stable subspace `T₀`, so that `pr₀ s = s pr₀`. Suppose that `pr₀ B` is
almost an isometry in mean square with the error `ε`, and that `dim T₀` times the mean of
`‖B* s B‖²` is at most `(1 + ε) (dim S)²`. Then the maps `pr₀ s B` spread (`IsSpread`): for every
subspace `W` of `T₀`, of dimension `α dim T₀`, the preimage of `W` under some `pr₀ s B` has
dimension at most `(1 + α + 3 ε) / 2 · dim S`. -/
theorem isSpread_of_second_moment [Fintype Γ]
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) {pr₀ : T →ₗ[ℂ] T}
    (hpr₀ : pr₀.IsSymmetricProjection) (h_comm : ∀ s : Γ, Commute pr₀ (ρ s)) {B : S →ₗ[ℂ] T}
    {ε : ℝ} (hε : 0 ≤ ε) (h_isom : IsNearIsometry (pr₀ ∘ₗ B) ε)
    (h_moment : finrank ℂ (range pr₀) * ∑ s : Γ, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((1 + ε) * finrank ℂ S ^ 2)) :
    IsSpread (fun s : Γ ↦ pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B) (3 / 2 * ε) := by
  -- Cauchy–Schwarz bounds the mean of `‖pr_W s B‖²`, so for some `s` this squared norm is within
  -- that bound. For this `s` the near isometry, applied to the preimage of `W`, bounds the
  -- dimension of that preimage. Here `W₀` is `W` inside `T₀`, and `α = dim W / dim T₀`.
  intro W₀ α
  set W : Submodule ℂ T := W₀.map (range pr₀).subtype
  have hα : 0 ≤ α := by positivity
  have h_dim : (finrank ℂ W : ℝ) = α * finrank ℂ (range pr₀) := by
    rw [Submodule.finrank_map_subtype_eq]
    have h_zero (h : (finrank ℂ (range pr₀) : ℝ) = 0) : (finrank ℂ W₀ : ℝ) = 0 :=
      mod_cast Nat.eq_zero_of_le_zero (W₀.finrank_le.trans_eq (mod_cast h))
    exact (div_mul_cancel_of_imp h_zero).symm
  set moment : ℝ := ∑ s : Γ, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2
  have h_mean : ∑ s, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((α + 1 + ε) / 2 * finrank ℂ S) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (∑ s, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2) ^ 2
        ≤ finrank ℂ W * (Fintype.card Γ * moment) :=
          sq_sum_hilbertSchmidtNorm_orthoProj_comp_le hρ B W
      _ = α * Fintype.card Γ * (finrank ℂ (range pr₀) * moment) := by
          rw [h_dim]
          ring
      _ ≤ α * Fintype.card Γ * (Fintype.card Γ * ((1 + ε) * finrank ℂ S ^ 2)) := by gcongr
      _ = α * (1 + ε) * (Fintype.card Γ * finrank ℂ S) ^ 2 := by ring
      _ ≤ ((α + 1 + ε) / 2) ^ 2 * (Fintype.card Γ * finrank ℂ S) ^ 2 := by
          gcongr
          nlinarith [sq_nonneg (α - (1 + ε))]
      _ = (Fintype.card Γ * ((α + 1 + ε) / 2 * finrank ℂ S)) ^ 2 := by ring
  obtain ⟨s, -, hs⟩ : ∃ s ∈ (Finset.univ : Finset Γ),
      hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 ≤ (α + 1 + ε) / 2 * finrank ℂ S :=
    exists_le_of_sum_le univ_nonempty (by rwa [sum_const, card_univ, nsmul_eq_mul])
  refine ⟨s, ?_⟩
  set W' : Submodule ℂ S := W₀.comap (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B)
  -- On the preimage `W'` of `W` the maps `s pr₀ B` and `pr_W s B` agree.
  have h_agree (x : S) (hx : x ∈ W') : ρ s (pr₀ (B x)) = orthoProj W (ρ s (B x)) := by
    have h_mem : pr₀ (ρ s (B x)) ∈ W :=
      Submodule.mem_map_of_mem (f := (range pr₀).subtype) hx
    have h_orth (w : T) (hw : w ∈ W) : ⟪ρ s (B x) - pr₀ (ρ s (B x)), w⟫_ℂ = 0 := by
      obtain ⟨y, rfl⟩ : w ∈ range pr₀ := Submodule.map_subtype_le _ W₀ hw
      simp [← hpr₀.isSymmetric _ y, ← mul_apply_eq_comp pr₀ pr₀, hpr₀.isIdempotentElem.eq]
    rw [← mul_apply_eq_comp, ← (h_comm s).eq, mul_apply_eq_comp]
    exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero h_mem h_orth).symm
  have h_preimage : hilbertSchmidtNorm ((pr₀ ∘ₗ B) ∘ₗ orthoProj W') ≤ hilbertSchmidtNorm
    (orthoProj W ∘ₗ ρ s ∘ₗ B) := by
    refine (hilbertSchmidtNorm_le_of_norm_le fun x ↦ ?_).trans
      (hilbertSchmidtNorm_comp_orthoProj_le _ W')
    have h_isometry (y : T) : ‖ρ s y‖ = ‖y‖ := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hρ, ← norm_eq_sqrt_re_inner]
    calc ‖pr₀ (B (orthoProj W' x))‖
        = ‖ρ s (pr₀ (B (orthoProj W' x)))‖ := (h_isometry _).symm
      _ ≤ ‖orthoProj W (ρ s (B (orthoProj W' x)))‖ := by
          rw [h_agree (orthoProj W' x) (W'.starProjection_apply_mem x)]
  have h_near : finrank ℂ W' - ε * finrank ℂ S ≤ hilbertSchmidtNorm ((pr₀ ∘ₗ B) ∘ₗ orthoProj W') ^
    2 :=
    h_isom W'
  linarith [pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) h_preimage 2]

end HilbertSchmidt

section FewTranslates

open Submodule Real

variable {Θ V W : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

/-- The image of `A` adds `dim V - dim A⁻¹ F` dimensions to `F`. -/
lemma finrank_sup_range_add_finrank_comap (A : V →ₗ[ℂ] W) (F : Submodule ℂ W) :
    finrank ℂ ↥(F ⊔ range A) + finrank ℂ (F.comap A) = finrank ℂ F + finrank ℂ V := by
  have h_comap : finrank ℂ ↥(F ⊓ range A) + finrank ℂ (ker A) = finrank ℂ (F.comap A) := by
    rw [← (A.domRestrict (F.comap A)).finrank_range_add_finrank_ker, range_domRestrict,
      map_comap_eq, inf_comm, ker_domRestrict,
      (comapSubtypeEquivOfLe (ker_le_comap A : ker A ≤ F.comap A)).finrank_eq]
  have h_sup := finrank_sup_add_finrank_inf_eq F (range A)
  linarith [A.finrank_range_add_finrank_ker]

variable {B : Θ → V →ₗ[ℂ] W} {ε : ℝ}

/-- One step of the greedy choice. Let `W` be nonzero and suppose that the maps `B s` spread with
the error `3 ε / 2`. If `F` misses more than a share `16 ε` of the dimensions of `W`, then adding
some image `range (B s)` to `F` multiplies the codimension by at most `1 - 2 dim V / (5 dim W)`. -/
lemma IsSpread.exists_codim_le (h_spread : IsSpread B (3 / 2 * ε)) (F : Submodule ℂ W)
    (hW : 0 < finrank ℂ W) (hF : 16 * ε * finrank ℂ W < (finrank ℂ W - finrank ℂ F : ℝ)) :
    ∃ s : Θ, (finrank ℂ W - finrank ℂ ↥(F ⊔ range (B s)) : ℝ) ≤
      (1 - 2 * finrank ℂ V / (5 * finrank ℂ W)) * (finrank ℂ W - finrank ℂ F) := by
  obtain ⟨s, hs⟩ := h_spread F
  refine ⟨s, ?_⟩
  have hW' : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hW
  set α : ℝ := finrank ℂ F / finrank ℂ W
  have hα : (finrank ℂ F : ℝ) = α * finrank ℂ W := (div_mul_cancel₀ _ hW'.ne').symm
  have hα_le : α ≤ 1 := (div_le_one hW').2 (by exact_mod_cast F.finrank_le)
  have h_share : 16 * ε < 1 - α := lt_of_mul_lt_mul_right (by linarith) hW'.le
  have h_added : (finrank ℂ ↥(F ⊔ range (B s)) : ℝ) + finrank ℂ (F.comap (B s)) =
      finrank ℂ F + finrank ℂ V := by exact_mod_cast finrank_sup_range_add_finrank_comap (B s) F
  -- The image adds at least `(1/2 - 3/32) (1 - α) dim V ≥ (2/5) (1 - α) dim V` dimensions.
  have h_gain : ((1 + α) / 2 + 3 / 2 * ε) * finrank ℂ V ≤ (1 - 2 / 5 * (1 - α)) * finrank ℂ V := by
    gcongr
    linarith
  have h_factor : (1 - 2 * finrank ℂ V / (5 * finrank ℂ W)) * (finrank ℂ W - finrank ℂ F : ℝ) =
      finrank ℂ W - finrank ℂ F - 2 / 5 * (1 - α) * finrank ℂ V := by
    rw [hα]
    field
  rw [h_factor]
  linarith

/-- The greedy choice after `l` steps. Let `W` be nonzero and let the maps `B s : V → W` spread with
the error `3 ε / 2`. Then the span of the images of at most `l` of them misses at most a share
`max (16 ε) (exp (-l rate))` of the dimensions of `W`, where `rate = 2 dim V / (5 dim W)`: each step
removes at least that share of what is missing. -/
lemma IsSpread.exists_codim_le_max (h_spread : IsSpread B (3 / 2 * ε)) (hW : 0 < finrank ℂ W)
    (l : ℕ) :
    ∃ t : Finset Θ, #t ≤ l ∧ (finrank ℂ W - finrank ℂ ↥(⨆ s ∈ t, range (B s)) : ℝ) ≤
      max (16 * ε) (exp (-(l * (2 * finrank ℂ V / (5 * finrank ℂ W))))) * finrank ℂ W := by
  classical
  have hW' : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hW
  set rate : ℝ := 2 * finrank ℂ V / (5 * finrank ℂ W)
  let codim (t : Finset Θ) : ℝ := finrank ℂ W - finrank ℂ ↥(⨆ s ∈ t, range (B s))
  change ∃ t : Finset Θ, #t ≤ l ∧ codim t ≤ max (16 * ε) (exp (-(l * rate))) * finrank ℂ W
  induction l with
  | zero =>
    refine ⟨∅, le_rfl, ?_⟩
    calc codim ∅ ≤ finrank ℂ W := sub_le_self _ (Nat.cast_nonneg _)
      _ ≤ max (16 * ε) (exp (-((0 : ℕ) * rate))) * finrank ℂ W :=
          le_mul_of_one_le_left hW'.le (le_max_of_le_right (by simp))
  | succ l ih =>
    obtain ⟨t, h_card, h_codim⟩ := ih
    obtain h_done | h_more := le_or_gt (codim t) (16 * ε * finrank ℂ W)
    · exact ⟨t, h_card.trans l.le_succ,
        h_done.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW'.le)⟩
    obtain ⟨s, h_step⟩ := h_spread.exists_codim_le _ hW h_more
    have h_exp : codim t ≤ exp (-(l * rate)) * finrank ℂ W := by
      rw [max_mul_of_nonneg _ _ hW'.le, le_max_iff] at h_codim
      exact h_codim.resolve_left h_more.not_ge
    refine ⟨insert s t, (card_insert_le s t).trans (by omega), ?_⟩
    have h_insert : ⨆ i ∈ insert s t, range (B i) = (⨆ i ∈ t, range (B i)) ⊔ range (B s) := by
      rw [Finset.iSup_insert, sup_comm]
    calc codim (insert s t)
        ≤ (1 - rate) * codim t := by rwa [← h_insert] at h_step
      _ ≤ exp (-rate) * (exp (-(l * rate)) * finrank ℂ W) := by
          gcongr
          · exact sub_nonneg.2 (by exact_mod_cast Submodule.finrank_le _)
          · exact one_sub_le_exp_neg rate
      _ = exp (-((l + 1 : ℕ) * rate)) * finrank ℂ W := by
          rw [← mul_assoc, ← exp_add]
          push_cast
          ring_nf
      _ ≤ max (16 * ε) (exp (-((l + 1 : ℕ) * rate))) * finrank ℂ W :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hW'.le

/-- **Few maps span almost everything.** Let `V` and `W` be nonzero finite-dimensional spaces, let
`0 < ε < 1 / 16`, and let the maps `B s : V → W` spread with the error `3 ε / 2`. Then the images of
at most `(5/2) (1 + log (1 / (16 ε))) dim W / dim V` of them span a subspace of dimension at least
`(1 - 16 ε) dim W`. -/
theorem IsSpread.exists_few_le_finrank_iSup_range [Nontrivial V] (h_spread : IsSpread B (3 / 2 * ε))
    (hW : 0 < finrank ℂ W) (hε : 0 < ε) (hε_lt : ε < 1 / 16) :
    ∃ t : Finset Θ,
      #t * finrank ℂ V ≤ 5 / 2 * (1 + log (16 * ε)⁻¹) * finrank ℂ W ∧
      (1 - 16 * ε) * finrank ℂ W ≤ finrank ℂ ↥(⨆ s ∈ t, range (B s)) := by
  -- Choose the maps greedily. While more than a share `16 ε` is missing, each step multiplies the
  -- missing share by at most `1 - rate ≤ exp (-rate)`; about `log (1 / (16 ε)) / rate` steps do.
  have hW' : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hW
  have hV : (0 : ℝ) < finrank ℂ V := by exact_mod_cast finrank_pos
  set rate : ℝ := 2 * finrank ℂ V / (5 * finrank ℂ W) with h_rate
  have h_rate_pos : 0 < rate := by positivity
  -- The first step shows `rate ≤ 1`.
  have h_rate_le : rate ≤ 1 := by
    have h_start : 16 * ε * finrank ℂ W < finrank ℂ W - finrank ℂ (⊥ : Submodule ℂ W) := by
      simpa using mul_lt_of_lt_one_left hW' (by linarith : 16 * ε < 1)
    obtain ⟨s, h_step⟩ := h_spread.exists_codim_le ⊥ hW h_start
    have h_codim_nonneg : (0 : ℝ) ≤ finrank ℂ W - finrank ℂ ↥(⊥ ⊔ range (B s)) :=
      sub_nonneg.2 (by exact_mod_cast Submodule.finrank_le _)
    have h_nonneg : 0 ≤ (1 - rate) * finrank ℂ W := by simpa using h_codim_nonneg.trans h_step
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h_nonneg hW')
  -- Stop at the least `l` with `l rate ≥ log (1 / (16 ε))`; then `l rate ≤ 1 + log (1 / (16 ε))`.
  have h_log : 0 ≤ log (16 * ε)⁻¹ :=
    log_nonneg ((one_le_inv₀ (by positivity)).2 (by linarith))
  set l : ℕ := ⌈log (16 * ε)⁻¹ / rate⌉₊
  have hl_ge : log (16 * ε)⁻¹ ≤ l * rate := (div_le_iff₀ h_rate_pos).1 (Nat.le_ceil _)
  have hl_le : l * rate ≤ 1 + log (16 * ε)⁻¹ :=
    calc l * rate ≤ (log (16 * ε)⁻¹ / rate + 1) * rate := by
          gcongr
          exact (Nat.ceil_lt_add_one (by positivity)).le
      _ = rate + log (16 * ε)⁻¹ := by field
      _ ≤ 1 + log (16 * ε)⁻¹ := by gcongr
  obtain ⟨t, h_card, h_codim⟩ : ∃ t : Finset Θ, #t ≤ l ∧
      (finrank ℂ W - finrank ℂ ↥(⨆ s ∈ t, range (B s)) : ℝ) ≤
        max (16 * ε) (exp (-(l * rate))) * finrank ℂ W := h_spread.exists_codim_le_max hW l
  have h_exp : exp (-(l * rate)) ≤ 16 * ε := by
    rwa [← le_log_iff_exp_le (by positivity), _root_.neg_le, ← log_inv]
  rw [max_eq_left h_exp] at h_codim
  refine ⟨t, ?_, by linarith⟩
  calc (#t * finrank ℂ V : ℝ) ≤ l * finrank ℂ V := by gcongr
    _ = 5 / 2 * (l * rate) * finrank ℂ W := by rw [h_rate]; field
    _ ≤ 5 / 2 * (1 + log (16 * ε)⁻¹) * finrank ℂ W := by gcongr

/-- The images of a subspace `C` under `#t` maps span at most `#t dim C` dimensions. -/
lemma finrank_biSup_map_le (B : Θ → V →ₗ[ℂ] W) (t : Finset Θ) (C : Submodule ℂ V) :
    finrank ℂ ↥(⨆ s ∈ t, C.map (B s)) ≤ #t * finrank ℂ C := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert s t hs ih =>
    rw [t.iSup_insert, card_insert_of_notMem hs]
    calc finrank ℂ ↥(C.map (B s) ⊔ ⨆ s ∈ t, C.map (B s))
        ≤ finrank ℂ (C.map (B s)) + finrank ℂ ↥(⨆ s ∈ t, C.map (B s)) :=
          finrank_add_le_finrank_add_finrank _ _
      _ ≤ finrank ℂ C + #t * finrank ℂ C := add_le_add (finrank_map_le (B s) C) ih
      _ = (#t + 1) * finrank ℂ C := by ring

/-- Restricting finitely many maps to a subspace `U` lowers the dimension of the span of their
images by at most the codimension of `U` for each map. -/
lemma finrank_biSup_range_le (B : Θ → V →ₗ[ℂ] W) (t : Finset Θ) (U : Submodule ℂ V) :
    finrank ℂ ↥(⨆ s ∈ t, (B s).range) ≤
      finrank ℂ ↥(⨆ s ∈ t, U.map (B s)) + #t * (finrank ℂ V - finrank ℂ U : ℝ) := by
  obtain ⟨C, hC⟩ : ∃ C : Submodule ℂ V, IsCompl U C := U.exists_isCompl
  have h_dim : (finrank ℂ V - finrank ℂ U : ℝ) = finrank ℂ C := by
    rw [← finrank_add_eq_of_isCompl hC, Nat.cast_add, add_sub_cancel_left]
  have h_split : ⨆ s ∈ t, (B s).range = (⨆ s ∈ t, U.map (B s)) ⊔ ⨆ s ∈ t, C.map (B s) := by
    simp only [← iSup_sup_eq, ← Submodule.map_sup, hC.sup_eq_top, Submodule.map_top]
  rw [h_dim, h_split]
  exact_mod_cast (finrank_add_le_finrank_add_finrank _ _).trans
    (add_le_add_right (finrank_biSup_map_le B t C) _)

end FewTranslates

/-! ## Direct finite-group spectral selection (PR `#1401`, `global-upper-span-audit.md` §§2–3) -/

section DirectFiniteGroupSelection

open Complex Submodule Real

variable {S T : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

private lemma re_trace_comp_nonneg_of_isSymmetric {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {M N : V →ₗ[ℂ] V} (hM : M.IsSymmetric)
    (hM_pos : ∀ x : V, 0 ≤ (⟪x, M x⟫_ℂ).re)
    (hN_pos : ∀ x : V, 0 ≤ (⟪x, N x⟫_ℂ).re) :
    0 ≤ (trace ℂ V (M ∘ₗ N)).re := by
  let b := hM.eigenvectorBasis (n := finrank ℂ V) rfl
  let μ := hM.eigenvalues (n := finrank ℂ V) rfl
  rw [trace_eq_sum_inner _ b, re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hMi : M (b i) = (μ i : ℂ) • b i := hM.apply_eigenvectorBasis rfl i
  have hμ_nn : 0 ≤ μ i := by
    have h1 := hM_pos (b i)
    have hbi : ⟪b i, b i⟫_ℂ = 1 := by simp
    rw [hMi, inner_smul_right, hbi, mul_one, ofReal_re] at h1
    exact h1
  have h_eq : ⟪b i, (M ∘ₗ N) (b i)⟫_ℂ = (μ i : ℂ) * ⟪b i, N (b i)⟫_ℂ := by
    rw [comp_apply, ← hM (b i) (N (b i)), hMi, inner_smul_left, conj_ofReal]
  rw [h_eq, re_ofReal_mul]
  exact mul_nonneg hμ_nn (hN_pos (b i))

private lemma re_trace_sq_le_of_loewner {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {K T₀ : V →ₗ[ℂ] V} (hK : K.IsSymmetric) (hT₀ : T₀.IsSymmetric)
    (hK_pos : ∀ x : V, 0 ≤ (⟪x, K x⟫_ℂ).re)
    (h_le : ∀ x : V, (⟪x, K x⟫_ℂ).re ≤ (⟪x, T₀ x⟫_ℂ).re) :
    (trace ℂ V (K ∘ₗ K)).re ≤ (trace ℂ V (T₀ ∘ₗ T₀)).re := by
  have h_diff_symm : (T₀ - K).IsSymmetric := hT₀.sub hK
  have h_diff_pos (x : V) : 0 ≤ (⟪x, (T₀ - K) x⟫_ℂ).re := by
    rw [LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
    linarith [h_le x]
  have hT₀_pos (x : V) : 0 ≤ (⟪x, T₀ x⟫_ℂ).re := (hK_pos x).trans (h_le x)
  have h_id : T₀ ∘ₗ T₀ - K ∘ₗ K = (T₀ - K) ∘ₗ T₀ + K ∘ₗ (T₀ - K) := by
    ext x; simp [comp_apply, map_sub]
  have h1 := re_trace_comp_nonneg_of_isSymmetric h_diff_symm h_diff_pos hT₀_pos
  have h2 := re_trace_comp_nonneg_of_isSymmetric hK hK_pos h_diff_pos
  have h3 : (trace ℂ V (T₀ ∘ₗ T₀)).re - (trace ℂ V (K ∘ₗ K)).re =
      (trace ℂ V ((T₀ - K) ∘ₗ T₀)).re + (trace ℂ V (K ∘ₗ (T₀ - K))).re := by
    rw [← sub_re, ← map_sub, h_id, map_add, add_re]
  linarith

private lemma re_trace_le_finrank_range_of_le_one {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {M : V →ₗ[ℂ] V} (hM : M.IsSymmetric)
    (hM_le : ∀ x : V, (⟪x, M x⟫_ℂ).re ≤ ‖x‖ ^ 2) :
    (trace ℂ V M).re ≤ finrank ℂ (range M) := by
  classical
  let b := hM.eigenvectorBasis (n := finrank ℂ V) rfl
  let μ := hM.eigenvalues (n := finrank ℂ V) rfl
  have hμ_le (i : Fin (finrank ℂ V)) : μ i ≤ 1 := by
    have h1 := hM_le (b i)
    have hMi : M (b i) = (μ i : ℂ) • b i := hM.apply_eigenvectorBasis rfl i
    have hbi : ⟪b i, b i⟫_ℂ = 1 := by simp
    rw [hMi, inner_smul_right, hbi, mul_one, ofReal_re, b.orthonormal.1 i, one_pow] at h1
    exact h1
  have h_tr : (trace ℂ V M).re = ∑ i : Fin (finrank ℂ V), μ i := by
    rw [trace_eq_sum_inner _ b, re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hMi : M (b i) = (μ i : ℂ) • b i := hM.apply_eigenvectorBasis rfl i
    have hbi : ⟪b i, b i⟫_ℂ = 1 := by simp
    rw [hMi, inner_smul_right, hbi, mul_one, ofReal_re]
  let S_nz : Finset (Fin (finrank ℂ V)) := Finset.univ.filter fun i ↦ μ i ≠ 0
  have h_sum_le : ∑ i : Fin (finrank ℂ V), μ i ≤ S_nz.card := by
    calc ∑ i : Fin (finrank ℂ V), μ i
        = ∑ i ∈ S_nz, μ i := (Finset.sum_filter_of_ne fun i _ hi ↦ hi).symm
      _ ≤ ∑ _i ∈ S_nz, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hμ_le i
      _ = S_nz.card := by simp
  have h_card_le : S_nz.card ≤ finrank ℂ (range M) := by
    have h_mem (i : S_nz) : b i.1 ∈ range M := by
      have hne : (μ i.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Finset.mem_filter.1 i.2).2
      refine ⟨(μ i.1 : ℂ)⁻¹ • b i.1, ?_⟩
      have hMi : M (b i.1) = (μ i.1 : ℂ) • b i.1 := hM.apply_eigenvectorBasis rfl i.1
      rw [map_smul, hMi, smul_smul, inv_mul_cancel₀ hne, one_smul]
    let v : S_nz → range M := fun i ↦ ⟨b i.1, h_mem i⟩
    have hv_li : LinearIndependent ℂ v := by
      have h_sub : LinearIndependent ℂ (fun i : S_nz ↦ b i.1) :=
        b.toBasis.linearIndependent.comp (fun i : S_nz ↦ i.1) Subtype.val_injective
      exact (LinearIndependent.of_comp (range M).subtype h_sub)
    simpa [Fintype.card_coe] using hv_li.fintype_card_le_finrank
  rw [h_tr]
  exact h_sum_le.trans (mod_cast h_card_le)

private lemma hilbertSchmidtNorm_comp_proj_le {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {pr : V →ₗ[ℂ] V} (hpr : pr.IsSymmetricProjection) (M : V →ₗ[ℂ] V) :
    hilbertSchmidtNorm (pr ∘ₗ M ∘ₗ pr) ≤ hilbertSchmidtNorm M := by
  have h_left (N : V →ₗ[ℂ] V) : hilbertSchmidtNorm (pr ∘ₗ N) ≤ hilbertSchmidtNorm N := by
    refine hilbertSchmidtNorm_le_of_norm_le fun x ↦ ?_
    have hsq := norm_sq_eq_add_of_isSymmetricProjection hpr (N x)
    have h1 : ‖pr (N x)‖ ^ 2 ≤ ‖N x‖ ^ 2 := by linarith [sq_nonneg ‖(1 - pr) (N x)‖]
    exact le_of_sq_le_sq h1 (norm_nonneg _)
  calc hilbertSchmidtNorm (pr ∘ₗ M ∘ₗ pr)
      ≤ hilbertSchmidtNorm (M ∘ₗ pr) := h_left (M ∘ₗ pr)
    _ = hilbertSchmidtNorm ((M ∘ₗ pr).adjoint) := (hilbertSchmidtNorm_adjoint _).symm
    _ = hilbertSchmidtNorm (pr ∘ₗ M.adjoint) := by
        rw [adjoint_comp, hpr.isSymmetric.adjoint_eq]
    _ ≤ hilbertSchmidtNorm M.adjoint := h_left M.adjoint
    _ = hilbertSchmidtNorm M := hilbertSchmidtNorm_adjoint M

private lemma sqrt_greedy_recurrence {t d v q q' : ℝ}
    (ht : 0 ≤ t) (ht_le : t ≤ d) (hd : 0 < d) (hv : 0 ≤ v)
    (hq0 : 0 ≤ q) (hq'0 : 0 ≤ q') (hq'_le : q' ≤ q)
    (hstep : t * (q - √(q * (1 - q) * v)) ≤ d * (q - q')) :
    √q' ≤ √v + (1 - t / (2 * d)) * (√q - √v) := by
  have hfactor_nn : 0 ≤ 1 - t / (2 * d) := by
    have : t / (2 * d) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  by_cases hqv : q ≤ v
  · have h1 : √q' ≤ √q := Real.sqrt_le_sqrt hq'_le
    have h2 : √q ≤ √v := Real.sqrt_le_sqrt hqv
    have h3 : 0 ≤ t / (2 * d) * (√v - √q) := mul_nonneg (by positivity) (by linarith)
    linarith
  · push Not at hqv
    have hq_pos : 0 < q := hv.trans_lt hqv
    have hsq_pos : 0 < √q := Real.sqrt_pos.2 hq_pos
    have hsqrt_le : √(q * (1 - q) * v) ≤ √q * √v := by
      rw [← Real.sqrt_mul hq0]
      refine Real.sqrt_le_sqrt ?_
      have h1q : 1 - q ≤ 1 := by linarith
      have hqv_nn : 0 ≤ q * v := mul_nonneg hq0 hv
      nlinarith
    have hstep' : t / d * (q - √q * √v) ≤ q - q' := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      have h1 : t * (q - √q * √v) ≤ t * (q - √(q * (1 - q) * v)) :=
        mul_le_mul_of_nonneg_left (by linarith) ht
      linarith
    -- Concavity of `√`: `q - q' = (√q - √q')(√q + √q') ≤ 2 √q (√q - √q')`.
    have hconc : q - q' ≤ 2 * √q * (√q - √q') := by
      have hsq : q - q' = (√q - √q') * (√q + √q') := by
        nlinarith [Real.sq_sqrt hq0, Real.sq_sqrt hq'0]
      have hle : √q + √q' ≤ 2 * √q := by linarith [Real.sqrt_le_sqrt hq'_le]
      have hdiff : 0 ≤ √q - √q' := sub_nonneg.2 (Real.sqrt_le_sqrt hq'_le)
      nlinarith
    have h_mul : t / (2 * d) * (√q - √v) ≤ √q - √q' := by
      have h2q : 0 < 2 * √q := by positivity
      refine le_of_mul_le_mul_left ?_ h2q
      have hlhs : 2 * √q * (t / (2 * d) * (√q - √v)) = t / d * (q - √q * √v) := by
        have hqsq : √q * √q = q := Real.mul_self_sqrt hq0
        field_simp [hd.ne']
        nlinarith [hqsq]
      rw [hlhs]
      exact hstep'.trans hconc
    linarith

private lemma sharp_final_bound {b d u n t v qj : ℝ}
    (hb : 1000 ≤ b) (hd_pos : 0 < d) (hu_pos : 0 < u) (hu_le_n : u ≤ n)
    (ht_le_d : t ≤ d) (ht_ge_n : (1 - 6 / b ^ 4) * n ≤ t) (ht_pos : 0 < t)
    (hv_le : v ≤ 25 / b ^ 4) (hqj_nn : 0 ≤ qj)
    (hI_bound : √qj ≤ √v + (1 - √v) * (1 - t / (2 * d)) ^ ⌊d * Real.log (1 + 2 * b ^ 2) / u⌋₊) :
    qj ≤ 4 / b ^ 2 := by
  have hb_pos : 0 < b := by linarith
  have hb4_ge : (1000000000000 : ℝ) ≤ b ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hb 4
    norm_num at this; linarith
  have hlog_nn : 0 ≤ Real.log (1 + 2 * b ^ 2) :=
    Real.log_nonneg (by nlinarith)
  set j : ℕ := ⌊d * Real.log (1 + 2 * b ^ 2) / u⌋₊
  have h_sqrt_v : √v ≤ 5 / b ^ 2 := by
    have : v ≤ (5 / b ^ 2) ^ 2 := by
      rw [show (5 / b ^ 2) ^ 2 = 25 / b ^ 4 by ring]
      exact hv_le
    exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by positivity))
  have h_sqrt_v_le : √v ≤ 1 / (2 * b) := by
    have : 5 / b ^ 2 ≤ 1 / (2 * b) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact h_sqrt_v.trans this
  have hfac_nn : 0 ≤ 1 - t / (2 * d) := by
    have : t / (2 * d) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  have h_pow_le : (1 - t / (2 * d)) ^ j ≤ 3 / (2 * b) := by
    have h1 : (1 - t / (2 * d)) ^ j ≤ Real.exp (-(j * (t / (2 * d)))) := by
      calc (1 - t / (2 * d)) ^ j ≤ (Real.exp (-(t / (2 * d)))) ^ j :=
            pow_le_pow_left₀ hfac_nn (Real.one_sub_le_exp_neg _) j
        _ = Real.exp (-(j * (t / (2 * d)))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hj_gt : d * Real.log (1 + 2 * b ^ 2) / u - 1 ≤ (j : ℝ) :=
      (Nat.sub_one_lt_floor _).le
    have ht_div_u : 1 - 6 / b ^ 4 ≤ t / u := by
      rw [le_div_iff₀ hu_pos]
      have : (1 - 6 / b ^ 4) * u ≤ (1 - 6 / b ^ 4) * n := by
        refine mul_le_mul_of_nonneg_left hu_le_n ?_
        have : 6 / b ^ 4 ≤ 6 / 1000000000000 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb4_ge
        linarith
      exact this.trans ht_ge_n
    have h_log_small : (6 / b ^ 4) * Real.log (1 + 2 * b ^ 2) / 2 ≤ 1 / 10 := by
      have hlog_le : Real.log (1 + 2 * b ^ 2) ≤ 2 * b ^ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 2 * b ^ 2)]
      have h6 : 6 / b ^ 2 ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      calc (6 / b ^ 4) * Real.log (1 + 2 * b ^ 2) / 2
          ≤ (6 / b ^ 4) * (2 * b ^ 2) / 2 := by gcongr
        _ = 6 / b ^ 2 := by field_simp [hb_pos.ne']
        _ ≤ 1 / 10 := h6
    have h_exp_ge : Real.log (1 + 2 * b ^ 2) / 2 - 3 / 5 ≤ (j : ℝ) * (t / (2 * d)) := by
      have ht2d : t / (2 * d) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h_low : (d * Real.log (1 + 2 * b ^ 2) / u - 1) * (t / (2 * d)) ≤
          (j : ℝ) * (t / (2 * d)) :=
        mul_le_mul_of_nonneg_right hj_gt (by positivity)
      have h_alg : (d * Real.log (1 + 2 * b ^ 2) / u - 1) * (t / (2 * d)) =
          (t / u) * Real.log (1 + 2 * b ^ 2) / 2 - t / (2 * d) := by
        field_simp [hd_pos.ne', hu_pos.ne']
      have h_tu : (1 - 6 / b ^ 4) * Real.log (1 + 2 * b ^ 2) / 2 ≤
          (t / u) * Real.log (1 + 2 * b ^ 2) / 2 := by gcongr
      rw [h_alg] at h_low
      linarith
    have h_exp35 : Real.exp (3 / 5 : ℝ) ≤ 2 := by
      have h5 : Real.exp (3 / 5 : ℝ) ^ 5 ≤ 2 ^ 5 := by
        rw [← Real.exp_nat_mul]
        have h3 : (5 : ℕ) * (3 / 5 : ℝ) = (3 : ℕ) * (1 : ℝ) := by norm_num
        rw [h3, Real.exp_nat_mul]
        have hlt := Real.exp_one_lt_three
        calc Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le hlt.le 3
          _ ≤ 2 ^ 5 := by norm_num
      exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) h5
    have h_sqrt2 : Real.sqrt (1 + 2 * b ^ 2) ≥ Real.sqrt 2 * b := by
      rw [show Real.sqrt 2 * b = Real.sqrt (2 * b ^ 2) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hb_pos.le]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h_exp_neg : Real.exp (-(Real.log (1 + 2 * b ^ 2) / 2)) =
        (Real.sqrt (1 + 2 * b ^ 2))⁻¹ := by
      rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
      congr 2; ring
    have h_2_div : 2 / (Real.sqrt 2 * b) ≤ 3 / (2 * b) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq2 : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      nlinarith
    calc (1 - t / (2 * d)) ^ j
        ≤ Real.exp (-(j * (t / (2 * d)))) := h1
      _ ≤ Real.exp (-(Real.log (1 + 2 * b ^ 2) / 2 - 3 / 5)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (3 / 5) * Real.exp (-(Real.log (1 + 2 * b ^ 2) / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (3 / 5) / Real.sqrt (1 + 2 * b ^ 2) := by
          rw [h_exp_neg, ← div_eq_mul_inv]
      _ ≤ 2 / (Real.sqrt 2 * b) :=
          div_le_div₀ (by norm_num) h_exp35 (by positivity) h_sqrt2
      _ ≤ 3 / (2 * b) := h_2_div
  have h_sqrt_qj : √qj ≤ 2 / b := by
    have h1v : 1 - √v ≤ 1 := by linarith [Real.sqrt_nonneg v]
    have h1 : (1 - √v) * (1 - t / (2 * d)) ^ j ≤ 1 * (3 / (2 * b)) := by
      by_cases h1v_nn : 0 ≤ 1 - √v
      · exact mul_le_mul h1v h_pow_le (pow_nonneg hfac_nn j) zero_le_one
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h1v_nn) (pow_nonneg hfac_nn j)).trans
          (by positivity)
    calc √qj ≤ √v + (1 - √v) * (1 - t / (2 * d)) ^ j := hI_bound
      _ ≤ 1 / (2 * b) + 3 / (2 * b) := by linarith
      _ = 2 / b := by ring
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg qj) h_sqrt_qj 2
  rw [Real.sq_sqrt hqj_nn, div_pow] at hsq
  norm_num at hsq
  exact hsq

/-- **Direct finite-group spectral selection (PR `#1401`, `global-upper-span-audit.md` §§2–3,
eqs. (1)–(7)):**
Let a finite group `Γ` act unitarily on `T` by `ρ`, let `pr₀` be a central orthogonal projection
onto `V = range pr₀` of dimension `d = dim V > 0`, and let `U ≤ S` (`u = dim U > 0`, `n = dim S`)
and `P : S →ₗ[ℂ] T` satisfy PR `#1401` eq. (2):
1. projected near-isometry on `U`: `∀ Z ≤ U, dim Z - ε n ≤ ‖pr₀ P pr_Z‖_HS²`;
2. all-translate second moment: `d · ∑_s ‖P* ρ(s) P‖_HS² ≤ |Γ| · (1 + δ) n²`;
3. source-rank share: `(1 - η) n ≤ u` (no freeness of terminal scalar orbits required);
with `1000 ≤ b`, `ε ≤ 5 / b⁴`, `0 ≤ δ ≤ 9 / b⁴`, `η ≤ 1 / b⁸`.

Then there exists a finite translate set `I : Finset Γ` satisfying **PR `#1401` eq. (1)**
(5× sharper than `5 d log (1 + 2 b²)` and without any `u / d → 0` assumption):
`#I · dim U ≤ dim V · log (1 + 2 b²)` and `(1 - 4 / b²) dim V ≤ dim (⨆ s ∈ I, U.map (pr₀ s P))`. -/
theorem exists_few_translates_of_second_moment_sharp {Γ : Type} [Group Γ] [Fintype Γ]
    {ρ : Representation ℂ Γ T}
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    {pr₀ : T →ₗ[ℂ] T} (hpr₀ : pr₀.IsSymmetricProjection)
    (h_comm : ∀ s : Γ, Commute pr₀ (ρ s))
    {P : S →ₗ[ℂ] T} {U : Submodule ℂ S}
    (hV_pos : 0 < finrank ℂ (range pr₀)) (hU_pos : 0 < finrank ℂ U)
    {b ε δ η : ℝ} (hb : 1000 ≤ b)
    (hε : ε ≤ 5 / b ^ 4)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 9 / b ^ 4)
    (hη : η ≤ 1 / b ^ 8)
    (h_isom : ∀ Z : Submodule ℂ S, Z ≤ U →
      (finrank ℂ Z : ℝ) - ε * finrank ℂ S ≤ hilbertSchmidtNorm ((pr₀ ∘ₗ P) ∘ₗ orthoProj Z) ^ 2)
    (h_moment : finrank ℂ (range pr₀) *
        ∑ s : Γ, hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P) ^ 2 ≤
      Fintype.card Γ * ((1 + δ) * (finrank ℂ S : ℝ) ^ 2))
    (h_u : (1 - η) * finrank ℂ S ≤ finrank ℂ U) :
    ∃ I : Finset Γ,
      (#I * finrank ℂ U : ℝ) ≤ finrank ℂ (range pr₀) * Real.log (1 + 2 * b ^ 2) ∧
      (1 - 4 / b ^ 2) * finrank ℂ (range pr₀) ≤
        finrank ℂ ↥(⨆ s ∈ I, U.map (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ P)) := by
  classical
  set V : Submodule ℂ T := range pr₀
  set d : ℝ := (finrank ℂ V : ℝ)
  set u : ℝ := (finrank ℂ U : ℝ)
  set n : ℝ := (finrank ℂ S : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.2 hV_pos
  have hu_pos : 0 < u := Nat.cast_pos.2 hU_pos
  have hn_pos : 0 < n := by
    have : (0 : ℝ) < finrank ℂ U := hu_pos
    exact this.trans_le (Nat.cast_le.2 U.finrank_le)
  have hb_pos : 0 < b := by linarith
  have hb4_pos : 0 < b ^ 4 := by positivity
  have hG_pos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  -- Step 1: Form `A = e P|_U : U →ₗ[ℂ] V` and the proof-device operator `X = min(A A*, Id_V)`.
  let A : U →ₗ[ℂ] V := pr₀.rangeRestrict ∘ₗ P ∘ₗ U.subtype
  have hAA_symm : (A.adjoint ∘ₗ A).IsSymmetric := by
    intro x y
    show ⟪A.adjoint (A x), y⟫_ℂ = ⟪x, A.adjoint (A y)⟫_ℂ
    rw [adjoint_inner_left A y (A x), adjoint_inner_right A x (A y)]
  let f := hAA_symm.eigenvectorBasis (n := finrank ℂ U) rfl
  let ν := hAA_symm.eigenvalues (n := finrank ℂ U) rfl
  have hf_in (j : Fin (finrank ℂ U)) : ⟪f j, f j⟫_ℂ = 1 := by simp
  have hν_eq (j : Fin (finrank ℂ U)) : ν j = ‖A (f j)‖ ^ 2 := by
    have hfj : (A.adjoint ∘ₗ A) (f j) = (ν j : ℂ) • f j := hAA_symm.apply_eigenvectorBasis rfl j
    have h1 : ⟪f j, (A.adjoint ∘ₗ A) (f j)⟫_ℂ = (ν j : ℂ) := by
      rw [hfj, inner_smul_right, hf_in j, mul_one]
    have h2 : ⟪f j, (A.adjoint ∘ₗ A) (f j)⟫_ℂ = ((‖A (f j)‖ ^ 2 : ℝ) : ℂ) := by
      rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp
    exact ofReal_injective (h1.symm.trans h2)
  have hν_nn (j : Fin (finrank ℂ U)) : 0 ≤ ν j := by rw [hν_eq j]; positivity
  let S_pos : Finset (Fin (finrank ℂ U)) := Finset.univ.filter fun j ↦ 0 < ν j
  let w (j : Fin (finrank ℂ U)) : V := ((√(ν j) : ℝ)⁻¹ : ℂ) • A (f j)
  have hw_inner (j k : Fin (finrank ℂ U)) (hj : j ∈ S_pos) (hk : k ∈ S_pos) :
      ⟪w j, w k⟫_ℂ = if j = k then 1 else 0 := by
    have hj_pos : 0 < ν j := (Finset.mem_filter.1 hj).2
    have hfk : (A.adjoint ∘ₗ A) (f k) = (ν k : ℂ) • f k := hAA_symm.apply_eigenvectorBasis rfl k
    have h_in : ⟪A (f j), A (f k)⟫_ℂ = (ν k : ℂ) * ⟪f j, f k⟫_ℂ := by
      rw [← adjoint_inner_right A (f j) (A (f k)), ← comp_apply A.adjoint A, hfk, inner_smul_right]
    simp only [w, inner_smul_left, inner_smul_right, Complex.conj_inv, conj_ofReal, h_in]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, hf_in j, mul_one]
      have hsq : √(ν j) * √(ν j) = ν j := Real.mul_self_sqrt hj_pos.le
      have hne : (√(ν j) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hj_pos).ne'
      have hsq_c : (√(ν j) : ℂ) * (√(ν j) : ℂ) = (ν j : ℂ) := by exact_mod_cast hsq
      field_simp [hne]
      rw [← hsq_c]
      ring
    · rw [ite_eq_right_iff.2 fun h ↦ (hjk h).elim, f.orthonormal.2 hjk, mul_zero, mul_zero,
        mul_zero]
  have hw_ortho : Orthonormal ℂ (fun j : S_pos ↦ w j.1) := by
    rw [orthonormal_iff_ite]
    intro j k
    have h := hw_inner j.1 k.1 j.2 k.2
    by_cases hjk : j = k
    · subst hjk; simpa using h
    · have hne : j.1 ≠ k.1 := fun h' ↦ hjk (Subtype.ext h')
      simpa [hjk, hne] using h
  let X : V →ₗ[ℂ] V :=
    ∑ j ∈ S_pos, ((min (ν j) 1 : ℝ) : ℂ) • (innerSL ℂ (w j)).toLinearMap.smulRight (w j)
  have hX_apply (y : V) : X y = ∑ j ∈ S_pos, ((min (ν j) 1 : ℝ) : ℂ) • ⟪w j, y⟫_ℂ • w j := by
    simp [X]
  have hX_inner (x y : V) :
      ⟪x, X y⟫_ℂ = ∑ j ∈ S_pos, ((min (ν j) 1 : ℝ) : ℂ) * ⟪x, w j⟫_ℂ * ⟪w j, y⟫_ℂ := by
    rw [hX_apply, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, inner_smul_right]
    ring
  have hX_symm : X.IsSymmetric := fun x y ↦ by
    rw [← inner_conj_symm (X x) y, hX_inner, hX_inner, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, conj_ofReal, inner_conj_symm]
    ring
  have hX_inner_self (y : V) :
      ⟪y, X y⟫_ℂ = ((∑ j ∈ S_pos, min (ν j) 1 * ‖⟪w j, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hX_inner, ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ⟪y, w j⟫_ℂ * ⟪w j, y⟫_ℂ = ((‖⟪w j, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm y (w j), mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_assoc, h1, ofReal_mul]
  have hX_pos (y : V) : 0 ≤ (⟪y, X y⟫_ℂ).re := by
    rw [hX_inner_self, ofReal_re]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (le_min (hν_nn j) zero_le_one) (sq_nonneg _)
  have hX_le_one (y : V) : (⟪y, X y⟫_ℂ).re ≤ ‖y‖ ^ 2 := by
    rw [hX_inner_self, ofReal_re]
    calc ∑ j ∈ S_pos, min (ν j) 1 * ‖⟪w j, y⟫_ℂ‖ ^ 2
        ≤ ∑ j ∈ S_pos, 1 * ‖⟪w j, y⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = ∑ j : S_pos, ‖⟪w j.1, y⟫_ℂ‖ ^ 2 := by
          simp_rw [one_mul]
          exact (Finset.sum_coe_sort S_pos fun j ↦ ‖⟪w j, y⟫_ℂ‖ ^ 2).symm
      _ ≤ ‖y‖ ^ 2 := hw_ortho.sum_inner_products_le y
  have hX_le_AA (y : V) : (⟪y, X y⟫_ℂ).re ≤ (⟪y, (A ∘ₗ A.adjoint) y⟫_ℂ).re := by
    rw [hX_inner_self, ofReal_re]
    have hAA_y : (⟪y, (A ∘ₗ A.adjoint) y⟫_ℂ).re = ∑ j : Fin (finrank ℂ U), ‖⟪A (f j), y⟫_ℂ‖ ^ 2 := by
      have h1 : ⟪y, (A ∘ₗ A.adjoint) y⟫_ℂ = ((‖A.adjoint y‖ ^ 2 : ℝ) : ℂ) := by
        rw [comp_apply, ← adjoint_inner_left A (A.adjoint y) y, inner_self_eq_norm_sq_to_K]
        simp
      rw [h1, ofReal_re, ← f.sum_sq_norm_inner_right (A.adjoint y)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [adjoint_inner_right]
    rw [hAA_y]
    calc ∑ j ∈ S_pos, min (ν j) 1 * ‖⟪w j, y⟫_ℂ‖ ^ 2
        ≤ ∑ j ∈ S_pos, ν j * ‖⟪w j, y⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ = ∑ j ∈ S_pos, ‖⟪A (f j), y⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_pos : 0 < ν j := (Finset.mem_filter.1 hj).2
          simp only [w, inner_smul_left, Complex.conj_inv, conj_ofReal, norm_mul, norm_inv,
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
            Real.sq_sqrt hj_pos.le]
          rw [← mul_assoc, mul_inv_cancel₀ hj_pos.ne', one_mul]
      _ ≤ ∑ j : Fin (finrank ℂ U), ‖⟪A (f j), y⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hX_range : range X ≤ range A := by
    rintro _ ⟨y, rfl⟩
    rw [hX_apply]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ⟨f j, rfl⟩))
  -- Step 2: Trace `t = tr X` satisfies `u - ε n ≤ t ≤ min u d` (eq. (4a)).
  set t : ℝ := (trace ℂ V X).re
  have ht_eq : t = ∑ j : Fin (finrank ℂ U), min (ν j) 1 := by
    have h_tr_term (j : Fin (finrank ℂ U)) (hj : j ∈ S_pos) :
        trace ℂ V ((innerSL ℂ (w j)).toLinearMap.smulRight (w j)) = 1 := by
      rw [trace_eq_sum_inner _ (stdOrthonormalBasis ℂ V)]
      have h1 : ∑ i : Fin (finrank ℂ V),
          ⟪stdOrthonormalBasis ℂ V i,
            ((innerSL ℂ (w j)).toLinearMap.smulRight (w j)) (stdOrthonormalBasis ℂ V i)⟫_ℂ =
          ⟪w j, w j⟫_ℂ := by
        calc ∑ i : Fin (finrank ℂ V),
              ⟪stdOrthonormalBasis ℂ V i,
                ((innerSL ℂ (w j)).toLinearMap.smulRight (w j)) (stdOrthonormalBasis ℂ V i)⟫_ℂ
            = ∑ i : Fin (finrank ℂ V),
                ⟪w j, stdOrthonormalBasis ℂ V i⟫_ℂ * ⟪stdOrthonormalBasis ℂ V i, w j⟫_ℂ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [smulRight_apply]
          _ = ⟪w j, w j⟫_ℂ := (stdOrthonormalBasis ℂ V).sum_inner_mul_inner (w j) (w j)
      rw [h1, hw_inner j j hj hj]
      simp
    have h_tr_X : trace ℂ V X = ∑ j ∈ S_pos, ((min (ν j) 1 : ℝ) : ℂ) := by
      simp only [X, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j hj ↦ by rw [h_tr_term j hj, mul_one]
    rw [show t = (trace ℂ V X).re from rfl, h_tr_X, re_sum]
    simp only [ofReal_re]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
    have h0 : ν j = 0 := le_antisymm (not_lt.1 (by simpa [S_pos] using hj_not)) (hν_nn j)
    simp [h0]
  have ht_le_u : t ≤ u := by
    rw [ht_eq]
    calc ∑ j : Fin (finrank ℂ U), min (ν j) 1
        ≤ ∑ _j : Fin (finrank ℂ U), (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = u := by simp [u]
  have ht_le_d : t ≤ d :=
    (re_trace_le_finrank_range_of_le_one hX_symm hX_le_one).trans
      (Nat.cast_le.2 (Submodule.finrank_le (range X)))
  have hu_sub_le_t : u - ε * n ≤ t := by
    let S_lt : Finset (Fin (finrank ℂ U)) := Finset.univ.filter fun j ↦ ν j < 1
    let Z_U : Submodule ℂ U := Submodule.span ℂ (Set.range fun j : S_lt ↦ f j.1)
    let Z : Submodule ℂ S := Z_U.map U.subtype
    have hZ_le : Z ≤ U := Submodule.map_subtype_le U Z_U
    have hZ_li : LinearIndependent ℂ (fun j : S_lt ↦ f j.1) :=
      f.toBasis.linearIndependent.comp (fun j : S_lt ↦ j.1) Subtype.val_injective
    have hZ_dim : finrank ℂ Z = S_lt.card := by
      rw [Submodule.finrank_map_subtype_eq]
      have h1 : finrank ℂ Z_U = Fintype.card S_lt := finrank_span_eq_card hZ_li
      simpa [Fintype.card_coe] using h1
    have hZ_hs : hilbertSchmidtNorm ((pr₀ ∘ₗ P) ∘ₗ orthoProj Z) ^ 2 = ∑ j ∈ S_lt, ν j := by
      let bZ : OrthonormalBasis S_lt ℂ Z :=
        OrthonormalBasis.mk (v := fun j : S_lt ↦ ⟨(f j.1 : S), Submodule.mem_map_of_mem
          (Submodule.subset_span ⟨j, rfl⟩)⟩)
          (by
            rw [orthonormal_iff_ite]
            intro j k
            change ⟪f j.1, f k.1⟫_ℂ = if j = k then 1 else 0
            by_cases hjk : j = k
            · subst hjk; simp
            · have hne : j.1 ≠ k.1 := fun h' ↦ hjk (Subtype.ext h')
              simp [hjk, f.orthonormal.2 hne])
          (by
            rw [top_le_iff]
            refine Submodule.eq_top_of_finrank_eq ?_
            have hli : LinearIndependent ℂ (fun j : S_lt ↦
                (⟨(f j.1 : S), Submodule.mem_map_of_mem
                  (Submodule.subset_span ⟨j, rfl⟩)⟩ : Z)) := by
              refine LinearIndependent.of_comp Z.subtype ?_
              exact hZ_li.map' U.subtype (Submodule.ker_subtype U)
            rw [finrank_span_eq_card hli, hZ_dim, Fintype.card_coe])
      have h_orth_sum : hilbertSchmidtNorm ((pr₀ ∘ₗ P) ∘ₗ orthoProj Z) ^ 2 =
          ∑ j : S_lt, ‖(pr₀ ∘ₗ P) (bZ j : S)‖ ^ 2 := by
        have h_sub_comp : Z.subtype ∘ₗ Z.subtype.adjoint = orthoProj Z := by
          ext x
          apply ext_inner_left ℂ
          intro y
          rw [comp_apply, ← adjoint_inner_left Z.subtype (Z.subtype.adjoint x) y]
          have h1 : ⟪Z.subtype.adjoint y, Z.subtype.adjoint x⟫_ℂ =
              ⟪(Z.subtype.adjoint y : S), x⟫_ℂ := by
            rw [adjoint_inner_right Z.subtype]
            rfl
          have h2 : (Z.subtype.adjoint y : S) = orthoProj Z y := by
            have hmem : orthoProj Z y ∈ Z := Z.starProjection_apply_mem y
            have h_sub : Z.subtype.adjoint y = ⟨orthoProj Z y, hmem⟩ := by
              apply ext_inner_left ℂ
              intro z
              rw [adjoint_inner_right Z.subtype]
              change ⟪(z : S), y⟫_ℂ = ⟪(z : S), (Z.starProjection : S →ₗ[ℂ] S) y⟫_ℂ
              rw [← Z.starProjection_isSymmetric (z : S) y,
                show (Z.starProjection : S →ₗ[ℂ] S) (z : S) = z from
                  Submodule.starProjection_eq_self_iff.2 z.2]
            exact congrArg Subtype.val h_sub
          rw [h1, h2]
          exact Z.starProjection_isSymmetric y x
        have h_res : hilbertSchmidtNorm (((pr₀ ∘ₗ P) ∘ₗ orthoProj Z) ∘ₗ Z.subtype) ^ 2 =
            hilbertSchmidtNorm ((pr₀ ∘ₗ P) ∘ₗ orthoProj Z) ^ 2 := by
          apply ofReal_injective
          rw [hilbertSchmidtNorm_sq_eq_trace, hilbertSchmidtNorm_sq_eq_trace,
            adjoint_comp, comp_assoc]
          conv_lhs => rw [trace_comp_comm']
          simp only [comp_assoc, h_sub_comp]
          simp [adjoint_comp, comp_assoc, orthoProj_comp_self, adjoint_orthoProj]
        rw [← h_res, hilbertSchmidtNorm_sq_eq_sum bZ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [orthoProj, Submodule.starProjection_eq_self_iff.2 (bZ j).2]
      rw [h_orth_sum, ← Finset.sum_coe_sort S_lt]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hν_eq j.1]
      have hbZ_val : (bZ j : S) = (f j.1 : S) := by
        simp [bZ, OrthonormalBasis.coe_mk]
      rw [hbZ_val]
      rfl
    have h_isom_Z := h_isom Z hZ_le
    rw [hZ_dim, hZ_hs] at h_isom_Z
    have h_diff : u - t = ∑ j ∈ S_lt, (1 - ν j) := by
      rw [ht_eq]
      have hu_sum : u = ∑ _j : Fin (finrank ℂ U), (1 : ℝ) := by simp [u]
      rw [hu_sum, ← Finset.sum_sub_distrib]
      have h_sub : ∑ j : Fin (finrank ℂ U), (1 - min (ν j) 1) =
          ∑ j ∈ S_lt, (1 - min (ν j) 1) := by
        refine (Finset.sum_subset (Finset.subset_univ S_lt) fun j _ hj_not ↦ ?_).symm
        have hge : 1 ≤ ν j := not_lt.1 (by simpa [S_lt] using hj_not)
        simp [min_eq_right hge]
      rw [h_sub]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [min_eq_left (Finset.mem_filter.1 hj).2.le]
    have h_sum_lt : ∑ j ∈ S_lt, (1 - ν j) = (S_lt.card : ℝ) - ∑ j ∈ S_lt, ν j := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  -- Step 3: Averaged operator `K = |Γ|⁻¹ ∑_s ρ_V(s) X ρ_V(s)*` and second-moment bound `v` (eq. (4b)).
  have hρ_pres (s : Γ) (y : V) : ρ s y.1 ∈ V := by
    obtain ⟨x, hx⟩ := y.2
    refine ⟨ρ s x, ?_⟩
    have := LinearMap.congr_fun (h_comm s).eq x
    simpa [hx] using this
  let ρV (s : Γ) : V →ₗ[ℂ] V :=
    { toFun := fun y ↦ ⟨ρ s y.1, hρ_pres s y⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (ρ s) x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (ρ s) c x.1) }
  have hρV_unitary (s : Γ) (x y : V) : ⟪ρV s x, ρV s y⟫_ℂ = ⟪x, y⟫_ℂ := hρ s x.1 y.1
  have hρV_inv (s : Γ) (x : V) : ρV s (ρV s⁻¹ x) = x :=
    Subtype.ext (by change ρ s (ρ s⁻¹ x.1) = x.1; exact ρ.self_inv_apply s x.1)
  have hρV_inv' (s : Γ) (x : V) : ρV s⁻¹ (ρV s x) = x :=
    Subtype.ext (by change ρ s⁻¹ (ρ s x.1) = x.1; exact ρ.inv_self_apply s x.1)
  have hρV_adj (s : Γ) : (ρV s).adjoint = ρV s⁻¹ := by
    refine ((eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
    have h := hρV_unitary s (ρV s⁻¹ x) y
    rw [hρV_inv] at h
    exact h.symm
  have hρV_mul' (s : Γ) : ρV s⁻¹ ∘ₗ ρV s = 1 :=
    LinearMap.ext fun x ↦ hρV_inv' s x
  let K : V →ₗ[ℂ] V := (Fintype.card Γ : ℂ)⁻¹ • ∑ s : Γ, ρV s ∘ₗ X ∘ₗ (ρV s).adjoint
  have hK_symm : K.IsSymmetric := by
    intro x y
    simp only [K, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left, inner_smul_right,
      inner_sum, sum_inner, Complex.conj_inv, conj_natCast]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [comp_apply, comp_apply, comp_apply, comp_apply, ← adjoint_inner_right (ρV s),
      hX_symm, adjoint_inner_left (ρV s)]
  have hK_pos (y : V) : 0 ≤ (⟪y, K y⟫_ℂ).re := by
    have h_inv : ((Fintype.card Γ : ℂ)⁻¹) = (((Fintype.card Γ : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    simp only [K, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum,
      h_inv, re_ofReal_mul, re_sum]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ ?_)
    rw [comp_apply, comp_apply, ← adjoint_inner_left (ρV s)]
    exact hX_pos ((ρV s).adjoint y)
  have hK_tr : (trace ℂ V K).re = t := by
    have h_tr : trace ℂ V K = trace ℂ V X := by
      simp only [K, map_smul, map_sum]
      have h_each (s : Γ) : trace ℂ V (ρV s ∘ₗ X ∘ₗ (ρV s).adjoint) = trace ℂ V X := by
        rw [trace_comp_comm', comp_assoc, hρV_adj, hρV_mul']
        exact congrArg (trace ℂ V) (LinearMap.comp_id X)
      simp_rw [h_each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
      have hG_ne : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      field_simp [hG_ne]
    rw [h_tr]
  -- Compare `K` in Loewner order with `T₀ = e (|Γ|⁻¹ ∑ ρ(s) P P* ρ(s)*) e|_V`.
  let M_T : T →ₗ[ℂ] T := (Fintype.card Γ : ℂ)⁻¹ • ∑ s : Γ, (ρ s ∘ₗ P) ∘ₗ (ρ s ∘ₗ P).adjoint
  let T₀ : V →ₗ[ℂ] V := pr₀.rangeRestrict ∘ₗ M_T ∘ₗ V.subtype
  have hMT_symm : M_T.IsSymmetric := by
    intro a b
    simp only [M_T, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left, inner_smul_right,
      inner_sum, sum_inner, Complex.conj_inv, conj_natCast]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    show ⟪(ρ s ∘ₗ P) ((ρ s ∘ₗ P).adjoint a), b⟫_ℂ = ⟪a, (ρ s ∘ₗ P) ((ρ s ∘ₗ P).adjoint b)⟫_ℂ
    rw [← adjoint_inner_right (ρ s ∘ₗ P), adjoint_inner_left (ρ s ∘ₗ P)]
  have h_pr_idem (w : T) : pr₀ (pr₀ w) = pr₀ w :=
    LinearMap.congr_fun hpr₀.isIdempotentElem.eq w
  have hT₀_symm : T₀.IsSymmetric := by
    intro x y
    have hx_pr : pr₀ x.1 = x.1 := by obtain ⟨z, hz⟩ := x.2; rw [← hz, h_pr_idem]
    have hy_pr : pr₀ y.1 = y.1 := by obtain ⟨z, hz⟩ := y.2; rw [← hz, h_pr_idem]
    change ⟪pr₀ (M_T x.1), y.1⟫_ℂ = ⟪x.1, pr₀ (M_T y.1)⟫_ℂ
    calc ⟪pr₀ (M_T x.1), y.1⟫_ℂ
        = ⟪M_T x.1, pr₀ y.1⟫_ℂ := hpr₀.isSymmetric (M_T x.1) y.1
      _ = ⟪M_T x.1, y.1⟫_ℂ := by rw [hy_pr]
      _ = ⟪x.1, M_T y.1⟫_ℂ := hMT_symm x.1 y.1
      _ = ⟪pr₀ x.1, M_T y.1⟫_ℂ := by rw [hx_pr]
      _ = ⟪x.1, pr₀ (M_T y.1)⟫_ℂ := hpr₀.isSymmetric x.1 (M_T y.1)
  have hK_le_T₀ (y : V) : (⟪y, K y⟫_ℂ).re ≤ (⟪y, T₀ y⟫_ℂ).re := by
    have h_inv : ((Fintype.card Γ : ℂ)⁻¹) = (((Fintype.card Γ : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    have hy_pr : pr₀ y.1 = y.1 := by obtain ⟨z, hz⟩ := y.2; rw [← hz, h_pr_idem]
    have h_lhs : (⟪y, K y⟫_ℂ).re =
        (Fintype.card Γ : ℝ)⁻¹ * ∑ s : Γ, (⟪(ρV s).adjoint y, X ((ρV s).adjoint y)⟫_ℂ).re := by
      simp only [K, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum,
        h_inv, re_ofReal_mul, re_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [comp_apply, comp_apply, ← adjoint_inner_left (ρV s)]
    have h_rhs : (⟪y, T₀ y⟫_ℂ).re =
        (Fintype.card Γ : ℝ)⁻¹ * ∑ s : Γ, ‖P.adjoint ((ρ s).adjoint y.1)‖ ^ 2 := by
      have h1 : ⟪y, T₀ y⟫_ℂ = ⟪y.1, M_T y.1⟫_ℂ := by
        change ⟪y.1, pr₀ (M_T y.1)⟫_ℂ = ⟪y.1, M_T y.1⟫_ℂ
        rw [← hpr₀.isSymmetric y.1 (M_T y.1), hy_pr]
      rw [h1]
      simp only [M_T, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum,
        h_inv, re_ofReal_mul, re_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [comp_apply, ← adjoint_inner_left (ρ s ∘ₗ P), adjoint_comp, comp_apply,
        ← RCLike.re_to_complex, ← norm_sq_eq_re_inner]
    rw [h_lhs, h_rhs]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
    set z : V := (ρV s).adjoint y
    have h_AA_le : (⟪z, (A ∘ₗ A.adjoint) z⟫_ℂ).re ≤ ‖P.adjoint z.1‖ ^ 2 := by
      have h1 : (⟪z, (A ∘ₗ A.adjoint) z⟫_ℂ).re = ‖A.adjoint z‖ ^ 2 := by
        rw [comp_apply, ← adjoint_inner_left A (A.adjoint z) z,
          ← RCLike.re_to_complex, ← norm_sq_eq_re_inner]
      rw [h1]
      have h_adj_val : (A.adjoint z : S) = orthoProj U (P.adjoint z.1) := by
        have hz_pr : pr₀ z.1 = z.1 := by obtain ⟨q, hq⟩ := z.2; rw [← hq, h_pr_idem]
        have hmem : orthoProj U (P.adjoint z.1) ∈ U := U.starProjection_apply_mem _
        have h_sub : A.adjoint z = ⟨orthoProj U (P.adjoint z.1), hmem⟩ := by
          apply ext_inner_left ℂ
          intro x
          rw [adjoint_inner_right A x z]
          change ⟪pr₀ (P x.1), z.1⟫_ℂ = ⟪(x : S), (U.starProjection : S →ₗ[ℂ] S) (P.adjoint z.1)⟫_ℂ
          rw [hpr₀.isSymmetric (P x.1) z.1, hz_pr, ← adjoint_inner_right P x.1 z.1,
            ← U.starProjection_isSymmetric x.1 (P.adjoint z.1),
            show (U.starProjection : S →ₗ[ℂ] S) x.1 = x.1 from
              Submodule.starProjection_eq_self_iff.2 x.2]
        exact congrArg Subtype.val h_sub
      have hU_proj : (orthoProj U).IsSymmetricProjection :=
        ⟨orthoProj_comp_self U, U.starProjection_isSymmetric⟩
      have hnorm : ‖A.adjoint z‖ = ‖orthoProj U (P.adjoint z.1)‖ := by
        rw [← h_adj_val]; rfl
      rw [hnorm]
      linarith [norm_sq_eq_add_of_isSymmetricProjection hU_proj (P.adjoint z.1),
        sq_nonneg ‖(1 - orthoProj U) (P.adjoint z.1)‖]
    have hz_val : z.1 = (ρ s).adjoint y.1 := by
      have hz_eq : z = ρV s⁻¹ y := by dsimp only [z]; rw [hρV_adj]
      rw [hz_eq, adjoint_rep_of_unitary hρ]
      rfl
    rw [← hz_val]
    exact (hX_le_AA z).trans h_AA_le
  have hT₀_sq : (trace ℂ V (T₀ ∘ₗ T₀)).re ≤
      (Fintype.card Γ : ℝ)⁻¹ * ∑ s : Γ, hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P) ^ 2 := by
    have h_tr_eq : (trace ℂ V (T₀ ∘ₗ T₀)).re = hilbertSchmidtNorm (pr₀ ∘ₗ M_T ∘ₗ pr₀) ^ 2 := by
      have h_symm_T : (pr₀ ∘ₗ M_T ∘ₗ pr₀).IsSymmetric := by
        intro x y
        rw [comp_apply, comp_apply, comp_apply, comp_apply, hpr₀.isSymmetric _ y,
          hMT_symm, hpr₀.isSymmetric x _]
      have h_tr_sub : trace ℂ V (T₀ ∘ₗ T₀) = trace ℂ T ((pr₀ ∘ₗ M_T ∘ₗ pr₀) ∘ₗ (pr₀ ∘ₗ M_T ∘ₗ pr₀)) := by
        have h_factor : V.subtype ∘ₗ T₀ ∘ₗ pr₀.rangeRestrict = pr₀ ∘ₗ M_T ∘ₗ pr₀ := by
          ext x; simp [T₀, comp_apply]
        calc trace ℂ V (T₀ ∘ₗ T₀)
            = trace ℂ V ((T₀ ∘ₗ pr₀.rangeRestrict) ∘ₗ (V.subtype ∘ₗ T₀)) := by
                congr 1; apply LinearMap.ext; intro y
                change T₀ (T₀ y) = T₀ (pr₀.rangeRestrict (T₀ y).1)
                congr 1; exact Subtype.ext (h_pr_idem _).symm
          _ = trace ℂ T ((V.subtype ∘ₗ T₀) ∘ₗ (T₀ ∘ₗ pr₀.rangeRestrict)) := trace_comp_comm' _ _
          _ = trace ℂ T ((V.subtype ∘ₗ T₀ ∘ₗ pr₀.rangeRestrict) ∘ₗ (V.subtype ∘ₗ T₀ ∘ₗ pr₀.rangeRestrict)) := by
                congr 1; ext x
                change pr₀ (M_T (pr₀ (M_T (pr₀ x)))) = pr₀ (M_T (pr₀ (pr₀ (M_T (pr₀ x)))))
                rw [h_pr_idem]
          _ = trace ℂ T ((pr₀ ∘ₗ M_T ∘ₗ pr₀) ∘ₗ (pr₀ ∘ₗ M_T ∘ₗ pr₀)) := by rw [h_factor]
      have h_hs_T : ((hilbertSchmidtNorm (pr₀ ∘ₗ M_T ∘ₗ pr₀) ^ 2 : ℝ) : ℂ) =
          trace ℂ T ((pr₀ ∘ₗ M_T ∘ₗ pr₀) ∘ₗ (pr₀ ∘ₗ M_T ∘ₗ pr₀)) := by
        rw [hilbertSchmidtNorm_sq_eq_trace, h_symm_T.adjoint_eq]
      rw [h_tr_sub, ← h_hs_T, ofReal_re]
    have h_MT_hs : hilbertSchmidtNorm M_T ^ 2 =
        (Fintype.card Γ : ℝ)⁻¹ * ∑ s : Γ, hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P) ^ 2 := by
      have h_vec : hilbertSchmidtVector M_T =
          (Fintype.card Γ : ℂ)⁻¹ • ∑ s : Γ, hilbertSchmidtVector ((ρ s ∘ₗ P) ∘ₗ (ρ s ∘ₗ P).adjoint) := by
        simp [M_T, map_smul, map_sum]
      rw [hilbertSchmidtNorm, h_vec, norm_smul, norm_inv, Complex.norm_natCast, mul_pow,
        norm_sq_eq_re_inner (𝕜 := ℂ),
        inner_sum_sum_eq_card_mul
          (fun s ↦ ((hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P) ^ 2 : ℝ) : ℂ))
          (inner_hilbertSchmidtVector_translate hρ P),
        ← ofReal_sum, ← ofReal_natCast, ← ofReal_mul, RCLike.re_to_complex, ofReal_re]
      field_simp [hG_pos.ne']
    rw [h_tr_eq, ← h_MT_hs]
    exact pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_comp_proj_le hpr₀ M_T) 2
  have hK_sq_le : d * (trace ℂ V (K ∘ₗ K)).re ≤ (1 + δ) * n ^ 2 := by
    have h1 := re_trace_sq_le_of_loewner hK_symm hT₀_symm hK_pos hK_le_T₀
    have h2 : (trace ℂ V (K ∘ₗ K)).re ≤
        (Fintype.card Γ : ℝ)⁻¹ * ∑ s : Γ, hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P) ^ 2 :=
      h1.trans hT₀_sq
    calc d * (trace ℂ V (K ∘ₗ K)).re
        ≤ d * ((Fintype.card Γ : ℝ)⁻¹ * ∑ s : Γ, hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hd_pos.le
      _ = (Fintype.card Γ : ℝ)⁻¹ * (d * ∑ s : Γ, hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P) ^ 2) := by
          ring
      _ ≤ (Fintype.card Γ : ℝ)⁻¹ * (Fintype.card Γ * ((1 + δ) * n ^ 2)) :=
          mul_le_mul_of_nonneg_left h_moment (by positivity)
      _ = (1 + δ) * n ^ 2 := by field_simp [hG_pos.ne']
  -- Numerical bounds on `t`, `v = d tr(K²)/t² - 1` (eq. (4)).
  have hb4_ge : (1000000000000 : ℝ) ≤ b ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hb 4
    norm_num at this
    linarith
  have h_eps_eta : ε + η ≤ 6 / b ^ 4 := by
    have h1_le_b4 : (1 : ℝ) ≤ b ^ 4 := by linarith
    have h_b8 : 1 / b ^ 8 ≤ 1 / b ^ 4 := by
      refine div_le_div_of_nonneg_left zero_le_one hb4_pos ?_
      have : b ^ 4 * 1 ≤ b ^ 4 * b ^ 4 := mul_le_mul_of_nonneg_left h1_le_b4 hb4_pos.le
      linarith [show b ^ 4 * b ^ 4 = b ^ 8 by ring]
    have h_add : 5 / b ^ 4 + 1 / b ^ 4 = 6 / b ^ 4 := by ring
    linarith
  have ht_ge_n : (1 - 6 / b ^ 4) * n ≤ t := by
    have hmul : (1 - 6 / b ^ 4) * n ≤ (1 - (ε + η)) * n :=
      mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    have : (1 - (ε + η)) * n = (1 - η) * n - ε * n := by ring
    linarith
  have ht_pos : 0 < t := by
    have : (0 : ℝ) < 1 - 6 / b ^ 4 := by
      have : 6 / b ^ 4 ≤ 6 / 1000000000000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb4_ge
      linarith
    exact (mul_pos this hn_pos).trans_le ht_ge_n
  set v : ℝ := d * (trace ℂ V (K ∘ₗ K)).re / t ^ 2 - 1
  have hv_nonneg : 0 ≤ v := by
    -- Cauchy–Schwarz on the eigenvalues of `K`: `t² ≤ d * tr(K²)`.
    let bK := hK_symm.eigenvectorBasis (n := finrank ℂ V) rfl
    let κ := hK_symm.eigenvalues (n := finrank ℂ V) rfl
    have hbK_in (i : Fin (finrank ℂ V)) : ⟪bK i, bK i⟫_ℂ = 1 := by simp
    have hK_t : t = ∑ i : Fin (finrank ℂ V), κ i := by
      rw [← hK_tr, trace_eq_sum_inner _ bK, re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hKi : K (bK i) = (κ i : ℂ) • bK i := hK_symm.apply_eigenvectorBasis rfl i
      rw [hKi, inner_smul_right, hbK_in i, mul_one, ofReal_re]
    have hK_t2 : (trace ℂ V (K ∘ₗ K)).re = ∑ i : Fin (finrank ℂ V), κ i ^ 2 := by
      rw [trace_eq_sum_inner _ bK, re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hKi : K (bK i) = (κ i : ℂ) • bK i := hK_symm.apply_eigenvectorBasis rfl i
      rw [comp_apply, hKi, map_smul, hKi, smul_smul, inner_smul_right, hbK_in i,
        mul_one, ← ofReal_mul, ofReal_re, sq]
    have hcs : t ^ 2 ≤ d * (trace ℂ V (K ∘ₗ K)).re := by
      rw [hK_t, hK_t2]
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (finrank ℂ V)))) (f := κ)
      simpa [d] using h
    dsimp only [v]
    rw [sub_nonneg, one_le_div (sq_pos_of_pos ht_pos)]
    exact hcs
  have hv_le : v ≤ 25 / b ^ 4 := by
    have h1 : d * (trace ℂ V (K ∘ₗ K)).re ≤ (1 + 9 / b ^ 4) * n ^ 2 :=
      hK_sq_le.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg n))
    have h2 : (1 - 12 / b ^ 4) * n ^ 2 ≤ t ^ 2 := by
      have h_sq : 1 - 12 / b ^ 4 ≤ (1 - 6 / b ^ 4) ^ 2 := by
        have h_eq : (1 - 6 / b ^ 4) ^ 2 = 1 - 12 / b ^ 4 + (6 / b ^ 4) ^ 2 := by ring
        linarith [sq_nonneg (6 / b ^ 4)]
      calc (1 - 12 / b ^ 4) * n ^ 2 ≤ ((1 - 6 / b ^ 4) * n) ^ 2 := by
            have := mul_le_mul_of_nonneg_right h_sq (sq_nonneg n)
            linarith [show ((1 - 6 / b ^ 4) * n) ^ 2 = (1 - 6 / b ^ 4) ^ 2 * n ^ 2 by ring]
        _ ≤ t ^ 2 := pow_le_pow_left₀ (by
            have : 6 / b ^ 4 ≤ 6 / 1000000000000 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb4_ge
            exact mul_nonneg (by linarith) hn_pos.le) ht_ge_n 2
    have h3 : 1 + 9 / b ^ 4 ≤ (1 + 25 / b ^ 4) * (1 - 12 / b ^ 4) := by
      have h_small : 300 / b ^ 4 ≤ 4 := by
        have : 300 / b ^ 4 ≤ 300 / 1000000000000 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb4_ge
        linarith
      have hmul : (300 / b ^ 4) * (1 / b ^ 4) ≤ 4 / b ^ 4 := by
        have := mul_le_mul_of_nonneg_right h_small (inv_nonneg.2 hb4_pos.le)
        simpa [one_div, div_eq_mul_inv] using this
      have hexp : (1 + 25 / b ^ 4) * (1 - 12 / b ^ 4) =
          1 + 13 / b ^ 4 - (300 / b ^ 4) * (1 / b ^ 4) := by ring
      have hdiff : 1 + 13 / b ^ 4 - 4 / b ^ 4 = 1 + 9 / b ^ 4 := by ring
      linarith [hexp, hmul, hdiff]
    dsimp only [v]
    rw [sub_le_iff_le_add, div_le_iff₀ (sq_pos_of_pos ht_pos)]
    calc d * (trace ℂ V (K ∘ₗ K)).re ≤ (1 + 9 / b ^ 4) * n ^ 2 := h1
      _ ≤ (1 + 25 / b ^ 4) * ((1 - 12 / b ^ 4) * n ^ 2) := by
          have := mul_le_mul_of_nonneg_right h3 (sq_nonneg n)
          linarith
      _ ≤ (1 + 25 / b ^ 4) * t ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (25 / b ^ 4 + 1) * t ^ 2 := by ring
  -- Step 4: One greedy step (eq. (5)) and `j`-step square-root recurrence (eq. (6)).
  have h_one_step (F : Submodule ℂ V) :
      ∃ s : Γ,
        let q : ℝ := (d - finrank ℂ F) / d
        let q' : ℝ := (d - finrank ℂ ↥(F ⊔ range (ρV s ∘ₗ A))) / d
        √q' ≤ √v + (1 - t / (2 * d)) * (√q - √v) := by
    let Q : V →ₗ[ℂ] V := orthoProj Fᗮ
    have hQ_proj : Q.IsSymmetricProjection :=
      ⟨orthoProj_comp_self Fᗮ, (Fᗮ : Submodule ℂ V).starProjection_isSymmetric⟩
    set q : ℝ := (d - finrank ℂ F) / d
    have hF_orth_dim : (finrank ℂ ↥Fᗮ : ℝ) = d - finrank ℂ F := by
      have h := Submodule.finrank_add_finrank_orthogonal F
      have hcast : (finrank ℂ F : ℝ) + finrank ℂ ↥Fᗮ = d := by
        dsimp only [d]; exact_mod_cast h
      linarith
    have hQ_tr_c : trace ℂ V Q = (finrank ℂ ↥Fᗮ : ℂ) := by
      rw [← ofReal_natCast, ← hilbertSchmidtNorm_orthoProj_sq Fᗮ, hilbertSchmidtNorm_sq_eq_trace,
        adjoint_orthoProj, orthoProj_comp_self]
    have hQ_tr : (trace ℂ V Q).re = d * q := by
      rw [hQ_tr_c, natCast_re, hF_orth_dim]
      dsimp only [q]
      field_simp [hd_pos.ne']
    have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.2 (Nat.cast_le.2 F.finrank_le)) hd_pos.le
    have hq1 : q ≤ 1 := (div_le_one hd_pos).2 (sub_le_self _ (Nat.cast_nonneg _))
    -- Cauchy–Schwarz for `tr(Q K) ≥ t (q - √(q(1-q)v))` (eq. (5)).
    have h_tr_QK : t * (q - √(q * (1 - q) * v)) ≤ (trace ℂ V (Q ∘ₗ K)).re := by
      let Qc : V →ₗ[ℂ] V := Q - (q : ℂ) • (1 : V →ₗ[ℂ] V)
      let Kc : V →ₗ[ℂ] V := K - ((t / d : ℝ) : ℂ) • (1 : V →ₗ[ℂ] V)
      have hQc_symm : Qc.IsSymmetric :=
        hQ_proj.isSymmetric.sub fun x y ↦ by
          change ⟪(q : ℂ) • x, y⟫_ℂ = ⟪x, (q : ℂ) • y⟫_ℂ
          simp only [inner_smul_left, inner_smul_right, conj_ofReal]
      have hKc_symm : Kc.IsSymmetric :=
        hK_symm.sub fun x y ↦ by
          change ⟪((t / d : ℝ) : ℂ) • x, y⟫_ℂ = ⟪x, ((t / d : ℝ) : ℂ) • y⟫_ℂ
          simp only [inner_smul_left, inner_smul_right, conj_ofReal]
      have htr1_c : trace ℂ V (1 : V →ₗ[ℂ] V) = (d : ℂ) := by
        simp [d]
      have htr1 : (trace ℂ V (1 : V →ₗ[ℂ] V)).re = d := by
        rw [htr1_c, ofReal_re]
      have hQc_hs : hilbertSchmidtNorm Qc ^ 2 = d * q * (1 - q) := by
        have h1 : ((hilbertSchmidtNorm Qc ^ 2 : ℝ) : ℂ) = trace ℂ V (Qc ∘ₗ Qc) := by
          rw [hilbertSchmidtNorm_sq_eq_trace, hQc_symm.adjoint_eq]
        have h2 : Qc ∘ₗ Qc = (1 - 2 * (q : ℂ)) • Q + ((q : ℂ) ^ 2) • (1 : V →ₗ[ℂ] V) := by
          have hQQ : Q * Q = Q := orthoProj_comp_self Fᗮ
          change (Q - (q : ℂ) • 1) * (Q - (q : ℂ) • 1) = _
          simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            one_mul, mul_one, hQQ]
          module
        have h3 := congrArg Complex.re h1
        rw [ofReal_re, h2, map_add, map_smul, map_smul, add_re] at h3
        have htrQ : trace ℂ V Q = ((d * q : ℝ) : ℂ) := by
          rw [hQ_tr_c, ← ofReal_natCast, hF_orth_dim]
          congr 1; dsimp only [q]; field_simp [hd_pos.ne']
        rw [htrQ, htr1_c] at h3
        simp only [smul_eq_mul, ← ofReal_mul, ← ofReal_pow, ← ofReal_sub, ← ofReal_one,
          ← ofReal_ofNat, ofReal_re] at h3
        linarith
      have hKc_hs : hilbertSchmidtNorm Kc ^ 2 = t ^ 2 * v / d := by
        have h1 : ((hilbertSchmidtNorm Kc ^ 2 : ℝ) : ℂ) = trace ℂ V (Kc ∘ₗ Kc) := by
          rw [hilbertSchmidtNorm_sq_eq_trace, hKc_symm.adjoint_eq]
        have h2 : Kc ∘ₗ Kc = K ∘ₗ K - ((2 * (t / d) : ℝ) : ℂ) • K +
            (((t / d) ^ 2 : ℝ) : ℂ) • (1 : V →ₗ[ℂ] V) := by
          change (K - ((t / d : ℝ) : ℂ) • 1) * (K - ((t / d : ℝ) : ℂ) • 1) =
            K * K - ((2 * (t / d) : ℝ) : ℂ) • K + (((t / d) ^ 2 : ℝ) : ℂ) • 1
          simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            one_mul, mul_one, ofReal_mul, ofReal_ofNat, ofReal_pow]
          module
        have h3 := congrArg Complex.re h1
        rw [ofReal_re, h2] at h3
        simp only [map_add, map_sub, map_smul, add_re, sub_re, smul_eq_mul, re_ofReal_mul] at h3
        rw [hK_tr, htr1] at h3
        rw [h3]
        dsimp only [v]
        field_simp [hd_pos.ne', ht_pos.ne']
        ring
      have h_tr_diff : (trace ℂ V (Qc ∘ₗ Kc)).re = (trace ℂ V (Q ∘ₗ K)).re - t * q := by
        have h1 : Qc ∘ₗ Kc = Q ∘ₗ K - ((t / d : ℝ) : ℂ) • Q - (q : ℂ) • K +
            ((q * (t / d) : ℝ) : ℂ) • (1 : V →ₗ[ℂ] V) := by
          change (Q - (q : ℂ) • 1) * (K - ((t / d : ℝ) : ℂ) • 1) =
            Q * K - ((t / d : ℝ) : ℂ) • Q - (q : ℂ) • K + ((q * (t / d) : ℝ) : ℂ) • 1
          simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            one_mul, mul_one, ofReal_mul]
          module
        rw [h1]
        simp only [map_add, map_sub, map_smul, add_re, sub_re, smul_eq_mul, re_ofReal_mul]
        rw [hQ_tr, hK_tr, htr1]
        field_simp [hd_pos.ne']
        ring
      have h_cs_sq : |(trace ℂ V (Qc ∘ₗ Kc)).re| ^ 2 ≤ (t * √(q * (1 - q) * v)) ^ 2 := by
        have h_in : ⟪hilbertSchmidtVector Qc, hilbertSchmidtVector Kc⟫_ℂ = trace ℂ V (Qc ∘ₗ Kc) := by
          rw [inner_hilbertSchmidtVector, hQc_symm.adjoint_eq]
        have h_abs : |(trace ℂ V (Qc ∘ₗ Kc)).re| ≤ hilbertSchmidtNorm Qc * hilbertSchmidtNorm Kc := by
          rw [← h_in]
          exact (abs_re_le_norm _).trans (norm_inner_le_norm _ _)
        calc |(trace ℂ V (Qc ∘ₗ Kc)).re| ^ 2
            ≤ (hilbertSchmidtNorm Qc * hilbertSchmidtNorm Kc) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h_abs 2
          _ = hilbertSchmidtNorm Qc ^ 2 * hilbertSchmidtNorm Kc ^ 2 := mul_pow _ _ 2
          _ = (d * q * (1 - q)) * (t ^ 2 * v / d) := by rw [hQc_hs, hKc_hs]
          _ = t ^ 2 * (q * (1 - q) * v) := by field_simp [hd_pos.ne']
          _ = (t * √(q * (1 - q) * v)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg hq0 (sub_nonneg.2 hq1)) hv_nonneg)]
      have h_abs_le : |(trace ℂ V (Qc ∘ₗ Kc)).re| ≤ t * √(q * (1 - q) * v) :=
        le_of_sq_le_sq h_cs_sq (mul_nonneg ht_pos.le (Real.sqrt_nonneg _))
      have h_neg := (abs_le.1 h_abs_le).1
      linarith
    -- Pick `s : Γ` achieving at least the average `tr(Q K)`.
    have h_avg : (trace ℂ V (Q ∘ₗ K)).re =
        (Fintype.card Γ : ℝ)⁻¹ * ∑ s : Γ, (trace ℂ V (Q ∘ₗ ρV s ∘ₗ X ∘ₗ (ρV s).adjoint ∘ₗ Q)).re := by
      have h_inv : ((Fintype.card Γ : ℂ)⁻¹) = (((Fintype.card Γ : ℝ)⁻¹ : ℝ) : ℂ) := by simp
      have h_eq : trace ℂ V (Q ∘ₗ K) =
          (Fintype.card Γ : ℂ)⁻¹ * ∑ s : Γ, trace ℂ V (Q ∘ₗ ρV s ∘ₗ X ∘ₗ (ρV s).adjoint ∘ₗ Q) := by
        have hQ_K : Q ∘ₗ K = (Fintype.card Γ : ℂ)⁻¹ • ∑ s : Γ, Q ∘ₗ ρV s ∘ₗ X ∘ₗ (ρV s).adjoint := by
          ext x; simp [K, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
        rw [hQ_K, map_smul, map_sum, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        calc trace ℂ V (Q ∘ₗ (ρV s ∘ₗ X ∘ₗ (ρV s).adjoint))
            = trace ℂ V ((Q ∘ₗ Q) ∘ₗ (ρV s ∘ₗ X ∘ₗ (ρV s).adjoint)) := by rw [orthoProj_comp_self]
          _ = trace ℂ V (Q ∘ₗ (ρV s ∘ₗ X ∘ₗ (ρV s).adjoint) ∘ₗ Q) := by
              rw [comp_assoc]
              conv_lhs => rw [trace_comp_comm']
              simp only [comp_assoc]
          _ = trace ℂ V (Q ∘ₗ ρV s ∘ₗ X ∘ₗ (ρV s).adjoint ∘ₗ Q) := by
              simp only [comp_assoc]
      rw [h_eq, h_inv, re_ofReal_mul, re_sum]
    have h_sum_ge :
        Fintype.card Γ * (trace ℂ V (Q ∘ₗ K)).re ≤
          ∑ s : Γ, (trace ℂ V (Q ∘ₗ ρV s ∘ₗ X ∘ₗ (ρV s).adjoint ∘ₗ Q)).re := by
      rw [h_avg]
      field_simp [hG_pos.ne']
      exact le_rfl
    obtain ⟨s, -, hs⟩ : ∃ s ∈ (Finset.univ : Finset Γ),
        (trace ℂ V (Q ∘ₗ K)).re ≤ (trace ℂ V (Q ∘ₗ ρV s ∘ₗ X ∘ₗ (ρV s).adjoint ∘ₗ Q)).re :=
      exists_le_of_sum_le univ_nonempty (by rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    refine ⟨s, ?_⟩
    set M_s : V →ₗ[ℂ] V := Q ∘ₗ ρV s ∘ₗ X ∘ₗ (ρV s).adjoint ∘ₗ Q
    have hMs_symm : M_s.IsSymmetric := fun x y ↦ by
      simp only [M_s, comp_apply]
      rw [hQ_proj.isSymmetric _ y, ← adjoint_inner_right (ρV s), hX_symm,
        adjoint_inner_left (ρV s), ← hQ_proj.isSymmetric x _]
    have hMs_le_one (y : V) : (⟪y, M_s y⟫_ℂ).re ≤ ‖y‖ ^ 2 := by
      have h1 : ⟪y, M_s y⟫_ℂ = ⟪(ρV s).adjoint (Q y), X ((ρV s).adjoint (Q y))⟫_ℂ := by
        simp only [M_s, comp_apply]
        rw [← hQ_proj.isSymmetric y _, ← adjoint_inner_left]
      rw [h1]
      have h2 : ‖(ρV s).adjoint (Q y)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        have h_iso : ‖(ρV s).adjoint (Q y)‖ = ‖Q y‖ := by
          rw [hρV_adj, norm_eq_sqrt_re_inner (𝕜 := ℂ), hρV_unitary, ← norm_eq_sqrt_re_inner]
        rw [h_iso]
        linarith [norm_sq_eq_add_of_isSymmetricProjection hQ_proj y, sq_nonneg ‖(1 - Q) y‖]
      exact (hX_le_one _).trans h2
    have hMs_range_le : range M_s ≤ range (Q ∘ₗ ρV s ∘ₗ A) := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := hX_range ⟨(ρV s).adjoint (Q y), rfl⟩
      exact ⟨z, by simp [M_s, comp_apply, hz]⟩
    have h_rank_eq :
        finrank ℂ (range (Q ∘ₗ ρV s ∘ₗ A)) + finrank ℂ F = finrank ℂ ↥(F ⊔ range (ρV s ∘ₗ A)) := by
      have h_ker : ker Q = F := by
        simp [Q, orthoProj, Submodule.ker_starProjection]
      have h_dom : finrank ℂ (range (Q ∘ₗ ρV s ∘ₗ A)) + finrank ℂ ↥(F ⊓ range (ρV s ∘ₗ A)) =
          finrank ℂ (range (ρV s ∘ₗ A)) := by
        have h1 := (Q.domRestrict (range (ρV s ∘ₗ A))).finrank_range_add_finrank_ker
        have hr : range (Q.domRestrict (range (ρV s ∘ₗ A))) = range (Q ∘ₗ ρV s ∘ₗ A) := by
          rw [range_domRestrict, ← range_comp]
        have hk : finrank ℂ (ker (Q.domRestrict (range (ρV s ∘ₗ A)))) =
            finrank ℂ ↥(F ⊓ range (ρV s ∘ₗ A)) := by
          rw [ker_domRestrict, h_ker, ← Submodule.finrank_map_subtype_eq (range (ρV s ∘ₗ A)),
            Submodule.map_comap_subtype, inf_comm]
        rw [hr, hk] at h1
        exact h1
      have h_sup := Submodule.finrank_sup_add_finrank_inf_eq F (range (ρV s ∘ₗ A))
      linarith
    have h_gain_ge : (trace ℂ V (Q ∘ₗ K)).re ≤
        (finrank ℂ ↥(F ⊔ range (ρV s ∘ₗ A)) : ℝ) - finrank ℂ F := by
      have h1 : (trace ℂ V M_s).re ≤ finrank ℂ (range M_s) :=
        re_trace_le_finrank_range_of_le_one hMs_symm hMs_le_one
      have h2 : (finrank ℂ (range M_s) : ℝ) ≤ finrank ℂ (range (Q ∘ₗ ρV s ∘ₗ A)) :=
        mod_cast Submodule.finrank_mono hMs_range_le
      have h3 : (finrank ℂ (range (Q ∘ₗ ρV s ∘ₗ A)) : ℝ) =
          finrank ℂ ↥(F ⊔ range (ρV s ∘ₗ A)) - finrank ℂ F := by
        have : (finrank ℂ (range (Q ∘ₗ ρV s ∘ₗ A)) : ℝ) + finrank ℂ F =
            finrank ℂ ↥(F ⊔ range (ρV s ∘ₗ A)) := by exact_mod_cast h_rank_eq
        linarith
      linarith [hs, h1, h2, h3]
    set q' : ℝ := (d - finrank ℂ ↥(F ⊔ range (ρV s ∘ₗ A))) / d
    have hq'0 : 0 ≤ q' :=
      div_nonneg (sub_nonneg.2 (Nat.cast_le.2 (Submodule.finrank_le _))) hd_pos.le
    have hq'_le : q' ≤ q := by
      refine div_le_div_of_nonneg_right ?_ hd_pos.le
      have : (finrank ℂ F : ℝ) ≤ finrank ℂ ↥(F ⊔ range (ρV s ∘ₗ A)) :=
        mod_cast Submodule.finrank_mono le_sup_left
      linarith
    have h_dq : d * (q - q') = (finrank ℂ ↥(F ⊔ range (ρV s ∘ₗ A)) : ℝ) - finrank ℂ F := by
      dsimp only [q, q']
      field_simp [hd_pos.ne']
      ring
    exact sqrt_greedy_recurrence ht_pos.le ht_le_d hd_pos hv_nonneg hq0 hq'0 hq'_le
      (by rw [h_dq]; exact h_tr_QK.trans h_gain_ge)
  -- Iterate `j` greedy steps from `F₀ = ⊥` (eq. (6)).
  have h_iter (j : ℕ) :
      ∃ I : Finset Γ, #I ≤ j ∧
        √((d - finrank ℂ ↥(⨆ s ∈ I, range (ρV s ∘ₗ A))) / d) ≤
          √v + (1 - √v) * (1 - t / (2 * d)) ^ j := by
    induction j with
    | zero =>
      refine ⟨∅, le_rfl, ?_⟩
      have hbot : (⨆ s ∈ (∅ : Finset Γ), range (ρV s ∘ₗ A)) = ⊥ := by simp
      rw [hbot, finrank_bot]
      simp [div_self hd_pos.ne']
    | succ j ih =>
      obtain ⟨I, hI_card, hI_rec⟩ := ih
      set F : Submodule ℂ V := ⨆ s ∈ I, range (ρV s ∘ₗ A)
      obtain ⟨s, hs⟩ := h_one_step F
      refine ⟨insert s I, (Finset.card_insert_le s I).trans (by omega), ?_⟩
      have h_sup : (⨆ s' ∈ insert s I, range (ρV s' ∘ₗ A)) = F ⊔ range (ρV s ∘ₗ A) := by
        rw [Finset.iSup_insert, sup_comm]
      rw [h_sup]
      have hfac_nn : 0 ≤ 1 - t / (2 * d) := by
        have : t / (2 * d) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        linarith
      calc √((d - finrank ℂ ↥(F ⊔ range (ρV s ∘ₗ A))) / d)
          ≤ √v + (1 - t / (2 * d)) * (√((d - finrank ℂ F) / d) - √v) := hs
        _ ≤ √v + (1 - t / (2 * d)) * ((1 - √v) * (1 - t / (2 * d)) ^ j) := by
            gcongr; linarith
        _ = √v + (1 - √v) * (1 - t / (2 * d)) ^ (j + 1) := by rw [pow_succ]; ring
  -- Step 5: Pick `j = ⌊d * log (1 + 2 * b ^ 2) / u⌋₊` (eqs. (1) & (7)).
  have hlog_nn : 0 ≤ Real.log (1 + 2 * b ^ 2) :=
    Real.log_nonneg (by linarith [sq_nonneg b])
  let j : ℕ := ⌊d * Real.log (1 + 2 * b ^ 2) / u⌋₊
  obtain ⟨I, hI_card, hI_bound⟩ := h_iter j
  refine ⟨I, ?_, ?_⟩
  · -- `#I * u ≤ j * u ≤ d * log (1 + 2 * b ^ 2)` (eq. (1)).
    calc (#I * u : ℝ) ≤ (j : ℝ) * u := mul_le_mul_of_nonneg_right (mod_cast hI_card) hu_pos.le
      _ ≤ (d * Real.log (1 + 2 * b ^ 2) / u) * u :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hu_pos.le
      _ = d * Real.log (1 + 2 * b ^ 2) := div_mul_cancel₀ _ hu_pos.ne'
  · -- Show `√q_j ≤ 2 / b`, hence `q_j ≤ 4 / b ^ 2` (eq. (7)).
    have h_map_eq (s : Γ) : range (ρV s ∘ₗ A) = U.map (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ P) := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, comp_apply]
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩
        refine ⟨x, hx, Subtype.ext ?_⟩
        have := LinearMap.congr_fun (h_comm s).eq (P x)
        simpa [ρV, A] using this
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
        have := LinearMap.congr_fun (h_comm s).eq (P x)
        simpa [ρV, A] using this.symm
    have h_iSup_eq : (⨆ s ∈ I, range (ρV s ∘ₗ A)) =
        ⨆ s ∈ I, U.map (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ P) :=
      iSup_congr fun s ↦ iSup_congr fun _ ↦ h_map_eq s
    rw [h_iSup_eq] at hI_bound
    set qj : ℝ := (d - finrank ℂ ↥(⨆ s ∈ I, U.map (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ P))) / d
    have hqj_nn : 0 ≤ qj :=
      div_nonneg (sub_nonneg.2 (Nat.cast_le.2 (Submodule.finrank_le _))) hd_pos.le
    have hqj_le : qj ≤ 4 / b ^ 2 :=
      sharp_final_bound hb hd_pos hu_pos (Nat.cast_le.2 U.finrank_le) ht_le_d ht_ge_n ht_pos
        hv_le hqj_nn hI_bound
    have h_sub : d - finrank ℂ ↥(⨆ s ∈ I, U.map (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ P)) ≤
        4 / b ^ 2 * d := by
      rwa [show qj = (d - finrank ℂ ↥(⨆ s ∈ I, U.map (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ P))) / d from rfl,
        div_le_iff₀ hd_pos] at hqj_le
    linarith

end DirectFiniteGroupSelection

end New
