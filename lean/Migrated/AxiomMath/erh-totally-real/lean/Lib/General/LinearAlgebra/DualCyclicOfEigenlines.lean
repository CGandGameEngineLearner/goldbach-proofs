import Lib.General.LinearAlgebra.BlockCyclicOfIdeals
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# A dual space that is cyclic modulo an ideal, from eigenlines of the vectors killed by the ideal

Let `O` be a commutative ring acting on a finite-dimensional vector space `V` over a field `k`
through `ρ : O →+* End k V`, let `I` be an ideal of `O` and `V[I]` the vectors killed by `I`.

* `exists_dual_cyclic_mod_of_eigenlines`: if one operator `ρ a₀` is annihilated on `V[I]` by a
  product of distinct linear factors, and each of its eigenspaces in `V[I]` is at most a line,
  then the dual space is cyclic modulo `I`: `V* = k[O] ξ + I · V*` for some `ξ` — the hypothesis
  `h_cot` of `exists_cyclic_of_dual_cyclic_mod_primes` at `I`.
* `exists_dual_cyclic_mod_of_separating_rows`: the same conclusion from data over a larger field
  `Ω`. Suppose `k` has characteristic `p`, `a₀ ^ q - a₀ ∈ I` with `p ∣ q`, `ρ a₀` is annihilated
  on `V` by a product of linear factors over `k` (not necessarily distinct), and `V` is compared
  with `Ω^ι` by a semilinear map `θ` that keeps `k`-independent pairs independent and carries
  `ρ a` to matrices `M a`. If there are rows `G j` over `Ω` that are eigen-rows of `M a₀` on the
  vectors of `Ω^ι` killed by `I`, with distinct eigenvalues, and that separate those vectors,
  then `V* = k[O] ξ + I · V*`.

For `O = 𝓞_E`, `V` the tangent space of the reduction of an abelian scheme with complex
multiplication, `I` a prime `w` above the residue characteristic and `Ω` an algebraically closed
field, the rows are the gradients of Raynaud's generators of the coordinate ring of the kernel of
`w`: they separate the tangent vectors of the kernel and are eigen-rows for the fundamental
characters. No residue field of `k` has to contain `𝓞_E / w`, and nothing has to be descended
from `Ω` to `k` except the statement "at most a line".
-/

noncomputable section

namespace New.Colmez

open Module Polynomial Matrix

variable {O k V : Type*} [CommRing O] [Field k] [AddCommGroup V] [Module k V]

/-- A covector that detects every vector of a stable subspace `U` annihilated by a product of
distinct linear factors, when the eigenspaces in `U` are at most lines. -/
private lemma exists_detecting_covector (T : End k V) (U : Submodule k V)
    (hU : ∀ v ∈ U, T v ∈ U)
    (h_one : ∀ (c : k) (v v' : V), v ∈ U → T v = c • v → v' ∈ U → T v' = c • v' → v ≠ 0 →
      ∃ t : k, v' = t • v) (S : Finset k) :
    ∃ ξ : Dual k V, ∀ v ∈ U, aeval T (∏ c ∈ S, (X - C c)) v = 0 →
      (∀ P : k[X], ξ (aeval T P v) = 0) → v = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, fun v _ h _ ↦ ?_⟩
    rwa [Finset.prod_empty, map_one, one_apply_eq_self] at h
  | insert c S hc ih =>
    obtain ⟨ξ', hξ'⟩ := ih
    -- the vector `T v - c v`
    have h_shift (Q : k[X]) (v : V) : aeval T Q (T v - c • v) = aeval T (Q * (X - C c)) v := by
      rw [map_mul, mul_apply_eq_comp]
      congr 1
      rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply]
    have h_comm (Q Q' : k[X]) (v : V) : aeval T Q (aeval T Q' v) = aeval T Q' (aeval T Q v) := by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]
    -- any covector agreeing with `ξ'` on the vectors killed by the smaller product forces
    -- an eigenvector
    have h_step (ξ : Dual k V)
        (hξ : ∀ x, aeval T (∏ c' ∈ S, (X - C c')) x = 0 → ξ x = ξ' x) (v : V) (hv : v ∈ U)
        (h_prod : aeval T (∏ c' ∈ insert c S, (X - C c')) v = 0)
        (h_all : ∀ P : k[X], ξ (aeval T P v) = 0) : T v = c • v := by
      have h_prod' : aeval T (∏ c' ∈ S, (X - C c')) (T v - c • v) = 0 := by
        have h_ins := Finset.prod_insert (f := fun c' ↦ (X - C c' : k[X])) hc
        rw [h_shift, mul_comm, ← h_ins]
        exact h_prod
      have h0 := hξ' (T v - c • v) (U.sub_mem (hU v hv) (U.smul_mem c hv)) h_prod' fun P ↦ by
        rw [← hξ _ (by rw [h_comm, h_prod', map_zero]), h_shift]
        exact h_all _
      exact sub_eq_zero.1 h0
    by_cases hE : ∃ v₀ ∈ U, T v₀ = c • v₀ ∧ v₀ ≠ 0
    · obtain ⟨v₀, hv₀U, hv₀, hv₀ne⟩ := hE
      obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀ : Dual k V, ξ₀ v₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hv₀ne ((Module.forall_dual_apply_eq_zero_iff k v₀).1 h)
      have h_eval : aeval T (∏ c' ∈ S, (X - C c')) v₀ = (∏ c' ∈ S, (c - c')) • v₀ := by
        rw [Module.End.aeval_apply_of_hasEigenvector
          (⟨Module.End.mem_eigenspace_iff.2 hv₀, hv₀ne⟩ : T.HasEigenvector c v₀), eval_prod]
        simp only [eval_sub, eval_X, eval_C]
      have h_ne : (∏ c' ∈ S, (c - c')) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun c' hc' ↦ sub_ne_zero.2 fun h ↦ hc (h ▸ hc')
      let η : Dual k V := ξ₀ ∘ₗ aeval T (∏ c' ∈ S, (X - C c'))
      have hη : η v₀ ≠ 0 := by
        change ξ₀ (aeval T (∏ c' ∈ S, (X - C c')) v₀) ≠ 0
        rw [h_eval, map_smul, smul_eq_mul]
        exact mul_ne_zero h_ne hξ₀
      have hη0 (x : V) (hx : aeval T (∏ c' ∈ S, (X - C c')) x = 0) : η x = 0 := by
        change ξ₀ (aeval T (∏ c' ∈ S, (X - C c')) x) = 0
        rw [hx, map_zero]
      -- a covector agreeing with `ξ'` there and not vanishing at `v₀`
      obtain ⟨ξ, hξ, hξv₀⟩ : ∃ ξ : Dual k V,
          (∀ x, aeval T (∏ c' ∈ S, (X - C c')) x = 0 → ξ x = ξ' x) ∧ ξ v₀ ≠ 0 := by
        by_cases h : ξ' v₀ = 0
        · refine ⟨ξ' + η, fun x hx ↦ ?_, ?_⟩
          · rw [LinearMap.add_apply, hη0 x hx, add_zero]
          · rw [LinearMap.add_apply, h, zero_add]
            exact hη
        · exact ⟨ξ', fun _ _ ↦ rfl, h⟩
      refine ⟨ξ, fun v hv h_prod h_all ↦ ?_⟩
      obtain ⟨t, rfl⟩ := h_one c v₀ v hv₀U hv₀ hv (h_step ξ hξ v hv h_prod h_all) hv₀ne
      have h1 := h_all 1
      rw [map_one, one_apply_eq_self, map_smul, smul_eq_mul] at h1
      rw [(mul_eq_zero.1 h1).resolve_right hξv₀, zero_smul]
    · refine ⟨ξ', fun v hv h_prod h_all ↦ ?_⟩
      by_contra hne
      exact hE ⟨v, hv, h_step ξ' (fun _ _ ↦ rfl) v hv h_prod h_all, hne⟩

variable [FiniteDimensional k V]

/-- **A dual space that is cyclic modulo an ideal, from eigenlines.** If `ρ a₀` is annihilated on
the vectors killed by `I` by a product of distinct linear factors and each of its eigenspaces
there is at most a line, then `V* = k[O] ξ + I · V*` for some covector `ξ`. -/
theorem exists_dual_cyclic_mod_of_eigenlines (ρ : O →+* End k V) (I : Ideal O) (a₀ : O)
    (S : Finset k)
    (h_split : ∀ v, (∀ b ∈ I, ρ b v = 0) → aeval (ρ a₀) (∏ c ∈ S, (X - C c)) v = 0)
    (h_one : ∀ (c : k) (v v' : V), (∀ b ∈ I, ρ b v = 0) → ρ a₀ v = c • v →
      (∀ b ∈ I, ρ b v' = 0) → ρ a₀ v' = c • v' → v ≠ 0 → ∃ t : k, v' = t • v) :
    ∃ ξ : Dual k V,
      ⊤ ≤ Submodule.span k (Set.range fun a : O ↦ ξ ∘ₗ ρ a) ⊔ dualSMul ρ I := by
  have h_comm (a b : O) (x : V) : ρ a (ρ b x) = ρ b (ρ a x) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]
  -- the vectors killed by `I`
  let U : Submodule k V :=
    { carrier := {v | ∀ b ∈ I, ρ b v = 0}
      add_mem' := fun {v v'} hv hv' b hb ↦ by rw [map_add, hv b hb, hv' b hb, add_zero]
      zero_mem' := fun b _ ↦ map_zero _
      smul_mem' := fun c v hv b hb ↦ by rw [map_smul, hv b hb, smul_zero] }
  obtain ⟨ξ, hξ⟩ := exists_detecting_covector (ρ a₀) U
    (fun v hv b hb ↦ by rw [h_comm, hv b hb, map_zero])
    (fun c v v' hv hTv hv' hTv' hne ↦ h_one c v v' hv hTv hv' hTv' hne) S
  refine ⟨ξ, ?_⟩
  have h_co : (Submodule.span k (Set.range fun a : O ↦ ξ ∘ₗ ρ a) ⊔
      dualSMul ρ I).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_dualCoannihilator] at hv
    have hvU : ∀ b ∈ I, ρ b v = 0 := fun b hb ↦
      (Module.forall_dual_apply_eq_zero_iff k (ρ b v)).1 fun ζ ↦
        hv (ζ ∘ₗ ρ b) (Submodule.mem_sup_right (comp_mem_dualSMul ρ hb ζ))
    refine hξ v hvU (h_split v hvU) fun P ↦ ?_
    rw [aeval_eq_sum_range, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h1 := hv (ξ ∘ₗ ρ (a₀ ^ j)) (Submodule.mem_sup_left (Submodule.subset_span ⟨a₀ ^ j, rfl⟩))
    rw [LinearMap.smul_apply, map_smul, ← map_pow]
    change (P.coeff j) • ξ (ρ (a₀ ^ j) v) = 0
    change ξ (ρ (a₀ ^ j) v) = 0 at h1
    rw [h1, smul_zero]
  have h_eq := Subspace.dualCoannihilator_dualAnnihilator_eq
    (W := Submodule.span k (Set.range fun a : O ↦ ξ ∘ₗ ρ a) ⊔ dualSMul ρ I)
  rw [h_co, Submodule.dualAnnihilator_bot] at h_eq
  exact h_eq.le

/-- **A dual space that is cyclic modulo an ideal, from separating eigen-rows over a larger
field.** -/
theorem exists_dual_cyclic_mod_of_separating_rows {Ω ι ι₀ J : Type*} [Field Ω] [Fintype ι]
    [Fintype ι₀] (ρ : O →+* End k V) (I : Ideal O) (a₀ : O) (p q : ℕ) [CharP k p] (hpq : p ∣ q)
    (hq : a₀ ^ q - a₀ ∈ I) (c : ι₀ → k)
    (h_ann : ∀ v, aeval (ρ a₀) (∏ i, (X - C (c i))) v = 0)
    (φ : k →+* Ω) (θ : V →ₛₗ[φ] (ι → Ω)) (M : O → Matrix ι ι Ω)
    (h_equiv : ∀ a v, θ (ρ a v) = M a *ᵥ θ v)
    (h_li : ∀ b : Fin 2 → V, LinearIndependent k b → LinearIndependent Ω (θ ∘ b))
    (G : J → ι → Ω) (μ : J → Ω) (hμ : Function.Injective μ)
    (h_eig : ∀ (j : J) (v : ι → Ω), (∀ b ∈ I, M b *ᵥ v = 0) →
      G j ⬝ᵥ (M a₀ *ᵥ v) = μ j * (G j ⬝ᵥ v))
    (h_sep : ∀ v : ι → Ω, (∀ b ∈ I, M b *ᵥ v = 0) → (∀ j, G j ⬝ᵥ v = 0) → v = 0) :
    ∃ ξ : Dual k V,
      ⊤ ≤ Submodule.span k (Set.range fun a : O ↦ ξ ∘ₗ ρ a) ⊔ dualSMul ρ I := by
  classical
  refine exists_dual_cyclic_mod_of_eigenlines ρ I a₀ (Finset.univ.image c) ?_ ?_
  · -- the product of the distinct linear factors annihilates the vectors killed by `I`
    intro v hv
    set D : k[X] := ∏ i, (X - C (c i)) with hD
    set R : k[X] := X ^ q - X with hR
    set Pr : k[X] := ∏ c' ∈ Finset.univ.image c, (X - C c') with hPr
    have hRv : aeval (ρ a₀) R v = 0 := by
      have h1 : aeval (ρ a₀) R = ρ (a₀ ^ q - a₀) := by
        rw [hR, map_sub, map_pow, aeval_X, map_sub, map_pow]
      rw [h1]
      exact hv _ hq
    have h_gcd : aeval (ρ a₀) (EuclideanDomain.gcd D R) v = 0 := by
      rw [EuclideanDomain.gcd_eq_gcd_ab, map_add, LinearMap.add_apply, mul_comm D, mul_comm R,
        map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h_ann v, hRv, map_zero,
        map_zero, add_zero]
    have h_sq : Squarefree (EuclideanDomain.gcd D R) :=
      (galois_poly_separable p q hpq).squarefree.squarefree_of_dvd
        (EuclideanDomain.gcd_dvd_right D R)
    have hD_dvd : D ∣ Pr ^ Fintype.card ι₀ := by
      rw [hD, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦
        Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem c (Finset.mem_univ i))
    by_cases h_card : Fintype.card ι₀ = 0
    · -- no factor at all: `V` is zero
      have hv0 : v = 0 := by
        have h1 := h_ann v
        have hD1 : D = 1 := by
          have : IsEmpty ι₀ := Fintype.card_eq_zero_iff.1 h_card
          rw [hD, Finset.univ_eq_empty, Finset.prod_empty]
        rw [hD1, map_one, one_apply_eq_self] at h1
        exact h1
      rw [hv0, map_zero]
    · obtain ⟨Q, hQ⟩ := (h_sq.dvd_pow_iff_dvd h_card).1
        ((EuclideanDomain.gcd_dvd_left D R).trans hD_dvd)
      rw [hQ, mul_comm, map_mul, mul_apply_eq_comp, h_gcd, map_zero]
  · -- the eigenspaces among the vectors killed by `I` are at most lines
    intro c₀ v v' hv hTv hv' hTv' hne
    by_contra h_not
    push Not at h_not
    have h_ind : LinearIndependent k ![v, v'] :=
      (LinearIndependent.pair_iff' hne).2 fun t h ↦ h_not t h.symm
    have h_indΩ := h_li _ h_ind
    have h_comp : θ ∘ ![v, v'] = ![θ v, θ v'] := by
      funext i
      fin_cases i <;> rfl
    rw [h_comp] at h_indΩ
    have hθv : θ v ≠ 0 := by
      have h := h_indΩ.ne_zero 0
      exact h
    have h_killed (x : V) (hx : ∀ b ∈ I, ρ b x = 0) : ∀ b ∈ I, M b *ᵥ θ x = 0 := fun b hb ↦ by
      rw [← h_equiv, hx b hb, map_zero]
    have h_rel (x : V) (hx : ∀ b ∈ I, ρ b x = 0) (hTx : ρ a₀ x = c₀ • x) (j : J) :
        (μ j - φ c₀) * (G j ⬝ᵥ θ x) = 0 := by
      have h1 := h_eig j (θ x) (h_killed x hx)
      rw [← h_equiv, hTx, map_smulₛₗ, dotProduct_smul, smul_eq_mul] at h1
      rw [sub_mul, ← h1, sub_self]
    -- the row that sees `θ v`
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, G j₀ ⬝ᵥ θ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hθv (h_sep _ (h_killed v hv) h)
    have hμ₀ : μ j₀ = φ c₀ :=
      sub_eq_zero.1 ((mul_eq_zero.1 (h_rel v hv hTv j₀)).resolve_right hj₀)
    have h_other (x : V) (hx : ∀ b ∈ I, ρ b x = 0) (hTx : ρ a₀ x = c₀ • x) (j : J) (hj : j ≠ j₀) :
        G j ⬝ᵥ θ x = 0 :=
      (mul_eq_zero.1 (h_rel x hx hTx j)).resolve_left
        (sub_ne_zero.2 fun h ↦ hj (hμ (h.trans hμ₀.symm)))
    have h_zero : θ v' - ((G j₀ ⬝ᵥ θ v') / (G j₀ ⬝ᵥ θ v)) • θ v = 0 := by
      refine h_sep _ (fun b hb ↦ ?_) fun j ↦ ?_
      · rw [mulVec_sub, mulVec_smul, h_killed v hv b hb, h_killed v' hv' b hb, smul_zero,
          sub_zero]
      · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        by_cases hj : j = j₀
        · rw [hj, div_mul_cancel₀ _ hj₀, sub_self]
        · rw [h_other v hv hTv j hj, h_other v' hv' hTv' j hj, mul_zero, sub_zero]
    exact (LinearIndependent.pair_iff' hθv).1 h_indΩ _ (sub_eq_zero.1 h_zero).symm

end New.Colmez
