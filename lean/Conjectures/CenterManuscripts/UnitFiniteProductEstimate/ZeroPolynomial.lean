import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.ZeroMinor
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.ZeroStatement

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Matveev/ZeroFinal.lean in lean-matveev-theorem v0.2.0
by Javier Cobos del Álamo and the lean-matveev-theorem contributors.
https://github.com/jcobosmeta/lean-matveev-theorem
Headers and namespaces localized for the finite-place proof.
-/

/-!
# Algebraic group derivatives and cosets
The part of the zero estimate needed for multiplicatively independent generators.
-/

open MvPolynomial Finset Module
open scoped Pointwise

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Matveev.Zero

variable {ι : Type*} [Fintype ι]

section Dual

/-- Dual vectors of independent integer vectors. -/
theorem exists_dual {s : ℕ} (m : Fin s → ι → ℤ) (b : ι → ℤ)
    (h : LinearIndependent ℤ (Fin.cons b m : Fin (s + 1) → ι → ℤ)) :
    ∃ v : Fin s → ι → ℂ, (∀ k, dot b (v k) = 0) ∧ ∀ i k, dot (m i) (v k) = if i = k then 1 else 0 := by
  classical
  set f : Fin (s + 1) → (ι → ℚ) := fun i j ↦ ((Fin.cons b m : Fin (s + 1) → ι → ℤ) i j : ℚ) with hf
  have hli : LinearIndependent ℚ f := by
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro c hc i
    refine h c ?_ i
    funext j
    have h2 := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, hf] at h2 ⊢
    simp only [zsmul_eq_mul, smul_eq_mul] at h2 ⊢
    exact_mod_cast h2
  set B := Basis.extend hli.linearIndepOn_id.linearIndependent with hB
  -- the coordinate functionals
  have hφ : ∀ i : Fin (s + 1), ∃ φ : (ι → ℚ) →ₗ[ℚ] ℚ, ∀ k, φ (f k) = if k = i then 1 else 0 := by
    intro i
    set g : Fin (s + 1) → ℚ := fun k ↦ if k = i then 1 else 0 with hg
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend
      ((Finsupp.linearCombination ℚ g).comp hli.repr)
    refine ⟨φ, fun k ↦ ?_⟩
    have hk : f k ∈ Submodule.span ℚ (Set.range f) := Submodule.subset_span ⟨k, rfl⟩
    have h1 := LinearMap.congr_fun hφ ⟨f k, hk⟩
    have h2 : hli.repr ⟨f k, hk⟩ = Finsupp.single k 1 := hli.repr_eq_single k _ rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
    have h3 : φ (f k) = Finsupp.linearCombination ℚ g (hli.repr ⟨f k, hk⟩) := h1
    rw [h3, h2, Finsupp.linearCombination_single, one_smul]
  choose φ hφ using hφ
  set v : Fin s → ι → ℂ := fun k j ↦ ((φ k.succ (Pi.single j 1) : ℚ) : ℂ) with hv
  have hdot : ∀ (x : ι → ℤ) k, dot x (v k) = ((φ k.succ (fun j ↦ (x j : ℚ)) : ℚ) : ℂ) := by
    intro x k
    have h1 : (fun j ↦ (x j : ℚ)) = ∑ j, (x j : ℚ) • Pi.single (M := fun _ ↦ ℚ) j 1 := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, map_sum, dot, Rat.cast_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, Rat.cast_mul, Rat.cast_intCast]
  refine ⟨v, fun k ↦ ?_, fun i k ↦ ?_⟩
  · rw [hdot]
    have h1 := hφ k.succ 0
    rw [ite_eq_right (Fin.succ_ne_zero k).symm] at h1
    have h2 : f 0 = fun j ↦ (b j : ℚ) := rfl
    rw [← h2, h1, Rat.cast_zero]
  · rw [hdot]
    have h1 := hφ k.succ i.succ
    have h2 : f i.succ = fun j ↦ (m i j : ℚ) := rfl
    rw [← h2, h1]
    by_cases hik : i = k
    · rw [ite_eq_left (by rw [hik]), ite_eq_left hik, Rat.cast_one]
    · rw [ite_eq_right (fun h ↦ hik (Fin.succ_injective _ h)), ite_eq_right hik, Rat.cast_zero]

/-- Independent vectors have a nonzero minor. -/
theorem exists_minor {ν : ℕ} (l : Fin ν → ι → ℤ) (hl : LinearIndependent ℤ l) :
    ∃ J : Fin ν ↪ ι, Matrix.det (Matrix.of fun i k ↦ l i (J k)) ≠ 0 := by
  classical
  by_contra! hcon
  -- otherwise the Gram determinant is zero
  set B : Matrix ι (Fin ν) ℝ := Matrix.of fun j i ↦ (l i j : ℝ) with hB
  have h1 : (B.transpose * B).det ≤ 0 := by
    have h2 := ZeroShort.det_le B (Δ := 0) fun J ↦ by
      have h3 : B.submatrix J id = ((Matrix.of fun i k ↦ l i (J k)).map (fun z : ℤ ↦ (z : ℝ))).transpose := rfl
      have h4 : ((Matrix.of fun i k ↦ l i (J k)).map (fun z : ℤ ↦ (z : ℝ))).det =
          ((Matrix.det (Matrix.of fun i k ↦ l i (J k)) : ℤ) : ℝ) :=
        (RingHom.map_det (Int.castRingHom ℝ) _).symm
      rw [h3, Matrix.det_transpose, h4, hcon J]
      simp
    simpa using h2
  have h2 : (B.transpose * B).det = 0 := by
    refine le_antisymm h1 ?_
    have h3 := ZeroShort.factorial_mul_det B
    have h4 : 0 ≤ ∑ f : Fin ν → ι, (B.submatrix f id).det ^ 2 := sum_nonneg fun f _ ↦ sq_nonneg _
    rw [← h3] at h4
    have h5 : (0 : ℝ) < ν.factorial := by exact_mod_cast ν.factorial_pos
    exact nonneg_of_mul_nonneg_right h4 h5
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h2
  refine hy0 (ZeroShort.mulVec_injective l hl (fun _ ↦ 1) (fun _ ↦ one_pos) y ?_)
  have h3 : ∑ j, (B.mulVec y) j ^ 2 = 0 := by
    have h4 : ∑ j, (B.mulVec y) j ^ 2 = y ⬝ᵥ ((B.transpose * B).mulVec y) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
      exact sum_congr rfl fun i _ ↦ sq _
    rw [h4, hy, dotProduct_zero]
  have h5 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp h3
  funext j
  have h6 := pow_eq_zero_iff two_ne_zero |>.mp (h5 j (mem_univ j))
  have h7 : (Matrix.of fun j i ↦ (1 : ℝ) * (l i j : ℝ)) = B := by
    ext j i
    simp [hB]
  rw [h7]
  exact h6

end Dual

section Vanishing

variable [DecidableEq ι]

/-- The exponents `k`, with `μ₀` subtracted from the exponent of `Y₀`. -/
noncomputable def expSub (k : Option ι → ℕ) (μ₀ : ℕ) : Option ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm k - Finsupp.single none μ₀

omit [DecidableEq ι] in
lemma expSub_some (k : Option ι → ℕ) (μ₀ : ℕ) (j : ι) : expSub k μ₀ (some j) = k (some j) := by
  simp [expSub]

omit [DecidableEq ι] in
lemma expSub_zero (k : Option ι → ℕ) (i : Option ι) : expSub k 0 i = k i := by
  simp [expSub]

/-- The polynomial with derivatives, in the coordinates of [M]. -/
noncomputable def derQ (b : ι → ℤ) (j₀ : ι) (L : Option ι → ℕ) (c : (Option ι → ℕ) → ℂ) (μ₀ : ℕ) (μ : ι → ℕ) : R ι :=
  ∑ k ∈ expBox L, monomial (expSub k μ₀)
    (c k * ((k none).descFactorial μ₀ : ℂ) *
      ∏ j ∈ univ.erase j₀, (((b j₀ * k (some j) - b j * k (some j₀) : ℤ)) : ℂ) ^ μ j)

omit [DecidableEq ι] in
lemma ex_sub (k : Option ι → ℕ) (μ₀ : ℕ) :
    ex (expSub k μ₀) = fun j ↦ (k (some j) : ℤ) := by
  funext j
  simp [ex, expSub_some]

omit [DecidableEq ι] in
lemma none_sub (k : Option ι → ℕ) (μ₀ : ℕ) :
    expSub k μ₀ none = k none - μ₀ := by
  simp [expSub]

/-- The derivative of `derQ`. -/
lemma der_derQ {b : ι → ℤ} {j₀ : ι} (hb : b j₀ ≠ 0) (L : Option ι → ℕ) (c : (Option ι → ℕ) → ℂ) (μ₀ : ℕ)
    (μ : ι → ℕ) {w : ℂ × (ι → ℂ)} (hw : w ∈ dirs b) :
    der w (derQ b j₀ L c μ₀ μ) = w.1 • derQ b j₀ L c (μ₀ + 1) μ +
      ∑ j ∈ univ.erase j₀, (w.2 j / b j₀) • derQ b j₀ L c μ₀ (μ + Pi.single j 1) := by
  have hbC : (b j₀ : ℂ) ≠ 0 := by exact_mod_cast hb
  simp only [derQ, map_sum, smul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [der_monomial, ex_sub, none_sub]
  congr 1
  · rw [smul_monomial]
    have he : expSub k μ₀ - Finsupp.single none 1 = expSub k (μ₀ + 1) := by
      rw [expSub, expSub, tsub_tsub, ← Finsupp.single_add]
    rw [he]
    congr 1
    rw [Nat.descFactorial_succ, smul_eq_mul]
    push_cast
    ring
  · simp only [smul_monomial, ← map_sum]
    congr 1
    have hprod : ∀ j ∈ univ.erase j₀, ∏ i ∈ univ.erase j₀,
        (((b j₀ * k (some i) - b i * k (some j₀) : ℤ)) : ℂ) ^ (μ + Pi.single j 1 : ι → ℕ) i =
        (((b j₀ * k (some j) - b j * k (some j₀) : ℤ)) : ℂ) *
          ∏ i ∈ univ.erase j₀, (((b j₀ * k (some i) - b i * k (some j₀) : ℤ)) : ℂ) ^ μ i := by
      intro j hj
      rw [← mul_prod_erase _ _ hj, ← mul_prod_erase (univ.erase j₀)
        (fun i ↦ (((b j₀ * k (some i) - b i * k (some j₀) : ℤ)) : ℂ) ^ μ i) hj]
      have h1 : ∀ i ∈ (univ.erase j₀).erase j,
          (((b j₀ * k (some i) - b i * k (some j₀) : ℤ)) : ℂ) ^ (μ + Pi.single j 1 : ι → ℕ) i =
          (((b j₀ * k (some i) - b i * k (some j₀) : ℤ)) : ℂ) ^ μ i := by
        intro i hi
        rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hi), add_zero]
      rw [prod_congr rfl h1, Pi.add_apply, Pi.single_eq_same, pow_succ]
      ring
    have hdot : dot (fun j ↦ (k (some j) : ℤ)) w.2 =
        ∑ j ∈ univ.erase j₀, (w.2 j / b j₀) * (((b j₀ * k (some j) - b j * k (some j₀) : ℤ)) : ℂ) := by
      have hw' : ∑ j, (b j : ℂ) * w.2 j = 0 := hw
      rw [← add_sum_erase _ _ (mem_univ j₀)] at hw'
      rw [dot, ← add_sum_erase _ _ (mem_univ j₀)]
      have h1 : ∀ j ∈ univ.erase j₀, (w.2 j / b j₀) * (((b j₀ * k (some j) - b j * k (some j₀) : ℤ)) : ℂ) =
          (((k (some j) : ℕ) : ℤ) : ℂ) * w.2 j - ((k (some j₀) : ℂ) / b j₀) * ((b j : ℂ) * w.2 j) := by
        intro j _
        push_cast
        field_simp
      rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum]
      have h2 : ∑ j ∈ univ.erase j₀, (b j : ℂ) * w.2 j = -((b j₀ : ℂ) * w.2 j₀) := by linear_combination hw'
      rw [h2]
      push_cast
      field_simp
      ring
    rw [hdot, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [hprod j hj, smul_eq_mul]
    ring

/-- The span of the derivatives of order `≤ M`. -/
noncomputable def derSpan (b : ι → ℤ) (j₀ : ι) (L : Option ι → ℕ) (c : (Option ι → ℕ) → ℂ) (M : ℕ) :
    Submodule ℂ (R ι) :=
  Submodule.span ℂ {p | ∃ (μ₀ : ℕ) (μ : ι → ℕ), μ j₀ = 0 ∧ μ₀ + ∑ j, μ j ≤ M ∧ p = derQ b j₀ L c μ₀ μ}

lemma op_derSpan {b : ι → ℤ} {j₀ : ι} (hb : b j₀ ≠ 0) (L : Option ι → ℕ) (c : (Option ι → ℕ) → ℂ) (M : ℕ) :
    op b (derSpan b j₀ L c M) ≤ derSpan b j₀ L c (M + 1) := by
  refine op_le (Submodule.span_mono ?_) fun w hw f hf ↦ ?_
  · rintro _ ⟨μ₀, μ, h1, h2, rfl⟩
    exact ⟨μ₀, μ, h1, by omega, rfl⟩
  · have hle : derSpan b j₀ L c M ≤ (derSpan b j₀ L c (M + 1)).comap (der w).toLinearMap := by
      rw [derSpan, Submodule.span_le]
      rintro _ ⟨μ₀, μ, h1, h2, rfl⟩
      show der w (derQ b j₀ L c μ₀ μ) ∈ derSpan b j₀ L c (M + 1)
      rw [der_derQ hb L c μ₀ μ hw]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, h1, by omega, rfl⟩))
        (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, ?_, ?_, rfl⟩))
      · rw [Pi.add_apply, h1, Pi.single_eq_of_ne (ne_of_mem_erase hj).symm, add_zero]
      · simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true]
        omega
    exact hle hf

lemma op_iter_derSpan {b : ι → ℤ} {j₀ : ι} (hb : b j₀ ≠ 0) (L : Option ι → ℕ) (c : (Option ι → ℕ) → ℂ) (M : ℕ) :
    ∀ N, ∀ U ≤ derSpan b j₀ L c N, (op b)^[M] U ≤ derSpan b j₀ L c (N + M) := by
  induction M with
  | zero => exact fun N U hU ↦ hU
  | succ M ih =>
    intro N U hU
    have h1 := ih (N + 1) (op b U) ((op_mono hU).trans (op_derSpan hb L c N))
    rw [Function.iterate_succ_apply]
    have e : N + 1 + M = N + (M + 1) := by ring
    rwa [e] at h1

/-- The point `(1, ϑ)`. -/
noncomputable def ptOf (ϑ : ι → ℂ) (h : ∀ j, ϑ j ≠ 0) : G ι :=
  (Multiplicative.ofAdd 1, fun j ↦ Units.mk0 (ϑ j) (h j))

omit [Fintype ι] [DecidableEq ι] in
lemma add_ptOf_pow (ϑ : ι → ℂ) (h : ∀ j, ϑ j ≠ 0) (x : ℕ) : add (ptOf ϑ h ^ x) = x := by
  rw [add_pow']
  show (x : ℂ) * 1 = x
  rw [mul_one]

/-- `derQ` at `γ^x` is `zeroVal`. -/
lemma ev_derQ (b : ι → ℤ) (j₀ : ι) (L : Option ι → ℕ) (c : (Option ι → ℕ) → ℂ) (μ₀ : ℕ) (μ : ι → ℕ)
    (ϑ : ι → ℂ) (h : ∀ j, ϑ j ≠ 0) (x : ℕ) :
    ev (ptOf ϑ h ^ x) (derQ b j₀ L c μ₀ μ) = zeroVal b j₀ ϑ L c μ₀ μ x := by
  rw [derQ, map_sum, zeroVal]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [ev, eval_monomial, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _), Fintype.prod_option, none_sub]
  have h1 : pt (ptOf ϑ h ^ x) none = x := add_ptOf_pow ϑ h x
  have h2 : ∀ j, pt (ptOf ϑ h ^ x) (some j) ^
      (expSub k μ₀) (some j) = ϑ j ^ (x * k (some j)) := by
    intro j
    have h3 : pt (ptOf ϑ h ^ x) (some j) = ϑ j ^ x := by
      rw [pt_some]
      show ((Units.mk0 (ϑ j) (h j) ^ x : ℂˣ) : ℂ) = _
      rw [Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [h3, pow_mul, expSub_some]
  rw [h1, prod_congr rfl fun j _ ↦ h2 j]
  ring

end Vanishing

section Arithmetic

/-- Distinct cosets, unless there is a collision. -/
lemma not_le_of_no_collision {ν : ℕ} {l : Fin ν → ι → ℤ} {e : Prop} (ϑ : ι → ℂ) (h : ∀ j, ϑ j ≠ 0) {N : ℕ}
    (hcol : ¬ ∃ x, 1 ≤ x ∧ x ≤ N ∧ ¬ e ∧ ∀ i, chi' (l i) (ptOf ϑ h ^ x) = 1) {x x' : ℕ} (hx : x ≤ N)
    (hx' : x' ≤ N) (hne : x ≠ x') : ¬ I (ptOf ϑ h ^ x' • (sub (Set.range l) e : Set (G ι))) ≤
      I (ptOf ϑ h ^ x • (sub (Set.range l) e : Set (G ι))) := by
  intro hle
  set γ := ptOf ϑ h with hγ
  set H := sub (Set.range l) e with hH
  have hpt : γ ^ x ∈ γ ^ x • (H : Set (G ι)) := by
    have := Set.smul_mem_smul_set (a := γ ^ x) H.one_mem
    rwa [smul_eq_mul, mul_one] at this
  have key : ∀ f ∈ I (H : Set (G ι)), ev ((γ ^ x')⁻¹ * γ ^ x) f = 0 := by
    intro f hf
    have h1 : tr (γ ^ x')⁻¹ f ∈ I (γ ^ x' • (H : Set (G ι))) := by
      rw [mem_I_smul, tr_tr, mul_inv_cancel, tr_one]
      exact hf
    have h2 := hle h1 _ hpt
    rwa [ev_tr] at h2
  have hlH : ∀ i, ∀ g ∈ H, chi' (l i) g = 1 := fun i ↦
    chi'_sub_iff.mpr fun w hw ↦ mem_perp.mp hw _ ⟨i, rfl⟩
  have hχ : ∀ i, chi' (l i) (γ ^ x) = chi' (l i) (γ ^ x') := by
    intro i
    have h1 : binom (l i) ∈ I (H : Set (G ι)) := fun g hg ↦
      ev_binom_eq_zero.mpr (hlH i g hg)
    have h2 := ev_binom_eq_zero.mp (key _ h1)
    rw [map_mul, map_inv, inv_mul_eq_one] at h2
    exact h2.symm
  have hadd : ¬ e := by
    intro he
    have h1 : X none ∈ I (H : Set (G ι)) := fun g hg ↦ by
      rw [ev_X_none]
      exact add_eq_zero he g hg
    have h2 := key _ h1
    rw [ev_X_none] at h2
    have h3 : add ((γ ^ x')⁻¹ * γ ^ x) = -(x' : ℂ) + x := by
      rw [add_mul', ← add_ptOf_pow ϑ h x, ← add_ptOf_pow ϑ h x']
      rfl
    have h4 : -(x' : ℂ) + x = 0 := h3.symm.trans h2
    refine hne ?_
    have h5 : (x : ℂ) = x' := by linear_combination h4
    exact_mod_cast h5
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine hcol ⟨x' - x, by omega, by omega, hadd, fun i ↦ ?_⟩
    have h1 : γ ^ x' = γ ^ (x' - x) * γ ^ x := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    have h2 := hχ i
    rw [h1, map_mul] at h2
    exact (right_eq_mul.mp h2)
  · refine hcol ⟨x - x', by omega, by omega, hadd, fun i ↦ ?_⟩
    have h1 : γ ^ x = γ ^ (x - x') * γ ^ x' := by rw [← pow_add, Nat.sub_add_cancel hgt.le]
    have h2 := hχ i
    rw [h1, map_mul] at h2
    exact (mul_eq_right.mp h2)

/-- A vector that is not orthogonal to `perp l` is independent of the `l_i`. -/
lemma linearIndependent_cons {ν : ℕ} {l : Fin ν → ι → ℤ} (hl : LinearIndependent ℤ l) {b : ι → ℤ}
    (hb : ¬ ∀ w ∈ perp (Set.range l), dot b w = 0) :
    LinearIndependent ℤ (Fin.cons b l : Fin (ν + 1) → ι → ℤ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_succ] at hc
  simp only [Fin.cons_zero, Fin.cons_succ] at hc
  have h0 : c 0 = 0 := by
    by_contra hne
    refine hb fun w hw ↦ ?_
    have h1 : c 0 • b ∈ Submodule.span ℤ (Set.range l) := by
      rw [eq_neg_of_add_eq_zero_left hc]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have h2 := dot_eq_zero_of_mem_span h1 hw
    rw [smul_dot] at h2
    exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast hne)
  rw [h0, zero_smul, zero_add] at hc
  exact fun i ↦ Fin.cases h0 (fun i ↦ Fintype.linearIndependent_iff.mp hl _ hc i) i


end Arithmetic
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Matveev.Zero
