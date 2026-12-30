import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CyclicFourierFejer

/-!
# Rank-1 Determinant, Adjugate, and Conditional Hitting Identities

Pure finite-dimensional linear algebra establishing the exact determinant and adjugate
identities for products of independent Bernoulli transposition matrices interleaved with
fixed matrices:

1. Exact rank-1 determinant identity:
   `det (A + t • vecMulVec u v) = det A + t * ∑ i, u i * det (A.updateRow i v)`.
2. Expectation of determinant, adjugate, and left-multiplied adjugate under products of
   independent Bernoulli swap matrices:
   `E[det (A + B * Π * C)] = det (A + B * M * C)`,
   `E[adjugate (A + B * Π * C)] = adjugate (A + B * M * C)`,
   `E[(Π * adjugate (A - C * Π)) i t] = (M * adjugate (A - C * M)) i t`.
3. Cycle determinant formula:
   `det (1 - diagonal d * permMat σ) = ∏ C ∈ permCycles σ, (1 - ∏ x ∈ C, d x)`.
4. Sub-stochastic maximum principle: invertibility, positivity of determinant, entrywise
   nonnegativity, and row/column sum bounds for `(1 - Q)⁻¹`.
5. Exact conditional expectation formulas for:
   - eq (35) (`T = ∅` soft-pin resolvent expectation),
   - §15.1 single-pin hitting probability vector `f = (1 - a D P₀)⁻¹ 1_x`,
   - §2 multi-pin return probability `∑ i ∈ T, a ^ returnTime σ T i` leading to eq (6).
-/

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det

open Finset Matrix
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CyclicFourierFejer

section Rank1DetIdentity

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Replacing rows in `S` of `A` by `A i + (t * u i) • v` while keeping row `k ∉ S` equal to `v`
does not change the determinant. -/
private lemma det_updateRow_rankOne_invariant (A : Matrix α α ℝ) (u v : α → ℝ) (t : ℝ)
    (k : α) (S : Finset α) (hk : k ∉ S) :
    (Matrix.of fun i => if i = k then v else if i ∈ S then A i + (t * u i) • v else A i).det =
      (A.updateRow k v).det := by
  induction S using Finset.induction_on with
  | empty =>
    congr 1
    ext i j
    by_cases hik : i = k <;> simp [hik]
  | @insert a s has ih =>
    have hka : k ≠ a := fun h => hk (h ▸ mem_insert_self a s)
    have hks : k ∉ s := fun h => hk (mem_insert_of_mem h)
    let M₁ : Matrix α α ℝ :=
      Matrix.of fun i => if i = k then v else if i ∈ s then A i + (t * u i) • v else A i
    have hM_eq : (Matrix.of fun i =>
        if i = k then v else if i ∈ insert a s then A i + (t * u i) • v else A i) =
        M₁.updateRow a (M₁ a + (t * u a) • M₁ k) := by
      ext i j
      by_cases hia : i = a
      · subst hia
        simp [M₁, hka.symm, has]
      · by_cases hik : i = k <;> simp [M₁, Matrix.updateRow_apply, hia, hik, hka]
    rw [hM_eq, Matrix.det_updateRow_add_smul_self M₁ hka.symm (t * u a)]
    exact ih hks

/-- Inductive row-by-row expansion of `det (A + t • vecMulVec u v)`. -/
private lemma det_add_smul_rankOne_finset (A : Matrix α α ℝ) (u v : α → ℝ) (t : ℝ)
    (S : Finset α) :
    (Matrix.of fun i => if i ∈ S then A i + (t * u i) • v else A i).det =
      A.det + t * ∑ i ∈ S, u i * (A.updateRow i v).det := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, ↓reduceIte, sum_empty, mul_zero, add_zero]
    rfl
  | @insert a s has ih =>
    let M₁ : Matrix α α ℝ := Matrix.of fun i => if i ∈ s then A i + (t * u i) • v else A i
    have hM_eq : (Matrix.of fun i => if i ∈ insert a s then A i + (t * u i) • v else A i) =
        M₁.updateRow a (A a + (t * u a) • v) := by
      ext i j
      simp only [M₁, Matrix.of_apply, Matrix.updateRow_apply]
      by_cases hia : i = a
      · subst hia; simp only [mem_insert_self, ↓reduceIte]
      · simp only [hia, ↓reduceIte, mem_insert, false_or]
    have hM1_eq : M₁.updateRow a (A a) = M₁ := by
      ext i j
      simp only [M₁, Matrix.of_apply, Matrix.updateRow_apply]
      by_cases hia : i = a
      · subst hia; simp only [↓reduceIte, has]
      · simp only [hia, ↓reduceIte]
    have hM1_v : M₁.updateRow a v =
        Matrix.of fun i => if i = a then v else if i ∈ s then A i + (t * u i) • v else A i := by
      ext i j
      by_cases hia : i = a <;> simp [M₁, hia]
    rw [hM_eq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hM1_eq, ih, hM1_v,
      det_updateRow_rankOne_invariant A u v t a s has, sum_insert has]
    ring

/-- Exact Matrix Determinant Lemma for arbitrary (not necessarily invertible) `A` and rank-1
perturbation `t • vecMulVec u v`. -/
theorem det_add_smul_vecMulVec (A : Matrix α α ℝ) (u v : α → ℝ) (t : ℝ) :
    (A + t • Matrix.vecMulVec u v).det =
      A.det + t * ∑ i : α, u i * (A.updateRow i v).det := by
  have hEq : A + t • Matrix.vecMulVec u v =
      Matrix.of fun i => if i ∈ (univ : Finset α) then A i + (t * u i) • v else A i := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.of_apply,
      mem_univ, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hEq, det_add_smul_rankOne_finset]

/-- Affine dependence of `det (A + t • vecMulVec u v)` on `t`. -/
theorem det_add_smul_vecMulVec_affine (A : Matrix α α ℝ) (u v : α → ℝ) (t : ℝ) :
    (A + t • Matrix.vecMulVec u v).det =
      (1 - t) * A.det + t * (A + Matrix.vecMulVec u v).det := by
  have h1 := det_add_smul_vecMulVec A u v t
  have h2 := det_add_smul_vecMulVec A u v 1
  simp only [one_smul, one_mul] at h2
  rw [h1, h2]
  ring

/-- Rank-1 update along a single row `t` equals `det A - (X * adjugate A) i t`. -/
theorem det_sub_single_row_eq (A X : Matrix α α ℝ) (i t : α) :
    (A - Matrix.vecMulVec (Pi.single t 1) (X i)).det =
      A.det - (X * A.adjugate) i t := by
  have h1 := det_add_smul_vecMulVec A (Pi.single t 1) (X i) (-1)
  have hsub : A + (-1 : ℝ) • Matrix.vecMulVec (Pi.single t 1) (X i) =
      A - Matrix.vecMulVec (Pi.single t 1) (X i) := by
    ext r c; simp [sub_eq_add_neg]
  rw [hsub] at h1
  rw [h1]
  have hsum : ∑ r : α, ((Pi.single t (1 : ℝ) : α → ℝ) r) * (A.updateRow r (X i)).det =
      (A.updateRow t (X i)).det := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro r _ hrt; simp [Pi.single_eq_of_ne hrt]
    · intro ht; exact absurd (mem_univ t) ht
  rw [hsum]
  have hrow : X i = ∑ k : α, X i k • Pi.single k (1 : ℝ) := by
    ext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single c]
    · simp
    · intro k _ hkc; simp [hkc.symm]
    · intro hc; exact absurd (mem_univ c) hc
  have hdet_row_finset : ∀ S : Finset α,
      (A.updateRow t (∑ k ∈ S, X i k • Pi.single k (1 : ℝ))).det =
        ∑ k ∈ S, X i k * A.adjugate k t := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero t (fun j => by simp)
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        ← Matrix.adjugate_apply, ih, Finset.sum_insert hks]
  have hdet_row : (A.updateRow t (X i)).det = (X * A.adjugate) i t := by
    conv_lhs => rw [hrow]
    rw [hdet_row_finset univ, Matrix.mul_apply]
  rw [hdet_row]
  ring

/-- Left-multiplying `vecMulVec u v` by `L` and right-multiplying by `R` keeps it rank 1. -/
theorem mul_vecMulVec_mul (L R : Matrix α α ℝ) (u v : α → ℝ) :
    L * Matrix.vecMulVec u v * R = Matrix.vecMulVec (L *ᵥ u) (Rᵀ *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  rw [Finset.sum_mul]
  trans ∑ x : α, ∑ y : α, L i y * u y * (v x * R x j)
  · apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro y _; ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring

end Rank1DetIdentity

section SwapProducts

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Transposition permutation matrix for `(u, v)`. -/
def swapMat (u v : α) : Matrix α α ℝ :=
  permMat (Equiv.swap u v)

/-- `swapMat u v - 1` is negative of a symmetric rank-1 matrix (even when `u = v`). -/
theorem swapMat_sub_one_eq (u v : α) :
    swapMat u v - 1 =
      (-1 : ℝ) • Matrix.vecMulVec (Pi.single u (1 : ℝ) - Pi.single v 1)
        (Pi.single u (1 : ℝ) - Pi.single v 1) := by
  ext i j
  simp only [swapMat, permMat, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hiu : i = u
    · subst i
      rw [Equiv.swap_apply_left]
      by_cases hjv : j = v
      · subst j; simp [huv, Ne.symm huv]
      · by_cases hju : j = u
        · subst j; simp [huv, Ne.symm huv]
        · simp [hjv, hju, Ne.symm hjv, Ne.symm hju]
    · by_cases hiv : i = v
      · subst i
        rw [Equiv.swap_apply_right]
        by_cases hju : j = u
        · subst j; simp [huv, Ne.symm huv]
        · by_cases hjv : j = v
          · subst j; simp [huv, Ne.symm huv]
          · simp [hju, hjv, Ne.symm hju, Ne.symm hjv]
      · rw [Equiv.swap_apply_of_ne_of_ne hiu hiv]
        by_cases hij : i = j
        · subst j; simp [hiu, hiv]
        · simp [hiu, hiv, hij]

/-- Bernoulli product weight over `Fin K`. -/
def bernProdWeight {K : ℕ} (p : Fin K → ℝ) (ω : Fin K → Bool) : ℝ :=
  ∏ k : Fin K, if ω k then p k else 1 - p k

theorem bernProdWeight_nonneg {K : ℕ} {p : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (ω : Fin K → Bool) :
    0 ≤ bernProdWeight p ω := by
  unfold bernProdWeight
  apply Finset.prod_nonneg
  intro k _
  have := hp k
  split_ifs <;> linarith

theorem sum_bernProdWeight_eq_one {K : ℕ} (p : Fin K → ℝ) :
    ∑ ω : Fin K → Bool, bernProdWeight p ω = 1 := by
  unfold bernProdWeight
  rw [← Fintype.prod_sum (fun (k : Fin K) (b : Bool) => if b then p k else 1 - p k)]
  apply Finset.prod_eq_one
  intro k _
  simp [Fintype.sum_bool]

/-- Matrix product `F 0 * S₀(ω 0) * F 1 * ... * S_{K-1}(ω (K-1)) * F K`. -/
def swapProd : ∀ {K : ℕ}, (Fin (K + 1) → Matrix α α ℝ) → (Fin K → α × α) →
    (Fin K → Bool) → Matrix α α ℝ
  | 0, F, _, _ => F 0
  | K + 1, F, edges, ω =>
    F 0 * (if ω 0 then swapMat (edges 0).1 (edges 0).2 else 1) *
      swapProd (fun k => F k.succ) (fun k => edges k.succ) (fun k => ω k.succ)

/-- Mean matrix product with each switch replaced by `(1 - p k) • 1 + p k • swapMat`. -/
def meanSwapProd : ∀ {K : ℕ}, (Fin (K + 1) → Matrix α α ℝ) → (Fin K → α × α) →
    (Fin K → ℝ) → Matrix α α ℝ
  | 0, F, _, _ => F 0
  | K + 1, F, edges, p =>
    F 0 * ((1 - p 0) • (1 : Matrix α α ℝ) + p 0 • swapMat (edges 0).1 (edges 0).2) *
      meanSwapProd (fun k => F k.succ) (fun k => edges k.succ) (fun k => p k.succ)

/-- Expectation of `swapProd` equals `meanSwapProd`. -/
theorem expect_swapProd : ∀ {K : ℕ} (F : Fin (K + 1) → Matrix α α ℝ)
    (edges : Fin K → α × α) (p : Fin K → ℝ),
    ∑ ω : Fin K → Bool, bernProdWeight p ω • swapProd F edges ω =
      meanSwapProd F edges p
  | 0, F, edges, p => by
    simp only [swapProd, meanSwapProd]
    have huniv : (univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext ω; simp only [mem_univ, mem_singleton, true_iff]; exact Subsingleton.elim _ _
    rw [huniv, Finset.sum_singleton]
    simp [bernProdWeight]
  | K + 1, F, edges, p => by
    let eFin : (Bool × (Fin K → Bool)) ≃ (Fin (K + 1) → Bool) :=
      { toFun := fun ⟨b, tail⟩ => Fin.cons b tail
        invFun := fun ω => (ω 0, fun k => ω k.succ)
        left_inv := fun ⟨b, tail⟩ => by ext <;> simp
        right_inv := fun ω => by ext k; refine Fin.cases ?_ ?_ k <;> simp }
    rw [← Equiv.sum_comp eFin, Fintype.sum_prod_type]
    have hsplit : ∀ (b : Bool) (tail : Fin K → Bool),
        bernProdWeight p (Fin.cons b tail) =
          (if b then p 0 else 1 - p 0) * bernProdWeight (fun k => p k.succ) tail := by
      intro b tail
      unfold bernProdWeight
      rw [Fin.prod_univ_succ]
      simp
    simp only [eFin, Equiv.coe_fn_mk, hsplit, swapProd, Fin.cons_zero, Fin.cons_succ,
      meanSwapProd]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_smul]
    simp_rw [← Finset.smul_sum, ← Matrix.mul_smul, ← Matrix.mul_sum]
    rw [expect_swapProd (fun k => F k.succ) (fun k => edges k.succ) (fun k => p k.succ)]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
    abel

/-- Core rank-1 determinant expectation theorem:
`E[det (A + B * swapProd F edges ω * C)] = det (A + B * meanSwapProd F edges p * C)`. -/
theorem expect_det_swapProd : ∀ {K : ℕ} (A B C : Matrix α α ℝ)
    (F : Fin (K + 1) → Matrix α α ℝ) (edges : Fin K → α × α) (p : Fin K → ℝ),
    ∑ ω : Fin K → Bool, bernProdWeight p ω * (A + B * swapProd F edges ω * C).det =
      (A + B * meanSwapProd F edges p * C).det
  | 0, A, B, C, F, edges, p => by
    have huniv : (univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext ω; simp only [mem_univ, mem_singleton, true_iff]; exact Subsingleton.elim _ _
    rw [huniv, Finset.sum_singleton]
    simp [bernProdWeight, swapProd, meanSwapProd]
  | K + 1, A, B, C, F, edges, p => by
    let eFin : (Bool × (Fin K → Bool)) ≃ (Fin (K + 1) → Bool) :=
      { toFun := fun ⟨b, tail⟩ => Fin.cons b tail
        invFun := fun ω => (ω 0, fun k => ω k.succ)
        left_inv := fun ⟨b, tail⟩ => by ext <;> simp
        right_inv := fun ω => by ext k; refine Fin.cases ?_ ?_ k <;> simp }
    rw [← Equiv.sum_comp eFin, Fintype.sum_prod_type]
    have hsplit : ∀ (b : Bool) (tail : Fin K → Bool),
        bernProdWeight p (Fin.cons b tail) =
          (if b then p 0 else 1 - p 0) * bernProdWeight (fun k => p k.succ) tail := by
      intro b tail
      unfold bernProdWeight
      rw [Fin.prod_univ_succ]
      simp
    -- First sum over `b = ω 0` inside, for each fixed `tail`!
    rw [Finset.sum_comm]
    have hinner : ∀ tail : Fin K → Bool,
        ∑ b : Bool, bernProdWeight p (Fin.cons b tail) *
            (A + B * swapProd F edges (Fin.cons b tail) * C).det =
          bernProdWeight (fun k => p k.succ) tail *
            (A + (B * (F 0 * ((1 - p 0) • (1 : Matrix α α ℝ) +
                p 0 • swapMat (edges 0).1 (edges 0).2))) *
              swapProd (fun k => F k.succ) (fun k => edges k.succ) tail * C).det := by
      intro tail
      simp only [hsplit, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, swapProd,
        Fin.cons_zero, Fin.cons_succ]
      let Ptail := swapProd (fun k => F k.succ) (fun k => edges k.succ) tail
      let A₀ := A + B * (F 0 * 1 * Ptail) * C
      let w : α → ℝ := Pi.single (edges 0).1 (1 : ℝ) - Pi.single (edges 0).2 1
      let u : α → ℝ := (B * F 0) *ᵥ w
      let v : α → ℝ := (Ptail * C)ᵀ *ᵥ w
      have hdiff : B * (F 0 * swapMat (edges 0).1 (edges 0).2 * Ptail) * C -
          B * (F 0 * 1 * Ptail) * C = (-1 : ℝ) • Matrix.vecMulVec u v := by
        have h1 : B * (F 0 * swapMat (edges 0).1 (edges 0).2 * Ptail) * C -
            B * (F 0 * 1 * Ptail) * C =
            (B * F 0) * (swapMat (edges 0).1 (edges 0).2 - 1) * (Ptail * C) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        rw [h1, swapMat_sub_one_eq, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_mul]
      have htrue : A + B * (F 0 * swapMat (edges 0).1 (edges 0).2 * Ptail) * C =
          A₀ + Matrix.vecMulVec ((-1 : ℝ) • u) v := by
        have hneg : Matrix.vecMulVec ((-1 : ℝ) • u) v = (-1 : ℝ) • Matrix.vecMulVec u v := by
          ext i j; simp [Matrix.vecMulVec_apply]
        rw [hneg, ← hdiff]
        ext i j
        simp only [A₀, Matrix.add_apply, Matrix.sub_apply]
        ring
      have hmean : A + (B * (F 0 * ((1 - p 0) • (1 : Matrix α α ℝ) +
            p 0 • swapMat (edges 0).1 (edges 0).2))) * Ptail * C =
          A₀ + p 0 • Matrix.vecMulVec ((-1 : ℝ) • u) v := by
        have hneg : Matrix.vecMulVec ((-1 : ℝ) • u) v = (-1 : ℝ) • Matrix.vecMulVec u v := by
          ext i j; simp [Matrix.vecMulVec_apply]
        rw [hneg, ← hdiff]
        ext i j
        simp only [A₀, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_add,
          Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_eq_mul]
        ring
      have haff := det_add_smul_vecMulVec_affine A₀ ((-1 : ℝ) • u) v (p 0)
      rw [← hmean, ← htrue] at haff
      change p 0 * bernProdWeight (fun k => p k.succ) tail *
            (A + B * (F 0 * swapMat (edges 0).1 (edges 0).2 * Ptail) * C).det +
          (1 - p 0) * bernProdWeight (fun k => p k.succ) tail * A₀.det =
        bernProdWeight (fun k => p k.succ) tail *
          (A + (B * (F 0 * ((1 - p 0) • (1 : Matrix α α ℝ) +
              p 0 • swapMat (edges 0).1 (edges 0).2))) * Ptail * C).det
      rw [haff]
      ring
    simp only [eFin, Equiv.coe_fn_mk]
    simp_rw [hinner]
    rw [expect_det_swapProd A
      (B * (F 0 * ((1 - p 0) • (1 : Matrix α α ℝ) + p 0 • swapMat (edges 0).1 (edges 0).2)))
      C (fun k => F k.succ) (fun k => edges k.succ) (fun k => p k.succ)]
    simp only [meanSwapProd, Matrix.mul_assoc]

/-- Adjugate expectation identity:
`E[adjugate (A + B * swapProd F edges ω * C) i j] = adjugate (A + B * meanSwapProd F edges p * C) i j`. -/
theorem expect_adjugate_swapProd {K : ℕ} (A B C : Matrix α α ℝ)
    (F : Fin (K + 1) → Matrix α α ℝ) (edges : Fin K → α × α) (p : Fin K → ℝ) (i j : α) :
    ∑ ω : Fin K → Bool, bernProdWeight p ω * (A + B * swapProd F edges ω * C).adjugate i j =
      (A + B * meanSwapProd F edges p * C).adjugate i j := by
  let A' := A.updateRow j (Pi.single i 1)
  let B' := B.updateRow j 0
  have hupd : ∀ X : Matrix α α ℝ,
      (A + B * X * C).updateRow j (Pi.single i 1) = A' + B' * X * C := by
    intro X
    ext r c
    simp only [A', B', Matrix.updateRow_apply, Matrix.add_apply, Matrix.mul_apply]
    by_cases hrj : r = j
    · subst hrj
      simp only [↓reduceIte, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    · simp only [hrj, ↓reduceIte]
  simp only [Matrix.adjugate_apply, hupd]
  exact expect_det_swapProd A' B' C F edges p

/-- Left-multiplied adjugate expectation identity (for §2 multi-pin hitting):
`E[(Π * adjugate (A - C * Π)) i t] = (M * adjugate (A - C * M)) i t`. -/
theorem expect_swapProd_mul_adjugate {K : ℕ} (A C : Matrix α α ℝ)
    (F : Fin (K + 1) → Matrix α α ℝ) (edges : Fin K → α × α) (p : Fin K → ℝ) (i t : α) :
    ∑ ω : Fin K → Bool, bernProdWeight p ω *
        ((swapProd F edges ω * (A - C * swapProd F edges ω).adjugate) i t) =
      (meanSwapProd F edges p * (A - C * meanSwapProd F edges p).adjugate) i t := by
  let E_ti : Matrix α α ℝ := Matrix.of fun r c => if r = t ∧ c = i then 1 else 0
  have hrank : ∀ X : Matrix α α ℝ,
      (A - C * X) - Matrix.vecMulVec (Pi.single t 1) (X i) = A + (-(C + E_ti)) * X * 1 := by
    intro X
    ext r c
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_one,
      Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply, E_ti, Matrix.of_apply]
    have hE : ∑ x : α, (if r = t ∧ x = i then (1 : ℝ) else 0) * X x c =
        (if r = t then 1 else 0) * X i c := by
      by_cases hrt : r = t
      · subst hrt
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; simp [hxi]
        · intro hi; exact absurd (mem_univ i) hi
      · simp [hrt]
    have hneg : ∑ x : α, -(C r x + if r = t ∧ x = i then (1 : ℝ) else 0) * X x c =
        -(∑ x : α, C r x * X x c) - ∑ x : α, (if r = t ∧ x = i then (1 : ℝ) else 0) * X x c := by
      rw [← Finset.sum_neg_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _; ring
    rw [hneg, hE]
    ring
  have hident : ∀ X : Matrix α α ℝ,
      (X * (A - C * X).adjugate) i t =
        (A + (-C) * X * 1).det - (A + (-(C + E_ti)) * X * 1).det := by
    intro X
    have h1 := det_sub_single_row_eq (A - C * X) X i t
    rw [hrank X] at h1
    have h2 : (A - C * X).det = (A + (-C) * X * 1).det := by
      congr 1; ext r c; simp [sub_eq_add_neg]
    linarith
  simp_rw [hident]
  rw [Finset.sum_congr rfl (fun ω _ => mul_sub _ _ _), Finset.sum_sub_distrib,
    expect_det_swapProd A (-C) 1 F edges p,
    expect_det_swapProd A (-(C + E_ti)) 1 F edges p]

end SwapProducts

section PermMatAndCycles

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem permMat_one : permMat (1 : Equiv.Perm α) = 1 := by
  ext i j; by_cases h : i = j <;> simp [permMat, Matrix.one_apply, h]

theorem permMat_mul (σ τ : Equiv.Perm α) :
    permMat (τ * σ) = permMat σ * permMat τ := by
  ext i j
  simp only [permMat, Matrix.of_apply, Matrix.mul_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases h : τ (σ i) = j <;> simp [h]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (mem_univ (σ i)) h

theorem permMat_mulVec (σ : Equiv.Perm α) (v : α → ℝ) (i : α) :
    (permMat σ *ᵥ v) i = v (σ i) := by
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (mem_univ (σ i)) h

/-- Permutation product corresponding to `swapProd` when each `F k = permMat (g k)`. -/
def swapPerm : ∀ {K : ℕ}, (Fin (K + 1) → Equiv.Perm α) → (Fin K → α × α) →
    (Fin K → Bool) → Equiv.Perm α
  | 0, g, _, _ => g 0
  | K + 1, g, edges, ω =>
    swapPerm (fun k => g k.succ) (fun k => edges k.succ) (fun k => ω k.succ) *
      (if ω 0 then Equiv.swap (edges 0).1 (edges 0).2 else 1) * g 0

theorem swapProd_permMat : ∀ {K : ℕ} (g : Fin (K + 1) → Equiv.Perm α)
    (edges : Fin K → α × α) (ω : Fin K → Bool),
    swapProd (fun k => permMat (g k)) edges ω = permMat (swapPerm g edges ω)
  | 0, g, _, _ => rfl
  | K + 1, g, edges, ω => by
    simp only [swapProd, swapPerm]
    rw [swapProd_permMat, permMat_mul, permMat_mul, ← Matrix.mul_assoc]
    congr 2
    split_ifs
    · rfl
    · exact permMat_one.symm

/-- Every `meanSwapProd` built from permutation matrices is doubly stochastic when `0 ≤ p k ≤ 1`. -/
theorem meanSwapProd_nonneg {K : ℕ} (g : Fin (K + 1) → Equiv.Perm α)
    (edges : Fin K → α × α) (p : Fin K → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (i j : α) :
    0 ≤ meanSwapProd (fun k => permMat (g k)) edges p i j := by
  rw [← expect_swapProd]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_nonneg
  intro ω _
  rw [swapProd_permMat]
  refine mul_nonneg (bernProdWeight_nonneg hp ω) ?_
  simp only [permMat, Matrix.of_apply]
  split_ifs <;> norm_num

theorem meanSwapProd_rowSum {K : ℕ} (g : Fin (K + 1) → Equiv.Perm α)
    (edges : Fin K → α × α) (p : Fin K → ℝ) (i : α) :
    ∑ j : α, meanSwapProd (fun k => permMat (g k)) edges p i j = 1 := by
  rw [← expect_swapProd]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  trans ∑ ω : Fin K → Bool, bernProdWeight p ω * 1
  · apply Finset.sum_congr rfl; intro ω _
    rw [← Finset.mul_sum, swapProd_permMat]
    congr 1
    simp only [permMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (swapPerm g edges ω i)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (mem_univ _) h
  · simp [sum_bernProdWeight_eq_one]

theorem meanSwapProd_colSum {K : ℕ} (g : Fin (K + 1) → Equiv.Perm α)
    (edges : Fin K → α × α) (p : Fin K → ℝ) (j : α) :
    ∑ i : α, meanSwapProd (fun k => permMat (g k)) edges p i j = 1 := by
  rw [← expect_swapProd]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  trans ∑ ω : Fin K → Bool, bernProdWeight p ω * 1
  · apply Finset.sum_congr rfl; intro ω _
    rw [← Finset.mul_sum, swapProd_permMat]
    congr 1
    simp only [permMat, Matrix.of_apply]
    rw [Finset.sum_eq_single ((swapPerm g edges ω)⁻¹ j)]
    · simp
    · intro i _ hi
      have hne : swapPerm g edges ω i ≠ j := fun h => hi (by rw [← h]; exact ((swapPerm g edges ω).symm_apply_apply i).symm)
      simp [hne]
    · intro h; exact absurd (mem_univ _) h
  · simp [sum_bernProdWeight_eq_one]

/-- Cycle determinant identity for `1 - diagonal d * permMat σ`.
If `σ` is a permutation of `α`, then
`det (1 - diagonal d * permMat σ) = ∏ C ∈ permCycles σ, (1 - ∏ x ∈ C, d x)`. -/
theorem det_one_sub_diag_permMat (d : α → ℝ) (σ : Equiv.Perm α) :
    (1 - Matrix.diagonal d * permMat σ).det =
      ∏ C ∈ permCycles σ, (1 - ∏ x ∈ C, d x) := by
  -- Use Leibniz formula: only permutations `τ` with `∀ i, τ i = i ∨ τ i = σ i` contribute.
  -- On each cycle `C` of `σ` with `|C| ≥ 2`, such a `τ` either fixes every `x ∈ C`
  -- or equals `σ` on every `x ∈ C`.
  let M : Matrix α α ℝ := 1 - Matrix.diagonal d * permMat σ
  have hM : ∀ i j : α, M i j = (if i = j then 1 else 0) - d i * (if σ i = j then 1 else 0) := by
    intro i j
    simp only [M, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      permMat, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact absurd (mem_univ i) hi
  -- Define for any subset `S` of cycles of `σ` with `|C| ≥ 2` the permutation `permOfCycles S`
  -- which acts as `σ` on `C ∈ S` and as `id` elsewhere.
  let bigCycles : Finset (Finset α) := (permCycles σ).filter (fun C => 2 ≤ C.card)
  let smallCycles : Finset (Finset α) := (permCycles σ).filter (fun C => C.card < 2)
  have hpart : permCycles σ = smallCycles ∪ bigCycles := by
    ext C; simp only [smallCycles, bigCycles, mem_union, mem_filter]
    constructor
    · intro hC; by_cases h : C.card < 2 <;> [exact Or.inl ⟨hC, h⟩; exact Or.inr ⟨hC, by omega⟩]
    · rintro (⟨hC, _⟩ | ⟨hC, _⟩) <;> exact hC
  have hdisj_sb : Disjoint smallCycles bigCycles := by
    rw [disjoint_left]; intro C h1 h2
    simp only [smallCycles, bigCycles, mem_filter] at h1 h2; omega
  -- Helper: cycle of `σ x` is same as cycle of `x`
  have hcyc_apply : ∀ x : α, cycleFinset σ (σ x) = cycleFinset σ x := fun x =>
    cycleFinset_eq_of_mem σ ((mem_cycleFinset_iff_exists_iterate σ x (σ x)).mpr ⟨1, rfl⟩)
  have hcyc_inv : ∀ x : α, cycleFinset σ (σ⁻¹ x) = cycleFinset σ x := fun x => by
    have := hcyc_apply (σ⁻¹ x); simpa using this.symm
  -- Build `permOfCycles S : Equiv.Perm α` for `S ⊆ bigCycles`
  let permOfCycles (S : Finset (Finset α)) : Equiv.Perm α :=
    { toFun := fun x => if cycleFinset σ x ∈ S then σ x else x
      invFun := fun x => if cycleFinset σ x ∈ S then σ⁻¹ x else x
      left_inv := fun x => by
        by_cases hx : cycleFinset σ x ∈ S
        · simp [hx, hcyc_apply]
        · simp [hx]
      right_inv := fun x => by
        by_cases hx : cycleFinset σ x ∈ S
        · simp only [hx, ↓reduceIte, hcyc_inv]
          exact Equiv.apply_symm_apply σ x
        · simp [hx] }
  have hfix_card1 : ∀ x : α, σ x = x → (cycleFinset σ x).card = 1 := by
    intro x hfix
    have hiter : ∀ k : ℕ, (σ : α → α)^[k] x = x := by
      intro k; induction k with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
    have hceq : cycleFinset σ x = {x} := by
      ext y
      rw [mem_cycleFinset_iff_exists_iterate, mem_singleton]
      exact ⟨fun ⟨k, hk⟩ => by rw [hiter k] at hk; exact hk.symm, fun hy => ⟨0, hy.symm⟩⟩
    rw [hceq, card_singleton]
  have hcard1_fix : ∀ x : α, (cycleFinset σ x).card = 1 → σ x = x := by
    intro x hc1
    have h1 : x ∈ cycleFinset σ x := mem_cycleFinset_self σ x
    have h2 : σ x ∈ cycleFinset σ x := (mem_cycleFinset_iff_exists_iterate σ x (σ x)).mpr ⟨1, rfl⟩
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
    rw [hy, mem_singleton] at h1 h2
    rw [h2, h1]
  -- Check injectivity of `permOfCycles` on `bigCycles.powerset`
  have hInj : Set.InjOn permOfCycles (bigCycles.powerset : Set (Finset (Finset α))) := by
    intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    ext C
    constructor
    · intro hC1
      have hCb := hS₁ hC1
      simp only [bigCycles, mem_filter] at hCb
      obtain ⟨x, hxC⟩ := permCycles_nonempty σ hCb.1
      have hCeq : cycleFinset σ x = C := by
        rcases mem_image.mp hCb.1 with ⟨r, _, rfl⟩
        exact cycleFinset_eq_of_mem σ hxC
      have hne : σ x ≠ x := fun hfix => by have := hfix_card1 x hfix; rw [hCeq] at this; omega
      have hpt := congrArg (fun τ : Equiv.Perm α => τ x) heq
      simp only [permOfCycles, Equiv.coe_fn_mk, hCeq, hC1, ↓reduceIte] at hpt
      by_contra hC2
      simp only [hC2, ↓reduceIte] at hpt
      exact hne hpt
    · intro hC2
      have hCb := hS₂ hC2
      simp only [bigCycles, mem_filter] at hCb
      obtain ⟨x, hxC⟩ := permCycles_nonempty σ hCb.1
      have hCeq : cycleFinset σ x = C := by
        rcases mem_image.mp hCb.1 with ⟨r, _, rfl⟩
        exact cycleFinset_eq_of_mem σ hxC
      have hne : σ x ≠ x := fun hfix => by have := hfix_card1 x hfix; rw [hCeq] at this; omega
      have hpt := congrArg (fun τ : Equiv.Perm α => τ x) heq
      simp only [permOfCycles, Equiv.coe_fn_mk, hCeq, hC2, ↓reduceIte] at hpt
      by_contra hC1
      simp only [hC1, ↓reduceIte] at hpt
      exact hne hpt.symm
  -- Any `τ` with nonzero product in `det_apply'` lies in `image permOfCycles bigCycles.powerset`
  have hsupport : ∀ τ : Equiv.Perm α, (∏ i : α, M i (τ i)) ≠ 0 →
      ∃ S ∈ bigCycles.powerset, permOfCycles S = τ := by
    intro τ hnz
    have hpt : ∀ i : α, τ i = i ∨ τ i = σ i := by
      intro i
      by_contra hne
      push_neg at hne
      apply hnz
      apply Finset.prod_eq_zero (mem_univ i)
      rw [hM i (τ i), if_neg (Ne.symm hne.1), if_neg (Ne.symm hne.2)]
      ring
    -- On each cycle `C`, if `τ x = σ x` for some `x ∈ C` with `σ x ≠ x`, then `τ = σ` on all of `C`.
    have hprop : ∀ x : α, τ x = σ x → σ x ≠ x → τ (σ x) = σ (σ x) := by
      intro x htx hne
      rcases hpt (σ x) with hfix | hmov
      · exfalso
        have h1 : τ x = τ (σ x) := by rw [htx, hfix]
        exact hne (τ.injective h1).symm
      · exact hmov
    have hprop_iter : ∀ x : α, τ x = σ x → σ x ≠ x → ∀ k : ℕ, τ ((σ : α → α)^[k] x) = σ ((σ : α → α)^[k] x) := by
      intro x htx hne k
      induction k with
      | zero => exact htx
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hne_n : σ ((σ : α → α)^[n] x) ≠ (σ : α → α)^[n] x := by
          intro hfix
          have h1 := hfix_card1 _ hfix
          have h2 : cycleFinset σ ((σ : α → α)^[n] x) = cycleFinset σ x :=
            cycleFinset_eq_of_mem σ ((mem_cycleFinset_iff_exists_iterate σ x _).mpr ⟨n, rfl⟩)
          rw [h2] at h1
          exact hne (hcard1_fix x h1)
        exact hprop _ ih hne_n
    let S : Finset (Finset α) := bigCycles.filter (fun C => ∃ x ∈ C, τ x = σ x)
    refine ⟨S, mem_powerset.mpr (filter_subset _ _), ?_⟩
    ext x
    simp only [permOfCycles, Equiv.coe_fn_mk, S, mem_filter, bigCycles]
    by_cases hfix_σ : σ x = x
    · have hcard1 : (cycleFinset σ x).card = 1 := hfix_card1 x hfix_σ
      have hnot : ¬ (2 ≤ (cycleFinset σ x).card) := by omega
      simp only [hnot, and_false, false_and, ↓reduceIte]
      rcases hpt x with h | h
      · exact h.symm
      · rw [h, hfix_σ]
    · have hcard2 : 2 ≤ (cycleFinset σ x).card := by
        have hpos : 0 < (cycleFinset σ x).card := card_pos.mpr (cycleFinset_nonempty σ x)
        by_contra hlt
        exact hfix_σ (hcard1_fix x (by omega))
      have hmemC : cycleFinset σ x ∈ permCycles σ := mem_image.mpr ⟨x, mem_univ x, rfl⟩
      by_cases hmov : τ x = σ x
      · rw [if_pos ⟨⟨hmemC, hcard2⟩, ⟨x, mem_cycleFinset_self σ x, hmov⟩⟩, hmov]
      · have htx_eq : τ x = x := (hpt x).resolve_right hmov
        have hnot_ex : ¬ ∃ y ∈ cycleFinset σ x, τ y = σ y := by
          rintro ⟨y, hyC, hty⟩
          have hy_ne : σ y ≠ y := fun hyf => by
            have h1 := hfix_card1 y hyf
            rw [cycleFinset_eq_of_mem σ hyC] at h1; omega
          have hx_in_y : x ∈ cycleFinset σ y := by
            rw [cycleFinset_eq_of_mem σ hyC]; exact mem_cycleFinset_self σ x
          obtain ⟨k, rfl⟩ := (mem_cycleFinset_iff_exists_iterate σ y x).mp hx_in_y
          exact hmov (hprop_iter y hty hy_ne k)
        rw [if_neg (fun h => hnot_ex h.2), htx_eq]
  -- Compute the sign of `permOfCycles S` for `S ⊆ bigCycles`:
  -- `sign (permOfCycles S) = ∏ C ∈ S, (-1) ^ (C.card - 1)`
  have hsign : ∀ S ∈ bigCycles.powerset,
      (Equiv.Perm.sign (permOfCycles S) : ℝ) = ∏ C ∈ S, (-1 : ℝ) ^ (C.card - 1) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      have hone : permOfCycles ∅ = 1 := by ext x; simp [permOfCycles]
      rw [hone, map_one, Units.val_one, Int.cast_one, prod_empty]
    | @insert C s hCs ih =>
      rw [mem_powerset] at hS
      have hCb : C ∈ bigCycles := hS (mem_insert_self C s)
      have hs_sub : s ∈ bigCycles.powerset :=
        mem_powerset.mpr (fun D hD => hS (mem_insert_of_mem hD))
      -- Factor `permOfCycles (insert C s) = permOfCycles {C} * permOfCycles s`
      have hfac : permOfCycles (insert C s) = permOfCycles {C} * permOfCycles s := by
        ext x
        simp only [permOfCycles, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk,
          mem_insert, mem_singleton]
        by_cases hxC : cycleFinset σ x = C
        · simp [hxC, hCs]
        · by_cases hxs : cycleFinset σ x ∈ s
          · have hσx : cycleFinset σ (σ x) ≠ C := by rw [hcyc_apply]; exact hxC
            simp [hxC, hxs, hσx]
          · simp [hxC, hxs]
      -- Compute `sign (permOfCycles {C}) = (-1)^(C.card - 1)` by writing it as a product of `C.card - 1` swaps
      have hsignC : (Equiv.Perm.sign (permOfCycles {C}) : ℝ) = (-1 : ℝ) ^ (C.card - 1) := by
        simp only [bigCycles, mem_filter] at hCb
        obtain ⟨r, hrC⟩ := permCycles_nonempty σ hCb.1
        have hCeq : cycleFinset σ r = C := by
          rcases mem_image.mp hCb.1 with ⟨r₀, _, rfl⟩
          exact cycleFinset_eq_of_mem σ hrC
        have hlen : cycleLen σ r = C.card := by rw [← hCeq, card_cycleFinset]
        -- Express `permOfCycles {C}` as `∏_{k=0}^{l-2} swap (σ^[k] r) (σ^[k+1] r)`?
        -- Actually `swap (σ^[0] r) (σ^[1] r) * ... * swap (σ^[l-2] r) (σ^[l-1] r)` sends:
        -- `σ^[k] r ↦ σ^[k+1] r` for `k < l - 1`, and `σ^[l-1] r ↦ σ^[0] r`! Let's check!
        -- Better: define by recursion `cycSwaps m` = `(swap r (σ r)) * (swap (σ r) (σ^[2] r)) * ...`
        -- Let's check: `(swap a b * swap b c)` sends `a ↦ b`, `b ↦ c`, `c ↦ a`!
        -- Wait: `(swap a b * swap b c) a = swap a b (swap b c a) = swap a b a = b` (if a ≠ b, c).
        -- `(swap a b * swap b c) b = swap a b c = c` (if c ≠ a, b).
        -- `(swap a b * swap b c) c = swap a b b = a`!
        -- YES!! Product `swap x_0 x_1 * swap x_1 x_2 * ... * swap x_{m-1} x_m` is the `(m+1)`-cycle
        -- `x_0 ↦ x_1 ↦ ... ↦ x_m ↦ x_0`!!
        let x : ℕ → α := fun k => (σ : α → α)^[k] r
        have hx_inj : ∀ i j, i < C.card → j < C.card → x i = x j → i = j := by
          intro i j hi hj heq
          have := iterate_injOn_range_cycleLen σ r
          exact this (mem_range.mpr (hlen ▸ hi)) (mem_range.mpr (hlen ▸ hj)) heq
        let cycProd : ℕ → Equiv.Perm α := fun m =>
          Nat.rec 1 (fun k acc => acc * Equiv.swap (x k) (x (k + 1))) m
        have hcycProd_sign : ∀ m : ℕ, m < C.card →
            (Equiv.Perm.sign (cycProd m) : ℝ) = (-1 : ℝ) ^ m := by
          intro m hm
          induction m with
          | zero => simp [cycProd]
          | succ k ih =>
            simp only [cycProd, map_mul]
            have hne : x k ≠ x (k + 1) := fun h => by
              have := hx_inj k (k + 1) (by omega) hm h; omega
            rw [Equiv.Perm.sign_swap hne]
            push_cast
            rw [ih (by omega), pow_succ]
        have hcycProd_act : ∀ m : ℕ, m < C.card → ∀ y : α,
            cycProd m y =
              if ∃ k, k < m ∧ y = x k then σ y
              else if y = x m then x 0
              else y := by
          intro m hm
          induction m with
          | zero =>
            intro y
            change (1 : Equiv.Perm α) y = _
            simp only [Equiv.Perm.coe_one, id_eq, Nat.not_lt_zero, false_and, exists_false,
              ↓reduceIte]
            split_ifs with h
            · exact h
            · rfl
          | succ k ih =>
            intro y
            change (cycProd k * Equiv.swap (x k) (x (k + 1))) y = _
            simp only [Equiv.Perm.coe_mul, Function.comp_apply]
            have hne : x k ≠ x (k + 1) := fun h => by
              have := hx_inj k (k + 1) (by omega) hm h; omega
            by_cases hyk : y = x k
            · subst hyk
              rw [Equiv.swap_apply_left, ih (by omega)]
              have hnot1 : ¬ ∃ j, j < k ∧ x (k + 1) = x j := by
                rintro ⟨j, hjk, heq⟩; have := hx_inj (k + 1) j hm (by omega) heq; omega
              have hnot2 : x (k + 1) ≠ x k := hne.symm
              rw [if_neg hnot1, if_neg hnot2, if_pos ⟨k, Nat.lt_succ_self k, rfl⟩]
              exact Function.iterate_succ_apply' (σ : α → α) k r
            · by_cases hyk1 : y = x (k + 1)
              · subst hyk1
                rw [Equiv.swap_apply_right, ih (by omega)]
                have hnot1 : ¬ ∃ j, j < k ∧ x k = x j := by
                  rintro ⟨j, hjk, heq⟩; have := hx_inj k j (by omega) (by omega) heq; omega
                rw [if_neg hnot1, if_pos rfl]
                have hnot3 : ¬ ∃ j, j < k + 1 ∧ x (k + 1) = x j := by
                  rintro ⟨j, hjk, heq⟩; have := hx_inj (k + 1) j hm (by omega) heq; omega
                rw [if_neg hnot3, if_pos rfl]
              · rw [Equiv.swap_apply_of_ne_of_ne hyk hyk1, ih (by omega)]
                have hiff : (∃ j, j < k ∧ y = x j) ↔ (∃ j, j < k + 1 ∧ y = x j) := by
                  constructor
                  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
                  · rintro ⟨j, hj, rfl⟩
                    have : j ≠ k := fun h => hyk (h ▸ rfl)
                    exact ⟨j, by omega, rfl⟩
                by_cases hex : ∃ j, j < k ∧ y = x j
                · rw [if_pos hex, if_pos (hiff.mp hex)]
                · rw [if_neg hex, if_neg hyk, if_neg (fun h => hex (hiff.mpr h)), if_neg hyk1]
        have hperm_eq : permOfCycles {C} = cycProd (C.card - 1) := by
          ext y
          have hlt : C.card - 1 < C.card := by have := hCb.2; omega
          rw [hcycProd_act (C.card - 1) hlt y]
          simp only [permOfCycles, Equiv.coe_fn_mk, mem_singleton]
          by_cases hyC : y ∈ C
          · have hcy : cycleFinset σ y = C := by
              rw [← hCeq]; exact cycleFinset_eq_of_mem σ (hCeq.symm ▸ hyC)
            rw [if_pos hcy]
            rw [← hCeq] at hyC
            rcases mem_image.mp hyC with ⟨k, hk, rfl⟩
            rw [mem_range, hlen] at hk
            by_cases hklt : k < C.card - 1
            · rw [if_pos ⟨k, hklt, rfl⟩]
            · have hkeq : k = C.card - 1 := by omega
              subst hkeq
              have hnot : ¬ ∃ j, j < C.card - 1 ∧ x (C.card - 1) = x j := by
                rintro ⟨j, hj, heq⟩; have := hx_inj (C.card - 1) j hlt (by omega) heq; omega
              rw [if_neg hnot, if_pos rfl]
              rw [← Function.iterate_succ_apply' (σ : α → α) (C.card - 1) r,
                show (C.card - 1).succ = cycleLen σ r by omega]
              exact Function.iterate_minimalPeriod
          · have hcy : cycleFinset σ y ≠ C := fun h => hyC (h ▸ mem_cycleFinset_self σ y)
            rw [if_neg hcy]
            have hnot1 : ¬ ∃ j, j < C.card - 1 ∧ y = x j := by
              rintro ⟨j, hj, rfl⟩
              have hmem : x j ∈ cycleFinset σ r := mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩
              exact hyC (hCeq ▸ hmem)
            have hnot2 : y ≠ x (C.card - 1) := by
              rintro rfl
              have hmem : x (C.card - 1) ∈ cycleFinset σ r :=
                mem_image.mpr ⟨C.card - 1, mem_range.mpr (by omega), rfl⟩
              exact hyC (hCeq ▸ hmem)
            rw [if_neg hnot1, if_neg hnot2]
        rw [hperm_eq, hcycProd_sign (C.card - 1) (by have := hCb.2; omega)]
      rw [hfac, map_mul]
      push_cast
      rw [hsignC, ih hs_sub, prod_insert hCs]
  -- Compute `sign (permOfCycles S) * ∏ i, M i (permOfCycles S i)` for `S ⊆ bigCycles`
  have hterm : ∀ S ∈ bigCycles.powerset,
      (Equiv.Perm.sign (permOfCycles S) : ℝ) * (∏ i : α, M i (permOfCycles S i)) =
        (∏ C ∈ smallCycles, (1 - ∏ x ∈ C, d x)) * ∏ C ∈ S, (-(∏ x ∈ C, d x)) := by
    intro S hS
    rw [hsign S hS]
    -- Partition `univ : Finset α` into `permCycles σ`
    have hprod_part : ∏ i : α, M i (permOfCycles S i) =
        ∏ C ∈ permCycles σ, ∏ i ∈ C, M i (permOfCycles S i) := by
      have hbi := Finset.prod_biUnion (s := permCycles σ) (t := id)
        (f := fun i => M i (permOfCycles S i))
        (fun C₁ h1 C₂ h2 hne => permCycles_disjoint σ h1 h2 hne)
      rw [permCycles_biUnion σ] at hbi
      exact hbi
    rw [hprod_part, hpart, Finset.prod_union hdisj_sb]
    -- On `C ∈ smallCycles`, `|C| = 1`, `σ x = x`, `C ∉ S`, so `∏ i ∈ C, M i (permOfCycles S i) = 1 - ∏ x ∈ C, d x`
    have hsmall : ∏ C ∈ smallCycles, ∏ i ∈ C, M i (permOfCycles S i) =
        ∏ C ∈ smallCycles, (1 - ∏ x ∈ C, d x) := by
      apply Finset.prod_congr rfl
      intro C hC
      simp only [smallCycles, mem_filter] at hC
      have hpos := permCycles_card_pos σ hC.1
      have hcard1 : C.card = 1 := by omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hCeq : cycleFinset σ x = {x} := by
        rcases mem_image.mp hC.1 with ⟨r, _, hr⟩
        have hx : x ∈ cycleFinset σ r := hr.symm ▸ mem_singleton_self x
        rw [cycleFinset_eq_of_mem σ hx, hr]
      have hnotS : ({x} : Finset α) ∉ S := fun h =>
        (disjoint_left.mp hdisj_sb (mem_filter.mpr hC)) (mem_powerset.mp hS h)
      have hfix : σ x = x := by
        have hl : cycleLen σ x = 1 := by rw [← card_cycleFinset, hCeq, card_singleton]
        have : (σ : α → α)^[1] x = x := by rw [← hl]; exact Function.iterate_minimalPeriod
        exact this
      simp only [prod_singleton, permOfCycles, Equiv.coe_fn_mk, hCeq, hnotS, ↓reduceIte, hM, hfix]
      ring
    -- On `C ∈ bigCycles`: if `C ∈ S`, product is `(-1)^|C| * ∏ x ∈ C, d x`; if `C ∉ S`, product is `1`
    have hbig : ∏ C ∈ bigCycles, ∏ i ∈ C, M i (permOfCycles S i) =
        ∏ C ∈ S, ((-1 : ℝ) ^ C.card * ∏ x ∈ C, d x) := by
      rw [← Finset.prod_subset (mem_powerset.mp hS)]
      · apply Finset.prod_congr rfl
        intro C hCS
        have hCb := mem_powerset.mp hS hCS
        simp only [bigCycles, mem_filter] at hCb
        trans ∏ i ∈ C, (-d i)
        · apply Finset.prod_congr rfl
          intro i hiC
          have hci : cycleFinset σ i = C := by
            rcases mem_image.mp hCb.1 with ⟨r, _, rfl⟩
            exact cycleFinset_eq_of_mem σ hiC
          have hne : σ i ≠ i := fun hf => by
            have hc : C.card = 1 := by rw [← hci]; exact hfix_card1 i hf
            omega
          simp only [permOfCycles, Equiv.coe_fn_mk, hci, hCS, ↓reduceIte, hM, hne.symm]
          ring
        · rw [Finset.prod_neg]
      · intro C hCb hnotS
        simp only [bigCycles, mem_filter] at hCb
        apply Finset.prod_eq_one
        intro i hiC
        have hci : cycleFinset σ i = C := by
          rcases mem_image.mp hCb.1 with ⟨r, _, rfl⟩
          exact cycleFinset_eq_of_mem σ hiC
        have hne : σ i ≠ i := fun hf => by
          have hc : C.card = 1 := by rw [← hci]; exact hfix_card1 i hf
          omega
        simp only [permOfCycles, Equiv.coe_fn_mk, hci, hnotS, ↓reduceIte, hM, hne]
        ring
    rw [hsmall, hbig]
    have hcombine : (∏ C ∈ S, (-1 : ℝ) ^ (C.card - 1)) *
        (∏ C ∈ S, ((-1 : ℝ) ^ C.card * ∏ x ∈ C, d x)) =
        ∏ C ∈ S, (-(∏ x ∈ C, d x)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro C hCS
      have hCb := mem_powerset.mp hS hCS
      simp only [bigCycles, mem_filter] at hCb
      have hpow : (-1 : ℝ) ^ (C.card - 1) * (-1 : ℝ) ^ C.card = -1 := by
        rw [← pow_add]
        have hodd : C.card - 1 + C.card = 2 * (C.card - 1) + 1 := by omega
        rw [hodd, pow_succ, pow_mul]
        norm_num
      calc (-1 : ℝ) ^ (C.card - 1) * ((-1 : ℝ) ^ C.card * ∏ x ∈ C, d x)
          = ((-1 : ℝ) ^ (C.card - 1) * (-1 : ℝ) ^ C.card) * ∏ x ∈ C, d x := by ring
        _ = -(∏ x ∈ C, d x) := by rw [hpow]; ring
    calc (∏ C ∈ S, (-1 : ℝ) ^ (C.card - 1)) *
          ((∏ C ∈ smallCycles, (1 - ∏ x ∈ C, d x)) * ∏ C ∈ S, ((-1 : ℝ) ^ C.card * ∏ x ∈ C, d x))
        = (∏ C ∈ smallCycles, (1 - ∏ x ∈ C, d x)) *
          ((∏ C ∈ S, (-1 : ℝ) ^ (C.card - 1)) * ∏ C ∈ S, ((-1 : ℝ) ^ C.card * ∏ x ∈ C, d x)) := by ring
      _ = (∏ C ∈ smallCycles, (1 - ∏ x ∈ C, d x)) * ∏ C ∈ S, (-(∏ x ∈ C, d x)) := by rw [hcombine]
  -- Assemble `det_apply'` via `Mᵀ` so entry is `(Mᵀ) (τ i) i = M i (τ i)`
  change M.det = _
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply]
  have hsum_eq : ∑ τ : Equiv.Perm α, (Equiv.Perm.sign τ : ℝ) * ∏ i : α, M i (τ i) =
      ∑ τ ∈ bigCycles.powerset.image permOfCycles, (Equiv.Perm.sign τ : ℝ) * ∏ i : α, M i (τ i) := by
    symm
    apply Finset.sum_subset (subset_univ _)
    intro τ _ hnot
    by_cases hnz : (∏ i : α, M i (τ i)) = 0
    · rw [hnz, mul_zero]
    · obtain ⟨S, hS, rfl⟩ := hsupport τ hnz
      exact absurd (mem_image.mpr ⟨S, hS, rfl⟩) hnot
  rw [hsum_eq, Finset.sum_image (fun S₁ h1 S₂ h2 heq => hInj h1 h2 heq)]
  trans ∑ S ∈ bigCycles.powerset,
      (∏ C ∈ smallCycles, (1 - ∏ x ∈ C, d x)) * ∏ C ∈ S, (-(∏ x ∈ C, d x))
  · apply Finset.sum_congr rfl; intro S hS; exact hterm S hS
  · rw [← Finset.mul_sum, hpart, Finset.prod_union hdisj_sb]
    congr 1
    have hprod_sub : ∀ (U : Finset (Finset α)) (g : Finset α → ℝ),
        ∑ S ∈ U.powerset, ∏ C ∈ S, (-g C) = ∏ C ∈ U, (1 - g C) := by
      intro U g
      induction U using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert has, ← ih]
        · have himg : ∑ S ∈ s.powerset.image (insert a), ∏ C ∈ S, (-g C) =
              (-g a) * ∑ S ∈ s.powerset, ∏ C ∈ S, (-g C) := by
            rw [Finset.sum_image, Finset.mul_sum]
            · apply Finset.sum_congr rfl
              intro S hS
              have haS : a ∉ S := fun h => has (mem_powerset.mp hS h)
              rw [Finset.prod_insert haS]
            · intro S₁ h1 S₂ h2 heq
              have ha1 : a ∉ S₁ := fun h => has (mem_powerset.mp h1 h)
              have ha2 : a ∉ S₂ := fun h => has (mem_powerset.mp h2 h)
              have := congrArg (fun T => T.erase a) heq
              simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
          rw [himg]; ring
        · rw [Finset.disjoint_left]
          intro S h1 h2
          rcases mem_image.mp h2 with ⟨T, _, rfl⟩
          exact has (mem_powerset.mp h1 (mem_insert_self a T))
    exact hprod_sub bigCycles (fun C => ∏ x ∈ C, d x)

/-- Special case: `d = const a` gives `det (1 - a • permMat σ) = ∏ C ∈ permCycles σ, (1 - a ^ C.card)`. -/
theorem det_one_sub_smul_permMat (a : ℝ) (σ : Equiv.Perm α) :
    (1 - a • permMat σ).det = ∏ C ∈ permCycles σ, (1 - a ^ C.card) := by
  have hEq : (1 : Matrix α α ℝ) - a • permMat σ =
      1 - Matrix.diagonal (fun _ : α => a) * permMat σ := by
    ext i j; simp [Matrix.diagonal_mul]
  rw [hEq, det_one_sub_diag_permMat]
  apply Finset.prod_congr rfl
  intro C _
  rw [Finset.prod_const]

/-- Special case: `d = indicator outside T` times `a` gives
`det (1 - diagonal d * permMat σ) = ∏ C ∈ (permCycles σ).filter (fun C => Disjoint C T), (1 - a ^ C.card)`. -/
theorem det_one_sub_diagOutside_permMat (T : Finset α) (a : ℝ) (σ : Equiv.Perm α) :
    (1 - Matrix.diagonal (fun x : α => if x ∈ T then 0 else a) * permMat σ).det =
      ∏ C ∈ (permCycles σ).filter (fun C => Disjoint C T), (1 - a ^ C.card) := by
  rw [det_one_sub_diag_permMat]
  rw [← Finset.prod_subset (filter_subset (fun C => Disjoint C T) (permCycles σ))]
  · apply Finset.prod_congr rfl
    intro C hC
    have hdisj : Disjoint C T := (mem_filter.mp hC).2
    have hprod : ∏ x ∈ C, (if x ∈ T then (0 : ℝ) else a) = a ^ C.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro x hxC
      rw [if_neg (disjoint_left.mp hdisj hxC)]
    rw [hprod]
  · intro C hC hnot
    simp only [mem_filter, hC, true_and, Finset.not_disjoint_iff] at hnot
    rcases hnot with ⟨x, hxC, hxT⟩
    have hzero : ∏ y ∈ C, (if y ∈ T then (0 : ℝ) else a) = 0 :=
      Finset.prod_eq_zero hxC (if_pos hxT)
    rw [hzero, sub_zero]

end PermMatAndCycles

section SubStochasticInverse

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Maximum principle for `1 - Q` when `Q ≥ 0` and all row sums `≤ a < 1`:
`(1 - Q) *ᵥ v = 0 → v = 0`. -/
theorem one_sub_mulVec_eq_zero {Q : Matrix α α ℝ} {a : ℝ}
    (hQ0 : ∀ i j, 0 ≤ Q i j) (hQrow : ∀ i, ∑ j, Q i j ≤ a) (ha : a < 1)
    {v : α → ℝ} (hv : (1 - Q) *ᵥ v = 0) : v = 0 := by
  by_contra hne
  have hne_ex : ∃ i : α, v i ≠ 0 := by
    by_contra hall; push_neg at hall; exact hne (funext hall)
  have hnonempty : (univ : Finset α).Nonempty := by
    rcases hne_ex with ⟨i, _⟩; exact ⟨i, mem_univ i⟩
  obtain ⟨i₀, _, hi₀max⟩ := Finset.exists_max_image univ (fun i => |v i|) hnonempty
  have hpos : 0 < |v i₀| := by
    rcases hne_ex with ⟨i, hi⟩
    exact lt_of_lt_of_le (abs_pos.mpr hi) (hi₀max i (mem_univ i))
  have heq : v i₀ = ∑ j : α, Q i₀ j * v j := by
    have h0 := congrFun hv i₀
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h0
    simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct] at h0
    linarith
  have habs : |v i₀| ≤ a * |v i₀| := by
    calc |v i₀| = |∑ j : α, Q i₀ j * v j| := by rw [heq]
      _ ≤ ∑ j : α, |Q i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : α, Q i₀ j * |v j| := by
        apply Finset.sum_congr rfl; intro j _
        rw [abs_mul, abs_of_nonneg (hQ0 i₀ j)]
      _ ≤ ∑ j : α, Q i₀ j * |v i₀| := by
        apply Finset.sum_le_sum; intro j _
        exact mul_le_mul_of_nonneg_left (hi₀max j (mem_univ j)) (hQ0 i₀ j)
      _ = (∑ j : α, Q i₀ j) * |v i₀| := (Finset.sum_mul _ _ _).symm
      _ ≤ a * |v i₀| := mul_le_mul_of_nonneg_right (hQrow i₀) (le_of_lt hpos)
  nlinarith

/-- `1 - Q` is invertible whenever `Q ≥ 0` and all row sums are `≤ a < 1`. -/
theorem isUnit_one_sub_of_rowSum_lt_one {Q : Matrix α α ℝ} {a : ℝ}
    (hQ0 : ∀ i j, 0 ≤ Q i j) (hQrow : ∀ i, ∑ j, Q i j ≤ a) (ha : a < 1) :
    IsUnit (1 - Q).det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  -- A linear endomorphism of a finite-dimensional space is invertible iff injective.
  have hinj : Function.Injective (Matrix.toLin' (1 - Q)) := by
    intro u v huv
    have hdiff : (1 - Q) *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr huv
    exact sub_eq_zero.mp (one_sub_mulVec_eq_zero hQ0 hQrow ha hdiff)
  have hbij : Function.Bijective (Matrix.toLin' (1 - Q)) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (α → ℝ) ≃ₗ[ℝ] (α → ℝ) := LinearEquiv.ofBijective (Matrix.toLin' (1 - Q)) hbij
  let invM : Matrix α α ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hmul : (1 - Q) * invM = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    have hinv_lin : Matrix.toLin' invM = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
    rw [hinv_lin]
    apply LinearMap.ext; intro v
    exact e.apply_symm_apply v
  have hmul' : invM * (1 - Q) = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    have hinv_lin : Matrix.toLin' invM = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
    rw [hinv_lin]
    apply LinearMap.ext; intro v
    exact e.symm_apply_apply v
  exact isUnit_iff_exists.mpr ⟨invM, hmul, hmul'⟩

/-- `det (1 - Q) > 0` whenever `Q ≥ 0` and all row sums are `≤ a < 1` (by continuity on `[0, 1]`). -/
theorem det_one_sub_pos_of_rowSum_lt_one {Q : Matrix α α ℝ} {a : ℝ}
    (hQ0 : ∀ i j, 0 ≤ Q i j) (hQrow : ∀ i, ∑ j, Q i j ≤ a) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    0 < (1 - Q).det := by
  let f : ℝ → ℝ := fun t => (1 - t • Q).det
  have hcont : Continuous f := by
    unfold f
    refine Continuous.matrix_det ?_
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.sub (continuous_id.mul continuous_const)
  have hf0 : f 0 = 1 := by simp [f]
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ⟨ht0, ht1⟩
    have hQ0' : ∀ i j, 0 ≤ (t • Q) i j := fun i j => mul_nonneg ht0 (hQ0 i j)
    have hQrow' : ∀ i, ∑ j, (t • Q) i j ≤ a := fun i => by
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      calc t * ∑ j, Q i j ≤ 1 * a := mul_le_mul ht1 (hQrow i) (Finset.sum_nonneg fun j _ => hQ0 i j) zero_le_one
        _ = a := one_mul a
    exact (isUnit_one_sub_of_rowSum_lt_one hQ0' hQrow' ha1).ne_zero
  by_contra hle
  push_neg at hle
  have h0in : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨by simpa [f] using hle, by linarith⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn h0in
  exact hne t ht hft

/-- Maximum principle for nonnegativity: if `(1 - Q) *ᵥ v ≥ 0`, then `v ≥ 0`. -/
theorem nonneg_of_one_sub_mulVec_nonneg {Q : Matrix α α ℝ} {a : ℝ}
    (hQ0 : ∀ i j, 0 ≤ Q i j) (hQrow : ∀ i, ∑ j, Q i j ≤ a) (ha : a < 1)
    {v : α → ℝ} (hv : ∀ i, 0 ≤ ((1 - Q) *ᵥ v) i) : ∀ i, 0 ≤ v i := by
  intro i
  by_contra hlt
  push_neg at hlt
  have hnonempty : (univ : Finset α).Nonempty := ⟨i, mem_univ i⟩
  obtain ⟨i₀, _, hi₀min⟩ := Finset.exists_min_image univ v hnonempty
  have hneg : v i₀ < 0 := lt_of_le_of_lt (hi₀min i (mem_univ i)) hlt
  have h1 := hv i₀
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct] at h1
  have hsum : (∑ j : α, Q i₀ j) * v i₀ ≤ ∑ j : α, Q i₀ j * v j := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi₀min j (mem_univ j)) (hQ0 i₀ j)
  have hsum_le : ∑ j : α, Q i₀ j ≤ a := hQrow i₀
  have hprod_le : a * v i₀ ≤ (∑ j : α, Q i₀ j) * v i₀ :=
    mul_le_mul_of_nonpos_right hsum_le (le_of_lt hneg)
  nlinarith

/-- Entrywise nonnegativity of `(1 - Q)⁻¹`. -/
theorem inv_one_sub_nonneg {Q : Matrix α α ℝ} {a : ℝ}
    (hQ0 : ∀ i j, 0 ≤ Q i j) (hQrow : ∀ i, ∑ j, Q i j ≤ a) (ha : a < 1) (i j : α) :
    0 ≤ (1 - Q)⁻¹ i j := by
  have hunit := isUnit_one_sub_of_rowSum_lt_one hQ0 hQrow ha
  let v : α → ℝ := (1 - Q)⁻¹ *ᵥ Pi.single j 1
  have hv_eq : (1 - Q) *ᵥ v = Pi.single j 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (1 - Q) hunit, Matrix.one_mulVec]
  have hv_nn : ∀ k, 0 ≤ v k := nonneg_of_one_sub_mulVec_nonneg hQ0 hQrow ha (fun k => by
    rw [hv_eq, Pi.single_apply]; split_ifs <;> norm_num)
  have hvi : v i = (1 - Q)⁻¹ i j := by
    simp only [v, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (mem_univ j) hj
  rw [← hvi]
  exact hv_nn i

/-- Upper bound `v ≤ 1` for the hitting vector `v = (1 - D_T P)⁻¹ *ᵥ 1_T`. -/
theorem hitting_vec_bounds {P : Matrix α α ℝ} {a : ℝ} (T : Finset α)
    (hP0 : ∀ i j, 0 ≤ P i j) (hProw : ∀ i, ∑ j, P i j ≤ 1) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    let D := Matrix.diagonal (fun x : α => if x ∈ T then (0 : ℝ) else a)
    let v := (1 - D * P)⁻¹ *ᵥ (fun x => if x ∈ T then (1 : ℝ) else 0)
    (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧ (∀ i ∈ T, v i = 1) := by
  intro D v
  have hQ0 : ∀ i j, 0 ≤ (D * P) i j := by
    intro i j; simp only [D, Matrix.diagonal_mul]; split_ifs
    · simp
    · exact mul_nonneg ha0 (hP0 i j)
  have hQrow : ∀ i, ∑ j, (D * P) i j ≤ a := by
    intro i; simp only [D, Matrix.diagonal_mul]; split_ifs
    · simp [ha0]
    · rw [← Finset.mul_sum]; exact mul_le_of_le_one_right ha0 (hProw i)
  have hunit := isUnit_one_sub_of_rowSum_lt_one hQ0 hQrow ha1
  have hmul : (1 - D * P) *ᵥ v = fun x => if x ∈ T then (1 : ℝ) else 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hv_nn : ∀ i, 0 ≤ v i := nonneg_of_one_sub_mulVec_nonneg hQ0 hQrow ha1 (fun i => by
    change 0 ≤ ((1 - D * P) *ᵥ v) i; rw [hmul]; dsimp only; split_ifs <;> norm_num)
  have hv_T : ∀ i ∈ T, v i = 1 := by
    intro i hiT
    have h0 := congrFun hmul i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h0
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, D, Matrix.diagonal_mul, hiT, ↓reduceIte,
      zero_mul, sum_const_zero, sub_zero] at h0
    exact h0
  have hv_le : ∀ i, v i ≤ 1 := by
    intro i
    by_contra hgt
    push_neg at hgt
    obtain ⟨i₀, _, hi₀max⟩ := Finset.exists_max_image univ v ⟨i, mem_univ i⟩
    have hgt1 : 1 < v i₀ := lt_of_lt_of_le hgt (hi₀max i (mem_univ i))
    have hi₀notT : i₀ ∉ T := fun h => by linarith [hv_T i₀ h]
    have h0 := congrFun hmul i₀
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h0
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, D, Matrix.diagonal_mul, hi₀notT,
      ↓reduceIte] at h0
    have hsum : ∑ j : α, a * P i₀ j * v j ≤ a * v i₀ := by
      calc ∑ j : α, a * P i₀ j * v j
          = a * ∑ j : α, P i₀ j * v j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ a * ∑ j : α, P i₀ j * v i₀ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hi₀max j (mem_univ j)) (hP0 i₀ j)) ha0
        _ = a * ((∑ j : α, P i₀ j) * v i₀) := by rw [Finset.sum_mul]
        _ ≤ a * (1 * v i₀) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hProw i₀) (by linarith)) ha0
        _ = a * v i₀ := by ring
    nlinarith
  exact ⟨fun i => ⟨hv_nn i, hv_le i⟩, hv_T⟩

/-- L1 bound `∑ i, v i ≤ |T| / (1 - a)` when `P` is doubly sub-stochastic (`colSum ≤ 1`). -/
theorem hitting_vec_sum_le {P : Matrix α α ℝ} {a : ℝ} (T : Finset α)
    (hP0 : ∀ i j, 0 ≤ P i j) (hProw : ∀ i, ∑ j, P i j ≤ 1) (hPcol : ∀ j, ∑ i, P i j ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a < 1) :
    let D := Matrix.diagonal (fun x : α => if x ∈ T then (0 : ℝ) else a)
    let v := (1 - D * P)⁻¹ *ᵥ (fun x => if x ∈ T then (1 : ℝ) else 0)
    ∑ i : α, v i ≤ (T.card : ℝ) / (1 - a) := by
  intro D v
  have hQ0 : ∀ i j, 0 ≤ (D * P) i j := by
    intro i j; simp only [D, Matrix.diagonal_mul]; split_ifs
    · simp
    · exact mul_nonneg ha0 (hP0 i j)
  have hQrow : ∀ i, ∑ j, (D * P) i j ≤ a := by
    intro i; simp only [D, Matrix.diagonal_mul]; split_ifs
    · simp [ha0]
    · rw [← Finset.mul_sum]; exact mul_le_of_le_one_right ha0 (hProw i)
  have hunit := isUnit_one_sub_of_rowSum_lt_one hQ0 hQrow ha1
  have hmul : (1 - D * P) *ᵥ v = fun x => if x ∈ T then (1 : ℝ) else 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hv_nn : ∀ i, 0 ≤ v i := fun i => ((hitting_vec_bounds T hP0 hProw ha0 ha1).1 i).1
  have hsum_eq : ∑ i : α, v i = (T.card : ℝ) + ∑ i : α, ((D * P) *ᵥ v) i := by
    have h1 : ∑ i : α, ((1 - D * P) *ᵥ v) i = (T.card : ℝ) := by
      simp_rw [hmul]
      simp [Finset.sum_boole]
    have h2 : ∑ i : α, ((1 - D * P) *ᵥ v) i = ∑ i : α, v i - ∑ i : α, ((D * P) *ᵥ v) i := by
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Finset.sum_sub_distrib]
    linarith
  have hDP_le : ∑ i : α, ((D * P) *ᵥ v) i ≤ a * ∑ j : α, v j := by
    calc ∑ i : α, ((D * P) *ᵥ v) i
        = ∑ i : α, ∑ j : α, (if i ∈ T then (0 : ℝ) else a) * P i j * v j := by
          apply Finset.sum_congr rfl; intro i _
          simp only [Matrix.mulVec, dotProduct, D, Matrix.diagonal_mul]
      _ ≤ ∑ i : α, ∑ j : α, a * P i j * v j := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          split_ifs
          · simp; exact mul_nonneg (mul_nonneg ha0 (hP0 i j)) (hv_nn j)
          · exact le_rfl
      _ = a * ∑ j : α, (∑ i : α, P i j) * v j := by
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ a * ∑ j : α, 1 * v j := by
          apply mul_le_mul_of_nonneg_left _ ha0
          apply Finset.sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_right (hPcol j) (hv_nn j)
      _ = a * ∑ j : α, v j := by simp
  rw [le_div_iff₀ (by linarith : 0 < 1 - a)]
  linarith

end SubStochasticInverse

section ConditionalIdentities

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Equation (35): conditional expectation of the resolvent `(1 - a • P_π)⁻¹` under `T = ∅`
soft-pin exposure equals `(1 - a • P_0)⁻¹`. -/
theorem condExpect_resolvent_Q35 {K : ℕ} (g : Fin (K + 1) → Equiv.Perm α)
    (edges : Fin K → α × α) (p : Fin K → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (i j : α) :
    ∑ ω : Fin K → Bool, bernProdWeight p ω *
        (1 - a • permMat (swapPerm g edges ω)).det *
        (1 - a • permMat (swapPerm g edges ω))⁻¹ i j =
      (1 - a • meanSwapProd (fun k => permMat (g k)) edges p).det *
        (1 - a • meanSwapProd (fun k => permMat (g k)) edges p)⁻¹ i j := by
  let M := meanSwapProd (fun k => permMat (g k)) edges p
  have hM_u : IsUnit (1 - a • M).det :=
    isUnit_one_sub_of_rowSum_lt_one (a := a)
      (fun r c => mul_nonneg ha0 (meanSwapProd_nonneg g edges p hp r c))
      (fun r => by
        have hsum : ∑ c, (a • M) r c = a := by
          simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, M, meanSwapProd_rowSum, mul_one]
        exact le_of_eq hsum)
      ha1
  have hP_u : ∀ ω : Fin K → Bool, IsUnit (1 - a • permMat (swapPerm g edges ω)).det := fun ω =>
    isUnit_one_sub_of_rowSum_lt_one (a := a)
      (fun r c => by
        simp only [Matrix.smul_apply, smul_eq_mul, permMat, Matrix.of_apply]
        split_ifs <;> linarith)
      (fun r => by
        simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, permMat, Matrix.of_apply]
        rw [Finset.sum_eq_single (swapPerm g edges ω r)]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd (mem_univ _) h)
      ha1
  have hinv : ∀ (X : Matrix α α ℝ), IsUnit X.det → X.det * X⁻¹ i j = X.adjugate i j := by
    intro X hXu
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
    have hne : X.det ≠ 0 := hXu.ne_zero
    rw [Ring.inverse_eq_inv', ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hlhs : ∀ ω : Fin K → Bool,
      bernProdWeight p ω * (1 - a • permMat (swapPerm g edges ω)).det *
          (1 - a • permMat (swapPerm g edges ω))⁻¹ i j =
        bernProdWeight p ω * (1 + ((-a) • (1 : Matrix α α ℝ)) *
          swapProd (fun k => permMat (g k)) edges ω * 1).adjugate i j := by
    intro ω
    rw [mul_assoc, hinv _ (hP_u ω), swapProd_permMat]
    congr 2
    ext r c; simp [sub_eq_add_neg]
  simp_rw [hlhs]
  rw [expect_adjugate_swapProd 1 ((-a) • (1 : Matrix α α ℝ)) 1 (fun k => permMat (g k)) edges p i j]
  change (1 + (-a) • (1 : Matrix α α ℝ) * M * 1).adjugate i j = (1 - a • M).det * (1 - a • M)⁻¹ i j
  rw [hinv _ hM_u]
  congr 1
  ext r c; simp [sub_eq_add_neg]

/-- Quadratic-form version of eq (35): for any deterministic vector `f : α → ℝ` (fixed given exposure),
`E[det(1 - a P_π) * ⟨f, (1 - a P_π)⁻¹ f⟩] = det(1 - a M) * ⟨f, (1 - a M)⁻¹ f⟩`. -/
theorem condExpect_resolvent_quadForm_Q35 {K : ℕ} (g : Fin (K + 1) → Equiv.Perm α)
    (edges : Fin K → α × α) (p : Fin K → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (f : α → ℝ) :
    ∑ ω : Fin K → Bool, bernProdWeight p ω *
        (1 - a • permMat (swapPerm g edges ω)).det *
        (∑ i : α, f i * ((1 - a • permMat (swapPerm g edges ω))⁻¹ *ᵥ f) i) =
      (1 - a • meanSwapProd (fun k => permMat (g k)) edges p).det *
        (∑ i : α, f i * ((1 - a • meanSwapProd (fun k => permMat (g k)) edges p)⁻¹ *ᵥ f) i) := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ i : α, ∑ j : α, f i * f j *
      (∑ ω : Fin K → Bool, bernProdWeight p ω *
        (1 - a • permMat (swapPerm g edges ω)).det *
        (1 - a • permMat (swapPerm g edges ω))⁻¹ i j)
  · apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ω _; ring
  · simp_rw [condExpect_resolvent_Q35 g edges p hp ha0 ha1]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring

open Classical in
/-- Directed step count from `i` to first hit of `T` along `σ` (0 if `i ∈ T`). -/
noncomputable def hitStepsTo (σ : Equiv.Perm α) (T : Finset α) (i : α) : ℕ :=
  if h : ∃ k : ℕ, (σ : α → α)^[k] i ∈ T then Nat.find h else 0

open Classical in
/-- Directed hitting weight from `i` to `T` with survival factor `a`:
equals `a ^ k` if `i` reaches `T` in `k` steps (`1` if `i ∈ T`), and `0` if `i`'s cycle avoids `T`. -/
noncomputable def hitWeightTo (σ : Equiv.Perm α) (T : Finset α) (a : ℝ) (i : α) : ℝ :=
  if ∃ k : ℕ, (σ : α → α)^[k] i ∈ T then a ^ hitStepsTo σ T i else 0

theorem hitWeightTo_eq_inv_mulVec (σ : Equiv.Perm α) (T : Finset α) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) :
    let D := Matrix.diagonal (fun x : α => if x ∈ T then (0 : ℝ) else a)
    ((1 - D * permMat σ)⁻¹ *ᵥ (fun x => if x ∈ T then (1 : ℝ) else 0)) = hitWeightTo σ T a := by
  intro D
  have hQ0 : ∀ i j, 0 ≤ (D * permMat σ) i j := by
    intro i j; simp only [D, Matrix.diagonal_mul, permMat, Matrix.of_apply]
    split_ifs <;> linarith
  have hQrow : ∀ i, ∑ j, (D * permMat σ) i j ≤ a := by
    intro i; simp only [D, Matrix.diagonal_mul, permMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ i)]
    · split_ifs <;> simp [ha0]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (mem_univ _) h
  have hunit := isUnit_one_sub_of_rowSum_lt_one hQ0 hQrow ha1
  -- Show `(1 - D * permMat σ) *ᵥ hitWeightTo σ T a = indicator T`
  have hsol : (1 - D * permMat σ) *ᵥ hitWeightTo σ T a = fun x => if x ∈ T then (1 : ℝ) else 0 := by
    ext i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have hDPi : ((D * permMat σ) *ᵥ hitWeightTo σ T a) i =
        (if i ∈ T then (0 : ℝ) else a) * hitWeightTo σ T a (σ i) := by
      simp only [Matrix.mulVec, dotProduct, D, Matrix.diagonal_mul, permMat, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ i)]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (mem_univ _) h
    simp only [Pi.sub_apply, hDPi]
    by_cases hiT : i ∈ T
    · simp only [hiT, ↓reduceIte, zero_mul, sub_zero, hitWeightTo, hitStepsTo]
      have hex : ∃ k : ℕ, (σ : α → α)^[k] i ∈ T := ⟨0, hiT⟩
      rw [dif_pos hex, if_pos hex]
      have h0 : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hiT)
      rw [h0, pow_zero]
    · simp only [hiT, ↓reduceIte]
      by_cases hex : ∃ k : ℕ, (σ : α → α)^[k] i ∈ T
      · have hpos : 0 < Nat.find hex := by
          by_contra hle; have h0 : Nat.find hex = 0 := by omega
          exact hiT (by simpa [h0] using Nat.find_spec hex)
        have hex' : ∃ k : ℕ, (σ : α → α)^[k] (σ i) ∈ T := by
          refine ⟨Nat.find hex - 1, ?_⟩
          have hspec := Nat.find_spec hex
          have hstep : (σ : α → α)^[Nat.find hex] i = (σ : α → α)^[Nat.find hex - 1] (σ i) := by
            conv_lhs => rw [show Nat.find hex = (Nat.find hex - 1) + 1 by omega, Function.iterate_succ_apply]
          rwa [← hstep]
        have hfind' : Nat.find hex' = Nat.find hex - 1 := by
          apply le_antisymm
          · apply Nat.find_min' hex'
            have hspec := Nat.find_spec hex
            have hstep : (σ : α → α)^[Nat.find hex] i = (σ : α → α)^[Nat.find hex - 1] (σ i) := by
              conv_lhs => rw [show Nat.find hex = (Nat.find hex - 1) + 1 by omega, Function.iterate_succ_apply]
            rwa [← hstep]
          · have hmin : Nat.find hex ≤ Nat.find hex' + 1 := by
              apply Nat.find_min' hex
              rw [Function.iterate_succ_apply]
              exact Nat.find_spec hex'
            omega
        simp only [hitWeightTo, hitStepsTo, if_pos hex, if_pos hex', dif_pos hex, dif_pos hex', hfind']
        have hpow : a ^ Nat.find hex = a * a ^ (Nat.find hex - 1) := by
          rw [← pow_succ', show Nat.find hex - 1 + 1 = Nat.find hex by omega]
        rw [hpow]
        ring
      · have hex' : ¬ ∃ k : ℕ, (σ : α → α)^[k] (σ i) ∈ T := by
          rintro ⟨k, hk⟩
          exact hex ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
        simp only [hitWeightTo, if_neg hex, if_neg hex', mul_zero, sub_zero]
  have := congrArg (fun u => (1 - D * permMat σ)⁻¹ *ᵥ u) hsol
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at this
  exact this.symm

/-- Section 15.1 single-pin conditional hitting identity:
For `T = {x}`, `D = diagonal (fun y => if y = x then 0 else a)`:
`E[det(1 - D P_π) * hitWeightTo (σ ω) {x} a i] = det(1 - D M) * ((1 - D M)⁻¹ *ᵥ 1_{x}) i`. -/
theorem condExpect_singlePinHit_Q15_1 {K : ℕ} (g : Fin (K + 1) → Equiv.Perm α)
    (edges : Fin K → α × α) (p : Fin K → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (x i : α) :
    let D := Matrix.diagonal (fun y : α => if y = x then (0 : ℝ) else a)
    let M := meanSwapProd (fun k => permMat (g k)) edges p
    ∑ ω : Fin K → Bool, bernProdWeight p ω *
        (1 - D * permMat (swapPerm g edges ω)).det *
        hitWeightTo (swapPerm g edges ω) {x} a i =
      (1 - D * M).det * ((1 - D * M)⁻¹ *ᵥ (fun y => if y = x then (1 : ℝ) else 0)) i := by
  intro D M
  have hQ0_M : ∀ r c, 0 ≤ (D * M) r c := by
    intro r c; simp only [D, Matrix.diagonal_mul]; split_ifs
    · simp
    · exact mul_nonneg ha0 (meanSwapProd_nonneg g edges p hp r c)
  have hQrow_M : ∀ r, ∑ c, (D * M) r c ≤ a := by
    intro r; simp only [D, Matrix.diagonal_mul]; split_ifs
    · simp [ha0]
    · rw [← Finset.mul_sum, meanSwapProd_rowSum, mul_one]
  have hM_u := isUnit_one_sub_of_rowSum_lt_one hQ0_M hQrow_M ha1
  have hinv_col : ∀ (X : Matrix α α ℝ), IsUnit X.det →
      X.det * (X⁻¹ *ᵥ (fun y => if y = x then (1 : ℝ) else 0)) i = X.adjugate i x := by
    intro X hXu
    have hv : (X⁻¹ *ᵥ (fun y => if y = x then (1 : ℝ) else 0)) i = X⁻¹ i x := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [hyx]
      · intro hx; exact absurd (mem_univ x) hx
    rw [hv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      ← mul_assoc, mul_inv_cancel₀ hXu.ne_zero, one_mul]
  have hlhs : ∀ ω : Fin K → Bool,
      bernProdWeight p ω * (1 - D * permMat (swapPerm g edges ω)).det *
          hitWeightTo (swapPerm g edges ω) {x} a i =
        bernProdWeight p ω *
          (1 + (-D) * swapProd (fun k => permMat (g k)) edges ω * 1).adjugate i x := by
    intro ω
    have hD_eq : D = Matrix.diagonal (fun y : α => if y ∈ ({x} : Finset α) then (0 : ℝ) else a) := by
      ext r c; simp [D]
    have hhit := congrFun (hitWeightTo_eq_inv_mulVec (swapPerm g edges ω) {x} ha0 ha1) i
    simp only [Finset.mem_singleton] at hhit
    rw [← hhit]
    have hQ0_ω : ∀ r c, 0 ≤ (D * permMat (swapPerm g edges ω)) r c := by
      intro r c; simp only [D, Matrix.diagonal_mul, permMat, Matrix.of_apply]
      split_ifs <;> linarith
    have hQrow_ω : ∀ r, ∑ c, (D * permMat (swapPerm g edges ω)) r c ≤ a := by
      intro r; simp only [D, Matrix.diagonal_mul, permMat, Matrix.of_apply]
      rw [Finset.sum_eq_single (swapPerm g edges ω r)]
      · split_ifs <;> simp [ha0]
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (mem_univ _) h
    have hω_u := isUnit_one_sub_of_rowSum_lt_one hQ0_ω hQrow_ω ha1
    rw [mul_assoc, hinv_col _ hω_u, swapProd_permMat]
    congr 2
    ext r c; simp [sub_eq_add_neg]
  simp_rw [hlhs]
  rw [expect_adjugate_swapProd 1 (-D) 1 (fun k => permMat (g k)) edges p i x]
  change (1 + -D * M * 1).adjugate i x =
    (1 - D * M).det * ((1 - D * M)⁻¹ *ᵥ (fun y => if y = x then (1 : ℝ) else 0)) i
  rw [hinv_col _ hM_u]
  congr 1
  ext r c; simp [sub_eq_add_neg]

open Classical in
/-- Strictly positive first return time of `i ∈ T` to `T` under `σ`. -/
noncomputable def returnTimeTo (σ : Equiv.Perm α) (T : Finset α) (i : α) : ℕ :=
  if h : ∃ k : ℕ, 0 < k ∧ (σ : α → α)^[k] i ∈ T then Nat.find h else 0

theorem returnTimeTo_pos_of_mem (σ : Equiv.Perm α) {T : Finset α} {i : α} (hi : i ∈ T) :
    0 < returnTimeTo σ T i := by
  have hex : ∃ k : ℕ, 0 < k ∧ (σ : α → α)^[k] i ∈ T :=
    ⟨cycleLen σ i, cycleLen_pos σ i, by unfold cycleLen; rw [Function.iterate_minimalPeriod]; exact hi⟩
  simp only [returnTimeTo, dif_pos hex]
  exact (Nat.find_spec hex).1

theorem a_pow_returnTimeTo_eq (σ : Equiv.Perm α) {T : Finset α} {i : α} (hi : i ∈ T) (a : ℝ) :
    a ^ returnTimeTo σ T i = a * hitWeightTo σ T a (σ i) := by
  have hex : ∃ k : ℕ, 0 < k ∧ (σ : α → α)^[k] i ∈ T :=
    ⟨cycleLen σ i, cycleLen_pos σ i, by unfold cycleLen; rw [Function.iterate_minimalPeriod]; exact hi⟩
  have hpos : 0 < Nat.find hex := (Nat.find_spec hex).1
  have hex' : ∃ k : ℕ, (σ : α → α)^[k] (σ i) ∈ T := by
    refine ⟨Nat.find hex - 1, ?_⟩
    have hspec := (Nat.find_spec hex).2
    have hstep : (σ : α → α)^[Nat.find hex] i = (σ : α → α)^[Nat.find hex - 1] (σ i) := by
      conv_lhs => rw [show Nat.find hex = (Nat.find hex - 1) + 1 by omega, Function.iterate_succ_apply]
    rwa [← hstep]
  have hfind' : Nat.find hex' = Nat.find hex - 1 := by
    apply le_antisymm
    · apply Nat.find_min' hex'
      have hspec := (Nat.find_spec hex).2
      have hstep : (σ : α → α)^[Nat.find hex] i = (σ : α → α)^[Nat.find hex - 1] (σ i) := by
        conv_lhs => rw [show Nat.find hex = (Nat.find hex - 1) + 1 by omega, Function.iterate_succ_apply]
      rwa [← hstep]
    · have hmin : Nat.find hex ≤ Nat.find hex' + 1 := by
        apply Nat.find_min' hex
        exact ⟨Nat.succ_pos _, by rw [Function.iterate_succ_apply]; exact Nat.find_spec hex'⟩
      omega
  simp only [returnTimeTo, dif_pos hex, hitWeightTo, hitStepsTo, if_pos hex', dif_pos hex', hfind']
  have : Nat.find hex = (Nat.find hex - 1) + 1 := by omega
  conv_lhs => rw [this, pow_succ']

/-- Section 2 multi-pin return identity leading directly to eq (6):
For `T ⊆ α`, `D = diagonal (fun y => if y ∈ T then 0 else a)`:
`E[det(1 - D P_π) * ∑ i ∈ T, a ^ returnTimeTo (σ ω) T i] = det(1 - D M) * ∑ i ∈ T, (a • M *ᵥ f) i`,
where `f = (1 - D M)⁻¹ *ᵥ 1_T` satisfies `f|_T = 1` and `f = (a • M) *ᵥ f` outside `T`. -/
theorem condExpect_multiPinReturn_eq6 {K : ℕ} (g : Fin (K + 1) → Equiv.Perm α)
    (edges : Fin K → α × α) (p : Fin K → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (T : Finset α) :
    let D := Matrix.diagonal (fun y : α => if y ∈ T then (0 : ℝ) else a)
    let M := meanSwapProd (fun k => permMat (g k)) edges p
    let f := (1 - D * M)⁻¹ *ᵥ (fun y => if y ∈ T then (1 : ℝ) else 0)
    ∑ ω : Fin K → Bool, bernProdWeight p ω *
        (1 - D * permMat (swapPerm g edges ω)).det *
        (∑ i ∈ T, a ^ returnTimeTo (swapPerm g edges ω) T i) =
      (1 - D * M).det * (∑ i ∈ T, ((a • M) *ᵥ f) i) := by
  intro D M f
  have hQ0_M : ∀ r c, 0 ≤ (D * M) r c := by
    intro r c; simp only [D, Matrix.diagonal_mul]; split_ifs
    · simp
    · exact mul_nonneg ha0 (meanSwapProd_nonneg g edges p hp r c)
  have hQrow_M : ∀ r, ∑ c, (D * M) r c ≤ a := by
    intro r; simp only [D, Matrix.diagonal_mul]; split_ifs
    · simp [ha0]
    · rw [← Finset.mul_sum, meanSwapProd_rowSum, mul_one]
  have hM_u := isUnit_one_sub_of_rowSum_lt_one hQ0_M hQrow_M ha1
  have hterm : ∀ (X : Matrix α α ℝ), IsUnit (1 - D * X).det → ∀ i : α,
      (1 - D * X).det * ((a • X) *ᵥ ((1 - D * X)⁻¹ *ᵥ (fun y => if y ∈ T then (1 : ℝ) else 0))) i =
        a * ∑ t ∈ T, (X * (1 - D * X).adjugate) i t := by
    intro X hXu i
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec]
    have hsum : ((X * (1 - D * X)⁻¹) *ᵥ (fun y => if y ∈ T then (1 : ℝ) else 0)) i =
        ∑ t ∈ T, (X * (1 - D * X)⁻¹) i t := by
      simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
        Finset.univ_inter]
    rw [hsum, Matrix.inv_def, Matrix.mul_smul]
    simp only [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', ← Finset.mul_sum]
    have hne := hXu.ne_zero
    calc (1 - D * X).det * (a * ((1 - D * X).det⁻¹ * ∑ t ∈ T, (X * (1 - D * X).adjugate) i t))
        = a * (((1 - D * X).det * (1 - D * X).det⁻¹) * ∑ t ∈ T, (X * (1 - D * X).adjugate) i t) := by ring
      _ = a * ∑ t ∈ T, (X * (1 - D * X).adjugate) i t := by rw [mul_inv_cancel₀ hne, one_mul]
  -- Rewrite LHS using `a_pow_returnTimeTo_eq` and `hitWeightTo_eq_inv_mulVec`
  have hlhs_ω : ∀ ω : Fin K → Bool,
      (1 - D * permMat (swapPerm g edges ω)).det *
          (∑ i ∈ T, a ^ returnTimeTo (swapPerm g edges ω) T i) =
        a * ∑ i ∈ T, ∑ t ∈ T,
          (swapProd (fun k => permMat (g k)) edges ω *
            (1 - D * swapProd (fun k => permMat (g k)) edges ω).adjugate) i t := by
    intro ω
    have hQ0_ω : ∀ r c, 0 ≤ (D * permMat (swapPerm g edges ω)) r c := by
      intro r c; simp only [D, Matrix.diagonal_mul, permMat, Matrix.of_apply]
      split_ifs <;> linarith
    have hQrow_ω : ∀ r, ∑ c, (D * permMat (swapPerm g edges ω)) r c ≤ a := by
      intro r; simp only [D, Matrix.diagonal_mul, permMat, Matrix.of_apply]
      rw [Finset.sum_eq_single (swapPerm g edges ω r)]
      · split_ifs <;> simp [ha0]
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (mem_univ _) h
    have hω_u := isUnit_one_sub_of_rowSum_lt_one hQ0_ω hQrow_ω ha1
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hiT
    rw [a_pow_returnTimeTo_eq (swapPerm g edges ω) hiT a,
      ← hitWeightTo_eq_inv_mulVec (swapPerm g edges ω) T ha0 ha1]
    have hstep : a * ((1 - D * permMat (swapPerm g edges ω))⁻¹ *ᵥ
          (fun x => if x ∈ T then (1 : ℝ) else 0)) (swapPerm g edges ω i) =
        ((a • permMat (swapPerm g edges ω)) *ᵥ
          ((1 - D * permMat (swapPerm g edges ω))⁻¹ *ᵥ
            (fun x => if x ∈ T then (1 : ℝ) else 0))) i := by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, permMat_mulVec]
    rw [hstep, hterm _ hω_u i, swapProd_permMat]
  simp_rw [mul_assoc, hlhs_ω]
  -- Swap sums and apply `expect_swapProd_mul_adjugate`
  trans a * ∑ i ∈ T, ∑ t ∈ T,
      (∑ ω : Fin K → Bool, bernProdWeight p ω *
        (swapProd (fun k => permMat (g k)) edges ω *
          (1 - D * swapProd (fun k => permMat (g k)) edges ω).adjugate) i t)
  · rw [Finset.mul_sum]
    trans ∑ ω : Fin K → Bool, ∑ i ∈ T, ∑ t ∈ T,
        a * (bernProdWeight p ω *
          (swapProd (fun k => permMat (g k)) edges ω *
            (1 - D * swapProd (fun k => permMat (g k)) edges ω).adjugate) i t)
    · apply Finset.sum_congr rfl; intro ω _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _; ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      rw [Finset.mul_sum]
  · simp_rw [expect_swapProd_mul_adjugate 1 D (fun k => permMat (g k)) edges p]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (hterm M hM_u i).symm

end ConditionalIdentities

end Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
