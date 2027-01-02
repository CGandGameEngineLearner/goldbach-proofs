import Mathlib

/-!
Elementary Smith normal form over a `WithZero (Multiplicative ℤ)`-valued field
and the resulting lattice index formula `[T(O^d) : π^m O^d] = q^(m * d)` when
`Valued.v (det T) = 1`.
-/

namespace V4LRU.DvrIndex
noncomputable section

open scoped BigOperators Classical

/-- Integral matrices in `GL_d(K)` relative to `O`. -/
def isGLInt {d : ℕ} {K : Type*} [Field K] (O : ValuationSubring K)
    (g : (Matrix (Fin d) (Fin d) K)ˣ) : Prop :=
  ∀ i j : Fin d, g.val i j ∈ O ∧ g.inv i j ∈ O

lemma isGLInt_one {d : ℕ} {K : Type*} [Field K] (O : ValuationSubring K) :
    isGLInt O (1 : (Matrix (Fin d) (Fin d) K)ˣ) := fun i j => by
  by_cases h : i = j <;> simp [h, one_mem, zero_mem]

lemma isGLInt_mul {d : ℕ} {K : Type*} [Field K] (O : ValuationSubring K)
    {a b : (Matrix (Fin d) (Fin d) K)ˣ} (ha : isGLInt O a) (hb : isGLInt O b) :
    isGLInt O (a * b) := fun i j => by
  constructor
  · simp only [Units.val_mul, Matrix.mul_apply]
    exact sum_mem fun k _ => mul_mem (ha i k).1 (hb k j).1
  · simp only [Units.inv_eq_val_inv, mul_inv_rev, Units.val_mul, Matrix.mul_apply]
    exact sum_mem fun k _ => mul_mem (hb i k).2 (ha k j).2

lemma isGLInt_inv {d : ℕ} {K : Type*} [Field K] (O : ValuationSubring K)
    {a : (Matrix (Fin d) (Fin d) K)ˣ} (ha : isGLInt O a) :
    isGLInt O a⁻¹ := fun i j => ⟨(ha i j).2, (ha i j).1⟩

lemma val_det_eq_one_of_isGLInt {d : ℕ} {K : Type*} [Field K]
    [Valued K (WithZero (Multiplicative ℤ))]
    {g : (Matrix (Fin d) (Fin d) K)ˣ}
    (hg : isGLInt (Valued.v (R := K)).valuationSubring g) :
    Valued.v g.val.det = 1 := by
  have hle : ∀ (M : Matrix (Fin d) (Fin d) K), (∀ i j, Valued.v (M i j) ≤ 1) →
      Valued.v M.det ≤ 1 := fun M hM => by
    rw [Matrix.det_apply]
    have hsum : ∀ (S : Finset (Equiv.Perm (Fin d))) (f : Equiv.Perm (Fin d) → K),
        (∀ x ∈ S, Valued.v (f x) ≤ 1) → Valued.v (∑ x ∈ S, f x) ≤ 1 := fun S f hf => by
      induction S using Finset.induction_on with
      | empty => simp
      | insert x S hx ih =>
        rw [Finset.sum_insert hx]
        exact (Valued.v.map_add _ _).trans (max_le (hf x (Finset.mem_insert_self x S))
          (ih fun y hy => hf y (Finset.mem_insert_of_mem hy)))
    refine hsum _ _ fun σ _ => ?_
    have hsign : Valued.v ((Equiv.Perm.sign σ : ℤ) : K) ≤ 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [Units.smul_def, zsmul_eq_mul, map_mul, map_prod]
    calc Valued.v ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, Valued.v (M (σ i) i)
        ≤ 1 * 1 := mul_le_mul' hsign (Finset.prod_le_one' fun i _ => hM (σ i) i)
      _ = 1 := one_mul 1
  have h1 : Valued.v g.val.det ≤ 1 := hle g.val fun i j => (hg i j).1
  have h2 : Valued.v g.inv.det ≤ 1 := hle g.inv fun i j => (hg i j).2
  have hmul : Valued.v g.val.det * Valued.v g.inv.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, g.val_inv, Matrix.det_one, map_one]
  refine le_antisymm h1 ?_
  by_contra hlt; push Not at hlt
  have : Valued.v g.val.det * Valued.v g.inv.det < 1 := by
    calc Valued.v g.val.det * Valued.v g.inv.det
        ≤ Valued.v g.val.det * 1 := mul_le_mul' le_rfl h2
      _ = Valued.v g.val.det := mul_one _
      _ < 1 := hlt
  exact this.ne hmul

private lemma permUnit_isGLInt {d : ℕ} {K : Type*} [Field K] (O : ValuationSubring K)
    (σ : Equiv.Perm (Fin d)) :
    let P : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => if i = σ j then 1 else 0
    let Q : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => if σ i = j then 1 else 0
    ∃ U : (Matrix (Fin d) (Fin d) K)ˣ, U.val = P ∧ U.inv = Q ∧ isGLInt O U := by
  intro P Q
  have hPQ : P * Q = 1 := by
    ext i j; simp only [Matrix.mul_apply, P, Q, Matrix.of_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp [σ.apply_symm_apply]
    · intro k _ hk
      have : i ≠ σ k := fun h => hk (by rw [h, σ.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQP : Q * P = 1 := by
    ext i j; simp only [Matrix.mul_apply, P, Q, Matrix.of_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (σ i)]
    · simp [σ.injective.eq_iff]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨⟨P, Q, hPQ, hQP⟩, rfl, rfl, fun i j => ⟨?_, ?_⟩⟩
  · by_cases h : i = σ j <;> simp [P, h, one_mem, zero_mem]
  · by_cases h : σ i = j <;> simp [Q, h, one_mem, zero_mem]

private lemma elemRowUnit {d : ℕ} {K : Type*} [Field K] (O : ValuationSubring K)
    (i₀ j₀ : Fin d) (hij : i₀ ≠ j₀) (c : K) (hc : c ∈ O) :
    ∃ U : (Matrix (Fin d) (Fin d) K)ˣ,
      isGLInt O U ∧
      U.val = 1 + Matrix.single i₀ j₀ c ∧
      U.inv = 1 - Matrix.single i₀ j₀ c := by
  have hsq : Matrix.single i₀ j₀ c * Matrix.single i₀ j₀ c = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : i₀ = i ∧ j₀ = k
    · by_cases h2 : i₀ = k ∧ j₀ = j
      · exact absurd (h1.2.trans h2.1.symm) hij.symm
      · rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  have h1 : (1 + Matrix.single i₀ j₀ c) * (1 - Matrix.single i₀ j₀ c) = 1 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hsq]; abel
  have h2 : (1 - Matrix.single i₀ j₀ c) * (1 + Matrix.single i₀ j₀ c) = 1 := by
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hsq]; abel
  refine ⟨⟨1 + Matrix.single i₀ j₀ c, 1 - Matrix.single i₀ j₀ c, h1, h2⟩, fun i j => ⟨?_, ?_⟩, rfl, rfl⟩
  · exact add_mem (by simp only [Matrix.one_apply]; split_ifs <;> [exact one_mem O; exact zero_mem O])
      (by simp only [Matrix.single_apply]; split_ifs <;> [exact hc; exact zero_mem O])
  · exact sub_mem (by simp only [Matrix.one_apply]; split_ifs <;> [exact one_mem O; exact zero_mem O])
      (by simp only [Matrix.single_apply]; split_ifs <;> [exact hc; exact zero_mem O])

/-- Elementary Smith normal form over a `WithZero (Multiplicative ℤ)`-valued field `K`:
every invertible matrix factors as `U * diag(π^(a i)) * V` with `U, V ∈ GL_d(O)`. -/
theorem dvr_smith_diag {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    (π : Kˣ) (hπ : Valued.v π.val = WithZero.exp (-1 : ℤ)) :
    let O := (Valued.v (R := K)).valuationSubring
    ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) K), A.det ≠ 0 →
      ∃ (U V : (Matrix (Fin d) (Fin d) K)ˣ) (a : Fin d → ℤ),
        isGLInt O U ∧ isGLInt O V ∧
        A = U.val * Matrix.diagonal (fun i => π.val ^ a i) * V.val := by
  intro O d
  induction d with
  | zero =>
    intro A _
    refine ⟨1, 1, Fin.elim0, isGLInt_one O, isGLInt_one O, Matrix.ext fun i => i.elim0⟩
  | succ d ih =>
    intro A hdet
    -- Find entry (i₀, j₀) of maximum valuation
    have hnz : ∃ p : Fin (d + 1) × Fin (d + 1), A p.1 p.2 ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : A = 0 := Matrix.ext fun i j => hall (i, j)
      haveI : Nonempty (Fin (d + 1)) := ⟨0⟩
      rw [h0, Matrix.det_zero] at hdet; exact hdet rfl
    obtain ⟨p₀, hp₀_nz⟩ := hnz
    obtain ⟨pm, _, hpm_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1)))
      (fun p => Valued.v (A p.1 p.2)) ⟨p₀, Finset.mem_univ p₀⟩
    have hpm_nz : A pm.1 pm.2 ≠ 0 := fun hz => by
      have := hpm_max p₀ (Finset.mem_univ p₀)
      rw [hz, map_zero] at this
      exact (zero_lt_iff.mpr (by rw [ne_eq, Valuation.zero_iff]; exact hp₀_nz)).not_ge this
    -- Swap pm.1 ↔ 0 on left and pm.2 ↔ 0 on right
    obtain ⟨Pr, hPr_v, _, hPr_int⟩ := permUnit_isGLInt O (Equiv.swap (0 : Fin (d + 1)) pm.1)
    obtain ⟨Pc, hPc_v, _, hPc_int⟩ := permUnit_isGLInt O (Equiv.swap (0 : Fin (d + 1)) pm.2)
    let B := Pr.val * A * Pc.val
    have hB00 : B 0 0 = A pm.1 pm.2 := by
      simp only [B, hPr_v, hPc_v, Matrix.mul_apply, Matrix.of_apply,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single pm.2]
      · simp only [Equiv.swap_apply_left, ite_true]
        rw [Finset.sum_eq_single pm.1]
        · simp [Equiv.swap_apply_self]
        · intro k _ hk
          have hne : (0 : Fin (d + 1)) ≠ Equiv.swap 0 pm.1 k := fun h => by
            have := congrArg (Equiv.swap 0 pm.1) h
            rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at this
            exact hk this.symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro l _ hl; simp [show l ≠ pm.2 from hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB_div : ∀ i j : Fin (d + 1), B i j * (B 0 0)⁻¹ ∈ O := fun i j => by
      change Valued.v (B i j * (B 0 0)⁻¹) ≤ 1
      rw [map_mul, map_inv₀, hB00]
      have hBij : B i j = A (Equiv.swap 0 pm.1 i) (Equiv.swap 0 pm.2 j) := by
        simp only [B, hPr_v, hPc_v, Matrix.mul_apply, Matrix.of_apply,
          ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single (Equiv.swap 0 pm.2 j)]
        · simp only [ite_true]
          rw [Finset.sum_eq_single (Equiv.swap 0 pm.1 i)]
          · simp [Equiv.swap_apply_self]
          · intro k _ hk; simp [show i ≠ Equiv.swap 0 pm.1 k from fun h =>
              hk (by rw [h, Equiv.swap_apply_self])]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hBij]
      have hle := hpm_max (Equiv.swap 0 pm.1 i, Equiv.swap 0 pm.2 j) (Finset.mem_univ _)
      have hv_pos : 0 < Valued.v (A pm.1 pm.2) :=
        zero_lt_iff.mpr (by rw [ne_eq, Valuation.zero_iff]; exact hpm_nz)
      calc Valued.v (A (Equiv.swap 0 pm.1 i) (Equiv.swap 0 pm.2 j)) * (Valued.v (A pm.1 pm.2))⁻¹
          ≤ Valued.v (A pm.1 pm.2) * (Valued.v (A pm.1 pm.2))⁻¹ := mul_le_mul' hle le_rfl
        _ = 1 := mul_inv_cancel₀ hv_pos.ne'
    have hB00_nz : B 0 0 ≠ 0 := hB00 ▸ hpm_nz
    -- Clear column 0 (rows i.succ) using left multiplication by integral unit El
    let El_mat : Matrix (Fin (d + 1)) (Fin (d + 1)) K := Matrix.of fun i j =>
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) i j +
      if i ≠ 0 ∧ j = 0 then -(B i 0 * (B 0 0)⁻¹) else 0
    let El_inv : Matrix (Fin (d + 1)) (Fin (d + 1)) K := Matrix.of fun i j =>
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) i j -
      if i ≠ 0 ∧ j = 0 then -(B i 0 * (B 0 0)⁻¹) else 0
    have hEl1 : El_mat * El_inv = 1 := by
      ext i j; simp only [Matrix.mul_apply, El_mat, El_inv, Matrix.of_apply, Matrix.one_apply]
      have hterm : ∀ k : Fin (d + 1),
          ((if i = k then (1 : K) else 0) + if i ≠ 0 ∧ k = 0 then -(B i 0 * (B 0 0)⁻¹) else 0) *
          ((if k = j then 1 else 0) - if k ≠ 0 ∧ j = 0 then -(B k 0 * (B 0 0)⁻¹) else 0) =
          (if i = k then (1 : K) else 0) * (if k = j then 1 else 0) -
          (if i = k then (1 : K) else 0) * (if k ≠ 0 ∧ j = 0 then -(B k 0 * (B 0 0)⁻¹) else 0) +
          (if i ≠ 0 ∧ k = 0 then -(B i 0 * (B 0 0)⁻¹) else 0) * (if k = j then 1 else 0) := fun k => by
        have hz : (if i ≠ 0 ∧ k = 0 then -(B i 0 * (B 0 0)⁻¹) else 0) *
            (if k ≠ 0 ∧ j = 0 then -(B k 0 * (B 0 0)⁻¹) else 0) = 0 := by
          by_cases hk : k = 0 <;> simp [hk]
        rw [add_mul, mul_sub, mul_sub, hz, sub_zero]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hs1 : ∑ k : Fin (d + 1), (if i = k then (1 : K) else 0) * (if k = j then 1 else 0) =
          if i = j then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hs2 : ∑ k : Fin (d + 1), (if i = k then (1 : K) else 0) *
          (if k ≠ 0 ∧ j = 0 then -(B k 0 * (B 0 0)⁻¹) else 0) =
          if i ≠ 0 ∧ j = 0 then -(B i 0 * (B 0 0)⁻¹) else 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hs3 : ∑ k : Fin (d + 1), (if i ≠ 0 ∧ k = 0 then -(B i 0 * (B 0 0)⁻¹) else 0) *
          (if k = j then 1 else 0) =
          if i ≠ 0 ∧ j = 0 then -(B i 0 * (B 0 0)⁻¹) else 0 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hs1, hs2, hs3]; ring
    have hEl2 : El_inv * El_mat = 1 := by
      ext i j; simp only [Matrix.mul_apply, El_mat, El_inv, Matrix.of_apply, Matrix.one_apply]
      have hterm : ∀ k : Fin (d + 1),
          ((if i = k then (1 : K) else 0) - if i ≠ 0 ∧ k = 0 then -(B i 0 * (B 0 0)⁻¹) else 0) *
          ((if k = j then 1 else 0) + if k ≠ 0 ∧ j = 0 then -(B k 0 * (B 0 0)⁻¹) else 0) =
          (if i = k then (1 : K) else 0) * (if k = j then 1 else 0) +
          (if i = k then (1 : K) else 0) * (if k ≠ 0 ∧ j = 0 then -(B k 0 * (B 0 0)⁻¹) else 0) -
          (if i ≠ 0 ∧ k = 0 then -(B i 0 * (B 0 0)⁻¹) else 0) * (if k = j then 1 else 0) := fun k => by
        have hz : (if i ≠ 0 ∧ k = 0 then -(B i 0 * (B 0 0)⁻¹) else 0) *
            (if k ≠ 0 ∧ j = 0 then -(B k 0 * (B 0 0)⁻¹) else 0) = 0 := by
          by_cases hk : k = 0 <;> simp [hk]
        rw [sub_mul, mul_add, mul_add, hz, add_zero]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ k : Fin (d + 1), (if i = k then (1 : K) else 0) * (if k = j then 1 else 0) =
          if i = j then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hs2 : ∑ k : Fin (d + 1), (if i = k then (1 : K) else 0) *
          (if k ≠ 0 ∧ j = 0 then -(B k 0 * (B 0 0)⁻¹) else 0) =
          if i ≠ 0 ∧ j = 0 then -(B i 0 * (B 0 0)⁻¹) else 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hs3 : ∑ k : Fin (d + 1), (if i ≠ 0 ∧ k = 0 then -(B i 0 * (B 0 0)⁻¹) else 0) *
          (if k = j then 1 else 0) =
          if i ≠ 0 ∧ j = 0 then -(B i 0 * (B 0 0)⁻¹) else 0 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hs1, hs2, hs3]; ring
    let El : (Matrix (Fin (d + 1)) (Fin (d + 1)) K)ˣ := ⟨El_mat, El_inv, hEl1, hEl2⟩
    have hEl_int : isGLInt O El := fun i j => ⟨
      by exact add_mem (by simp only [Matrix.one_apply]; split_ifs <;> [exact one_mem O; exact zero_mem O])
          (by split_ifs <;> [exact neg_mem (hB_div i 0); exact zero_mem O]),
      sub_mem (by simp only [Matrix.one_apply]; split_ifs <;> [exact one_mem O; exact zero_mem O])
        (by split_ifs <;> [exact neg_mem (hB_div i 0); exact zero_mem O])⟩
    -- Clear row 0 (cols j.succ) using right multiplication by integral unit Er
    let Er_mat : Matrix (Fin (d + 1)) (Fin (d + 1)) K := Matrix.of fun i j =>
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) i j +
      if i = 0 ∧ j ≠ 0 then -(B 0 j * (B 0 0)⁻¹) else 0
    let Er_inv : Matrix (Fin (d + 1)) (Fin (d + 1)) K := Matrix.of fun i j =>
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) i j -
      if i = 0 ∧ j ≠ 0 then -(B 0 j * (B 0 0)⁻¹) else 0
    have hEr1 : Er_mat * Er_inv = 1 := by
      ext i j; simp only [Matrix.mul_apply, Er_mat, Er_inv, Matrix.of_apply, Matrix.one_apply]
      have hterm : ∀ k : Fin (d + 1),
          ((if i = k then (1 : K) else 0) + if i = 0 ∧ k ≠ 0 then -(B 0 k * (B 0 0)⁻¹) else 0) *
          ((if k = j then 1 else 0) - if k = 0 ∧ j ≠ 0 then -(B 0 j * (B 0 0)⁻¹) else 0) =
          (if i = k then (1 : K) else 0) * (if k = j then 1 else 0) -
          (if i = k then (1 : K) else 0) * (if k = 0 ∧ j ≠ 0 then -(B 0 j * (B 0 0)⁻¹) else 0) +
          (if i = 0 ∧ k ≠ 0 then -(B 0 k * (B 0 0)⁻¹) else 0) * (if k = j then 1 else 0) := fun k => by
        have hz : (if i = 0 ∧ k ≠ 0 then -(B 0 k * (B 0 0)⁻¹) else 0) *
            (if k = 0 ∧ j ≠ 0 then -(B 0 j * (B 0 0)⁻¹) else 0) = 0 := by
          by_cases hk : k = 0 <;> simp [hk]
        rw [add_mul, mul_sub, mul_sub, hz, sub_zero]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
    have hEr2 : Er_inv * Er_mat = 1 := by
      ext i j; simp only [Matrix.mul_apply, Er_mat, Er_inv, Matrix.of_apply, Matrix.one_apply]
      have hterm : ∀ k : Fin (d + 1),
          ((if i = k then (1 : K) else 0) - if i = 0 ∧ k ≠ 0 then -(B 0 k * (B 0 0)⁻¹) else 0) *
          ((if k = j then 1 else 0) + if k = 0 ∧ j ≠ 0 then -(B 0 j * (B 0 0)⁻¹) else 0) =
          (if i = k then (1 : K) else 0) * (if k = j then 1 else 0) +
          (if i = k then (1 : K) else 0) * (if k = 0 ∧ j ≠ 0 then -(B 0 j * (B 0 0)⁻¹) else 0) -
          (if i = 0 ∧ k ≠ 0 then -(B 0 k * (B 0 0)⁻¹) else 0) * (if k = j then 1 else 0) := fun k => by
        have hz : (if i = 0 ∧ k ≠ 0 then -(B 0 k * (B 0 0)⁻¹) else 0) *
            (if k = 0 ∧ j ≠ 0 then -(B 0 j * (B 0 0)⁻¹) else 0) = 0 := by
          by_cases hk : k = 0 <;> simp [hk]
        rw [sub_mul, mul_add, mul_add, hz, add_zero]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
    let Er : (Matrix (Fin (d + 1)) (Fin (d + 1)) K)ˣ := ⟨Er_mat, Er_inv, hEr1, hEr2⟩
    have hEr_int : isGLInt O Er := fun i j => ⟨
      by exact add_mem (by simp only [Matrix.one_apply]; split_ifs <;> [exact one_mem O; exact zero_mem O])
          (by split_ifs <;> [exact neg_mem (hB_div 0 j); exact zero_mem O]),
      sub_mem (by simp only [Matrix.one_apply]; split_ifs <;> [exact one_mem O; exact zero_mem O])
        (by split_ifs <;> [exact neg_mem (hB_div 0 j); exact zero_mem O])⟩
    let C := El.val * B * Er.val
    have hElB : ∀ i j, (El.val * B) i j = B i j + if i ≠ 0 then -(B i 0 * (B 0 0)⁻¹) * B 0 j else 0 := by
      intro i j
      simp only [El, El_mat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, add_mul,
        Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      congr 1
      by_cases hi : i = 0
      · simp [hi]
      · simp [hi]
    have hC_eq : ∀ i j, C i j = (El.val * B) i j + if j ≠ 0 then (El.val * B) i 0 * -(B 0 j * (B 0 0)⁻¹) else 0 := by
      intro i j
      simp only [C, Er, Er_mat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
        mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      congr 1
      by_cases hj : j = 0
      · simp [hj]
      · simp [hj]
    have hC00 : C 0 0 = B 0 0 := by simp [hC_eq, hElB]
    have hCi0 : ∀ i : Fin d, C i.succ 0 = 0 := fun i => by
      simp only [hC_eq, Fin.succ_ne_zero, not_true_eq_false, ite_false, add_zero, hElB,
        ne_eq, not_false_eq_true, ite_true]
      field_simp [hB00_nz]; ring
    have hC0j : ∀ j : Fin d, C 0 j.succ = 0 := fun j => by
      simp only [hC_eq, Fin.succ_ne_zero, ne_eq, not_false_eq_true, ite_true, hElB,
        not_true_eq_false, ite_false, add_zero]
      field_simp [hB00_nz]; ring
    -- Write B 0 0 = u₀ * π^(a₀) with Valued.v u₀ = 1
    have hval_ne : Valued.v (B 0 0) ≠ 0 := by rw [ne_eq, Valuation.zero_iff]; exact hB00_nz
    obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℤ, Valued.v (B 0 0) = WithZero.exp e₀ := by
      cases hv : Valued.v (B 0 0) with
      | zero => exact absurd hv hval_ne
      | coe g => exact ⟨Multiplicative.toAdd g, rfl⟩
    let a₀ : ℤ := -e₀
    let u₀ : K := B 0 0 * (π.val ^ a₀)⁻¹
    have hu₀_val : Valued.v u₀ = 1 := by
      simp only [u₀, map_mul, map_inv₀, map_zpow₀, hπ, he₀, ← WithZero.exp_zsmul,
        ← WithZero.exp_neg, ← WithZero.exp_add, zsmul_eq_mul]
      change WithZero.exp (e₀ + -(a₀ * -1)) = 1
      rw [show a₀ = -e₀ from rfl]; norm_num
    have hu₀_nz : u₀ ≠ 0 := fun h0 => by rw [h0, map_zero] at hu₀_val; exact zero_ne_one hu₀_val
    have hB00_fac : B 0 0 = u₀ * π.val ^ a₀ := by
      simp [u₀, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero a₀ π.ne_zero)]
    let Du_mat : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      Matrix.diagonal fun i => if i = 0 then u₀ else 1
    let Du_inv : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      Matrix.diagonal fun i => if i = 0 then u₀⁻¹ else 1
    have hDu1 : Du_mat * Du_inv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one using 2; funext i
      by_cases hi : i = 0 <;> simp [hi, mul_inv_cancel₀ hu₀_nz]
    have hDu2 : Du_inv * Du_mat = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one using 2; funext i
      by_cases hi : i = 0 <;> simp [hi, inv_mul_cancel₀ hu₀_nz]
    let Du : (Matrix (Fin (d + 1)) (Fin (d + 1)) K)ˣ := ⟨Du_mat, Du_inv, hDu1, hDu2⟩
    have hDu_int : isGLInt O Du := fun i j => ⟨by
      by_cases h : i = j
      · subst h; by_cases hi : i = 0
        · simp [Du, Du_mat, hi]; exact hu₀_val.le
        · simp [Du, Du_mat, hi, one_mem]
      · simp [Du, Du_mat, Matrix.diagonal_apply_ne _ h, zero_mem], by
      by_cases h : i = j
      · subst h; by_cases hi : i = 0
        · simp [Du, Du_inv, hi]; exact (show Valued.v u₀⁻¹ = 1 by rw [map_inv₀, hu₀_val, inv_one]).le
        · simp [Du, Du_inv, hi, one_mem]
      · simp [Du, Du_inv, Matrix.diagonal_apply_ne _ h, zero_mem]⟩
    -- Bottom-right d × d block C'
    let C' : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => C i.succ j.succ
    have hC_det : C.det ≠ 0 := by
      simp only [C, B, Matrix.det_mul]
      have hunit : ∀ M : (Matrix (Fin (d + 1)) (Fin (d + 1)) K)ˣ, M.val.det ≠ 0 := fun M =>
        isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp M.isUnit)
      exact mul_ne_zero (mul_ne_zero (hunit El) (mul_ne_zero (mul_ne_zero (hunit Pr) hdet) (hunit Pc))) (hunit Er)
    have hC'_det : C'.det ≠ 0 := by
      rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (d + 1))] at hC_det
      · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero] at hC_det
        exact right_ne_zero_of_mul hC_det
      · intro j _ hj
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
        simp [hC0j j']
      · intro h; exact absurd (Finset.mem_univ _) h
    obtain ⟨U', V', a', hU'_int, hV'_int, hC'_eq⟩ := ih C' hC'_det
    let emb : Matrix (Fin d) (Fin d) K → Matrix (Fin (d + 1)) (Fin (d + 1)) K := fun M =>
      Matrix.of fun i j =>
        Fin.cases (Fin.cases (1 : K) (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => M i' j') j) i
    have hemb_mul : ∀ M₁ M₂, emb (M₁ * M₂) = emb M₁ * emb M₂ := fun M₁ M₂ => by
      ext i j; refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [emb, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [emb, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [emb, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [emb, Matrix.mul_apply, Fin.sum_univ_succ]
    have hemb_one : emb 1 = 1 := by
      ext i j; refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
        simp [emb, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    let Ue : (Matrix (Fin (d + 1)) (Fin (d + 1)) K)ˣ :=
      ⟨emb U'.val, emb U'.inv, by rw [← hemb_mul, U'.val_inv, hemb_one], by rw [← hemb_mul, U'.inv_val, hemb_one]⟩
    let Ve : (Matrix (Fin (d + 1)) (Fin (d + 1)) K)ˣ :=
      ⟨emb V'.val, emb V'.inv, by rw [← hemb_mul, V'.val_inv, hemb_one], by rw [← hemb_mul, V'.inv_val, hemb_one]⟩
    have hUe_int : isGLInt O Ue := fun i j => ⟨
      by refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
         · exact one_mem O
         · exact zero_mem O
         · exact zero_mem O
         · exact (hU'_int i' j').1,
      by refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
         · exact one_mem O
         · exact zero_mem O
         · exact zero_mem O
         · exact (hU'_int i' j').2⟩
    have hVe_int : isGLInt O Ve := fun i j => ⟨
      by refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
         · exact one_mem O
         · exact zero_mem O
         · exact zero_mem O
         · exact (hV'_int i' j').1,
      by refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
         · exact one_mem O
         · exact zero_mem O
         · exact zero_mem O
         · exact (hV'_int i' j').2⟩
    let a : Fin (d + 1) → ℤ := Fin.cons a₀ a'
    let Ufin := Pr⁻¹ * El⁻¹ * Du * Ue
    let Vfin := Ve * Er⁻¹ * Pc⁻¹
    refine ⟨Ufin, Vfin, a,
      isGLInt_mul O (isGLInt_mul O (isGLInt_mul O (isGLInt_inv O hPr_int) (isGLInt_inv O hEl_int)) hDu_int) hUe_int,
      isGLInt_mul O (isGLInt_mul O hVe_int (isGLInt_inv O hEr_int)) (isGLInt_inv O hPc_int), ?_⟩
    have hC_diag : C = Du.val * Ue.val * Matrix.diagonal (fun i => π.val ^ a i) * Ve.val := by
      ext i j; refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [Du, Du_mat, Ue, Ve, emb, a, Matrix.mul_apply, Fin.sum_univ_succ, hC00, hB00_fac]
      · simp [Du, Du_mat, Ue, Ve, emb, a, Matrix.mul_apply, Fin.sum_univ_succ, hC0j j', Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
      · simp [Du, Du_mat, Ue, Ve, emb, a, Matrix.mul_apply, Fin.sum_univ_succ, hCi0 i']
      · have h1 := congrFun (congrFun hC'_eq i') j'
        simp only [C', Matrix.of_apply] at h1
        rw [h1]
        simp only [Du, Du_mat, Ue, Ve, emb, a, Matrix.mul_apply, Fin.sum_univ_succ,
          Matrix.of_apply, Matrix.diagonal_apply, Fin.cases_zero, Fin.cases_succ,
          Fin.cons_succ, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, ite_true, ite_false,
          one_mul, zero_mul, mul_one, mul_zero, zero_add, add_zero]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [Fin.succ_inj]; congr 1
          exact Finset.sum_congr rfl fun l _ => by simp [Fin.succ_inj]
    calc A = Pr⁻¹.val * B * Pc⁻¹.val := by
            simp only [B, ← mul_assoc, show Pr⁻¹.val * Pr.val = 1 from Pr.inv_val, one_mul]
            rw [mul_assoc, show Pc.val * Pc⁻¹.val = 1 from Pc.val_inv, mul_one]
      _ = Pr⁻¹.val * (El⁻¹.val * C * Er⁻¹.val) * Pc⁻¹.val := by
            congr 2; simp only [C, ← mul_assoc, show El⁻¹.val * El.val = 1 from El.inv_val, one_mul]
            rw [mul_assoc, show Er.val * Er⁻¹.val = 1 from Er.val_inv, mul_one]
      _ = Ufin.val * Matrix.diagonal (fun i => π.val ^ a i) * Vfin.val := by
            rw [hC_diag]; simp only [Ufin, Vfin, Units.val_mul, mul_assoc]

/-- Cardinality of `O / (π^a O)` equals `(Nat.card k_O)^a`. -/
lemma card_quot_pow {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    (π : Kˣ) (hπ : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (q : ℕ) (hq : Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) = q)
    (a : ℕ) :
    let O := (Valued.v (R := K)).valuationSubring
    let I : AddSubgroup O :=
      { carrier := {x : O | Valued.v x.val ≤ WithZero.exp (-(a : ℤ))}
        zero_mem' := by simp, add_mem' := fun {x y} hx hy => by
          change Valued.v (x.val + y.val) ≤ _
          exact (Valued.v.map_add _ _).trans (max_le hx hy)
        neg_mem' := fun hx => by simpa [Valued.v.map_neg] using hx }
    Nat.card (O ⧸ I) = q ^ a := by
  intro O
  have hmax : ∀ x : O, x ∈ IsLocalRing.maximalIdeal O ↔ Valued.v x.val ≤ WithZero.exp (-1 : ℤ) := by
    intro x
    have h1 : x ∈ IsLocalRing.maximalIdeal O ↔ Valued.v x.val < 1 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      constructor
      · intro hn
        by_contra hge; push Not at hge
        have heq1 : Valued.v x.val = 1 := le_antisymm x.property hge
        have hx0 : x.val ≠ 0 := fun hz => by rw [hz, map_zero] at heq1; exact zero_ne_one heq1
        have hinv : x.val⁻¹ ∈ O := by
          change Valued.v x.val⁻¹ ≤ 1; rw [map_inv₀, heq1, inv_one]
        exact hn ⟨⟨x, ⟨x.val⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0),
          Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩
      · rintro hlt ⟨u, rfl⟩
        have hinv : Valued.v (u.inv.val) ≤ 1 := u.inv.property
        have hmul : Valued.v (u.val.val) * Valued.v (u.inv.val) = 1 := by
          rw [← map_mul, show u.val.val * u.inv.val = 1 from congrArg Subtype.val u.val_inv, map_one]
        have : Valued.v (u.val.val) * Valued.v (u.inv.val) < 1 :=
          (mul_le_mul' le_rfl hinv).trans_lt (by simpa using hlt)
        exact this.ne hmul
    rw [h1]
    cases hv : Valued.v x.val with
    | zero => simp
    | coe g =>
      have hg_eq : (↑g : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd g) := rfl
      rw [hg_eq, show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 from rfl,
        WithZero.exp_lt_exp, WithZero.exp_le_exp]
      omega
  induction a with
  | zero =>
    let I0 : AddSubgroup O :=
      { carrier := {x : O | Valued.v x.val ≤ WithZero.exp (-(0 : ℤ))}
        zero_mem' := by simp, add_mem' := fun {x y} hx hy => by
          change Valued.v (x.val + y.val) ≤ _
          exact (Valued.v.map_add _ _).trans (max_le hx hy)
        neg_mem' := fun hx => by simpa [Valued.v.map_neg] using hx }
    have htop : I0 = ⊤ := by
      ext x
      constructor
      · intro _; trivial
      · intro _; show Valued.v x.val ≤ WithZero.exp (-(0 : ℤ))
        rw [neg_zero, WithZero.exp_zero]; exact x.property
    change Nat.card (O ⧸ I0) = q ^ 0
    simp [htop]
  | succ a ih =>
    let Ia : AddSubgroup O :=
      { carrier := {x : O | Valued.v x.val ≤ WithZero.exp (-(a : ℤ))}
        zero_mem' := by simp, add_mem' := fun {x y} hx hy => by
          change Valued.v (x.val + y.val) ≤ _
          exact (Valued.v.map_add _ _).trans (max_le hx hy)
        neg_mem' := fun hx => by simpa [Valued.v.map_neg] using hx }
    let Ia1 : AddSubgroup O :=
      { carrier := {x : O | Valued.v x.val ≤ WithZero.exp (-((a + 1 : ℕ) : ℤ))}
        zero_mem' := by simp, add_mem' := fun {x y} hx hy => by
          change Valued.v (x.val + y.val) ≤ _
          exact (Valued.v.map_add _ _).trans (max_le hx hy)
        neg_mem' := fun hx => by simpa [Valued.v.map_neg] using hx }
    have hle : Ia1 ≤ Ia := fun x hx => hx.trans (WithZero.exp_le_exp.mpr (by omega))
    let φ : (O ⧸ Ia1) →+ (O ⧸ Ia) := QuotientAddGroup.lift Ia1 (QuotientAddGroup.mk' Ia)
      fun x hx => (QuotientAddGroup.eq_zero_iff x).mpr (hle hx)
    have hsurj : Function.Surjective φ := fun y => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨QuotientAddGroup.mk x, rfl⟩
    let ψ : IsLocalRing.ResidueField O →+ φ.ker :=
      { toFun := fun r =>
          let x : O := (Ideal.Quotient.mk_surjective r).choose
          ⟨QuotientAddGroup.mk ⟨π.val ^ a * x.val, by
            change Valued.v (π.val ^ a * x.val) ≤ 1
            rw [map_mul, map_pow, hπ, ← WithZero.exp_nsmul, nsmul_eq_mul]
            exact (mul_le_mul' (WithZero.exp_le_exp.mpr (by omega)) x.property).trans_eq (mul_one _)⟩,
           by
            change QuotientAddGroup.mk _ = 0
            rw [QuotientAddGroup.eq_zero_iff]
            change Valued.v (π.val ^ a * x.val) ≤ WithZero.exp (-(a : ℤ))
            rw [map_mul, map_pow, hπ, ← WithZero.exp_nsmul, nsmul_eq_mul]
            exact (mul_le_mul' le_rfl x.property).trans_eq (by rw [mul_one]; congr 1; omega)⟩
        map_zero' := by
          apply Subtype.ext; change QuotientAddGroup.mk _ = 0
          rw [QuotientAddGroup.eq_zero_iff]
          change Valued.v (π.val ^ a * ((Ideal.Quotient.mk_surjective (0 : IsLocalRing.ResidueField O)).choose).val) ≤ _
          have hx0 : (Ideal.Quotient.mk_surjective (0 : IsLocalRing.ResidueField O)).choose ∈ IsLocalRing.maximalIdeal O :=
            Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.Quotient.mk_surjective (0 : IsLocalRing.ResidueField O)).choose_spec
          rw [map_mul, map_pow, hπ, ← WithZero.exp_nsmul, nsmul_eq_mul]
          exact (mul_le_mul' le_rfl ((hmax _).mp hx0)).trans_eq (by rw [← WithZero.exp_add]; congr 1; omega)
        map_add' := fun r₁ r₂ => by
          apply Subtype.ext; change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
          rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
          change Valued.v (-(π.val ^ a * ((Ideal.Quotient.mk_surjective (r₁ + r₂)).choose).val) +
            (π.val ^ a * ((Ideal.Quotient.mk_surjective r₁).choose).val +
             π.val ^ a * ((Ideal.Quotient.mk_surjective r₂).choose).val)) ≤ _
          set x12 := (Ideal.Quotient.mk_surjective (r₁ + r₂)).choose
          set x1 := (Ideal.Quotient.mk_surjective r₁).choose
          set x2 := (Ideal.Quotient.mk_surjective r₂).choose
          have hd : x1 + x2 - x12 ∈ IsLocalRing.maximalIdeal O := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add,
              (Ideal.Quotient.mk_surjective r₁).choose_spec,
              (Ideal.Quotient.mk_surjective r₂).choose_spec,
              (Ideal.Quotient.mk_surjective (r₁ + r₂)).choose_spec]
            exact sub_self _
          have heq : -(π.val ^ a * x12.val) + (π.val ^ a * x1.val + π.val ^ a * x2.val) =
              π.val ^ a * (x1 + x2 - x12).val := by
            change _ = π.val ^ a * (x1.val + x2.val - x12.val); ring
          rw [heq, map_mul, map_pow, hπ, ← WithZero.exp_nsmul, nsmul_eq_mul]
          exact (mul_le_mul' le_rfl ((hmax _).mp hd)).trans_eq (by rw [← WithZero.exp_add]; congr 1; omega) }
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · intro r₁ r₂ heq
        have h1 := congrArg Subtype.val heq
        change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ at h1
        rw [QuotientAddGroup.eq] at h1
        set x1 := (Ideal.Quotient.mk_surjective r₁).choose
        set x2 := (Ideal.Quotient.mk_surjective r₂).choose
        have hd : Valued.v (π.val ^ a * (x2.val - x1.val)) ≤ WithZero.exp (-((a + 1 : ℕ) : ℤ)) := by
          have : -(π.val ^ a * x1.val) + π.val ^ a * x2.val = π.val ^ a * (x2.val - x1.val) := by ring
          exact this ▸ h1
        rw [map_mul, map_pow, hπ, ← WithZero.exp_nsmul, nsmul_eq_mul] at hd
        have hx : Valued.v (x2 - x1).val ≤ WithZero.exp (-1 : ℤ) := by
          have hmul := mul_le_mul' (WithZero.exp_le_exp.mpr le_rfl : WithZero.exp (a : ℤ) ≤ WithZero.exp (a : ℤ)) hd
          rw [← mul_assoc, ← WithZero.exp_add, ← WithZero.exp_add] at hmul
          have hL : (a : ℤ) + (a : ℤ) * (-1) = 0 := by ring
          have hR : (a : ℤ) + -((a + 1 : ℕ) : ℤ) = -1 := by omega
          rw [hL, hR, WithZero.exp_zero, one_mul] at hmul; exact hmul
        have hm := (hmax (x2 - x1)).mpr hx
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub,
          (Ideal.Quotient.mk_surjective r₂).choose_spec,
          (Ideal.Quotient.mk_surjective r₁).choose_spec] at hm
        exact (sub_eq_zero.mp hm).symm
      · rintro ⟨q0, hq0⟩
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q0
        have hy : Valued.v y.val ≤ WithZero.exp (-(a : ℤ)) := (QuotientAddGroup.eq_zero_iff y).mp hq0
        let x : O := ⟨y.val * (π.val ^ a)⁻¹, by
          change Valued.v (y.val * (π.val ^ a)⁻¹) ≤ 1
          rw [map_mul, map_inv₀, map_pow, hπ, ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_neg]
          exact (mul_le_mul' hy le_rfl).trans_eq (by rw [← WithZero.exp_add]; simp)⟩
        refine ⟨Ideal.Quotient.mk _ x, Subtype.ext ?_⟩
        change QuotientAddGroup.mk _ = QuotientAddGroup.mk y
        rw [QuotientAddGroup.eq]
        set x' := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) x)).choose
        have hd : x - x' ∈ IsLocalRing.maximalIdeal O :=
          Ideal.Quotient.eq_zero_iff_mem.mp (by
            rw [map_sub, (Ideal.Quotient.mk_surjective _).choose_spec, sub_self])
        have heq : -(π.val ^ a * x'.val) + y.val = π.val ^ a * (x - x').val := by
          change _ = π.val ^ a * (y.val * (π.val ^ a)⁻¹ - x'.val)
          field_simp [pow_ne_zero a π.ne_zero]; ring
        change Valued.v (-(π.val ^ a * x'.val) + y.val) ≤ _
        rw [heq, map_mul, map_pow, hπ, ← WithZero.exp_nsmul, nsmul_eq_mul]
        exact (mul_le_mul' le_rfl ((hmax _).mp hd)).trans_eq (by rw [← WithZero.exp_add]; congr 1; omega)
    have hcard_ker : Nat.card φ.ker = q := by
      rw [← Nat.card_congr (Equiv.ofBijective ψ hψ_bij), hq]
    have hcard_mul : Nat.card (O ⧸ Ia1) = Nat.card (O ⧸ Ia) * Nat.card φ.ker := by
      have e := QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
      have hmul : φ.ker.index * Nat.card φ.ker = Nat.card (O ⧸ Ia1) := AddSubgroup.index_mul_card φ.ker
      rw [← hmul, AddSubgroup.index, Nat.card_congr e.toEquiv]
    change Nat.card (O ⧸ Ia1) = q ^ (a + 1)
    rw [hcard_mul, ih, hcard_ker, pow_succ]

/-- Lattice index formula: for any `T ∈ GL_d(K)` with `Valued.v (det T) = 1` and any `m : ℕ`
with `π^m O^d ⊆ T(O^d)`, the index `[T(O^d) : π^m O^d]` equals `q^(m * d)`. -/
theorem dvr_lattice_index {d : ℕ} {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    (π : Kˣ) (hπ : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (q : ℕ) (hq : Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) = q)
    (T : (Matrix (Fin d) (Fin d) K)ˣ) (hdet : Valued.v T.val.det = 1)
    (m : ℕ)
    (hsub : ∀ y : Fin d → K, (∀ i, Valued.v (y i) ≤ WithZero.exp (-(m : ℤ))) →
      ∃ x : Fin d → K, (∀ i, Valued.v (x i) ≤ 1) ∧ T.val.mulVec x = y) :
    let O := (Valued.v (R := K)).valuationSubring
    let L₁ : AddSubgroup (Fin d → K) :=
      { carrier := {y | ∃ x : Fin d → K, (∀ i, Valued.v (x i) ≤ 1) ∧ T.val.mulVec x = y}
        zero_mem' := ⟨0, fun _ => by simp, by simp⟩, add_mem' := fun {a b} ha hb => by
          obtain ⟨x₁, h₁, rfl⟩ := ha; obtain ⟨x₂, h₂, rfl⟩ := hb
          exact ⟨x₁ + x₂, fun i => (Valued.v.map_add _ _).trans (max_le (h₁ i) (h₂ i)), by simp [Matrix.mulVec_add]⟩
        neg_mem' := fun {a} ha => by
          obtain ⟨x, hx, rfl⟩ := ha
          exact ⟨-x, fun i => by simpa [Valued.v.map_neg] using hx i, by simp [Matrix.mulVec_neg]⟩ }
    let L₂ : AddSubgroup ↥L₁ :=
      { carrier := {y | ∀ i, Valued.v (y.val i) ≤ WithZero.exp (-(m : ℤ))}
        zero_mem' := fun _ => by simp, add_mem' := fun h₁ h₂ i => (Valued.v.map_add _ _).trans (max_le (h₁ i) (h₂ i))
        neg_mem' := fun h i => by simpa [Valued.v.map_neg] using h i }
    Nat.card (↥L₁ ⧸ L₂) = q ^ (m * d) := by
  intro O L₁ L₂
  have hT_det : T.val.det ≠ 0 := fun h0 => by rw [h0, map_zero] at hdet; exact zero_ne_one hdet
  obtain ⟨U, V, a, hU_int, hV_int, hfac⟩ := dvr_smith_diag π hπ d T.val hT_det
  have hsum_a : ∑ i : Fin d, a i = 0 := by
    have h1 : Valued.v (Matrix.diagonal (fun i => π.val ^ a i)).det = 1 := by
      have hm := congrArg (fun M : Matrix (Fin d) (Fin d) K => Valued.v M.det) hfac
      rw [hdet, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul,
        val_det_eq_one_of_isGLInt hU_int, val_det_eq_one_of_isGLInt hV_int,
        one_mul, mul_one] at hm
      exact hm.symm
    rw [Matrix.det_diagonal, map_prod] at h1
    have hpow : ∏ i : Fin d, Valued.v (π.val ^ a i) = WithZero.exp (-(∑ i : Fin d, a i)) := by
      have : ∀ i : Fin d, Valued.v (π.val ^ a i) = WithZero.exp (-a i) := fun i => by
        rw [map_zpow₀, hπ, ← WithZero.exp_zsmul, zsmul_eq_mul, mul_neg_one]
        rfl
      simp_rw [this]
      rw [← Finset.sum_neg_distrib]
      clear h1
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => exact WithZero.exp_zero.symm
      | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← WithZero.exp_add]
    rw [hpow, show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 from rfl] at h1
    have := WithZero.exp_injective h1; omega
  have hmulVec_O : ∀ (M : (Matrix (Fin d) (Fin d) K)ˣ), isGLInt O M →
      ∀ (x : Fin d → K) (c : ℤ),
        (∀ i, Valued.v (x i) ≤ WithZero.exp c) →
        ∀ i, Valued.v (M.val.mulVec x i) ≤ WithZero.exp c := fun M hM x c hx i => by
    simp only [Matrix.mulVec, dotProduct]
    have hsum : ∀ (S : Finset (Fin d)) (f : Fin d → K),
        (∀ k ∈ S, Valued.v (f k) ≤ WithZero.exp c) → Valued.v (∑ k ∈ S, f k) ≤ WithZero.exp c :=
      fun S f hf => by
        induction S using Finset.induction_on with
        | empty => simp
        | insert k S hk ih =>
          rw [Finset.sum_insert hk]
          exact (Valued.v.map_add _ _).trans (max_le (hf k (Finset.mem_insert_self k S))
            (ih fun l hl => hf l (Finset.mem_insert_of_mem hl)))
    exact hsum _ _ fun k _ => by
      rw [map_mul]
      exact (mul_le_mul' (hM i k).1 (hx k)).trans_eq (one_mul _)
  have ha_le : ∀ i : Fin d, a i ≤ m := fun i => by
    let y : Fin d → K := U.val.mulVec (Pi.single i (π.val ^ m))
    have hy : ∀ j, Valued.v (y j) ≤ WithZero.exp (-(m : ℤ)) :=
      hmulVec_O U hU_int _ (-(m : ℤ)) fun j => by
        by_cases h : j = i
        · subst h; simp [map_pow, hπ, ← WithZero.exp_nsmul]
        · simp [Pi.single_eq_of_ne h]
    obtain ⟨x, hx, hTx⟩ := hsub y hy
    let z := V.val.mulVec x
    have hz : ∀ j, Valued.v (z j) ≤ 1 := hmulVec_O V hV_int x 0 hx
    have heq : (Matrix.diagonal (fun k => π.val ^ a k)).mulVec z = Pi.single i (π.val ^ m) := by
      have h1 : U.val.mulVec ((Matrix.diagonal (fun k => π.val ^ a k)).mulVec z) = y := by
        rw [← hTx, hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      calc (Matrix.diagonal (fun k => π.val ^ a k)).mulVec z
          = (U.inv * U.val).mulVec ((Matrix.diagonal (fun k => π.val ^ a k)).mulVec z) := by
              rw [show U.inv * U.val = 1 from U.inv_val, Matrix.one_mulVec]
        _ = U.inv.mulVec (U.val.mulVec ((Matrix.diagonal (fun k => π.val ^ a k)).mulVec z)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = U.inv.mulVec y := by rw [h1]
        _ = U.inv.mulVec (U.val.mulVec (Pi.single i (π.val ^ m))) := rfl
        _ = (U.inv * U.val).mulVec (Pi.single i (π.val ^ m)) := Matrix.mulVec_mulVec _ _ _
        _ = Pi.single i (π.val ^ m) := by
              rw [show U.inv * U.val = 1 from U.inv_val, Matrix.one_mulVec]
    have hi := congrFun heq i
    simp [Matrix.mulVec_diagonal] at hi
    have hval := congrArg Valued.v hi
    rw [map_mul, map_zpow₀, map_pow, hπ, ← WithZero.exp_zsmul, ← WithZero.exp_nsmul,
      zsmul_eq_mul, nsmul_eq_mul, mul_neg_one, mul_neg_one] at hval
    have hle : WithZero.exp (-(m : ℤ)) ≤ WithZero.exp (-a i) := by
      rw [← hval]
      exact (mul_le_mul' le_rfl (hz i)).trans_eq (mul_one _)
    have := WithZero.exp_le_exp.mp hle; omega
  -- Construct group equivalence L₁ / L₂ ≃ ∏ i : Fin d, O / π^(m - a i) O
  let Ik : Fin d → AddSubgroup O := fun i =>
    { carrier := {x : O | Valued.v x.val ≤ WithZero.exp (-(((m : ℤ) - a i).toNat : ℤ))}
      zero_mem' := by simp, add_mem' := fun {x y} hx hy => by
        change Valued.v (x.val + y.val) ≤ _
        exact (Valued.v.map_add _ _).trans (max_le hx hy)
      neg_mem' := fun {x} hx => by simpa [Valued.v.map_neg] using hx }
  let Φ : ↥L₁ →+ (∀ i : Fin d, O ⧸ Ik i) :=
    { toFun := fun y i =>
        let z : Fin d → K := U.inv.mulVec y.val
        let zi : K := (π.val ^ a i)⁻¹ * z i
        have hzi : zi ∈ O := by
          obtain ⟨x, hx, hTx⟩ := y.property
          have hz_eq : z = (Matrix.diagonal (fun k => π.val ^ a k)).mulVec (V.val.mulVec x) := by
            simp only [z, ← hTx, hfac, ← Matrix.mulVec_mulVec]
            rw [Matrix.mulVec_mulVec, show U.inv * U.val = 1 from U.inv_val, Matrix.one_mulVec]
          have hzi_eq : zi = V.val.mulVec x i := by
            simp only [zi, hz_eq, Matrix.mulVec_diagonal, ← mul_assoc]
            rw [inv_mul_cancel₀ (zpow_ne_zero (a i) π.ne_zero), one_mul]
          rw [hzi_eq]
          exact hmulVec_O V hV_int x 0 hx i
        QuotientAddGroup.mk ⟨zi, hzi⟩
      map_zero' := by
        funext i
        change (QuotientAddGroup.mk _ : O ⧸ Ik i) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        change Valued.v ((π.val ^ a i)⁻¹ * U.inv.mulVec 0 i) ≤ _
        simp
      map_add' := fun y₁ y₂ => by
        funext i
        change (QuotientAddGroup.mk _ : O ⧸ Ik i) =
          (QuotientAddGroup.mk _ : O ⧸ Ik i) + (QuotientAddGroup.mk _ : O ⧸ Ik i)
        rw [← QuotientAddGroup.mk_add]; congr 1; apply Subtype.ext
        change (π.val ^ a i)⁻¹ * (U.inv.mulVec (y₁.val + y₂.val) i) =
          (π.val ^ a i)⁻¹ * (U.inv.mulVec y₁.val i) + (π.val ^ a i)⁻¹ * (U.inv.mulVec y₂.val i)
        rw [Matrix.mulVec_add, Pi.add_apply, mul_add] }
  have hΦ_surj : Function.Surjective Φ := fun f => by
    choose r hr using fun i : Fin d => QuotientAddGroup.mk_surjective (f i)
    let z : Fin d → K := fun i => π.val ^ a i * (r i).val
    let y : Fin d → K := U.val.mulVec z
    have hyL1 : y ∈ L₁ := by
      let x : Fin d → K := V.inv.mulVec (fun i => (r i).val)
      have hx : ∀ i, Valued.v (x i) ≤ 1 := hmulVec_O V⁻¹ (isGLInt_inv O hV_int) _ 0 fun i => (r i).property
      refine ⟨x, hx, ?_⟩
      simp only [y, z, x, hfac, ← Matrix.mulVec_mulVec]
      congr 1
      calc (Matrix.diagonal fun i => π.val ^ a i).mulVec (V.val.mulVec (V.inv.mulVec fun i => (r i).val))
          = (Matrix.diagonal fun i => π.val ^ a i).mulVec ((V.val * V.inv).mulVec (fun i => (r i).val)) :=
              congrArg _ (Matrix.mulVec_mulVec _ _ _)
        _ = (Matrix.diagonal fun i => π.val ^ a i).mulVec (fun i => (r i).val) := by
              rw [show V.val * V.inv = 1 from V.val_inv, Matrix.one_mulVec]
        _ = fun i => π.val ^ a i * (r i).val := by ext i; simp [Matrix.mulVec_diagonal]
    refine ⟨⟨y, hyL1⟩, funext fun i => ?_⟩
    change QuotientAddGroup.mk _ = f i
    rw [← hr i]; congr 1; apply Subtype.ext
    change (π.val ^ a i)⁻¹ * (U.inv.mulVec (U.val.mulVec z) i) = (r i).val
    rw [Matrix.mulVec_mulVec, show U.inv * U.val = 1 from U.inv_val, Matrix.one_mulVec]
    simp [z, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero (a i) π.ne_zero)]
  have hΦ_ker : Φ.ker = L₂ := by
    ext y; constructor
    · intro hy i
      have hi : ∀ j : Fin d, Valued.v ((U.inv.mulVec y.val) j) ≤ WithZero.exp (-(m : ℤ)) := fun j => by
        have h0 := (QuotientAddGroup.eq_zero_iff _).mp (congrFun hy j)
        change Valued.v ((π.val ^ a j)⁻¹ * U.inv.mulVec y.val j) ≤
          WithZero.exp (-(((m : ℤ) - a j).toNat : ℤ)) at h0
        have hpow_j : Valued.v ((π.val ^ a j)⁻¹) = WithZero.exp (a j) := by
          rw [map_inv₀, map_zpow₀, hπ, ← WithZero.exp_zsmul, zsmul_eq_mul, mul_neg_one,
            ← WithZero.exp_neg, neg_neg]
          simp
        rw [map_mul, hpow_j] at h0
        have hmul := mul_le_mul' (WithZero.exp_le_exp.mpr le_rfl :
          WithZero.exp (-a j) ≤ WithZero.exp (-a j)) h0
        rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
          ← WithZero.exp_add] at hmul
        refine hmul.trans_eq (congrArg WithZero.exp ?_)
        have := ha_le j; omega
      have : y.val = U.val.mulVec (U.inv.mulVec y.val) := by
        rw [Matrix.mulVec_mulVec, U.val_inv, Matrix.one_mulVec]
      rw [this]; exact hmulVec_O U hU_int _ (-(m : ℤ)) hi i
    · intro hy; funext i
      change QuotientAddGroup.mk _ = 0
      rw [QuotientAddGroup.eq_zero_iff]
      change Valued.v ((π.val ^ a i)⁻¹ * U.inv.mulVec y.val i) ≤
        WithZero.exp (-(((m : ℤ) - a i).toNat : ℤ))
      have hUi := hmulVec_O U⁻¹ (isGLInt_inv O hU_int) y.val (-(m : ℤ)) hy i
      rw [map_mul, map_inv₀, map_zpow₀, hπ, ← WithZero.exp_zsmul, zsmul_eq_mul, mul_neg_one,
        ← WithZero.exp_neg, neg_neg]
      exact (mul_le_mul' le_rfl hUi).trans_eq (by
        rw [← WithZero.exp_add]; congr 1
        have hle := ha_le i
        change (a i : ℤ) + -(m : ℤ) = -(((m : ℤ) - a i).toNat : ℤ)
        rw [Int.toNat_of_nonneg (by omega)]; ring)
  have heq_card : Nat.card (↥L₁ ⧸ L₂) = Nat.card (∀ i : Fin d, O ⧸ Ik i) := by
    rw [← hΦ_ker]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hΦ_surj).toEquiv
  rw [heq_card, Nat.card_pi]
  have hterm : ∀ i : Fin d, Nat.card (O ⧸ Ik i) = q ^ ((m : ℤ) - a i).toNat :=
    fun i => card_quot_pow π hπ q hq ((m : ℤ) - a i).toNat
  simp_rw [hterm, Finset.prod_pow_eq_pow_sum]
  congr 1
  have hsum_nat : (∑ i : Fin d, ((m : ℤ) - a i).toNat : ℤ) = (m * d : ℤ) := by
    calc (∑ i : Fin d, ((m : ℤ) - a i).toNat : ℤ)
        = ∑ i : Fin d, ((m : ℤ) - a i) :=
          Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (by have := ha_le i; omega)
      _ = (∑ _i : Fin d, (m : ℤ)) - ∑ i : Fin d, a i := Finset.sum_sub_distrib (fun _ : Fin d => (m : ℤ)) a
      _ = (d : ℤ) * (m : ℤ) - 0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_a]
      _ = (m * d : ℤ) := by ring
  exact_mod_cast hsum_nat

end
end V4LRU.DvrIndex
