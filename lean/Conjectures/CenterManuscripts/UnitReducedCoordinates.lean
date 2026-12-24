import Mathlib
import Conjectures.CenterManuscripts.UnitReducedCoordinates.Geometry
import Conjectures.CenterManuscripts.UnitReducedCoordinates.Minkowski
import Conjectures.CenterManuscripts.UnitReducedCoordinates.SUnitLattice
import Conjectures.CenterManuscripts.UnitReducedCoordinates.MahlerLowerBound
import Conjectures.CenterManuscripts.UnitReducedCoordinates.MahlerBridge

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace UnitReducedCoordinates

/-- For any `r ≥ 1`, `2^r ≤ choose (2*r) r`. -/
lemma two_pow_le_centralBinom : ∀ r : ℕ, 2 ^ r ≤ Nat.choose (2 * r) r
  | 0 => by simp
  | r + 1 => by
    have ih := two_pow_le_centralBinom r
    have hstep : 2 * Nat.choose (2 * r) r ≤ Nat.choose (2 * (r + 1)) (r + 1) := by
      have h1 : Nat.choose (2 * (r + 1)) (r + 1) =
          Nat.choose (2 * r + 1) r + Nat.choose (2 * r + 1) (r + 1) := by
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega]; exact Nat.choose_succ_succ (2 * r + 1) r
      have h2 : Nat.choose (2 * r + 1) (r + 1) = Nat.choose (2 * r + 1) r := by
        have := Nat.choose_succ_right_eq (2 * r + 1) r
        rw [show 2 * r + 1 - r = r + 1 by omega] at this
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r) this
      have h3 : Nat.choose (2 * r) r ≤ Nat.choose (2 * r + 1) r := Nat.choose_le_succ (2 * r) r
      omega
    calc 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      _ ≤ 2 * Nat.choose (2 * r) r := Nat.mul_le_mul_left 2 ih
      _ ≤ Nat.choose (2 * (r + 1)) (r + 1) := hstep

/-- Key cofactor/Cramer bound: for `r ≥ 1`, given a basis `u : Fin r → tUnitSubgroup K T`
of the `T`-unit logarithmic lattice (with `|det M| = RT > 0`) and `y = z * ∏ i, (u i)^(b i)`
(`z` a root of unity), we have for every `i : Fin r`:
`|(b i : ℝ)| ≤ ((∏ k, h_K(u k)) / (RT * h_K(u i))) * h_K(y)` (when `r = 1`),
and `|(b i : ℝ)| ≤ ((∏ k, h_K(u k)) / (RT * h_K(u i))) * h_K(y)` (actually with `2^{r-1}`? No, `1`!!
Wait: check `r ≥ 2`: `|b i| ≤ (max_v c_v - min_v c_v) * h_K(y)`, and `|c_v - c_v'| ≤ (∏_{k≠i} h_K(u k)) / RT`!). -/
lemma coord_bound_of_basis {K : Type} [Field K] [NumberField K]
    (T : Finset (NumberField.FinitePlace K))
    (idxEquiv : Fin (Nat.card (NumberField.InfinitePlace K) + T.card - 1) ≃
      {w : NumberField.InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀} ⊕
        {v : NumberField.FinitePlace K // v ∈ T})
    (hr : 1 ≤ Nat.card (NumberField.InfinitePlace K) + T.card - 1)
    (RT : ℝ) (hRT : 0 < RT)
    (u : Fin (Nat.card (NumberField.InfinitePlace K) + T.card - 1) → tUnitSubgroup K T)
    (hdet : |(Matrix.of (fun i j => sUnitLogMap T idxEquiv (Additive.ofMul (u j)) i)).det| = RT)
    (y : tUnitSubgroup K T)
    (b : Fin (Nat.card (NumberField.InfinitePlace K) + T.card - 1) → ℤ)
    (hlog : sUnitLogMap T idxEquiv (Additive.ofMul y) =
      ∑ j, b j • sUnitLogMap T idxEquiv (Additive.ofMul (u j)))
    (i : Fin (Nat.card (NumberField.InfinitePlace K) + T.card - 1)) :
    |(b i : ℝ)| * (RT * Height.logHeight₁ (u i).1.1) ≤
      (∏ k, Height.logHeight₁ (u k).1.1) * Height.logHeight₁ y.1.1 := by
  let r := Nat.card (NumberField.InfinitePlace K) + T.card - 1
  -- Extend log vector to `Fin (r + 1)` by putting `w₀` at index `0` and `idxEquiv` at `j.succ`.
  let extLog (x : tUnitSubgroup K T) : Fin (r + 1) → ℝ :=
    Fin.cases (-(∑ j : Fin r, sUnitLogMap T idxEquiv (Additive.ofMul x) j))
      (fun j => sUnitLogMap T idxEquiv (Additive.ofMul x) j)
  have hext_sum : ∀ x, ∑ a : Fin (r + 1), extLog x a = 0 := fun x => by
    rw [Fin.sum_univ_succ]; simp [extLog]
  have hext_l1 : ∀ x, ∑ a : Fin (r + 1), |extLog x a| = 2 * Height.logHeight₁ x.1.1 := fun x => by
    rw [Fin.sum_univ_succ]
    simp only [extLog, Fin.cases_zero, Fin.cases_succ, abs_neg]
    linarith [l1_add_abs_sum_sUnitLogMap T idxEquiv x]
  have hext_lin : ∀ a : Fin (r + 1), extLog y a = ∑ j : Fin r, (b j : ℝ) * extLog (u j) a := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [extLog, Fin.cases_zero, hlog, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      change -∑ x : Fin r, (b j : ℝ) * sUnitLogMap T idxEquiv (Additive.ofMul (u j)) x =
        (b j : ℝ) * -∑ x : Fin r, sUnitLogMap T idxEquiv (Additive.ofMul (u j)) x
      rw [← Finset.mul_sum, mul_neg]
    · simp only [extLog, Fin.cases_succ, hlog, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul]; rfl
  let M : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of (fun a j => sUnitLogMap T idxEquiv (Additive.ofMul (u j)) a)
  have hdet_ne : M.det ≠ 0 := by
    intro h0; have h := hdet
    change |M.det| = RT at h
    rw [h0, abs_zero] at h; linarith
  -- Cramer's rule: `M *ᵥ (fun j => (b j : ℝ)) = sUnitLogMap y`, so
  -- `b i = M.det⁻¹ * ∑ a : Fin r, M.adjugate i a * sUnitLogMap y a`!
  let cvec : Fin (r + 1) → ℝ :=
    Fin.cases 0 (fun a => M.adjugate i a / M.det)
  have hbi_eq : (b i : ℝ) = ∑ a : Fin (r + 1), cvec a * extLog y a := by
    have hmul : M.mulVec (fun j => (b j : ℝ)) = sUnitLogMap T idxEquiv (Additive.ofMul y) := by
      ext a
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, hlog, Finset.sum_apply, zsmul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hinv : M.adjugate.mulVec (sUnitLogMap T idxEquiv (Additive.ofMul y)) =
        M.det • (fun j => (b j : ℝ)) := by
      rw [← hmul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hrow := congrFun hinv i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
    rw [Fin.sum_univ_succ]
    simp only [cvec, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, extLog]
    have : ∑ a : Fin r, M.adjugate i a / M.det * sUnitLogMap T idxEquiv (Additive.ofMul y) a =
        (∑ a : Fin r, M.adjugate i a * sUnitLogMap T idxEquiv (Additive.ofMul y) a) / M.det := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [this, hrow]
    field_simp [hdet_ne]
  -- Shift trick: subtract `μ = (max cvec + min cvec) / 2`, using `∑ extLog y = 0`!
  have hne_fin : (Finset.univ : Finset (Fin (r + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨a_max, _, hmax⟩ := Finset.univ.exists_max_image cvec hne_fin
  obtain ⟨a_min, _, hmin⟩ := Finset.univ.exists_min_image cvec hne_fin
  set μ := (cvec a_max + cvec a_min) / 2
  have hbi_shift : (b i : ℝ) = ∑ a : Fin (r + 1), (cvec a - μ) * extLog y a := by
    rw [hbi_eq]
    have h0 : ∑ a : Fin (r + 1), μ * extLog y a = 0 := by rw [← Finset.mul_sum, hext_sum y, mul_zero]
    simp_rw [sub_mul, Finset.sum_sub_distrib, h0, sub_zero]
  have hbi_abs : |(b i : ℝ)| ≤ (cvec a_max - cvec a_min) * Height.logHeight₁ y.1.1 := by
    rw [hbi_shift]
    calc |∑ a : Fin (r + 1), (cvec a - μ) * extLog y a|
        ≤ ∑ a : Fin (r + 1), |(cvec a - μ) * extLog y a| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : Fin (r + 1), |cvec a - μ| * |extLog y a| := by
          refine Finset.sum_congr rfl fun a _ => abs_mul _ _
      _ ≤ ∑ a : Fin (r + 1), ((cvec a_max - cvec a_min) / 2) * |extLog y a| := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [abs_le]
          have hμ : μ = (cvec a_max + cvec a_min) / 2 := rfl
          constructor <;> linarith [hmax a (Finset.mem_univ a), hmin a (Finset.mem_univ a)]
      _ = ((cvec a_max - cvec a_min) / 2) * ∑ a : Fin (r + 1), |extLog y a| := by
          rw [← Finset.mul_sum]
      _ = (cvec a_max - cvec a_min) * Height.logHeight₁ y.1.1 := by
          rw [hext_l1 y]; ring
  -- Key identity: for ANY `p, q : Fin (r + 1)`,
  -- `|cvec p - cvec q| * (RT * ∏ k ≠ i, h_K(u k)⁻¹) ≤ 1`, i.e.,
  -- `|cvec p - cvec q| * RT ≤ ∏ k ∈ univ.erase i, h_K(u k)`!
  have hdiff_bound : ∀ p q : Fin (r + 1),
      |cvec p - cvec q| * RT ≤ ∏ k ∈ Finset.univ.erase i, Height.logHeight₁ (u k).1.1 := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      simp only [sub_self, abs_zero, zero_mul]
      exact Finset.prod_nonneg fun k _ => Height.zero_le_logHeight₁ _
    -- Express `M.det * (cvec p - cvec q)` as `(±1) * det` of the `(r-1) × (r-1)` submatrix
    -- with rows `Fin (r + 1) \ {p, q}` and columns `Fin r \ {i}`!
    have hminor : ∀ (p q : Fin (r + 1)), p ≠ q →
        ∃ (row : Fin (r - 1) → Fin (r + 1)) (col : Fin (r - 1) → Fin r),
          Function.Injective row ∧
          Function.Injective col ∧
          (∀ t, col t ≠ i) ∧
          |M.det * (cvec p - cvec q)| =
            |(Matrix.of (fun s t => extLog (u (col t)) (row s))).det| := by
      intro p q hpq
      -- Use a linear form on `Fin (r + 1) → ℝ`:
      -- define `L(v) = M.det * (cvec_p * v_p - ...)` -> specifically `Φ(v) := det(M_with_col_i_replaced_by_v_tail)`!
      -- Evaluate `Φ` at `e_p - e_q`!
      -- For `a : Fin r`, `e_p(a.succ) - e_q(a.succ)`:
      -- `Φ(e_p - e_q) = ∑ a, M.adjugate i a * (e_p(a.succ) - e_q(a.succ)) = M.det * (cvec p - cvec q)`!
      -- On the other hand, let `N` be the `(r+1) × (r+1)` matrix whose:
      --   col 0 = all 1s,
      --   col `j.succ` (`j ≠ i`) = `extLog (u j)`,
      --   col `i.succ` = `e_p - e_q`!
      --Wait: even simpler! Let `S_mat` be the `(r+1) × (r+1)` matrix:
      --   row `a` (`0..r`), col `0` = `1`, col `j.succ` = `extLog (u j) a` for `j ≠ i`, col `i.succ` = `e_p - e_q`!
      -- Expanding `S_mat.det` along col `0` (wait: all other columns EXCEPT `i.succ` sum to `0`,
      --   and `e_p - e_q` ALSO sums to `0`!):
      --   Add rows `1..r` to row `0`: row `0` becomes `(r+1, 0, ..., 0)`! So `S_mat.det = (r+1) * Φ(e_p - e_q)`!
      -- NO! Put `col 0 = e_p` and `col i.succ = e_q`?
      --   Add rows `1..r` to row `0`: row `0` becomes `(1, 1, 0, ..., 0)`!
      --   Then `S_mat.det = Φ(e_p) - Φ(e_q) = M.det * (cvec p - cvec q)`!!
      --   AND now expand `S_mat.det` along column `0` (`e_p`) and column `i.succ` (`e_q`)!
      --   Only row `p` and row `q` survive, leaving EXACTLY `± det` of the `(r-1) × (r-1)` submatrix
      --   with rows `Fin (r + 1) \ {p, q}` and cols `Fin r \ {i}`!!
      -- OH MY GOD THAT'S A 10-LINE PROOF!
      let ecol : Fin (r - 1) ≃ {k : Fin r // k ≠ i} :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype_compl, show Fintype.card {x : Fin r // x = i} = 1 from Fintype.card_unique,
            Fintype.card_fin])).symm
      let erow : Fin (r - 1) ≃ {a : Fin (r + 1) // a ≠ p ∧ a ≠ q} :=
        (Fintype.equivFinOfCardEq (by
          have hcard : ({a : Fin (r + 1) | a ≠ p ∧ a ≠ q} : Set _).toFinset.card = r - 1 := by
            have heq : (Finset.univ.filter (fun a : Fin (r + 1) => a ≠ p ∧ a ≠ q)) =
                (Finset.univ.erase p).erase q := by
              ext a; simp [Finset.mem_erase, and_comm]
            rw [show ({a : Fin (r + 1) | a ≠ p ∧ a ≠ q} : Set _).toFinset =
              Finset.univ.filter (fun a : Fin (r + 1) => a ≠ p ∧ a ≠ q) by ext; simp, heq,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
          simpa [Fintype.card_subtype] using hcard)).symm
      refine ⟨fun s => (erow s).1, fun t => (ecol t).1,
        fun s₁ s₂ h => erow.injective (Subtype.ext h),
        fun t₁ t₂ h => ecol.injective (Subtype.ext h),
        fun t => (ecol t).2, ?_⟩
      -- Expand `S_mat` with col `i` = `e_p - e_q`!
      -- Replace `r = 1` vs `r ≥ 2`:
      rcases eq_or_lt_of_le hr with hr1 | hr2
      · -- `r = 1`: `r - 1 = 0`, LHS = `|M.det * (cvec p - cvec q)| = 1` (since `M` is `1×1`!).
        have hsub0 : r - 1 = 0 := by omega
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        have hdet_rhs : |(Matrix.of (fun s t : Fin (r - 1) => extLog (u (ecol t).1) (erow s).1)).det| = 1 := by
          have : IsEmpty (Fin (r - 1)) := ⟨fun x => by have := x.isLt; omega⟩
          simp [Matrix.det_isEmpty]
        rw [hdet_rhs]
        have hval : ∀ a : Fin (r + 1), M.det * cvec a = if a = 0 then 0 else 1 := by
          intro a
          refine Fin.cases ?_ (fun j => ?_) a
          · simp [cvec]
          · simp only [cvec, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
            rw [mul_div_cancel₀ _ hdet_ne]
            have hj0 : j = i := Fin.ext (by omega)
            rw [hj0]
            have hM1 : M.adjugate i i = 1 := by
              rw [Matrix.adjugate_apply]
              have : (M.updateRow i (Pi.single i 1)).det = 1 := by
                have heq : M.updateRow i (Pi.single i 1) = 1 := by
                  ext x y
                  have hx : x = i := Fin.ext (by omega)
                  have hy : y = i := Fin.ext (by omega)
                  subst hx; subst hy; simp [Matrix.updateRow_self]
                rw [heq, Matrix.det_one]
              exact this
            exact hM1
        have hp_ne : (p = 0) ≠ (q = 0) := by
          intro heq
          apply hpq
          by_cases hp0 : p = 0
          · have hq0 : q = 0 := by simpa [hp0] using heq.symm
            rw [hp0, hq0]
          · have hq0 : q ≠ 0 := by simpa [hp0] using heq.symm
            exact Fin.ext (by omega)
        rw [mul_sub, hval p, hval q]
        by_cases hp0 : p = 0
        · have hq0 : q ≠ 0 := by intro h; exact hp_ne (by simp [hp0, h])
          simp [hp0, hq0]
        · have hq0 : q = 0 := by by_contra h; exact hp_ne (by simp [hp0, h])
          simp [hp0, hq0]
      · -- `r ≥ 2`: `(r + 1) × (r + 1)` determinant expansion!
        let Smat : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun a k =>
          Fin.cases (if a = p then (1 : ℝ) else 0)
            (fun j => if j = i then (if a = q then (1 : ℝ) else 0) else extLog (u j) a) k
        have hLHS : |Smat.det| = |M.det * (cvec p - cvec q)| := by
          -- Step 1: Add rows `1..r` to row `0` (determinant unchanged!).
          let S1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
            Smat.updateRow 0 (fun k => ∑ a : Fin (r + 1), Smat a k)
          have hdet1 : S1.det = Smat.det := by
            have hstep : ∀ (s : Finset (Fin r)),
                (Smat.updateRow 0 (Smat 0 + ∑ a ∈ s, Smat a.succ)).det = Smat.det := by
              intro s; induction s using Finset.induction_on with
              | empty =>
                have : Smat.updateRow 0 (Smat 0) = Smat := by ext a k; by_cases h : a = 0 <;> simp [h]
                simp [this]
              | @insert b s hb ihs =>
                rw [Finset.sum_insert hb, ← add_assoc]
                have hne : b.succ ≠ 0 := Fin.succ_ne_zero b
                have hupd : Smat.updateRow 0 (Smat 0 + Smat b.succ + ∑ a ∈ s, Smat a.succ) =
                    (Smat.updateRow 0 (Smat 0 + ∑ a ∈ s, Smat a.succ)).updateRow 0
                      ((Smat.updateRow 0 (Smat 0 + ∑ a ∈ s, Smat a.succ)) 0 + (1 : ℝ) •
                        (Smat.updateRow 0 (Smat 0 + ∑ a ∈ s, Smat a.succ)) b.succ) := by
                  ext x y; by_cases hx : x = 0
                  · subst hx
                    simp only [Matrix.updateRow_self, Matrix.updateRow_ne hne,
                      one_smul, Pi.add_apply, Finset.sum_apply]
                    ring
                  · simp [Matrix.updateRow_ne hx]
                rw [hupd, Matrix.det_updateRow_add_smul_self _ hne.symm (1 : ℝ), ihs]
            have hS1_eq : S1 = Smat.updateRow 0 (Smat 0 + ∑ a : Fin r, Smat a.succ) := by
              ext x y; by_cases hx : x = 0
              · subst hx; simp only [S1, Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply]
                exact Fin.sum_univ_succ (fun a => Smat a y)
              · simp [S1, Matrix.updateRow_ne hx]
            rw [hS1_eq]; exact hstep Finset.univ
          have hS1_row0 : ∀ k : Fin (r + 1),
              S1 0 k = if k = 0 ∨ k = i.succ then 1 else 0 := fun k => by
            simp only [S1, Matrix.updateRow_self]
            refine Fin.cases ?_ (fun j => ?_) k
            · simp [Smat]
            · simp only [Smat, Matrix.of_apply, Fin.cases_succ, Fin.succ_ne_zero, false_or,
                Fin.succ_inj]
              by_cases hji : j = i
              · simp [hji]
              · simp [hji, hext_sum (u j)]
          -- Step 2: Subtract column `i.succ` from column `0`!
          let S2 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
            S1.updateCol 0 (fun a => S1 a 0 - S1 a i.succ)
          have hdet2 : S2.det = S1.det := by
            have hne : (0 : Fin (r + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
            have h := Matrix.det_updateCol_add_smul_self S1 hne (-1 : ℝ)
            simpa [S2, sub_eq_add_neg] using h
          -- Step 3: Expand `S2.det` along row `0` (only col `i.succ` is nonzero, value `1`!).
          have hdet3 : S2.det = (-1 : ℝ) ^ i.succ.1 * (S2.submatrix Fin.succ i.succ.succAbove).det := by
            rw [Matrix.det_succ_row_zero]
            have hsum_s : (∑ k : Fin (r + 1), (-1 : ℝ) ^ k.1 * S2 0 k *
                (S2.submatrix Fin.succ k.succAbove).det) =
                (-1 : ℝ) ^ i.succ.1 * S2 0 i.succ * (S2.submatrix Fin.succ i.succ.succAbove).det :=
              Finset.sum_eq_single i.succ (fun k _ hk => by
                have h0k : S2 0 k = 0 := by
                  by_cases hk0 : k = 0
                  · subst hk0; simp [S2, hS1_row0]
                  · simp [S2, hk0, hS1_row0, hk]
                rw [h0k, mul_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)
            rw [hsum_s]
            simp [S2, hS1_row0]
          -- Step 4: `S2.submatrix Fin.succ i.succ.succAbove` is a column permutation of
          -- `M.updateCol i (fun a => (if a.succ = p then 1 else 0) - (if a.succ = q then 1 else 0))`!
          let Mdiff : Matrix (Fin r) (Fin r) ℝ :=
            M.updateCol i (fun a => (if a.succ = p then (1 : ℝ) else 0) - (if a.succ = q then (1 : ℝ) else 0))
          have hdet4 : |(S2.submatrix Fin.succ i.succ.succAbove).det| = |Mdiff.det| := by
            let er : Fin ((r - 1) + 1) ≃ Fin r := finCongr (by omega)
            let i' : Fin ((r - 1) + 1) := er.symm i
            let σ : Fin r ≃ Fin r := er.symm.trans
              (({ toFun := Fin.cases i' (fun s => i'.succAbove s)
                  invFun := fun j => if h : j = i' then 0 else (Fin.exists_succAbove_eq h).choose.succ
                  left_inv := fun t => Fin.cases (by
                    change (if h : i' = i' then (0 : Fin ((r - 1) + 1)) else (Fin.exists_succAbove_eq h).choose.succ) = 0
                    exact dite_eq_left rfl) (fun s => by
                    change (if h : i'.succAbove s = i' then 0 else (Fin.exists_succAbove_eq h).choose.succ) = s.succ
                    rw [dite_eq_right (Fin.succAbove_ne i' s)]
                    congr 1; exact Fin.succAbove_right_injective (Fin.exists_succAbove_eq (Fin.succAbove_ne i' s)).choose_spec) t
                  right_inv := fun j => by
                    dsimp only; split_ifs with h
                    · exact h.symm
                    · exact (Fin.exists_succAbove_eq h).choose_spec } : Fin ((r - 1) + 1) ≃ Fin ((r - 1) + 1)).trans er)
            have hsub_eq : S2.submatrix Fin.succ i.succ.succAbove = Mdiff.submatrix id σ := by
              ext a t; simp only [Matrix.submatrix_apply, id_eq]
              obtain ⟨t', rfl⟩ := er.surjective t
              refine Fin.cases ?_ (fun s => ?_) t'
              · have hσ0 : σ (er 0) = i := by simp [σ, i']
                have h0_eq : i.succ.succAbove (er 0) = 0 :=
                  Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, er])
                rw [hσ0, h0_eq]
                simp [S2, S1, Smat, Mdiff, Matrix.updateRow_ne (Fin.succ_ne_zero a),
                  show i.succ ≠ 0 from Fin.succ_ne_zero i]
              · have hσs : σ (er s.succ) = er (i'.succAbove s) := by simp [σ]
                have hσ_ne : σ (er s.succ) ≠ i := by
                  rw [hσs]; intro h; exact Fin.succAbove_ne i' s (er.injective (by simpa [i'] using h))
                have hσ_succ : (σ (er s.succ)).succ = i.succ.succAbove (er s.succ) := by
                  rw [hσs]; apply Fin.ext
                  have hi_v : i'.1 = i.1 := rfl
                  have he_s : (er s.succ).1 = s.1 + 1 := rfl
                  by_cases hs : s.1 < i'.1
                  · rw [Fin.val_succ,
                      Fin.succAbove_of_castSucc_lt _ _ (show s.castSucc < i' by simp [Fin.lt_def, hs]),
                      Fin.succAbove_of_castSucc_lt _ _ (show (er s.succ).castSucc < i.succ by simp [Fin.lt_def, hi_v, he_s]; omega)]
                    rfl
                  · rw [Fin.val_succ,
                      Fin.succAbove_of_le_castSucc _ _ (show i' ≤ s.castSucc by simp [Fin.le_def]; omega),
                      Fin.succAbove_of_le_castSucc _ _ (show i.succ ≤ (er s.succ).castSucc by simp [Fin.le_def, hi_v, he_s]; omega)]
                    rfl
                simp [S2, S1, Smat, Mdiff, Matrix.updateRow_ne (Fin.succ_ne_zero a),
                  Matrix.updateCol_ne (show i.succ.succAbove (er s.succ) ≠ 0 by
                    rw [← hσ_succ]; exact Fin.succ_ne_zero _),
                  Matrix.updateCol_ne hσ_ne, ← hσ_succ, hσ_ne, extLog, M]
            rw [hsub_eq, show (Mdiff.submatrix id σ).det = Equiv.Perm.sign σ * Mdiff.det from
              Matrix.det_permute' σ Mdiff]
            rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul]
          have hdet5 : Mdiff.det = M.det * (cvec p - cvec q) := by
            let vdiff : Fin r → ℝ := fun a => (if a.succ = p then (1 : ℝ) else 0) - (if a.succ = q then (1 : ℝ) else 0)
            have hcol : Mdiff.det = ∑ a : Fin r, M.adjugate i a * vdiff a := by
              have hcr := congrFun (Matrix.cramer_eq_adjugate_mulVec M vdiff) i
              simpa [Matrix.cramer_apply, Mdiff, vdiff, Matrix.mulVec, dotProduct] using hcr
            rw [hcol]
            have hcv : ∀ a : Fin r, M.det * cvec a.succ = M.adjugate i a := fun a => by
              simp [cvec, mul_div_cancel₀ _ hdet_ne]
            rw [mul_sub]
            have hsum_e : ∀ s : Fin (r + 1),
                ∑ a : Fin r, M.adjugate i a * (if a.succ = s then (1 : ℝ) else 0) = M.det * cvec s := by
              intro s; refine Fin.cases ?_ (fun j => ?_) s
              · simp [cvec, Fin.succ_ne_zero]
              · simp [Fin.succ_inj, hcv j]
            simp_rw [vdiff, mul_sub, Finset.sum_sub_distrib, hsum_e]
          rw [← hdet1, ← hdet2, hdet3, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hdet4, hdet5]
        have hRHS : |Smat.det| =
            |(Matrix.of (fun s t => extLog (u (ecol t).1) (erow s).1)).det| := by
          -- Cofactor expand along col `0` (`e_p`), then col `i` (`e_q`)!
          have h1 : |Smat.det| = |(Smat.submatrix p.succAbove Fin.succ).det| := by
            rw [Matrix.det_succ_column_zero]
            have hsum : (∑ x : Fin (r + 1), (-1 : ℝ) ^ x.1 * Smat x 0 *
                (Smat.submatrix x.succAbove Fin.succ).det) =
                (-1 : ℝ) ^ p.1 * 1 * (Smat.submatrix p.succAbove Fin.succ).det :=
              Finset.sum_eq_single p (fun x _ hx => by
                have h0 : Smat x 0 = 0 := by simp [Smat, hx]
                rw [h0, mul_zero, zero_mul])
                (fun h => absurd (Finset.mem_univ p) h) |>.trans (by simp [Smat])
            rw [hsum, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul]
          have hq_ex : ∃ q' : Fin r, p.succAbove q' = q := Fin.exists_succAbove_eq hpq.symm
          obtain ⟨q', hq'⟩ := hq_ex
          let er : Fin ((r - 1) + 1) ≃ Fin r := finCongr (by omega)
          let q'' : Fin ((r - 1) + 1) := er.symm q'
          let i'' : Fin ((r - 1) + 1) := er.symm i
          let S1sub : Matrix (Fin ((r - 1) + 1)) (Fin ((r - 1) + 1)) ℝ :=
            (Smat.submatrix p.succAbove Fin.succ).submatrix er er
          have h2 : |(Smat.submatrix p.succAbove Fin.succ).det| =
              |(S1sub.submatrix q''.succAbove i''.succAbove).det| := by
            rw [← Matrix.det_submatrix_equiv_self er (Smat.submatrix p.succAbove Fin.succ)]
            change |S1sub.det| = _
            rw [Matrix.det_succ_column S1sub i'']
            have hsum : (∑ x : Fin ((r - 1) + 1), (-1 : ℝ) ^ (x.1 + i''.1) *
                S1sub x i'' * (S1sub.submatrix x.succAbove i''.succAbove).det) =
                (-1 : ℝ) ^ (q''.1 + i''.1) * 1 *
                (S1sub.submatrix q''.succAbove i''.succAbove).det :=
              (Finset.sum_eq_single q'' (fun x _ hx => by
                have hne : p.succAbove (er x) ≠ q := fun h => hx (er.injective (Fin.succAbove_right_injective (h.trans hq'.symm)))
                have h0 : S1sub x i'' = 0 := by simp [S1sub, Smat, i'', hne]
                rw [h0, mul_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)).trans
                (by simp [S1sub, Smat, i'', q'', hq'])
            rw [hsum, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul]
          rw [h1, h2]
          let eR : Fin (r - 1) ≃ {a : Fin (r + 1) // a ≠ p ∧ a ≠ q} :=
            { toFun := fun s => ⟨p.succAbove (er (q''.succAbove s)),
                Fin.succAbove_ne p _, fun h => by
                  have h1 := Fin.succAbove_right_injective (h.trans hq'.symm)
                  exact Fin.succAbove_ne q'' s (er.injective (by simpa [q''] using h1))⟩
              invFun := fun ⟨a, hap, haq⟩ =>
                let a1 := er.symm (Fin.exists_succAbove_eq hap).choose
                have ha1 : p.succAbove (er a1) = a := by
                  simpa [a1] using (Fin.exists_succAbove_eq hap).choose_spec
                have ha1_ne : a1 ≠ q'' := fun h => haq (by rw [← ha1, h]; simpa [q''] using hq')
                (Fin.exists_succAbove_eq ha1_ne).choose
              left_inv := fun s => by
                dsimp only
                set a := p.succAbove (er (q''.succAbove s))
                have hap : a ≠ p := Fin.succAbove_ne p _
                have haq : a ≠ q := fun h =>
                  Fin.succAbove_ne q'' s (er.injective (by simpa [q''] using Fin.succAbove_right_injective (h.trans hq'.symm)))
                have ha1 : p.succAbove (er (er.symm (Fin.exists_succAbove_eq hap).choose)) = a := by
                  simpa using (Fin.exists_succAbove_eq hap).choose_spec
                have hmid : er.symm (Fin.exists_succAbove_eq hap).choose = q''.succAbove s :=
                  er.injective (Fin.succAbove_right_injective ha1)
                have ha1_ne : er.symm (Fin.exists_succAbove_eq hap).choose ≠ q'' := by
                  rw [hmid]; exact Fin.succAbove_ne q'' s
                have ha2 := (Fin.exists_succAbove_eq ha1_ne).choose_spec
                exact Fin.succAbove_right_injective (ha2.trans hmid)
              right_inv := fun ⟨a, hap, haq⟩ => Subtype.ext (by
                dsimp only
                have ha1 : p.succAbove (er (er.symm (Fin.exists_succAbove_eq hap).choose)) = a := by
                  simpa using (Fin.exists_succAbove_eq hap).choose_spec
                have ha1_ne : er.symm (Fin.exists_succAbove_eq hap).choose ≠ q'' :=
                  fun h => haq (by rw [← ha1, h]; simpa [q''] using hq')
                have ha2 := (Fin.exists_succAbove_eq ha1_ne).choose_spec
                simpa [ha2] using ha1) }
          let eC : Fin (r - 1) ≃ {k : Fin r // k ≠ i} :=
            { toFun := fun t => ⟨er (i''.succAbove t), fun h =>
                Fin.succAbove_ne i'' t (er.injective (by simpa [i''] using h))⟩
              invFun := fun ⟨k, hki⟩ =>
                (Fin.exists_succAbove_eq (fun h : er.symm k = i'' =>
                  hki (er.symm.injective (by simpa [i''] using h)))).choose
              left_inv := fun t => by
                dsimp only
                apply Fin.succAbove_right_injective (p := i'')
                have hspec := (Fin.exists_succAbove_eq (fun h : er.symm (er (i''.succAbove t)) = i'' =>
                  Fin.succAbove_ne i'' t (by simpa using h))).choose_spec
                simpa using hspec
              right_inv := fun ⟨k, hki⟩ => Subtype.ext (by
                dsimp only
                have hspec := (Fin.exists_succAbove_eq (fun h : er.symm k = i'' =>
                  hki (er.symm.injective (by simpa [i''] using h)))).choose_spec
                exact (congrArg er hspec).trans (er.apply_symm_apply k)) }
          let A0 : Matrix (Fin (r - 1)) (Fin (r - 1)) ℝ :=
            Matrix.of (fun s t => extLog (u (ecol t).1) (erow s).1)
          have hsub_eq : (S1sub.submatrix q''.succAbove i''.succAbove) =
              A0.submatrix (eR.trans erow.symm) (eC.trans ecol.symm) := by
            ext s t
            simp only [Matrix.submatrix_apply, A0, Matrix.of_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
              S1sub, Smat, Fin.cases_succ, eR, eC]
            have hne : er (i''.succAbove t) ≠ i := fun h =>
              Fin.succAbove_ne i'' t (er.injective (by simpa [i''] using h))
            simp [hne]
          rw [hsub_eq, show A0.submatrix (eR.trans erow.symm) (eC.trans ecol.symm) =
            (A0.submatrix (eR.trans erow.symm) id).submatrix id (eC.trans ecol.symm) from rfl,
            Matrix.det_permute' (eC.trans ecol.symm),
            Matrix.det_permute (eR.trans erow.symm),
            abs_mul, abs_mul, ← Int.cast_abs, ← Int.cast_abs,
            Equiv.Perm.sign_abs, Equiv.Perm.sign_abs]
          simp [A0]
        rw [← hLHS, hRHS]
    obtain ⟨row, col, hrow, hcol, hcol_ne, hmeq⟩ := hminor p q hpq
    have hmul_eq : |cvec p - cvec q| * RT = |M.det * (cvec p - cvec q)| := by
      rw [abs_mul, show |M.det| = RT from hdet, mul_comm]
    rw [hmul_eq, hmeq]
    set P := ∏ k ∈ Finset.univ.erase i, Height.logHeight₁ (u k).1.1
    by_cases hzero : ∃ t : Fin (r - 1), Height.logHeight₁ (u (col t)).1.1 = 0
    · obtain ⟨t, ht0⟩ := hzero
      have hl1_0 : ∑ a : Fin (r + 1), |extLog (u (col t)) a| = 0 := by
        rw [hext_l1, ht0, mul_zero]
      have hcol0 : ∀ s : Fin (r - 1), extLog (u (col t)) (row s) = 0 := fun s =>
        abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hl1_0
          (row s) (Finset.mem_univ _))
      rw [Matrix.det_eq_zero_of_column_eq_zero t (fun s => hcol0 s), abs_zero]
      exact Finset.prod_nonneg fun k _ => Height.zero_le_logHeight₁ _
    · push Not at hzero
      have hpos : ∀ t : Fin (r - 1), 0 < Height.logHeight₁ (u (col t)).1.1 :=
        fun t => lt_of_le_of_ne (Height.zero_le_logHeight₁ _) (Ne.symm (hzero t))
      let x : Fin (r - 1) → Fin (r + 1) → ℝ :=
        fun t a => extLog (u (col t)) a / Height.logHeight₁ (u (col t)).1.1
      have hbd := abs_det_le_one_of_zero_sum_l1_le_two row hrow x
        (fun t => by dsimp [x]; rw [← Finset.sum_div, hext_sum, zero_div])
        (fun t => by
          dsimp [x]
          have : ∑ a : Fin (r + 1), |extLog (u (col t)) a / Height.logHeight₁ (u (col t)).1.1| =
              (∑ a : Fin (r + 1), |extLog (u (col t)) a|) / Height.logHeight₁ (u (col t)).1.1 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun a _ => by rw [abs_div, abs_of_pos (hpos t)]
          rw [this, hext_l1, mul_div_cancel_right₀ _ (hpos t).ne'])
      have hfactor : (Matrix.of (fun s t => extLog (u (col t)) (row s))).det =
          (∏ t : Fin (r - 1), Height.logHeight₁ (u (col t)).1.1) *
            (Matrix.of (fun s t => x t (row s))).det := by
        rw [show (∏ t : Fin (r - 1), Height.logHeight₁ (u (col t)).1.1) =
            (Matrix.diagonal (fun t : Fin (r - 1) => Height.logHeight₁ (u (col t)).1.1)).det from
              (Matrix.det_diagonal).symm,
          mul_comm, ← Matrix.det_mul]
        congr 1; ext s t
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, x]
        rw [div_mul_cancel₀ _ (hpos t).ne']
      rw [hfactor, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun t _ => (hpos t).le)]
      have hprod_eq : ∏ t : Fin (r - 1), Height.logHeight₁ (u (col t)).1.1 = P := by
        refine Finset.prod_bij (fun t _ => col t)
          (fun t _ => Finset.mem_erase.mpr ⟨hcol_ne t, Finset.mem_univ _⟩)
          (fun t₁ _ t₂ _ h => hcol h)
          (fun k hk => ?_) (fun _ _ => rfl)
        have hcard : (Finset.univ.image col).card = r - 1 := by
          rw [Finset.card_image_of_injective _ hcol, Finset.card_univ, Fintype.card_fin]
        have hsub : Finset.univ.image col ⊆ Finset.univ.erase i := fun z hz => by
          rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
          exact Finset.mem_erase.mpr ⟨hcol_ne t, Finset.mem_univ _⟩
        have hceq : (Finset.univ.erase i).card = r - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have heq_s : Finset.univ.image col = Finset.univ.erase i :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hceq])
        rcases Finset.mem_image.mp (heq_s ▸ hk) with ⟨t, _, rfl⟩
        exact ⟨t, Finset.mem_univ t, rfl⟩
      rw [hprod_eq]
      nlinarith [Finset.prod_nonneg (fun k (_ : k ∈ Finset.univ.erase i) => Height.zero_le_logHeight₁ (u k).1.1)]
  have hprod_split : (∏ k ∈ Finset.univ.erase i, Height.logHeight₁ (u k).1.1) * Height.logHeight₁ (u i).1.1 =
      ∏ k : Fin r, Height.logHeight₁ (u k).1.1 :=
    Finset.prod_erase_mul Finset.univ (fun k => Height.logHeight₁ (u k).1.1) (Finset.mem_univ i)
  calc |(b i : ℝ)| * (RT * Height.logHeight₁ (u i).1.1)
      ≤ ((cvec a_max - cvec a_min) * Height.logHeight₁ y.1.1) * (RT * Height.logHeight₁ (u i).1.1) :=
          mul_le_mul_of_nonneg_right hbi_abs (mul_nonneg hRT.le (Height.zero_le_logHeight₁ _))
    _ = ((cvec a_max - cvec a_min) * RT) * Height.logHeight₁ (u i).1.1 * Height.logHeight₁ y.1.1 := by ring
    _ ≤ (∏ k ∈ Finset.univ.erase i, Height.logHeight₁ (u k).1.1) * Height.logHeight₁ (u i).1.1 *
          Height.logHeight₁ y.1.1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_right (le_abs_self _) hRT.le).trans (hdiff_bound a_max a_min))
              (Height.zero_le_logHeight₁ _))
            (Height.zero_le_logHeight₁ _)
    _ = (∏ k, Height.logHeight₁ (u k).1.1) * Height.logHeight₁ y.1.1 := by rw [hprod_split]

end UnitReducedCoordinates

theorem Conjectures.CenterManuscripts.UnitReducedCoordinates : (by
  classical
  exact let N := fun {K : Type} [Field K] [NumberField K] (v : NumberField.FinitePlace K) => Ideal.absNorm v.maximalIdeal.asIdeal; let R := fun {K : Type} [Field K] [NumberField K] (T : Finset (NumberField.FinitePlace K)) => let G := Subgroup.closure {c : ClassGroup (NumberField.RingOfIntegers K) | ∃ v ∈ T, ∃ I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)), I.val = v.maximalIdeal.asIdeal ∧ ClassGroup.mk0 I = c}; (Nat.card G : ℝ) * NumberField.Units.regulator K * ∏ v ∈ T, Real.log (N v : ℝ); ∀ (K : Type) [Field K] [NumberField K], ∀ T : Finset (NumberField.FinitePlace K), let s := Nat.card (NumberField.InfinitePlace K) + T.card; let d := Module.finrank ℚ K; let U := fun z : K => z ≠ 0 ∧ ∀ v : NumberField.FinitePlace K, v ∉ T → v z = 1; let a := ((s-1).factorial : ℝ)^2 / (2:ℝ)^(s-2); let c := if d = 1 then a / Real.log 2 else a / 2 * (Real.log (3*(d:ℝ)))^3; let E := fun y : K => ∃ (u : Fin (s-1) → K) (b : Fin (s-1) → ℤ) (z : K), (∀ i, U (u i)) ∧ (∀ t : Fin (s-1) → ℤ, (∏ i, (u i)^(t i)) = 1 → t = 0) ∧ (∏ i, Height.logHeight₁ (u i)) ≤ a * R T ∧ (∃ k : ℕ, 0 < k ∧ z^k = 1) ∧ y = z * ∏ i, (u i)^(b i) ∧ ∀ i, |(b i : ℝ)| ≤ 2*c*Height.logHeight₁ y; 0 < R T ∧ (2 ≤ s → ∀ y : K, U y → E y)) := by
  classical
  intro N R K _ _ T s d U a c E
  have hn (v : FinitePlace K) : 1 < N v := NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hl (v : FinitePlace K) : 0 < Real.log (N v : ℝ) := Real.log_pos (by exact_mod_cast hn v)
  have hRT_pos : 0 < R T := by
    unfold R; dsimp only
    exact mul_pos (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (NumberField.Units.regulator_pos K))
      (Finset.prod_pos fun v _ => hl v)
  refine ⟨hRT_pos, fun hs y hy => ?_⟩
  let r := s - 1
  have hr : 1 ≤ r := by omega
  haveI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  -- Construct `idxEquiv : Fin r ≃ {w // w ≠ w₀} ⊕ {v // v ∈ T}`
  let w₀ : InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀
  let idxEquiv : Fin r ≃ {w : InfinitePlace K // w ≠ w₀} ⊕ {v : FinitePlace K // v ∈ T} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_subtype_compl,
        show Fintype.card {x : InfinitePlace K // x = w₀} = 1 from Fintype.card_unique,
        Fintype.card_coe, ← Nat.card_eq_fintype_card]
      have hpos : 1 ≤ Nat.card (InfinitePlace K) := Nat.card_pos
      omega)
  -- Obtain a `ℤ`-basis of the `T`-unit lattice with `|det| = R T`
  obtain ⟨gen, hgen_LI, hgen_span, hgen_det⟩ :=
    UnitReducedCoordinates.exists_sUnitLattice_basis T idxEquiv
  let bgen : Module.Basis (Fin r) ℝ (Fin r → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hgen_LI (by simp)
  -- Define norm `N_h x = (∑ |x i| + |∑ x i|) / 2` so `N_h (sUnitLogMap x) = Height.logHeight₁ x`!
  let Nh : (Fin r → ℝ) → ℝ := fun x => ((∑ i, |x i|) + |∑ i, x i|) / 2
  have hNh_nonneg : ∀ x, 0 ≤ Nh x := fun x => by
    dsimp [Nh]; linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (x i)), abs_nonneg (∑ i, x i)]
  have hNh_pos : ∀ x, x ≠ 0 → 0 < Nh x := by
    intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h1 : 0 < |x i| := abs_pos.mpr hi
    have h2 : |x i| ≤ ∑ j, |x j| := Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    dsimp [Nh]; linarith [abs_nonneg (∑ j, x j)]
  have hNh_smul : ∀ (t : ℝ) (x : Fin r → ℝ), Nh (t • x) = |t| * Nh x := fun t x => by
    dsimp [Nh]
    have h1 : ∑ i : Fin r, |t * x i| = |t| * ∑ i : Fin r, |x i| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => abs_mul t (x i)
    have h2 : |∑ i : Fin r, t * x i| = |t| * |∑ i : Fin r, x i| := by
      rw [← Finset.mul_sum, abs_mul]
    change ((∑ i : Fin r, |t * x i|) + |∑ i : Fin r, t * x i|) / 2 = |t| * (((∑ i : Fin r, |x i|) + |∑ i : Fin r, x i|) / 2)
    rw [h1, h2]; ring
  have hNh_add : ∀ x y, Nh (x + y) ≤ Nh x + Nh y := fun x y => by
    dsimp [Nh]
    have h1 : ∑ i, |x i + y i| ≤ (∑ i, |x i|) + ∑ i, |y i| := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ => abs_add_le _ _
    have h2 : |∑ i, (x i + y i)| ≤ |∑ i, x i| + |∑ i, y i| := by
      rw [Finset.sum_add_distrib]; exact abs_add_le _ _
    linarith
  have hNh_cont : Continuous Nh := by
    have hsum_cont : ∀ (f : Fin r → (Fin r → ℝ) → ℝ), (∀ i, Continuous (f i)) →
        Continuous (fun x => ∑ i : Fin r, f i x) := fun f hf => by
      have hgen : ∀ S : Finset (Fin r), Continuous (fun x => ∑ i ∈ S, f i x) := fun S => by
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert a S ha ihS => simp_rw [Finset.sum_insert ha]; exact (hf a).add ihS
      exact hgen Finset.univ
    dsimp [Nh]
    exact ((hsum_cont (fun i x => |x i|) (fun i => (continuous_apply i).abs)).add
      (hsum_cont (fun i x => x i) (fun i => continuous_apply i)).abs).div_const 2
  -- Apply Minkowski's second theorem + basis reduction!
  obtain ⟨uVec, huVec_mem, huVec_span, huVec_LI, huVec_vol⟩ :=
    UnitReducedCoordinates.minkowski_second_and_basis hr bgen Nh
      hNh_nonneg hNh_pos hNh_smul hNh_add hNh_cont
  -- Lift each `uVec i` to a `T`-unit `u i : tUnitSubgroup K T`
  have hu_lift : ∀ i : Fin r, ∃ g : UnitReducedCoordinates.tUnitSubgroup K T,
      UnitReducedCoordinates.sUnitLogMap T idxEquiv (Additive.ofMul g) = uVec i := by
    intro i
    have hm := huVec_mem i
    have hrepr : ∀ j, ∃ z : ℤ, (z : ℝ) = bgen.repr (uVec i) j := fun j =>
      (bgen.mem_span_iff_repr_mem ℤ _).mp hm j
    choose t ht_r using hrepr
    have ht : uVec i = ∑ j, t j • UnitReducedCoordinates.sUnitLogMap T idxEquiv (Additive.ofMul (gen j)) := by
      have hsum := bgen.sum_repr (uVec i)
      rw [← hsum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← ht_r j, show bgen j = UnitReducedCoordinates.sUnitLogMap T idxEquiv (Additive.ofMul (gen j)) by
        simp [bgen], Int.cast_smul_eq_zsmul ℝ]
    refine ⟨∏ j, (gen j) ^ (t j), ?_⟩
    have hprod_add : Additive.ofMul (∏ j, (gen j) ^ (t j)) = ∑ j, t j • Additive.ofMul (gen j) := by
      rw [ofMul_prod]; exact Finset.sum_congr rfl fun j _ => ofMul_zpow _ _
    rw [hprod_add, map_sum]
    simpa [map_zsmul] using ht.symm
  choose u hu_log using hu_lift
  -- Check `Nh (uVec i) = Height.logHeight₁ (u i).1.1`
  have hNh_u : ∀ i : Fin r, Nh (uVec i) = Height.logHeight₁ (u i).1.1 := fun i => by
    rw [← hu_log i]; dsimp [Nh]
    linarith [UnitReducedCoordinates.l1_add_abs_sum_sUnitLogMap T idxEquiv (u i)]
  -- Volume bound gives `∏ Height.logHeight₁ (u i) ≤ (2 * (r!)^2 / C(2r, r)) * R T`!
  have hprod_le_tight : ∏ i : Fin r, Height.logHeight₁ (u i).1.1 ≤
      (2 * (r.factorial : ℝ) ^ 2 / (Nat.choose (2 * r) r : ℝ)) * R T := by
    have hball_eq : {x : Fin r → ℝ | Nh x ≤ 1} = UnitReducedCoordinates.heightBall r := by
      ext x; dsimp [Nh, UnitReducedCoordinates.heightBall]; constructor <;> intro h <;> linarith
    rw [hball_eq, UnitReducedCoordinates.volume_heightBall r] at huVec_vol
    have hdet_eq : |(Matrix.of (fun i j => bgen j i)).det| = R T := by
      have hRT_eq : ((Nat.card (Subgroup.closure {c : ClassGroup (NumberField.RingOfIntegers K) |
          ∃ v ∈ T, ∃ I : (Ideal (NumberField.RingOfIntegers K))⁰,
            I.val = v.maximalIdeal.asIdeal ∧ ClassGroup.mk0 I = c}) : ℕ) : ℝ) *
          NumberField.Units.regulator K * ∏ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) = R T := by
        unfold R; dsimp only
      have hdet_raw : |(Matrix.of (fun i j => bgen j i)).det| =
          |(Matrix.of (fun i j => UnitReducedCoordinates.sUnitLogMap T idxEquiv (Additive.ofMul (gen j)) i)).det| := by
        congr 2; ext i j; simp [bgen]
      rw [hdet_raw]
      have hgd : |(Matrix.of (fun i j => UnitReducedCoordinates.sUnitLogMap T idxEquiv (Additive.ofMul (gen j)) i)).det| =
          ((Nat.card (Subgroup.closure {c : ClassGroup (NumberField.RingOfIntegers K) |
            ∃ v ∈ T, ∃ I : (Ideal (NumberField.RingOfIntegers K))⁰,
              I.val = v.maximalIdeal.asIdeal ∧ ClassGroup.mk0 I = c}) : ℕ) : ℝ) *
          NumberField.Units.regulator K * ∏ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        convert hgen_det using 4
      exact hgd.trans hRT_eq
    rw [hdet_eq, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hNh_nonneg (uVec i)),
      ← ENNReal.ofReal_mul (by positivity)] at huVec_vol
    have hreal : ((Nat.choose (2 * r) r : ℝ) / (r.factorial : ℝ)) *
        (∏ i : Fin r, Height.logHeight₁ (u i).1.1) ≤ 2 * (r.factorial : ℝ) * R T := by
      have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp huVec_vol
      simp_rw [hNh_u] at hle
      have h2pow : (2 : ℝ) ^ r / (2 : ℝ) ^ (r - 1) = 2 := by
        have hne : (2 : ℝ) ^ (r - 1) ≠ 0 := by positivity
        nth_rw 1 [show r = (r - 1) + 1 by omega]
        rw [pow_succ, mul_div_cancel_left₀ _ hne]
      have hsim : (r.factorial : ℝ) / (2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ r * R T =
          2 * (r.factorial : ℝ) * R T := by
        calc (r.factorial : ℝ) / (2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ r * R T
            = (r.factorial : ℝ) * ((2 : ℝ) ^ r / (2 : ℝ) ^ (r - 1)) * R T := by ring
          _ = 2 * (r.factorial : ℝ) * R T := by rw [h2pow]; ring
      rwa [hsim] at hle
    have hch_pos : (0 : ℝ) < (Nat.choose (2 * r) r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    rw [div_mul_eq_mul_div, le_div_iff₀ hch_pos]
    have hmul := mul_le_mul_of_nonneg_left hreal hfac_pos.le
    have hlhs : (r.factorial : ℝ) * ((Nat.choose (2 * r) r : ℝ) / (r.factorial : ℝ) *
        ∏ i : Fin r, Height.logHeight₁ (u i).1.1) =
        (∏ i : Fin r, Height.logHeight₁ (u i).1.1) * (Nat.choose (2 * r) r : ℝ) := by
      field_simp [hfac_pos.ne']
    linarith
  have hprod_le_a : ∏ i : Fin r, Height.logHeight₁ (u i).1.1 ≤ a * R T := by
    refine hprod_le_tight.trans (mul_le_mul_of_nonneg_right ?_ hRT_pos.le)
    have hcb : (2 : ℝ) ^ r ≤ (Nat.choose (2 * r) r : ℝ) := by
      exact_mod_cast UnitReducedCoordinates.two_pow_le_centralBinom r
    have hcb_pos : (0 : ℝ) < (Nat.choose (2 * r) r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h2r : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (s - 2) := by
      rw [show r = (s - 2) + 1 by omega, pow_succ]; ring
    change 2 * (r.factorial : ℝ) ^ 2 / (Nat.choose (2 * r) r : ℝ) ≤
      (r.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (s - 2)
    rw [div_le_div_iff₀ hcb_pos (by positivity)]
    nlinarith [sq_nonneg (r.factorial : ℝ)]
  -- Show `|det (uVec)| = R T` (since `uVec` and `bgen` generate the same `ℤ`-lattice!)
  have hu_det : |(Matrix.of (fun i j => UnitReducedCoordinates.sUnitLogMap T idxEquiv
      (Additive.ofMul (u j)) i)).det| = R T := by
    simp_rw [hu_log]
    -- `uVec` is a `ℤ`-basis of `span ℤ (range bgen)`, so change-of-basis matrix `P` is in `GL_r(ℤ)`, `|det P| = 1`!
    let A : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun j i => (by
      have hm := huVec_mem i
      have := (bgen.mem_span_iff_repr_mem ℤ _).mp hm j
      exact this.choose)
    have hA_eq : ∀ i j, (A j i : ℝ) = bgen.repr (uVec i) j := fun i j => by
      dsimp [A]
      exact ((bgen.mem_span_iff_repr_mem ℤ _).mp (huVec_mem i) j).choose_spec
    let B : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
      (huVec_span (bgen j) (Submodule.subset_span ⟨j, rfl⟩)).choose i
    have hB_eq : ∀ j, bgen j = ∑ i, B i j • uVec i := fun j =>
      (huVec_span (bgen j) (Submodule.subset_span ⟨j, rfl⟩)).choose_spec
    have hBA : B.map (Int.castRingHom ℝ) * A.map (Int.castRingHom ℝ) = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.one_apply]
      -- Compute `B * A` via `uVec` linear independence:
      -- `uVec j = ∑ k, A k j • bgen k = ∑ k, A k j • ∑ i, B i k • uVec i = ∑ i, (∑ k, B i k * A k j) • uVec i`!
      have hlin : ∑ i : Fin r, (∑ k : Fin r, (B i k : ℝ) * (A k j : ℝ)) • uVec i =
          ∑ i : Fin r, (if i = j then (1 : ℝ) else 0) • uVec i := by
        have hLHS : ∑ i : Fin r, (∑ k : Fin r, (B i k : ℝ) * (A k j : ℝ)) • uVec i = uVec j := by
          calc ∑ i : Fin r, (∑ k : Fin r, (B i k : ℝ) * (A k j : ℝ)) • uVec i
              = ∑ k : Fin r, (A k j : ℝ) • ∑ i : Fin r, (B i k : ℝ) • uVec i := by
                  simp_rw [Finset.sum_smul, Finset.smul_sum, mul_smul]
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ =>
                    Finset.sum_congr rfl fun i _ => by rw [smul_comm]
            _ = ∑ k : Fin r, (A k j : ℝ) • bgen k := Finset.sum_congr rfl fun k _ => by
                  congr 1; rw [hB_eq k]; exact Finset.sum_congr rfl fun i _ => Int.cast_smul_eq_zsmul ℝ _ _
            _ = uVec j := by
                  rw [← bgen.sum_repr (uVec j)]
                  exact Finset.sum_congr rfl fun k _ => by rw [hA_eq j k]
        rw [hLHS]; simp
      have hdiff0 : ∑ i : Fin r, ((∑ k : Fin r, (B i k : ℝ) * (A k j : ℝ)) -
          (if i = j then (1 : ℝ) else 0)) • uVec i = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hlin, sub_self]
      have := (Fintype.linearIndependent_iff.mp huVec_LI) _ hdiff0 i
      linarith
    have hdet_A : |(A.map (Int.castRingHom ℝ)).det| = 1 := by
      have h1 : (A.det * B.det : ℤ) = 1 := by
        have hR : ((B.det * A.det : ℤ) : ℝ) = 1 := by
          have := congrArg Matrix.det hBA
          rw [Matrix.det_mul, Matrix.det_one] at this
          have hBmap : (B.map (Int.castRingHom ℝ)).det = (B.det : ℝ) := by
            exact ((Int.castRingHom ℝ).map_det B).symm
          have hAmap : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) := by
            exact ((Int.castRingHom ℝ).map_det A).symm
          rw [hBmap, hAmap] at this; exact_mod_cast this
        have hZ : B.det * A.det = 1 := by exact_mod_cast hR
        linarith
      have hunit : |A.det| = 1 := Int.eq_one_of_mul_eq_one_right (abs_nonneg _) (by
        rw [← abs_mul, h1, abs_one])
      have hAmap : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) :=
        ((Int.castRingHom ℝ).map_det A).symm
      rw [hAmap]; exact_mod_cast hunit
    have hM_eq : Matrix.of (fun i j => uVec j i) =
        Matrix.of (fun i j => bgen j i) * A.map (Int.castRingHom ℝ) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, Int.coe_castRingHom, hA_eq]
      have hsum := congrFun (bgen.sum_repr (uVec j)) i
      rw [← hsum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hM_eq, Matrix.det_mul, abs_mul, hdet_A, mul_one]
    have hgd : |(Matrix.of (fun i j => bgen j i)).det| = R T := by
      have hdet_raw : |(Matrix.of (fun i j => bgen j i)).det| =
          |(Matrix.of (fun i j => UnitReducedCoordinates.sUnitLogMap T idxEquiv (Additive.ofMul (gen j)) i)).det| := by
        congr 2; ext i j; simp [bgen]
      rw [hdet_raw]
      have h1 : |(Matrix.of (fun i j => UnitReducedCoordinates.sUnitLogMap T idxEquiv (Additive.ofMul (gen j)) i)).det| =
          ((Nat.card (Subgroup.closure {c : ClassGroup (NumberField.RingOfIntegers K) |
            ∃ v ∈ T, ∃ I : (Ideal (NumberField.RingOfIntegers K))⁰,
              I.val = v.maximalIdeal.asIdeal ∧ ClassGroup.mk0 I = c}) : ℕ) : ℝ) *
          NumberField.Units.regulator K * ∏ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        convert hgen_det using 4
      exact h1
    exact hgd
  -- Lift `y` into `tUnitSubgroup K T` and expand `y = z * ∏ (u i)^(b i)`!
  let yU : UnitReducedCoordinates.tUnitSubgroup K T := ⟨Units.mk0 y hy.1, hy.2⟩
  have hy_in_L : UnitReducedCoordinates.sUnitLogMap T idxEquiv (Additive.ofMul yU) ∈
      Submodule.span ℤ (Set.range bgen) := by
    obtain ⟨t, ht⟩ := hgen_span yU
    rw [ht]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by simp [bgen]⟩)
  obtain ⟨b, hb_log⟩ := huVec_span _ hy_in_L
  simp_rw [← hu_log] at hb_log
  let zU : UnitReducedCoordinates.tUnitSubgroup K T := yU * (∏ i, (u i) ^ (b i))⁻¹
  have hz_ker : UnitReducedCoordinates.sUnitLogMap T idxEquiv (Additive.ofMul zU) = 0 := by
    have hsub_eq : Additive.ofMul zU = Additive.ofMul yU - ∑ i, b i • Additive.ofMul (u i) := by
      change Additive.ofMul (yU * (∏ i, (u i) ^ (b i))⁻¹) = _
      rw [ofMul_mul, ofMul_inv, ← sub_eq_add_neg, ofMul_prod]
      simp_rw [ofMul_zpow]
    rw [hsub_eq, map_sub, map_sum]
    simp_rw [map_zsmul]
    rw [hb_log, sub_self]
  have hz_root : ∃ k : ℕ, 0 < k ∧ (zU.1 : K) ^ k = 1 :=
    (UnitReducedCoordinates.sUnitLogMap_eq_zero_iff_root T idxEquiv zU).mp hz_ker
  refine ⟨fun i => (u i).1.1, b, zU.1.1, ?_, ?_, hprod_le_a, hz_root, ?_, ?_⟩
  · intro i; exact ⟨Units.ne_zero _, (u i).2⟩
  · intro t ht
    have ht_log : ∑ i : Fin r, (t i : ℝ) • uVec i = 0 := by
      have hprod1 : (∏ i : Fin r, (u i) ^ (t i)) = 1 := by
        apply Subtype.ext; apply Units.ext
        simpa [map_prod, map_zpow] using ht
      have h0 := congrArg (fun g => UnitReducedCoordinates.sUnitLogMap T idxEquiv (Additive.ofMul g)) hprod1
      simp only [ofMul_prod, map_sum, ofMul_zpow, map_zsmul, ofMul_one, map_zero, hu_log] at h0
      simpa [← Int.cast_smul_eq_zsmul ℝ] using h0
    exact funext fun i => by
      have := (Fintype.linearIndependent_iff.mp huVec_LI) (fun j => (t j : ℝ)) ht_log i
      exact_mod_cast this
  · have hmul : (zU.1 : K) * ∏ i : Fin r, ((u i).1 : K) ^ (b i) = (yU.1 : K) := by
      have : zU * ∏ i : Fin r, (u i) ^ (b i) = yU := by dsimp [zU]; group
      have := congrArg (fun g : UnitReducedCoordinates.tUnitSubgroup K T => (g.1 : K)) this
      simpa [map_prod, map_zpow] using this
    exact hmul.symm
  · intro i
    have hnotroot_i : ¬ ∃ k : ℕ, 0 < k ∧ ((u i).1 : K) ^ k = 1 := by
      intro hroot
      have h0 := (UnitReducedCoordinates.sUnitLogMap_eq_zero_iff_root T idxEquiv (u i)).mpr hroot
      rw [hu_log i] at h0
      exact huVec_LI.ne_zero i h0
    have hcoord := UnitReducedCoordinates.coord_bound_of_basis T idxEquiv hr (R T) hRT_pos u
      hu_det yU b hb_log i
    have hhi_lb := UnitReducedCoordinates.logHeight₁_lower_bound K T ((u i).1 : K)
      (Units.ne_zero _) hnotroot_i
    have hhi_pos : 0 < Height.logHeight₁ ((u i).1 : K) := by
      have hpos_lb : 0 < (if d = 1 then Real.log 2
          else (if r = 1 then 1 else (2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ)) /
            (Real.log (3 * (d : ℝ))) ^ 3) := by
        split_ifs with hd1 hr1
        · exact Real.log_pos (by norm_num)
        · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by have := Module.finrank_pos (R := ℚ) (M := K); omega)
          have hlog : 0 < Real.log (3 * (d : ℝ)) := Real.log_pos (by linarith)
          positivity
        · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by have := Module.finrank_pos (R := ℚ) (M := K); omega)
          have hlog : 0 < Real.log (3 * (d : ℝ)) := Real.log_pos (by linarith)
          have hch : (0 : ℝ) < (Nat.choose (2 * r) r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
          positivity
      exact lt_of_lt_of_le hpos_lb hhi_lb
    have hden_pos : 0 < R T * Height.logHeight₁ ((u i).1 : K) := mul_pos hRT_pos hhi_pos
    have hstep1 : |(b i : ℝ)| ≤
        ((2 * (r.factorial : ℝ) ^ 2 / (Nat.choose (2 * r) r : ℝ)) / Height.logHeight₁ ((u i).1 : K)) *
          Height.logHeight₁ y := by
      have h1 : |(b i : ℝ)| ≤ (∏ k, Height.logHeight₁ ((u k).1 : K)) /
          (R T * Height.logHeight₁ ((u i).1 : K)) * Height.logHeight₁ y := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        exact hcoord
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Height.zero_le_logHeight₁ y))
      rw [div_le_div_iff₀ hden_pos hhi_pos]
      have h2 := mul_le_mul_of_nonneg_right hprod_le_tight hhi_pos.le
      nlinarith
    refine hstep1.trans (mul_le_mul_of_nonneg_right ?_ (Height.zero_le_logHeight₁ y))
    change (2 * (r.factorial : ℝ) ^ 2 / (Nat.choose (2 * r) r : ℝ)) / Height.logHeight₁ ((u i).1 : K) ≤ 2 * c
    have hM_eq : (2 * (r.factorial : ℝ) ^ 2 / (Nat.choose (2 * r) r : ℝ)) =
        a * ((2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ)) := by
      change _ = ((r.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (s - 2)) * _
      have h2r : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (s - 2) := by
        rw [show r = (s - 2) + 1 by omega, pow_succ]; ring
      rw [h2r]; field_simp
    rw [hM_eq]
    by_cases hd1 : d = 1
    · have hc_eq : 2 * c = 2 * (a / Real.log 2) := by simp [c, hd1]
      rw [hc_eq]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlb : Real.log 2 ≤ Height.logHeight₁ ((u i).1 : K) := by
        change (if d = 1 then Real.log 2 else _) ≤ _ at hhi_lb
        rwa [if_pos hd1] at hhi_lb
      have hcb : (2 : ℝ) ^ r ≤ (Nat.choose (2 * r) r : ℝ) := by
        exact_mod_cast UnitReducedCoordinates.two_pow_le_centralBinom r
      have hratio : (2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).mpr hcb
      have ha_nn : 0 ≤ a := by dsimp [a]; positivity
      calc a * ((2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ)) / Height.logHeight₁ ((u i).1 : K)
          ≤ a * 1 / Real.log 2 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hratio ha_nn) hlog2 hlb
        _ = a / Real.log 2 := by ring
        _ ≤ 2 * (a / Real.log 2) := by linarith [div_nonneg ha_nn hlog2.le]
    · have hc_eq : 2 * c = a * (Real.log (3 * (d : ℝ))) ^ 3 := by simp [c, hd1]; ring
      rw [hc_eq]
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (show 2 ≤ d by have := Module.finrank_pos (R := ℚ) (M := K); omega)
      have hlog_pos : 0 < Real.log (3 * (d : ℝ)) := Real.log_pos (by linarith)
      have ha_nn : 0 ≤ a := by dsimp [a]; positivity
      have hlb' : (if r = 1 then (1 : ℝ) else (2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ)) /
          (Real.log (3 * (d : ℝ))) ^ 3 ≤ Height.logHeight₁ ((u i).1 : K) := by
        change (if d = 1 then Real.log 2 else _) ≤ _ at hhi_lb
        rwa [if_neg hd1] at hhi_lb
      have hratio_le : (2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ) ≤
          if r = 1 then (1 : ℝ) else (2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ) := by
        split_ifs with hr1
        · rw [hr1]; norm_num
        · exact le_rfl
      have hlb : ((2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ)) / (Real.log (3 * (d : ℝ))) ^ 3 ≤
          Height.logHeight₁ ((u i).1 : K) :=
        (div_le_div_of_nonneg_right hratio_le (pow_nonneg hlog_pos.le 3)).trans hlb'
      have hmr_pos : 0 < (2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ) := by
        have hch : (0 : ℝ) < (Nat.choose (2 * r) r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        positivity
      rw [div_le_iff₀ hhi_pos]
      have := mul_le_mul_of_nonneg_left hlb (mul_nonneg ha_nn (pow_nonneg hlog_pos.le 3))
      have hsimp : a * (Real.log (3 * (d : ℝ))) ^ 3 *
          (((2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ)) / (Real.log (3 * (d : ℝ))) ^ 3) =
          a * ((2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ)) := by field_simp [hlog_pos.ne']
      linarith
