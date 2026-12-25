import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.GenusOne

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve WithZero

/-- A function field of genus 1 over an algebraically closed field of char 0
is isomorphic to the function field of a short Weierstrass elliptic curve. -/
lemma exists_elliptic_of_genus_one {L F : Type} [Field L] [IsAlgClosed L] [CharZero L]
    [Field F] [Algebra L F] [IsFunctionField L F] (hg : genus L F = 1) :
    ∃ A B : L, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      Nonempty (F ≃ₐ[L] (⟨0, 0, 0, A, B⟩ : WeierstrassCurve L).toAffine.FunctionField) := by
  classical
  obtain ⟨P₀⟩ : Nonempty (Place L F) := inferInstance
  have hP1 : P₀.deg = 1 := P₀.deg_eq_one
  let Dk (k : ℕ) : Divisor L F := (k : ℤ) • Finsupp.single P₀ 1
  have hdeg (k : ℕ) : (Dk k).deg = k := by simp [Dk, hP1]
  have hell (k : ℕ) (hk : 1 ≤ k) : (Dk k).ell = k := by
    have h := Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (D := Dk k) (by rw [hdeg, hg]; omega)
    rw [hdeg, hg] at h; omega
  have hmem_iff (k : ℕ) (f : F) :
      f ∈ (Dk k).sections ↔ (f = 0 ∨ -(k : ℤ) ≤ P₀.ord f) ∧ ∀ Q : Place L F, Q ≠ P₀ → 0 ≤ Q.ord f := by
    constructor
    · intro hf
      refine ⟨?_, fun Q hQ => Q.valuation_le_one_iff.mp (by simpa [Dk, hQ] using hf Q)⟩
      by_cases hf0 : f = 0
      · exact Or.inl hf0
      · right
        have h := hf P₀
        simp [Dk] at h
        rw [← WithZero.exp_log ((map_ne_zero P₀.1).mpr hf0), exp_le_exp] at h
        change -(k : ℤ) ≤ -(P₀.1 f).log; omega
    · rintro ⟨hf0 | hord, hother⟩ Q
      · rw [hf0, map_zero]; exact zero_le
      · by_cases hQP : Q = P₀
        · subst hQP
          simp [Dk]
          by_cases hf0 : f = 0
          · simp [hf0]
          · rw [← WithZero.exp_log ((map_ne_zero Q.1).mpr hf0), exp_le_exp]
            change -(k : ℤ) ≤ -(Q.1 f).log at hord; omega
        · simp [Dk, hQP]; exact Q.valuation_le_one_iff.mpr (hother Q hQP)
  -- Pick x ∈ L(2P₀) \ L(P₀) and y ∈ L(3P₀) \ L(2P₀).
  have hsub12 : (Dk 1).sections ≤ (Dk 2).sections := by
    intro f hf; rw [hmem_iff] at hf ⊢
    exact ⟨hf.1.imp_right fun h => by omega, hf.2⟩
  have hsub23 : (Dk 2).sections ≤ (Dk 3).sections := by
    intro f hf; rw [hmem_iff] at hf ⊢
    exact ⟨hf.1.imp_right fun h => by omega, hf.2⟩
  obtain ⟨x, hx2, hnx1⟩ : ∃ x ∈ (Dk 2).sections, x ∉ (Dk 1).sections := by
    by_contra! hh
    have := Submodule.finrank_mono (fun f hf => hh f hf)
    have e1 := hell 1 (by decide)
    have e2 := hell 2 (by decide)
    change (Dk 2).ell ≤ (Dk 1).ell at this
    omega
  obtain ⟨y, hy3, hny2⟩ : ∃ y ∈ (Dk 3).sections, y ∉ (Dk 2).sections := by
    by_contra! hh
    have := Submodule.finrank_mono (fun f hf => hh f hf)
    have e2 := hell 2 (by decide)
    have e3 := hell 3 (by decide)
    change (Dk 3).ell ≤ (Dk 2).ell at this
    omega
  have hx_ne : x ≠ 0 := fun h0 => hnx1 (h0 ▸ (Dk 1).sections.zero_mem)
  have hy_ne : y ≠ 0 := fun h0 => hny2 (h0 ▸ (Dk 2).sections.zero_mem)
  have hx_ord : P₀.ord x = -2 := by
    have h1 := ((hmem_iff 2 x).mp hx2).1.resolve_left hx_ne
    have h2 : ¬ (-1 ≤ P₀.ord x) := fun h => hnx1 ((hmem_iff 1 x).mpr ⟨Or.inr h, ((hmem_iff 2 x).mp hx2).2⟩)
    omega
  have hy_ord : P₀.ord y = -3 := by
    have h1 := ((hmem_iff 3 y).mp hy3).1.resolve_left hy_ne
    have h2 : ¬ (-2 ≤ P₀.ord y) := fun h => hny2 ((hmem_iff 2 y).mpr ⟨Or.inr h, ((hmem_iff 3 y).mp hy3).2⟩)
    omega
  -- The 7 elements 1, x, y, x^2, x*y, y^2, x^3 all lie in L(6P₀), which has dimension 6.
  have hmem_mul : ∀ {a b : ℕ} {f g : F}, f ∈ (Dk a).sections → g ∈ (Dk b).sections →
      f * g ∈ (Dk (a + b)).sections := by
    intro a b f g hf hg
    rw [hmem_iff] at hf hg ⊢
    refine ⟨?_, fun Q hQ => ?_⟩
    · by_cases hf0 : f = 0
      · exact Or.inl (by simp [hf0])
      · by_cases hg0 : g = 0
        · exact Or.inl (by simp [hg0])
        · right
          change -(a + b : ℕ) ≤ P₀.1.ord (f * g)
          rw [P₀.1.ord_mul hf0 hg0]
          have h1 : -(a : ℤ) ≤ P₀.1.ord f := hf.1.resolve_left hf0
          have h2 : -(b : ℤ) ≤ P₀.1.ord g := hg.1.resolve_left hg0
          push_cast; omega
    · by_cases hf0 : f = 0
      · simp [hf0]
      · by_cases hg0 : g = 0
        · simp [hg0]
        · change 0 ≤ Q.1.ord (f * g)
          rw [Q.1.ord_mul hf0 hg0]; exact add_nonneg (hf.2 Q hQ) (hg.2 Q hQ)
  have hmem_mono : ∀ {a b : ℕ}, a ≤ b → (Dk a).sections ≤ (Dk b).sections := by
    intro a b hab f hf; rw [hmem_iff] at hf ⊢
    exact ⟨hf.1.imp_right fun h => by omega, hf.2⟩
  have h1_6 : (1 : F) ∈ (Dk 6).sections := (hmem_iff 6 1).mpr ⟨Or.inr (by simp), fun Q _ => by simp⟩
  have hx_6 : x ∈ (Dk 6).sections := hmem_mono (by decide : 2 ≤ 6) hx2
  have hy_6 : y ∈ (Dk 6).sections := hmem_mono (by decide : 3 ≤ 6) hy3
  have hx2_6 : x ^ 2 ∈ (Dk 6).sections := by
    simpa [sq] using hmem_mono (by decide : 2 + 2 ≤ 6) (hmem_mul hx2 hx2)
  have hxy_6 : x * y ∈ (Dk 6).sections := hmem_mono (by decide : 2 + 3 ≤ 6) (hmem_mul hx2 hy3)
  have hy2_6 : y ^ 2 ∈ (Dk 6).sections := by simpa [sq] using hmem_mul hy3 hy3
  have hx3_6 : x ^ 3 ∈ (Dk 6).sections := by
    have := hmem_mul (hmem_mul hx2 hx2) hx2
    simpa [pow_succ, mul_assoc] using this
  let vec : Fin 7 → (Dk 6).sections :=
    ![⟨1, h1_6⟩, ⟨x, hx_6⟩, ⟨y, hy_6⟩, ⟨x ^ 2, hx2_6⟩, ⟨x * y, hxy_6⟩,
      ⟨y ^ 2, hy2_6⟩, ⟨x ^ 3, hx3_6⟩]
  have hdep : ¬ LinearIndependent L vec := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    have e6 := hell 6 (by decide)
    change Fintype.card (Fin 7) ≤ (Dk 6).ell at hcard
    simp [e6] at hcard
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hc_sum, hc_ne⟩ := hdep
  have hrel : c 0 • (1 : F) + c 1 • x + c 2 • y + c 3 • x ^ 2 +
      c 4 • (x * y) + c 5 • y ^ 2 + c 6 • x ^ 3 = 0 := by
    have := congrArg Subtype.val hc_sum
    simp only [Fin.sum_univ_seven, Submodule.coe_add, SetLike.val_smul, ZeroMemClass.coe_zero,
      vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    exact this
  -- Distinct orders among 1 (0), x (-2), y (-3), x^2 (-4), xy (-5), y^2 (-6), x^3 (-6).
  have hord_c : ∀ (a : L) (z : F), a ≠ 0 → z ≠ 0 → P₀.ord (a • z) = P₀.ord z := by
    intro a z ha hz
    rw [Algebra.smul_def]
    change P₀.1.ord (algebraMap L F a * z) = P₀.1.ord z
    rw [P₀.1.ord_mul ((map_ne_zero_iff _ (algebraMap L F).injective).mpr ha) hz,
      show P₀.1.ord (algebraMap L F a) = 0 from P₀.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap a),
      zero_add]
  have hval_strict : ∀ {I : Finset (Fin 7)} (hI : I.Nonempty) (s : Fin 7 → F) (m : Fin 7),
      m ∈ I → (∀ j ∈ I, j ≠ m → P₀.1 (s j) < P₀.1 (s m)) →
      P₀.1 (s m) ≠ 0 → (∑ j ∈ I, s j) ≠ 0 := by
    intro I hI s m hm hlt hne hzero
    have h1 : P₀.1 (∑ j ∈ I.erase m, s j) < P₀.1 (s m) :=
      P₀.1.map_sum_lt hne fun j hj => hlt j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    have hsum_eq : ∑ j ∈ I, s j = (∑ j ∈ I.erase m, s j) + s m := by
      rw [Finset.sum_erase_add _ _ hm]
    rw [hsum_eq] at hzero
    have h0 := congrArg P₀.1 hzero
    rw [map_zero, P₀.1.map_add_eq_of_lt_right h1] at h0
    exact hne h0
  let terms : Fin 7 → F :=
    ![c 0 • (1 : F), c 1 • x, c 2 • y, c 3 • x ^ 2, c 4 • (x * y), c 5 • y ^ 2, c 6 • x ^ 3]
  let hord_of : Fin 7 → ℤ := ![0, -2, -3, -4, -5, -6, -6]
  have hterm_ord : ∀ j : Fin 7, c j ≠ 0 → P₀.ord (terms j) = hord_of j := by
    intro j hj
    fin_cases j
    · change P₀.ord (c 0 • 1) = 0; rw [hord_c (c 0) 1 hj one_ne_zero]; exact P₀.1.ord_one
    · change P₀.ord (c 1 • x) = -2; rw [hord_c (c 1) x hj hx_ne, hx_ord]
    · change P₀.ord (c 2 • y) = -3; rw [hord_c (c 2) y hj hy_ne, hy_ord]
    · change P₀.ord (c 3 • x ^ 2) = -4; rw [hord_c (c 3) (x ^ 2) hj (pow_ne_zero 2 hx_ne)]
      change P₀.1.ord (x ^ 2) = -4; rw [P₀.1.ord_pow]; change (2 : ℤ) * P₀.ord x = -4; rw [hx_ord]; norm_num
    · change P₀.ord (c 4 • (x * y)) = -5; rw [hord_c (c 4) (x * y) hj (mul_ne_zero hx_ne hy_ne)]
      change P₀.1.ord (x * y) = -5; rw [P₀.1.ord_mul hx_ne hy_ne]; change P₀.ord x + P₀.ord y = -5; rw [hx_ord, hy_ord]; norm_num
    · change P₀.ord (c 5 • y ^ 2) = -6; rw [hord_c (c 5) (y ^ 2) hj (pow_ne_zero 2 hy_ne)]
      change P₀.1.ord (y ^ 2) = -6; rw [P₀.1.ord_pow]; change (2 : ℤ) * P₀.ord y = -6; rw [hy_ord]; norm_num
    · change P₀.ord (c 6 • x ^ 3) = -6; rw [hord_c (c 6) (x ^ 3) hj (pow_ne_zero 3 hx_ne)]
      change P₀.1.ord (x ^ 3) = -6; rw [P₀.1.ord_pow]; change (3 : ℤ) * P₀.ord x = -6; rw [hx_ord]; norm_num
  have hterm_ne : ∀ j : Fin 7, c j ≠ 0 → terms j ≠ 0 := by
    intro j hj
    have hc' : algebraMap L F (c j) ≠ 0 := (map_ne_zero_iff _ (algebraMap L F).injective).mpr hj
    fin_cases j
    · change c 0 • (1 : F) ≠ 0; rwa [Algebra.smul_def, mul_one]
    · change c 1 • x ≠ 0; rw [Algebra.smul_def]; exact mul_ne_zero hc' hx_ne
    · change c 2 • y ≠ 0; rw [Algebra.smul_def]; exact mul_ne_zero hc' hy_ne
    · change c 3 • x ^ 2 ≠ 0; rw [Algebra.smul_def]; exact mul_ne_zero hc' (pow_ne_zero 2 hx_ne)
    · change c 4 • (x * y) ≠ 0; rw [Algebra.smul_def]; exact mul_ne_zero hc' (mul_ne_zero hx_ne hy_ne)
    · change c 5 • y ^ 2 ≠ 0; rw [Algebra.smul_def]; exact mul_ne_zero hc' (pow_ne_zero 2 hy_ne)
    · change c 6 • x ^ 3 ≠ 0; rw [Algebra.smul_def]; exact mul_ne_zero hc' (pow_ne_zero 3 hx_ne)
  have hterm_zero : ∀ j : Fin 7, c j = 0 → terms j = 0 := by
    intro j hj
    fin_cases j
    · change c 0 • (1 : F) = 0; rw [show c 0 = 0 from hj, zero_smul]
    · change c 1 • x = 0; rw [show c 1 = 0 from hj, zero_smul]
    · change c 2 • y = 0; rw [show c 2 = 0 from hj, zero_smul]
    · change c 3 • x ^ 2 = 0; rw [show c 3 = 0 from hj, zero_smul]
    · change c 4 • (x * y) = 0; rw [show c 4 = 0 from hj, zero_smul]
    · change c 5 • y ^ 2 = 0; rw [show c 5 = 0 from hj, zero_smul]
    · change c 6 • x ^ 3 = 0; rw [show c 6 = 0 from hj, zero_smul]
  have hsum_terms : ∑ j : Fin 7, terms j = 0 := by
    simpa [Fin.sum_univ_seven, terms] using hrel
  have hc56 : c 5 ≠ 0 ∧ c 6 ≠ 0 := by
    have hno_unique : ∀ m : Fin 7, c m ≠ 0 → (∀ j : Fin 7, j ≠ m → c j ≠ 0 → hord_of m < hord_of j) → False := by
      intro m hm hlt
      apply hval_strict (Finset.univ_nonempty (α := Fin 7)) terms m (Finset.mem_univ m) ?_ ?_ hsum_terms
      · intro j _ hjm
        by_cases hj : c j = 0
        · rw [hterm_zero j hj, map_zero]
          exact zero_lt_iff.mpr ((map_ne_zero P₀.1).mpr (hterm_ne m hm))
        · rw [P₀.valuation_eq_exp_neg_ord (hterm_ne j hj),
            P₀.valuation_eq_exp_neg_ord (hterm_ne m hm), exp_lt_exp,
            hterm_ord j hj, hterm_ord m hm]
          exact neg_lt_neg (hlt j hjm hj)
      · exact (map_ne_zero P₀.1).mpr (hterm_ne m hm)
    have hord_lt_or : ∀ a b : Fin 7, b < a → (b = 5 ∧ a = 6) ∨ hord_of a < hord_of b := by
      decide
    -- Find the largest j with c j ≠ 0; if c 5 = 0 or c 6 = 0, its order is strictly minimal!
    have hex_ne : (Finset.univ.filter fun j : Fin 7 => c j ≠ 0).Nonempty := by
      obtain ⟨j, hj⟩ := hc_ne
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let m := (Finset.univ.filter fun j : Fin 7 => c j ≠ 0).max' hex_ne
    have hm : c m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hex_ne)).2
    have hm_ge : ∀ j : Fin 7, c j ≠ 0 → j ≤ m := fun j hj =>
      Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    by_contra hnot
    refine hno_unique m hm fun j hjm hj => ?_
    have hj_lt : j < m := lt_of_le_of_ne (hm_ge j hj) hjm
    rcases hord_lt_or m j hj_lt with ⟨hj5, hm6⟩ | hlt
    · exact (hnot ⟨hj5 ▸ hj, hm6 ▸ hm⟩).elim
    · exact hlt
  obtain ⟨hc5, hc6⟩ := hc56
  -- Rescale x, y to get y'^2 + a1*x'*y' + a3*y' = x'^3 + a2*x'^2 + a4*x' + a6.
  let lam : L := -c 6 / c 5
  have hlam : lam ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc6) hc5
  let x' : F := lam • x
  let y' : F := lam • y
  let a1 : L := c 4 / c 5
  let a3 : L := c 2 * lam / c 5
  let a2 : L := -c 3 / c 5
  let a4 : L := -c 1 * lam / c 5
  let a6 : L := -c 0 * lam ^ 2 / c 5
  have heq1 : y' ^ 2 + algebraMap L F a1 * x' * y' + algebraMap L F a3 * y' =
      x' ^ 3 + algebraMap L F a2 * x' ^ 2 + algebraMap L F a4 * x' + algebraMap L F a6 := by
    simp only [x', y', a1, a2, a3, a4, a6, Algebra.smul_def, map_div₀, map_neg, map_mul, map_pow]
    have hlam' : algebraMap L F lam ≠ 0 := (map_ne_zero_iff _ (algebraMap L F).injective).mpr hlam
    have hc5' : algebraMap L F (c 5) ≠ 0 := (map_ne_zero_iff _ (algebraMap L F).injective).mpr hc5
    have hrel' : algebraMap L F (c 0) + algebraMap L F (c 1) * x + algebraMap L F (c 2) * y +
        algebraMap L F (c 3) * x ^ 2 + algebraMap L F (c 4) * (x * y) +
        algebraMap L F (c 5) * y ^ 2 + algebraMap L F (c 6) * x ^ 3 = 0 := by
      simpa [Algebra.smul_def] using hrel
    have hlam_def : algebraMap L F (c 6) = -algebraMap L F (c 5) * algebraMap L F lam := by
      dsimp only [lam]; rw [map_div₀, map_neg]; field_simp [hc5']
    field_simp [hc5', hlam']
    linear_combination hrel' - x ^ 3 * hlam_def
  -- Complete the square and shift x' to get short Weierstrass v^2 = u^3 + A*u + B.
  let E0 : WeierstrassCurve L := ⟨a1, a2, a3, a4, a6⟩
  let A : L := -27 * E0.c₄
  let B : L := -54 * E0.c₆
  let u : F := 36 * x' + algebraMap L F (3 * E0.b₂)
  let v : F := 108 * (2 * y' + algebraMap L F a1 * x' + algebraMap L F a3)
  have huv : v ^ 2 = u ^ 3 + algebraMap L F A * u + algebraMap L F B := by
    simp only [u, v, A, B, E0, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    linear_combination 46656 * heq1
  have hord_36x : P₀.ord (36 * x') = -2 := by
    have hx'_ord : P₀.ord x' = -2 := by rw [hord_c lam x hlam hx_ne, hx_ord]
    have hx'_ne : x' ≠ 0 := by simp [x', Algebra.smul_def, (map_ne_zero_iff _ (algebraMap L F).injective).mpr hlam, hx_ne]
    have h36_neL : (36 : L) ≠ 0 := by
      have : ((36 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
      simp
    have h36_neF : algebraMap L F 36 ≠ 0 := (map_ne_zero_iff _ (algebraMap L F).injective).mpr h36_neL
    have h36eq : (36 : F) * x' = algebraMap L F 36 * x' := by simp [map_ofNat]
    rw [h36eq]
    change P₀.1.ord (algebraMap L F 36 * x') = -2
    rw [P₀.1.ord_mul h36_neF hx'_ne,
      show P₀.1.ord (algebraMap L F 36) = 0 from P₀.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap 36),
      zero_add]; exact hx'_ord
  have hu_ord : P₀.ord u = -2 := by
    haveI : CharZero F := Algebra.charZero_of_charZero L F
    have h36x_ne : 36 * x' ≠ 0 := mul_ne_zero
      (by have : ((36 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by decide); simpa using this)
      (by simp [x', Algebra.smul_def, (map_ne_zero_iff _ (algebraMap L F).injective).mpr hlam, hx_ne])
    have hlt : P₀.1 (algebraMap L F (3 * E0.b₂)) < P₀.1 (36 * x') := by
      calc P₀.1 (algebraMap L F (3 * E0.b₂)) ≤ 1 := P₀.algebraMap_mem_ring _
        _ < P₀.1 (36 * x') := by
          rw [P₀.valuation_eq_exp_neg_ord h36x_ne, ← exp_zero, exp_lt_exp, hord_36x]; omega
    have hu_val : P₀.1 u = P₀.1 (36 * x') := by
      change P₀.1 (36 * x' + algebraMap L F (3 * E0.b₂)) = _
      rw [P₀.1.map_add_eq_of_lt_left hlt]
    have hord_eq : P₀.ord u = P₀.ord (36 * x') := by
      have hu_ne : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hu_val; exact (map_ne_zero P₀.1).mpr h36x_ne hu_val.symm
      rw [P₀.valuation_eq_exp_neg_ord hu_ne, P₀.valuation_eq_exp_neg_ord h36x_ne, WithZero.exp_inj] at hu_val
      omega
    exact hord_eq.trans hord_36x
  have hv_ord : P₀.ord v = -3 := by
    have hu_ne : u ≠ 0 := fun hz => by simp [hz] at hu_ord
    have h1u : 1 < P₀.1 u := by
      rw [P₀.valuation_eq_exp_neg_ord hu_ne, ← exp_zero, exp_lt_exp, hu_ord]; omega
    have hlt1 : P₀.1 (algebraMap L F A * u) < P₀.1 (u ^ 3) := by
      calc P₀.1 (algebraMap L F A * u) = P₀.1 (algebraMap L F A) * P₀.1 u := map_mul _ _ _
        _ ≤ 1 * P₀.1 u := mul_le_mul' (P₀.algebraMap_mem_ring A) le_rfl
        _ = P₀.1 u := one_mul _
        _ < P₀.1 u ^ 3 := by simpa [pow_one] using pow_lt_pow_right₀ h1u (by decide : 1 < 3)
        _ = P₀.1 (u ^ 3) := (map_pow _ _ _).symm
    have hlt2 : P₀.1 (algebraMap L F B) < P₀.1 (u ^ 3) := by
      calc P₀.1 (algebraMap L F B) ≤ 1 := P₀.algebraMap_mem_ring B
        _ < P₀.1 u ^ 3 := one_lt_pow₀ h1u (by decide : 3 ≠ 0)
        _ = P₀.1 (u ^ 3) := (map_pow _ _ _).symm
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at huv
      have h := congrArg P₀.1 huv
      rw [map_zero, P₀.1.map_add_eq_of_lt_left (by rwa [P₀.1.map_add_eq_of_lt_left hlt1]),
        P₀.1.map_add_eq_of_lt_left hlt1] at h
      exact (map_ne_zero P₀.1).mpr (pow_ne_zero 3 hu_ne) h.symm
    have hval : P₀.1 (v ^ 2) = P₀.1 (u ^ 3) := by
      rw [huv, P₀.1.map_add_eq_of_lt_left (by rwa [P₀.1.map_add_eq_of_lt_left hlt1]),
        P₀.1.map_add_eq_of_lt_left hlt1]
    rw [P₀.valuation_eq_exp_neg_ord (pow_ne_zero 2 hv_ne),
      P₀.valuation_eq_exp_neg_ord (pow_ne_zero 3 hu_ne), WithZero.exp_inj] at hval
    have hv2 : P₀.1.ord (v ^ 2) = 2 * P₀.ord v := by rw [P₀.1.ord_pow]; rfl
    have hu3 : P₀.1.ord (u ^ 3) = 3 * P₀.ord u := by rw [P₀.1.ord_pow]; rfl
    change P₀.1.ord (v ^ 2) = _ at hv2
    change P₀.1.ord (u ^ 3) = _ at hu3
    change -P₀.1.ord (v ^ 2) = -P₀.1.ord (u ^ 3) at hval
    omega
  -- Check [F : L(u)] = 2 and L(u, v) = F!
  have hu_pole : poles L u = Dk 2 := by
    ext Q
    by_cases hQP : Q = P₀
    · subst hQP; simp [poles_apply, Dk, hu_ord]
    · have hu_reg : 0 ≤ Q.ord u := by
        apply Q.valuation_le_one_iff.mp
        refine (Q.1.map_add _ _).trans (max_le ?_ (Q.algebraMap_mem_ring _))
        rw [map_mul]
        refine (mul_le_mul' (by
          rw [show (36 : F) = algebraMap L F 36 from (map_ofNat (algebraMap L F) 36).symm]; exact Q.algebraMap_mem_ring 36) ?_).trans_eq (mul_one 1)
        have := ((hmem_iff 2 x).mp hx2).2 Q hQP
        have hx'_reg : Q.1 x' ≤ 1 := by
          change Q.1 (lam • x) ≤ 1
          rw [Algebra.smul_def, map_mul]
          exact (mul_le_mul' (Q.algebraMap_mem_ring lam) (Q.valuation_le_one_iff.mpr this)).trans_eq (mul_one 1)
        exact hx'_reg
      simp [poles_apply, Dk, hQP, hu_reg]
  have hfin2 : Module.finrank L⟮u⟯ F = 2 := by
    have h := Curve.deg_poles_eq_finrank (k := L) (t := u)
    rw [hu_pole, hdeg] at h; exact_mod_cast h.symm
  have htr_u : Transcendental L u := fun ha => by
    have := P₀.ord_eq_zero_of_isAlgebraic ha; omega
  have hv_notin : v ∉ L⟮u⟯ := by
    intro hmem
    have heven : ∀ z ∈ L⟮u⟯, z ≠ 0 → 2 ∣ P₀.ord z := by
      intro z hz hz0
      obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff L z).mp hz
      have hord_poly : ∀ r : Polynomial L, r ≠ 0 → 2 ∣ P₀.ord (Polynomial.aeval u r) := by
        intro r hr0
        have hr_ord : P₀.ord (Polynomial.aeval u r) = -2 * (r.natDegree : ℤ) := by
          have hu_ne : u ≠ 0 := fun hz' => by simp [hz'] at hu_ord
          have h1u : 1 < P₀.1 u := by
            rw [P₀.valuation_eq_exp_neg_ord hu_ne, ← exp_zero, exp_lt_exp, hu_ord]; omega
          have hlead_ne : algebraMap L F (r.coeff r.natDegree) * u ^ r.natDegree ≠ 0 :=
            mul_ne_zero ((map_ne_zero_iff _ (algebraMap L F).injective).mpr
              (Polynomial.leadingCoeff_ne_zero.mpr hr0)) (pow_ne_zero _ hu_ne)
          have hlt : P₀.1 (∑ i ∈ Finset.range r.natDegree, algebraMap L F (r.coeff i) * u ^ i) <
              P₀.1 (algebraMap L F (r.coeff r.natDegree) * u ^ r.natDegree) := by
            refine P₀.1.map_sum_lt ((map_ne_zero P₀.1).mpr hlead_ne) ?_
            intro i hi
            by_cases hci : r.coeff i = 0
            · simp only [hci, map_zero, zero_mul]
              exact zero_lt_iff.mpr (by simpa [map_mul, map_pow] using (map_ne_zero P₀.1).mpr hlead_ne)
            · have hi1 : P₀.1 (algebraMap L F (r.coeff i)) = 1 := P₀.2.2 _ hci
              have hd1 : P₀.1 (algebraMap L F (r.coeff r.natDegree)) = 1 :=
                P₀.2.2 _ (Polynomial.leadingCoeff_ne_zero.mpr hr0)
              rw [map_mul, map_mul, hi1, hd1, one_mul, one_mul, map_pow, map_pow]
              exact pow_lt_pow_right₀ h1u (Finset.mem_range.mp hi)
          have hval : P₀.1 (Polynomial.aeval u r) = P₀.1 (algebraMap L F (r.coeff r.natDegree) * u ^ r.natDegree) := by
            rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
            simp_rw [Algebra.smul_def]
            exact P₀.1.map_add_eq_of_lt_right hlt
          have ha_ne : Polynomial.aeval u r ≠ 0 := fun hz' => by
            rw [hz', map_zero] at hval; exact (map_ne_zero P₀.1).mpr hlead_ne hval.symm
          rw [P₀.valuation_eq_exp_neg_ord ha_ne, P₀.valuation_eq_exp_neg_ord hlead_ne, WithZero.exp_inj] at hval
          have hord_c_ne : algebraMap L F (r.coeff r.natDegree) ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap L F).injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hr0)
          have hthis : P₀.ord (Polynomial.aeval u r) = P₀.ord (algebraMap L F (r.coeff r.natDegree) * u ^ r.natDegree) := by
            omega
          rw [hthis]
          have hmul_ord := P₀.1.ord_mul hord_c_ne (pow_ne_zero r.natDegree hu_ne)
          have hpow_ord := P₀.1.ord_pow u r.natDegree
          have hc_ord := P₀.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap (r.coeff r.natDegree))
          change P₀.ord _ = P₀.ord _ + P₀.ord _ at hmul_ord
          change P₀.ord _ = (r.natDegree : ℤ) * P₀.ord u at hpow_ord
          rw [hmul_ord, hc_ord, zero_add, hpow_ord, hu_ord]; ring
        rw [hr_ord]
        exact ⟨-(r.natDegree : ℤ), by ring⟩
      have hq_ne : Polynomial.aeval u q ≠ 0 := by
        intro hq0
        rw [hq0, div_zero] at hpq
        exact hz0 hpq
      have hp_ne : Polynomial.aeval u p ≠ 0 := by
        intro hp0
        rw [hp0, zero_div] at hpq
        exact hz0 hpq
      have hq0 : q ≠ 0 := fun h0 => hq_ne (by simp [h0])
      have hp0 : p ≠ 0 := fun h0 => hp_ne (by simp [h0])
      rw [hpq]; change 2 ∣ P₀.1.ord (Polynomial.aeval u p / Polynomial.aeval u q)
      rw [P₀.1.ord_div hp_ne hq_ne]
      exact dvd_sub (hord_poly p hp0) (hord_poly q hq0)
    have hv_ne : v ≠ 0 := fun hz => by simp [hz] at hv_ord
    have := heven v hmem hv_ne
    rw [hv_ord] at this
    omega
  have htop : IntermediateField.adjoin L⟮u⟯ ({v} : Set F) = ⊤ := by
    let Lu := L⟮u⟯
    let Luv : IntermediateField Lu F := IntermediateField.adjoin Lu ({v} : Set F)
    have : FiniteDimensional Lu F := Module.finite_of_finrank_pos (by change 0 < Module.finrank L⟮u⟯ F; omega)
    have hgt : 1 < Module.finrank Lu Luv := by
      by_contra hle
      have h1 : Module.finrank Lu Luv = 1 :=
        le_antisymm (not_lt.mp hle) Module.finrank_pos
      have hbot := IntermediateField.finrank_eq_one_iff.mp h1
      have : v ∈ (⊥ : IntermediateField Lu F) := by rw [← hbot]; exact subset_adjoin _ _ (by simp)
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp this
      exact hv_notin (hc ▸ c.property)
    have hmul := Module.finrank_mul_finrank Lu Luv F
    have hpos : 0 < Module.finrank Luv F := Module.finrank_pos
    have h1 : Module.finrank Luv F = 1 := by nlinarith
    exact IntermediateField.finrank_eq_one_iff_eq_top.mp h1
  -- Check 4A^3 + 27B^2 ≠ 0 (else genus = 0!).
  have hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    obtain ⟨r, hAr, hBr⟩ : ∃ r : L, A = -3 * r ^ 2 ∧ B = 2 * r ^ 3 := by
      by_cases hA : A = 0
      · rw [hA] at h0 ⊢
        have hB0 : B = 0 := by
          have h27 : (27 : L) * B ^ 2 = 0 := by linear_combination h0
          simpa using (mul_eq_zero.mp h27).resolve_left (Nat.cast_ne_zero.mpr (by decide))
        exact ⟨0, by ring, by rw [hB0]; ring⟩
      · let r : L := -3 * B / (2 * A)
        have hrA : A = -3 * r ^ 2 := by dsimp only [r]; field_simp [hA]; linear_combination h0
        refine ⟨r, hrA, ?_⟩
        have hh : 2 * A * r = -3 * B := by dsimp only [r]; field_simp [hA]
        linear_combination hh / (3 : L) - (2 * r / (3 : L)) * hrA
    rw [hAr, hBr] at huv
    have hur : u - algebraMap L F r ≠ 0 := sub_algebraMap_ne_zero_of_transcendental htr_u r
    let t : F := v / (u - algebraMap L F r)
    have hut : u = t ^ 2 - algebraMap L F (2 * r) := by
      dsimp only [t]
      simp only [map_mul, map_neg, map_pow, map_ofNat] at huv ⊢
      field_simp [hur]
      linear_combination -huv
    have hvt : v = t * (t ^ 2 - algebraMap L F (3 * r)) := by
      have hh : t * (u - algebraMap L F r) = v := div_mul_cancel₀ v hur
      rw [← hh, hut]; simp only [map_mul, map_ofNat]; ring
    have htr_t : Transcendental L t := fun ha => htr_u (by
      rw [hut]; exact (ha.pow 2).sub (isAlgebraic_algebraMap _))
    have htop_t : L⟮t⟯ = ⊤ := by
      rw [← show L⟮u, v⟯ = ⊤ by rw [← IntermediateField.adjoin_simple_adjoin_simple,
        restrictScalars_eq_top_iff]; exact htop]
      apply le_antisymm
      · apply adjoin_le_iff.mpr; intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact (L⟮u, v⟯).div_mem (subset_adjoin L _ (by simp))
          ((L⟮u, v⟯).sub_mem (subset_adjoin L _ (by simp)) (IntermediateField.algebraMap_mem _ _))
      · apply adjoin_le_iff.mpr; rintro _ (rfl | rfl)
        · rw [hut]; exact (L⟮t⟯).sub_mem (pow_mem (subset_adjoin L _ (by simp)) 2) (IntermediateField.algebraMap_mem _ _)
        · rw [hvt]; exact (L⟮t⟯).mul_mem (subset_adjoin L _ (by simp))
            ((L⟮t⟯).sub_mem (pow_mem (subset_adjoin L _ (by simp)) 2) (IntermediateField.algebraMap_mem _ _))
    have hg0 := genus_eq_zero_of_adjoin_eq_top htr_t htop_t
    omega
  -- Build isomorphism F ≃ₐ[L] Es.toAffine.FunctionField.
  let Es : WeierstrassCurve L := ⟨0, 0, 0, A, B⟩
  have hroot : Es.toAffine.polynomial.eval₂ (Polynomial.aeval (R := L) u).toRingHom v = 0 := by
    simp only [Es, WeierstrassCurve.Affine.polynomial, Polynomial.eval₂_sub, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, map_pow, map_zero,
      Polynomial.aeval_X, Polynomial.aeval_C, zero_mul, add_zero]
    linear_combination huv
  let φ : Es.toAffine.CoordinateRing →ₐ[L] F :=
    AdjoinRoot.liftAlgHom Es.toAffine.polynomial (Polynomial.aeval u) v hroot
  have hφ_inj : Function.Injective φ := by
    let : Module.Finite (Polynomial L) Es.toAffine.CoordinateRing :=
      Module.Finite.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis Es.toAffine)
    let : Algebra.IsIntegral (Polynomial L) Es.toAffine.CoordinateRing :=
      Algebra.IsIntegral.of_finite _ _
    rw [injective_iff_map_eq_zero]
    intro z hz; by_contra hne
    obtain ⟨p, hp0, q, hq⟩ :=
      (Algebra.IsIntegral.isIntegral (R := Polynomial L) z).isAlgebraic.exists_ne_zero_dvd
        (mem_nonZeroDivisors_of_ne_zero hne)
    apply hp0; apply transcendental_iff_injective.mp htr_u
    have hφP : φ (algebraMap (Polynomial L) Es.toAffine.CoordinateRing p) = Polynomial.aeval u p :=
      AdjoinRoot.liftAlgHom_of _ _ _ _ _
    rw [← hφP, hq, map_mul, hz, zero_mul, map_zero]
  let ψ : Es.toAffine.FunctionField →ₐ[L] F := IsFractionRing.liftAlgHom hφ_inj
  have hsurj : Function.Surjective ψ := by
    rw [← AlgHom.fieldRange_eq_top]
    apply top_unique
    rw [← show L⟮u, v⟯ = ⊤ by
      rw [← IntermediateField.adjoin_simple_adjoin_simple, restrictScalars_eq_top_iff]; exact htop]
    apply adjoin_le_iff.mpr
    rintro _ (rfl | rfl)
    · exact ⟨algebraMap _ _ (algebraMap (Polynomial L) _ Polynomial.X),
        (IsFractionRing.lift_algebraMap hφ_inj _).trans
          ((AdjoinRoot.liftAlgHom_of _ _ _ _ _).trans (Polynomial.aeval_X u))⟩
    · exact ⟨algebraMap _ _ (AdjoinRoot.root Es.toAffine.polynomial),
        (IsFractionRing.lift_algebraMap hφ_inj _).trans (AdjoinRoot.liftAlgHom_root _ _ _ _)⟩
  exact ⟨A, B, hdisc, ⟨(AlgEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩).symm⟩⟩

end Conjectures.CenterManuscripts.NodeAlg
