import Mathlib

open scoped BigOperators Matrix

namespace GeoFreeBdy
namespace BlockElim

/-- Entrywise nonnegativity of the inverse of a symmetric positive-definite Z-matrix. -/
lemma inv_nonneg_of_posDef_offDiag_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ)
    (hpd : A.PosDef)
    (hoff : ∀ i j : ι, i ≠ j → A i j ≤ 0)
    (i j : ι) : 0 ≤ A⁻¹ i j := by
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  let b : ι → ℝ := fun k => if k = j then 1 else 0
  let v : ι → ℝ := A⁻¹.mulVec b
  have hAv : A.mulVec v = b := by
    simp only [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  let vp : ι → ℝ := fun k => max (v k) 0
  let vm : ι → ℝ := fun k => max (-v k) 0
  have hv_eq : ∀ k, v k = vp k - vm k := fun k => by
    dsimp [vp, vm]
    by_cases hk : 0 ≤ v k
    · rw [max_eq_left hk, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hvp_nn : ∀ k, 0 ≤ vp k := fun k => le_max_right _ _
  have hvm_nn : ∀ k, 0 ≤ vm k := fun k => le_max_right _ _
  have hdisj : ∀ k, vm k * vp k = 0 := fun k => by
    dsimp [vp, vm]
    by_cases hk : 0 ≤ v k
    · rw [max_eq_right (show -v k ≤ 0 by linarith)]; ring
    · rw [max_eq_right (show v k ≤ 0 by linarith)]; ring
  have hcross : star vm ⬝ᵥ A.mulVec vp ≤ 0 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial]
    refine Finset.sum_nonpos fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_nonpos fun c _ => ?_
    by_cases hac : a = c
    · subst hac
      have h0 : vm a * (A a a * vp a) = A a a * (vm a * vp a) := by ring
      rw [h0, hdisj a, mul_zero]
    · have h1 : vm a * (A a c * vp c) = A a c * (vm a * vp c) := by ring
      rw [h1]
      exact mul_nonpos_of_nonpos_of_nonneg (hoff a c hac) (mul_nonneg (hvm_nn a) (hvp_nn c))
  have hvb_nn : 0 ≤ star vm ⬝ᵥ b := by
    simp only [dotProduct, star_trivial, b]
    refine Finset.sum_nonneg fun k _ => ?_
    split_ifs <;> linarith [hvm_nn k]
  have hvm_quad : star vm ⬝ᵥ A.mulVec vm ≤ 0 := by
    have heq : star vm ⬝ᵥ b = star vm ⬝ᵥ A.mulVec vp - star vm ⬝ᵥ A.mulVec vm := by
      rw [← hAv]
      have hveq : v = vp - vm := funext hv_eq
      rw [hveq, Matrix.mulVec_sub, dotProduct_sub]
    linarith [hcross, hvb_nn, heq]
  have hvm_zero : vm = 0 := by
    by_contra hne
    have hpos := hpd.dotProduct_mulVec_pos hne
    linarith
  have hvi_nn : 0 ≤ v i := by
    have hi : vm i = 0 := congrFun hvm_zero i
    have : max (-v i) 0 = 0 := hi
    linarith [le_max_left (-v i) 0]
  have hv_eq_inv : v i = A⁻¹ i j := by
    simp [v, Matrix.mulVec, dotProduct, b]
  linarith

/-- Symmetric principal submatrix of a positive-definite matrix is positive-definite. -/
lemma posDef_submatrix_subtype {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hpd : A.PosDef) (P : Finset (Fin n)) :
    (A.submatrix (fun i : {k // k ∈ P} => i.1) (fun j : {k // k ∈ P} => j.1)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    have := congrFun (congrFun hpd.1.eq i.1) j.1
    simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using this
  · intro x hx
    let y : Fin n → ℝ := fun k => if hk : k ∈ P then x ⟨k, hk⟩ else 0
    have hy : y ≠ 0 := by
      intro h0
      apply hx
      ext i
      have := congrFun h0 i.1
      simpa [y, i.2] using this
    have hpos := hpd.dotProduct_mulVec_pos hy
    have heq : star x ⬝ᵥ (A.submatrix (fun i : {k // k ∈ P} => i.1) (fun j : {k // k ∈ P} => j.1)).mulVec x =
        star y ⬝ᵥ A.mulVec y := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.submatrix_apply]
      calc ∑ i : {k // k ∈ P}, x i * ∑ j : {k // k ∈ P}, A i.1 j.1 * x j
          = ∑ i ∈ P, y i * ∑ j ∈ P, A i j * y j := by
              rw [← Finset.sum_attach P]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [y, i.2, ↓reduceDIte]; congr 1
              rw [← Finset.sum_attach P]
              refine Finset.sum_congr rfl fun j _ => by simp [j.2]
        _ = ∑ i ∈ P, y i * ∑ j : Fin n, A i j * y j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              congr 1; exact Finset.sum_subset (Finset.subset_univ P) fun k _ hk => by simp [y, hk]
        _ = ∑ i : Fin n, y i * ∑ j : Fin n, A i j * y j :=
              Finset.sum_subset (Finset.subset_univ P) fun k _ hk => by simp [y, hk]
    linarith

/-- MB2 discrete bound: for an optimal integer vector `d` (with all entries nonzero)
    satisfying `L x = d + r`, `0 ≤ r_i ≤ 2 hε g_i`, we have `G_{ii} ≤ 2 hε` and `|x_i - hε| ≤ hε`. -/
theorem mb2_pointwise_bound {n : ℕ}
    (L G : Matrix (Fin n) (Fin n) ℝ)
    (hpd : L.PosDef)
    (hLG : L * G = 1)
    (hGL : G * L = 1)
    (hGsym : G.IsSymm)
    (hoff : ∀ i j : Fin n, i ≠ j → L i j ≤ 0)
    (g r x : Fin n → ℝ)
    (d : Fin n → ℤ)
    (hd_ne : ∀ i : Fin n, d i ≠ 0)
    (hg_pos : ∀ i : Fin n, 0 < g i)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, L i j = g i)
    (hε : ℝ) (_hhε : 0 ≤ hε)
    (hr_nn : ∀ i : Fin n, 0 ≤ r i)
    (hr_hi : ∀ i : Fin n, r i ≤ 2 * hε * g i)
    (heq : ∀ i : Fin n, ∑ j : Fin n, L i j * x j = (d i : ℝ) + r i)
    (hopt : ∀ u : Fin n → ℤ,
      0 ≤ 2 * (∑ i : Fin n, (u i : ℝ) * (x i - hε)) +
          ∑ i : Fin n, ∑ j : Fin n, (u i : ℝ) * G i j * (u j : ℝ)) :
    (∀ i : Fin n, G i i ≤ 2 * hε) ∧ (∀ i : Fin n, |x i - hε| ≤ hε) := by
  by_cases hn : n = 0
  · subst hn; exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hGdiag_pos : ∀ i : Fin n, 0 < G i i := by
    intro i
    have hGpd_quad : 0 < star (fun k => if k = i then (1 : ℝ) else 0) ⬝ᵥ
        G.mulVec (fun k => if k = i then (1 : ℝ) else 0) := by
      have hdet : IsUnit L.det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
      have hGeq : G = L⁻¹ := by
        calc G = L⁻¹ * (L * G) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul L hdet, Matrix.one_mul]
          _ = L⁻¹ := by rw [hLG, Matrix.mul_one]
      let e : Fin n → ℝ := fun k => if k = i then 1 else 0
      let w : Fin n → ℝ := G.mulVec e
      have hw_ne : w ≠ 0 := by
        intro hw0
        have he : L.mulVec w = e := by simp [w, Matrix.mulVec_mulVec, hLG]
        have := congrFun he i
        simp [hw0, e] at this
      have hw_eq : star e ⬝ᵥ G.mulVec e = star w ⬝ᵥ L.mulVec w := by
        rw [show L.mulVec w = e by simp [w, Matrix.mulVec_mulVec, hLG]]
        simp only [dotProduct, star_trivial, w]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hw_eq]
      exact hpd.dotProduct_mulVec_pos hw_ne
    simpa [dotProduct, Matrix.mulVec, star_trivial] using hGpd_quad
  have hlo : ∀ i : Fin n, -(G i i) ≤ 2 * (x i - hε) := by
    intro i
    have h := hopt (fun k => if k = i then 1 else 0)
    simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero] at h
    linarith
  have hhi : ∀ i : Fin n, 2 * (x i - hε) ≤ G i i := by
    intro i
    have h := hopt (fun k => if k = i then -1 else 0)
    have hs1 : ∑ k : Fin n, ((if k = i then (-1 : ℤ) else 0 : ℤ) : ℝ) * (x k - hε) = -(x i - hε) := by
      simp [ite_mul]
    have hs2 : ∑ a : Fin n, ∑ b : Fin n, ((if a = i then (-1 : ℤ) else 0 : ℤ) : ℝ) * G a b *
        ((if b = i then (-1 : ℤ) else 0 : ℤ) : ℝ) = G i i := by
      simp [ite_mul, mul_ite]
    linarith [h, hs1, hs2]
  have hdiff : ∀ i j : Fin n, 2 * (x i - x j) + G i i + G j j - 2 * G i j ≥ 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; linarith
    have h := hopt (fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0))
    have h1 : ∑ k : Fin n, (((if k = i then (1 : ℤ) else 0) - (if k = j then 1 else 0) : ℤ) : ℝ) * (x k - hε) =
        x i - x j := by
      simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul, ite_mul, one_mul,
        zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have h2 : ∑ a : Fin n, ∑ b : Fin n,
        (((if a = i then (1 : ℤ) else 0) - (if a = j then 1 else 0) : ℤ) : ℝ) * G a b *
        (((if b = i then (1 : ℤ) else 0) - (if b = j then 1 else 0) : ℤ) : ℝ) =
        G i i + G j j - 2 * G i j := by
      have hs : ∀ a : Fin n, ∑ b : Fin n, G a b *
          ((if b = i then (1 : ℝ) else 0) - (if b = j then 1 else 0)) = G a i - G a j := fun a => by
        simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      have hGji : G j i = G i j := by
        have := congrFun (congrFun hGsym.eq i) j
        simpa [Matrix.transpose_apply] using this
      simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
      have : ∀ a : Fin n, ∑ b : Fin n,
          ((if a = i then (1 : ℝ) else 0) - (if a = j then 1 else 0)) * G a b *
          ((if b = i then (1 : ℝ) else 0) - (if b = j then 1 else 0)) =
          ((if a = i then (1 : ℝ) else 0) - (if a = j then 1 else 0)) * (G a i - G a j) := fun a => by
        rw [← hs a, Finset.mul_sum]; congr 1; ext b; ring
      simp_rw [this]
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      linarith [hGji]
    linarith [h, h1, h2]
  have hMbound : ∀ i : Fin n, G i i ≤ 2 * hε := by
    obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i => G i i) Finset.univ_nonempty
    set M := G i0 i0
    have hM_ge : ∀ j, G j j ≤ M := fun j => hi0_max j (Finset.mem_univ j)
    suffices hM : M ≤ 2 * hε from fun i => (hM_ge i).trans hM
    by_contra hMgt
    push Not at hMgt
    have hM_plus_x : 2 * hε < M + x i0 := by linarith [hlo i0]
    have hneg_di0 : -(d i0 : ℝ) ≤ 1 - g i0 * (M + x i0) + r i0 := by
      have hLG0 : ∑ j : Fin n, L i0 j * G j i0 = 1 := by
        have := congrFun (congrFun hLG i0) i0
        simpa [Matrix.mul_apply] using this
      have hsum_eq : ∑ j : Fin n, L i0 j * x j =
          g i0 * x i0 + ∑ j : Fin n, L i0 j * (x j - x i0) := by
        have h1 : ∀ j, L i0 j * x j = L i0 j * x i0 + L i0 j * (x j - x i0) := fun j => by ring
        simp_rw [h1]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hrow i0]
      have hterm : ∑ j : Fin n, (-L i0 j) * (x j - x i0) ≤
          ∑ j : Fin n, (-L i0 j) * (M - G j i0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j = i0
        · subst hj; simp [M]
        · refine mul_le_mul_of_nonneg_left ?_ (by linarith [hoff i0 j (Ne.symm hj)])
          have hGji : G j i0 = G i0 j := by
            have := congrFun (congrFun hGsym.eq i0) j
            simpa [Matrix.transpose_apply] using this
          linarith [hdiff i0 j, hM_ge j, hGji]
      have hrhs : ∑ j : Fin n, (-L i0 j) * (M - G j i0) = 1 - g i0 * M := by
        have h1 : ∀ j, (-L i0 j) * (M - G j i0) = -(L i0 j * M) + L i0 j * G j i0 := fun j => by ring
        simp_rw [h1]
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hrow i0, hLG0]
        ring
      have hneg : ∑ j : Fin n, (-L i0 j) * (x j - x i0) = -(∑ j : Fin n, L i0 j * (x j - x i0)) := by
        rw [← Finset.sum_neg_distrib]; congr 1; ext j; ring
      linarith [heq i0, hsum_eq, hterm, hrhs, hneg]
    have hdi0_lt : -(d i0 : ℝ) < 1 := by
      have hg0 := hg_pos i0
      have hr0 := hr_hi i0
      have hmul : g i0 * (2 * hε) < g i0 * (M + x i0) := mul_lt_mul_of_pos_left hM_plus_x hg0
      linarith
    have hdi0_pos : 0 < d i0 := by
      have h1 : -1 < d i0 := by
        have : ((-1 : ℤ) : ℝ) < (d i0 : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have h2 := hd_ne i0
      omega
    -- Positive block P and complement Q
    let P : Finset (Fin n) := Finset.univ.filter (fun i => 0 < d i)
    let Q : Finset (Fin n) := Finset.univ.filter (fun i => d i ≤ 0)
    have hi0P : i0 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi0_pos⟩
    let p := {k : Fin n // k ∈ P}
    let q := {k : Fin n // k ∈ Q}
    let LPP : Matrix p p ℝ := L.submatrix Subtype.val Subtype.val
    let LPQ : Matrix p q ℝ := L.submatrix Subtype.val Subtype.val
    have hLPP_pd : LPP.PosDef := posDef_submatrix_subtype L hpd P
    have hLPP_off : ∀ a b : p, a ≠ b → LPP a b ≤ 0 := fun a b hab =>
      hoff a.1 b.1 (fun h => hab (Subtype.ext h))
    have hLPP_det : IsUnit LPP.det := isUnit_iff_ne_zero.mpr hLPP_pd.det_pos.ne'
    let H0 : Matrix p p ℝ := LPP⁻¹
    have hH0_nn : ∀ a b : p, 0 ≤ H0 a b := fun a b =>
      inv_nonneg_of_posDef_offDiag_nonpos LPP hLPP_pd hLPP_off a b
    have hH0L : H0 * LPP = 1 := Matrix.nonsing_inv_mul LPP hLPP_det
    have hH0_diag_pos : ∀ a : p, 0 < H0 a a := fun a => by
      have h1 := congrFun (congrFun hH0L a) a
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      by_contra hle
      push Not at hle
      have h0 : H0 a a = 0 := le_antisymm hle (hH0_nn a a)
      have hsum : ∑ c : p, H0 a c * LPP c a ≤ 0 := Finset.sum_nonpos fun c _ => by
        by_cases hca : c = a
        · subst hca; rw [h0, zero_mul]
        · exact mul_nonpos_of_nonneg_of_nonpos (hH0_nn a c) (hLPP_off c a hca)
      linarith
    have hsplit : ∀ f : Fin n → ℝ, ∑ j : Fin n, f j = ∑ j : p, f j.1 + ∑ j : q, f j.1 := fun f => by
      have hd : Disjoint P Q := Finset.disjoint_left.mpr fun k hk1 hk2 => by
        have h1 := (Finset.mem_filter.mp hk1).2
        have h2 := (Finset.mem_filter.mp hk2).2
        omega
      have hu : P ∪ Q = Finset.univ := by
        ext k; simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      calc ∑ j : Fin n, f j = ∑ j ∈ P ∪ Q, f j := by rw [hu]
        _ = ∑ j ∈ P, f j + ∑ j ∈ Q, f j := Finset.sum_union hd
        _ = ∑ j : p, f j.1 + ∑ j : q, f j.1 := by
            rw [← Finset.sum_attach P, ← Finset.sum_attach Q]; rfl
    let a0 : p := ⟨i0, hi0P⟩
    -- Matrix H = -H0 * LPQ has nonnegative entries
    let hmat : Matrix p q ℝ := -(H0 * LPQ)
    have hh_nn : ∀ a : p, ∀ j : q, 0 ≤ hmat a j := fun a j => by
      simp only [hmat, Matrix.neg_apply, Matrix.mul_apply, neg_nonneg]
      refine Finset.sum_nonpos fun c _ => ?_
      have hne : c.1 ≠ j.1 := fun heq' => by
        have h1 := (Finset.mem_filter.mp c.2).2
        have h2 := (Finset.mem_filter.mp j.2).2
        rw [heq'] at h1; omega
      exact mul_nonpos_of_nonneg_of_nonpos (hH0_nn a c) (hoff c.1 j.1 hne)
    -- x_P = H0 (d_P + r_P) + hmat * x_Q
    have hxP_eq : x i0 = ∑ c : p, H0 a0 c * ((d c.1 : ℝ) + r c.1) +
        ∑ j : q, hmat a0 j * x j.1 := by
      have h1 : ∀ c : p, ∑ k : p, LPP c k * x k.1 =
          ((d c.1 : ℝ) + r c.1) - ∑ j : q, LPQ c j * x j.1 := fun c => by
        have := heq c.1
        rw [hsplit (fun k => L c.1 k * x k)] at this
        change ∑ k : p, LPP c k * x k.1 + ∑ j : q, LPQ c j * x j.1 = (d c.1 : ℝ) + r c.1 at this
        linarith
      have h2 : ∑ c : p, H0 a0 c * ∑ k : p, LPP c k * x k.1 = x i0 := by
        calc ∑ c : p, H0 a0 c * ∑ k : p, LPP c k * x k.1
            = ∑ k : p, (∑ c : p, H0 a0 c * LPP c k) * x k.1 := by
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                congr 1; ext k; rw [Finset.sum_mul]; congr 1; ext c; ring
          _ = ∑ k : p, (1 : Matrix p p ℝ) a0 k * x k.1 := by
                congr 1; ext k; rw [show ∑ c : p, H0 a0 c * LPP c k = (H0 * LPP) a0 k from rfl, hH0L]
          _ = x i0 := by simp [Matrix.one_apply, a0]
      rw [← h2]
      simp_rw [h1, mul_sub, Finset.sum_sub_distrib]
      rw [sub_eq_add_neg]; congr 1
      rw [← Finset.sum_neg_distrib]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_neg_distrib, Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hmat, Matrix.neg_apply, Matrix.mul_apply, neg_mul, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun c _ => by ring
    -- G_{i0 i0} = H0_{a0 a0} + ∑_j hmat_{a0 j} * G_{j i0}
    have hGP_eq : M = H0 a0 a0 + ∑ j : q, hmat a0 j * G j.1 i0 := by
      have h1 : ∀ c : p, ∑ k : p, LPP c k * G k.1 i0 =
          (if c = a0 then (1 : ℝ) else 0) - ∑ j : q, LPQ c j * G j.1 i0 := fun c => by
        have := congrFun (congrFun hLG c.1) i0
        simp only [Matrix.mul_apply, Matrix.one_apply] at this
        rw [hsplit (fun k => L c.1 k * G k i0)] at this
        change ∑ k : p, LPP c k * G k.1 i0 + ∑ j : q, LPQ c j * G j.1 i0 =
          if c.1 = i0 then (1 : ℝ) else 0 at this
        have hif : (if c.1 = i0 then (1 : ℝ) else 0) = if c = a0 then 1 else 0 := by
          by_cases hc : c = a0
          · subst hc; simp [a0]
          · have hne : c.1 ≠ i0 := fun h => hc (Subtype.ext h)
            simp [hc, hne]
        linarith
      have h2 : ∑ c : p, H0 a0 c * ∑ k : p, LPP c k * G k.1 i0 = M := by
        calc ∑ c : p, H0 a0 c * ∑ k : p, LPP c k * G k.1 i0
            = ∑ k : p, (∑ c : p, H0 a0 c * LPP c k) * G k.1 i0 := by
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                congr 1; ext k; rw [Finset.sum_mul]; congr 1; ext c; ring
          _ = ∑ k : p, (1 : Matrix p p ℝ) a0 k * G k.1 i0 := by
                congr 1; ext k; rw [show ∑ c : p, H0 a0 c * LPP c k = (H0 * LPP) a0 k from rfl, hH0L]
          _ = M := by simp [Matrix.one_apply, a0, M]
      rw [← h2]
      simp_rw [h1, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [sub_eq_add_neg]; congr 1
      rw [← Finset.sum_neg_distrib]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_neg_distrib, Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hmat, Matrix.neg_apply, Matrix.mul_apply, neg_mul, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun c _ => by ring
    -- 1 - ∑_j hmat_{a0 j} = ∑_c H0_{a0 c} * g_c > 0
    have hcoeff_pos : 0 < 1 - ∑ j : q, hmat a0 j := by
      have h1 : ∀ c : p, ∑ k : p, LPP c k = g c.1 - ∑ j : q, LPQ c j := fun c => by
        have := hrow c.1
        rw [hsplit (fun k => L c.1 k)] at this
        change ∑ k : p, LPP c k + ∑ j : q, LPQ c j = g c.1 at this
        linarith
      have h2 : ∑ c : p, H0 a0 c * ∑ k : p, LPP c k = 1 := by
        calc ∑ c : p, H0 a0 c * ∑ k : p, LPP c k
            = ∑ k : p, (∑ c : p, H0 a0 c * LPP c k) := by
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          _ = ∑ k : p, (1 : Matrix p p ℝ) a0 k := by
                congr 1; ext k; rw [show ∑ c : p, H0 a0 c * LPP c k = (H0 * LPP) a0 k from rfl, hH0L]
          _ = 1 := by simp [Matrix.one_apply]
      have heq_sum : 1 - ∑ j : q, hmat a0 j = ∑ c : p, H0 a0 c * g c.1 := by
        have : ∑ c : p, H0 a0 c * g c.1 = ∑ c : p, H0 a0 c * ∑ k : p, LPP c k +
            ∑ c : p, H0 a0 c * ∑ j : q, LPQ c j := by
          rw [← Finset.sum_add_distrib]; congr 1; ext c; rw [← mul_add, h1 c]; ring
        rw [this, h2]
        have : ∑ j : q, hmat a0 j = -(∑ c : p, H0 a0 c * ∑ j : q, LPQ c j) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          simp only [hmat, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_neg_distrib]
        linarith
      rw [heq_sum]
      calc 0 < H0 a0 a0 * g a0.1 := mul_pos (hH0_diag_pos a0) (hg_pos a0.1)
        _ ≤ ∑ c : p, H0 a0 c * g c.1 :=
            Finset.single_le_sum (fun c _ => mul_nonneg (hH0_nn a0 c) (hg_pos c.1).le) (Finset.mem_univ a0)
    -- Lower bound on ∑_c H0_{a0 c} * (d_c + r_c)
    have hH0dr : H0 a0 a0 ≤ ∑ c : p, H0 a0 c * ((d c.1 : ℝ) + r c.1) := by
      have hterm_ge : ∀ c : p, H0 a0 c ≤ H0 a0 c * ((d c.1 : ℝ) + r c.1) := fun c => by
        have hdc : (1 : ℝ) ≤ (d c.1 : ℝ) := by
          have : (1 : ℤ) ≤ d c.1 := (Finset.mem_filter.mp c.2).2
          exact_mod_cast this
        exact le_mul_of_one_le_right (hH0_nn a0 c) (by linarith [hr_nn c.1])
      exact (Finset.single_le_sum (fun c _ => hH0_nn a0 c) (Finset.mem_univ a0)).trans
        (Finset.sum_le_sum fun c _ => hterm_ge c)
    -- Lower bound on x_j - G_{j i0} for j ∈ Q
    have hq_lb : ∑ j : q, hmat a0 j * (x i0 - M) ≤ ∑ j : q, hmat a0 j * (x j.1 - G j.1 i0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hh_nn a0 j)
      have hGji : G j.1 i0 = G i0 j.1 := by
        have := congrFun (congrFun hGsym.eq i0) j.1
        simpa [Matrix.transpose_apply] using this
      linarith [hdiff j.1 i0, hM_ge j.1, hGji]
    have hx_ge_M : M ≤ x i0 := by
      have hstep : M + (∑ j : q, hmat a0 j) * (x i0 - M) ≤ x i0 := by
        have hsum_sub : ∑ j : q, hmat a0 j * (x j.1 - G j.1 i0) =
            ∑ j : q, hmat a0 j * x j.1 - ∑ j : q, hmat a0 j * G j.1 i0 := by
          simp_rw [mul_sub]; exact Finset.sum_sub_distrib _ _
        have hfac : ∑ j : q, hmat a0 j * (x i0 - M) = (∑ j : q, hmat a0 j) * (x i0 - M) :=
          (Finset.sum_mul _ _ _).symm
        linarith [hxP_eq, hGP_eq, hH0dr, hq_lb, hsum_sub, hfac]
      have hmul : 0 ≤ (1 - ∑ j : q, hmat a0 j) * (x i0 - M) := by linarith
      have : 0 ≤ x i0 - M := nonneg_of_mul_nonneg_right hmul hcoeff_pos
      linarith
    linarith [hhi i0]
  refine ⟨hMbound, fun i => ?_⟩
  have h1 := hlo i
  have h2 := hhi i
  have h3 := hMbound i
  rw [abs_le]; constructor <;> linarith

/-- MB3/MK5 discrete contradiction: on a cluster `S` where `∑_{i ∈ S} d_i ≤ -1`, `x_i ≈ 0`,
    `G_{ii0} ≈ M ≈ 2 h`, cross-boundary weights are tiny, and `0 ≤ r_i ≤ hε g_i`,
    we derive `1 ≤ -∑_{i ∈ S} d_i < 1`. -/
theorem mb3_cluster_contradiction {n : ℕ}
    (L G : Matrix (Fin n) (Fin n) ℝ)
    (hLsym : L.IsSymm)
    (hLG : L * G = 1)
    (hGsym : G.IsSymm)
    (hoff : ∀ i j : Fin n, i ≠ j → L i j ≤ 0)
    (g r x : Fin n → ℝ)
    (d : Fin n → ℤ)
    (hg_nn : ∀ i : Fin n, 0 ≤ g i)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, L i j = g i)
    (hε : ℝ)
    (hr_hi : ∀ i : Fin n, r i ≤ hε * g i)
    (heq : ∀ i : Fin n, ∑ j : Fin n, L i j * x j = (d i : ℝ) + r i)
    (hdiff : ∀ i j : Fin n, 2 * (x i - x j) + G i i + G j j - 2 * G i j ≥ 0)
    (S : Finset (Fin n)) (i0 : Fin n) (hi0 : i0 ∈ S)
    (hd_sum : ∑ i ∈ S, d i ≤ -1)
    (M : ℝ) (hM_ge : ∀ j : Fin n, G j j ≤ M)
    (η : ℝ)
    (hx_small : ∀ i ∈ S, |x i| ≤ η)
    (hG_i0 : ∀ i ∈ S, M - η ≤ G i i0)
    (hgap : 3 * η * (∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j)) < (M - hε - 2 * η) * (∑ i ∈ S, g i)) :
    False := by
  have hd_real : (1 : ℝ) ≤ -(∑ i ∈ S, (d i : ℝ)) := by
    have : (∑ i ∈ S, (d i : ℝ)) ≤ -1 := by exact_mod_cast hd_sum
    linarith
  have h1 : -(∑ i ∈ S, (d i : ℝ)) =
      ∑ i ∈ S, r i - ∑ i ∈ S, g i * x i + ∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j) * (x j - x i) := by
    have heqi : ∀ i : Fin n, -(d i : ℝ) =
        r i - g i * x i - ∑ j : Fin n, L i j * (x j - x i) := fun i => by
      have hs : ∑ j : Fin n, L i j * x j = g i * x i + ∑ j : Fin n, L i j * (x j - x i) := by
        have h' : ∀ j, L i j * x j = L i j * x i + L i j * (x j - x i) := fun j => by ring
        simp_rw [h']; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hrow i]
      linarith [heq i, hs]
    have hswap : ∑ i ∈ S, ∑ j ∈ S, L i j * (x j - x i) = 0 := by
      have hne : ∑ i ∈ S, ∑ j ∈ S, L i j * (x j - x i) = -(∑ i ∈ S, ∑ j ∈ S, L i j * (x j - x i)) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hLji : L j i = L i j := by
          have := congrFun (congrFun hLsym.eq i) j
          simpa [Matrix.transpose_apply] using this
        rw [hLji]; ring
      linarith
    have hsplitS : ∀ i : Fin n, ∑ j : Fin n, L i j * (x j - x i) =
        ∑ j ∈ S, L i j * (x j - x i) + ∑ j ∈ Sᶜ, L i j * (x j - x i) := fun i => by
      rw [← Finset.sum_union (disjoint_compl_right (a := S)), Finset.union_compl]
    rw [← Finset.sum_neg_distrib]
    simp_rw [heqi, Finset.sum_sub_distrib, hsplitS, Finset.sum_add_distrib, hswap, zero_add]
    have hnegc : -(∑ i ∈ S, ∑ j ∈ Sᶜ, L i j * (x j - x i)) =
        ∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j) * (x j - x i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  set gS := ∑ i ∈ S, g i
  set Ccross := ∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j)
  have hterm_r : ∑ i ∈ S, r i ≤ hε * gS := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hr_hi i
  have hterm_gx : -(∑ i ∈ S, g i * x i) ≤ η * gS := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hxi : -x i ≤ η := by linarith [(abs_le.mp (hx_small i hi)).1]
    have := mul_le_mul_of_nonneg_left hxi (hg_nn i)
    linarith
  have hterm_c : ∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j) * (x j - x i) ≤
      2 * η * Ccross + ∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j) * (M - G j i0) := by
    have hstep1 : ∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j) * (x j - x i) ≤
        ∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j) * (2 * η + (M - G j i0)) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      have hij : i ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hi)
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [hoff i j hij])
      have hGji0 : G i0 j = G j i0 := by
        have := congrFun (congrFun hGsym.eq j) i0
        simpa [Matrix.transpose_apply] using this
      have hd' := hdiff i0 j
      linarith [hM_ge i0, hM_ge j, hGji0, (abs_le.mp (hx_small i hi)).1, (abs_le.mp (hx_small i0 hi0)).2]
    refine hstep1.trans_eq ?_
    have hrew : ∀ i j, (-L i j) * (2 * η + (M - G j i0)) =
        2 * η * (-L i j) + (-L i j) * (M - G j i0) := fun i j => by ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have htot : ∑ i ∈ S, ∑ j : Fin n, (-L i j) * (M - G j i0) = 1 - M * gS := by
    have hi_eq : ∀ i : Fin n, ∑ j : Fin n, (-L i j) * (M - G j i0) =
        (if i = i0 then (1 : ℝ) else 0) - M * g i := fun i => by
      have hrew : ∀ j, (-L i j) * (M - G j i0) = L i j * G j i0 - M * L i j := fun j => by ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow i]
      have hLG_eq := congrFun (congrFun hLG i) i0
      simp only [Matrix.mul_apply, Matrix.one_apply] at hLG_eq
      rw [hLG_eq]
    simp_rw [hi_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [hi0, gS]
  have hSS_ub : ∑ i ∈ S, ∑ j ∈ S, L i j * (M - G j i0) ≤ η * gS + η * Ccross := by
    rw [Finset.sum_comm]
    have hcol : ∀ j : Fin n, ∑ i ∈ S, L i j = g j + ∑ i ∈ Sᶜ, (-L j i) := fun j => by
      have hL_sum : ∑ i : Fin n, L i j = g j := by
        rw [← hrow j]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := congrFun (congrFun hLsym.eq j) i
        simpa [Matrix.transpose_apply] using this
      have hspL := (Finset.sum_union (disjoint_compl_right (a := S)) (f := fun i => L i j)).symm
      rw [Finset.union_compl] at hspL
      rw [← hspL] at hL_sum
      have hneg : ∑ i ∈ Sᶜ, (-L j i) = -(∑ i ∈ Sᶜ, L i j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := congrFun (congrFun hLsym.eq i) j
        simpa [Matrix.transpose_apply] using congrArg Neg.neg this
      linarith
    have hstep : ∑ j ∈ S, ∑ i ∈ S, L i j * (M - G j i0) ≤
        ∑ j ∈ S, (g j + ∑ i ∈ Sᶜ, (-L j i)) * η := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← Finset.sum_mul, hcol j]
      have hcol_nn : 0 ≤ g j + ∑ i ∈ Sᶜ, (-L j i) := by
        have h1 : 0 ≤ ∑ i ∈ Sᶜ, (-L j i) := Finset.sum_nonneg fun i hi => by
          have hji : j ≠ i := fun h => (Finset.mem_compl.mp hi) (h ▸ hj)
          linarith [hoff j i hji]
        linarith [hg_nn j]
      exact mul_le_mul_of_nonneg_left (by linarith [hG_i0 j hj]) hcol_nn
    refine hstep.trans_eq ?_
    have hsum_add : ∑ j ∈ S, (g j + ∑ i ∈ Sᶜ, (-L j i)) * η =
        (∑ j ∈ S, g j) * η + (∑ j ∈ S, ∑ i ∈ Sᶜ, (-L j i)) * η := by
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [hsum_add]; ring
  have hSc_eq : ∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j) * (M - G j i0) =
      (1 - M * gS) + ∑ i ∈ S, ∑ j ∈ S, L i j * (M - G j i0) := by
    have hsp : ∀ i : Fin n, ∑ j : Fin n, (-L i j) * (M - G j i0) =
        ∑ j ∈ S, (-L i j) * (M - G j i0) + ∑ j ∈ Sᶜ, (-L i j) * (M - G j i0) := fun i => by
      rw [← Finset.sum_union (disjoint_compl_right (a := S)), Finset.union_compl]
    have hneg : ∑ i ∈ S, ∑ j ∈ S, (-L i j) * (M - G j i0) =
        -(∑ i ∈ S, ∑ j ∈ S, L i j * (M - G j i0)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsp, Finset.sum_add_distrib] at htot
    linarith [htot, hneg]
  linarith [hd_real, h1, hterm_r, hterm_gx, hterm_c, hSc_eq, hSS_ub, hgap]

end BlockElim
end GeoFreeBdy
