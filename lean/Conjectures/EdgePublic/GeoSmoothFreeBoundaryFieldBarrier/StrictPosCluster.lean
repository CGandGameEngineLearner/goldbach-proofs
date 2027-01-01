import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.BlockElim
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedX
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXBasis
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXTrunc
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXRowSum
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosAvg
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProj

open MeasureTheory Filter Topology BigOperators Matrix
open scoped Classical

namespace GeoFreeBdy
namespace StrictPos

open EL BlockElim WeightedX IntProj

/-- `ε`-relaxed version of `BlockElim.mb3_cluster_contradiction`: allows
    `2 * (x i - x j) + G i i + G j j - 2 * G i j ≥ -δ`. -/
theorem mb3_cluster_contradiction_eps {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L G : Matrix ι ι ℝ)
    (hLsym : L.IsSymm) (hLG : L * G = 1) (hGsym : G.IsSymm)
    (hoff : ∀ i j : ι, i ≠ j → L i j ≤ 0)
    (g r x : ι → ℝ) (d : ι → ℤ)
    (hg_nn : ∀ i : ι, 0 ≤ g i)
    (hrow : ∀ i : ι, ∑ j : ι, L i j = g i)
    (hε δ : ℝ)
    (hr_hi : ∀ i : ι, r i ≤ hε * g i)
    (heq : ∀ i : ι, ∑ j : ι, L i j * x j = (d i : ℝ) + r i)
    (hdiff : ∀ i j : ι, 2 * (x i - x j) + G i i + G j j - 2 * G i j ≥ -δ)
    (S : Finset ι) (i0 : ι) (hi0 : i0 ∈ S)
    (hd_sum : ∑ i ∈ S, d i ≤ -1)
    (M : ℝ) (hM_ge : ∀ j : ι, G j j ≤ M)
    (η : ℝ)
    (hx_small : ∀ i ∈ S, |x i| ≤ η)
    (hG_i0 : ∀ i ∈ S, M - η ≤ G i i0)
    (hgap : (3 * η + δ / 2) * (∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j)) < (M - hε - 2 * η) * (∑ i ∈ S, g i)) :
    False := by
  have hd_real : (1 : ℝ) ≤ -(∑ i ∈ S, (d i : ℝ)) := by
    have : (∑ i ∈ S, (d i : ℝ)) ≤ -1 := by exact_mod_cast hd_sum
    linarith
  have h1 : -(∑ i ∈ S, (d i : ℝ)) =
      ∑ i ∈ S, r i - ∑ i ∈ S, g i * x i + ∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j) * (x j - x i) := by
    have heqi : ∀ i : ι, -(d i : ℝ) = r i - g i * x i - ∑ j : ι, L i j * (x j - x i) := fun i => by
      have hs : ∑ j : ι, L i j * x j = g i * x i + ∑ j : ι, L i j * (x j - x i) := by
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
          have := congrFun (congrFun hLsym.eq i) j; simpa [Matrix.transpose_apply] using this
        rw [hLji]; ring
      linarith
    have hsplitS : ∀ i : ι, ∑ j : ι, L i j * (x j - x i) =
        ∑ j ∈ S, L i j * (x j - x i) + ∑ j ∈ Sᶜ, L i j * (x j - x i) := fun i => by
      rw [← Finset.sum_union (disjoint_compl_right (a := S)), Finset.union_compl]
    rw [← Finset.sum_neg_distrib]
    simp_rw [heqi, Finset.sum_sub_distrib, hsplitS, Finset.sum_add_distrib, hswap, zero_add]
    have hnegc : -(∑ i ∈ S, ∑ j ∈ Sᶜ, L i j * (x j - x i)) =
        ∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j) * (x j - x i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  set gS := ∑ i ∈ S, g i
  set Ccross := ∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j)
  have hterm_r : ∑ i ∈ S, r i ≤ hε * gS := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hr_hi i
  have hterm_gx : -(∑ i ∈ S, g i * x i) ≤ η * gS := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hxi : -x i ≤ η := by linarith [(abs_le.mp (hx_small i hi)).1]
    linarith [mul_le_mul_of_nonneg_left hxi (hg_nn i)]
  have hterm_c : ∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j) * (x j - x i) ≤
      (2 * η + δ / 2) * Ccross + ∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j) * (M - G j i0) := by
    have hstep1 : ∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j) * (x j - x i) ≤
        ∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j) * ((2 * η + δ / 2) + (M - G j i0)) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      have hij : i ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hi)
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [hoff i j hij])
      have hGji0 : G i0 j = G j i0 := by
        have := congrFun (congrFun hGsym.eq j) i0; simpa [Matrix.transpose_apply] using this
      linarith [hdiff i0 j, hM_ge i0, hM_ge j, hGji0,
        (abs_le.mp (hx_small i hi)).1, (abs_le.mp (hx_small i0 hi0)).2]
    refine hstep1.trans_eq ?_
    have hrew : ∀ i j, (-L i j) * ((2 * η + δ / 2) + (M - G j i0)) =
        (2 * η + δ / 2) * (-L i j) + (-L i j) * (M - G j i0) := fun i j => by ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have htot : ∑ i ∈ S, ∑ j : ι, (-L i j) * (M - G j i0) = 1 - M * gS := by
    have hi_eq : ∀ i : ι, ∑ j : ι, (-L i j) * (M - G j i0) =
        (if i = i0 then (1 : ℝ) else 0) - M * g i := fun i => by
      have hrew : ∀ j, (-L i j) * (M - G j i0) = L i j * G j i0 - M * L i j := fun j => by ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow i]
      have hLG_eq := congrFun (congrFun hLG i) i0
      simp only [Matrix.mul_apply, Matrix.one_apply] at hLG_eq
      rw [hLG_eq]
    simp_rw [hi_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [hi0, gS]
  have hSS_ub : ∑ i ∈ S, ∑ j ∈ S, L i j * (M - G j i0) ≤ η * gS + η * Ccross := by
    rw [Finset.sum_comm]
    have hcol : ∀ j : ι, ∑ i ∈ S, L i j = g j + ∑ i ∈ Sᶜ, (-L j i) := fun j => by
      have hL_sum : ∑ i : ι, L i j = g j := by
        rw [← hrow j]; refine Finset.sum_congr rfl fun i _ => ?_
        have := congrFun (congrFun hLsym.eq j) i; simpa [Matrix.transpose_apply] using this
      have hspL := (Finset.sum_union (disjoint_compl_right (a := S)) (f := fun i => L i j)).symm
      rw [Finset.union_compl] at hspL; rw [← hspL] at hL_sum
      have hneg : ∑ i ∈ Sᶜ, (-L j i) = -(∑ i ∈ Sᶜ, L i j) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        have := congrFun (congrFun hLsym.eq i) j; simpa [Matrix.transpose_apply] using congrArg Neg.neg this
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
      simp_rw [add_mul]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [hsum_add]; ring
  have hSc_eq : ∑ i ∈ S, ∑ j ∈ Sᶜ, (-L i j) * (M - G j i0) =
      (1 - M * gS) + ∑ i ∈ S, ∑ j ∈ S, L i j * (M - G j i0) := by
    have hsp : ∀ i : ι, ∑ j : ι, (-L i j) * (M - G j i0) =
        ∑ j ∈ S, (-L i j) * (M - G j i0) + ∑ j ∈ Sᶜ, (-L i j) * (M - G j i0) := fun i => by
      rw [← Finset.sum_union (disjoint_compl_right (a := S)), Finset.union_compl]
    have hneg : ∑ i ∈ S, ∑ j ∈ S, (-L i j) * (M - G j i0) =
        -(∑ i ∈ S, ∑ j ∈ S, L i j * (M - G j i0)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsp, Finset.sum_add_distrib] at htot; linarith [htot, hneg]
  linarith [hd_real, h1, hterm_r, hterm_gx, hterm_c, hSc_eq, hSS_ub, hgap]

/-- Pure-matrix Schur complement reduction of a symmetric positive-definite Z-matrix `L` (`G = L⁻¹`)
    to a subset `A : Finset ι`. -/
private lemma schur_complement_zmatrix {N : ℕ}
    (L G : Matrix (Fin N) (Fin N) ℝ) (hLpd : L.PosDef) (hLsym : L.IsSymm) (hGsym : G.IsSymm)
    (hLG : L * G = 1) (hhoff : ∀ i j : Fin N, i ≠ j → L i j ≤ 0)
    (g r x : Fin N → ℝ) (d : Fin N → ℤ)
    (hg_pos : ∀ i : Fin N, 0 < g i) (hrow : ∀ i : Fin N, ∑ j : Fin N, L i j = g i)
    (hε : ℝ) (hr_hi : ∀ i : Fin N, r i ≤ hε * g i)
    (heq : ∀ i : Fin N, ∑ j : Fin N, L i j * x j = (d i : ℝ) + r i)
    (A : Finset (Fin N)) (hdB : ∀ j : Fin N, j ∉ A → d j = 0)
    (S_A : Finset {j : Fin N // j ∈ A}) :
    let B : Finset (Fin N) := Aᶜ
    let α := {j : Fin N // j ∈ A}
    let β := {j : Fin N // j ∈ B}
    let L_BB : Matrix β β ℝ := L.submatrix Subtype.val Subtype.val
    let L_BA : Matrix β α ℝ := L.submatrix Subtype.val Subtype.val
    let L_AB : Matrix α β ℝ := L.submatrix Subtype.val Subtype.val
    let L_AA : Matrix α α ℝ := L.submatrix Subtype.val Subtype.val
    let L_s : Matrix α α ℝ := L_AA - L_AB * L_BB⁻¹ * L_BA
    let G_AA : Matrix α α ℝ := G.submatrix Subtype.val Subtype.val
    let W_mat : Matrix α β ℝ := -(L_AB * L_BB⁻¹)
    let g_s : α → ℝ := fun a => g a.1 + ∑ b : β, W_mat a b * g b.1
    let r_s : α → ℝ := fun a => r a.1 + ∑ b : β, W_mat a b * r b.1
    let vB : β → ℝ := fun p => ∑ b : β, L_BB⁻¹ p b * (∑ a ∈ S_A, (-L_BA b a))
    let u_vec : Fin N → ℝ := fun j => if h : j ∈ A then (if (⟨j, h⟩ : α) ∈ S_A then 1 else 0) else vB ⟨j, Finset.mem_compl.mpr h⟩
    L_s * G_AA = 1 ∧ L_s.IsSymm ∧ G_AA.IsSymm ∧
    (∀ a a' : α, a ≠ a' → L_s a a' ≤ 0) ∧
    (∀ a : α, ∑ a' : α, L_s a a' = g_s a) ∧
    (∀ a : α, 0 ≤ g_s a) ∧
    (∀ a : α, r_s a ≤ hε * g_s a) ∧
    (∀ a : α, ∑ a' : α, L_s a a' * x a'.1 = (d a.1 : ℝ) + r_s a) ∧
    (∀ j : Fin N, 0 ≤ u_vec j) ∧
    (∀ b : β, ∑ j : Fin N, L b.1 j * u_vec j = 0) ∧
    (∑ i : Fin N, u_vec i * ∑ j : Fin N, L i j * u_vec j = ∑ a ∈ S_A, ∑ a' ∈ S_A, L_s a a') ∧
    (∑ a ∈ S_A, g_s a = ∑ j : Fin N, u_vec j * g j) := by
  intro B α β L_BB L_BA L_AB L_AA L_s G_AA W_mat g_s r_s vB u_vec
  let G_BA : Matrix β α ℝ := G.submatrix Subtype.val Subtype.val
  have hLBB_pd : L_BB.PosDef := posDef_submatrix_subtype L hLpd B
  have hLBB_det : IsUnit L_BB.det := isUnit_iff_ne_zero.mpr hLBB_pd.det_pos.ne'
  have hLBB_inv_nn : ∀ p q : β, 0 ≤ L_BB⁻¹ p q :=
    inv_nonneg_of_posDef_offDiag_nonpos L_BB hLBB_pd fun p q hpq =>
      hhoff p.1 q.1 fun h => hpq (Subtype.ext h)
  have hLBB_sym : L_BB.IsSymm := by
    ext p q; have := congrFun (congrFun hLsym.eq p.1) q.1
    simpa [Matrix.transpose_apply, L_BB] using this
  have hLBB_inv_sym : L_BB⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hLBB_sym.eq]
  have hsplit_AB : ∀ (f : Fin N → ℝ), ∑ j : Fin N, f j = ∑ a : α, f a.1 + ∑ b : β, f b.1 := fun f => by
    have h1 : ∑ j : Fin N, f j = ∑ j ∈ A, f j + ∑ j ∈ B, f j := by
      rw [← Finset.sum_union (disjoint_compl_right (a := A)), Finset.union_compl]
    rw [h1, ← Finset.sum_coe_sort A f, ← Finset.sum_coe_sort B f]
  have hL_sym_pt : ∀ i j : Fin N, L j i = L i j := fun i j => by
    have := congrFun (congrFun hLsym.eq i) j; simpa [Matrix.transpose_apply] using this
  have hinv_sym_pt : ∀ p q : β, L_BB⁻¹ q p = L_BB⁻¹ p q := fun p q => by
    have := congrFun (congrFun hLBB_inv_sym.eq p) q; simpa [Matrix.transpose_apply] using this
  have hAB_off : ∀ (a : α) (b : β), L_AB a b ≤ 0 := fun a b =>
    hhoff a.1 b.1 fun h => (Finset.mem_compl.mp b.2) (h ▸ a.2)
  have hBA_off : ∀ (b : β) (a : α), L_BA b a ≤ 0 := fun b a =>
    hhoff b.1 a.1 fun h => (Finset.mem_compl.mp b.2) (h ▸ a.2)
  have hLs_GAA : L_s * G_AA = 1 := by
    have h1 : ∀ a a' : α, ∑ k : α, L_AA a k * G_AA k a' + ∑ b : β, L_AB a b * G_BA b a' = if a = a' then 1 else 0 := fun a a' => by
      have h := congrFun (congrFun hLG a.1) a'.1
      simp only [Matrix.mul_apply, Matrix.one_apply] at h
      rw [hsplit_AB] at h
      have heq_ite : (a.1 = a'.1) ↔ (a = a') := Subtype.ext_iff.symm
      rw [show (if a.1 = a'.1 then (1 : ℝ) else 0) = if a = a' then 1 else 0 by
        by_cases h' : a = a'
        · subst h'; simp
        · rw [ite_eq_right h', ite_eq_right (fun h'' => h' (Subtype.ext h''))]] at h
      exact h
    have h2 : ∀ (b : β) (a' : α), ∑ k : α, L_BA b k * G_AA k a' + ∑ b' : β, L_BB b b' * G_BA b' a' = 0 := fun b a' => by
      have h := congrFun (congrFun hLG b.1) a'.1
      have hne : b.1 ≠ a'.1 := fun heq => (Finset.mem_compl.mp b.2) (heq ▸ a'.2)
      simp only [Matrix.mul_apply, Matrix.one_apply, hne, ↓reduceIte] at h
      rw [hsplit_AB] at h
      exact h
    have hGBA : L_BB⁻¹ * (L_BA * G_AA) = -G_BA := by
      have hmat : L_BA * G_AA = -(L_BB * G_BA) := by
        ext b a'; simp only [Matrix.mul_apply, Matrix.neg_apply]; linarith [h2 b a']
      rw [hmat, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul L_BB hLBB_det, Matrix.one_mul]
    ext a a'
    have hsub : (L_s * G_AA) a a' = (L_AA * G_AA) a a' - (L_AB * (L_BB⁻¹ * (L_BA * G_AA))) a a' := by
      simp only [L_s, Matrix.sub_mul, Matrix.sub_apply, Matrix.mul_assoc]
    rw [hsub, hGBA, Matrix.mul_neg, Matrix.neg_apply, sub_neg_eq_add]
    exact h1 a a'
  have hLs_sym : L_s.IsSymm := by
    ext a a'
    simp only [Matrix.transpose_apply, L_s, Matrix.sub_apply]
    have hAA : L_AA a' a = L_AA a a' := hL_sym_pt a.1 a'.1
    have hP : (L_AB * L_BB⁻¹ * L_BA) a' a = (L_AB * L_BB⁻¹ * L_BA) a a' := by
      simp only [Matrix.mul_apply]
      calc ∑ b2 : β, (∑ b1 : β, L_AB a' b1 * L_BB⁻¹ b1 b2) * L_BA b2 a
          = ∑ b2 : β, ∑ b1 : β, L_AB a' b1 * L_BB⁻¹ b1 b2 * L_BA b2 a :=
              Finset.sum_congr rfl fun b2 _ => Finset.sum_mul _ _ _
        _ = ∑ b1 : β, ∑ b2 : β, L_AB a b2 * L_BB⁻¹ b2 b1 * L_BA b1 a' := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
              have h1 : L_AB a' b1 = L_BA b1 a' := hL_sym_pt b1.1 a'.1
              have h2 : L_BA b2 a = L_AB a b2 := hL_sym_pt a.1 b2.1
              have h3 : L_BB⁻¹ b1 b2 = L_BB⁻¹ b2 b1 := hinv_sym_pt b2 b1
              rw [h1, h2, h3]; ring
        _ = ∑ b1 : β, (∑ b2 : β, L_AB a b2 * L_BB⁻¹ b2 b1) * L_BA b1 a' :=
              Finset.sum_congr rfl fun b1 _ => (Finset.sum_mul _ _ _).symm
    rw [hAA, hP]
  have hGAA_sym : G_AA.IsSymm := by
    ext a a'; have := congrFun (congrFun hGsym.eq a.1) a'.1
    simpa [Matrix.transpose_apply, G_AA] using this
  have hLs_off : ∀ a a' : α, a ≠ a' → L_s a a' ≤ 0 := fun a a' haa' => by
    have hneg_prod : 0 ≤ (L_AB * L_BB⁻¹ * L_BA) a a' := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_nonneg fun b2 _ => ?_
      have hs : ∑ b1 : β, L_AB a b1 * L_BB⁻¹ b1 b2 ≤ 0 :=
        Finset.sum_nonpos fun b1 _ => mul_nonpos_of_nonpos_of_nonneg (hAB_off a b1) (hLBB_inv_nn b1 b2)
      exact mul_nonneg_of_nonpos_of_nonpos hs (hBA_off b2 a')
    have hAA_off : L_AA a a' ≤ 0 := hhoff a.1 a'.1 fun h => haa' (Subtype.ext h)
    change L_AA a a' - (L_AB * L_BB⁻¹ * L_BA) a a' ≤ 0; linarith
  have hW_nn : ∀ (a : α) (b : β), 0 ≤ W_mat a b := fun a b => by
    change 0 ≤ -(L_AB * L_BB⁻¹) a b; rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_nonneg fun p _ => by linarith [mul_nonpos_of_nonpos_of_nonneg (hAB_off a p) (hLBB_inv_nn p b)]
  have hW_eq : ∀ (a : α) (b : β), W_mat a b = -((L_AB * L_BB⁻¹) a b) := fun _ _ => rfl
  have hrow_s : ∀ a : α, ∑ a' : α, L_s a a' = g_s a := fun a => by
    have h1 : ∑ a' : α, L_AA a a' + ∑ b : β, L_AB a b = g a.1 :=
      (hsplit_AB (fun j => L a.1 j)).symm.trans (hrow a.1)
    have h2 : ∀ p : β, ∑ a' : α, L_BA p a' + ∑ b : β, L_BB p b = g p.1 := fun p =>
      (hsplit_AB (fun j => L p.1 j)).symm.trans (hrow p.1)
    have h3 : -(∑ a' : α, (L_AB * L_BB⁻¹ * L_BA) a a') = ∑ b : β, W_mat a b * ∑ a' : α, L_BA b a' := by
      rw [show (∑ a' : α, (L_AB * L_BB⁻¹ * L_BA) a a') = ∑ a' : α, ∑ b : β, (L_AB * L_BB⁻¹) a b * L_BA b a' from rfl,
          Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum, hW_eq a b]; ring
    have h4 : ∑ b : β, W_mat a b * ∑ p : β, L_BB b p = -∑ p : β, L_AB a p := by
      have hw : ∀ b : β, W_mat a b * ∑ p : β, L_BB b p = -((L_AB * L_BB⁻¹) a b * ∑ p : β, L_BB b p) :=
        fun b => by rw [hW_eq a b]; ring
      simp_rw [hw]; rw [Finset.sum_neg_distrib]; congr 1
      calc ∑ b : β, (L_AB * L_BB⁻¹) a b * ∑ p : β, L_BB b p
          = ∑ p : β, ∑ b : β, (L_AB * L_BB⁻¹) a b * L_BB b p := by
              simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ = ∑ p : β, ((L_AB * L_BB⁻¹) * L_BB) a p := rfl
        _ = ∑ p : β, L_AB a p := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul L_BB hLBB_det, Matrix.mul_one]
    have h5 : ∑ b : β, W_mat a b * ∑ a' : α, L_BA b a' =
        ∑ b : β, W_mat a b * g b.1 + ∑ p : β, L_AB a p := by
      have hb : ∀ b : β, ∑ a' : α, L_BA b a' = g b.1 - ∑ p : β, L_BB b p := fun b => by linarith [h2 b]
      simp_rw [hb, mul_sub, Finset.sum_sub_distrib, h4]; ring
    have hsub : ∑ a' : α, L_s a a' = (∑ a' : α, L_AA a a') - ∑ a' : α, (L_AB * L_BB⁻¹ * L_BA) a a' := by
      exact Finset.sum_sub_distrib _ _
    linarith [hsub, h1, h3, h5]
  have hg_s_nn : ∀ a : α, 0 ≤ g_s a := fun a => add_nonneg (hg_pos a.1).le (Finset.sum_nonneg fun b _ => mul_nonneg (hW_nn a b) (hg_pos b.1).le)
  have hr_s_hi : ∀ a : α, r_s a ≤ hε * g_s a := fun a => by
    change r a.1 + ∑ b : β, W_mat a b * r b.1 ≤ hε * (g a.1 + ∑ b : β, W_mat a b * g b.1)
    rw [mul_add, Finset.mul_sum]
    exact add_le_add (hr_hi a.1) (Finset.sum_le_sum fun b _ =>
      (mul_le_mul_of_nonneg_left (hr_hi b.1) (hW_nn a b)).trans_eq (by ring))
  have heq_s : ∀ a : α, ∑ a' : α, L_s a a' * x a'.1 = (d a.1 : ℝ) + r_s a := fun a => by
    have h1 : ∑ a' : α, L_AA a a' * x a'.1 + ∑ b : β, L_AB a b * x b.1 = (d a.1 : ℝ) + r a.1 :=
      (hsplit_AB (fun j => L a.1 j * x j)).symm.trans (heq a.1)
    have h2 : ∀ p : β, ∑ a' : α, L_BA p a' * x a'.1 + ∑ b : β, L_BB p b * x b.1 = r p.1 := fun p => by
      have h := heq p.1; rw [hsplit_AB] at h
      rw [hdB p.1 (Finset.mem_compl.mp p.2), Int.cast_zero, zero_add] at h; exact h
    have hxB : ∀ p : β, ∑ b : β, L_BB⁻¹ p b * (r b.1 - ∑ a' : α, L_BA b a' * x a'.1) = x p.1 := fun p => by
      have hsub : ∀ b : β, r b.1 - ∑ a' : α, L_BA b a' * x a'.1 = ∑ q : β, L_BB b q * x q.1 := fun b => by linarith [h2 b]
      simp_rw [hsub]
      calc ∑ b : β, L_BB⁻¹ p b * ∑ q : β, L_BB b q * x q.1
          = ∑ q : β, (L_BB⁻¹ * L_BB) p q * x q.1 := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => by simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
        _ = x p.1 := by rw [Matrix.nonsing_inv_mul L_BB hLBB_det]; simp [Matrix.one_apply]
    have hterm : ∑ b : β, W_mat a b * (r b.1 - ∑ a' : α, L_BA b a' * x a'.1) = -∑ p : β, L_AB a p * x p.1 := by
      simp_rw [hW_eq a, neg_mul, Finset.sum_neg_distrib]; congr 1
      calc ∑ b : β, (L_AB * L_BB⁻¹) a b * (r b.1 - ∑ a' : α, L_BA b a' * x a'.1)
          = ∑ p : β, L_AB a p * ∑ b : β, L_BB⁻¹ p b * (r b.1 - ∑ a' : α, L_BA b a' * x a'.1) := by
              simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => by simp_rw [Finset.mul_sum, mul_assoc]
        _ = ∑ p : β, L_AB a p * x p.1 := Finset.sum_congr rfl fun p _ => by rw [hxB p]
    have h3 : -(∑ a' : α, (L_AB * L_BB⁻¹ * L_BA) a a' * x a'.1) =
        ∑ b : β, W_mat a b * ∑ a' : α, L_BA b a' * x a'.1 := by
      rw [show (∑ a' : α, (L_AB * L_BB⁻¹ * L_BA) a a' * x a'.1) =
            ∑ a' : α, ∑ b : β, (L_AB * L_BB⁻¹) a b * (L_BA b a' * x a'.1) from
            Finset.sum_congr rfl fun a' _ => by
              rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _,
          Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum, hW_eq a b]; ring
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hterm
    have hsub : ∑ a' : α, L_s a a' * x a'.1 =
        (∑ a' : α, L_AA a a' * x a'.1) - ∑ a' : α, (L_AB * L_BB⁻¹ * L_BA) a a' * x a'.1 := by
      change ∑ a' : α, (L_AA a a' - (L_AB * L_BB⁻¹ * L_BA) a a') * x a'.1 = _
      simp_rw [sub_mul]; exact Finset.sum_sub_distrib _ _
    change _ = (d a.1 : ℝ) + (r a.1 + ∑ b : β, W_mat a b * r b.1)
    linarith [hsub, h1, h3, hterm]
  have hvB_eq_W : ∀ b : β, ∑ a ∈ S_A, W_mat a b = vB b := fun b => by
    dsimp [vB]; simp_rw [hW_eq]; simp only [Matrix.mul_apply, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [hinv_sym_pt p b, show L_BA p a = L_AB a p from hL_sym_pt a.1 p.1]; ring
  have hvB_nn : ∀ p : β, 0 ≤ vB p := fun p =>
    Finset.sum_nonneg fun b _ => mul_nonneg (hLBB_inv_nn p b)
      (Finset.sum_nonneg fun a _ => by linarith [hBA_off b a])
  have hLBB_vB : ∀ b : β, ∑ p : β, L_BB b p * vB p = ∑ a ∈ S_A, (-L_BA b a) := fun b => by
    dsimp [vB]
    have h1 : ∑ p : β, L_BB b p * ∑ q : β, L_BB⁻¹ p q * ∑ a ∈ S_A, (-L_BA q a) =
        ∑ q : β, ∑ a ∈ S_A, (L_BB * L_BB⁻¹) b q * (-L_BA q a) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => (mul_assoc _ _ _).symm
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_nonsing_inv L_BB hLBB_det]; simp [Matrix.one_apply]
  have hu_nn : ∀ j : Fin N, 0 ≤ u_vec j := fun j => by
    dsimp [u_vec]; split_ifs with h1 h2
    · norm_num
    · norm_num
    · exact hvB_nn _
  have hB0 : ∀ b : β, ∑ j : Fin N, L b.1 j * u_vec j = 0 := fun b => by
    rw [hsplit_AB]
    have h1 : ∑ a : α, L b.1 a.1 * u_vec a.1 = ∑ a ∈ S_A, L_BA b a := by
      have h' : ∀ a : α, L b.1 a.1 * u_vec a.1 = if a ∈ S_A then L_BA b a else 0 := fun a => by
        dsimp only [u_vec]; rw [dite_eq_left a.2]; split_ifs <;> simp [L_BA]
      rw [Finset.sum_congr rfl fun a _ => h' a, Finset.sum_ite_mem, Finset.univ_inter]
    have h2 : ∑ p : β, L b.1 p.1 * u_vec p.1 = ∑ a ∈ S_A, (-L_BA b a) := by
      refine (Finset.sum_congr rfl fun p _ => ?_).trans (hLBB_vB b)
      have hnp : p.1 ∉ A := Finset.mem_compl.mp p.2
      dsimp only [u_vec]; rw [dite_eq_right hnp]; rfl
    rw [h1, h2, Finset.sum_neg_distrib]; ring
  have hA_eq : ∀ a : α, ∑ j : Fin N, L a.1 j * u_vec j = ∑ a' ∈ S_A, L_s a a' := fun a => by
    rw [hsplit_AB]
    have h1 : ∑ a' : α, L a.1 a'.1 * u_vec a'.1 = ∑ a' ∈ S_A, L_AA a a' := by
      have h' : ∀ a' : α, L a.1 a'.1 * u_vec a'.1 = if a' ∈ S_A then L_AA a a' else 0 := fun a' => by
        dsimp only [u_vec]; rw [dite_eq_left a'.2]; split_ifs <;> simp [L_AA]
      rw [Finset.sum_congr rfl fun a' _ => h' a', Finset.sum_ite_mem, Finset.univ_inter]
    have h2 : ∑ p : β, L a.1 p.1 * u_vec p.1 = -∑ a' ∈ S_A, (L_AB * L_BB⁻¹ * L_BA) a a' := by
      have heq_p : ∀ p : β, u_vec p.1 = vB p := fun p => by
        dsimp only [u_vec]; rw [dite_eq_right (Finset.mem_compl.mp p.2)]
      calc ∑ p : β, L a.1 p.1 * u_vec p.1
          = ∑ p : β, ∑ b : β, ∑ a' ∈ S_A, L_AB a p * L_BB⁻¹ p b * (-L_BA b a') := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [heq_p p]; dsimp [vB]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              have hms : L a.1 p.1 * (L_BB⁻¹ p b * ∑ a' ∈ S_A, -L_BA b a') =
                  ∑ a' ∈ S_A, L_AB a p * L_BB⁻¹ p b * (-L_BA b a') := by
                rw [← mul_assoc, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => rfl
              exact hms
        _ = -∑ a' ∈ S_A, ∑ b : β, ∑ p : β, L_AB a p * L_BB⁻¹ p b * L_BA b a' := by
              have hneg : ∀ (p b : β) (a' : α), L_AB a p * L_BB⁻¹ p b * (-L_BA b a') =
                  -(L_AB a p * L_BB⁻¹ p b * L_BA b a') := fun _ _ _ => mul_neg _ _
              simp_rw [hneg, Finset.sum_neg_distrib]; congr 1
              calc ∑ p : β, ∑ b : β, ∑ a' ∈ S_A, L_AB a p * L_BB⁻¹ p b * L_BA b a'
                  = ∑ b : β, ∑ p : β, ∑ a' ∈ S_A, L_AB a p * L_BB⁻¹ p b * L_BA b a' := Finset.sum_comm
                _ = ∑ b : β, ∑ a' ∈ S_A, ∑ p : β, L_AB a p * L_BB⁻¹ p b * L_BA b a' :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a' ∈ S_A, ∑ b : β, ∑ p : β, L_AB a p * L_BB⁻¹ p b * L_BA b a' := Finset.sum_comm
        _ = -∑ a' ∈ S_A, (L_AB * L_BB⁻¹ * L_BA) a a' := by
              congr 1; refine Finset.sum_congr rfl fun a' _ => ?_
              rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun b _ => ?_
              rw [Matrix.mul_apply, Finset.sum_mul]
    rw [h1, h2]
    change (∑ a' ∈ S_A, L_AA a a') + -∑ a' ∈ S_A, (L_AB * L_BB⁻¹ * L_BA) a a' =
      ∑ a' ∈ S_A, (L_AA a a' - (L_AB * L_BB⁻¹ * L_BA) a a')
    rw [← sub_eq_add_neg, Finset.sum_sub_distrib]
  have hquad : ∑ i : Fin N, u_vec i * ∑ j : Fin N, L i j * u_vec j = ∑ a ∈ S_A, ∑ a' ∈ S_A, L_s a a' := by
    rw [hsplit_AB]
    have hBz : ∑ b : β, u_vec b.1 * ∑ j : Fin N, L b.1 j * u_vec j = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [hB0 b, mul_zero]
    rw [hBz, add_zero]
    have h' : ∀ a : α, u_vec a.1 * ∑ j : Fin N, L a.1 j * u_vec j = if a ∈ S_A then ∑ a' ∈ S_A, L_s a a' else 0 := fun a => by
      rw [hA_eq a]; dsimp only [u_vec]; rw [dite_eq_left a.2]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun a _ => h' a, Finset.sum_ite_mem, Finset.univ_inter]
  have hgs_eq : ∑ a ∈ S_A, g_s a = ∑ j : Fin N, u_vec j * g j := by
    rw [hsplit_AB]
    have h1 : ∑ a : α, u_vec a.1 * g a.1 = ∑ a ∈ S_A, g a.1 := by
      have h' : ∀ a : α, u_vec a.1 * g a.1 = if a ∈ S_A then g a.1 else 0 := fun a => by
        dsimp only [u_vec]; rw [dite_eq_left a.2]; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun a _ => h' a, Finset.sum_ite_mem, Finset.univ_inter]
    have h2 : ∑ b : β, u_vec b.1 * g b.1 = ∑ a ∈ S_A, ∑ b : β, W_mat a b * g b.1 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul, hvB_eq_W b]
      dsimp only [u_vec]; rw [dite_eq_right (Finset.mem_compl.mp b.2)]
    rw [h1, h2, ← Finset.sum_add_distrib]
  exact ⟨hLs_GAA, hLs_sym, hGAA_sym, hLs_off, hrow_s, hg_s_nn, hr_s_hi, heq_s, hu_nn, hB0, hquad, hgs_eq⟩

/-- Schur-complement MB3 contradiction on `A := {j | d j ≠ 0}` for any `WeightData Ω`,
    using `W_S = ∑_{i ∈ S} V_i` norm bound and `trace_avg_lipschitz_X` on the harmonic extension `W'`. -/
theorem schur_cluster_contradiction {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {Hε : ℂ → ℝ} (hHε : ContinuousOn Hε (closure Ω)) (hHε_nn : ∀ z ∈ closure Ω, 0 ≤ Hε z)
    (uH : XSub hΩ D) (huH : ∀ V : XSub hΩ D, @inner ℝ (XSub hΩ D) _ uH V = ∫ z, Hε z * comp0 V.1 z ∂μχ D)
    (d : Fin D.N → ℤ) (hε δ : ℝ)
    (hε_bd : ∀ z ∈ closure Ω, Hε z ≤ hε)
    (hdiff : let Y : XSub hΩ D := (∑ i, (d i : ℝ) • Gvec hΩ D i) - uH
      ∀ i j : Fin D.N, 2 * ((evalCLM hΩ D i Y + hε) - (evalCLM hΩ D j Y + hε)) +
        Gmat hΩ D i i + Gmat hΩ D j j - 2 * Gmat hΩ D i j ≥ -δ)
    (S : Finset (Fin D.N)) (i0 : Fin D.N) (hi0 : i0 ∈ S) (hd_i0 : d i0 ≠ 0)
    (hd_sum : ∑ i ∈ S, d i ≤ -1)
    (M : ℝ) (hM_ge : ∀ j : Fin D.N, d j ≠ 0 → Gmat hΩ D j j ≤ M)
    (η C_ζ R L_P k_hi χ_lo : ℝ)
    (hR : 0 < R) (hLP_pos : 0 < L_P) (hk_hi : 0 < k_hi) (hχ_lo : 0 < χ_lo)
    (hCζ_nn : 0 ≤ C_ζ)
    (hk_bd : ∀ z ∈ closure Ω, D.k z ≤ k_hi)
    (hχ_bd : ∀ z ∈ closure Ω, χ_lo ≤ D.χ z)
    (hLP : ∀ z ∈ Ω, ‖D.P z‖ ≤ L_P * ‖z - D.zs i0‖)
    (hWS_norm : ‖∑ i ∈ S, Vvec hΩ D i‖ ≤ C_ζ)
    (hsmall : 2 * R * L_P * Real.sqrt k_hi * C_ζ ≤ 1 / 2)
    (hx_small : let Y : XSub hΩ D := (∑ i, (d i : ℝ) • Gvec hΩ D i) - uH
      ∀ i ∈ S, |evalCLM hΩ D i Y + hε| ≤ η)
    (hG_i0 : ∀ i ∈ S, M - η ≤ Gmat hΩ D i i0)
    (hgap : (3 * η + δ / 2) * C_ζ ^ 2 < (M - hε - 2 * η) * ((2 * Real.pi)⁻¹ * (χ_lo * (Real.pi * R ^ 2 / 2)))) :
    False := by
  let Y : XSub hΩ D := (∑ i, (d i : ℝ) • Gvec hΩ D i) - uH
  let L : Matrix (Fin D.N) (Fin D.N) ℝ := Lmat hΩ D
  let G : Matrix (Fin D.N) (Fin D.N) ℝ := Gmat hΩ D
  let g : Fin D.N → ℝ := fun i => ∑ j : Fin D.N, L i j
  let x : Fin D.N → ℝ := fun i => evalCLM hΩ D i Y + hε
  let r : Fin D.N → ℝ := fun i => hε * g i - ∫ z, Hε z * comp0 (Vvec hΩ D i).1 z ∂μχ D
  have hLpd : L.PosDef := Lmat_posDef hΩ D
  have hLsym : L.IsSymm := by simpa [Matrix.IsSymm, Matrix.IsHermitian] using hLpd.1
  have hGpd : G.PosDef := Gmat_posDef hΩ D
  have hGsym : G.IsSymm := by simpa [Matrix.IsSymm, Matrix.IsHermitian] using hGpd.1
  have hLG : L * G = 1 := Lmat_mul_Gmat hΩ D
  have hhoff : ∀ i j : Fin D.N, i ≠ j → L i j ≤ 0 := fun i j hij => Lmat_offDiag_nonpos hΩ D hij
  have hg_pos : ∀ i : Fin D.N, 0 < g i := rowSum_Lmat_pos hΩ D
  have hg_ge_int : ∀ i : Fin D.N, (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * comp0 (Vvec hΩ D i).1 z ≤ g i :=
    rowSum_Lmat_ge_integral hΩ D
  have hac : (volume.restrict Ω) ≪ μχ D := Measure.AbsolutelyContinuous.mk fun s hs h0 => by
    unfold μχ at h0; rw [withDensity_apply _ hs, Measure.restrict_restrict hs] at h0
    have hle : ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) * volume (s ∩ Ω) ≤
        ∫⁻ z in s ∩ Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z) := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' (hs.inter hΩ.1.measurableSet) fun z hz =>
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hχ_bd z (subset_closure hz.2)) (by positivity))
    have hv0 := (mul_eq_zero.mp (le_antisymm (hle.trans_eq h0) bot_le)).resolve_left
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rwa [Measure.restrict_apply hs]
  have hV_nn : ∀ i : Fin D.N, ∀ᵐ z ∂(volume.restrict Ω), 0 ≤ comp0 (Vvec hΩ D i).1 z :=
    fun i => hac (Vvec_comp0_nonneg hΩ D i)
  have hr_hi : ∀ i : Fin D.N, r i ≤ hε * g i := fun i => by
    have hint_nn : 0 ≤ ∫ z, Hε z * comp0 (Vvec hΩ D i).1 z ∂μχ D := by
      have hae_Ω : ∀ᵐ z ∂μχ D, z ∈ Ω := by
        unfold μχ; exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hΩ.1.measurableSet)
      exact integral_nonneg_of_ae (by filter_upwards [hae_Ω, Vvec_comp0_nonneg hΩ D i] with z hz hv; exact mul_nonneg (hHε_nn z (subset_closure hz)) hv)
    dsimp [r]; linarith
  have heq : ∀ i : Fin D.N, ∑ j : Fin D.N, L i j * x j = (d i : ℝ) + r i := fun i => by
    have hLV : ∑ j : Fin D.N, L i j * evalCLM hΩ D j Y = (d i : ℝ) - ∫ z, Hε z * comp0 (Vvec hΩ D i).1 z ∂μχ D := by
      have h1 : @inner ℝ (XSub hΩ D) _ (Vvec hΩ D i) Y = ∑ j : Fin D.N, L i j * evalCLM hΩ D j Y := inner_Vvec hΩ D i Y
      have h2 : @inner ℝ (XSub hΩ D) _ (Vvec hΩ D i) Y = (d i : ℝ) - ∫ z, Hε z * comp0 (Vvec hΩ D i).1 z ∂μχ D := by
        change @inner ℝ (HSpace D) _ (Vvec hΩ D i).1 ((∑ j, (d j : ℝ) • Gvec hΩ D j) - uH).1 = _
        rw [Submodule.coe_sub, inner_sub_right, show (∑ j, (d j : ℝ) • Gvec hΩ D j).1 = ∑ j, (d j : ℝ) • (Gvec hΩ D j).1 from
          map_sum (XSub hΩ D).subtype _ _, inner_sum]
        have hs : ∑ j : Fin D.N, @inner ℝ (HSpace D) _ (Vvec hΩ D i).1 ((d j : ℝ) • (Gvec hΩ D j).1) = (d i : ℝ) := by
          have ht : ∀ j : Fin D.N, @inner ℝ (HSpace D) _ (Vvec hΩ D i).1 ((d j : ℝ) • (Gvec hΩ D j).1) =
              if j = i then (d j : ℝ) else 0 := fun j => by
            rw [real_inner_smul_right]; change (d j : ℝ) * @inner ℝ (XSub hΩ D) _ (Vvec hΩ D i) (Gvec hΩ D j) = _
            rw [real_inner_comm, inner_Gvec, evalCLM_Vvec]
            by_cases h : j = i
            · subst h; simp
            · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]
          rw [Finset.sum_congr rfl fun j _ => ht j]; simp
        rw [hs, real_inner_comm]; congr 1; exact huH (Vvec hΩ D i)
      linarith
    have hrew : ∑ j : Fin D.N, L i j * x j = ∑ j : Fin D.N, L i j * evalCLM hΩ D j Y + hε * g i := by
      change ∑ j : Fin D.N, L i j * (evalCLM hΩ D j Y + hε) = _
      simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul]; change _ + (∑ j, L i j) * hε = _ + hε * ∑ j, L i j; ring
    dsimp [r]; linarith
  let A : Finset (Fin D.N) := Finset.univ.filter fun j => d j ≠ 0
  let B : Finset (Fin D.N) := Aᶜ
  let α := {j : Fin D.N // j ∈ A}
  let β := {j : Fin D.N // j ∈ B}
  let S_A : Finset α := Finset.univ.filter fun a => a.1 ∈ S
  let i0_a : α := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_i0⟩⟩
  have hi0_a : i0_a ∈ S_A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩
  have hdB : ∀ j : Fin D.N, j ∉ A → d j = 0 := fun j hj => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; exact hj
  obtain ⟨hLs_GAA, hLs_sym, hGAA_sym, hLs_off, hrow_s, hg_s_nn, hr_s_hi, heq_s, hu_nn, hB0, hquad, hgs_eq⟩ :=
    schur_complement_zmatrix L G hLpd hLsym hGsym hLG hhoff g r x d hg_pos (fun _ => rfl) hε hr_hi heq A hdB S_A
  let L_BB : Matrix β β ℝ := L.submatrix Subtype.val Subtype.val
  let L_BA : Matrix β α ℝ := L.submatrix Subtype.val Subtype.val
  let L_AB : Matrix α β ℝ := L.submatrix Subtype.val Subtype.val
  let L_AA : Matrix α α ℝ := L.submatrix Subtype.val Subtype.val
  let L_s : Matrix α α ℝ := L_AA - L_AB * L_BB⁻¹ * L_BA
  let G_AA : Matrix α α ℝ := G.submatrix Subtype.val Subtype.val
  let W_mat : Matrix α β ℝ := -(L_AB * L_BB⁻¹)
  let g_s : α → ℝ := fun a => g a.1 + ∑ b : β, W_mat a b * g b.1
  let r_s : α → ℝ := fun a => r a.1 + ∑ b : β, W_mat a b * r b.1
  let vB : β → ℝ := fun p => ∑ b : β, L_BB⁻¹ p b * (∑ a ∈ S_A, (-L_BA b a))
  let u_vec : Fin D.N → ℝ := fun j => if h : j ∈ A then (if (⟨j, h⟩ : α) ∈ S_A then 1 else 0) else vB ⟨j, Finset.mem_compl.mpr h⟩
  have hd_sum_a : ∑ a ∈ S_A, d a.1 ≤ -1 := by
    have heq_sum : ∑ a ∈ S_A, d a.1 = ∑ i ∈ S, d i := by
      rw [show (∑ a ∈ S_A, d a.1) = ∑ i ∈ S ∩ A, d i from
        Finset.sum_bij (fun a _ => a.1)
          (fun a ha => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, a.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun i hi => ⟨⟨i, (Finset.mem_inter.mp hi).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hi).1⟩, rfl⟩)
          (fun _ _ => rfl)]
      exact Finset.sum_subset Finset.inter_subset_left fun i hi hni =>
        hdB i fun hA => hni (Finset.mem_inter.mpr ⟨hi, hA⟩)
    rw [heq_sum]; exact hd_sum
  let W' : XSub hΩ D := ∑ j : Fin D.N, u_vec j • Vvec hΩ D j
  have hW'_ev : ∀ k : Fin D.N, evalCLM hΩ D k W' = u_vec k := fun k => by
    simp [W', map_sum, evalCLM_Vvec]
  have hW'_norm_sq : ‖W'‖ ^ 2 = ∑ a ∈ S_A, ∑ a' ∈ S_A, L_s a a' := by
    rw [← real_inner_self_eq_norm_sq]
    change @inner ℝ (HSpace D) _ W'.1 W'.1 = _
    rw [show W'.1 = ∑ j : Fin D.N, u_vec j • (Vvec hΩ D j).1 from map_sum (XSub hΩ D).subtype _ _, sum_inner]
    have hq : ∑ i : Fin D.N, @inner ℝ (HSpace D) _ (u_vec i • (Vvec hΩ D i).1) (∑ j, u_vec j • (Vvec hΩ D j).1) =
        ∑ i : Fin D.N, u_vec i * ∑ j : Fin D.N, L i j * u_vec j :=
      Finset.sum_congr rfl fun i _ => by
        rw [real_inner_smul_left, inner_sum]; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_right]
        have hij : @inner ℝ (HSpace D) _ (Vvec hΩ D i).1 (Vvec hΩ D j).1 = L i j := inner_Vvec_Vvec hΩ D i j
        rw [hij]; ring
    rw [hq, hquad]
  have hW'_le_WS : ‖W'‖ ^ 2 ≤ ‖∑ i ∈ S, Vvec hΩ D i‖ ^ 2 := by
    let WS : XSub hΩ D := ∑ i ∈ S, Vvec hΩ D i
    let w_vec : Fin D.N → ℝ := fun j => (if j ∈ S then (1 : ℝ) else 0) - u_vec j
    have hdiff_eq : WS - W' = ∑ j : Fin D.N, w_vec j • Vvec hΩ D j := by
      have hWS_eq : WS = ∑ j : Fin D.N, (if j ∈ S then (1 : ℝ) else 0) • Vvec hΩ D j := by
        simp [WS, ite_smul, Finset.sum_ite_mem]
      rw [hWS_eq]; have hrew : ∀ j : Fin D.N, w_vec j • Vvec hΩ D j = (if j ∈ S then (1 : ℝ) else 0) • Vvec hΩ D j - u_vec j • Vvec hΩ D j :=
        fun j => by dsimp only [w_vec]; exact sub_smul (if j ∈ S then (1 : ℝ) else 0) (u_vec j) (Vvec hΩ D j)
      simp_rw [hrew]; rw [Finset.sum_sub_distrib]
    have horth : @inner ℝ (XSub hΩ D) _ W' (WS - W') = 0 := by
      rw [hdiff_eq]
      change @inner ℝ (HSpace D) _ W'.1 (∑ j : Fin D.N, w_vec j • Vvec hΩ D j).1 = 0
      rw [show (∑ j : Fin D.N, w_vec j • Vvec hΩ D j).1 = ∑ j : Fin D.N, w_vec j • (Vvec hΩ D j).1 from
        map_sum (XSub hΩ D).subtype _ _, inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [real_inner_smul_right]
      by_cases hA : j ∈ A
      · have hw0 : w_vec j = 0 := by simp [w_vec, u_vec, hA, S_A]
        rw [hw0, zero_mul]
      · have hinner : @inner ℝ (HSpace D) _ W'.1 (Vvec hΩ D j).1 = ∑ l : Fin D.N, L j l * u_vec l := by
          rw [real_inner_comm]
          have hi : @inner ℝ (HSpace D) _ (Vvec hΩ D j).1 W'.1 = ∑ l : Fin D.N, L j l * evalCLM hΩ D l W' :=
            inner_Vvec hΩ D j W'
          rw [hi]; exact Finset.sum_congr rfl fun l _ => by rw [hW'_ev l]
        rw [hinner, hB0 ⟨j, Finset.mem_compl.mpr hA⟩, mul_zero]
    have hpyth : ‖WS‖ ^ 2 = ‖W'‖ ^ 2 + ‖WS - W'‖ ^ 2 := by
      have : WS = W' + (WS - W') := by abel
      conv_lhs => rw [this]
      rw [norm_add_sq_real, horth]; ring
    nlinarith [hpyth, sq_nonneg ‖WS - W'‖]
  have hW'_le_C : ‖W'‖ ≤ C_ζ := by
    have : ‖W'‖ ^ 2 ≤ C_ζ ^ 2 := hW'_le_WS.trans (pow_le_pow_left₀ (norm_nonneg _) hWS_norm 2)
    nlinarith [this, norm_nonneg W', hCζ_nn]
  have hcross_le : ∑ a ∈ S_A, ∑ a' ∈ S_Aᶜ, (-L_s a a') ≤ C_ζ ^ 2 := by
    have hsp : ∑ a ∈ S_A, ∑ a' ∈ S_A, L_s a a' =
        (∑ a ∈ S_A, g_s a) + ∑ a ∈ S_A, ∑ a' ∈ S_Aᶜ, (-L_s a a') := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
      have hp := (Finset.sum_add_sum_compl S_A (fun a' : α => L_s a a')).symm
      rw [hrow_s a] at hp; rw [Finset.sum_neg_distrib]; linarith
    have hg_nn_s : 0 ≤ ∑ a ∈ S_A, g_s a := Finset.sum_nonneg fun a _ => hg_s_nn a
    have hle : ‖W'‖ ^ 2 ≤ C_ζ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW'_le_C 2
    linarith [hW'_norm_sq, hsp, hg_nn_s, hle]
  have hrow_lo : (2 * Real.pi)⁻¹ * (χ_lo * (Real.pi * R ^ 2 / 2)) ≤ ∑ a ∈ S_A, g_s a := by
    have hsum_int : ∫ z in Ω, D.χ z * comp0 W'.1 z =
        ∑ j : Fin D.N, u_vec j * ∫ z in Ω, D.χ z * comp0 (Vvec hΩ D j).1 z := by
      have hq : ∀ᵐ z ∂(volume.restrict Ω), comp0 W'.1 z = ∑ j : Fin D.N, u_vec j * comp0 (Vvec hΩ D j).1 z := by
        have hrec : ∀ T : Finset (Fin D.N), ∀ᵐ z ∂(volume.restrict Ω),
            comp0 (∑ j ∈ T, u_vec j • (Vvec hΩ D j).1) z = ∑ j ∈ T, u_vec j * comp0 (Vvec hΩ D j).1 z := fun T => by
          induction T using Finset.induction_on with
          | empty =>
            have h0 : ∀ᵐ z ∂(volume.restrict Ω), (0 : HSpace D) (0, z) = 0 :=
              hac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
                (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) (Lp.coeFn_zero ℝ 2 (μtot D))))
            exact h0.mono fun z hz => by rw [Finset.sum_empty, Finset.sum_empty]; exact hz
          | @insert j T hj ih =>
            have hadd := hac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
              (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl))
                (Lp.coeFn_add (u_vec j • (Vvec hΩ D j).1) (∑ l ∈ T, u_vec l • (Vvec hΩ D l).1))))
            have hsmul := hac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
              (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl))
                (Lp.coeFn_smul (u_vec j) (Vvec hΩ D j).1)))
            filter_upwards [ih, hadd, hsmul] with z h1 h2 h3
            dsimp only [id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 h3
            rw [Finset.sum_insert hj, Finset.sum_insert hj]
            change ((u_vec j • (Vvec hΩ D j).1 + ∑ l ∈ T, u_vec l • (Vvec hΩ D l).1) (0, z)) = _
            rw [h2, h3]
            change u_vec j * comp0 (Vvec hΩ D j).1 z + comp0 (∑ l ∈ T, u_vec l • (Vvec hΩ D l).1) z = _
            rw [h1]
        rw [show W'.1 = ∑ j : Fin D.N, u_vec j • (Vvec hΩ D j).1 from map_sum (XSub hΩ D).subtype _ _]
        exact hrec Finset.univ
      obtain ⟨Mχ, hMχ⟩ := hΩ.2.2.1.exists_bound_of_continuousOn D.hχ_cd.continuous.continuousOn
      have hi_j : ∀ j : Fin D.N, IntegrableOn (fun z => u_vec j * (D.χ z * comp0 (Vvec hΩ D j).1 z)) Ω := fun j => by
        have hi := (setIntegral_abs_comp0_le hΩ D hχ_lo hχ_bd hΩ.1.measurableSet (Set.Subset.refl Ω) (Vvec hΩ D j).1).1
        exact ((hi.norm.const_mul (max Mχ 0)).mono' (D.hχ_cd.continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
          ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
            dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right ((show |D.χ z| ≤ Mχ by simpa [Real.norm_eq_abs] using hMχ z (subset_closure hz)).trans (le_max_left _ _)) (abs_nonneg _))).const_mul _
      have hcongr_int : ∫ z in Ω, D.χ z * comp0 W'.1 z =
          ∫ z in Ω, ∑ j : Fin D.N, u_vec j * (D.χ z * comp0 (Vvec hΩ D j).1 z) :=
        integral_congr_ae (hq.mono fun z hz => by
          dsimp only; rw [hz, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring)
      change ∫ z in Ω, D.χ z * comp0 W'.1 z = _
      have hsum_int_rec : ∀ T : Finset (Fin D.N),
          IntegrableOn (fun z => ∑ j ∈ T, u_vec j * (D.χ z * comp0 (Vvec hΩ D j).1 z)) Ω ∧
          ∫ z in Ω, ∑ j ∈ T, u_vec j * (D.χ z * comp0 (Vvec hΩ D j).1 z) =
            ∑ j ∈ T, ∫ z in Ω, u_vec j * (D.χ z * comp0 (Vvec hΩ D j).1 z) := fun T => by
        induction T using Finset.induction_on with
        | empty => exact ⟨by simpa using integrableOn_zero, by simp⟩
        | @insert j T hj ih =>
          simp_rw [Finset.sum_insert hj]
          exact ⟨(hi_j j).add ih.1, by rw [integral_add (hi_j j) ih.1, ih.2]⟩
      rw [hcongr_int, (hsum_int_rec Finset.univ).2]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    have hrow_ge : (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * comp0 W'.1 z ≤ ∑ a ∈ S_A, g_s a := by
      rw [hgs_eq, hsum_int, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hg_ge_int j) (hu_nn j)
    have hW'_nn : ∀ᵐ z ∂(volume.restrict Ω), 0 ≤ comp0 W'.1 z := by
      have hrec : ∀ T : Finset (Fin D.N), ∀ᵐ z ∂(volume.restrict Ω),
          0 ≤ comp0 (∑ j ∈ T, u_vec j • (Vvec hΩ D j).1) z := fun T => by
        induction T using Finset.induction_on with
        | empty =>
          have h0 : ∀ᵐ z ∂(volume.restrict Ω), (0 : HSpace D) (0, z) = 0 :=
            hac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
              (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) (Lp.coeFn_zero ℝ 2 (μtot D))))
          exact h0.mono fun z hz => by rw [Finset.sum_empty]; change 0 ≤ (0 : HSpace D) (0, z); rw [hz]
        | @insert j T hj ih =>
          have hadd := hac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
            (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl))
              (Lp.coeFn_add (u_vec j • (Vvec hΩ D j).1) (∑ l ∈ T, u_vec l • (Vvec hΩ D l).1))))
          have hsmul := hac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
            (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl))
              (Lp.coeFn_smul (u_vec j) (Vvec hΩ D j).1)))
          filter_upwards [ih, hV_nn j, hadd, hsmul] with z h1 h2 h3 h4
          dsimp only [id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h3 h4
          rw [Finset.sum_insert hj]
          change 0 ≤ ((u_vec j • (Vvec hΩ D j).1 + ∑ l ∈ T, u_vec l • (Vvec hΩ D l).1) (0, z))
          rw [h3, h4]
          exact add_nonneg (mul_nonneg (hu_nn j) h2) h1
      rw [show W'.1 = ∑ j : Fin D.N, u_vec j • (Vvec hΩ D j).1 from map_sum (XSub hΩ D).subtype _ _]
      exact hrec Finset.univ
    have htr := trace_avg_lipschitz_X hΩ D i0 hR hLP_pos hk_hi hk_bd hLP W'
    have hu_i0 : u_vec i0 = 1 := by
      dsimp only [u_vec]; rw [dite_eq_left i0_a.2]; exact ite_eq_left hi0_a
    rw [hW'_ev i0, hu_i0] at htr
    have herr : 2 * R * L_P * Real.sqrt k_hi * ‖W'‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hW'_le_C (by positivity)).trans hsmall
    have hint_ge : Real.pi * R ^ 2 / 2 ≤ ∫ z in Ω ∩ Metric.closedBall (D.zs i0) R, comp0 W'.1 z := by
      have havg : 1 / 2 ≤ (Real.pi * R ^ 2)⁻¹ * ∫ z in Ω ∩ Metric.closedBall (D.zs i0) R, comp0 W'.1 z := by
        linarith [(abs_le.mp htr).2, herr]
      have hp : 0 < Real.pi * R ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left havg hp.le
      rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at this; linarith
    obtain ⟨Mχ, hMχ⟩ := hΩ.2.2.1.exists_bound_of_continuousOn D.hχ_cd.continuous.continuousOn
    have hχW_i : IntegrableOn (fun z => D.χ z * comp0 W'.1 z) Ω := by
      have hi := (setIntegral_abs_comp0_le hΩ D hχ_lo hχ_bd hΩ.1.measurableSet (Set.Subset.refl Ω) W'.1).1
      exact (hi.norm.const_mul (max Mχ 0)).mono' (D.hχ_cd.continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
        ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right ((show |D.χ z| ≤ Mχ by simpa [Real.norm_eq_abs] using hMχ z (subset_closure hz)).trans (le_max_left _ _)) (abs_nonneg _))
    have hS0 : Ω ∩ Metric.closedBall (D.zs i0) R ⊆ Ω := Set.inter_subset_left
    have h1 : χ_lo * ∫ z in Ω ∩ Metric.closedBall (D.zs i0) R, comp0 W'.1 z ≤
        ∫ z in Ω ∩ Metric.closedBall (D.zs i0) R, D.χ z * comp0 W'.1 z := by
      rw [← integral_const_mul]
      refine integral_mono_ae
        ((setIntegral_abs_comp0_le hΩ D hχ_lo hχ_bd (hΩ.1.measurableSet.inter measurableSet_closedBall) hS0 W'.1).1.const_mul χ_lo)
        (hχW_i.mono_set hS0) ?_
      filter_upwards [ae_mono (Measure.restrict_mono hS0 le_rfl) hW'_nn, ae_restrict_mem (hΩ.1.measurableSet.inter measurableSet_closedBall)] with z hnn hz
      exact mul_le_mul_of_nonneg_right (hχ_bd z (subset_closure hz.1)) hnn
    have h2 : ∫ z in Ω ∩ Metric.closedBall (D.zs i0) R, D.χ z * comp0 W'.1 z ≤ ∫ z in Ω, D.χ z * comp0 W'.1 z :=
      setIntegral_mono_set hχW_i (by
        filter_upwards [hW'_nn, ae_restrict_mem hΩ.1.measurableSet] with z hnn hz
        exact mul_nonneg (hχ_lo.le.trans (hχ_bd z (subset_closure hz))) hnn) (Filter.Eventually.of_forall fun _ hz => hz.1)
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hint_ge hχ_lo.le).trans (h1.trans h2)) (by positivity)).trans hrow_ge
  exact mb3_cluster_contradiction_eps L_s G_AA hLs_sym hLs_GAA hGAA_sym hLs_off
    g_s r_s (fun a => x a.1) (fun a => d a.1) hg_s_nn hrow_s hε δ hr_s_hi heq_s
    (fun a a' => hdiff a.1 a'.1) S_A i0_a hi0_a hd_sum_a M
    (fun a => hM_ge a.1 (Finset.mem_filter.mp a.2).2) η
    (fun a ha => hx_small a.1 (Finset.mem_filter.mp ha).2)
    (fun a ha => hG_i0 a.1 (Finset.mem_filter.mp ha).2)
    (by
      have hη_nn : 0 ≤ η := (abs_nonneg _).trans (hx_small i0 hi0)
      have hδ_nn : 0 ≤ δ := by
        have := hdiff i0 i0; linarith
      have h3_nn : 0 ≤ 3 * η + δ / 2 := by linarith
      have hM_sub : 0 ≤ M - hε - 2 * η := by
        by_contra hneg; push Not at hneg
        have hc_nn : 0 ≤ (3 * η + δ / 2) * C_ζ ^ 2 := mul_nonneg h3_nn (sq_nonneg _)
        have hpos_r : 0 ≤ (2 * Real.pi)⁻¹ * (χ_lo * (Real.pi * R ^ 2 / 2)) := by positivity
        nlinarith [hgap, mul_nonpos_of_nonpos_of_nonneg hneg.le hpos_r, hc_nn]
      calc (3 * η + δ / 2) * ∑ a ∈ S_A, ∑ a' ∈ S_Aᶜ, (-L_s a a')
          ≤ (3 * η + δ / 2) * C_ζ ^ 2 := mul_le_mul_of_nonneg_left hcross_le h3_nn
        _ < (M - hε - 2 * η) * ((2 * Real.pi)⁻¹ * (χ_lo * (Real.pi * R ^ 2 / 2))) := hgap
        _ ≤ (M - hε - 2 * η) * ∑ a ∈ S_A, g_s a := mul_le_mul_of_nonneg_left hrow_lo hM_sub)

end StrictPos
end GeoFreeBdy
