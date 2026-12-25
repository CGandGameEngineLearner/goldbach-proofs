import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ClosureShaAvMxBaseV1
import Conjectures.Bsd.ShaAvCoarseShiftLaw
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U20BgKitsBridge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs.

Part A/2 of SAV.MX.LocalizationKit: Hermitian peaking forms, displacement rank,
coordinatewise torus padding, peak cutoff bounds, packet localization criteria,
and slot/probe row helpers.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc.LocMod

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvMxBaseV1
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvMxU
open Conjectures.Bsd.ShaAvMxU.BgKitsBridge
open ComplexConjugate Finset Filter Module Matrix MvPowerSeries Real
open scoped InnerProductSpace

/-! ## Section 1: Linear forms peaking at individual points (MX.Loc.Hermitian) -/

section HermitianSec

variable (X : PV) (e : ℂ ≃+* ℂ)

private def hVec (x : X.pts) :
    letI : Fintype X.ι := X.fin
    EuclideanSpace ℂ X.ι :=
  letI : Fintype X.ι := X.fin
  WithLp.toLp 2 (fun i => e (X.coord x i))

private def hRep (x : X.pts) :
    letI : Fintype X.ι := X.fin
    EuclideanSpace ℂ X.ι :=
  letI : Fintype X.ι := X.fin
  ((‖hVec X e x‖ : ℂ)⁻¹) • hVec X e x

/-- Coefficients of a linear form peaking at x. -/
private def peakCoeff (x : X.pts) (i : X.ι) : ℂ :=
  letI : Fintype X.ι := X.fin
  e.symm (conj (hRep X e x i))

/-- Linear form on normalized coordinates. -/
private def peak (x : X.pts) : X.pts → ℂ :=
  letI : Fintype X.ι := X.fin
  ∑ i, peakCoeff X e x i • X.var i

private lemma peak_mem (x : X.pts) : peak X e x ∈ X.forms 1 := by
  letI : Fintype X.ι := X.fin
  exact (X.forms 1).sum_mem fun i _ => (X.forms 1).smul_mem _ (PV.var_mem X i)

private lemma hSize_le (x : X.pts) :
    letI : Fintype X.ι := X.fin
    X.size (.inf e) x ≤ ‖hVec X e x‖ := by
  letI : Fintype X.ι := X.fin
  exact W.sup_le (.inf e) (norm_nonneg _) fun i => PiLp.norm_apply_le (hVec X e x) i

private lemma hSq_le (x : X.pts) :
    letI : Fintype X.ι := X.fin
    ‖hVec X e x‖ ^ 2 ≤ Fintype.card X.ι * (X.size (.inf e) x) ^ 2 := by
  letI : Fintype X.ι := X.fin
  rw [EuclideanSpace.norm_sq_eq, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (PVU.le_size X (.inf e) x i) _

private lemma hPos (x : X.pts) :
    letI : Fintype X.ι := X.fin
    0 < ‖hVec X e x‖ :=
  (PVU.size_pos X (.inf e) x).trans_le (hSize_le X e x)

private lemma hNorm_rep (x : X.pts) :
    letI : Fintype X.ι := X.fin
    ‖hRep X e x‖ = 1 := by
  letI : Fintype X.ι := X.fin
  rw [hRep, norm_smul, norm_inv, Complex.norm_real, norm_norm]
  exact inv_mul_cancel₀ (hPos X e x).ne'

private lemma peakCoeff_le (x : X.pts) (i : X.ι) :
    (World.inf e).v (peakCoeff X e x i) ≤ 1 := by
  letI : Fintype X.ι := X.fin
  rw [W.v_inf, peakCoeff, RingEquiv.apply_symm_apply, Complex.norm_conj]
  exact (PiLp.norm_apply_le _ _).trans (hNorm_rep X e x).le

private lemma peak_eq (x y : X.pts) :
    letI : Fintype X.ι := X.fin
    e (peak X e x y) = ⟪hRep X e x, hVec X e y⟫_ℂ := by
  letI : Fintype X.ι := X.fin
  simp [peak, peakCoeff, PiLp.inner_apply, hVec, mul_comm, PV.var]

private lemma peak_self (x : X.pts) :
    letI : Fintype X.ι := X.fin
    (World.inf e).v (peak X e x x) = ‖hVec X e x‖ := by
  let _ : Fintype X.ι := X.fin
  rw [W.v_inf, peak_eq, hRep, inner_smul_left, inner_self_eq_norm_sq_to_K,
    norm_mul, norm_pow]
  simp
  field_simp [(hPos X e x).ne']

private lemma peak_self_ge (x : X.pts) :
    X.size (.inf e) x ≤ (World.inf e).v (peak X e x x) := by
  letI : Fintype X.ι := X.fin
  exact (hSize_le X e x).trans (peak_self X e x).ge

private lemma peak_ne (x : X.pts) : peak X e x x ≠ 0 :=
  (World.inf e).v.pos_iff.mp ((PVU.size_pos X (.inf e) x).trans_le (peak_self_ge X e x))

private lemma hWedge_le (x y : X.pts) (a : ℂ) :
    letI : Fintype X.ι := X.fin
    (World.inf e).wedge (X.coord x) (X.coord y) ≤
      2 * X.size (.inf e) x * ‖hVec X e y - a • hRep X e x‖ := by
  letI : Fintype X.ι := X.fin
  have hx := PVU.size_pos X (.inf e) x
  apply W.sup_le (.inf e) (by positivity)
  rintro ⟨i, j⟩
  let z := hVec X e y - a • hRep X e x
  have h (i j : X.ι) : ‖e (X.coord x i) * z j‖ ≤ X.size (.inf e) x * ‖z‖ := by
    rw [norm_mul]
    exact mul_le_mul (PVU.le_size X (.inf e) x i) (PiLp.norm_apply_le _ _) (norm_nonneg _) hx.le
  have heq : e (X.coord x i * X.coord y j - X.coord x j * X.coord y i) =
      e (X.coord x i) * z j - e (X.coord x j) * z i := by
    simp [z, hRep, hVec]
    ring
  rw [W.v_inf, heq, mul_assoc, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h i j) (h j i))

private lemma hResid_sq (x y : X.pts) :
    letI : Fintype X.ι := X.fin
    ‖hVec X e y - e (peak X e x y) • hRep X e x‖ ^ 2 =
      ‖hVec X e y‖ ^ 2 - (World.inf e).v (peak X e x y) ^ 2 := by
  letI : Fintype X.ι := X.fin
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, ← inner_conj_symm,
    ← peak_eq, Complex.mul_conj', ← Complex.ofReal_pow,
    norm_smul, hNorm_rep, W.v_inf]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  ring

private lemma peak_decay (x y : X.pts) :
    letI : Fintype X.ι := X.fin
    (World.inf e).v (peak X e x y) / (World.inf e).v (peak X e y y) ≤
      1 - X.chord (.inf e) x y ^ 2 / (8 * (Fintype.card X.ι + 1)) := by
  letI : Fintype X.ι := X.fin
  rw [peak_self X e y]
  have hw := hWedge_le X e x y (e (peak X e x y))
  have hw0 : 0 ≤ (World.inf e).wedge (X.coord x) (X.coord y) := W.sup_nonneg (.inf e) _
  have hsx := PVU.size_pos X (.inf e) x
  have hsy := PVU.size_pos X (.inf e) y
  have hvy := hPos X e y
  have hsq := hSq_le X e y
  apply le_sub_comm.mp
  calc
    X.chord (.inf e) x y ^ 2 / (8 * (Fintype.card X.ι + 1))
      ≤ ‖hVec X e y - e (peak X e x y) • hRep X e x‖ ^ 2 / (2 * ‖hVec X e y‖ ^ 2) := by
        rw [PV.chord, div_pow, div_div]
        have hw2 : (World.inf e).wedge (X.coord x) (X.coord y) ^ 2 ≤
            4 * X.size (.inf e) x ^ 2 * ‖hVec X e y - e (peak X e x y) • hRep X e x‖ ^ 2 := by
          have := pow_le_pow_left₀ hw0 hw 2
          linarith only [this, show (2 * X.size (.inf e) x * ‖hVec X e y - e (peak X e x y) • hRep X e x‖) ^ 2 =
            4 * X.size (.inf e) x ^ 2 * ‖hVec X e y - e (peak X e x y) • hRep X e x‖ ^ 2 by ring]
        have hden : 2 * ‖hVec X e y‖ ^ 2 ≤ 2 * (Fintype.card X.ι + 1) * X.size (.inf e) y ^ 2 := by
          have : (Fintype.card X.ι : ℝ) * X.size (.inf e) y ^ 2 ≤
              (Fintype.card X.ι + 1) * X.size (.inf e) y ^ 2 := by
            nlinarith [sq_nonneg (X.size (.inf e) y)]
          linarith only [hsq, this]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul1 : (World.inf e).wedge (X.coord x) (X.coord y) ^ 2 * (2 * ‖hVec X e y‖ ^ 2) ≤
            (4 * X.size (.inf e) x ^ 2 * ‖hVec X e y - e (peak X e x y) • hRep X e x‖ ^ 2) *
            (2 * (Fintype.card X.ι + 1) * X.size (.inf e) y ^ 2) :=
          mul_le_mul hw2 hden (by positivity) (by positivity)
        linarith only [hmul1, show (4 * X.size (.inf e) x ^ 2 *
            ‖hVec X e y - e (peak X e x y) • hRep X e x‖ ^ 2) *
            (2 * (Fintype.card X.ι + 1) * X.size (.inf e) y ^ 2) =
            ‖hVec X e y - e (peak X e x y) • hRep X e x‖ ^ 2 *
            ((X.size (.inf e) x * X.size (.inf e) y) ^ 2 * (8 * (Fintype.card X.ι + 1))) by ring]
    _ ≤ 1 - (World.inf e).v (peak X e x y) / ‖hVec X e y‖ := by
        rw [hResid_sq]
        field_simp
        linarith [sq_nonneg (‖hVec X e y‖ - (World.inf e).v (peak X e x y))]

end HermitianSec

/-! ## Section 2: Low rank via a shared interpolation space (MX.Loc.Rank) -/

section RankSec

open Classical

variable {ι : Type*} [Fintype ι]

private lemma rank_eq_card {ι K : Type*} [Fintype ι] [Field K] (A : Matrix ι ι K) :
    (A.rank : Cardinal) = (Matrix.toLin' A).rank :=
  Module.finrank_eq_rank _ _

private lemma rank_add_le' {ι K : Type*} [Fintype ι] [Field K] (A B : Matrix ι ι K) :
    (A + B).rank ≤ A.rank + B.rank := by
  simpa only [← map_add, ← rank_eq_card, ← Nat.cast_add, Nat.cast_le] using
    LinearMap.rank_add_le (Matrix.toLin' A) (Matrix.toLin' B)

private lemma rank_map' {ι K L : Type*} [Fintype ι] [Field K] [Field L]
    (f : K →+* L) (M : Matrix ι ι K) : (M.map f).rank = M.rank := by
  obtain ⟨l, r, d, h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have a (l : List (Matrix.TransvectionStruct ι K)) :
      IsUnit (l.map Matrix.TransvectionStruct.toMatrix).prod.det := by
    rw [Matrix.TransvectionStruct.det_toMatrix_prod]; exact isUnit_one
  have b (l : List (Matrix.TransvectionStruct ι K)) :
      IsUnit ((l.map Matrix.TransvectionStruct.toMatrix).prod.map f).det := by
    change IsUnit (f.mapMatrix (l.map Matrix.TransvectionStruct.toMatrix).prod).det
    rw [← f.map_det]
    exact (a l).map f
  have e : (diagonal d).map f = diagonal (fun i => f (d i)) := by
    ext i j; simp [diagonal_apply, apply_ite f]
  rw [h, rank_mul_eq_left_of_isUnit_det _ _ (a r), rank_mul_eq_right_of_isUnit_det _ _ (a l),
    Matrix.map_mul, Matrix.map_mul, rank_mul_eq_left_of_isUnit_det _ _ (b r),
    rank_mul_eq_right_of_isUnit_det _ _ (b l), e, rank_diagonal, rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)

private lemma rank_same_rows' {ι K : Type*} [Fintype ι] [Field K]
    (A B : Matrix ι ι K) (s : Finset ι)
    (h : ∀ i ∉ s, ∀ j, A i j = B i j) : A.rank ≤ s.card + B.rank := by
  let d i := if i ∈ s then (1 : K) else 0
  have : A = diagonal d * (A - B) + B := by
    ext i j
    by_cases hi : i ∈ s
    · simp [d, hi]
    · simp [d, hi, h i hi]
  rw [this]
  apply (rank_add_le' _ _).trans
  apply Nat.add_le_add_right
  apply (rank_mul_le_left _ _).trans
  rw [rank_diagonal, ← Fintype.card_coe]
  exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp [d])).le

private lemma repair (O F : Matrix ι ι ℂ) (b : Finset ι) :
    ∃ G : Matrix ι ι ℂ, G.rank ≤ 2 * b.card + F.rank ∧
      (∀ i ∉ b, ∀ j ∉ b, G i j = F i j) ∧
      (∀ i j, i ∈ b ∨ j ∈ b → G i j = O i j) := by
  let H := Matrix.of fun i j => if i ∈ b then O i j else F i j
  let G := Matrix.of fun i j => if j ∈ b then O i j else H i j
  have h₁ := rank_same_rows' H F b (fun i hi j => if_neg hi)
  have h₂ := rank_same_rows' Gᵀ Hᵀ b (fun j hj i => if_neg hj)
  rw [rank_transpose, rank_transpose] at h₂
  refine ⟨G, by omega, fun i hi j hj => by simp [G, H, hi, hj], ?_⟩
  rintro i j (h | h) <;> simp [G, H, h]

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [DecidableEq ι]
  (V : Matrix ι ι ℂ) (src dst : E →ₗ[ℂ] (ι → ℂ))
  (hri : ∀ j, ∃ e, src e = Pi.single j 1 ∧ dst e = V.col j)

include hri

private lemma kernel_rank (f : ι → E) :
    Fintype.card ι + (Matrix.of fun i j => dst (f j) i - (V *ᵥ src (f j)) i).rank ≤
      finrank ℂ E := by
  choose r hrs hrd using hri
  let extend (x : ι → ℂ) := ∑ i, x i • r i
  have hs x : src (extend x) = x := by
    ext
    simp [extend, hrs, Pi.single_apply]
  have hd x : dst (extend x) = V *ᵥ x := by
    ext
    simp [extend, hrd, Matrix.mulVec, dotProduct, mul_comm]
  have hsurj : src.range = ⊤ := Submodule.eq_top_iff'.mpr fun x => ⟨_, hs x⟩
  rw [rank_eq_finrank_span_cols, ← src.finrank_range_add_finrank_ker, hsurj]
  apply Nat.add_le_add (by simp)
  refine le_trans ?_ (Submodule.finrank_map_le dst src.ker)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  refine ⟨f j - extend (src (f j)),
    by rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hs, sub_self], ?_⟩
  rw [map_sub, hd]
  rfl

/-- Displacement rank criterion. Bounds under an arbitrary complex embedding. -/
private lemma rank_approx (O : Matrix ι ι ℂ) (e : ℂ →+* ℂ) {ε δ : ℝ}
    (hdim : (finrank ℂ E : ℝ) ≤ (1 + ε / 2) * Fintype.card ι)
    (b : Finset ι) (hb : (b.card : ℝ) ≤ ε / 4 * Fintype.card ι)
    (hδ : 0 ≤ δ) (W : ι → ι → ℝ) (hV : ∀ i j, ‖e (V i j)‖ ≤ W i j)
    (f : ι → E)
    (hs : ∀ j ∉ b, ∀ i, ‖e (src (f j) i)‖ ≤ δ)
    (hw : ∀ j ∉ b, ∀ k, src (f j) k ≠ 0 → ∀ i, W i k ≤ W i j)
    (hd : ∀ i ∉ b, ∀ j, ‖e (O i j - dst (f j) i)‖ ≤ W i j * δ) :
    ∃ G : Matrix ι ι ℂ,
      (G.rank : ℝ) ≤ ε * Fintype.card ι ∧
      ∀ i j, ‖e (O i j) - G i j‖ ≤ W i j * ((Fintype.card ι + 1 : ℝ) * δ) := by
  let F := Matrix.of fun i j => dst (f j) i - (V *ᵥ src (f j)) i
  obtain ⟨G, hr, hFG, hGO⟩ := repair O F b
  refine ⟨G.map e, ?_, fun i j => ?_⟩
  · rw [rank_map']
    have h₁ : (Fintype.card ι : ℝ) + F.rank ≤ finrank ℂ E := by
      exact_mod_cast kernel_rank V src dst hri f
    have h₂ : (G.rank : ℝ) ≤ 2 * b.card + F.rank := by exact_mod_cast hr
    linarith
  · rw [Matrix.map_apply]
    have hw0 : 0 ≤ W i j := (norm_nonneg _).trans (hV i j)
    by_cases hn : i ∈ b ∨ j ∈ b
    · rw [hGO i j hn, sub_self, norm_zero]
      positivity
    obtain ⟨hi, hj⟩ := not_or.mp hn
    rw [hFG i hi j hj]
    unfold F
    rw [Matrix.of_apply, ← map_sub, sub_sub_eq_add_sub, add_sub_right_comm, map_add]
    apply (norm_add_le _ _).trans
    have hm : ‖e ((V *ᵥ src (f j)) i)‖ ≤ Fintype.card ι * (W i j * δ) := by
      rw [Matrix.mulVec, dotProduct, map_sum]
      rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
      refine norm_sum_le_of_le _ ?_
      intro k _
      rw [map_mul, norm_mul]
      by_cases h : src (f j) k = 0
      · rw [h, map_zero, norm_zero, mul_zero]
        exact mul_nonneg hw0 hδ
      exact mul_le_mul ((hV _ _).trans (hw j hj k h i)) (hs j hj k) (norm_nonneg _) hw0
    linarith [hd i hi j]

end RankSec

/-! ## Section 3: Coordinatewise padding on the torus (MX.Loc.Padding) -/

section PaddingSec

open Classical

/-- Buffer distance for torus labels. -/
def gap (n : ℕ) (ε R : ℝ) : ℝ := ε * R / (10 ^ 8 * (n + 1))

private lemma gap_nonneg {n : ℕ} {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    0 ≤ gap n ε R := by
  unfold gap; positivity

/-- A buffered label at a single site. -/
private def Padded {S : Type*} {n : ℕ}
    (pos : S → Fin n → UnitAddCircle) (r : ℝ) (label : S → S) (s : S) : Prop :=
  ∀ t, dist (pos s) (pos t) ≤ r → label s = label t

private lemma norm_unitAddCircle_le_abs (x : ℝ) :
    ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le x 0

private lemma norm_unitAddCircle_le_abs_sub_int (x : ℝ) (k : ℤ) :
    ‖(x : UnitAddCircle)‖ ≤ |x - k| := by
  rw [UnitAddCircle.norm_eq]
  exact round_le x k

private lemma unitAddCircle_coe_int_eq_zero (k : ℤ) :
    ((k : ℝ) : UnitAddCircle) = 0 := by
  rw [show (k : ℝ) = k • (1 : ℝ) by simp, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]

private lemma unitAddCircle_dist_torsion_ge {m : ℕ} (hm : 0 < m)
    {a b : Fin m} (hab : a ≠ b) :
    (1 : ℝ) / m ≤
      dist (((a.val : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle)
        (((b.val : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hne : (((a.val : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) -
      (((b.val : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) ≠ 0 := by
    intro h
    have h0 : (((a.val : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) =
        (((b.val : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) :=
      sub_eq_zero.mp h
    have ha : (a.val : ℝ) / (m : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]
      exact ⟨by positivity, (div_lt_one hm0).mpr (by exact_mod_cast a.isLt)⟩
    have hb : (b.val : ℝ) / (m : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]
      exact ⟨by positivity, (div_lt_one hm0).mpr (by exact_mod_cast b.isLt)⟩
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico ha hb).mp h0
    rw [div_left_inj₀ hm0.ne', Nat.cast_inj] at heq
    exact hab (Fin.ext heq)
  have hkill : m • ((((a.val : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) -
      (((b.val : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle)) = 0 := by
    rw [← QuotientAddGroup.mk_sub, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      mul_sub, mul_div_cancel₀ _ hm0.ne', mul_div_cancel₀ _ hm0.ne']
    have : ((a.val : ℝ) - (b.val : ℝ)) = (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℝ) := by push_cast; rfl
    rw [this]
    exact unitAddCircle_coe_int_eq_zero _
  have hfin : IsOfFinAddOrder ((((a.val : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) -
      (((b.val : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle)) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, hkill⟩
  have hord := Nat.le_of_dvd hm (addOrderOf_dvd_of_nsmul_eq_zero hkill)
  have hle := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder (p := (1 : ℝ)) hfin hne
  rw [nsmul_eq_mul] at hle
  rw [dist_eq_norm, div_le_iff₀' hm0]
  exact hle.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hord) (norm_nonneg _))

private lemma padding_circle {ι : Type*} [Fintype ι] {ε R : ℝ}
    (p : ι → UnitAddCircle) (he : 0 < ε) (he' : ε < 1) (hR : 0 < R) (hR' : R ≤ 1) :
    ∃ (code : UnitAddCircle → UnitAddCircle) (bad : Finset ι),
      (∀ t : UnitAddCircle, dist t (code t) ≤ R / 2) ∧
      (bad.card : ℝ) ≤ ε / 2 * Fintype.card ι ∧
      ∀ i ∉ bad, ∀ t : UnitAddCircle, dist (p i) t ≤ ε * R / 10 ^ 6 → code (p i) = code t := by
  let n : ℕ := ⌈1 / R⌉₊
  let m : ℕ := ⌈4 / ε⌉₊
  have hn_ge : 1 / R ≤ (n : ℝ) := Nat.le_ceil _
  have hn_lt : (n : ℝ) < 1 / R + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn_pos : 0 < n := by
    have : (1 : ℝ) ≤ n := (one_le_div hR).mpr hR' |>.trans hn_ge
    exact_mod_cast lt_of_lt_of_le zero_lt_one this
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn_le2 : (n : ℝ) ≤ 2 / R := by
    have h1 : (1 : ℝ) ≤ 1 / R := (one_le_div hR).mpr hR'
    have h2 : 1 / R + 1 / R = 2 / R := by ring
    linarith [hn_lt]
  have hm_ge : 4 / ε ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm_pos : 0 < m := by
    have h4 : (4 : ℝ) < 4 / ε := by
      rw [lt_div_iff₀ he]; linarith
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (h4.le.trans hm_ge)
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm_le5 : (m : ℝ) ≤ 5 / ε := by
    have h1 : (1 : ℝ) ≤ 1 / ε := (one_le_div he).mpr he'.le
    have : 4 / ε + 1 ≤ 5 / ε := by
      have : 4 / ε + 1 / ε = 5 / ε := by ring
      linarith
    linarith [hm_lt]
  let b : ℝ := ε * R / 10 ^ 6
  have hb_pos : 0 < b := by unfold b; positivity
  have h2nb : 2 * ((n : ℝ) * b) < 1 / m := by
    have hnb : (n : ℝ) * b ≤ 2 * ε / 10 ^ 6 := by
      calc (n : ℝ) * b ≤ (2 / R) * (ε * R / 10 ^ 6) :=
            mul_le_mul_of_nonneg_right hn_le2 hb_pos.le
        _ = 2 * ε / 10 ^ 6 := by field_simp
    have hm_inv : ε / 5 ≤ 1 / (m : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hm_rpos, one_mul]
      rw [le_div_iff₀ he] at hm_le5
      linarith
    linarith
  let θ (j : Fin m) : UnitAddCircle := (((j.val : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle)
  let badOf (j : Fin m) : Finset ι := Finset.univ.filter fun i => dist (n • p i) (θ j) ≤ n * b
  have hcard_one : ∀ i : ι, (Finset.univ.filter fun j : Fin m => dist (n • p i) (θ j) ≤ n * b).card ≤ 1 := by
    intro i
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
    by_contra hne
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    have hdist := unitAddCircle_dist_torsion_ge hm_pos hne
    have htri : dist (θ j₁) (θ j₂) ≤ dist (n • p i) (θ j₁) + dist (n • p i) (θ j₂) :=
      dist_triangle_left _ _ _
    linarith
  have hex_j : ∃ j : Fin m, (badOf j).card * m ≤ Fintype.card ι := by
    by_contra! hgt
    haveI : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    have hsum_lt : (∑ _j : Fin m, Fintype.card ι) < ∑ j : Fin m, (badOf j).card * m :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hgt j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Finset.sum_mul] at hsum_lt
    rw [mul_comm m (Fintype.card ι), mul_lt_mul_iff_left₀ hm_pos] at hsum_lt
    have hdouble : ∑ j : Fin m, (badOf j).card =
        ∑ i : ι, (Finset.univ.filter fun j : Fin m => dist (n • p i) (θ j) ≤ n * b).card := by
      simp only [badOf, Finset.card_filter]
      exact Finset.sum_comm
    have hle : ∑ i : ι, (Finset.univ.filter fun j : Fin m => dist (n • p i) (θ j) ≤ n * b).card ≤
        Fintype.card ι := by
      calc _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => hcard_one i
        _ = Fintype.card ι := by simp
    omega
  obtain ⟨j, hj⟩ := hex_j
  let sh : ℝ := (j.val : ℝ) / ((m : ℝ) * n)
  let rep (x : UnitAddCircle) : ℝ := (AddCircle.eq_coe_Ico (x - (sh : UnitAddCircle))).choose
  have hrep_mem (x : UnitAddCircle) : rep x ∈ Set.Ico (0 : ℝ) 1 :=
    (AddCircle.eq_coe_Ico (x - (sh : UnitAddCircle))).choose_spec.1
  have hrep_eq (x : UnitAddCircle) : (rep x : UnitAddCircle) = x - (sh : UnitAddCircle) :=
    (AddCircle.eq_coe_Ico (x - (sh : UnitAddCircle))).choose_spec.2
  let bin (x : UnitAddCircle) : ℕ := ⌊(n : ℝ) * rep x⌋₊
  let code (x : UnitAddCircle) : UnitAddCircle :=
    ((((bin x : ℝ) + 1 / 2) / n + sh : ℝ) : UnitAddCircle)
  refine ⟨code, badOf j, ?_, ?_, ?_⟩
  · intro t
    have h1 : (bin t : ℝ) ≤ (n : ℝ) * rep t :=
      Nat.floor_le (mul_nonneg hn_rpos.le (hrep_mem t).1)
    have h2 : (n : ℝ) * rep t < (bin t : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiff : t - code t = ((rep t - ((bin t : ℝ) + 1 / 2) / n : ℝ) : UnitAddCircle) := by
      rw [QuotientAddGroup.mk_sub, hrep_eq t]
      simp only [code, QuotientAddGroup.mk_add]
      abel
    rw [dist_eq_norm, hdiff]
    refine (norm_unitAddCircle_le_abs _).trans ?_
    have habs : |rep t - ((bin t : ℝ) + 1 / 2) / n| ≤ 1 / (2 * n) := by
      rw [abs_le]
      constructor
      · have : ((bin t : ℝ) + 1 / 2) / n - 1 / (2 * n) = (bin t : ℝ) / n := by field_simp; ring
        have h1' : (bin t : ℝ) / n ≤ rep t := (div_le_iff₀' hn_rpos).mpr h1
        linarith
      · have : ((bin t : ℝ) + 1 / 2) / n + 1 / (2 * n) = ((bin t : ℝ) + 1) / n := by field_simp; ring
        have h2' : rep t < ((bin t : ℝ) + 1) / n := (lt_div_iff₀' hn_rpos).mpr h2
        linarith
    refine habs.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1' : 1 ≤ (n : ℝ) * R := (div_le_iff₀ hR).mp hn_ge
    linarith
  · have hj' : ((badOf j).card : ℝ) * m ≤ Fintype.card ι := by exact_mod_cast hj
    have hdiv : ((badOf j).card : ℝ) ≤ (Fintype.card ι : ℝ) / m :=
      (le_div_iff₀ hm_rpos).mpr hj'
    have hinv : (1 : ℝ) / m ≤ ε / 4 := by
      rw [div_le_div_iff₀ hm_rpos (by norm_num), one_mul]
      rw [div_le_iff₀ he] at hm_ge
      linarith
    have hdiv' : ((badOf j).card : ℝ) ≤ (Fintype.card ι : ℝ) * (1 / m) := by
      rw [← div_eq_mul_one_div]; exact hdiv
    calc ((badOf j).card : ℝ) ≤ Fintype.card ι * (1 / m) := hdiv'
      _ ≤ Fintype.card ι * (ε / 4) := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
      _ ≤ ε / 2 * Fintype.card ι := by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  · intro i hi t ht
    have hnot : (n : ℝ) * b < dist (n • p i) (θ j) :=
      lt_of_not_ge fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hns : (n : ℝ) * sh = (j.val : ℝ) / m := by
      unfold sh; field_simp
    have hnorm_n : ‖(((n : ℝ) * rep (p i) : ℝ) : UnitAddCircle)‖ = dist (n • p i) (θ j) := by
      rw [← nsmul_eq_mul, AddCircle.coe_nsmul, hrep_eq (p i), smul_sub,
        ← AddCircle.coe_nsmul, nsmul_eq_mul, hns, dist_eq_norm]
    have hfloor_lt : (bin (p i) : ℝ) + n * b < (n : ℝ) * rep (p i) := by
      have hge := norm_unitAddCircle_le_abs_sub_int ((n : ℝ) * rep (p i)) (bin (p i) : ℤ)
      have hnn : 0 ≤ (n : ℝ) * rep (p i) - (bin (p i) : ℝ) :=
        sub_nonneg.mpr (Nat.floor_le (mul_nonneg hn_rpos.le (hrep_mem (p i)).1))
      rw [Int.cast_natCast, abs_of_nonneg hnn, hnorm_n] at hge
      linarith
    have hceil_gt : (n : ℝ) * rep (p i) < (bin (p i) : ℝ) + 1 - n * b := by
      have hge := norm_unitAddCircle_le_abs_sub_int ((n : ℝ) * rep (p i)) ((bin (p i) + 1 : ℕ) : ℤ)
      have hnp : (n : ℝ) * rep (p i) - ((bin (p i) : ℝ) + 1) ≤ 0 :=
        sub_nonpos.mpr (Nat.lt_floor_add_one _).le
      rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, abs_of_nonpos hnp, hnorm_n] at hge
      linarith
    let δ : ℝ := (rep t - rep (p i)) - (round (rep t - rep (p i)) : ℝ)
    have hδ_abs : |δ| ≤ b := by
      have heq_sub : ((rep t - rep (p i) : ℝ) : UnitAddCircle) = t - p i := by
        rw [QuotientAddGroup.mk_sub, hrep_eq t, hrep_eq (p i)]
        abel
      have hnorm_δ : |δ| = dist t (p i) := by
        rw [← UnitAddCircle.norm_eq, heq_sub, dist_eq_norm]
      rw [hnorm_δ, dist_comm]
      exact ht
    have hδ_le : -b ≤ δ ∧ δ ≤ b := abs_le.mp hδ_abs
    have hbin_lt_n : bin (p i) < n := by
      have hlt : (n : ℝ) * rep (p i) < n := by
        calc (n : ℝ) * rep (p i) < (n : ℝ) * 1 := mul_lt_mul_of_pos_left (hrep_mem (p i)).2 hn_rpos
          _ = n := mul_one _
      exact (Nat.floor_lt (mul_nonneg hn_rpos.le (hrep_mem (p i)).1)).mpr hlt
    have hmid_lo : (bin (p i) : ℝ) < (n : ℝ) * (rep (p i) + δ) := by
      have : (n : ℝ) * (-b) ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_left hδ_le.1 hn_rpos.le
      nlinarith
    have hmid_hi : (n : ℝ) * (rep (p i) + δ) < (bin (p i) : ℝ) + 1 := by
      have : (n : ℝ) * δ ≤ (n : ℝ) * b := mul_le_mul_of_nonneg_left hδ_le.2 hn_rpos.le
      nlinarith
    have hmem_mid : rep (p i) + δ ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]
      constructor
      · have h0 : (0 : ℝ) ≤ (bin (p i) : ℝ) := Nat.cast_nonneg _
        nlinarith
      · have h1 : (bin (p i) : ℝ) + 1 ≤ n := by exact_mod_cast hbin_lt_n
        nlinarith
    have hmem_t : rep t ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]; exact hrep_mem t
    have hcoe_eq : ((rep (p i) + δ : ℝ) : UnitAddCircle) = (rep t : UnitAddCircle) := by
      have : rep (p i) + δ = rep t - (round (rep t - rep (p i)) : ℝ) := by unfold δ; ring
      rw [this, QuotientAddGroup.mk_sub, unitAddCircle_coe_int_eq_zero, sub_zero]
    have hrep_t : rep t = rep (p i) + δ :=
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico hmem_mid hmem_t).mp hcoe_eq).symm
    have hbin_eq : bin t = bin (p i) := by
      unfold bin
      rw [hrep_t]
      exact Nat.floor_eq_iff (mul_nonneg hn_rpos.le hmem_mid.1) |>.mpr ⟨hmid_lo.le, hmid_hi⟩
    simp only [code, hbin_eq]

private lemma padding_aux {ι S : Type*} [Fintype ι] [Nonempty S] {n : ℕ} {ε R : ℝ}
    (pos : S → Fin n → UnitAddCircle)
    (p : ι → S) (he : 0 < ε) (he' : ε ≤ 1) (hR : 0 < R) (hR' : R ≤ 1) :
    ∃ (label : S → S) (bad : Finset ι),
      (∀ s, dist (pos s) (pos (label s)) ≤ R) ∧
      (bad.card : ℝ) ≤ ε / 8 * Fintype.card ι ∧
      ∀ i ∉ bad, Padded pos (gap n ε R) label (p i) := by
  let δ : ℝ := ε / (8 * (n + 1))
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hδ_lt : δ < 1 := by
    unfold δ
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  choose code B hnear hcard hbuf using fun k : Fin n =>
    padding_circle (ε := δ) (R := R) (fun i => pos (p i) k) hδ_pos hδ_lt hR hR'
  let addr s k := code k (pos s k)
  let label s := Function.invFun addr (addr s)
  refine ⟨label, Finset.univ.biUnion B, ?_, ?_, ?_⟩
  · intro s
    rw [dist_pi_le_iff hR.le]
    intro k
    have heq : addr (label s) = addr s := Function.invFun_eq ⟨s, rfl⟩
    have hn a : dist (pos a k) (addr a k) ≤ R / 2 := hnear k (pos a k)
    have h := hn (label s)
    rw [heq] at h
    exact (dist_triangle_right _ _ _).trans (by linarith [hn s])
  · calc
      ((Finset.univ.biUnion B).card : ℝ) ≤ ∑ k : Fin n, ((B k).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin n, (δ / 2 * Fintype.card ι) := Finset.sum_le_sum fun k _ => hcard k
      _ = (n : ℝ) * (δ / 2 * Fintype.card ι) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ε / 8 * Fintype.card ι := by
        unfold δ
        have hfrac : (n : ℝ) / (n + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have hstep : (n : ℝ) * (ε / (8 * (n + 1)) / 2) =
            ((n : ℝ) / (n + 1 : ℝ)) * (ε / 16) := by field_simp; ring
        rw [← mul_assoc, hstep]
        have : ((n : ℝ) / (n + 1 : ℝ)) * (ε / 16) ≤ ε / 8 := by
          calc ((n : ℝ) / (n + 1 : ℝ)) * (ε / 16) ≤ 1 * (ε / 16) :=
                mul_le_mul_of_nonneg_right hfrac (by positivity)
            _ ≤ ε / 8 := by linarith
        exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
  · intro i hi t hd
    apply congrArg (Function.invFun addr)
    funext k
    have hi' : i ∉ B k := fun h => hi (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, h⟩)
    apply hbuf k i hi'
    refine (dist_le_pi_dist _ _ k).trans (hd.trans ?_)
    unfold gap δ
    rw [show ε / (8 * (n + 1)) * R / 10 ^ 6 = ε * R / (8 * 10 ^ 6 * (n + 1)) by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith)

/-- Choose labels padded for both a source and target sample. -/
private lemma padding {ι S : Type*} [Fintype ι] [Nonempty S] {n : ℕ} {ε R : ℝ}
    (pos : S → Fin n → UnitAddCircle)
    (src dst : ι → S) (he : 0 < ε) (he' : ε ≤ 1) (hR : 0 < R) :
    ∃ (label : S → S) (bad : Finset ι),
      (∀ s, dist (pos s) (pos (label s)) ≤ R) ∧
      (bad.card : ℝ) ≤ ε / 4 * Fintype.card ι ∧
      (∀ i ∉ bad, Padded pos (gap n ε R) label (src i)) ∧
      (∀ i ∉ bad, Padded pos (gap n ε R) label (dst i)) := by
  rcases le_total 1 R with h | h
  · refine ⟨fun _ => Classical.ofNonempty, ∅, ?_, ?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    · intro s
      apply (dist_pi_le_iff hR.le).mpr
      intro k
      rw [dist_eq_norm]
      have h1 := AddCircle.norm_le_half_period (1 : ℝ) (x := pos s k - pos Classical.ofNonempty k) one_ne_zero
      rw [abs_one] at h1
      linarith
    · rw [Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨label, b, hnear, hc, hp⟩ := padding_aux pos (Sum.elim src dst) he he' hR h
  refine ⟨label, b.image (Sum.elim id id), hnear, ?_, fun i hi => hp (Sum.inl i) ?_,
    fun i hi => hp (Sum.inr i) ?_⟩
  · rw [Fintype.card_sum] at hc
    exact (Nat.cast_le.mpr Finset.card_image_le).trans (by push_cast at hc; linarith)
  · exact fun hb => hi (Finset.mem_image.mpr ⟨Sum.inl i, hb, rfl⟩)
  · exact fun hb => hi (Finset.mem_image.mpr ⟨Sum.inr i, hb, rfl⟩)

end PaddingSec

/-! ## Section 4: Peak sums and analytic cutoff bounds (MX.Loc.{Peaks, Cutoff}) -/

section PeaksCutoffSec

/-- Configuration of sites and their addresses at a particular complex place. -/
structure ArrayData (X : PV) (S : Type) [Fintype S] (n : ℕ) where
  e : ℂ ≃+* ℂ
  L : ℝ
  pt : S → X.pts
  pos : S → Fin n → UnitAddCircle
  large : 100 ≤ L
  ambient : letI : Fintype X.ι := X.fin; (Fintype.card X.ι : ℝ) ≤ L
  many : (Fintype.card S : ℝ) ≤ Real.exp (L ^ 3)
  sep : ∀ x y, x ≠ y → Real.exp (-L ^ 2) ≤ dist (pos x) (pos y)
  metric : letI : Fintype X.ι := X.fin
    ∀ x y, 4 * dist (pos x) (pos y) ^ 2 / L ≤
      X.chord (.inf e) (pt x) (pt y) ^ 2 / (8 * (Fintype.card X.ι + 1))

namespace ArrayData

variable {X : PV} {S : Type} [Fintype S] {n : ℕ} (G : ArrayData X S n)

private abbrev w : World := World.inf G.e

/-- Sum over a subset of the peaks. -/
private def burst (N : ℕ) (s : Finset S) : X.pts → ℂ :=
  ∑ x ∈ s, peak X G.e (G.pt x) ^ N

private lemma burst_mem (N : ℕ) (s : Finset S) : G.burst N s ∈ X.forms N := by
  apply Submodule.sum_mem
  intro x _
  simpa using PV.pow_mem (peak_mem X G.e (G.pt x)) N

variable {σ : Type}

/-- Arc through a site, with coordinate control on a tiny polydisc. -/
structure Fits (x : S) (t : SAV.PV.Arc X σ) : Prop where
  base : t.base = G.pt x
  bound (i : X.ι) (hi : X.Peak G.w (G.pt x) i) (j : X.ι) :
    G.w.Gauss (fun _ => Real.exp (-G.L ^ 4)) (t.aff i j) 2

/-- The utility of the peak sums at high powers. -/
structure Cutoff : Prop where
  unit {σ : Type} [Finite σ] {x : S} {t : SAV.PV.Arc X σ}
    (ht : G.Fits x t) (N : ℕ) (hN : Real.exp (G.L ^ 4) ≤ N) :
    IsUnit (t.form N (G.burst N Finset.univ))
  approx {σ : Type} [Finite σ] {x : S} {t : SAV.PV.Arc X σ}
    (ht : G.Fits x t) (N : ℕ) (hN : Real.exp (G.L ^ 4) ≤ N)
    {τ b : ℝ} (hτ : G.L ^ 5 ≤ τ) (hb : 0 ≤ b) (hmesh : τ * G.L ^ 10 ≤ N * b ^ 2)
    (s : Finset S) (hs : ∀ y, dist (G.pos x) (G.pos y) ≤ b → (x ∈ s ↔ y ∈ s))
    (a : σ →₀ ℕ) (ha : (a.degree : ℝ) ≤ τ) [DecidableEq S] :
    G.w.v (MvPowerSeries.coeff a ((if x ∈ s then 1 else 0) -
      t.form N (G.burst N s) * (t.form N (G.burst N Finset.univ))⁻¹)) ≤ Real.exp (-4 * τ)

private def r : ℝ := Real.exp (-G.L ^ 4)
private def ρ : ℝ := G.r * G.r

private lemma L_pos : 0 < G.L := by linarith [G.large]
private lemma r_pos : 0 < G.r := Real.exp_pos _
private lemma ρ_pos : 0 < G.ρ := mul_pos G.r_pos G.r_pos
private lemma r_le_one : G.r ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg G.L_pos.le 4))

private def ell (t : SAV.PV.Arc X σ) (y : S) : MvPowerSeries σ ℂ :=
  t.form 1 (peak X G.e (G.pt y))

private def ratio (t : SAV.PV.Arc X σ) (x y : S) : MvPowerSeries σ ℂ :=
  G.ell t y * (G.ell t x)⁻¹

private def centerRatio (x y : S) : ℂ :=
  peak X G.e (G.pt y) (G.pt x) / peak X G.e (G.pt x) (G.pt x)

private lemma center_bound (x y : S) :
    G.w.v (G.centerRatio x y) ≤ 1 - 4 * dist (G.pos x) (G.pos y) ^ 2 / G.L := by
  letI : Fintype X.ι := X.fin
  rw [centerRatio, map_div₀, dist_comm]
  exact (peak_decay X G.e (G.pt y) (G.pt x)).trans (sub_le_sub_left (G.metric y x) _)

private lemma ell_aff (t : SAV.PV.Arc X σ) (y : S) (i : X.ι) :
    letI : Fintype X.ι := X.fin
    G.ell t y * Ring.inverse (t.coord i) =
      ∑ j, MvPowerSeries.C (peakCoeff X G.e (G.pt y) j) * t.aff i j := by
  letI : Fintype X.ι := X.fin
  rw [ell, peak, SAV.PV.Inf.form_sum _ _
    (fun j _ => (X.forms 1).smul_mem _ (PV.var_mem X j)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [SAV.PV.Inf.form_smul _ _ (PV.var_mem X j), SAV.PV.Inf.form_var, Algebra.smul_def,
    MvPowerSeries.algebraMap_apply, mul_assoc]
  rfl

private lemma mvps_cancel {f : MvPowerSeries σ ℂ} (hf : IsUnit f) : f * f⁻¹ = 1 :=
  MvPowerSeries.mul_inv_cancel f ((hf.map MvPowerSeries.constantCoeff).ne_zero)

variable {G} {t : SAV.PV.Arc X σ} {x : S} (ht : G.Fits x t)
include ht

private lemma self_unit : IsUnit (G.ell t x) :=
  t.unit_form.mpr (by rw [ht.base]; exact peak_ne X G.e (G.pt x))

private lemma ratio_self : G.ratio t x x = 1 :=
  mvps_cancel (self_unit ht)

private lemma self_mul_ratio (y : S) : G.ell t x * G.ratio t x y = G.ell t y := by
  rw [ratio, mul_left_comm, mvps_cancel (self_unit ht), mul_one]

variable [Finite σ]

private lemma normalized :
    ∃ u : MvPowerSeries σ ℂ, ∀ y : S,
      MvPowerSeries.constantCoeff (G.ell t y * u) = G.centerRatio x y ∧
      G.w.Gauss (fun _ => G.r) (G.ell t y * u) (2 * G.L) := by
  letI : Fintype X.ι := X.fin
  obtain ⟨i, hi⟩ := PVU.exists_peak X G.w (G.pt x)
  let c := X.coord (G.pt x) i / peak X G.e (G.pt x) (G.pt x)
  have hc : G.w.v c ≤ 1 := by
    unfold c
    rw [map_div₀, hi, div_le_one (G.w.v.pos_iff.mpr (peak_ne X G.e (G.pt x)))]
    exact peak_self_ge X G.e (G.pt x)
  refine ⟨Ring.inverse (t.coord i) * MvPowerSeries.C c, fun y => ⟨?_, ?_⟩⟩
  · rw [← mul_assoc, map_mul, MvPowerSeries.constantCoeff_C, ← SAV.Aug.res_series, ell,
      map_mul, t.res_form, SAV.Aug.map_inverse, t.reduce, ht.base, Ring.inverse_eq_inv,
      centerRatio]
    dsimp [c]
    have hne : X.coord (G.pt x) i ≠ 0 := PVU.peak_ne hi
    field_simp [hne]
  · rw [← mul_assoc, G.ell_aff]
    have h := G.w.gauss_sum Finset.univ (show 0 ≤ (2 : ℝ) by norm_num) (fun j _ =>
      ((G.w.gauss_C _ (peakCoeff X G.e (G.pt y) j)).mul (ht.bound i hi j)).mono
        (by linarith [show G.w.v (peakCoeff X G.e (G.pt y) j) ≤ 1 from peakCoeff_le X G.e (G.pt y) j]))
    apply (h.mul ((G.w.gauss_C _ c).mono hc)).mono
    rw [w, W.loss_inf, Finset.card_univ]
    linarith [G.ambient]

private lemma ratio_bound (y : S) (hne : x ≠ y) :
    G.w.Gauss (fun _ => G.ρ) (G.ratio t x y)
      (Real.exp (-(dist (G.pos x) (G.pos y) ^ 2 / G.L))) := by
  obtain ⟨u, hu⟩ := normalized ht
  let d z := dist (G.pos x) (G.pos z) ^ 2 / G.L
  have hc z : G.w.v (G.centerRatio x z) ≤ 1 - 4 * d z := by
    simpa [d, mul_div_assoc] using G.center_bound x z
  have hd z : 0 ≤ d z := div_nonneg (sq_nonneg _) G.L_pos.le
  have hdy : d y < 1 := by linarith [hc y, G.w.v.nonneg (G.centerRatio x y)]
  have he z : G.w.Gauss (fun _ => G.ρ)
      (G.ell t z * u - MvPowerSeries.C (G.centerRatio x z)) (d y) := by
    have hbase := (hu z).2.sub' (G.w.gauss_C _ (G.centerRatio x z))
    apply (hbase.shrink (by rw [map_sub, (hu z).1, MvPowerSeries.constantCoeff_C, sub_self])
      G.r_pos G.r_le_one).mono
    have hcz : G.w.v (G.centerRatio x z) ≤ 1 := by linarith [hc z, hd z]
    have hsep : Real.exp (-G.L ^ 2) ≤ dist (G.pos x) (G.pos y) := G.sep x y hne
    have hdy_lb : Real.exp (-2 * G.L ^ 2) / G.L ≤ d y := by
      unfold d
      refine div_le_div_of_nonneg_right ?_ G.L_pos.le
      calc Real.exp (-2 * G.L ^ 2) = Real.exp (-G.L ^ 2) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ dist (G.pos x) (G.pos y) ^ 2 :=
            pow_le_pow_left₀ (Real.exp_pos _).le hsep 2
    have hL := G.large
    have hexp_gap : (2 * G.L + 1) * G.L ≤ Real.exp (G.L ^ 4 - 2 * G.L ^ 2) := by
      have h1 := Real.add_one_le_exp (G.L ^ 4 - 2 * G.L ^ 2)
      have hL2 : (100 : ℝ) ^ 2 ≤ G.L ^ 2 := by nlinarith
      nlinarith [sq_nonneg (G.L ^ 2 - 100 ^ 2)]
    have hle : G.r * (2 * G.L + G.w.v (G.centerRatio x z)) ≤ Real.exp (-2 * G.L ^ 2) / G.L := by
      rw [le_div_iff₀ G.L_pos, r]
      calc Real.exp (-G.L ^ 4) * (2 * G.L + G.w.v (G.centerRatio x z)) * G.L
          ≤ Real.exp (-G.L ^ 4) * ((2 * G.L + 1) * G.L) := by
            have : (2 * G.L + G.w.v (G.centerRatio x z)) * G.L ≤ (2 * G.L + 1) * G.L :=
              mul_le_mul_of_nonneg_right (by linarith) G.L_pos.le
            nlinarith [Real.exp_pos (-G.L ^ 4)]
        _ ≤ Real.exp (-G.L ^ 4) * Real.exp (G.L ^ 4 - 2 * G.L ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_gap (Real.exp_pos _).le
        _ = Real.exp (-2 * G.L ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    exact hle.trans hdy_lb
  have hx := he x
  rw [centerRatio, div_self (peak_ne X G.e (G.pt x)), map_one] at hx
  have hy := (he y).add' (G.w.gauss_C _ (G.centerRatio x y))
  rw [sub_add_cancel] at hy
  have heq : G.ell t y * u * (G.ell t x * u)⁻¹ = G.ratio t x y := by
    have hi := mvps_cancel (hx.isUnit_one hdy (fun _ => G.ρ_pos))
    calc
      _ = G.ratio t x y * ((G.ell t x * u) * (G.ell t x * u)⁻¹) := by
        rw [← self_mul_ratio ht y]; ring
      _ = _ := by rw [hi, mul_one]
  rw [← heq]
  apply (hy.mul (hx.inv_one hdy)).mono
  apply le_trans _ (Real.add_one_le_exp (-(d y)))
  rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < 1 - d y)]
  linarith [hc y, hd y, sq_nonneg (d y)]

private def rel (G : ArrayData X S n) (t : SAV.PV.Arc X σ) (x : S) (N : ℕ) (s : Finset S) :
    MvPowerSeries σ ℂ :=
  ∑ y ∈ s, G.ratio t x y ^ N

omit [Finite σ] in
private lemma form_burst (N : ℕ) (s : Finset S) :
    t.form N (G.burst N s) = G.ell t x ^ N * G.rel t x N s := by
  have h (y : S) : peak X G.e (G.pt y) ^ N ∈ X.forms N := by
    simpa using PV.pow_mem (peak_mem X G.e (G.pt y)) N
  rw [burst, rel, SAV.PV.Inf.form_sum _ _ (fun y _ => h y), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_pow, self_mul_ratio ht]
  simpa [ell] using t.form_pow (peak_mem X G.e (G.pt y)) N

private lemma gauss_rel (N : ℕ) (s : Finset S)
    (b : ℝ) (hb : 0 ≤ b) (hx : x ∉ s) (hs : ∀ y ∈ s, b ≤ dist (G.pos x) (G.pos y)) :
    G.w.Gauss (fun _ => G.ρ) (G.rel t x N s)
      (Real.exp (G.L ^ 3) * Real.exp (-(N * b ^ 2 / G.L))) := by
  have h (y) (hy : y ∈ s) : G.w.Gauss (fun _ => G.ρ)
      (G.ratio t x y ^ N) (Real.exp (-(N * b ^ 2 / G.L))) := by
    apply ((ratio_bound ht y (by rintro rfl; exact hx hy)).pow N).mono
    rw [← Real.exp_nat_mul, mul_neg, ← mul_div_assoc]
    have := hs y hy
    have hL : 0 < G.L := G.L_pos
    gcongr
  apply (G.w.gauss_sum s (Real.exp_pos _).le h).mono
  rw [w, W.loss_inf]
  gcongr
  exact (Nat.cast_le.mpr (Finset.card_le_univ s)).trans G.many

private lemma near_one (N : ℕ) (hN : Real.exp (G.L ^ 4) ≤ N) :
    G.w.Gauss (fun _ => G.ρ) (G.rel t x N Finset.univ - 1) (1 / 2) := by
  classical
  have heq : G.rel t x N Finset.univ - 1 = G.rel t x N (Finset.univ.erase x) := by
    rw [rel, rel, ← Finset.sum_erase_add _ _ (Finset.mem_univ x), ratio_self ht, one_pow, add_sub_cancel_right]
  rw [heq]
  apply (gauss_rel ht N (Finset.univ.erase x) (Real.exp (-G.L ^ 2)) (Real.exp_pos _).le
    (Finset.notMem_erase _ _) (fun y hy => G.sep _ _ (Finset.mem_erase.mp hy).1.symm)).mono
  have hL := G.large
  have hL_pos := G.L_pos
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hdiff_nn : 0 ≤ G.L ^ 4 - 2 * G.L ^ 2 := by
    have : G.L ^ 2 ≥ 100 ^ 2 := by nlinarith
    nlinarith
  have hquad : (G.L ^ 3 + 1) * G.L ≤ Real.exp (G.L ^ 4 - 2 * G.L ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg hdiff_nn 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, pow_zero, div_one, pow_one, Nat.cast_ofNat] at hsum
    have hL2 : (100 : ℝ) ^ 2 ≤ G.L ^ 2 := by nlinarith
    have hhalf : G.L ^ 4 / 2 ≤ G.L ^ 4 - 2 * G.L ^ 2 := by nlinarith
    have hsq : (G.L ^ 4 / 2) ^ 2 ≤ (G.L ^ 4 - 2 * G.L ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    have hL8 : (G.L ^ 3 + 1) * G.L ≤ (G.L ^ 4 / 2) ^ 2 / 2 := by nlinarith [sq_nonneg G.L]
    linarith [hsum, hsq, hL8]
  have hNb : G.L ^ 3 + 1 ≤ (N : ℝ) * Real.exp (-G.L ^ 2) ^ 2 / G.L := by
    rw [le_div_iff₀ hL_pos]
    calc (G.L ^ 3 + 1) * G.L ≤ Real.exp (G.L ^ 4 - 2 * G.L ^ 2) := hquad
      _ = Real.exp (G.L ^ 4) * Real.exp (-G.L ^ 2) ^ 2 := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ (N : ℝ) * Real.exp (-G.L ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hN (sq_nonneg _)
  calc Real.exp (G.L ^ 3) * Real.exp (-((N : ℝ) * Real.exp (-G.L ^ 2) ^ 2 / G.L))
      = Real.exp (G.L ^ 3 - (N : ℝ) * Real.exp (-G.L ^ 2) ^ 2 / G.L) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 / 2 := by rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp1

private lemma unit_rel (N : ℕ) (hN : Real.exp (G.L ^ 4) ≤ N) :
    IsUnit (G.rel t x N Finset.univ) :=
  (near_one ht N hN).isUnit_one (by norm_num) (fun _ => G.ρ_pos)

private lemma unit_burst (N : ℕ) (hN : Real.exp (G.L ^ 4) ≤ N) :
    IsUnit (t.form N (G.burst N Finset.univ)) := by
  rw [form_burst ht]
  exact ((self_unit ht).pow _).mul (unit_rel ht N hN)

private lemma quotient_burst (N : ℕ) (hN : Real.exp (G.L ^ 4) ≤ N) (s : Finset S) :
    t.form N (G.burst N s) * (t.form N (G.burst N Finset.univ))⁻¹ =
      G.rel t x N s * (G.rel t x N Finset.univ)⁻¹ := by
  apply (unit_burst ht N hN).mul_left_cancel
  rw [mul_left_comm, mvps_cancel (unit_burst ht N hN), mul_one, form_burst ht, form_burst ht,
    mul_assoc, mul_left_comm (G.rel t x N Finset.univ), mvps_cancel (unit_rel ht N hN), mul_one]

private lemma cutoff_error (N : ℕ) (hN : Real.exp (G.L ^ 4) ≤ N)
    (b : ℝ) (hb : 0 ≤ b)
    (s : Finset S) (hs : ∀ y, dist (G.pos x) (G.pos y) ≤ b → (x ∈ s ↔ y ∈ s))
    [DecidableEq S] :
    G.w.Gauss (fun _ => G.ρ)
      ((if x ∈ s then 1 else 0) - t.form N (G.burst N s) * (t.form N (G.burst N Finset.univ))⁻¹)
      (Real.exp (G.L ^ 3) * Real.exp (-(N * b ^ 2 / G.L)) * 2) := by
  have hd : G.w.Gauss (fun _ => G.ρ) (G.rel t x N Finset.univ)⁻¹ 2 := by
    convert (near_one ht N hN).inv_one (by norm_num) using 1
    norm_num
  rw [quotient_burst ht N hN]
  split
  · rename_i hx
    rw [← mvps_cancel (unit_rel ht N hN), ← sub_mul,
      show G.rel t x N Finset.univ - G.rel t x N s = G.rel t x N sᶜ from
        sub_eq_iff_eq_add.mpr (Finset.sum_compl_add_sum _ _).symm]
    exact (gauss_rel ht N sᶜ b hb (by simpa) (fun y hy => le_of_not_gt fun h =>
      Finset.mem_compl.mp hy ((hs y h.le).mp hx))).mul hd
  · rename_i hx
    rw [zero_sub]
    exact ((gauss_rel ht N s b hb hx (fun y hy => le_of_not_gt fun h =>
      hx ((hs y h.le).mpr hy))).mul hd).neg

omit ht

lemma cutoff (G : ArrayData X S n) : G.Cutoff where
  unit ht N hN := unit_burst ht N hN
  approx := by
    intro σ _ x t ht N hN τ b hτ hb hmesh s hs a ha _
    have hp : 0 < G.ρ := G.ρ_pos
    apply le_of_mul_le_mul_right _ (pow_pos hp a.degree)
    apply ((cutoff_error ht N hN b hb s hs).coeff_uniform hp a).trans
    rw [ρ, r, ← Real.exp_add (-G.L ^ 4), ← Real.exp_nat_mul]
    have hL := G.large
    have hL_pos := G.L_pos
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hL2 : (100 : ℝ) ^ 2 ≤ G.L ^ 2 := by nlinarith
    have hL4 : (100 : ℝ) ^ 4 ≤ G.L ^ 4 := by nlinarith
    have hL5 : (100 : ℝ) ^ 5 ≤ G.L ^ 5 := by nlinarith
    have hL10 : 6 * G.L + 2 * G.L ^ 5 ≤ G.L ^ 10 := by
      have : G.L ^ 5 * G.L ^ 5 = G.L ^ 10 := by ring
      nlinarith
    have hτ_pos : 0 ≤ τ := by linarith [hτ, hL5]
    have h1_le : 1 + G.L ^ 3 + 4 * τ + 2 * G.L ^ 4 * (a.degree : ℝ) ≤
        τ * (6 + 2 * G.L ^ 4) := by
      have h1 : (1 : ℝ) ≤ τ := by linarith [hτ, hL5]
      have h2 : G.L ^ 3 ≤ τ := by nlinarith [hτ, hL2]
      have h3 : 2 * G.L ^ 4 * (a.degree : ℝ) ≤ 2 * G.L ^ 4 * τ :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      linarith
    have hmain : 1 + G.L ^ 3 + 4 * τ + 2 * G.L ^ 4 * (a.degree : ℝ) ≤
        (N : ℝ) * b ^ 2 / G.L := by
      rw [le_div_iff₀ hL_pos]
      calc (1 + G.L ^ 3 + 4 * τ + 2 * G.L ^ 4 * (a.degree : ℝ)) * G.L
          ≤ (τ * (6 + 2 * G.L ^ 4)) * G.L := mul_le_mul_of_nonneg_right h1_le hL_pos.le
        _ = τ * (6 * G.L + 2 * G.L ^ 5) := by ring
        _ ≤ τ * G.L ^ 10 := mul_le_mul_of_nonneg_left hL10 hτ_pos
        _ ≤ (N : ℝ) * b ^ 2 := hmesh
    calc Real.exp (G.L ^ 3) * Real.exp (-((N : ℝ) * b ^ 2 / G.L)) * 2
        ≤ Real.exp (G.L ^ 3) * Real.exp (-((N : ℝ) * b ^ 2 / G.L)) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = Real.exp (1 + G.L ^ 3 - (N : ℝ) * b ^ 2 / G.L) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-4 * τ + (a.degree : ℝ) * (-G.L ^ 4 + -G.L ^ 4)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-4 * τ) * Real.exp ((a.degree : ℝ) * (-G.L ^ 4 + -G.L ^ 4)) :=
          Real.exp_add ..

end ArrayData
end PeaksCutoffSec

/-! ## Section 5: Packet multiplication localization and scale criteria (MX.Loc.{Packet, Criteria}) -/

section PacketCriteriaSec

open Classical

/-- Indices for reading packets. -/
structure Rows (ι B σ : Type*) where
  site : ι → B
  idx : ι → σ →₀ ℕ
  down : ∀ i, ∀ a ≤ idx i, ∃ k, site k = site i ∧ idx k = a

namespace Rows

variable {ι B σ : Type*} (q : Rows ι B σ)

private lemma anti [Fintype ι] (i : ι) :
    (Finset.HasAntidiagonal.antidiagonal (q.idx i)).card ≤ Fintype.card ι := by
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_surjOn (fun k => (q.idx k, q.idx i - q.idx k))
  rintro ⟨a, b⟩ hab
  have h : a + b = q.idx i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  obtain ⟨k, _, hk⟩ := q.down i a (by rw [← h]; exact le_self_add)
  refine ⟨k, Finset.mem_univ _, ?_⟩
  simp [hk, ← h]

/-- Entry weights, for bookkeeping without an explicit change of basis. -/
def Weights (W : ι → ι → ℝ) : Prop :=
  ∀ i k, q.idx k ≤ q.idx i → ∀ j, W k j ≤ W i j ∧ W j i ≤ W j k

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

private def take (src : B → E →ₗ[ℂ] MvPowerSeries σ ℂ) : E →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun i => (MvPowerSeries.coeff (q.idx i)).comp (src (q.site i))

private lemma mul_support (src : B → E →ₗ[ℂ] MvPowerSeries σ ℂ)
    (r : E) (j : ι) [DecidableEq ι] (hrs : q.take src r = Pi.single j 1)
    (i : ι) (m : MvPowerSeries σ ℂ)
    (hne : MvPowerSeries.coeff (q.idx i) (src (q.site i) r * m) ≠ 0) :
    q.site j = q.site i ∧ q.idx j ≤ q.idx i := by
  rw [MvPowerSeries.coeff_mul] at hne
  obtain ⟨p, hp, hp'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hle : p.1 ≤ q.idx i := by rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]; exact le_self_add
  obtain ⟨k, hsite, hidx⟩ := q.down _ _ hle
  have h : q.take src r k ≠ 0 := by
    rw [← hsite, ← hidx] at hp'
    exact left_ne_zero_of_mul hp'
  have : k = j := by simpa [hrs, Pi.single_apply] using h
  subst j
  exact ⟨hsite, hidx ▸ hle⟩

variable [Fintype ι] (e : ℂ →+* ℂ)

private lemma mul_bound (src : B → E →ₗ[ℂ] MvPowerSeries σ ℂ)
    (r : E) (i : ι) (m : MvPowerSeries σ ℂ)
    {A δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ k, q.idx k ≤ q.idx i → ‖e (q.take src r k)‖ ≤ A)
    (hm : ∀ k, ‖e (MvPowerSeries.coeff (q.idx k) m)‖ ≤ δ) :
    ‖e (MvPowerSeries.coeff (q.idx i) (src (q.site i) r * m))‖ ≤ A * (Fintype.card ι * δ) := by
  have ha0 : 0 ≤ A := (norm_nonneg _).trans (ha i le_rfl)
  rw [MvPowerSeries.coeff_mul, map_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => A * δ) ?_).trans ?_
  · intro p hp
    rw [map_mul, norm_mul]
    have h₁ : p.1 ≤ q.idx i := by rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]; exact le_self_add
    have h₂ : p.2 ≤ q.idx i := by rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]; exact le_add_self
    obtain ⟨k, hsite, hidx⟩ := q.down _ _ h₁
    obtain ⟨l, _, hl⟩ := q.down _ _ h₂
    rw [← hsite, ← hidx, ← hl]
    exact mul_le_mul (ha k (hidx ▸ h₁)) (hm l) (norm_nonneg _) ha0
  · rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm _ A]
    gcongr
    exact q.anti i

variable {S : Type*} [DecidableEq S]

private def Cut (δ : ℝ) (src : B → E →ₗ[ℂ] MvPowerSeries σ ℂ)
    (lab : B → S) (ok : B → Prop) (s : S) (r f : E) : Prop :=
  ∀ x, ∃ m, src x f = src x r * m ∧
    (ok x → ∀ k, ‖e (MvPowerSeries.coeff (q.idx k) ((if lab x = s then 0 else 1) - m))‖ ≤ δ)

private lemma cut_bound (src : B → E →ₗ[ℂ] MvPowerSeries σ ℂ) (lab : B → S) (ok : B → Prop)
    (s : S) (r f : E) {δ : ℝ} (hδ : 0 ≤ δ) (hcut : q.Cut e δ src lab ok s r f)
    (i : ι) (hi : ok (q.site i)) {A : ℝ}
    (ha : ∀ k, q.idx k ≤ q.idx i → ‖e (q.take src r k)‖ ≤ A) :
    ‖e ((if lab (q.site i) = s then 0 else q.take src r i) - q.take src f i)‖ ≤
      A * (Fintype.card ι * δ) := by
  obtain ⟨m, hr, hm⟩ := hcut (q.site i)
  have h := q.mul_bound e src r i _ hδ ha (hm hi)
  rw [mul_sub, ← hr, map_sub] at h
  split <;> rename_i hh
  · rw [if_pos hh, mul_zero, map_zero] at h; exact h
  · rw [if_neg hh, mul_one] at h; exact h

variable [DecidableEq ι] [FiniteDimensional ℂ E]

private lemma localize
    (V : Matrix ι ι ℂ)
    (W : ι → ι → ℝ) (hw : q.Weights W)
    (hV : ∀ i j, ‖e (V i j)‖ ≤ W i j)
    (src dst : B → E →ₗ[ℂ] MvPowerSeries σ ℂ)
    {ε δ η : ℝ} (hδ : 0 ≤ δ)
    (hdim : (Module.finrank ℂ E : ℝ) ≤ (1 + ε / 2) * Fintype.card ι)
    (herror : (Fintype.card ι + 1 : ℝ) * (Fintype.card ι * δ) ≤ η)
    (left right : B → S) (ok ok' : B → Prop)
    (b : Finset ι) (hb : (b.card : ℝ) ≤ ε / 4 * Fintype.card ι)
    (hleft : ∀ i ∉ b, ok (q.site i)) (hright : ∀ i ∉ b, ok' (q.site i))
    (r f : ι → E)
    (hrs : ∀ i j, MvPowerSeries.coeff (q.idx i) (src (q.site i) (r j)) = if i = j then 1 else 0)
    (hrd : ∀ i j, MvPowerSeries.coeff (q.idx i) (dst (q.site i) (r j)) = V i j)
    (hcuts : ∀ j, q.Cut e δ src left ok (left (q.site j)) (r j) (f j))
    (hcutd : ∀ j, q.Cut e δ dst right ok' (left (q.site j)) (r j) (f j)) :
    ∃ F : Matrix ι ι ℂ, (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
      ∀ i j, ‖(if right (q.site i) = left (q.site j) then 0 else e (V i j)) - F i j‖ ≤
        W i j * η := by
  let O := Matrix.of fun i j => if right (q.site i) = left (q.site j) then 0 else V i j
  have hs j : q.take src (r j) = Pi.single j 1 := by
    ext i
    rw [Pi.single_apply]
    exact hrs i j
  have hd j i : q.take dst (r j) i = V i j := hrd i j
  have hsupport j i (hne : q.take src (f j) i ≠ 0) :
      q.site j = q.site i ∧ q.idx j ≤ q.idx i := by
    obtain ⟨m, h, _⟩ := hcuts j (q.site i)
    exact q.mul_support src (r j) j (hs j) i m (by rw [← h]; exact hne)
  have hsrc : ∀ j ∉ b, ∀ i, ‖e (q.take src (f j) i)‖ ≤ Fintype.card ι * δ := by
    intro j hj i
    rcases eq_or_ne (q.take src (f j) i) 0 with h | h
    · rw [h, map_zero, norm_zero]; positivity
    have heq := (hsupport j i h).1
    have hok : ok (q.site i) := heq ▸ hleft j hj
    have cut := q.cut_bound e _ _ _ _ _ _ hδ (hcuts j) i hok (A := 1)
      (fun k _ => by rw [hs, Pi.single_apply]; split <;> simp)
    rwa [if_pos (congrArg left heq.symm), zero_sub, map_neg, norm_neg, one_mul] at cut
  have hdst : ∀ i ∉ b, ∀ j, ‖e (O i j - q.take dst (f j) i)‖ ≤ W i j * (Fintype.card ι * δ) := by
    intro i hi j
    have cut := q.cut_bound e _ _ _ _ _ _ hδ (hcutd j) i (hright i hi) (A := W i j)
      (fun k hk => by rw [hd]; exact (hV _ _).trans (hw i k hk j).1)
    rw [hd] at cut
    exact cut
  obtain ⟨F, hr, hF⟩ := rank_approx V (q.take src) (q.take dst)
    (fun j => ⟨r j, hs j, funext (hd j)⟩) O e hdim b hb
    (δ := Fintype.card ι * δ) (by positivity) W hV f hsrc
    (fun j _ k hne i => (hw _ _ (hsupport _ _ hne).2 i).2) hdst
  refine ⟨F, hr, fun i j => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left herror ((norm_nonneg _).trans (hV i j)))
  simpa only [O, Matrix.of_apply, apply_ite e, map_zero] using hF i j

end Rows

/-- Degree, probe length, rank fraction etc are suitable for localization. -/
structure Scale (X : PV) (n : ℕ) {ι B σ : Type} [Fintype ι] (q : Rows ι B σ)
    (L : ℝ) (D N k : ℕ) (ε τ R : ℝ) : Prop where
  eps : 0 < ε
  eps_le : ε ≤ 1
  radius : 0 < R
  power : Real.exp (L ^ 4) ≤ N
  large : L ^ 5 ≤ τ
  mesh : τ * L ^ 10 ≤ N * (gap n ε R) ^ 2
  degree : ∀ i, ((q.idx i).degree : ℝ) ≤ τ
  card : (Fintype.card ι : ℝ) ≤ Real.exp τ
  room : (k : ℝ) * finrank ℂ (X.forms (D + N)) ≤ (1 + ε / 2) * Fintype.card ι

namespace ArrayData

variable {X : PV} {S : Type} [Fintype S] {n : ℕ} (G : ArrayData X S n)

/-- Arcs and factors for evaluation on one side. -/
structure Sample (B σ : Type) where
  point : B → S
  arc : B → SAV.PV.Arc X σ
  fits : ∀ x, G.Fits (point x) (arc x)
  factor : B → MvPowerSeries σ ℂ

variable {G} {B σ ι : Type} {D N k : ℕ} {ε τ R : ℝ}

/-- Readout at all packets of one column. -/
def Sample.read (A : G.Sample B σ) (q : Rows ι B σ) (D : ℕ)
    (p : MvPowerSeries σ ℂ) (f : X.pts → ℂ) (i : ι) : ℂ :=
  MvPowerSeries.coeff (q.idx i) ((A.arc (q.site i)).form D f * A.factor (q.site i) * p)

private def enlarged (A : G.Sample B σ) (D N : ℕ) (p : Fin k → MvPowerSeries σ ℂ) (x : B) :
    (Fin k → X.forms (D + N)) →ₗ[ℂ] MvPowerSeries σ ℂ where
  toFun v := (∑ i, (A.arc x).formLinear (D + N) (v i) * p i) *
    A.factor x * ((A.arc x).form N (G.burst N Finset.univ))⁻¹
  map_add' v w := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_mul_assoc,
    ← Finset.smul_sum]

private def mulBurst (G : ArrayData X S n) (N : ℕ) (f : X.forms D) (j : Fin k)
    (s : Finset S) : Fin k → X.forms (D + N) :=
  Pi.single j ⟨f.val * G.burst N s, PV.mul_mem f.property (G.burst_mem N s)⟩

private lemma enlarged_mulBurst (A : G.Sample B σ) (N : ℕ) (p : Fin k → MvPowerSeries σ ℂ)
    (x : B) (f : X.forms D) (j : Fin k) (s : Finset S) :
    enlarged A D N p x (G.mulBurst N f j s) =
      ((A.arc x).form D f * A.factor x * p j) *
      ((A.arc x).form N (G.burst N s) * ((A.arc x).form N (G.burst N Finset.univ))⁻¹) := by
  simp only [enlarged, LinearMap.coe_mk, AddHom.coe_mk, mulBurst]
  rw [Finset.sum_eq_single j _ (by simp), Pi.single_eq_same, SAV.PV.Inf.formLinear_apply,
    SAV.PV.Inf.form_mul _ f.property (G.burst_mem N s)]
  · ring
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, map_zero, zero_mul]

variable [Finite σ] (hc : G.Cutoff)
include hc

private lemma enlarged_univ (A : G.Sample B σ) (hN : Real.exp (G.L ^ 4) ≤ N)
    (p : Fin k → MvPowerSeries σ ℂ) (x : B) (f : X.forms D) (j : Fin k) :
    enlarged A D N p x (G.mulBurst N f j Finset.univ) =
      (A.arc x).form D f * A.factor x * p j := by
  have hu := hc.unit (A.fits x) N hN
  rw [enlarged_mulBurst, MvPowerSeries.mul_inv_cancel _ ((hu.map MvPowerSeries.constantCoeff).ne_zero),
    mul_one]

variable [Fintype ι] {q : Rows ι B σ} [DecidableEq S]

private lemma enlarged_cut (A : G.Sample B σ) (sc : Scale X n q G.L D N k ε τ R)
    (p : Fin k → MvPowerSeries σ ℂ) (lab : S → S) (s : S)
    (f : X.forms D) (j : Fin k) :
    q.Cut G.e.toRingHom (Real.exp (-4 * τ)) (enlarged A D N p) (lab ∘ A.point)
      ((Padded G.pos (gap n ε R) lab) ∘ A.point) s
      (G.mulBurst N f j Finset.univ) (G.mulBurst N f j (Finset.univ.filter fun y => lab y ≠ s)) := by
  intro x
  rw [enlarged_univ hc _ sc.power, enlarged_mulBurst]
  refine ⟨_, rfl, fun hx i => ?_⟩
  change Padded _ _ _ _ at hx
  have bound := hc.approx (A.fits x) N sc.power sc.large
    (b := gap n ε R) (gap_nonneg sc.eps sc.radius) sc.mesh
    (Finset.univ.filter fun y => lab y ≠ s)
    (fun y hy => by simp [hx y hy]) _ (sc.degree i)
  have h : (if A.point x ∈ (Finset.univ.filter fun y => lab y ≠ s) then 1 else 0) =
      (if (lab ∘ A.point) x = s then 0 else (1 : MvPowerSeries σ ℂ)) := by simp
  rw [h] at bound
  exact bound

lemma localize [Nonempty S] [DecidableEq ι]
    (sc : Scale X n q G.L D N k ε τ R)
    (V : Matrix ι ι ℂ) (W : ι → ι → ℝ)
    (hw : q.Weights W) (hV : ∀ i j, ‖G.e (V i j)‖ ≤ W i j)
    (A T : G.Sample B σ)
    (f : ι → X.pts → ℂ) (hf : ∀ j, f j ∈ X.forms D)
    (p : Fin k → MvPowerSeries σ ℂ) (ix : ι → Fin k)
    (hs : ∀ i j, A.read q D (p (ix j)) (f j) i = if i = j then 1 else 0)
    (ht : ∀ i j, T.read q D (p (ix j)) (f j) i = V i j) :
    ∃ (label : S → S) (F : Matrix ι ι ℂ),
      (∀ x, dist (G.pos x) (G.pos (label x)) ≤ R) ∧
      (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
      ∀ i j, ‖(if label (T.point (q.site i)) = label (A.point (q.site j))
          then 0 else G.e (V i j)) - F i j‖ ≤ W i j * Real.exp (-τ) := by
  obtain ⟨label, b, hn, hb, hleft, hright⟩ := padding G.pos
    (A.point ∘ q.site) (T.point ∘ q.site) sc.eps sc.eps_le sc.radius
  suffices ∃ F : Matrix ι ι ℂ, (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
      ∀ i j, ‖(if label (T.point (q.site i)) = label (A.point (q.site j))
          then 0 else G.e (V i j)) - F i j‖ ≤ W i j * Real.exp (-τ) by
    obtain ⟨F, h⟩ := this
    exact ⟨label, F, hn, h⟩
  let bf j := G.mulBurst N ⟨_, hf j⟩ (ix j)
  let ok := Padded G.pos (gap n ε R) label
  have _ : FiniteDimensional ℂ (X.forms (D + N)) := PVX.formsFinite X (D + N)
  refine q.localize G.e.toRingHom V W hw hV (enlarged A D N p) (enlarged T D N p)
    (Real.exp_pos (-4 * τ)).le ?_ ?_ (label ∘ A.point) (label ∘ T.point)
    (ok ∘ A.point) (ok ∘ T.point) b hb hleft hright
    (fun j => bf j Finset.univ)
    (fun j => bf j (Finset.univ.filter fun y => label y ≠ label (A.point (q.site j))))
    ?_ ?_ (fun _ => enlarged_cut hc A sc p label _ _ _)
    (fun _ => enlarged_cut hc T sc p label _ _ _)
  · rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Nat.cast_mul]
    exact sc.room
  · have hτ : (1 : ℝ) ≤ τ := by
      have hL := G.large
      have : (1 : ℝ) ≤ G.L ^ 5 := one_le_pow₀ (by linarith)
      linarith [sc.large]
    have h2e : (2 : ℝ) ≤ Real.exp τ := by
      have := Real.add_one_le_exp τ
      linarith
    have hcard1 : (Fintype.card ι : ℝ) + 1 ≤ 2 * Real.exp τ := by
      have : (1 : ℝ) ≤ Real.exp τ := by linarith
      linarith [sc.card]
    calc (Fintype.card ι + 1 : ℝ) * (Fintype.card ι * Real.exp (-4 * τ))
        ≤ (2 * Real.exp τ) * (Real.exp τ * Real.exp (-4 * τ)) :=
          mul_le_mul hcard1 (mul_le_mul_of_nonneg_right sc.card (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ ≤ (Real.exp τ * Real.exp τ) * (Real.exp τ * Real.exp (-4 * τ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le)
            (by positivity)
      _ = Real.exp (-τ) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  · intro i j
    rw [enlarged_univ hc A sc.power]
    exact hs i j
  · intro i j
    rw [enlarged_univ hc T sc.power]
    exact ht i j

end ArrayData
end PacketCriteriaSec

/-! ## Section 6: Reading slots as packet coefficients (MX.Loc.Rows) -/

section RowsSec

variable {σ : Type} (w : σ → ℕ) (m k : ℕ) (B : Type)

private lemma smaller_idx (i : ShaAvMxBaseV1.Taylor.idx w m) {a : σ →₀ ℕ} (ha : a ≤ i.val) :
    a.weight w ≤ m := by
  apply le_trans _ i.property
  obtain ⟨p, h⟩ := exists_add_of_le ha
  rw [h, map_add]
  exact Nat.le_add_right _ _

/-- Rows in a stationary test. -/
def slotRows : Rows (B × ShaAvMxBaseV1.Taylor.idx w m) B σ where
  site := Prod.fst
  idx i := i.2.val
  down i a h := ⟨(i.1, ⟨a, smaller_idx w m i.2 h⟩), rfl, rfl⟩

/-- Rows in a moving test. -/
def probeRows : Rows ((B × ShaAvMxBaseV1.Taylor.idx w m) × Fin k) B (Unit ⊕ σ) where
  site i := i.1.1
  idx i := (Finsupp.single () i.2.rev.val).sumElim i.1.2.val
  down i a h := by
    let b := Finsupp.comapDomain Sum.inr a Sum.inr_injective.injOn
    have hb : b ≤ i.1.2.val := fun z => by simpa [b] using h (.inr z)
    have hb' := smaller_idx w m i.1.2 hb
    have hl : a (.inl ()) ≤ i.2.rev.val := by simpa using h (.inl ())
    refine ⟨((i.1.1, ⟨b, hb'⟩), (⟨a (.inl ()), hl.trans_lt i.2.rev.isLt⟩ : Fin k).rev), rfl, ?_⟩
    rw [Fin.rev_rev]
    ext (_ | _)
    · simp
    · simp [b]

variable {w m k B}

private lemma degree_le_weight_idx (hw : ∀ i, 0 < w i) (d : σ →₀ ℕ) :
    d.degree ≤ d.weight w := by
  rw [Finsupp.degree_apply, Finsupp.weight_apply]
  exact Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (hw i)

lemma slotRows_degree (hw : ∀ i, 0 < w i) (i : B × ShaAvMxBaseV1.Taylor.idx w m) :
    ((slotRows w m B).idx i).degree ≤ m :=
  (degree_le_weight_idx hw i.2.val).trans i.2.property

lemma probeRows_degree [Finite σ] (hw : ∀ i, 0 < w i)
    (i : (B × ShaAvMxBaseV1.Taylor.idx w m) × Fin k) :
    ((probeRows w m k B).idx i).degree ≤ k + m := by
  letI := Fintype.ofFinite σ
  rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simpa [probeRows, slotRows, Finsupp.degree_eq_sum] using
    Nat.add_le_add i.2.rev.isLt.le (slotRows_degree hw i.1)

lemma probeRows_rev {i j : (B × ShaAvMxBaseV1.Taylor.idx w m) × Fin k}
    (h : (probeRows w m k B).idx i ≤ (probeRows w m k B).idx j) : j.2.val ≤ i.2.val := by
  apply Fin.rev_le_rev.mp
  show i.2.rev.val ≤ j.2.rev.val
  simpa [probeRows] using h (.inl ())

/-- Read a matrix coefficient of probe-shifted output. -/
lemma coeff_probe_shift (f : MvPowerSeries (Unit ⊕ σ) ℂ) (i j : Fin k) (a : σ →₀ ℕ) :
    MvPowerSeries.coeff ((Finsupp.single () i.rev.val).sumElim a)
        (f * MvPowerSeries.X (.inl ()) ^ j.rev.val) =
      if i ≤ j then PowerSeries.coeff (j.val - i.val)
        (MvPowerSeries.coeff a (MvPowerSeries.curry Unit σ ℂ f)) else 0 := by
  rw [← MvPowerSeries.coeff_coeff_curry, map_mul, map_pow, MvPowerSeries.curry_X_inl,
    ← map_pow, MvPowerSeries.coeff_mul_C]
  let p : PowerSeries ℂ := MvPowerSeries.coeff a (MvPowerSeries.curry Unit σ ℂ f)
  change PowerSeries.coeff i.rev.val (p * PowerSeries.X ^ j.rev.val) = _
  have h : i.rev.val - j.rev.val = j.val - i.val := by simp [Fin.rev]; omega
  rw [PowerSeries.coeff_mul_X_pow', h]
  simp only [Fin.val_fin_le, Fin.rev_le_rev, p]

end RowsSec


end Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc.LocMod
