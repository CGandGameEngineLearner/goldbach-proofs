import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BallDecouplingQ31
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsPrep
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
import Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
import Conjectures.EdgePublic.TothBridgeContactMeasures.ArcCutGeometry
import Conjectures.EdgePublic.TothBridgeContactMeasures.ArcMatrixRewire

open scoped BigOperators Classical
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
open Conjectures.EdgePublic.TothBridgeContactMeasures.ArcCutGeometry
open Conjectures.EdgePublic.TothBridgeContactMeasures.ArcMatrixRewire

namespace Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgSplit

noncomputable section

section StaticContactMatrix

/-- Static nearest-neighbor contact matrix `W_C` matching `devC_val`. -/
def W_C (d l : ℕ) (x y : TorusModel.X d l) : ℝ :=
  (1 / ((d : ℝ) * (TorusModel.V d l : ℝ))) *
    ∑ u : TorusModel.E d l, if u.1 = x ∧ TorusModel.step d l u u.1 = y then (1 : ℝ) else 0

lemma W_C_nonneg (d l : ℕ) (x y : TorusModel.X d l) : 0 ≤ W_C d l x y := by
  unfold W_C
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

lemma W_C_row_sum {d l : ℕ} (hd : 1 ≤ d) (x : TorusModel.X d l) :
    ∑ y : TorusModel.X d l, W_C d l x y = 1 / (TorusModel.V d l : ℝ) := by
  unfold W_C
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ u : TorusModel.E d l,
      (∑ y : TorusModel.X d l, if u.1 = x ∧ TorusModel.step d l u u.1 = y then (1 : ℝ) else 0) =
        if u.1 = x then 1 else 0 := fun u => by
    by_cases h : u.1 = x
    · simp [h]
    · simp [h]
  simp_rw [hinner]
  have hcnt : (∑ u : TorusModel.E d l, if u.1 = x then (1 : ℝ) else 0) = (d : ℝ) := by
    rw [Fintype.sum_prod_type_right]
    simp
  rw [hcnt]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp [hd_pos.ne']

lemma W_C_col_sum {d l : ℕ} (hd : 1 ≤ d) (y : TorusModel.X d l) :
    ∑ x : TorusModel.X d l, W_C d l x y = 1 / (TorusModel.V d l : ℝ) := by
  unfold W_C
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ u : TorusModel.E d l,
      (∑ x : TorusModel.X d l, if u.1 = x ∧ TorusModel.step d l u u.1 = y then (1 : ℝ) else 0) =
        if TorusModel.step d l u u.1 = y then 1 else 0 := fun u => by
    by_cases h : TorusModel.step d l u u.1 = y
    · simp [h]
    · simp [h]
  simp_rw [hinner]
  have hcnt : (∑ u : TorusModel.E d l, if TorusModel.step d l u u.1 = y then (1 : ℝ) else 0) = (d : ℝ) := by
    rw [Fintype.sum_prod_type_right]
    have hdir : ∀ i : Fin d, (∑ x : TorusModel.X d l, if TorusModel.step d l (x, i) x = y then (1 : ℝ) else 0) = 1 := by
      intro i
      let y' : TorusModel.X d l := fun j => y j - (if j = i then (1 : ZMod (l + 3)) else 0)
      have heq : ∀ x : TorusModel.X d l, (TorusModel.step d l (x, i) x = y) ↔ x = y' := fun x => by
        unfold TorusModel.step
        simp only [Equiv.swap_apply_left]
        constructor
        · intro h; ext j; have hj := congrFun h j; dsimp only [y']; rw [← hj]; ring
        · rintro rfl; ext j; dsimp only [y']; ring
      simp_rw [heq]
      simp
    simp_rw [hdir]
    simp
  rw [hcnt]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp [hd_pos.ne']

lemma sum_W_C_eq (d l : ℕ) (A B : Finset (TorusModel.X d l)) :
    (∑ x ∈ A, ∑ y ∈ B, W_C d l x y) =
      (∑ u : TorusModel.E d l, if u.1 ∈ A ∧ TorusModel.step d l u u.1 ∈ B then (1 : ℝ) else 0) /
        ((d : ℝ) * (TorusModel.V d l : ℝ)) := by
  unfold W_C
  simp_rw [← Finset.mul_sum]
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  congr 1
  rw [Finset.sum_comm]
  trans ∑ x ∈ A, ∑ u : TorusModel.E d l, ∑ y ∈ B, if u.1 = x ∧ TorusModel.step d l u u.1 = y then (1 : ℝ) else 0
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : ∀ x : TorusModel.X d l,
        (∑ y ∈ B, if u.1 = x ∧ TorusModel.step d l u u.1 = y then (1 : ℝ) else 0) =
          if u.1 = x ∧ TorusModel.step d l u u.1 ∈ B then 1 else 0 := fun x => by
      by_cases hx : u.1 = x
      · simp [hx]
      · simp [hx]
    simp_rw [h1]
    by_cases hB : TorusModel.step d l u u.1 ∈ B
    · simp [hB]
    · simp [hB]

lemma arcDevC_eq_arcDevMat (d l : ℕ) (η lam rho : ℝ) (σ : Equiv.Perm (TorusModel.X d l)) :
    arcDevC d l η lam rho σ = arcDevMat d l σ (W_C d l) η rho lam := by
  unfold arcDevC arcDevMat devC_val devMat_val
  congr 1; ext v; simp only [Set.mem_ofPred_eq, sum_W_C_eq]

lemma arcDevMat_le_of_cap {d l : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (W : TorusModel.X d l → TorusModel.X d l → ℝ)
    {K_cap η₀ w_same w_diff : ℝ} (hK : 0 ≤ K_cap) (hη_lo : 1 / 8 ≤ η₀)
    (hws : |w_same| ≤ K_cap) (hwd : |w_diff| ≤ K_cap)
    (hW_nn : ∀ x y, 0 ≤ W x y)
    (hW_row : ∀ x, ∑ y : TorusModel.X d l, W x y ≤ K_cap / (TorusModel.V d l : ℝ)) :
    arcDevMat d l σ W η₀ w_same w_diff ≤ 73 * K_cap := by
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hη_pos : 0 < η₀ := by linarith
  have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
    simp [TorusModel.X, TorusModel.V, ZMod.card]
  have hinv8 : 1 / η₀ ≤ 8 := by rw [div_le_iff₀ hη_pos]; linarith
  have hinv64 : 1 / η₀ ^ 2 ≤ 64 := by
    have : 1 / η₀ ^ 2 = (1 / η₀) ^ 2 := by ring
    rw [this]; nlinarith [div_nonneg zero_le_one hη_pos.le]
  refine Real.sSup_le ?_ (by positivity)
  rintro v ⟨x, y, n, k, _, _, rfl⟩
  set A := arcP d l σ x n; set B := arcP d l σ y k
  have hA1 : (A.card : ℝ) / (TorusModel.V d l : ℝ) ≤ 1 := by
    rw [div_le_one hV_pos]; exact_mod_cast (Finset.card_le_univ A).trans_eq hcardV
  have hB1 : (B.card : ℝ) / (TorusModel.V d l : ℝ) ≤ 1 := by
    rw [div_le_one hV_pos]; exact_mod_cast (Finset.card_le_univ B).trans_eq hcardV
  have hAB1 : ((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) ≤ 1 := by
    rw [div_le_one hV_pos]; exact_mod_cast (Finset.card_le_univ (A ∩ B)).trans_eq hcardV
  have hW1 : |∑ a ∈ A, ∑ b ∈ B, W a b| ≤ K_cap := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hW_nn _ _)]
    calc ∑ a ∈ A, ∑ b ∈ B, W a b
        ≤ ∑ a ∈ A, ∑ b : TorusModel.X d l, W a b :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_univ_sum_of_nonneg (fun b => hW_nn a b)
      _ ≤ ∑ _a ∈ A, (K_cap / (TorusModel.V d l : ℝ)) := Finset.sum_le_sum fun a _ => hW_row a
      _ = K_cap * ((A.card : ℝ) / (TorusModel.V d l : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ K_cap * 1 := mul_le_mul_of_nonneg_left hA1 hK
      _ = K_cap := mul_one _
  have h2 : |w_diff / η₀ ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2| ≤ 64 * K_cap := by
    have hrew : w_diff / η₀ ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 =
        w_diff * (1 / η₀ ^ 2) * ((A.card : ℝ) / (TorusModel.V d l : ℝ)) * ((B.card : ℝ) / (TorusModel.V d l : ℝ)) := by
      field_simp [hV_pos.ne', hη_pos.ne']
    rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg η₀)),
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hV_pos.le),
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hV_pos.le)]
    calc |w_diff| * (1 / η₀ ^ 2) * ((A.card : ℝ) / (TorusModel.V d l : ℝ)) * ((B.card : ℝ) / (TorusModel.V d l : ℝ))
        ≤ K_cap * 64 * 1 * 1 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul hwd hinv64 (div_nonneg zero_le_one (sq_nonneg η₀)) hK)
            hA1 (div_nonneg (Nat.cast_nonneg _) hV_pos.le) (by positivity))
            hB1 (div_nonneg (Nat.cast_nonneg _) hV_pos.le) (by positivity)
      _ = 64 * K_cap := by ring
  have h3 : |w_same * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η₀)| ≤ 8 * K_cap := by
    have hrew : w_same * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η₀) =
        w_same * (1 / η₀) * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ)) := by ring
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg (div_nonneg zero_le_one hη_pos.le),
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hV_pos.le)]
    calc |w_same| * (1 / η₀) * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ))
        ≤ K_cap * 8 * 1 :=
          mul_le_mul (mul_le_mul hws hinv8 (div_nonneg zero_le_one hη_pos.le) hK)
            hAB1 (div_nonneg (Nat.cast_nonneg _) hV_pos.le) (by positivity)
      _ = 8 * K_cap := by ring
  unfold devMat_val
  have ht1 := abs_sub ((∑ a ∈ A, ∑ b ∈ B, W a b) - w_diff / η₀ ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2)
    (w_same * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η₀))
  have ht2 := abs_sub (∑ a ∈ A, ∑ b ∈ B, W a b) (w_diff / η₀ ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2)
  linarith

lemma boxInjAvg_const {d l r k : ℕ} (hr : r ≤ l + 3) (hkr : k ≤ r ^ d) (c : ℝ) :
    BoxReconnectQ25.boxInjAvg d l r k (fun _ => c) = c := by
  unfold BoxReconnectQ25.boxInjAvg
  have hpos : (0 : ℝ) < (Fintype.card (BoxReconnectQ25.BoxInj d l r k) : ℝ) :=
    Nat.cast_pos.mpr (BoxReconnectQ25.card_boxInj_pos hr hkr)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hpos.ne']

lemma boxInjAvg_add {d l r k : ℕ} (f g : BoxReconnectQ25.BoxInj d l r k → ℝ) :
    BoxReconnectQ25.boxInjAvg d l r k (fun t => f t + g t) =
      BoxReconnectQ25.boxInjAvg d l r k f + BoxReconnectQ25.boxInjAvg d l r k g := by
  unfold BoxReconnectQ25.boxInjAvg; rw [Finset.sum_add_distrib, mul_add]

lemma boxInjAvg_mul_const {d l r k : ℕ} (c : ℝ) (f : BoxReconnectQ25.BoxInj d l r k → ℝ) :
    BoxReconnectQ25.boxInjAvg d l r k (fun t => c * f t) = c * BoxReconnectQ25.boxInjAvg d l r k f := by
  unfold BoxReconnectQ25.boxInjAvg; rw [← Finset.mul_sum]; ring

lemma boxInjAvg_mono {d l r k : ℕ} {f g : BoxReconnectQ25.BoxInj d l r k → ℝ} (h : ∀ t, f t ≤ g t) :
    BoxReconnectQ25.boxInjAvg d l r k f ≤ BoxReconnectQ25.boxInjAvg d l r k g := by
  unfold BoxReconnectQ25.boxInjAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => h t) (by positivity)

/-- Complete `C` rewiring reduction: reduces `TorusModel.avg d l β (arcDevC^2)` to `(eta_L - η)^2`
    and scalar cut-weight `L²` errors `(W_same_cut - rho)^2`, `(W_diff_cut - lam)^2`! -/
theorem avg_arcDevC_sq_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo η lam rho : ℝ}
    (hβ : 0 ≤ β) (hη_lo : 1 / 8 ≤ η) (hη_hi : η ≤ 1) (hlam : |lam| ≤ 1) (hrho : |rho| ≤ 1)
    (hSpec : WindowParamsQ31.WindowParamsSpec d l hd β M C_p c_lam_lo) :
    let r := WindowParamsQ31.r_param d l
    let k := WindowParamsQ31.k_param d l
    TorusModel.avg d l β (fun σ => (arcDevC d l η lam rho σ) ^ 2) ≤
      16000 / Real.sqrt (k : ℝ) +
      (10 ^ 10 : ℝ) *
        (((Nat.clog 2 (k + 1) : ℝ) ^ 4) * ((C_p + 1) / (k : ℝ)) +
         3 * C_p / Real.sqrt (k : ℝ) +
         2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2 +
         (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
           BoxReconnectQ25.boxInjAvg d l r k (fun t =>
             TorusModel.avg d l β (fun σ =>
               (W_same_cut σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_C d l) - rho) ^ 2)) +
         (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
           BoxReconnectQ25.boxInjAvg d l r k (fun t =>
             TorusModel.avg d l β (fun σ =>
               (W_diff_cut σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_C d l) - lam) ^ 2))) := by
  intro r k
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
    simp [TorusModel.X, TorusModel.V, ZMod.card]
  have hW_row : ∀ x, ∑ y : TorusModel.X d l, W_C d l x y ≤ 1 / (TorusModel.V d l : ℝ) := fun x =>
    (W_C_row_sum (by omega : 1 ≤ d) x).le
  have hW_col : ∀ y, ∑ x : TorusModel.X d l, W_C d l x y ≤ 1 / (TorusModel.V d l : ℝ) := fun y =>
    (W_C_col_sum (by omega : 1 ≤ d) y).le
  have hcap : ∀ σ, |(arcDevC d l η lam rho σ) ^ 2 / 5329| ≤ 1 := fun σ => by
    have hnn : 0 ≤ arcDevC d l η lam rho σ := by
      rw [arcDevC_eq_arcDevMat]; exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hv⟩ => hv ▸ abs_nonneg _
    have hle : arcDevC d l η lam rho σ ≤ 73 := by
      rw [arcDevC_eq_arcDevMat]
      simpa using arcDevMat_le_of_cap σ (W_C d l) zero_le_one hη_lo hrho hlam (W_C_nonneg d l) hW_row
    rw [abs_of_nonneg (by positivity), div_le_one (by norm_num)]
    have := pow_le_pow_left₀ hnn hle 2; norm_num at this; exact this
  have hQ := hSpec.hQ25 (fun σ => (arcDevC d l η lam rho σ) ^ 2 / 5329) hcap
  -- Undo `/ 5329` via linearity of `avg`, `boxInjAvg`, `Finset.sum`:
  have hQ_scaled : TorusModel.avg d l β (fun σ => (arcDevC d l η lam rho σ) ^ 2) ≤
      16000 / Real.sqrt (k : ℝ) +
      (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r k (fun t =>
          TorusModel.avg d l β (fun σ =>
            unifK k (fun τ =>
              (arcDevMat d l (σ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut t z)
                (BoxReconnectQ25.shiftedCut_injective t z) τ) (W_C d l) η rho lam) ^ 2))) := by
    have h1 : TorusModel.avg d l β (fun σ => (arcDevC d l η lam rho σ) ^ 2 / 5329) ≤
        3 / Real.sqrt (k : ℝ) +
        (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
          BoxReconnectQ25.boxInjAvg d l r k (fun t =>
            (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k),
              TorusModel.avg d l β (fun σ =>
                (arcDevC d l η lam rho (σ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut t z)
                  (BoxReconnectQ25.shiftedCut_injective t z) τ)) ^ 2 / 5329)) := by
      linarith [(abs_le.mp hQ).1]
    have hmul := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 5329)
    have hL : 5329 * TorusModel.avg d l β (fun σ => (arcDevC d l η lam rho σ) ^ 2 / 5329) =
        TorusModel.avg d l β (fun σ => (arcDevC d l η lam rho σ) ^ 2) := by
      rw [← PoissonInsertion.avg_mul_const]
      congr 1; ext σ; ring
    have hR1 : 5329 * (3 / Real.sqrt (k : ℝ)) ≤ 16000 / Real.sqrt (k : ℝ) := by
      have hpos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := hSpec.hk_ge16; omega))
      rw [show 5329 * (3 / Real.sqrt (k : ℝ)) = 15987 / Real.sqrt (k : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hpos.le
    have hR2 : 5329 * ((1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r k (fun t =>
          (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k),
            TorusModel.avg d l β (fun σ =>
              (arcDevC d l η lam rho (σ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut t z)
                (BoxReconnectQ25.shiftedCut_injective t z) τ)) ^ 2 / 5329))) =
        (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
          BoxReconnectQ25.boxInjAvg d l r k (fun t =>
            TorusModel.avg d l β (fun σ =>
              unifK k (fun τ =>
                (arcDevMat d l (σ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut t z)
                  (BoxReconnectQ25.shiftedCut_injective t z) τ) (W_C d l) η rho lam) ^ 2))) := by
      rw [← mul_assoc, mul_comm (5329 : ℝ), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun z _ => ?_
      rw [← boxInjAvg_mul_const]
      congr 1; ext t
      rw [← mul_assoc, mul_comm (5329 : ℝ), mul_assoc, Finset.mul_sum]
      have hswap : (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k),
          5329 * TorusModel.avg d l β (fun σ =>
            (arcDevC d l η lam rho (σ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut t z)
              (BoxReconnectQ25.shiftedCut_injective t z) τ)) ^ 2 / 5329) =
          TorusModel.avg d l β (fun σ =>
            unifK k (fun τ =>
              (arcDevMat d l (σ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut t z)
                (BoxReconnectQ25.shiftedCut_injective t z) τ) (W_C d l) η rho lam) ^ 2)) := by
        unfold unifK
        rw [PoissonInsertion.avg_mul_const, PoissonInsertion.avg_sum, one_div]
        congr 1; refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← PoissonInsertion.avg_mul_const]
        congr 1; ext σ; rw [arcDevC_eq_arcDevMat]; ring
      exact hswap
    rw [hL, mul_add, hR2] at hmul
    linarith
  refine hQ_scaled.trans ?_
  -- Apply `unifK_arcDevMat_sq_le` pointwise inside `(z, t, σ)`!
  have hinner : ∀ (z : TorusModel.X d l) (t : BoxReconnectQ25.BoxInj d l r k) (σ : Equiv.Perm (TorusModel.X d l)),
      unifK k (fun τ => (arcDevMat d l (σ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut t z)
          (BoxReconnectQ25.shiftedCut_injective t z) τ) (W_C d l) η rho lam) ^ 2) ≤
        (10 ^ 10 : ℝ) *
          (((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
              (∑ j : Fin k, CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
           CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z) +
           (2 * |CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
            2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2) +
           (W_same_cut σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_C d l) - rho) ^ 2 +
           (W_diff_cut σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_C d l) - lam) ^ 2) := by
    intro z t σ
    have hdet := unifK_arcDevMat_sq_le hSpec.hk_ge16 σ (BoxReconnectQ25.shiftedCut t z)
      (BoxReconnectQ25.shiftedCut_injective t z) (W_C d l) le_rfl hη_lo hη_hi hrho hlam (W_C_nonneg d l) hW_row hW_col
    simp only [one_pow, mul_one] at hdet
    refine hdet.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    -- `maxUncut^2 ≤ maxUncut` (since `0 ≤ maxUncut ≤ 1`):
    have hmu_nn : 0 ≤ CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z) := by
      unfold CutSegmentQ26.maxUncut; positivity
    have hmu_le1 : CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z) ≤ 1 := by
      unfold CutSegmentQ26.maxUncut
      rw [div_le_one hV_pos]
      have hsup : ({v : TorusModel.X d l | ∀ j : Fin k, BoxReconnectQ25.shiftedCut t z j ∉ CyclicFourierFejer.cycleFinset σ v} : Finset _).sup
          (fun v => TorusModel.len d l σ v) ≤ TorusModel.V d l :=
        Finset.sup_le fun v _ => PoissonBridgeLaw.len_le_V d l σ v
      exact_mod_cast hsup
    have hmu_sq : (CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z)) ^ 2 ≤
        CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z) := by nlinarith
    -- `(cutMass - η)^2 ≤ 2 * |cutMass - eta_L| + 2 * (eta_L - η)^2` (since `cutMass, eta_L ∈ [0, 1]`):
    have hcm_nn : 0 ≤ CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) := by
      unfold CutSegmentQ26.cutMass CutSegmentQ26.segWeight; exact Finset.sum_nonneg fun _ _ => by positivity
    have hcm_le1 : CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) ≤ 1 := by
      unfold CutSegmentQ26.cutMass CutSegmentQ26.segWeight
      rw [← Finset.sum_div, div_le_one hV_pos]
      have hsum : ∑ j : Fin k, CutSegmentQ26.inLen σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ≤
          TorusModel.V d l := by
        simp_rw [← CutSegmentQ26.card_inArc]
        rw [← Finset.card_biUnion (fun a _ b _ hab => CutSegmentQ26.inArc_disjoint _ _ _ hab)]
        exact (Finset.card_le_univ _).trans_eq hcardV
      exact_mod_cast hsum
    have hcm_sq : (CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - η) ^ 2 ≤
        2 * |CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
        2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2 := by
      set cm := CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z)
      set eL := LocalRateAndBoxQ3.eta_L d l β
      have h1 : (cm - η) ^ 2 ≤ 2 * (cm - eL) ^ 2 + 2 * (eL - η) ^ 2 := by
        nlinarith only [sq_nonneg ((cm - eL) - (eL - η))]
      have habs1 : |cm - eL| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hSpec.heta_lo, hSpec.heta_hi]
      have h2 : (cm - eL) ^ 2 ≤ |cm - eL| := by
        rw [← sq_abs (cm - eL)]; nlinarith only [habs1, abs_nonneg (cm - eL)]
      linarith only [h1, h2]
    linarith only [hmu_sq, hcm_sq]
  -- Average `hinner` over `σ`, `t`, `z` and plug in `hSpec.hwsq`, `hSpec.huncut`, `hSpec.hmass`!
  have havg_bound : (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r k (fun t =>
          TorusModel.avg d l β (fun σ =>
            unifK k (fun τ =>
              (arcDevMat d l (σ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut t z)
                (BoxReconnectQ25.shiftedCut_injective t z) τ) (W_C d l) η rho lam) ^ 2))) ≤
      (10 ^ 10 : ℝ) *
        (((Nat.clog 2 (k + 1) : ℝ) ^ 4) * ((C_p + 1) / (k : ℝ)) +
         3 * C_p / Real.sqrt (k : ℝ) +
         2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2 +
         (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
           BoxReconnectQ25.boxInjAvg d l r k (fun t =>
             TorusModel.avg d l β (fun σ =>
               (W_same_cut σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_C d l) - rho) ^ 2)) +
         (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
           BoxReconnectQ25.boxInjAvg d l r k (fun t =>
             TorusModel.avg d l β (fun σ =>
               (W_diff_cut σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_C d l) - lam) ^ 2))) := by
    have hmono := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun z _ => boxInjAvg_mono fun t => TorusModel.avg_mono d l β hβ _ _ (hinner z t))
      (div_nonneg zero_le_one hV_pos.le)
    refine hmono.trans ?_
    have hconst_z : ∀ c : ℝ, (1 / (TorusModel.V d l : ℝ)) * ∑ _z : TorusModel.X d l, c = c := fun c => by
      rw [Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]; field_simp [hV_pos.ne']
    -- Distribute `(1/V) * ∑ z, boxInjAvg t (avg σ (...))`:
    have hbc : ∀ c : ℝ, BoxReconnectQ25.boxInjAvg d l r k (fun _ => c) = c :=
      fun c => boxInjAvg_const hSpec.hr_le hSpec.hkr c
    simp only [PoissonInsertion.avg_mul_const, PoissonInsertion.avg_add, TorusModel.avg_const,
      boxInjAvg_mul_const, boxInjAvg_add, hbc,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    have h1 : (Nat.clog 2 (k + 1) : ℝ) ^ 4 *
        ((1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
          BoxReconnectQ25.boxInjAvg d l r k (fun t =>
            TorusModel.avg d l β (fun σ =>
              ∑ j : Fin k, CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2)) +
         1 / (k : ℝ)) ≤
        (Nat.clog 2 (k + 1) : ℝ) ^ 4 * ((C_p + 1) / (k : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := hSpec.hwsq
      rw [add_div]; linarith
    have h2 := hSpec.huncut
    have h3 := hSpec.hmass
    have hscale : (0 : ℝ) ≤ (10 ^ 10 : ℝ) := by positivity
    have hA23 :
        (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
          BoxReconnectQ25.boxInjAvg d l r k (fun t =>
            TorusModel.avg d l β (fun σ => CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z))) +
        2 * ((1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
          BoxReconnectQ25.boxInjAvg d l r k (fun t =>
            TorusModel.avg d l β (fun σ =>
              |CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β|))) ≤
        3 * C_p / Real.sqrt (k : ℝ) := by
      have : C_p / Real.sqrt (k : ℝ) + 2 * (C_p / Real.sqrt (k : ℝ)) = 3 * C_p / Real.sqrt (k : ℝ) := by ring
      linarith only [h2, h3, this]
    have hVsum : ∀ c : ℝ, (1 / (TorusModel.V d l : ℝ)) * ((10 ^ 10 : ℝ) * (c * ∑ _z : TorusModel.X d l, (1 : ℝ))) = (10 ^ 10 : ℝ) * c := fun c => by
      have h1z := hconst_z (1 : ℝ)
      calc (1 / (TorusModel.V d l : ℝ)) * ((10 ^ 10 : ℝ) * (c * ∑ _z : TorusModel.X d l, (1 : ℝ)))
          = (10 ^ 10 : ℝ) * c * ((1 / (TorusModel.V d l : ℝ)) * ∑ _z : TorusModel.X d l, (1 : ℝ)) := by ring
        _ = (10 ^ 10 : ℝ) * c := by rw [h1z, mul_one]
    have hpull1 : ∀ a b : ℝ, (1 / (TorusModel.V d l : ℝ)) * ((10 ^ 10 : ℝ) * (a * b)) =
        (10 ^ 10 : ℝ) * (a * ((1 / (TorusModel.V d l : ℝ)) * b)) := fun _ _ => by ring
    have hpull2 : ∀ b : ℝ, (1 / (TorusModel.V d l : ℝ)) * ((10 ^ 10 : ℝ) * b) =
        (10 ^ 10 : ℝ) * ((1 / (TorusModel.V d l : ℝ)) * b) := fun _ => by ring
    have hcz1 : (1 / (TorusModel.V d l : ℝ)) * ((10 ^ 10 : ℝ) * ((Nat.clog 2 (k + 1) : ℝ) ^ 4 * ∑ _z : TorusModel.X d l, (1 / (k : ℝ)))) =
        (10 ^ 10 : ℝ) * ((Nat.clog 2 (k + 1) : ℝ) ^ 4 * (1 / (k : ℝ))) := by
      have := hconst_z (1 / (k : ℝ))
      calc _ = (10 ^ 10 : ℝ) * (Nat.clog 2 (k + 1) : ℝ) ^ 4 * ((1 / (TorusModel.V d l : ℝ)) * ∑ _z : TorusModel.X d l, (1 / (k : ℝ))) := by ring
        _ = _ := by rw [this]; ring
    have hcz2 : (1 / (TorusModel.V d l : ℝ)) * ((10 ^ 10 : ℝ) * (2 * ∑ _z : TorusModel.X d l, (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2)) =
        (10 ^ 10 : ℝ) * (2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2) := by
      have := hconst_z ((LocalRateAndBoxQ3.eta_L d l β - η) ^ 2)
      calc _ = (10 ^ 10 : ℝ) * 2 * ((1 / (TorusModel.V d l : ℝ)) * ∑ _z : TorusModel.X d l, (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2) := by ring
        _ = _ := by rw [this]; ring
    rw [hcz1, hcz2]
    simp only [hpull1, hpull2]
    nlinarith only [h1, hA23, hscale]
  linarith

end StaticContactMatrix

section SeqAvgTimeSplitAndConj

/-- Summability of `seqAvg` terms whenever `|φ n f| ≤ B * C ^ n`. -/
lemma summable_seqAvg_of_pow_bound (d l : ℕ) (t : ℝ) (φ : ∀ n : ℕ, (Fin n → TorusModel.E d l) → ℝ)
    {B C : ℝ} (_hB : 0 ≤ B) (_hC : 0 ≤ C) (hφ : ∀ n f, |φ n f| ≤ B * C ^ n) :
    Summable (fun n : ℕ => t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → TorusModel.E d l, φ n e) := by
  have hcardE : Fintype.card (TorusModel.E d l) = d * TorusModel.V d l := by
    simp [TorusModel.E, TorusModel.X, TorusModel.V, ZMod.card, mul_comm]
  have hmaj : Summable (fun n : ℕ => B * ((|t| * C * ((d * TorusModel.V d l : ℕ) : ℝ)) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial _).mul_left B
  refine Summable.of_norm_bounded hmaj fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow]
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]
  have hsum_le : |∑ e : Fin n → TorusModel.E d l, φ n e| ≤ ((d * TorusModel.V d l : ℕ) : ℝ) ^ n * (B * C ^ n) := by
    calc |∑ e : Fin n → TorusModel.E d l, φ n e|
        ≤ ∑ e : Fin n → TorusModel.E d l, |φ n e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : Fin n → TorusModel.E d l, (B * C ^ n) := Finset.sum_le_sum fun e _ => hφ n e
      _ = ((d * TorusModel.V d l : ℕ) : ℝ) ^ n * (B * C ^ n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcardE, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  calc |t| ^ n / (n.factorial : ℝ) * |∑ e : Fin n → TorusModel.E d l, φ n e|
      ≤ |t| ^ n / (n.factorial : ℝ) * (((d * TorusModel.V d l : ℕ) : ℝ) ^ n * (B * C ^ n)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = B * ((|t| * C * ((d * TorusModel.V d l : ℕ) : ℝ)) ^ n / (n.factorial : ℝ)) := by
        rw [mul_pow, mul_pow]; ring

lemma seqAvg_add_of_pow (d l : ℕ) (t : ℝ) {φ ψ : ∀ n : ℕ, (Fin n → TorusModel.E d l) → ℝ}
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hφ : ∀ n f, |φ n f| ≤ B * C ^ n) (hψ : ∀ n f, |ψ n f| ≤ B * C ^ n) :
    PoissonInsertion.seqAvg d l t (fun n f => φ n f + ψ n f) =
      PoissonInsertion.seqAvg d l t φ + PoissonInsertion.seqAvg d l t ψ := by
  unfold PoissonInsertion.seqAvg
  have h1 := summable_seqAvg_of_pow_bound d l t φ hB hC hφ
  have h2 := summable_seqAvg_of_pow_bound d l t ψ hB hC hψ
  simp_rw [Finset.sum_add_distrib, mul_add]
  rw [h1.tsum_add h2, mul_add]

lemma seqAvg_mono_of_pow (d l : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {φ ψ : ∀ n : ℕ, (Fin n → TorusModel.E d l) → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hφ : ∀ n f, |φ n f| ≤ B * C ^ n) (hψ : ∀ n f, |ψ n f| ≤ B * C ^ n)
    (hle : ∀ n f, φ n f ≤ ψ n f) :
    PoissonInsertion.seqAvg d l t φ ≤ PoissonInsertion.seqAvg d l t ψ := by
  unfold PoissonInsertion.seqAvg
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact (summable_seqAvg_of_pow_bound d l t φ hB hC hφ).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => hle n f) (by positivity))
    (summable_seqAvg_of_pow_bound d l t ψ hB hC hψ)

/-- Reversal invariance of `PoissonInsertion.seqAvg`. -/
lemma seqAvg_rev (d l : ℕ) (t : ℝ) (φ : ∀ n : ℕ, (Fin n → TorusModel.E d l) → ℝ) :
    PoissonInsertion.seqAvg d l t (fun n f => φ n (fun i => f i.rev)) =
      PoissonInsertion.seqAvg d l t φ := by
  unfold PoissonInsertion.seqAvg
  congr 1; apply tsum_congr; intro n; congr 1
  let revE : (Fin n → TorusModel.E d l) ≃ (Fin n → TorusModel.E d l) :=
    { toFun := fun f i => f i.rev
      invFun := fun f i => f i.rev
      left_inv := fun f => funext fun i => by simp
      right_inv := fun f => funext fun i => by simp }
  exact Fintype.sum_bijective revE revE.bijective _ _ fun _ => rfl

/-- `endpL d l n f = TorusModel.net d l n (fun i => f i.rev)`. -/
lemma endpL_eq_net_rev (d l n : ℕ) (f : Fin n → TorusModel.E d l) :
    endpL d l n f = TorusModel.net d l n (fun i => f i.rev) := by
  unfold endpL runL TorusModel.net
  congr 1
  have h1 : (List.range n).map (fun r => if h : r < n then TorusModel.step d l (f ⟨r, h⟩) else 1) =
      (List.finRange n).map (fun i => TorusModel.step d l (f i)) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      have hk : k < n := by simpa using hk1
      simp [hk]
  rw [h1, ← List.map_reverse]
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hk : k < n := by simpa using hk2
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_finRange, List.length_finRange]
    congr 2; ext; simp [Fin.rev]; omega

lemma seqAvg_endpL_eq_avg (d l : ℕ) (t : ℝ) (F : Equiv.Perm (TorusModel.X d l) → ℝ) :
    PoissonInsertion.seqAvg d l t (fun n f => F (endpL d l n f)) = TorusModel.avg d l t F := by
  simp_rw [endpL_eq_net_rev]
  rw [seqAvg_rev d l t (fun n f => F (TorusModel.net d l n f))]
  exact (PoissonInsertion.avg_eq_seqAvg d l t F).symm

/-- Bijection between `(Fin a → α) × (Fin b → α)` and `Fin (a + b) → α` via `Fin.append`. -/
private def finAppendEquiv {α : Type*} (a b : ℕ) : (Fin a → α) × (Fin b → α) ≃ (Fin (a + b) → α) where
  toFun p := Fin.append p.1 p.2
  invFun f := (fun i => f (Fin.castAdd b i), fun j => f (Fin.natAdd a j))
  left_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv f := by
    ext k
    dsimp only
    by_cases hk : k.val < a
    · have heq : k = Fin.castAdd b ⟨k.val, hk⟩ := by ext; rfl
      conv_lhs => rw [heq]
      rw [Fin.append_left, ← heq]
    · have hk' : k.val - a < b := by omega
      have heq : k = Fin.natAdd a ⟨k.val - a, hk'⟩ := by ext; simp; omega
      conv_lhs => rw [heq]
      rw [Fin.append_right, ← heq]

/-- Exact time-splitting identity for `PoissonInsertion.seqAvg` on polynomially/exponentially bounded `φ`. -/
theorem seqAvg_time_split (d l : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (φ : ∀ n : ℕ, (Fin n → TorusModel.E d l) → ℝ)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hφ : ∀ n f, |φ n f| ≤ B * C ^ n) :
    PoissonInsertion.seqAvg d l (a + b) φ =
      PoissonInsertion.seqAvg d l a (fun n₁ f₁ =>
        PoissonInsertion.seqAvg d l b (fun n₂ f₂ => φ (n₁ + n₂) (Fin.append f₁ f₂))) := by
  have hcardE : Fintype.card (TorusModel.E d l) = d * TorusModel.V d l := by
    simp [TorusModel.E, TorusModel.X, TorusModel.V, ZMod.card, mul_comm]
  let term (n₁ n₂ : ℕ) : ℝ :=
    (a ^ n₁ / (n₁.factorial : ℝ)) * (b ^ n₂ / (n₂.factorial : ℝ)) *
      ∑ f₁ : Fin n₁ → TorusModel.E d l, ∑ f₂ : Fin n₂ → TorusModel.E d l, φ (n₁ + n₂) (Fin.append f₁ f₂)
  -- Absolute summability of `term` on `ℕ × ℕ`:
  have hterm_norm : ∀ p : ℕ × ℕ,
      ‖term p.1 p.2‖ ≤
        B * ((a * C * ((d * TorusModel.V d l : ℕ) : ℝ)) ^ p.1 / (p.1.factorial : ℝ)) *
            ((b * C * ((d * TorusModel.V d l : ℕ) : ℝ)) ^ p.2 / (p.2.factorial : ℝ)) := by
    rintro ⟨n₁, n₂⟩
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg (pow_nonneg ha _) (Nat.cast_nonneg _)),
      abs_of_nonneg (div_nonneg (pow_nonneg hb _) (Nat.cast_nonneg _))]
    have hs : |∑ f₁ : Fin n₁ → TorusModel.E d l, ∑ f₂ : Fin n₂ → TorusModel.E d l, φ (n₁ + n₂) (Fin.append f₁ f₂)| ≤
        ((d * TorusModel.V d l : ℕ) : ℝ) ^ n₁ * ((d * TorusModel.V d l : ℕ) : ℝ) ^ n₂ * (B * C ^ n₁ * C ^ n₂) := by
      calc _ ≤ ∑ f₁ : Fin n₁ → TorusModel.E d l, ∑ f₂ : Fin n₂ → TorusModel.E d l, |φ (n₁ + n₂) (Fin.append f₁ f₂)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _f₁ : Fin n₁ → TorusModel.E d l, ∑ _f₂ : Fin n₂ → TorusModel.E d l, (B * C ^ (n₁ + n₂)) :=
            Finset.sum_le_sum fun f₁ _ => Finset.sum_le_sum fun f₂ _ => hφ (n₁ + n₂) (Fin.append f₁ f₂)
        _ = ((d * TorusModel.V d l : ℕ) : ℝ) ^ n₁ * ((d * TorusModel.V d l : ℕ) : ℝ) ^ n₂ * (B * C ^ n₁ * C ^ n₂) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcardE, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, pow_add]; ring
    calc _ ≤ (a ^ n₁ / (n₁.factorial : ℝ)) * (b ^ n₂ / (n₂.factorial : ℝ)) *
            (((d * TorusModel.V d l : ℕ) : ℝ) ^ n₁ * ((d * TorusModel.V d l : ℕ) : ℝ) ^ n₂ * (B * C ^ n₁ * C ^ n₂)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
  have hsum_prod : Summable (fun p : ℕ × ℕ => term p.1 p.2) := by
    have h1 := (Real.summable_pow_div_factorial (a * C * ((d * TorusModel.V d l : ℕ) : ℝ))).mul_left B
    have h2 := Real.summable_pow_div_factorial (b * C * ((d * TorusModel.V d l : ℕ) : ℝ))
    exact Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)) hterm_norm
  -- Express LHS as `exp * ∑' n, ∑ k ∈ range (n+1), term k (n - k)` and RHS as `exp * ∑' n₁, ∑' n₂, term n₁ n₂`:
  have hLHS : (∑' n : ℕ, (a + b) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → TorusModel.E d l, φ n e) =
      ∑' p : ℕ × ℕ, term p.1 p.2 := by
    let eAnt : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
      { toFun := fun ⟨n, k⟩ => (k.val, n - k.val)
        invFun := fun p => ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
        left_inv := fun ⟨n, k⟩ => by
          have h : k.val + (n - k.val) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt)
          refine Sigma.ext h ?_
          exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl
        right_inv := fun ⟨x, y⟩ => by ext <;> simp }
    have hsum_sig : Summable (fun s : Σ n : ℕ, Fin (n + 1) => term (eAnt s).1 (eAnt s).2) :=
      hsum_prod.comp_injective eAnt.injective
    have hsig_eq : (∑' p : ℕ × ℕ, term p.1 p.2) = ∑' n : ℕ, ∑ k : Fin (n + 1), term k.val (n - k.val) := by
      rw [← eAnt.tsum_eq (fun p : ℕ × ℕ => term p.1 p.2), hsum_sig.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
      apply tsum_congr; intro n; rw [tsum_fintype]; rfl
    rw [hsig_eq]
    apply tsum_congr; intro n
    rw [add_pow]
    have hsum_eq : ∀ k ∈ Finset.range (n + 1),
        a ^ k * b ^ (n - k) * (n.choose k : ℝ) / (n.factorial : ℝ) * ∑ e : Fin n → TorusModel.E d l, φ n e =
          term k (n - k) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hchoose : (n.choose k : ℝ) / (n.factorial : ℝ) = 1 / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
        have hc : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
        have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hnkf : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
        field_simp [hnf, hkf, hnkf]; linarith
      have hadd : k + (n - k) = n := Nat.add_sub_of_le hkn
      have hbij_gen : ∀ m (hm : k + m = n), ∑ e : Fin n → TorusModel.E d l, φ n e =
          ∑ f₁ : Fin k → TorusModel.E d l, ∑ f₂ : Fin m → TorusModel.E d l, φ (k + m) (Fin.append f₁ f₂) := by
        rintro m rfl
        rw [← Fintype.sum_prod_type']
        exact (Fintype.sum_bijective (finAppendEquiv k m) (finAppendEquiv k m).bijective _ _ fun _ => rfl).symm
      have hbij := hbij_gen (n - k) hadd
      dsimp only [term]
      rw [← hbij, mul_div_assoc, hchoose]; ring
    rw [Finset.sum_div, Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k => term k (n - k)) (n + 1)]
    exact Finset.sum_congr rfl fun k hk => hsum_eq k hk
  have hRHS : (∑' n₁ : ℕ, a ^ n₁ / (n₁.factorial : ℝ) *
        ∑ f₁ : Fin n₁ → TorusModel.E d l,
          ∑' n₂ : ℕ, b ^ n₂ / (n₂.factorial : ℝ) *
            ∑ f₂ : Fin n₂ → TorusModel.E d l, φ (n₁ + n₂) (Fin.append f₁ f₂)) =
      ∑' p : ℕ × ℕ, term p.1 p.2 := by
    rw [hsum_prod.tsum_prod]
    apply tsum_congr; intro n₁
    have hinner_sum : ∀ f₁ : Fin n₁ → TorusModel.E d l,
        Summable (fun n₂ : ℕ => b ^ n₂ / (n₂.factorial : ℝ) *
          ∑ f₂ : Fin n₂ → TorusModel.E d l, φ (n₁ + n₂) (Fin.append f₁ f₂)) := fun f₁ =>
      summable_seqAvg_of_pow_bound d l b (fun n₂ f₂ => φ (n₁ + n₂) (Fin.append f₁ f₂))
        (by positivity : 0 ≤ B * C ^ n₁) hC (fun n₂ f₂ => by rw [mul_assoc B, ← pow_add]; exact hφ (n₁ + n₂) _)
    rw [← Summable.tsum_finsetSum fun f₁ _ => hinner_sum f₁, ← tsum_mul_left]
    apply tsum_congr; intro n₂; dsimp only [term]
    rw [← Finset.mul_sum]; ring
  unfold PoissonInsertion.seqAvg
  rw [hLHS]
  have hexp : Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * (a + b)) =
      Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * a) * Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * b) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, mul_assoc, ← hRHS]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr; intro n₁
  simp_rw [← Finset.mul_sum]
  ring

/-- `runL` and `endpL` on appended edge words `Fin.append f₁ f₂`. -/
lemma runL_append_left (d l n₁ n₂ : ℕ) (f₁ : Fin n₁ → TorusModel.E d l) (f₂ : Fin n₂ → TorusModel.E d l)
    {j : ℕ} (hj : j ≤ n₁) :
    runL d l (n₁ + n₂) (Fin.append f₁ f₂) j = runL d l n₁ f₁ j := by
  unfold runL
  congr 2
  refine List.map_congr_left fun r hr => ?_
  have hr_lt : r < n₁ := lt_of_lt_of_le (List.mem_range.mp hr) hj
  have hr_tot : r < n₁ + n₂ := by omega
  simp only [hr_lt, hr_tot, ↓reduceDIte]
  have heq : (⟨r, hr_tot⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨r, hr_lt⟩ := by ext; rfl
  rw [heq, Fin.append_left]

lemma endpL_append (d l n₁ n₂ : ℕ) (f₁ : Fin n₁ → TorusModel.E d l) (f₂ : Fin n₂ → TorusModel.E d l) :
    endpL d l (n₁ + n₂) (Fin.append f₁ f₂) = endpL d l n₂ f₂ * endpL d l n₁ f₁ := by
  unfold endpL runL
  rw [List.range_add, List.map_append, List.reverse_append, List.prod_append]
  congr 1
  · congr 1
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun r hr => ?_
    have hr_lt : r < n₂ := List.mem_range.mp hr
    have hr_tot : n₁ + r < n₁ + n₂ := by omega
    simp only [Function.comp_apply, hr_lt, hr_tot, ↓reduceDIte]
    have heq : (⟨n₁ + r, hr_tot⟩ : Fin (n₁ + n₂)) = Fin.natAdd n₁ ⟨r, hr_lt⟩ := by ext; rfl
    rw [heq, Fin.append_right]
  · congr 1
    congr 1
    refine List.map_congr_left fun r hr => ?_
    have hr_lt : r < n₁ := List.mem_range.mp hr
    have hr_tot : r < n₁ + n₂ := by omega
    simp only [hr_lt, hr_tot, ↓reduceDIte]
    have heq : (⟨r, hr_tot⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨r, hr_lt⟩ := by ext; rfl
    rw [heq, Fin.append_left]

/-- Exact algebraic identity moving `liftPerm T τ` past `σ_main` to the right of `σ_tail * σ_main`. -/
lemma mul_liftPerm_mul_eq {d l k : ℕ} (σ_tail σ_main : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T) (τ : Equiv.Perm (Fin k)) :
    (σ_tail * BoxReconnectQ25.liftPerm T hT τ) * σ_main =
      (σ_tail * σ_main) * BoxReconnectQ25.liftPerm (fun i => σ_main⁻¹ (T i)) (σ_main⁻¹.injective.comp hT) τ := by
  let T' : Fin k → TorusModel.X d l := fun i => σ_main⁻¹ (T i)
  have hT' : Function.Injective T' := σ_main⁻¹.injective.comp hT
  change (σ_tail * BoxReconnectQ25.liftPerm T hT τ) * σ_main =
    (σ_tail * σ_main) * BoxReconnectQ25.liftPerm T' hT' τ
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases hx : ∃ i : Fin k, σ_main x = T i
  · rcases hx with ⟨i, hi⟩
    have hxi : x = T' i := by dsimp only [T']; rw [← hi]; simp
    have h1 : σ_main (T' i) = T i := by dsimp only [T']; simp
    have h2 : σ_main (T' (τ i)) = T (τ i) := by dsimp only [T']; simp
    rw [hxi, BoxReconnectQ25.liftPerm_apply_mem hT' τ i, h1, h2, BoxReconnectQ25.liftPerm_apply_mem hT τ i]
  · push Not at hx
    have hnot1 : ∀ i : Fin k, T i ≠ σ_main x := fun i h => hx i h.symm
    have hnot2 : ∀ i : Fin k, T' i ≠ x := fun i h => hx i (by dsimp only [T'] at h; rw [← h]; simp)
    rw [BoxReconnectQ25.liftPerm_apply_not_mem hT τ hnot1, BoxReconnectQ25.liftPerm_apply_not_mem hT' τ hnot2]

/-- Conjugation invariance of `CutSegmentQ26` invariants and `W_same_cut` / `W_diff_cut`. -/
lemma conj_cut_invariants {d l k : ℕ} (σ g : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (W : TorusModel.X d l → TorusModel.X d l → ℝ) :
    let σ' := g⁻¹ * σ * g
    let T' : Fin k → TorusModel.X d l := fun i => g⁻¹ (T i)
    let hT' : Function.Injective T' := g⁻¹.injective.comp hT
    (∀ j, CutSegmentQ26.inArc σ' T' hT' j = (CutSegmentQ26.inArc σ T hT j).image (fun x => g⁻¹ x)) ∧
    (∀ j, CutSegmentQ26.segWeight σ' T' hT' j = CutSegmentQ26.segWeight σ T hT j) ∧
    (CutSegmentQ26.cutMass σ' T' hT' = CutSegmentQ26.cutMass σ T hT) ∧
    (CutSegmentQ26.maxUncut σ' T' = CutSegmentQ26.maxUncut σ T) ∧
    (W_same_cut σ' T' hT' W = W_same_cut σ T hT (fun x y => W (g⁻¹ x) (g⁻¹ y))) ∧
    (W_diff_cut σ' T' hT' W = W_diff_cut σ T hT (fun x y => W (g⁻¹ x) (g⁻¹ y))) := by
  intro σ' T' hT'
  have hiter : ∀ (m : ℕ) (x : TorusModel.X d l), (⇑σ')^[m] (g⁻¹ x) = g⁻¹ ((⇑σ)^[m] x) := fun m x => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [σ', Equiv.Perm.mul_apply]
  have hout : ∀ i, CutSegmentQ26.outLen d l σ' T' i = CutSegmentQ26.outLen d l σ T i := fun i => by
    have hsp := CutSegmentQ26.outLen_spec σ T i
    have hsp' := CutSegmentQ26.outLen_spec σ' T' i
    apply le_antisymm
    · by_contra hgt; have hlt := not_le.mp hgt
      rcases hsp.2.2.1 with ⟨j, hj⟩
      exact hsp'.2.2.2 _ hsp.1 hlt j (by dsimp only [T']; rw [hiter, hj])
    · by_contra hgt; have hlt := not_le.mp hgt
      rcases hsp'.2.2.1 with ⟨j, hj⟩
      dsimp only [T'] at hj; rw [hiter] at hj
      exact hsp.2.2.2 _ hsp'.1 hlt j (g⁻¹.injective hj)
  have hseg : CutSegmentQ26.segPerm σ' T' hT' = CutSegmentQ26.segPerm σ T hT := by
    apply Equiv.ext; intro i; apply hT; apply g⁻¹.injective
    have h1 := CutSegmentQ26.segPerm_spec σ' T' hT' i
    have h2 := CutSegmentQ26.segPerm_spec σ T hT i
    rw [hout i] at h1; dsimp only [T'] at h1; rw [hiter, h2] at h1; exact h1.symm
  have hinLen : ∀ j, CutSegmentQ26.inLen σ' T' hT' j = CutSegmentQ26.inLen σ T hT j := fun j => by
    unfold CutSegmentQ26.inLen; rw [hseg, hout]
  have hinArc : ∀ j, CutSegmentQ26.inArc σ' T' hT' j = (CutSegmentQ26.inArc σ T hT j).image (fun x => g⁻¹ x) := fun j => by
    unfold CutSegmentQ26.inArc
    rw [hinLen, hseg, Finset.image_image]
    refine Finset.image_congr fun m _ => ?_
    dsimp only [Function.comp_apply, T']; exact hiter m _
  have hsw : ∀ j, CutSegmentQ26.segWeight σ' T' hT' j = CutSegmentQ26.segWeight σ T hT j := fun j => by
    unfold CutSegmentQ26.segWeight; rw [hinLen]
  have hcm : CutSegmentQ26.cutMass σ' T' hT' = CutSegmentQ26.cutMass σ T hT := by
    unfold CutSegmentQ26.cutMass; simp_rw [hsw]
  have hlen : ∀ x, TorusModel.len d l σ' (g⁻¹ x) = TorusModel.len d l σ x := fun x => by
    unfold TorusModel.len; congr 1
    refine List.filter_congr fun j _ => ?_
    have heq : ((⇑σ')^[j] (g⁻¹ x) = g⁻¹ x) ↔ ((⇑σ)^[j] x = x) := by rw [hiter, g⁻¹.injective.eq_iff]
    simp only [decide_eq_decide]
    exact and_congr_right fun _ => heq
  have hcyc : ∀ x y, g⁻¹ y ∈ CyclicFourierFejer.cycleFinset σ' (g⁻¹ x) ↔ y ∈ CyclicFourierFejer.cycleFinset σ x := fun x y => by
    have h1 : ∀ (τ : Equiv.Perm (TorusModel.X d l)) (a b : TorusModel.X d l),
        b ∈ CyclicFourierFejer.cycleFinset τ a ↔ ∃ m : ℕ, (⇑τ)^[m] a = b := fun τ a b => by
      unfold CyclicFourierFejer.cycleFinset
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨m, _, rfl⟩; exact ⟨m, rfl⟩
      · rintro ⟨m, rfl⟩
        exact ⟨m % CyclicFourierFejer.cycleLen τ a, Nat.mod_lt m (CyclicFourierFejer.cycleLen_pos τ a),
          Function.iterate_mod_minimalPeriod_eq⟩
    rw [h1, h1]
    constructor
    · rintro ⟨m, hm⟩; rw [hiter] at hm; exact ⟨m, g⁻¹.injective hm⟩
    · rintro ⟨m, hm⟩; exact ⟨m, by rw [hiter, hm]⟩
  have hmu : CutSegmentQ26.maxUncut σ' T' = CutSegmentQ26.maxUncut σ T := by
    unfold CutSegmentQ26.maxUncut; congr 1
    have hsup : ({v : TorusModel.X d l | ∀ j : Fin k, T' j ∉ CyclicFourierFejer.cycleFinset σ' v} : Finset _).sup
          (fun v => TorusModel.len d l σ' v) =
        ({v : TorusModel.X d l | ∀ j : Fin k, T j ∉ CyclicFourierFejer.cycleFinset σ v} : Finset _).sup
          (fun v => TorusModel.len d l σ v) := by
      apply le_antisymm
      · refine Finset.sup_le fun v hv => ?_
        have hgx : v = g⁻¹ (g v) := by simp
        rw [hgx, hlen (g v)]
        refine Finset.le_sup (f := fun u => TorusModel.len d l σ u) ?_
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
        exact (Finset.mem_filter.mp hv).2 j (by rw [hgx]; exact (hcyc (g v) (T j)).mpr hj)
      · refine Finset.sup_le fun v hv => ?_
        rw [← hlen v]
        refine Finset.le_sup (f := fun u => TorusModel.len d l σ' u) ?_
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
        exact (Finset.mem_filter.mp hv).2 j ((hcyc v (T j)).mp hj)
    exact congrArg Nat.cast hsup
  have hWs : W_same_cut σ' T' hT' W = W_same_cut σ T hT (fun x y => W (g⁻¹ x) (g⁻¹ y)) := by
    unfold W_same_cut
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hinArc j, Finset.sum_image (fun _ _ _ _ h => g⁻¹.injective h)]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_image (fun _ _ _ _ h => g⁻¹.injective h)
  have hWd : W_diff_cut σ' T' hT' W = W_diff_cut σ T hT (fun x y => W (g⁻¹ x) (g⁻¹ y)) := by
    unfold W_diff_cut
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hinArc i, Finset.sum_image (fun _ _ _ _ h => g⁻¹.injective h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hinArc j, Finset.sum_image (fun _ _ _ _ h => g⁻¹.injective h)]
  exact ⟨hinArc, hsw, hcm, hmu, hWs, hWd⟩

end SeqAvgTimeSplitAndConj

section BridgeMatrixTruncation

/-- Raw existing-bridge matrix `W_H_raw` matching `devH_val`. -/
def W_H_raw (d l : ℕ) (β : ℝ) (n : ℕ) (f : Fin n → TorusModel.E d l) (x y : TorusModel.X d l) : ℝ :=
  (1 / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) *
    ∑ j : Fin n,
      if (runL d l n f j.val)⁻¹ (f j).1 = x ∧
         (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y
      then (1 : ℝ) else 0

/-- Forward hop count of vertex `x` along word `f : Fin n → E d l`. -/
def fwdHop (d l n : ℕ) (f : Fin n → TorusModel.E d l) (x : TorusModel.X d l) : ℕ :=
  BallDecouplingQ31.hopCount (((List.finRange n).map f).reverse) x

/-- Truncated existing-bridge matrix keeping only bells whose endpoints both have `fwdHop < K_cap`. -/
def W_H_trunc (d l : ℕ) (β : ℝ) (K_cap n : ℕ) (f : Fin n → TorusModel.E d l) (x y : TorusModel.X d l) : ℝ :=
  (1 / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) *
    ∑ j : Fin n,
      if (runL d l n f j.val)⁻¹ (f j).1 = x ∧
         (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y ∧
         fwdHop d l n f x < K_cap ∧
         fwdHop d l n f y < K_cap
      then (1 : ℝ) else 0

/-- Post-bell product `((List.Ico (j+1) n).map step).reverse.prod` so `endpL = postRunL j * step (f j) * runL j`. -/
def postRunL (d l n : ℕ) (f : Fin n → TorusModel.E d l) (j : ℕ) : Equiv.Perm (TorusModel.X d l) :=
  (((List.range n).drop (j + 1)).map (fun r => if h : r < n then TorusModel.step d l (f ⟨r, h⟩) else 1)).reverse.prod

/-- Pushforward of `W_H_raw` by `endpL d l n f`. -/
def W_H_push (d l : ℕ) (β : ℝ) (n : ℕ) (f : Fin n → TorusModel.E d l) (x y : TorusModel.X d l) : ℝ :=
  W_H_raw d l β n f ((endpL d l n f)⁻¹ x) ((endpL d l n f)⁻¹ y)

lemma sum_W_H_raw_eq (d l : ℕ) (β : ℝ) (n : ℕ) (f : Fin n → TorusModel.E d l)
    (A B : Finset (TorusModel.X d l)) :
    (∑ x ∈ A, ∑ y ∈ B, W_H_raw d l β n f x y) =
      (∑ j : Fin n,
        if (runL d l n f j.val)⁻¹ (f j).1 ∈ A ∧
           (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) ∈ B
        then (1 : ℝ) else 0) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) := by
  unfold W_H_raw
  simp_rw [← Finset.mul_sum]
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  congr 1
  trans ∑ x ∈ A, ∑ j : Fin n, ∑ y ∈ B,
    if (runL d l n f j.val)⁻¹ (f j).1 = x ∧ (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y
    then (1 : ℝ) else 0
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ x : TorusModel.X d l,
        (∑ y ∈ B, if (runL d l n f j.val)⁻¹ (f j).1 = x ∧
            (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y then (1 : ℝ) else 0) =
          if (runL d l n f j.val)⁻¹ (f j).1 = x ∧
            (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) ∈ B then 1 else 0 := fun x => by
      by_cases hx : (runL d l n f j.val)⁻¹ (f j).1 = x
      · simp only [hx, true_and, Finset.sum_ite_eq]
      · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [h1]
    by_cases hB : (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) ∈ B
    · simp only [hB, and_true, Finset.sum_ite_eq]
    · simp only [hB, and_false, ↓reduceIte, Finset.sum_const_zero]

lemma arcDevH_eq_arcDevMat (d l : ℕ) (β η lam mix : ℝ) (n : ℕ) (f : Fin n → TorusModel.E d l) :
    arcDevH d l β η lam mix n f = arcDevMat d l (endpL d l n f) (W_H_raw d l β n f) η (2 * mix) lam := by
  unfold arcDevH arcDevMat devH_val devMat_val
  congr 1; ext v; simp only [Set.mem_ofPred_eq, sum_W_H_raw_eq]

/-- Exact characterization of `fwdHop` as the number of bells touching the forward orbit of `x`. -/
lemma fwdHop_eq_card (d l n : ℕ) (f : Fin n → TorusModel.E d l) (x : TorusModel.X d l) :
    fwdHop d l n f x =
      ((Finset.univ : Finset (Fin n)).filter fun j =>
        (f j).1 = runL d l n f j.val x ∨ TorusModel.step d l (f j) (f j).1 = runL d l n f j.val x).card := by
  induction n with
  | zero => simp [fwdHop, BallDecouplingQ31.hopCount]
  | succ n ih =>
    let f' : Fin n → TorusModel.E d l := fun i => f i.castSucc
    have hrev : ((List.finRange (n + 1)).map f).reverse = f (Fin.last n) :: ((List.finRange n).map f').reverse := by
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.map_map]
      rfl
    have hprod : ((((List.finRange n).map f').reverse).map (TorusModel.step d l)).prod = runL d l (n + 1) f n := by
      have h1 : endpL d l n f' = runL d l (n + 1) f n := by
        unfold endpL runL
        congr 2; refine List.map_congr_left fun r hr => ?_
        have hrn : r < n := List.mem_range.mp hr
        have hrn1 : r < n + 1 := by omega
        simp [hrn, hrn1, f']
      rw [← h1]
      unfold endpL runL
      rw [← List.map_reverse]; congr 1
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        have hk : k < n := by simpa using hk1
        have hlt : n - 1 - k < n := by omega
        simp [hlt]
    have htouch : ∀ y (e : TorusModel.E d l),
        (BallDecouplingQ31.edgeTouches y e = true) ↔ (e.1 = y ∨ TorusModel.step d l e e.1 = y) := fun y e => by
      unfold BallDecouplingQ31.edgeTouches TorusModel.step
      simp only [decide_eq_true_eq, Equiv.swap_apply_left]
      have htip : e.1 + NearestArcPrep.eVecT d (l + 3) e.2 = fun i => e.1 i + if i = e.2 then 1 else 0 := by
        ext i; simp [NearestArcPrep.eVecT]
      rw [htip]; constructor <;> rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm; exact Or.inl h.symm; exact Or.inr h.symm]
    unfold fwdHop
    rw [hrev, BallDecouplingQ31.hopCount, hprod]
    have hih := ih f'
    unfold fwdHop at hih
    rw [hih]
    -- Split `Fin (n + 1)` into `Fin.castSucc` (`< n`) and `Fin.last n`:
    have hrun_cast : ∀ i : Fin n, runL d l (n + 1) f i.val = runL d l n f' i.val := fun i => by
      unfold runL; congr 2; refine List.map_congr_left fun r hr => ?_
      have hrn : r < n := lt_trans (List.mem_range.mp hr) i.isLt
      have hrn1 : r < n + 1 := by omega
      simp [hrn, hrn1, f']
    have hcard_split :
        ((Finset.univ : Finset (Fin (n + 1))).filter fun j =>
          (f j).1 = runL d l (n + 1) f j.val x ∨ TorusModel.step d l (f j) (f j).1 = runL d l (n + 1) f j.val x).card =
        ((Finset.univ : Finset (Fin n)).filter fun i =>
          (f' i).1 = runL d l n f' i.val x ∨ TorusModel.step d l (f' i) (f' i).1 = runL d l n f' i.val x).card +
        if (f (Fin.last n)).1 = runL d l (n + 1) f n x ∨
            TorusModel.step d l (f (Fin.last n)) (f (Fin.last n)).1 = runL d l (n + 1) f n x then 1 else 0 := by
      simp_rw [Finset.card_filter, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, hrun_cast]
      rfl
    rw [hcard_split]
    congr 1
    by_cases ht : BallDecouplingQ31.edgeTouches (runL d l (n + 1) f n x) (f (Fin.last n)) = true
    · simp [ht, (htouch _ _).mp ht]
    · simp [ht, (show ¬((f (Fin.last n)).1 = runL d l (n + 1) f n x ∨
        TorusModel.step d l (f (Fin.last n)) (f (Fin.last n)).1 = runL d l (n + 1) f n x) from fun h => ht ((htouch _ _).mpr h))]

lemma W_H_trunc_nonneg (d l : ℕ) {β : ℝ} (hβ : 0 ≤ β) (K_cap n : ℕ) (f : Fin n → TorusModel.E d l)
    (x y : TorusModel.X d l) : 0 ≤ W_H_trunc d l β K_cap n f x y := by
  unfold W_H_trunc
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

lemma W_H_trunc_row_le {d l : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 1 ≤ β) (K_cap n : ℕ)
    (f : Fin n → TorusModel.E d l) (x : TorusModel.X d l) :
    ∑ y : TorusModel.X d l, W_H_trunc d l β K_cap n f x y ≤ (K_cap : ℝ) / (TorusModel.V d l : ℝ) := by
  unfold W_H_trunc
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ j : Fin n,
      (∑ y : TorusModel.X d l,
        if (runL d l n f j.val)⁻¹ (f j).1 = x ∧
           (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y ∧
           fwdHop d l n f x < K_cap ∧ fwdHop d l n f y < K_cap then (1 : ℝ) else 0) ≤
      if (f j).1 = runL d l n f j.val x ∧ fwdHop d l n f x < K_cap then 1 else 0 := fun j => by
    by_cases hx : (runL d l n f j.val)⁻¹ (f j).1 = x
    · have hx' : (f j).1 = runL d l n f j.val x := by rw [← hx]; simp
      by_cases hk : fwdHop d l n f x < K_cap
      · conv_rhs => simp only [hx', hk, and_self, ↓reduceIte]
        have h1 : ∀ y : TorusModel.X d l,
            (if (runL d l n f j.val)⁻¹ (f j).1 = x ∧
                (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y ∧
                fwdHop d l n f x < K_cap ∧ fwdHop d l n f y < K_cap then (1 : ℝ) else 0) ≤
            if (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y then 1 else 0 := fun y => by
          split_ifs <;> simp_all
        refine (Finset.sum_le_sum fun y _ => h1 y).trans_eq ?_
        rw [Finset.sum_ite_eq]; simp
      · simp [hk]
    · have hx' : ¬((f j).1 = runL d l n f j.val x) := fun h => hx (by rw [h]; simp)
      simp only [hx, hx', false_and, ↓reduceIte, Finset.sum_const_zero, le_rfl]
  have hsum_le : ∑ j : Fin n, ∑ y : TorusModel.X d l,
        (if (runL d l n f j.val)⁻¹ (f j).1 = x ∧
            (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y ∧
            fwdHop d l n f x < K_cap ∧ fwdHop d l n f y < K_cap then (1 : ℝ) else 0) ≤ (K_cap : ℝ) := by
    refine (Finset.sum_le_sum fun j _ => hinner j).trans ?_
    by_cases hk : fwdHop d l n f x < K_cap
    · simp only [hk, and_true, Finset.sum_boole]
      have hsub : ((Finset.univ : Finset (Fin n)).filter fun j => (f j).1 = runL d l n f j.val x) ⊆
          (Finset.univ : Finset (Fin n)).filter fun j =>
            (f j).1 = runL d l n f j.val x ∨ TorusModel.step d l (f j) (f j).1 = runL d l n f j.val x :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hj).2⟩
      have hc : (((Finset.univ : Finset (Fin n)).filter fun j => (f j).1 = runL d l n f j.val x).card) ≤ K_cap :=
        ((Finset.card_le_card hsub).trans_eq (fwdHop_eq_card d l n f x).symm).trans hk.le
      exact_mod_cast hc
    · simp [hk]
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hβd : (1 : ℝ) ≤ β * (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  calc (1 / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) * _
      ≤ (1 / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) * (K_cap : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (K_cap : ℝ) / ((β * (d : ℝ)) * (TorusModel.V d l : ℝ)) := by ring
    _ ≤ (K_cap : ℝ) / (1 * (TorusModel.V d l : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (mul_le_mul_of_nonneg_right hβd hV_pos.le)
    _ = (K_cap : ℝ) / (TorusModel.V d l : ℝ) := by rw [one_mul]

lemma W_H_trunc_col_le {d l : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 1 ≤ β) (K_cap n : ℕ)
    (f : Fin n → TorusModel.E d l) (y : TorusModel.X d l) :
    ∑ x : TorusModel.X d l, W_H_trunc d l β K_cap n f x y ≤ (K_cap : ℝ) / (TorusModel.V d l : ℝ) := by
  unfold W_H_trunc
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ j : Fin n,
      (∑ x : TorusModel.X d l,
        if (runL d l n f j.val)⁻¹ (f j).1 = x ∧
           (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y ∧
           fwdHop d l n f x < K_cap ∧ fwdHop d l n f y < K_cap then (1 : ℝ) else 0) ≤
      if TorusModel.step d l (f j) (f j).1 = runL d l n f j.val y ∧ fwdHop d l n f y < K_cap then 1 else 0 := fun j => by
    by_cases hy : (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y
    · have hy' : TorusModel.step d l (f j) (f j).1 = runL d l n f j.val y := by rw [← hy]; simp
      by_cases hk : fwdHop d l n f y < K_cap
      · conv_rhs => simp only [hy', hk, and_self, ↓reduceIte]
        have h1 : ∀ x : TorusModel.X d l,
            (if (runL d l n f j.val)⁻¹ (f j).1 = x ∧
                (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y ∧
                fwdHop d l n f x < K_cap ∧ fwdHop d l n f y < K_cap then (1 : ℝ) else 0) ≤
            if (runL d l n f j.val)⁻¹ (f j).1 = x then 1 else 0 := fun x => by
          split_ifs <;> simp_all
        refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
        rw [Finset.sum_ite_eq]; simp
      · simp [hk]
    · have hy' : ¬(TorusModel.step d l (f j) (f j).1 = runL d l n f j.val y) := fun h => hy (by rw [h]; simp)
      simp only [hy, hy', false_and, and_false, ↓reduceIte, Finset.sum_const_zero, le_rfl]
  have hsum_le : ∑ j : Fin n, ∑ x : TorusModel.X d l,
        (if (runL d l n f j.val)⁻¹ (f j).1 = x ∧
            (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y ∧
            fwdHop d l n f x < K_cap ∧ fwdHop d l n f y < K_cap then (1 : ℝ) else 0) ≤ (K_cap : ℝ) := by
    refine (Finset.sum_le_sum fun j _ => hinner j).trans ?_
    by_cases hk : fwdHop d l n f y < K_cap
    · simp only [hk, and_true, Finset.sum_boole]
      have hsub : ((Finset.univ : Finset (Fin n)).filter fun j =>
            TorusModel.step d l (f j) (f j).1 = runL d l n f j.val y) ⊆
          (Finset.univ : Finset (Fin n)).filter fun j =>
            (f j).1 = runL d l n f j.val y ∨ TorusModel.step d l (f j) (f j).1 = runL d l n f j.val y :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hj).2⟩
      have hc : (((Finset.univ : Finset (Fin n)).filter fun j =>
            TorusModel.step d l (f j) (f j).1 = runL d l n f j.val y).card) ≤ K_cap :=
        ((Finset.card_le_card hsub).trans_eq (fwdHop_eq_card d l n f y).symm).trans hk.le
      exact_mod_cast hc
    · simp [hk]
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hβd : (1 : ℝ) ≤ β * (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  calc (1 / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) * _
      ≤ (1 / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) * (K_cap : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (K_cap : ℝ) / ((β * (d : ℝ)) * (TorusModel.V d l : ℝ)) := by ring
    _ ≤ (K_cap : ℝ) / (1 * (TorusModel.V d l : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (mul_le_mul_of_nonneg_right hβd hV_pos.le)
    _ = (K_cap : ℝ) / (TorusModel.V d l : ℝ) := by rw [one_mul]

/-- Total `L¹` mass dropped when truncating `W_H_raw` to `W_H_trunc`. -/
def hopTailMass (d l : ℕ) (β : ℝ) (K_cap n : ℕ) (f : Fin n → TorusModel.E d l) : ℝ :=
  (1 / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) *
    ∑ x : TorusModel.X d l, if K_cap ≤ fwdHop d l n f x then (2 * fwdHop d l n f x : ℝ) else 0

lemma sum_sub_W_H_trunc_le {d l : ℕ} {β : ℝ} (hβ : 0 < β) (K_cap n : ℕ)
    (f : Fin n → TorusModel.E d l) (A B : Finset (TorusModel.X d l)) :
    |(∑ x ∈ A, ∑ y ∈ B, W_H_raw d l β n f x y) - (∑ x ∈ A, ∑ y ∈ B, W_H_trunc d l β K_cap n f x y)| ≤
      hopTailMass d l β K_cap n f := by
  have hdiff_nn : ∀ x y, 0 ≤ W_H_raw d l β n f x y - W_H_trunc d l β K_cap n f x y := fun x y => by
    unfold W_H_raw W_H_trunc
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by split_ifs <;> simp_all)
  have hsub_eq : (∑ x ∈ A, ∑ y ∈ B, W_H_raw d l β n f x y) - (∑ x ∈ A, ∑ y ∈ B, W_H_trunc d l β K_cap n f x y) =
      ∑ x ∈ A, ∑ y ∈ B, (W_H_raw d l β n f x y - W_H_trunc d l β K_cap n f x y) := by
    simp_rw [← Finset.sum_sub_distrib]
  rw [hsub_eq, abs_of_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hdiff_nn x y)]
  calc ∑ x ∈ A, ∑ y ∈ B, (W_H_raw d l β n f x y - W_H_trunc d l β K_cap n f x y)
      ≤ ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l, (W_H_raw d l β n f x y - W_H_trunc d l β K_cap n f x y) :=
        (Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg (fun y => hdiff_nn x y)).trans
          (Finset.sum_le_univ_sum_of_nonneg (fun x => Finset.sum_nonneg fun y _ => hdiff_nn x y))
    _ ≤ hopTailMass d l β K_cap n f := by
        unfold W_H_raw W_H_trunc hopTailMass
        simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        -- Swap `j` to the outside: each dropped bell `j` has `K_cap ≤ fwdHop x_j ∨ K_cap ≤ fwdHop y_j`!
        have hswap : ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l, ∑ j : Fin n,
              ((if (runL d l n f j.val)⁻¹ (f j).1 = x ∧ (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y then (1 : ℝ) else 0) -
               (if (runL d l n f j.val)⁻¹ (f j).1 = x ∧ (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y ∧
                   fwdHop d l n f x < K_cap ∧ fwdHop d l n f y < K_cap then (1 : ℝ) else 0)) ≤
            ∑ j : Fin n,
              ((if K_cap ≤ fwdHop d l n f ((runL d l n f j.val)⁻¹ (f j).1) then (1 : ℝ) else 0) +
               (if K_cap ≤ fwdHop d l n f ((runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1)) then (1 : ℝ) else 0)) := by
          have heq_swap : ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l, ∑ j : Fin n,
              ((if (runL d l n f j.val)⁻¹ (f j).1 = x ∧ (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y then (1 : ℝ) else 0) -
               (if (runL d l n f j.val)⁻¹ (f j).1 = x ∧ (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y ∧
                   fwdHop d l n f x < K_cap ∧ fwdHop d l n f y < K_cap then (1 : ℝ) else 0)) =
            ∑ j : Fin n, ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l,
              ((if (runL d l n f j.val)⁻¹ (f j).1 = x ∧ (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y then (1 : ℝ) else 0) -
               (if (runL d l n f j.val)⁻¹ (f j).1 = x ∧ (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y ∧
                   fwdHop d l n f x < K_cap ∧ fwdHop d l n f y < K_cap then (1 : ℝ) else 0)) := by
            trans ∑ x : TorusModel.X d l, ∑ j : Fin n, ∑ y : TorusModel.X d l,
              ((if (runL d l n f j.val)⁻¹ (f j).1 = x ∧ (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y then (1 : ℝ) else 0) -
               (if (runL d l n f j.val)⁻¹ (f j).1 = x ∧ (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y ∧
                   fwdHop d l n f x < K_cap ∧ fwdHop d l n f y < K_cap then (1 : ℝ) else 0))
            · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
            · exact Finset.sum_comm
          rw [heq_swap]
          refine Finset.sum_le_sum fun j _ => ?_
          set x₀ := (runL d l n f j.val)⁻¹ (f j).1
          set y₀ := (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1)
          have h1 : ∀ x y : TorusModel.X d l,
              ((if x₀ = x ∧ y₀ = y then (1 : ℝ) else 0) -
               (if x₀ = x ∧ y₀ = y ∧ fwdHop d l n f x < K_cap ∧ fwdHop d l n f y < K_cap then (1 : ℝ) else 0)) =
              if x₀ = x ∧ y₀ = y then (if fwdHop d l n f x₀ < K_cap ∧ fwdHop d l n f y₀ < K_cap then 0 else 1) else 0 := fun x y => by
            by_cases h : x₀ = x ∧ y₀ = y
            · rcases h with ⟨rfl, rfl⟩
              by_cases hk : fwdHop d l n f x₀ < K_cap ∧ fwdHop d l n f y₀ < K_cap <;> simp [hk]
            · have h2 : ¬(x₀ = x ∧ y₀ = y ∧ fwdHop d l n f x < K_cap ∧ fwdHop d l n f y < K_cap) :=
                fun ⟨hx, hy, _⟩ => h ⟨hx, hy⟩
              simp [h, h2]
          simp_rw [h1]
          have hsum_xy : ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l,
                (if x₀ = x ∧ y₀ = y then (if fwdHop d l n f x₀ < K_cap ∧ fwdHop d l n f y₀ < K_cap then (0 : ℝ) else 1) else 0) =
              if fwdHop d l n f x₀ < K_cap ∧ fwdHop d l n f y₀ < K_cap then 0 else 1 := by
            have hrow : ∀ x : TorusModel.X d l,
                (∑ y : TorusModel.X d l, if x₀ = x ∧ y₀ = y then
                  (if fwdHop d l n f x₀ < K_cap ∧ fwdHop d l n f y₀ < K_cap then (0 : ℝ) else 1) else 0) =
                if x₀ = x then (if fwdHop d l n f x₀ < K_cap ∧ fwdHop d l n f y₀ < K_cap then 0 else 1) else 0 := fun x => by
              by_cases hx : x₀ = x <;> simp [hx]
            simp_rw [hrow]; simp
          rw [hsum_xy]
          by_cases h1 : K_cap ≤ fwdHop d l n f x₀ <;> by_cases h2 : K_cap ≤ fwdHop d l n f y₀ <;>
            simp [h1, h2, Nat.not_lt.mpr, Nat.lt_of_not_le]
        refine hswap.trans ?_
        -- Now express the RHS as a sum over `x : X d l` using `fwdHop_eq_card`:
        have hpart : ∑ j : Fin n,
              ((if K_cap ≤ fwdHop d l n f ((runL d l n f j.val)⁻¹ (f j).1) then (1 : ℝ) else 0) +
               (if K_cap ≤ fwdHop d l n f ((runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1)) then (1 : ℝ) else 0)) ≤
            ∑ x : TorusModel.X d l, if K_cap ≤ fwdHop d l n f x then (2 * fwdHop d l n f x : ℝ) else 0 := by
          have hrew : ∀ j : Fin n,
              ((if K_cap ≤ fwdHop d l n f ((runL d l n f j.val)⁻¹ (f j).1) then (1 : ℝ) else 0) +
               (if K_cap ≤ fwdHop d l n f ((runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1)) then (1 : ℝ) else 0)) =
              ∑ x : TorusModel.X d l,
                if K_cap ≤ fwdHop d l n f x then
                  (if (f j).1 = runL d l n f j.val x then (1 : ℝ) else 0) +
                  (if TorusModel.step d l (f j) (f j).1 = runL d l n f j.val x then (1 : ℝ) else 0)
                else 0 := fun j => by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]
            have h1 : ∀ z : TorusModel.X d l,
                (∑ x ∈ Finset.univ.filter (fun x => K_cap ≤ fwdHop d l n f x),
                  if z = runL d l n f j.val x then (1 : ℝ) else 0) =
                if K_cap ≤ fwdHop d l n f ((runL d l n f j.val)⁻¹ z) then 1 else 0 := fun z => by
              have heq : ∀ x, (z = runL d l n f j.val x) ↔ x = (runL d l n f j.val)⁻¹ z := fun x => by
                constructor
                · intro h; rw [h]; simp
                · intro h; rw [h]; simp
              simp_rw [heq, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
            rw [h1 (f j).1, h1 (TorusModel.step d l (f j) (f j).1)]
          simp_rw [hrew]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hk : K_cap ≤ fwdHop d l n f x
          · simp only [hk, ↓reduceIte, Finset.sum_add_distrib]
            have ha : (∑ j : Fin n, if (f j).1 = runL d l n f j.val x then (1 : ℝ) else 0) ≤ (fwdHop d l n f x : ℝ) := by
              rw [Finset.sum_boole, fwdHop_eq_card]
              exact_mod_cast Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hj).2⟩)
            have hb : (∑ j : Fin n, if TorusModel.step d l (f j) (f j).1 = runL d l n f j.val x then (1 : ℝ) else 0) ≤
                (fwdHop d l n f x : ℝ) := by
              rw [Finset.sum_boole, fwdHop_eq_card]
              exact_mod_cast Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hj).2⟩)
            linarith
          · simp [hk]
        exact hpart

/-- Elementary bound `m^4 ≤ 256 * 2^m` for all `m : ℕ`. -/
private lemma pow4_le_256_mul_two_pow (m : ℕ) : m ^ 4 ≤ 256 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases hm : m ≤ 7
    · interval_cases m <;> norm_num
    · have h1 : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
        have h8 : 8 ≤ m := by omega
        have hstep : 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 ≤ m ^ 4 := by
          have : 8 * m ^ 3 ≤ m ^ 4 := by
            rw [show m ^ 4 = m * m ^ 3 by ring]; exact Nat.mul_le_mul_right _ h8
          have : 6 * m ^ 2 ≤ m ^ 3 := by
            rw [show m ^ 3 = m * m ^ 2 by ring]; exact Nat.mul_le_mul_right _ (by omega)
          have : 4 * m + 1 ≤ m ^ 3 := by
            have : m ^ 2 ≥ 64 := by nlinarith
            nlinarith
          omega
        have hexp : (m + 1) ^ 4 = m ^ 4 + (4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1) := by ring
        omega
      calc (m + 1) ^ 4 ≤ 2 * m ^ 4 := h1
        _ ≤ 2 * (256 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
        _ = 256 * 2 ^ (m + 1) := by rw [pow_succ']; ring

/-- `L²` bound on `hopTailMass` under `seqAvg d l a`: `≤ 64 * exp(2 d a) / 2^(K_cap / 2)`, independent of `l`! -/
lemma seqAvg_hopTailMass_sq_le {d l : ℕ} (hd : 1 ≤ d) {β a : ℝ} (hβ : 1 ≤ β) (ha : 0 ≤ a) (K_cap : ℕ) :
    PoissonInsertion.seqAvg d l a (fun n f => (hopTailMass d l β K_cap n f) ^ 2) ≤
      64 * Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ (K_cap / 2) := by
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
    simp [TorusModel.X, TorusModel.V, ZMod.card]
  have hβd : (1 : ℝ) ≤ β * (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  -- Pointwise bound using Cauchy-Schwarz on `x : X d l` and `m^2 * 2^(K/2) ≤ 16 * 2^m` for `m ≥ K`:
  have hpt : ∀ (n : ℕ) (f : Fin n → TorusModel.E d l),
      (hopTailMass d l β K_cap n f) ^ 2 ≤
        (64 / ((2 : ℝ) ^ (K_cap / 2) * (TorusModel.V d l : ℝ))) *
          ∑ x : TorusModel.X d l, ((2 : ℝ) ^ fwdHop d l n f x) := fun n f => by
    unfold hopTailMass
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (TorusModel.X d l)))
      (f := fun x => if K_cap ≤ fwdHop d l n f x then (2 * fwdHop d l n f x : ℝ) else 0)
    rw [Finset.card_univ, hcardV] at hcs
    have hterm : ∀ x : TorusModel.X d l,
        (if K_cap ≤ fwdHop d l n f x then (2 * fwdHop d l n f x : ℝ) else 0) ^ 2 ≤
          (64 / (2 : ℝ) ^ (K_cap / 2)) * (2 : ℝ) ^ fwdHop d l n f x := fun x => by
      by_cases hk : K_cap ≤ fwdHop d l n f x
      · simp only [hk, ↓reduceIte]
        set m := fwdHop d l n f x
        have h4 : (m : ℝ) ^ 4 ≤ 256 * (2 : ℝ) ^ m := by exact_mod_cast pow4_le_256_mul_two_pow m
        have h2k : (2 : ℝ) ^ (K_cap / 2) * (2 : ℝ) ^ (K_cap / 2) ≤ (2 : ℝ) ^ m := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hsq : ((m : ℝ) ^ 2 * (2 : ℝ) ^ (K_cap / 2)) ^ 2 ≤ (16 * (2 : ℝ) ^ m) ^ 2 := by
          have h1 : ((m : ℝ) ^ 2 * (2 : ℝ) ^ (K_cap / 2)) ^ 2 = (m : ℝ) ^ 4 * ((2 : ℝ) ^ (K_cap / 2) * (2 : ℝ) ^ (K_cap / 2)) := by ring
          rw [h1]
          calc (m : ℝ) ^ 4 * ((2 : ℝ) ^ (K_cap / 2) * (2 : ℝ) ^ (K_cap / 2))
              ≤ (256 * (2 : ℝ) ^ m) * (2 : ℝ) ^ m := mul_le_mul h4 h2k (by positivity) (by positivity)
            _ = (16 * (2 : ℝ) ^ m) ^ 2 := by ring
        have hlin : (m : ℝ) ^ 2 * (2 : ℝ) ^ (K_cap / 2) ≤ 16 * (2 : ℝ) ^ m :=
          le_of_sq_le_sq hsq (by positivity)
        rw [show (2 * (m : ℝ)) ^ 2 = 4 * (m : ℝ) ^ 2 by ring, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      · simp only [hk, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0)]; positivity
    have hsum_le : (∑ x : TorusModel.X d l, if K_cap ≤ fwdHop d l n f x then (2 * fwdHop d l n f x : ℝ) else 0) ^ 2 ≤
        (TorusModel.V d l : ℝ) * (64 / (2 : ℝ) ^ (K_cap / 2)) * ∑ x : TorusModel.X d l, (2 : ℝ) ^ fwdHop d l n f x := by
      calc _ ≤ (TorusModel.V d l : ℝ) * ∑ x : TorusModel.X d l, (if K_cap ≤ fwdHop d l n f x then (2 * fwdHop d l n f x : ℝ) else 0) ^ 2 := hcs
        _ ≤ (TorusModel.V d l : ℝ) * ∑ x : TorusModel.X d l, ((64 / (2 : ℝ) ^ (K_cap / 2)) * (2 : ℝ) ^ fwdHop d l n f x) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hterm x) hV_pos.le
        _ = (TorusModel.V d l : ℝ) * (64 / (2 : ℝ) ^ (K_cap / 2)) * ∑ x : TorusModel.X d l, (2 : ℝ) ^ fwdHop d l n f x := by
            rw [← Finset.mul_sum]; ring
    rw [mul_pow]
    have hden : (1 / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2 ≤ 1 / (TorusModel.V d l : ℝ) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hV_pos), one_mul, one_mul, mul_pow]
      have hβd2 : (1 : ℝ) ≤ (β * (d : ℝ)) ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hV_pos, hβd2]
    calc _ ≤ (1 / (TorusModel.V d l : ℝ) ^ 2) *
            ((TorusModel.V d l : ℝ) * (64 / (2 : ℝ) ^ (K_cap / 2)) * ∑ x : TorusModel.X d l, (2 : ℝ) ^ fwdHop d l n f x) :=
          mul_le_mul hden hsum_le (sq_nonneg _) (by positivity)
      _ = (64 / ((2 : ℝ) ^ (K_cap / 2) * (TorusModel.V d l : ℝ))) * ∑ x : TorusModel.X d l, (2 : ℝ) ^ fwdHop d l n f x := by
          field_simp [hV_pos.ne']
  -- Exponential bound on both sides for `seqAvg_mono_of_pow`:
  have hhop_le : ∀ (n : ℕ) (f : Fin n → TorusModel.E d l) (x : TorusModel.X d l), fwdHop d l n f x ≤ n := fun n f x => by
    rw [fwdHop_eq_card]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hLHS_bd : ∀ n f, |(hopTailMass d l β K_cap n f) ^ 2| ≤ (64 / (2 : ℝ) ^ (K_cap / 2)) * (2 : ℝ) ^ n := fun n f => by
    rw [abs_of_nonneg (sq_nonneg _)]
    refine (hpt n f).trans ?_
    calc _ ≤ (64 / ((2 : ℝ) ^ (K_cap / 2) * (TorusModel.V d l : ℝ))) * ((TorusModel.V d l : ℝ) * (2 : ℝ) ^ n) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ x : TorusModel.X d l, (2 : ℝ) ^ fwdHop d l n f x
              ≤ ∑ _x : TorusModel.X d l, (2 : ℝ) ^ n :=
                Finset.sum_le_sum fun x _ => pow_le_pow_right₀ (by norm_num) (hhop_le n f x)
            _ = (TorusModel.V d l : ℝ) * (2 : ℝ) ^ n := by rw [Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]
      _ = (64 / (2 : ℝ) ^ (K_cap / 2)) * (2 : ℝ) ^ n := by field_simp [hV_pos.ne']
  have hRHS_bd : ∀ n f,
      |(64 / ((2 : ℝ) ^ (K_cap / 2) * (TorusModel.V d l : ℝ))) * ∑ x : TorusModel.X d l, (2 : ℝ) ^ fwdHop d l n f x| ≤
        (64 / (2 : ℝ) ^ (K_cap / 2)) * (2 : ℝ) ^ n := fun n f => by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))]
    calc _ ≤ (64 / ((2 : ℝ) ^ (K_cap / 2) * (TorusModel.V d l : ℝ))) * ((TorusModel.V d l : ℝ) * (2 : ℝ) ^ n) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ x : TorusModel.X d l, (2 : ℝ) ^ fwdHop d l n f x
              ≤ ∑ _x : TorusModel.X d l, (2 : ℝ) ^ n :=
                Finset.sum_le_sum fun x _ => pow_le_pow_right₀ (by norm_num) (hhop_le n f x)
            _ = (TorusModel.V d l : ℝ) * (2 : ℝ) ^ n := by rw [Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]
      _ = (64 / (2 : ℝ) ^ (K_cap / 2)) * (2 : ℝ) ^ n := by field_simp [hV_pos.ne']
  refine (seqAvg_mono_of_pow d l ha (by positivity) (by norm_num) hLHS_bd hRHS_bd hpt).trans ?_
  rw [PoissonInsertion.seqAvg_mul_const]
  -- Pull finite sum over `x : X d l` outside `seqAvg` and bound each `seqAvg (2 ^ fwdHop)` by `exp (2 d a)`!
  have hsum_x : PoissonInsertion.seqAvg d l a (fun n f => ∑ x : TorusModel.X d l, (2 : ℝ) ^ fwdHop d l n f x) =
      ∑ x : TorusModel.X d l, PoissonInsertion.seqAvg d l a (fun n f => (2 : ℝ) ^ fwdHop d l n f x) := by
    unfold PoissonInsertion.seqAvg
    rw [← Finset.mul_sum]
    congr 1
    have hts : ∀ x : TorusModel.X d l,
        Summable (fun n : ℕ => a ^ n / (n.factorial : ℝ) * ∑ e : Fin n → TorusModel.E d l, (2 : ℝ) ^ fwdHop d l n e x) :=
      fun x => summable_seqAvg_of_pow_bound d l a (fun n f => (2 : ℝ) ^ fwdHop d l n f x) zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
        (fun n f => by rw [abs_of_nonneg (by positivity), one_mul]; exact pow_le_pow_right₀ (by norm_num) (hhop_le n f x))
    rw [← Summable.tsum_finsetSum fun x _ => hts x]
    apply tsum_congr; intro n; rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hsum_x]
  have hsingle : ∀ x : TorusModel.X d l,
      PoissonInsertion.seqAvg d l a (fun n f => (2 : ℝ) ^ fwdHop d l n f x) ≤ Real.exp (2 * (d : ℝ) * a) := by
    intro x
    have hrev_eq : ∀ n (f : Fin n → TorusModel.E d l),
        fwdHop d l n f x = BallDecouplingQ31.hopCount ((List.finRange n).map (fun i => f i.rev)) x := fun n f => by
      unfold fwdHop; congr 1
      rw [← List.map_reverse]
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        have hk : k < n := by simpa using hk2
        simp only [List.getElem_map, List.getElem_reverse, List.getElem_finRange, List.length_finRange]
        congr 1; ext; simp [Fin.rev]; omega
    simp_rw [hrev_eq]
    rw [seqAvg_rev d l a (fun n f => (2 : ℝ) ^ BallDecouplingQ31.hopCount ((List.finRange n).map f) x)]
    unfold PoissonInsertion.seqAvg
    have hle_n : ∀ n : ℕ,
        a ^ n / (n.factorial : ℝ) * ∑ e : Fin n → TorusModel.E d l, (2 : ℝ) ^ BallDecouplingQ31.hopCount ((List.finRange n).map e) x ≤
        ((d * TorusModel.V d l + 2 * d : ℕ) : ℝ) ^ n * a ^ n / (n.factorial : ℝ) := fun n => by
      have hbd := BallDecouplingQ31.sum_two_pow_hopCount_le d l n x
      have hbdR : (∑ e : Fin n → TorusModel.E d l, (2 : ℝ) ^ BallDecouplingQ31.hopCount ((List.finRange n).map e) x) ≤
          ((d * TorusModel.V d l + 2 * d : ℕ) : ℝ) ^ n := by exact_mod_cast hbd
      calc _ ≤ a ^ n / (n.factorial : ℝ) * ((d * TorusModel.V d l + 2 * d : ℕ) : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hbdR (by positivity)
        _ = _ := by ring
    have hts1 := summable_seqAvg_of_pow_bound d l a
      (fun n f => (2 : ℝ) ^ BallDecouplingQ31.hopCount ((List.finRange n).map f) x) zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
      (fun n f => by
        rw [abs_of_nonneg (by positivity), one_mul]
        have hle : BallDecouplingQ31.hopCount ((List.finRange n).map f) x ≤ n := by
          have := hrev_eq n (fun i => f i.rev)
          simp only [Fin.rev_rev] at this
          rw [← this]; exact hhop_le n _ x
        exact pow_le_pow_right₀ (by norm_num) hle)
    have hts2 : Summable (fun n : ℕ => (((d * TorusModel.V d l + 2 * d : ℕ) : ℝ) * a) ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial _
    have htsum := hts1.tsum_le_tsum (fun n => by rw [mul_pow]; exact hle_n n) hts2
    have hexp_eq : Real.exp (((d * TorusModel.V d l + 2 * d : ℕ) : ℝ) * a) =
        ∑' n : ℕ, (((d * TorusModel.V d l + 2 * d : ℕ) : ℝ) * a) ^ n / (n.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [← hexp_eq] at htsum
    calc Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * a) * _
        ≤ Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * a) * Real.exp (((d * TorusModel.V d l + 2 * d : ℕ) : ℝ) * a) :=
          mul_le_mul_of_nonneg_left htsum (Real.exp_pos _).le
      _ = Real.exp (2 * (d : ℝ) * a) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
  calc (64 / ((2 : ℝ) ^ (K_cap / 2) * (TorusModel.V d l : ℝ))) *
        ∑ x : TorusModel.X d l, PoissonInsertion.seqAvg d l a (fun n f => (2 : ℝ) ^ fwdHop d l n f x)
      ≤ (64 / ((2 : ℝ) ^ (K_cap / 2) * (TorusModel.V d l : ℝ))) *
          ∑ _x : TorusModel.X d l, Real.exp (2 * (d : ℝ) * a) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hsingle x) (by positivity)
    _ = 64 * Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ (K_cap / 2) := by
        rw [Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]; field_simp [hV_pos.ne']

/-- Second moment of Poisson bell count normalized by `β * d * V`. -/
lemma seqAvg_bell_count_sq_le {d l : ℕ} (hd : 1 ≤ d) {β u : ℝ} (hβ : 1 ≤ β) (hu : 0 ≤ u) :
    PoissonInsertion.seqAvg d l u (fun n _ => ((n : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2) ≤
      (u / β) ^ 2 + u / (β ^ 2 * (d : ℝ) * (TorusModel.V d l : ℝ)) := by
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcardE : Fintype.card (TorusModel.E d l) = d * TorusModel.V d l := by
    simp [TorusModel.E, TorusModel.X, TorusModel.V, ZMod.card, mul_comm]
  set lam0 : ℝ := (d : ℝ) * (TorusModel.V d l : ℝ) * u
  have hlam0_nn : 0 ≤ lam0 := by positivity
  -- Exact identity `∑' n, lam0^n / n! * n^2 = (lam0^2 + lam0) * exp lam0`:
  have hsum_sq : (∑' n : ℕ, lam0 ^ n / (n.factorial : ℝ) * (n : ℝ) ^ 2) = (lam0 ^ 2 + lam0) * Real.exp lam0 := by
    have h1 : Summable (fun n : ℕ => lam0 ^ n / (n.factorial : ℝ) * (n : ℝ) ^ 2) := by
      refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (2 * lam0)).mul_left 4) fun n => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hn2 : (n : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
        induction n with
        | zero => norm_num
        | succ m ihm =>
          by_cases hm : m ≤ 3
          · interval_cases m <;> norm_num
          · push_cast
            have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
            have h2m : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := pow_succ' 2 m
            rw [h2m]; nlinarith only [ihm, hm4]
      calc lam0 ^ n / (n.factorial : ℝ) * (n : ℝ) ^ 2
          ≤ lam0 ^ n / (n.factorial : ℝ) * (4 * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hn2 (by positivity)
        _ = 4 * ((2 * lam0) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
    have hsplit : (∑' n : ℕ, lam0 ^ n / (n.factorial : ℝ) * (n : ℝ) ^ 2) =
        ∑' n : ℕ, lam0 ^ (n + 1) / ((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [h1.tsum_eq_zero_add]; simp
    rw [hsplit]
    have hrew1 : ∀ n : ℕ, lam0 ^ (n + 1) / ((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 =
        lam0 * (lam0 ^ n / (n.factorial : ℝ) * (n : ℝ)) + lam0 * (lam0 ^ n / (n.factorial : ℝ)) := fun n => by
      rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn1, hnf]
    simp_rw [hrew1]
    have hs1 : Summable (fun n : ℕ => lam0 * (lam0 ^ n / (n.factorial : ℝ) * (n : ℝ))) := by
      refine (Summable.of_norm_bounded ((Real.summable_pow_div_factorial (2 * lam0)).mul_left 4) fun n => ?_).mul_left lam0
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hn1 : (n : ℝ) ≤ 4 * (2 : ℝ) ^ n := by
        have : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
      calc lam0 ^ n / (n.factorial : ℝ) * (n : ℝ)
          ≤ lam0 ^ n / (n.factorial : ℝ) * (4 * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hn1 (by positivity)
        _ = 4 * ((2 * lam0) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
    have hs2 : Summable (fun n : ℕ => lam0 * (lam0 ^ n / (n.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial lam0).mul_left lam0
    rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left]
    have hexp_l : (∑' n : ℕ, lam0 ^ n / (n.factorial : ℝ)) = Real.exp lam0 := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hlin : (∑' n : ℕ, lam0 ^ n / (n.factorial : ℝ) * (n : ℝ)) = lam0 * Real.exp lam0 := by
      have hs0 : Summable (fun n : ℕ => lam0 ^ n / (n.factorial : ℝ) * (n : ℝ)) := by
        refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (2 * lam0)).mul_left 4) fun n => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hn1 : (n : ℝ) ≤ 4 * (2 : ℝ) ^ n := by
          have : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
        calc lam0 ^ n / (n.factorial : ℝ) * (n : ℝ)
            ≤ lam0 ^ n / (n.factorial : ℝ) * (4 * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hn1 (by positivity)
          _ = 4 * ((2 * lam0) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
      rw [hs0.tsum_eq_zero_add]; simp only [Nat.cast_zero, mul_zero, zero_add]
      have hr : ∀ n : ℕ, lam0 ^ (n + 1) / ((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ) = lam0 * (lam0 ^ n / (n.factorial : ℝ)) := fun n => by
        rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hn1, hnf]
      simp_rw [hr, tsum_mul_left, hexp_l]
    rw [hlin, hexp_l]; ring
  unfold PoissonInsertion.seqAvg
  have hrew : ∀ n : ℕ, u ^ n / (n.factorial : ℝ) *
        ∑ _e : Fin n → TorusModel.E d l, ((n : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2 =
      (1 / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) ^ 2) * (lam0 ^ n / (n.factorial : ℝ) * (n : ℝ) ^ 2) := fun n => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcardE, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_mul]
    dsimp only [lam0]; rw [mul_pow, mul_pow, div_pow]; ring
  simp_rw [hrew, tsum_mul_left, hsum_sq]
  have hexp : Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * u) * Real.exp lam0 = 1 := by
    rw [← Real.exp_add]; dsimp only [lam0]; rw [show -(d : ℝ) * (TorusModel.V d l : ℝ) * u + (d : ℝ) * (TorusModel.V d l : ℝ) * u = 0 by ring, Real.exp_zero]
  have heq : Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * u) *
      (1 / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) ^ 2 * ((lam0 ^ 2 + lam0) * Real.exp lam0)) =
      (u / β) ^ 2 + u / (β ^ 2 * (d : ℝ) * (TorusModel.V d l : ℝ)) := by
    calc _ = (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * u) * Real.exp lam0) *
            ((lam0 ^ 2 + lam0) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) ^ 2) := by ring
      _ = (lam0 ^ 2 + lam0) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) ^ 2 := by rw [hexp, one_mul]
      _ = (u / β) ^ 2 + u / (β ^ 2 * (d : ℝ) * (TorusModel.V d l : ℝ)) := by
          dsimp only [lam0]; field_simp [hV_pos.ne', hd_pos.ne', (show β ≠ 0 by linarith)]
  exact heq.le

end BridgeMatrixTruncation

section ExtraSeqAvgHelpers

lemma seqAvg_fin_sum_of_pow {ι : Type*} (d l : ℕ) (t : ℝ) (s : Finset ι)
    (F : ι → ∀ n : ℕ, (Fin n → TorusModel.E d l) → ℝ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hF : ∀ i ∈ s, ∀ n f, |F i n f| ≤ B * C ^ n) :
    PoissonInsertion.seqAvg d l t (fun n f => ∑ i ∈ s, F i n f) =
      ∑ i ∈ s, PoissonInsertion.seqAvg d l t (F i) := by
  unfold PoissonInsertion.seqAvg
  rw [← Finset.mul_sum]; congr 1
  have hts : ∀ i ∈ s, Summable (fun n : ℕ => t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → TorusModel.E d l, F i n e) :=
    fun i hi => summable_seqAvg_of_pow_bound d l t (F i) hB hC (hF i hi)
  rw [← Summable.tsum_finsetSum hts]; apply tsum_congr; intro n; rw [← Finset.mul_sum, Finset.sum_comm]

lemma seqAvg_recomb_append (d l : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (φ : ∀ n : ℕ, (Fin n → TorusModel.E d l) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ n f, |φ n f| ≤ B * (2 : ℝ) ^ n) :
    PoissonInsertion.seqAvg d l a (fun n₁ f₁ =>
      PoissonInsertion.seqAvg d l b (fun n₂ f₂ => φ (n₂ + n₁) (Fin.append f₂ f₁))) =
      PoissonInsertion.seqAvg d l (b + a) φ := by
  rw [seqAvg_time_split d l hb ha φ hB (by norm_num) hφ]
  unfold PoissonInsertion.seqAvg
  have hcardE : Fintype.card (TorusModel.E d l) = d * TorusModel.V d l := by
    simp [TorusModel.E, TorusModel.X, TorusModel.V, ZMod.card, mul_comm]
  let g (n₁ n₂ : ℕ) : ℝ :=
    (a ^ n₁ / (n₁.factorial : ℝ)) * (b ^ n₂ / (n₂.factorial : ℝ)) *
      ∑ f₁ : Fin n₁ → TorusModel.E d l, ∑ f₂ : Fin n₂ → TorusModel.E d l, φ (n₂ + n₁) (Fin.append f₂ f₁)
  have hsum_g : Summable (Function.uncurry g) := by
    have h1 := (Real.summable_pow_div_factorial (a * 2 * ((d * TorusModel.V d l : ℕ) : ℝ))).mul_left B
    have h2 := Real.summable_pow_div_factorial (b * 2 * ((d * TorusModel.V d l : ℕ) : ℝ))
    refine Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)) ?_
    rintro ⟨n₁, n₂⟩; dsimp only [Function.uncurry, g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hs : |∑ f₁ : Fin n₁ → TorusModel.E d l, ∑ f₂ : Fin n₂ → TorusModel.E d l, φ (n₂ + n₁) (Fin.append f₂ f₁)| ≤
        ((d * TorusModel.V d l : ℕ) : ℝ) ^ n₁ * ((d * TorusModel.V d l : ℕ) : ℝ) ^ n₂ * (B * (2 : ℝ) ^ n₁ * (2 : ℝ) ^ n₂) := by
      calc _ ≤ ∑ f₁ : Fin n₁ → TorusModel.E d l, ∑ f₂ : Fin n₂ → TorusModel.E d l, |φ (n₂ + n₁) (Fin.append f₂ f₁)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _f₁ : Fin n₁ → TorusModel.E d l, ∑ _f₂ : Fin n₂ → TorusModel.E d l, (B * (2 : ℝ) ^ (n₂ + n₁)) :=
            Finset.sum_le_sum fun f₁ _ => Finset.sum_le_sum fun f₂ _ => hφ (n₂ + n₁) (Fin.append f₂ f₁)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcardE, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, pow_add]; ring
    calc _ ≤ (a ^ n₁ / (n₁.factorial : ℝ)) * (b ^ n₂ / (n₂.factorial : ℝ)) *
            (((d * TorusModel.V d l : ℕ) : ℝ) ^ n₁ * ((d * TorusModel.V d l : ℕ) : ℝ) ^ n₂ * (B * (2 : ℝ) ^ n₁ * (2 : ℝ) ^ n₂)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
  set ea := Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * a)
  set eb := Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * b)
  have hL : ea * ∑' n₁ : ℕ, a ^ n₁ / (n₁.factorial : ℝ) *
        ∑ f₁ : Fin n₁ → TorusModel.E d l, eb *
          ∑' n₂ : ℕ, b ^ n₂ / (n₂.factorial : ℝ) * ∑ f₂ : Fin n₂ → TorusModel.E d l, φ (n₂ + n₁) (Fin.append f₂ f₁) =
      ea * eb * ∑' n₁ : ℕ, ∑' n₂ : ℕ, g n₁ n₂ := by
    have hin : ∀ n₁ : ℕ, a ^ n₁ / (n₁.factorial : ℝ) *
          ∑ f₁ : Fin n₁ → TorusModel.E d l, eb *
            ∑' n₂ : ℕ, b ^ n₂ / (n₂.factorial : ℝ) * ∑ f₂ : Fin n₂ → TorusModel.E d l, φ (n₂ + n₁) (Fin.append f₂ f₁) =
        eb * ∑' n₂ : ℕ, g n₁ n₂ := fun n₁ => by
      have hs : ∀ f₁ : Fin n₁ → TorusModel.E d l,
          Summable (fun n₂ : ℕ => b ^ n₂ / (n₂.factorial : ℝ) * ∑ f₂ : Fin n₂ → TorusModel.E d l, φ (n₂ + n₁) (Fin.append f₂ f₁)) :=
        fun f₁ => summable_seqAvg_of_pow_bound d l b (fun n₂ f₂ => φ (n₂ + n₁) (Fin.append f₂ f₁))
          (by positivity : 0 ≤ B * (2 : ℝ) ^ n₁) (by norm_num : (0 : ℝ) ≤ 2)
          (fun n₂ f₂ => by have := hφ (n₂ + n₁) (Fin.append f₂ f₁); rw [pow_add] at this; linarith)
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun f₁ _ => hs f₁, ← mul_assoc, mul_comm _ eb, mul_assoc, ← tsum_mul_left]
      congr 1; apply tsum_congr; intro n₂; dsimp only [g]; rw [← Finset.mul_sum]; ring
    simp_rw [hin, tsum_mul_left]; ring
  have hR : eb * ∑' n₂ : ℕ, b ^ n₂ / (n₂.factorial : ℝ) *
        ∑ f₂ : Fin n₂ → TorusModel.E d l, ea *
          ∑' n₁ : ℕ, a ^ n₁ / (n₁.factorial : ℝ) * ∑ f₁ : Fin n₁ → TorusModel.E d l, φ (n₂ + n₁) (Fin.append f₂ f₁) =
      ea * eb * ∑' n₂ : ℕ, ∑' n₁ : ℕ, g n₁ n₂ := by
    have hin : ∀ n₂ : ℕ, b ^ n₂ / (n₂.factorial : ℝ) *
          ∑ f₂ : Fin n₂ → TorusModel.E d l, ea *
            ∑' n₁ : ℕ, a ^ n₁ / (n₁.factorial : ℝ) * ∑ f₁ : Fin n₁ → TorusModel.E d l, φ (n₂ + n₁) (Fin.append f₂ f₁) =
        ea * ∑' n₁ : ℕ, g n₁ n₂ := fun n₂ => by
      have hs : ∀ f₂ : Fin n₂ → TorusModel.E d l,
          Summable (fun n₁ : ℕ => a ^ n₁ / (n₁.factorial : ℝ) * ∑ f₁ : Fin n₁ → TorusModel.E d l, φ (n₂ + n₁) (Fin.append f₂ f₁)) :=
        fun f₂ => summable_seqAvg_of_pow_bound d l a (fun n₁ f₁ => φ (n₂ + n₁) (Fin.append f₂ f₁))
          (by positivity : 0 ≤ B * (2 : ℝ) ^ n₂) (by norm_num : (0 : ℝ) ≤ 2)
          (fun n₁ f₁ => by have := hφ (n₂ + n₁) (Fin.append f₂ f₁); rw [pow_add] at this; linarith)
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun f₂ _ => hs f₂, ← mul_assoc, mul_comm _ ea, mul_assoc, ← tsum_mul_left]
      congr 1; apply tsum_congr; intro n₁; dsimp only [g]; rw [← Finset.mul_sum, Finset.sum_comm]; ring
    simp_rw [hin, tsum_mul_left]; ring
  rw [hL, hR, Summable.tsum_comm hsum_g]

lemma hopTailMass_sq_poly {d l : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 1 ≤ β) (K_cap n : ℕ)
    (f : Fin n → TorusModel.E d l) :
    |(hopTailMass d l β K_cap n f) ^ 2| ≤ 64 * (2 : ℝ) ^ n := by
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
    simp [TorusModel.X, TorusModel.V, ZMod.card]
  rw [abs_of_nonneg (sq_nonneg _)]
  have hcard : ∀ x, fwdHop d l n f x ≤ n := fun x => by
    rw [fwdHop_eq_card]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have h1 : hopTailMass d l β K_cap n f ≤ 2 * (n : ℝ) := by
    unfold hopTailMass
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hβd : (1 : ℝ) ≤ β * (d : ℝ) := by nlinarith
    calc (1 / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) * _
        ≤ (1 / (1 * (TorusModel.V d l : ℝ))) * ∑ _x : TorusModel.X d l, (2 * (n : ℝ)) := by
          refine mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_right hβd hV_pos.le))
            (Finset.sum_le_sum fun x _ => by split_ifs <;> [exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard x) (by norm_num); positivity])
            (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
      _ = 2 * (n : ℝ) := by rw [Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul, one_mul]; field_simp [hV_pos.ne']
  have h2 := pow_le_pow_left₀ (by unfold hopTailMass; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)) h1 2
  have hn2 : (n : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
    clear h2 h1 hcard f; induction n with
    | zero => norm_num
    | succ m ih =>
      by_cases hm : m ≤ 3
      · interval_cases m <;> norm_num
      · push_cast
        have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
        have h2m : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := pow_succ' 2 m
        rw [h2m]; nlinarith only [ih, hm4]
  nlinarith

end ExtraSeqAvgHelpers

end

end Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgSplit
