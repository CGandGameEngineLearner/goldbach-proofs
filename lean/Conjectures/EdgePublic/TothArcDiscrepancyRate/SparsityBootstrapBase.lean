import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash
import Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowBounds
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowPairing
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrapProp
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrapNash

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrapBase

open Finset Matrix
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
  (ZPt linfDist boxZ linfDist_self linfDist_comm linfDist_triangle mem_boxZ_iff card_boxZ)
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
  (eVecT torusDist torusDist_self torusDist_comm torusDist_triangle)
open Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
open Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowPairing

/-! ## Section 4: Master Return-Probability Inequality Eq (17) -/

/-- Default radius `A_boot d β` for §5 and §9.1. -/
noncomputable def A_boot (d : ℕ) (β : ℝ) : ℕ :=
  Nat.ceil (16 * Real.exp 1 * (d : ℝ) * β) + A0 d

lemma A0_le_A_boot (d : ℕ) (β : ℝ) : A0 d ≤ A_boot d β := Nat.le_add_left _ _

lemma sixteen_e_d_beta_le_A_boot (d : ℕ) (β : ℝ) :
    16 * Real.exp 1 * (d : ℝ) * β ≤ (A_boot d β : ℝ) := by
  unfold A_boot; push_cast
  linarith [Nat.le_ceil (16 * Real.exp 1 * (d : ℝ) * β), Nat.cast_nonneg (α := ℝ) (A0 d)]

/-- Minimum slice count `N17 d l A β` for eq (17) (independent of `q`, `T`, `p`, `J_star`!). -/
noncomputable def N17 (d l A : ℕ) (β : ℝ) : ℕ :=
  max (N_nash d l β) (max (2 * A) (Nat.ceil (500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (2 : ℝ) ^ A) + 100))

/-- Localized forward mass from anchor `i` at slice `u` (zeroed when invalid or not time-good). -/
noncomputable def locMassFwd (d l N A : ℕ) (T : Finset (X d l)) (p : ℝ)
    (i : X d l) (u : Fin N) (ex : Exposure d l N) (z : X d l) : ℝ :=
  if isValidExposure d l N T ex ∧ isTimeGood d l N A i ex then
    applyLocSteps ex p A i (stepRange d l N 0 (u.val * K_edge d l)) (deltaVec i) z
  else 0

/-- Localized backward mass from anchor `i` at slice `u` (zeroed when invalid or not time-good). -/
noncomputable def locMassBwd (d l N A : ℕ) (T : Finset (X d l)) (p : ℝ)
    (i : X d l) (u : Fin N) (ex : Exposure d l N) (z : X d l) : ℝ :=
  if isValidExposure d l N T ex ∧ isTimeGood d l N A i ex then
    applyLocSteps ex p A i (stepRange d l N (u.val * K_edge d l) (M_steps d l N)).reverse (deltaVec i) z
  else 0

lemma locMassFwd_nonneg {d l N A : ℕ} {T : Finset (X d l)} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : X d l) (u : Fin N) (ex : Exposure d l N) (z : X d l) :
    0 ≤ locMassFwd d l N A T p i u ex z := by
  unfold locMassFwd; split_ifs
  · exact applyLocSteps_nonneg ex hp0 hp1 A i _ (fun w => by unfold deltaVec; split_ifs <;> norm_num) z
  · exact le_rfl

lemma locMassBwd_nonneg {d l N A : ℕ} {T : Finset (X d l)} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : X d l) (u : Fin N) (ex : Exposure d l N) (z : X d l) :
    0 ≤ locMassBwd d l N A T p i u ex z := by
  unfold locMassBwd; split_ifs
  · exact applyLocSteps_nonneg ex hp0 hp1 A i _ (fun w => by unfold deltaVec; split_ifs <;> norm_num) z
  · exact le_rfl

lemma locMassFwd_sum_le_one {d l N A : ℕ} {T : Finset (X d l)} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : X d l) (u : Fin N) (ex : Exposure d l N) :
    ∑ z : X d l, locMassFwd d l N A T p i u ex z ≤ 1 := by
  unfold locMassFwd; split_ifs
  · calc ∑ z : X d l, applyLocSteps ex p A i _ (deltaVec i) z
        ≤ ∑ z : X d l, deltaVec i z :=
          applyLocSteps_sum_le ex hp0 hp1 A i _ (fun w => by unfold deltaVec; split_ifs <;> norm_num)
      _ = 1 := by
          rw [Finset.sum_eq_single i]; simp [deltaVec]
          intro z _ hzi; simp [deltaVec, hzi]
          intro h; exact absurd (mem_univ i) h
  · simp

lemma locMassBwd_sum_le_one {d l N A : ℕ} {T : Finset (X d l)} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : X d l) (u : Fin N) (ex : Exposure d l N) :
    ∑ z : X d l, locMassBwd d l N A T p i u ex z ≤ 1 := by
  unfold locMassBwd; split_ifs
  · calc ∑ z : X d l, applyLocSteps ex p A i _ (deltaVec i) z
        ≤ ∑ z : X d l, deltaVec i z :=
          applyLocSteps_sum_le ex hp0 hp1 A i _ (fun w => by unfold deltaVec; split_ifs <;> norm_num)
      _ = 1 := by
          rw [Finset.sum_eq_single i]; simp [deltaVec]
          intro z _ hzi; simp [deltaVec, hzi]
          intro h; exact absurd (mem_univ i) h
  · simp

lemma locMassFwd_supp {d l N A : ℕ} {T : Finset (X d l)} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i : X d l} (hiT : i ∈ T) (u : Fin N) (ex : Exposure d l N) (z : X d l)
    (hz : A < torusDist d (l + 3) i z ∨ z ∈ expBlocked ex (u.val * K_edge d l)) :
    locMassFwd d l N A T p i u ex z = 0 := by
  unfold locMassFwd; split_ifs with h
  · rcases hz with hdist | hB
    · exact applyLocSteps_supp_ball ex p A i _ _ hdist
    · exact applyLocSteps_stepRange_holes ex h.1 hp0 hp1 A i (Nat.zero_le _)
        (Nat.mul_le_mul_right _ (le_of_lt u.isLt))
        (fun w => by unfold deltaVec; split_ifs <;> norm_num)
        (fun w hw => by
          rw [expBlocked_zero] at hw
          have hne : w ≠ i := fun heq => disjoint_left.mp h.1.1 (heq ▸ hw) hiT
          simp [deltaVec, hne]) z hB
  · rfl

lemma locMassBwd_supp {d l N A : ℕ} {T : Finset (X d l)} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i : X d l} (hiT : i ∈ T) (u : Fin N) (ex : Exposure d l N) (z : X d l)
    (hz : A < torusDist d (l + 3) i z ∨ z ∈ expBlocked ex (u.val * K_edge d l)) :
    locMassBwd d l N A T p i u ex z = 0 := by
  unfold locMassBwd; split_ifs with h
  · rcases hz with hdist | hB
    · exact applyLocSteps_supp_ball ex p A i _ _ hdist
    · exact applyLocSteps_stepRange_rev_holes ex h.1 hp0 hp1 A i
        (Nat.mul_le_mul_right _ (le_of_lt u.isLt)) le_rfl
        (fun w => by unfold deltaVec; split_ifs <;> norm_num)
        (fun w hw => by
          rw [h.1.2.1] at hw
          have hne : w ≠ i := fun heq => disjoint_left.mp h.1.1 (heq ▸ hw) hiT
          simp [deltaVec, hne]) z hB
  · rfl

/-- Dimension-only constant `C17 d` for the master return-probability inequality eq (17). -/
noncomputable def C17 (d : ℕ) : ℝ :=
  max (305 + C_pt d) (max 100 (4 * (C16 d) ^ 2))

lemma C17_pos {d : ℕ} (hd : 3 ≤ d) : 0 < C17 d := by
  unfold C17
  have h1 := C_pt_ge_one hd
  have : 0 < 305 + C_pt d := by linarith
  exact lt_of_lt_of_le this (le_max_left _ _)

private noncomputable def eq17_η {d l N : ℕ} (T : Finset (X d l)) (ex : Exposure d l N) (x : H0 ex) : ℝ :=
  if x ∈ hardPinsInH0 T ex then 1 else 0

private noncomputable def eq17_g {d l N : ℕ} (T : Finset (X d l)) (p_sw q : ℝ)
    (ex : Exposure d l N) (hval : isValidExposure d l N T ex) : H0 ex → ℝ :=
  let T_H := hardPinsInH0 T ex
  let M := expKernel ex hval p_sw
  let η : H0 ex → ℝ := fun x => if x ∈ T_H then 1 else 0
  let D : Matrix (H0 ex) (H0 ex) ℝ := Matrix.diagonal (fun x => if x ∈ T_H then 0 else 1 - q)
  fun x => ((1 - D * M)⁻¹ *ᵥ η) x - η x

open Classical in
private noncomputable def eq17_Dexp {d l : ℕ} (N : ℕ) (T : Finset (X d l)) (p_sw q : ℝ) : ℝ :=
  ∑ ex : Exposure d l N,
    if hval : isValidExposure d l N T ex then
      expProb d l N p_sw q T ex * dirichletForm ((1 - q) • (expKernel ex hval p_sw)ᵀ) (eq17_g T p_sw q ex hval)
    else 0

private lemma eq17_g_bounds {d l N : ℕ} {T : Finset (X d l)} {p_sw q : ℝ}
    (hp0 : 0 ≤ p_sw) (hp1 : p_sw ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (ex : Exposure d l N) (hval : isValidExposure d l N T ex) (x : H0 ex) :
    0 ≤ eq17_g T p_sw q ex hval x ∧ eq17_g T p_sw q ex hval x ≤ 1 := by
  have hM0 : ∀ r c, 0 ≤ expKernel ex hval p_sw r c :=
    meanSwapProd_nonneg _ _ _ (fun _ => ⟨hp0, hp1⟩)
  have hMrow : ∀ r, ∑ c, expKernel ex hval p_sw r c ≤ 1 :=
    fun r => le_of_eq (meanSwapProd_rowSum _ _ _ r)
  have ha0 : 0 ≤ 1 - q := by linarith
  have ha1 : 1 - q < 1 := by linarith
  have hb := hitting_vec_bounds (hardPinsInH0 T ex) hM0 hMrow ha0 ha1
  dsimp only [eq17_g]
  by_cases hx : x ∈ hardPinsInH0 T ex
  · simp only [hx, ↓reduceIte]; rw [hb.2 x hx, sub_self]; exact ⟨le_rfl, zero_le_one⟩
  · simp only [hx, ↓reduceIte, sub_zero]; exact hb.1 x

private lemma eq17_D_coerc {d l N : ℕ} {T : Finset (X d l)} {p_sw q : ℝ}
    (hp0 : 0 ≤ p_sw) (hp1 : p_sw ≤ 1) (hq1 : q ≤ 1)
    (ex : Exposure d l N) (hval : isValidExposure d l N T ex) :
    q * ∑ x : H0 ex, (eq17_g T p_sw q ex hval x) ^ 2 ≤
      dirichletForm ((1 - q) • (expKernel ex hval p_sw)ᵀ) (eq17_g T p_sw q ex hval) := by
  have hM0 : ∀ r c, 0 ≤ (expKernel ex hval p_sw)ᵀ r c := fun r c =>
    meanSwapProd_nonneg _ _ _ (fun _ => ⟨hp0, hp1⟩) c r
  have hMrow : ∀ r, ∑ c, (expKernel ex hval p_sw)ᵀ r c = 1 := fun r =>
    meanSwapProd_colSum _ _ _ r
  have hMcol : ∀ c, ∑ r, (expKernel ex hval p_sw)ᵀ r c = 1 := fun c =>
    meanSwapProd_rowSum _ _ _ c
  have h := dirichletForm_ge_q_mul_l2 hM0 hMrow hMcol (by linarith : 0 ≤ 1 - q) (eq17_g T p_sw q ex hval)
  simpa [sub_sub_cancel] using h

private lemma eq17_extH0_η {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (z : X d l) :
    extH0 ex (eq17_η T ex) z = ∑ i ∈ T, deltaVec i z := by
  unfold extH0 eq17_η hardPinsInH0
  by_cases hzT : z ∈ T
  · have hzH : z ∈ expHoles ex 0 := by
      rw [mem_expHoles_iff, expBlocked_zero]; exact fun hB => disjoint_left.mp hval.1 hB hzT
    simp only [hzH, ↓reduceDIte, mem_filter, mem_univ, true_and, hzT, ↓reduceIte]
    rw [Finset.sum_eq_single z]
    · simp [deltaVec]
    · intro i _ hiz; simp [deltaVec, Ne.symm hiz]
    · intro h; exact absurd hzT h
  · rw [Finset.sum_eq_zero (fun i hi => by simp [deltaVec, show z ≠ i from fun h => hzT (h ▸ hi)])]
    by_cases hzH : z ∈ expHoles ex 0
    · simp [hzH, hzT]
    · simp [hzH]

private lemma eq17_phys_sum_T {d l N : ℕ} (T : Finset (X d l)) (ex : Exposure d l N) (p_sw : ℝ)
    (L : List (Fin (M_steps d l N))) (f : X d l → X d l → ℝ) (z : X d l) :
    applyPhysSteps ex p_sw L (fun w => ∑ i ∈ T, f i w) z = ∑ i ∈ T, applyPhysSteps ex p_sw L (f i) z := by
  induction L generalizing f with
  | nil => rfl
  | cons m rest ih =>
    have hstep_lin : physStep ex p_sw m (fun w => ∑ i ∈ T, f i w) =
        fun w => ∑ i ∈ T, physStep ex p_sw m (f i) w := by
      funext w; unfold physStep; cases ex.revealed m with
      | some b => cases b <;> rfl
      | none =>
        dsimp only; unfold swapStepOp; split_ifs <;> [skip; skip; rfl] <;>
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [applyPhysSteps, hstep_lin, ih]

open Classical in
private lemma eq17_dirTerm_le {d l N A : ℕ} (hd : 3 ≤ d) (hA0 : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    {β q p : ℝ} (hβ : 1 ≤ β) (hAβ : 16 * Real.exp 1 * (d : ℝ) * β ≤ (A : ℝ))
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hN : N17 d l A β ≤ N) (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d)
    (T : Finset (X d l)) (G : Exposure d l N → Prop)
    (hsparse : ∀ k ≤ N, ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ex ∈ univ.filter (fun ex => G ex ∧ S ⊆ expBlocked ex (k * K_edge d l)),
        expProb d l N (β / (N : ℝ)) q T ex ≤ p ^ S.card) :
    let p_sw := β / (N : ℝ)
    let b_T : ℕ := T.sup (fun i => (T.filter (fun j => torusDist d (l + 3) i j ≤ A)).card)
    let Δ_A : ℝ := C10 d * ((A : ℝ) ^ d * p ^ (2 * d) + Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d)))
    let P_notG : ℝ := ∑ ex : Exposure d l N, if ¬ G ex then expProb d l N p_sw q T ex else 0
    (∑ ex : Exposure d l N, if hval : isValidExposure d l N T ex then
        expProb d l N p_sw q T ex * dotProduct (((1 - q) • (expKernel ex hval p_sw)ᵀ) *ᵥ eq17_η T ex) (eq17_η T ex)
      else 0) ≤
      (T.card : ℝ) * (100 * Δ_A + P_notG + (1 / 2 : ℝ) ^ A +
        100 * ((d : ℝ) * (V d l : ℝ) * p_sw) + C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2)) := by
  intro p_sw b_T Δ_A P_notG
  have hN_nash : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
  have hN_2A : 2 * A ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN100 : 100 ≤ N := by unfold N_nash at hN_nash; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_sw_nn : 0 ≤ p_sw := div_nonneg (by linarith) (le_of_lt hNpos)
  have hp_sw_le1 : p_sw ≤ 1 := by
    dsimp only [p_sw]; rw [div_le_one hNpos]
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by unfold N_nash at hN_nash; exact_mod_cast (show Nat.ceil β ≤ N by omega)
    linarith
  have hpt : ∀ (ex : Exposure d l N) (hval : isValidExposure d l N T ex),
      dotProduct (((1 - q) • (expKernel ex hval p_sw)ᵀ) *ᵥ eq17_η T ex) (eq17_η T ex) ≤
        ∑ i ∈ T, ∑ j ∈ T, applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) j := by
    intro ex hval
    have hdot_ext : dotProduct (((1 - q) • (expKernel ex hval p_sw)ᵀ) *ᵥ eq17_η T ex) (eq17_η T ex) =
        (1 - q) * ∑ z : X d l, applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (extH0 ex (eq17_η T ex)) z *
          extH0 ex (eq17_η T ex) z := by
      rw [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul, applyPhysSteps_full_fwd_eq ex hval p_sw (eq17_η T ex)]
      congr 1; unfold dotProduct
      rw [← Finset.sum_subset (filter_subset (fun z : X d l => z ∈ expHoles ex 0) univ)]
      · refine Finset.sum_bij (fun (x : H0 ex) _ => x.1)
          (fun x _ => mem_filter.mpr ⟨mem_univ _, x.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun z hz => ⟨⟨z, (mem_filter.mp hz).2⟩, mem_univ _, rfl⟩)
          (fun x _ => by simp [extH0, x.2])
      · intro z _ hnot
        have hz : z ∉ expHoles ex 0 := fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
        simp [extH0, hz]
    rw [hdot_ext]
    have hsum_eq : ∑ z : X d l, applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (extH0 ex (eq17_η T ex)) z *
          extH0 ex (eq17_η T ex) z =
        ∑ i ∈ T, ∑ j ∈ T, applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) j := by
      have h1 : extH0 ex (eq17_η T ex) = fun w => ∑ i ∈ T, deltaVec i w := funext (eq17_extH0_η ex hval)
      rw [h1]
      simp_rw [eq17_phys_sum_T T ex p_sw (List.finRange (M_steps d l N)) deltaVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_eq_single j]
      · simp [deltaVec]
      · intro z _ hzj; simp [deltaVec, hzj]
      · intro h; exact absurd (mem_univ j) h
    rw [hsum_eq]
    have hnn : 0 ≤ ∑ i ∈ T, ∑ j ∈ T, applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        applyPhysSteps_nonneg ex hp_sw_nn hp_sw_le1 _ (fun w => by unfold deltaVec; split_ifs <;> norm_num) j
    have hle1 := mul_le_mul_of_nonneg_right (show 1 - q ≤ 1 by linarith) hnn
    linarith
  have hDir1 : (∑ ex : Exposure d l N, if hval : isValidExposure d l N T ex then
        expProb d l N p_sw q T ex * dotProduct (((1 - q) • (expKernel ex hval p_sw)ᵀ) *ᵥ eq17_η T ex) (eq17_η T ex)
      else 0) ≤ ∑ i ∈ T, ∑ ex : Exposure d l N,
      if hval : isValidExposure d l N T ex then
        expProb d l N p_sw q T ex * ∑ j ∈ T, applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) j
      else 0 := by
    have hswap : (∑ i ∈ T, ∑ ex : Exposure d l N,
          if hval : isValidExposure d l N T ex then
            expProb d l N p_sw q T ex * ∑ j ∈ T, applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) j
          else 0) =
        ∑ ex : Exposure d l N,
          if hval : isValidExposure d l N T ex then
            expProb d l N p_sw q T ex * ∑ i ∈ T, ∑ j ∈ T, applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) j
          else 0 := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ex _
      by_cases hval : isValidExposure d l N T ex
      · simp only [hval, ↓reduceDIte, Finset.mul_sum]
      · simp [hval]
    rw [hswap]; apply Finset.sum_le_sum; intro ex _
    by_cases hval : isValidExposure d l N T ex
    · simp only [hval, ↓reduceDIte]
      exact mul_le_mul_of_nonneg_left (hpt ex hval) (expProb_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1 T ex)
    · simp only [hval, ↓reduceDIte, le_rfl]
  have hrow_i : ∀ i ∈ T,
      (∑ ex : Exposure d l N, if hval : isValidExposure d l N T ex then
        expProb d l N p_sw q T ex * ∑ j ∈ T, applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) j else 0) ≤
      100 * Δ_A + P_notG + (1 / 2 : ℝ) ^ A + 100 * ((d : ℝ) * (V d l : ℝ) * p_sw) +
        C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2) := by
    intro i hiT
    have hterm_ex : ∀ ex : Exposure d l N,
        (if _ : isValidExposure d l N T ex then
          expProb d l N p_sw q T ex * ∑ j ∈ T, applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) j else 0) ≤
        (if ¬ G ex then expProb d l N p_sw q T ex else 0) +
        (if G ex ∧ ¬ isTimeGood d l N A i ex then expProb d l N p_sw q T ex else 0) +
        expProb d l N p_sw q T ex * (1 - ∑ z : X d l, applyLocSteps ex p_sw A i (List.finRange (M_steps d l N)) (deltaVec i) z) +
        expProb d l N p_sw q T ex * (C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2)) := by
      intro ex
      have hw := expProb_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1 T ex
      have hδ0 : ∀ w, 0 ≤ deltaVec i w := fun w => by unfold deltaVec; split_ifs <;> norm_num
      have hδ_sum : ∑ z : X d l, deltaVec i z = 1 := by
        rw [Finset.sum_eq_single i]; simp [deltaVec]
        intro z _ hzi; simp [deltaVec, hzi]
        intro h; exact absurd (mem_univ i) h
      have hexit_nn : 0 ≤ 1 - ∑ z : X d l, applyLocSteps ex p_sw A i (List.finRange (M_steps d l N)) (deltaVec i) z := by
        have := applyLocSteps_sum_le ex hp_sw_nn hp_sw_le1 A i (List.finRange (M_steps d l N)) hδ0
        linarith
      have hpt_nn : 0 ≤ C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2) :=
        mul_nonneg (mul_nonneg (le_trans zero_le_one (C_pt_ge_one hd)) (Nat.cast_nonneg _)) (Real.rpow_nonneg (by linarith) _)
      by_cases hval : isValidExposure d l N T ex
      · simp only [hval, ↓reduceDIte]
        have hsum_le1 : ∑ j ∈ T, applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) j ≤ 1 := by
          calc _ ≤ ∑ z : X d l, applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) z :=
                Finset.sum_le_univ_sum_of_nonneg fun z => applyPhysSteps_nonneg ex hp_sw_nn hp_sw_le1 _ hδ0 z
            _ = 1 := by rw [applyPhysSteps_sum, hδ_sum]
        by_cases hG : G ex
        · by_cases htg : isTimeGood d l N A i ex
          · simp only [hG, htg, not_true_eq_false, and_false, ↓reduceIte, zero_add]
            have hsplit_j : ∑ j ∈ T, applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) j =
                (∑ j ∈ T, applyLocSteps ex p_sw A i (List.finRange (M_steps d l N)) (deltaVec i) j) +
                ∑ j ∈ T, (applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) j -
                  applyLocSteps ex p_sw A i (List.finRange (M_steps d l N)) (deltaVec i) j) := by
              rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
            have hpart2 : ∑ j ∈ T, (applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) j -
                  applyLocSteps ex p_sw A i (List.finRange (M_steps d l N)) (deltaVec i) j) ≤
                1 - ∑ z : X d l, applyLocSteps ex p_sw A i (List.finRange (M_steps d l N)) (deltaVec i) z := by
              calc _ ≤ ∑ z : X d l, (applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) z -
                      applyLocSteps ex p_sw A i (List.finRange (M_steps d l N)) (deltaVec i) z) :=
                    Finset.sum_le_univ_sum_of_nonneg fun z =>
                      sub_nonneg.mpr (applyLocSteps_le_applyPhysSteps ex hp_sw_nn hp_sw_le1 A i _ hδ0 z)
                _ = _ := by rw [Finset.sum_sub_distrib, applyPhysSteps_sum, hδ_sum]
            have hpart1 : ∑ j ∈ T, applyLocSteps ex p_sw A i (List.finRange (M_steps d l N)) (deltaVec i) j ≤
                C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2) := by
              rw [← Finset.sum_subset (filter_subset (fun j => torusDist d (l + 3) i j ≤ A) T)]
              · have hpt_j : ∀ j ∈ T.filter (fun j => torusDist d (l + 3) i j ≤ A),
                    applyLocSteps ex p_sw A i (List.finRange (M_steps d l N)) (deltaVec i) j ≤
                      C_pt d * β ^ (-(d : ℝ) / 2) := by
                  intro j _
                  have hiH : i ∈ expHoles ex (0 * K_edge d l) := by
                    rw [zero_mul, mem_expHoles_iff, expBlocked_zero]
                    exact fun hB => disjoint_left.mp hval.1 hB hiT
                  have hpw := locProp_pointwise_le_of_timeGood hd hA0 hL hβ hN_nash ex hval i htg
                    (Nat.zero_le N) le_rfl (by omega) false i j (by simpa using hiH)
                  simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, stepRange_full] at hpw
                  have hpow : (1 + β) ^ (-(d : ℝ) / 2) ≤ β ^ (-(d : ℝ) / 2) :=
                    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
                      (show -(d : ℝ) / 2 ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) d])
                  exact hpw.trans (mul_le_mul_of_nonneg_left hpow (le_trans zero_le_one (C_pt_ge_one hd)))
                calc _ ≤ ∑ _j ∈ T.filter (fun j => torusDist d (l + 3) i j ≤ A), (C_pt d * β ^ (-(d : ℝ) / 2)) :=
                      Finset.sum_le_sum hpt_j
                  _ = ((T.filter (fun j => torusDist d (l + 3) i j ≤ A)).card : ℝ) * (C_pt d * β ^ (-(d : ℝ) / 2)) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (b_T : ℝ) * (C_pt d * β ^ (-(d : ℝ) / 2)) :=
                      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.le_sup (f := fun i' => (T.filter (fun j => torusDist d (l + 3) i' j ≤ A)).card) hiT)
                        (mul_nonneg (le_trans zero_le_one (C_pt_ge_one hd)) (Real.rpow_nonneg (by linarith) _))
                  _ = C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2) := by ring
              · intro j _ hnot
                have hgt : A < torusDist d (l + 3) i j := by
                  by_contra hle; apply hnot; exact mem_filter.mpr ⟨‹j ∈ T›, by omega⟩
                exact applyLocSteps_supp_ball ex p_sw A i _ _ hgt
            have htot : ∑ j ∈ T, applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) j ≤
                (1 - ∑ z : X d l, applyLocSteps ex p_sw A i (List.finRange (M_steps d l N)) (deltaVec i) z) +
                C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2) := by linarith
            have hmul := mul_le_mul_of_nonneg_left htot hw
            linarith
          · simp only [hG, not_true_eq_false, ↓reduceIte, htg, not_false_eq_true, and_self, zero_add]
            have hmul := mul_le_mul_of_nonneg_left hsum_le1 hw
            linarith [mul_nonneg hw hexit_nn, mul_nonneg hw hpt_nn]
        · simp only [hG, not_false_eq_true, ↓reduceIte, false_and, add_zero]
          have hmul := mul_le_mul_of_nonneg_left hsum_le1 hw
          linarith [mul_nonneg hw hexit_nn, mul_nonneg hw hpt_nn]
      · simp only [hval, ↓reduceDIte]
        have h1 : 0 ≤ if ¬ G ex then expProb d l N p_sw q T ex else 0 := by split_ifs <;> linarith
        have h2 : 0 ≤ if G ex ∧ ¬ isTimeGood d l N A i ex then expProb d l N p_sw q T ex else 0 := by split_ifs <;> linarith
        linarith [mul_nonneg hw hexit_nn, mul_nonneg hw hpt_nn]
    have hexit := localized_exit_mass_le d l N A (by omega) (by linarith) (by omega) (by omega)
      hp_sw_le1 (le_of_lt hq0) hq1 hAβ T i false
    simp only [Bool.false_eq_true, ↓reduceIte] at hexit
    have htg_bd := prob_not_timeGood_le hd hA0 (by omega) hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1
      hp0 hp T G hsparse i
    have hsum_const : ∑ ex : Exposure d l N, expProb d l N p_sw q T ex * (C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2)) =
        C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2) := by
      rw [← Finset.sum_mul, sum_expProb_eq_one, one_mul]
    calc (∑ ex : Exposure d l N, if hval : isValidExposure d l N T ex then
            expProb d l N p_sw q T ex * ∑ j ∈ T, applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) j else 0)
        ≤ (∑ ex : Exposure d l N, if ¬ G ex then expProb d l N p_sw q T ex else 0) +
          (∑ ex : Exposure d l N, if G ex ∧ ¬ isTimeGood d l N A i ex then expProb d l N p_sw q T ex else 0) +
          (∑ ex : Exposure d l N, expProb d l N p_sw q T ex *
            (1 - ∑ z : X d l, applyLocSteps ex p_sw A i (List.finRange (M_steps d l N)) (deltaVec i) z)) +
          (∑ ex : Exposure d l N, expProb d l N p_sw q T ex * (C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2))) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun ex _ => hterm_ex ex
      _ ≤ P_notG + (100 * Δ_A + 100 * (d : ℝ) * (V d l : ℝ) * p_sw) + (1 / 2 : ℝ) ^ A +
            C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2) := by
            rw [hsum_const]; linarith
      _ = _ := by ring
  calc _ ≤ ∑ i ∈ T, ∑ ex : Exposure d l N,
          if hval : isValidExposure d l N T ex then
            expProb d l N p_sw q T ex * ∑ j ∈ T, applyPhysSteps ex p_sw (List.finRange (M_steps d l N)) (deltaVec i) j else 0 := hDir1
    _ ≤ ∑ _i ∈ T, (100 * Δ_A + P_notG + (1 / 2 : ℝ) ^ A + 100 * ((d : ℝ) * (V d l : ℝ) * p_sw) +
          C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2)) := Finset.sum_le_sum hrow_i
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

open Classical in
private lemma eq17_cross_split_u {d l N A : ℕ} (hd : 3 ≤ d) (hA0 : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    {β q p J_star : ℝ} (hβ : 1 ≤ β) (hAβ : 16 * Real.exp 1 * (d : ℝ) * β ≤ (A : ℝ))
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hN : N17 d l A β ≤ N) (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d)
    (T : Finset (X d l)) (G : Exposure d l N → Prop)
    (hsparse : ∀ k ≤ N, ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ex ∈ univ.filter (fun ex => G ex ∧ S ⊆ expBlocked ex (k * K_edge d l)),
        expProb d l N (β / (N : ℝ)) q T ex ≤ p ^ S.card)
    (isFwd : Bool) (u : Fin N)
    (hJ_u_hyp : ∑ ex : Exposure d l N, expProb d l N (β / (N : ℝ)) q T ex *
      (if G ex then ∑ e : X d l × Fin d,
        (∑ i ∈ T, torusDetourFlow d l A hd i (expBlocked ex (u.val * K_edge d l))
          (if isFwd then locMassFwd d l N A T (β / (N : ℝ)) i u ex
           else locMassBwd d l N A T (β / (N : ℝ)) i u ex) e) ^ 2 else 0) ≤ J_star) :
    let p_sw := β / (N : ℝ)
    let Δ_A : ℝ := C10 d * ((A : ℝ) ^ d * p ^ (2 * d) + Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d)))
    let P_notG : ℝ := ∑ ex : Exposure d l N, if ¬ G ex then expProb d l N p_sw q T ex else 0
    let Y_u : Exposure d l N → X d l → ℝ := fun ex z =>
      if h : isValidExposure d l N T ex ∧ isQuietSlice ex u then
        if isFwd then
          applyPhysSteps ex p_sw (stepRange d l N (u.val * K_edge d l) (M_steps d l N)).reverse (extH0 ex (eq17_g T p_sw q ex h.1)) z
        else
          applyPhysSteps ex p_sw (stepRange d l N 0 (u.val * K_edge d l)) (extH0 ex (eq17_g T p_sw q ex h.1)) z
      else 0
    (∑ ex : Exposure d l N, if hval : isValidExposure d l N T ex then
        expProb d l N p_sw q T ex *
          (if isFwd then dotProduct (((1 - q) • (expKernel ex hval p_sw)ᵀ) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval)
           else dotProduct (((1 - q) • expKernel ex hval p_sw) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval)) else 0) ≤
      (T.card : ℝ) * (101 * Δ_A + P_notG + (1 / 2 : ℝ) ^ A + 101 * ((d : ℝ) * (V d l : ℝ) * p_sw)) +
      Real.sqrt (J_star * ∑ ex : Exposure d l N, expProb d l N p_sw q T ex *
        if G ex then fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y_u ex) else 0) +
      C16 d * (T.card : ℝ) * ((l + 3 : ℝ) ^ (-(d : ℝ) / 2)) *
        Real.sqrt (∑ ex : Exposure d l N, expProb d l N p_sw q T ex *
          if G ex then ∑ z : X d l, (Y_u ex z) ^ 2 else 0) := by
  intro p_sw Δ_A P_notG Y_u
  have hN_nash : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
  have hN_2A : 2 * A ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN100 : 100 ≤ N := by unfold N_nash at hN_nash; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_sw_nn : 0 ≤ p_sw := div_nonneg (by linarith) (le_of_lt hNpos)
  have hp_sw_le1 : p_sw ≤ 1 := by
    dsimp only [p_sw]; rw [div_le_one hNpos]
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by unfold N_nash at hN_nash; exact_mod_cast (show Nat.ceil β ≤ N by omega)
    linarith
  let lam_u : X d l → Exposure d l N → X d l → ℝ := fun i ex z =>
    if isFwd then locMassFwd d l N A T p_sw i u ex z else locMassBwd d l N A T p_sw i u ex z
  have hterm_ex : ∀ (ex : Exposure d l N) (hval : isValidExposure d l N T ex),
      (if isFwd then dotProduct (((1 - q) • (expKernel ex hval p_sw)ᵀ) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval)
       else dotProduct (((1 - q) • expKernel ex hval p_sw) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval)) ≤
      ∑ i ∈ T, ∑ z : X d l,
        (if isFwd then applyPhysSteps ex p_sw (stepRange d l N 0 (u.val * K_edge d l)) (deltaVec i) z
         else applyPhysSteps ex p_sw (stepRange d l N (u.val * K_edge d l) (M_steps d l N)).reverse (deltaVec i) z) *
        (if isFwd then applyPhysSteps ex p_sw (stepRange d l N (u.val * K_edge d l) (M_steps d l N)).reverse (extH0 ex (eq17_g T p_sw q ex hval)) z
         else applyPhysSteps ex p_sw (stepRange d l N 0 (u.val * K_edge d l)) (extH0 ex (eq17_g T p_sw q ex hval)) z) := by
    intro ex hval
    have hLfull : List.finRange (M_steps d l N) =
        stepRange d l N 0 (u.val * K_edge d l) ++ stepRange d l N (u.val * K_edge d l) (M_steps d l N) := by
      rw [← stepRange_full]; exact stepRange_append d l N (Nat.zero_le _) (Nat.mul_le_mul_right _ (le_of_lt u.isLt))
    have hdot_ext : ∀ (v1 v2 : H0 ex → ℝ),
        dotProduct v1 v2 = ∑ z : X d l, extH0 ex v1 z * extH0 ex v2 z := by
      intro v1 v2; unfold dotProduct
      rw [← Finset.sum_subset (filter_subset (fun z : X d l => z ∈ expHoles ex 0) univ)]
      · refine Finset.sum_bij (fun (x : H0 ex) _ => x.1)
          (fun x _ => mem_filter.mpr ⟨mem_univ _, x.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun z hz => ⟨⟨z, (mem_filter.mp hz).2⟩, mem_univ _, rfl⟩)
          (fun x _ => by simp [extH0, x.2])
      · intro z _ hnot
        have hz : z ∉ expHoles ex 0 := fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
        simp [extH0, hz]
    have hη_eq : extH0 ex (eq17_η T ex) = fun w => ∑ i ∈ T, deltaVec i w := funext (eq17_extH0_η ex hval)
    have hvg0 : ∀ z, 0 ≤ extH0 ex (eq17_g T p_sw q ex hval) z := fun z => by
      unfold extH0; split_ifs; exact (eq17_g_bounds hp_sw_nn hp_sw_le1 hq0 hq1 ex hval _).1; exact le_rfl
    cases isFwd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul, hdot_ext,
        ← applyPhysSteps_full_bwd_eq ex hval p_sw (eq17_η T ex), hLfull, List.reverse_append,
        applyPhysSteps_append, applyPhysSteps_dual, List.reverse_reverse, hη_eq]
      simp_rw [eq17_phys_sum_T T ex p_sw _ deltaVec, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hnn : 0 ≤ ∑ i ∈ T, ∑ z : X d l,
          applyPhysSteps ex p_sw (stepRange d l N (u.val * K_edge d l) (M_steps d l N)).reverse (deltaVec i) z *
          applyPhysSteps ex p_sw (stepRange d l N 0 (u.val * K_edge d l)) (extH0 ex (eq17_g T p_sw q ex hval)) z :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun z _ => mul_nonneg
          (applyPhysSteps_nonneg ex hp_sw_nn hp_sw_le1 _ (fun w => by unfold deltaVec; split_ifs <;> norm_num) z)
          (applyPhysSteps_nonneg ex hp_sw_nn hp_sw_le1 _ hvg0 z)
      have hle1 := mul_le_mul_of_nonneg_right (show 1 - q ≤ 1 by linarith) hnn
      linarith
    · simp only [↓reduceIte]
      rw [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul, hdot_ext,
        ← applyPhysSteps_full_fwd_eq ex hval p_sw (eq17_η T ex), hLfull,
        applyPhysSteps_append, applyPhysSteps_dual, hη_eq]
      simp_rw [eq17_phys_sum_T T ex p_sw _ deltaVec, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hnn : 0 ≤ ∑ i ∈ T, ∑ z : X d l,
          applyPhysSteps ex p_sw (stepRange d l N 0 (u.val * K_edge d l)) (deltaVec i) z *
          applyPhysSteps ex p_sw (stepRange d l N (u.val * K_edge d l) (M_steps d l N)).reverse (extH0 ex (eq17_g T p_sw q ex hval)) z :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun z _ => mul_nonneg
          (applyPhysSteps_nonneg ex hp_sw_nn hp_sw_le1 _ (fun w => by unfold deltaVec; split_ifs <;> norm_num) z)
          (applyPhysSteps_nonneg ex hp_sw_nn hp_sw_le1 _ hvg0 z)
      have hle1 := mul_le_mul_of_nonneg_right (show 1 - q ≤ 1 by linarith) hnn
      linarith
  have hdecomp_ex : ∀ ex : Exposure d l N,
      (if hval : isValidExposure d l N T ex then
        expProb d l N p_sw q T ex *
          (if isFwd then dotProduct (((1 - q) • (expKernel ex hval p_sw)ᵀ) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval)
           else dotProduct (((1 - q) • expKernel ex hval p_sw) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval)) else 0) ≤
      (∑ i ∈ T,
        ((if ¬ G ex then expProb d l N p_sw q T ex else 0) +
         (if ¬ isQuietSlice ex u then expProb d l N p_sw q T ex else 0) +
         (if G ex ∧ ¬ isTimeGood d l N A i ex then expProb d l N p_sw q T ex else 0) +
         (if G ex ∧ ¬ isRegularAt d l A i (expBlocked ex (u.val * K_edge d l)) then expProb d l N p_sw q T ex else 0) +
         expProb d l N p_sw q T ex * (1 - ∑ z : X d l,
           applyLocSteps ex p_sw A i (if isFwd then List.finRange (M_steps d l N)
             else (List.finRange (M_steps d l N)).reverse) (deltaVec i) z))) +
      expProb d l N p_sw q T ex * (if G ex then
        |∑ i ∈ T, ∑ z : X d l, (if isRegularAt d l A i (expBlocked ex (u.val * K_edge d l)) then
          lam_u i ex z else 0) * Y_u ex z| else 0) := by
    intro ex
    have hw := expProb_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1 T ex
    have hLfull_exit_nn : ∀ i : X d l, 0 ≤ 1 - ∑ z : X d l,
        applyLocSteps ex p_sw A i (if isFwd then List.finRange (M_steps d l N)
          else (List.finRange (M_steps d l N)).reverse) (deltaVec i) z := fun i => by
      have h1 := applyLocSteps_sum_le ex hp_sw_nn hp_sw_le1 A i
        (if isFwd then List.finRange (M_steps d l N) else (List.finRange (M_steps d l N)).reverse)
        (v := deltaVec i) (fun w => by unfold deltaVec; split_ifs <;> norm_num)
      have h2 : ∑ z : X d l, deltaVec i z = 1 := by
        rw [Finset.sum_eq_single i]; simp [deltaVec]
        intro z _ hzi; simp [deltaVec, hzi]
        intro h; exact absurd (mem_univ i) h
      linarith
    have hsum_err_nn : ∀ i : X d l, 0 ≤
        (if ¬ G ex then expProb d l N p_sw q T ex else 0) +
        (if ¬ isQuietSlice ex u then expProb d l N p_sw q T ex else 0) +
        (if G ex ∧ ¬ isTimeGood d l N A i ex then expProb d l N p_sw q T ex else 0) +
        (if G ex ∧ ¬ isRegularAt d l A i (expBlocked ex (u.val * K_edge d l)) then expProb d l N p_sw q T ex else 0) +
        expProb d l N p_sw q T ex * (1 - ∑ z : X d l,
          applyLocSteps ex p_sw A i (if isFwd then List.finRange (M_steps d l N)
            else (List.finRange (M_steps d l N)).reverse) (deltaVec i) z) := fun i => by
      have h1 : 0 ≤ if ¬ G ex then expProb d l N p_sw q T ex else 0 := by split_ifs <;> linarith
      have h2 : 0 ≤ if ¬ isQuietSlice ex u then expProb d l N p_sw q T ex else 0 := by split_ifs <;> linarith
      have h3 : 0 ≤ if G ex ∧ ¬ isTimeGood d l N A i ex then expProb d l N p_sw q T ex else 0 := by split_ifs <;> linarith
      have h4 : 0 ≤ if G ex ∧ ¬ isRegularAt d l A i (expBlocked ex (u.val * K_edge d l)) then expProb d l N p_sw q T ex else 0 := by split_ifs <;> linarith
      have h5 : 0 ≤ expProb d l N p_sw q T ex * (1 - ∑ z : X d l, applyLocSteps ex p_sw A i _ (deltaVec i) z) :=
        mul_nonneg hw (hLfull_exit_nn i)
      linarith
    by_cases hval : isValidExposure d l N T ex
    · simp only [hval, ↓reduceDIte]
      have hvg0 : ∀ z, 0 ≤ extH0 ex (eq17_g T p_sw q ex hval) z := fun z => by
        unfold extH0; split_ifs; exact (eq17_g_bounds hp_sw_nn hp_sw_le1 hq0 hq1 ex hval _).1; exact le_rfl
      have hvg1 : ∀ z, extH0 ex (eq17_g T p_sw q ex hval) z ≤ 1 := fun z => by
        unfold extH0; split_ifs; exact (eq17_g_bounds hp_sw_nn hp_sw_le1 hq0 hq1 ex hval _).2; exact zero_le_one
      let Yraw : X d l → ℝ := fun z =>
        if isFwd then applyPhysSteps ex p_sw (stepRange d l N (u.val * K_edge d l) (M_steps d l N)).reverse (extH0 ex (eq17_g T p_sw q ex hval)) z
        else applyPhysSteps ex p_sw (stepRange d l N 0 (u.val * K_edge d l)) (extH0 ex (eq17_g T p_sw q ex hval)) z
      have hYraw0 : ∀ z, 0 ≤ Yraw z := fun z => by
        dsimp only [Yraw]; split_ifs <;> exact applyPhysSteps_nonneg ex hp_sw_nn hp_sw_le1 _ hvg0 z
      have hYraw1 : ∀ z, Yraw z ≤ 1 := fun z => by
        dsimp only [Yraw]; split_ifs <;> exact applyPhysSteps_le_const ex hp_sw_nn hp_sw_le1 _ hvg1 z
      let L_half : List (Fin (M_steps d l N)) :=
        if isFwd then stepRange d l N 0 (u.val * K_edge d l)
        else (stepRange d l N (u.val * K_edge d l) (M_steps d l N)).reverse
      have hraw_le1 : ∀ i : X d l, ∑ z : X d l, applyPhysSteps ex p_sw L_half (deltaVec i) z * Yraw z ≤ 1 := by
        intro i
        have hδ0 : ∀ w, 0 ≤ deltaVec i w := fun w => by unfold deltaVec; split_ifs <;> norm_num
        calc _ ≤ ∑ z : X d l, applyPhysSteps ex p_sw L_half (deltaVec i) z * 1 :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hYraw1 z) (applyPhysSteps_nonneg ex hp_sw_nn hp_sw_le1 _ hδ0 z)
          _ = 1 := by
              simp only [mul_one, applyPhysSteps_sum]
              rw [Finset.sum_eq_single i]; simp [deltaVec]
              intro z _ hzi; simp [deltaVec, hzi]
              intro h; exact absurd (mem_univ i) h
      have hstep1 : expProb d l N p_sw q T ex *
          (if isFwd then dotProduct (((1 - q) • (expKernel ex hval p_sw)ᵀ) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval)
           else dotProduct (((1 - q) • expKernel ex hval p_sw) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval)) ≤
          expProb d l N p_sw q T ex * ∑ i ∈ T, ∑ z : X d l, applyPhysSteps ex p_sw L_half (deltaVec i) z * Yraw z := by
        refine (mul_le_mul_of_nonneg_left (hterm_ex ex hval) hw).trans (le_of_eq (congrArg _ ?_))
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro z _
        dsimp only [L_half, Yraw]; cases isFwd <;> rfl
      by_cases hG : G ex
      · rw [ite_eq_left_iff.mpr (fun h => absurd hG h)]
        have habs : ∑ i ∈ T, ∑ z : X d l, (if isRegularAt d l A i (expBlocked ex (u.val * K_edge d l)) then
              lam_u i ex z else 0) * Y_u ex z ≤
            |∑ i ∈ T, ∑ z : X d l, (if isRegularAt d l A i (expBlocked ex (u.val * K_edge d l)) then
              lam_u i ex z else 0) * Y_u ex z| := le_abs_self _
        have hper_i : ∀ i ∈ T,
            expProb d l N p_sw q T ex * (∑ z : X d l, applyPhysSteps ex p_sw L_half (deltaVec i) z * Yraw z) ≤
            ((if ¬ G ex then expProb d l N p_sw q T ex else 0) +
             (if ¬ isQuietSlice ex u then expProb d l N p_sw q T ex else 0) +
             (if G ex ∧ ¬ isTimeGood d l N A i ex then expProb d l N p_sw q T ex else 0) +
             (if G ex ∧ ¬ isRegularAt d l A i (expBlocked ex (u.val * K_edge d l)) then expProb d l N p_sw q T ex else 0) +
             expProb d l N p_sw q T ex * (1 - ∑ z : X d l,
               applyLocSteps ex p_sw A i (if isFwd then List.finRange (M_steps d l N)
                 else (List.finRange (M_steps d l N)).reverse) (deltaVec i) z)) +
            expProb d l N p_sw q T ex * (∑ z : X d l, (if isRegularAt d l A i (expBlocked ex (u.val * K_edge d l)) then
              lam_u i ex z else 0) * Y_u ex z) := by
          intro i _
          have hpair_nn : 0 ≤ ∑ z : X d l, (if isRegularAt d l A i (expBlocked ex (u.val * K_edge d l)) then
              lam_u i ex z else 0) * Y_u ex z := by
            apply Finset.sum_nonneg; intro z _
            apply mul_nonneg
            · split_ifs
              · dsimp only [lam_u]; split_ifs
                · exact locMassFwd_nonneg hp_sw_nn hp_sw_le1 i u ex z
                · exact locMassBwd_nonneg hp_sw_nn hp_sw_le1 i u ex z
              · exact le_rfl
            · dsimp only [Y_u]; by_cases hq' : isValidExposure d l N T ex ∧ isQuietSlice ex u
              · simp only [hq']; exact hYraw0 z
              · rw [dite_eq_right_iff.mpr fun h => absurd h hq']
          have hite_nn : ∀ (P : Prop) [Decidable P], 0 ≤ if P then expProb d l N p_sw q T ex else 0 :=
            fun P _ => by
              by_cases hP : P
              · simp only [hP, ↓reduceIte]; exact hw
              · simp only [hP, ↓reduceIte, le_rfl]
          by_cases hq' : isQuietSlice ex u
          · by_cases htg : isTimeGood d l N A i ex
            · by_cases hreg : isRegularAt d l A i (expBlocked ex (u.val * K_edge d l))
              · have hY_eq : Y_u ex = Yraw := by
                  funext z; dsimp only [Y_u, Yraw]; simp only [hval, hq', and_self, ↓reduceDIte]
                have hlam_eq : lam_u i ex = applyLocSteps ex p_sw A i L_half (deltaVec i) := by
                  funext z; dsimp only [lam_u, locMassFwd, locMassBwd, L_half]
                  cases isFwd <;> simp [hval, htg]
                have hδ0 : ∀ w, 0 ≤ deltaVec i w := fun w => by unfold deltaVec; split_ifs <;> norm_num
                have hdiff_z : ∑ z : X d l, applyPhysSteps ex p_sw L_half (deltaVec i) z * Yraw z -
                    ∑ z : X d l, applyLocSteps ex p_sw A i L_half (deltaVec i) z * Yraw z ≤
                    1 - ∑ z : X d l, applyLocSteps ex p_sw A i (if isFwd then List.finRange (M_steps d l N)
                      else (List.finRange (M_steps d l N)).reverse) (deltaVec i) z := by
                  have h1 : ∑ z : X d l, applyPhysSteps ex p_sw L_half (deltaVec i) z * Yraw z -
                        ∑ z : X d l, applyLocSteps ex p_sw A i L_half (deltaVec i) z * Yraw z ≤
                      1 - ∑ z : X d l, applyLocSteps ex p_sw A i L_half (deltaVec i) z := by
                    rw [← Finset.sum_sub_distrib]
                    calc ∑ z : X d l, (applyPhysSteps ex p_sw L_half (deltaVec i) z * Yraw z -
                            applyLocSteps ex p_sw A i L_half (deltaVec i) z * Yraw z)
                        ≤ ∑ z : X d l, (applyPhysSteps ex p_sw L_half (deltaVec i) z -
                            applyLocSteps ex p_sw A i L_half (deltaVec i) z) := Finset.sum_le_sum fun z _ => by
                            have hle := applyLocSteps_le_applyPhysSteps ex hp_sw_nn hp_sw_le1 A i L_half hδ0 z
                            have hmul := mul_le_mul_of_nonneg_left (hYraw1 z) (sub_nonneg.mpr hle)
                            linarith
                      _ = 1 - ∑ z : X d l, applyLocSteps ex p_sw A i L_half (deltaVec i) z := by
                            rw [Finset.sum_sub_distrib, applyPhysSteps_sum]
                            congr 1; rw [Finset.sum_eq_single i]; simp [deltaVec]
                            intro z _ hzi; simp [deltaVec, hzi]
                            intro h; exact absurd (mem_univ i) h
                  have h2 : ∑ z : X d l, applyLocSteps ex p_sw A i (if isFwd then List.finRange (M_steps d l N)
                        else (List.finRange (M_steps d l N)).reverse) (deltaVec i) z ≤
                      ∑ z : X d l, applyLocSteps ex p_sw A i L_half (deltaVec i) z := by
                    have hLsplit : (if isFwd then List.finRange (M_steps d l N)
                          else (List.finRange (M_steps d l N)).reverse) =
                        L_half ++ (if isFwd then stepRange d l N (u.val * K_edge d l) (M_steps d l N)
                          else (stepRange d l N 0 (u.val * K_edge d l)).reverse) := by
                      have hfull : List.finRange (M_steps d l N) =
                          stepRange d l N 0 (u.val * K_edge d l) ++ stepRange d l N (u.val * K_edge d l) (M_steps d l N) := by
                        rw [← stepRange_full]; exact stepRange_append d l N (Nat.zero_le _) (Nat.mul_le_mul_right _ (le_of_lt u.isLt))
                      dsimp only [L_half]; cases isFwd
                      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hfull, List.reverse_append]
                      · simp only [↓reduceIte]; exact hfull
                    rw [hLsplit, applyLocSteps_append]
                    exact applyLocSteps_sum_le ex hp_sw_nn hp_sw_le1 A i _
                      (applyLocSteps_nonneg ex hp_sw_nn hp_sw_le1 A i L_half hδ0)
                  linarith
                have hmul_d := mul_le_mul_of_nonneg_left hdiff_z hw
                simp only [hG, not_true_eq_false, ↓reduceIte, hq', htg, hreg, and_false, zero_add,
                  hY_eq, hlam_eq]
                linarith
              · have h4 : (if G ex ∧ ¬ isRegularAt d l A i (expBlocked ex (u.val * K_edge d l)) then expProb d l N p_sw q T ex else 0) =
                    expProb d l N p_sw q T ex := ite_eq_left_iff.mpr fun h => absurd ⟨hG, hreg⟩ h
                have h5 := mul_nonneg hw (hLfull_exit_nn i)
                have hmul := mul_le_mul_of_nonneg_left (hraw_le1 i) hw
                rw [h4]; linarith [hite_nn (¬ G ex), hite_nn (¬ isQuietSlice ex u),
                  hite_nn (G ex ∧ ¬ isTimeGood d l N A i ex), mul_nonneg hw hpair_nn]
            · have h3 : (if G ex ∧ ¬ isTimeGood d l N A i ex then expProb d l N p_sw q T ex else 0) =
                  expProb d l N p_sw q T ex := ite_eq_left_iff.mpr fun h => absurd ⟨hG, htg⟩ h
              have h5 := mul_nonneg hw (hLfull_exit_nn i)
              have hmul := mul_le_mul_of_nonneg_left (hraw_le1 i) hw
              rw [h3]; linarith [hite_nn (¬ G ex), hite_nn (¬ isQuietSlice ex u),
                hite_nn (G ex ∧ ¬ isRegularAt d l A i (expBlocked ex (u.val * K_edge d l))), mul_nonneg hw hpair_nn]
          · have h2 : (if ¬ isQuietSlice ex u then expProb d l N p_sw q T ex else 0) =
                expProb d l N p_sw q T ex := ite_eq_left_iff.mpr fun h => absurd hq' h
            have h5 := mul_nonneg hw (hLfull_exit_nn i)
            have hmul := mul_le_mul_of_nonneg_left (hraw_le1 i) hw
            rw [h2]; linarith [hite_nn (¬ G ex), hite_nn (G ex ∧ ¬ isTimeGood d l N A i ex),
              hite_nn (G ex ∧ ¬ isRegularAt d l A i (expBlocked ex (u.val * K_edge d l))), mul_nonneg hw hpair_nn]
        have hsum_i := Finset.sum_le_sum hper_i
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_i
        exact hstep1.trans (hsum_i.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left habs hw)))
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hG), mul_zero, add_zero]
        have hsum_i : expProb d l N p_sw q T ex * ∑ i ∈ T, ∑ z : X d l, applyPhysSteps ex p_sw L_half (deltaVec i) z * Yraw z ≤
            ∑ i ∈ T, expProb d l N p_sw q T ex := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => by
            have := mul_le_mul_of_nonneg_left (hraw_le1 i) hw; linarith
        refine hstep1.trans (hsum_i.trans (Finset.sum_le_sum fun i _ => ?_))
        have hite_nn : ∀ (P : Prop) [Decidable P], 0 ≤ if P then expProb d l N p_sw q T ex else 0 :=
          fun P _ => by
            by_cases hP : P
            · simp only [hP, ↓reduceIte]; exact hw
            · simp only [hP, ↓reduceIte, le_rfl]
        have h1 : (if ¬ G ex then expProb d l N p_sw q T ex else 0) = expProb d l N p_sw q T ex :=
          ite_eq_left_iff.mpr fun h => absurd hG h
        have h5 := mul_nonneg hw (hLfull_exit_nn i)
        rw [h1]; linarith [hite_nn (¬ isQuietSlice ex u), hite_nn (G ex ∧ ¬ isTimeGood d l N A i ex),
          hite_nn (G ex ∧ ¬ isRegularAt d l A i (expBlocked ex (u.val * K_edge d l)))]
    · simp only [hval, ↓reduceDIte]
      have h1 : 0 ≤ ∑ i ∈ T,
          ((if ¬ G ex then expProb d l N p_sw q T ex else 0) +
           (if ¬ isQuietSlice ex u then expProb d l N p_sw q T ex else 0) +
           (if G ex ∧ ¬ isTimeGood d l N A i ex then expProb d l N p_sw q T ex else 0) +
           (if G ex ∧ ¬ isRegularAt d l A i (expBlocked ex (u.val * K_edge d l)) then expProb d l N p_sw q T ex else 0) +
           expProb d l N p_sw q T ex * (1 - ∑ z : X d l,
             applyLocSteps ex p_sw A i (if isFwd then List.finRange (M_steps d l N)
               else (List.finRange (M_steps d l N)).reverse) (deltaVec i) z)) :=
        Finset.sum_nonneg fun i _ => hsum_err_nn i
      have h2 : 0 ≤ expProb d l N p_sw q T ex * (if G ex then
          |∑ i ∈ T, ∑ z : X d l, (if isRegularAt d l A i (expBlocked ex (u.val * K_edge d l)) then
            lam_u i ex z else 0) * Y_u ex z| else 0) :=
        mul_nonneg hw (by split_ifs; exact abs_nonneg _; exact le_rfl)
      linarith
  have hsum_all := Finset.sum_le_sum (s := (univ : Finset (Exposure d l N))) (fun ex _ => hdecomp_ex ex)
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum_all
  have herr_i : ∀ i ∈ T,
      (∑ ex : Exposure d l N,
        ((if ¬ G ex then expProb d l N p_sw q T ex else 0) +
         (if ¬ isQuietSlice ex u then expProb d l N p_sw q T ex else 0) +
         (if G ex ∧ ¬ isTimeGood d l N A i ex then expProb d l N p_sw q T ex else 0) +
         (if G ex ∧ ¬ isRegularAt d l A i (expBlocked ex (u.val * K_edge d l)) then expProb d l N p_sw q T ex else 0) +
         expProb d l N p_sw q T ex * (1 - ∑ z : X d l,
           applyLocSteps ex p_sw A i (if isFwd then List.finRange (M_steps d l N)
             else (List.finRange (M_steps d l N)).reverse) (deltaVec i) z))) ≤
      101 * Δ_A + P_notG + (1 / 2 : ℝ) ^ A + 101 * ((d : ℝ) * (V d l : ℝ) * p_sw) := by
    intro i _
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hq_u := prob_not_quietSlice_le d l N hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1 T u
    have htg_i := prob_not_timeGood_le hd hA0 (by omega) hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1
      hp0 hp T G hsparse i
    have hreg_i := prob_not_regular_eq10 hd hA0 (expProb d l N p_sw q T)
      (expProb_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1 T) (sum_expProb_eq_one d l N p_sw q T)
      G (fun ex => expBlocked ex (u.val * K_edge d l)) hp0 hp (hsparse u.val (le_of_lt u.isLt)) i
    rw [Finset.sum_filter] at hreg_i
    have hexit_i := localized_exit_mass_le d l N A (by omega) (by linarith) (by omega) (by omega)
      hp_sw_le1 (le_of_lt hq0) hq1 hAβ T i (!isFwd)
    have hL_match : (if (!isFwd) then (List.finRange (M_steps d l N)).reverse else List.finRange (M_steps d l N)) =
        (if isFwd then List.finRange (M_steps d l N) else (List.finRange (M_steps d l N)).reverse) := by
      cases isFwd <;> rfl
    rw [hL_match] at hexit_i
    linarith
  have hpair16 := multi_flow_pairing_eq16 hd hA0 hL
    (expProb d l N p_sw q T) (expProb_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1 T)
    (sum_expProb_eq_one d l N p_sw q T) G (fun ex => expBlocked ex (u.val * K_edge d l))
    hp0 hp (hsparse u.val (le_of_lt u.isLt)) T lam_u
    (fun i _ ex z => by dsimp only [lam_u]; split_ifs; exact locMassFwd_nonneg hp_sw_nn hp_sw_le1 i u ex z; exact locMassBwd_nonneg hp_sw_nn hp_sw_le1 i u ex z)
    (fun i _ ex => by dsimp only [lam_u]; split_ifs; exact locMassFwd_sum_le_one hp_sw_nn hp_sw_le1 i u ex; exact locMassBwd_sum_le_one hp_sw_nn hp_sw_le1 i u ex)
    (fun i hiT ex z hz => by dsimp only [lam_u]; split_ifs; exact locMassFwd_supp hp_sw_nn hp_sw_le1 hiT u ex z hz; exact locMassBwd_supp hp_sw_nn hp_sw_le1 hiT u ex z hz)
    Y_u
  have hJ_u : ∑ ex : Exposure d l N, expProb d l N p_sw q T ex * (if G ex then ∑ e : X d l × Fin d,
        (∑ i ∈ T, torusDetourFlow d l A hd i (expBlocked ex (u.val * K_edge d l)) (lam_u i ex) e) ^ 2 else 0) ≤ J_star := by
    have hlam_eq : ∀ i ex, lam_u i ex = if isFwd then locMassFwd d l N A T p_sw i u ex else locMassBwd d l N A T p_sw i u ex := by
      intro i ex; funext z; dsimp only [lam_u]; cases isFwd <;> rfl
    simpa only [hlam_eq] using hJ_u_hyp
  have hdir_nn : 0 ≤ ∑ ex : Exposure d l N, expProb d l N p_sw q T ex *
      if G ex then fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y_u ex) else 0 :=
    Finset.sum_nonneg fun ex _ => mul_nonneg (expProb_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1 T ex)
      (by split_ifs; exact fineHoleDirichlet_nonneg _ _ _ _; exact le_rfl)
  have hpair16' := hpair16.trans (add_le_add
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hJ_u hdir_nn)) le_rfl)
  have hsum_err : ∑ i ∈ T, ∑ ex : Exposure d l N,
        ((if ¬ G ex then expProb d l N p_sw q T ex else 0) +
         (if ¬ isQuietSlice ex u then expProb d l N p_sw q T ex else 0) +
         (if G ex ∧ ¬ isTimeGood d l N A i ex then expProb d l N p_sw q T ex else 0) +
         (if G ex ∧ ¬ isRegularAt d l A i (expBlocked ex (u.val * K_edge d l)) then expProb d l N p_sw q T ex else 0) +
         expProb d l N p_sw q T ex * (1 - ∑ z : X d l,
           applyLocSteps ex p_sw A i (if isFwd then List.finRange (M_steps d l N)
             else (List.finRange (M_steps d l N)).reverse) (deltaVec i) z)) ≤
      (T.card : ℝ) * (101 * Δ_A + P_notG + (1 / 2 : ℝ) ^ A + 101 * ((d : ℝ) * (V d l : ℝ) * p_sw)) := by
    calc _ ≤ ∑ _i ∈ T, (101 * Δ_A + P_notG + (1 / 2 : ℝ) ^ A + 101 * ((d : ℝ) * (V d l : ℝ) * p_sw)) :=
          Finset.sum_le_sum herr_i
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

private lemma eq17_cross_alg {N_r I_r β J D T_r C V_r q hA S_dir R_e L_neg : ℝ}
    (hN1 : 1 ≤ N_r) (hI : 0 < I_r) (h3I : N_r ≤ 3 * I_r) (hβ : 1 ≤ β)
    (hJ : 0 ≤ J) (hD : 0 ≤ D) (hT : 1 ≤ T_r) (hC : 0 ≤ C) (hV : 0 < V_r)
    (hq : 0 < q) (hR : 0 ≤ R_e) (hL0 : 0 ≤ L_neg) (hLsq : L_neg ^ 2 = V_r⁻¹)
    (hS : S_dir ≤ (8 / (β / N_r)) * D + 160 * N_r * R_e * (β / N_r) ^ 2)
    (hSmall : 500 * R_e * β ^ 3 / N_r ≤ hA) :
    (S_dir / I_r ≤ (24 / β) * D + 480 * R_e * β ^ 2 / N_r) ∧
    (Real.sqrt (J * ((24 / β) * D + 480 * R_e * β ^ 2 / N_r)) ≤
      48 * J / β + J / (2 * β) + T_r * (hA / 2) + D / 8) ∧
    (C * T_r * L_neg * Real.sqrt (D / q) ≤ 2 * C ^ 2 * T_r ^ 2 * (V_r⁻¹ / q) + D / 8) := by
  have hN : 0 < N_r := by linarith
  have hβ0 : β ≠ 0 := by linarith
  have hhA : 0 ≤ hA := le_trans (by positivity) hSmall
  refine ⟨?_, ?_, ?_⟩
  · have hinv : 1 / I_r ≤ 3 / N_r := by rw [div_le_div_iff₀ hI hN]; linarith
    have hsum_nn : 0 ≤ (8 / (β / N_r)) * D + 160 * N_r * R_e * (β / N_r) ^ 2 := by positivity
    have h1 : S_dir / I_r ≤ (3 / N_r) * ((8 / (β / N_r)) * D + 160 * N_r * R_e * (β / N_r) ^ 2) := by
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact (mul_le_mul_of_nonneg_left hS (by positivity)).trans (mul_le_mul_of_nonneg_right hinv hsum_nn)
    have h2 : (3 / N_r) * ((8 / (β / N_r)) * D + 160 * N_r * R_e * (β / N_r) ^ 2) =
        (24 / β) * D + 480 * R_e * β ^ 2 / N_r ^ 2 := by field_simp [ne_of_gt hN, hβ0]; ring
    have h3 : 480 * R_e * β ^ 2 / N_r ^ 2 ≤ 480 * R_e * β ^ 2 / N_r :=
      div_le_div_of_nonneg_left (by positivity) hN (le_self_pow₀ hN1 (by norm_num))
    linarith
  · have hsplit : Real.sqrt (J * ((24 / β) * D + 480 * R_e * β ^ 2 / N_r)) ≤
        Real.sqrt (J * ((24 / β) * D)) + Real.sqrt (J * (480 * R_e * β ^ 2 / N_r)) := by
      rw [mul_add]; set a1 := J * ((24 / β) * D); set a2 := J * (480 * R_e * β ^ 2 / N_r)
      have ha1 : 0 ≤ a1 := by positivity
      have ha2 : 0 ≤ a2 := by positivity
      have hsq : (Real.sqrt (a1 + a2)) ^ 2 ≤ (Real.sqrt a1 + Real.sqrt a2) ^ 2 := by
        rw [Real.sq_sqrt (add_nonneg ha1 ha2), add_sq, Real.sq_sqrt ha1, Real.sq_sqrt ha2]
        linarith [mul_nonneg (Real.sqrt_nonneg a1) (Real.sqrt_nonneg a2)]
      have habs := abs_le_of_sq_le_sq hsq (add_nonneg (Real.sqrt_nonneg a1) (Real.sqrt_nonneg a2))
      rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at habs
    have ham1 : Real.sqrt (J * ((24 / β) * D)) ≤ 48 * J / β + D / 8 := by
      have hsq : (Real.sqrt (J * ((24 / β) * D))) ^ 2 ≤ (48 * J / β + D / 8) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have h1 : 0 ≤ (48 * J / β - D / 8) ^ 2 := sq_nonneg _
        have h2 : (48 * J / β + D / 8) ^ 2 - (48 * J / β - D / 8) ^ 2 = J * ((24 / β) * D) := by ring
        linarith
      have habs := abs_le_of_sq_le_sq hsq (by positivity)
      rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at habs
    have ham2 : Real.sqrt (J * (480 * R_e * β ^ 2 / N_r)) ≤ J / (2 * β) + T_r * (hA / 2) := by
      have hle_err : 480 * R_e * β ^ 3 / N_r ≤ hA :=
        le_trans (div_le_div_of_nonneg_right (by linarith [show 0 ≤ R_e * β ^ 3 by positivity]) (le_of_lt hN)) hSmall
      have hle_T : 480 * R_e * β ^ 3 / N_r ≤ T_r * hA := by
        have := mul_le_mul_of_nonneg_right hT hhA; linarith
      have hrew : J * (480 * R_e * β ^ 2 / N_r) = (J / β) * (480 * R_e * β ^ 3 / N_r) := by field_simp [hβ0]
      rw [hrew]
      have hprod := mul_le_mul_of_nonneg_left hle_T (by positivity : 0 ≤ J / β)
      have hsq : (Real.sqrt ((J / β) * (480 * R_e * β ^ 3 / N_r))) ^ 2 ≤ (J / (2 * β) + T_r * (hA / 2)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have h1 : 0 ≤ (J / (2 * β) - T_r * (hA / 2)) ^ 2 := sq_nonneg _
        have h2 : (J / (2 * β) + T_r * (hA / 2)) ^ 2 - (J / (2 * β) - T_r * (hA / 2)) ^ 2 =
            (J / β) * (T_r * hA) := by ring
        linarith
      have habs := abs_le_of_sq_le_sq hsq (by positivity)
      rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at habs
    linarith
  · set X := C * T_r * L_neg * Real.sqrt (D / q)
    have hX_sq : X ^ 2 = (C ^ 2 * T_r ^ 2 * (V_r⁻¹ / q)) * D := by
      dsimp only [X]; rw [mul_pow, mul_pow, mul_pow, hLsq, Real.sq_sqrt (div_nonneg hD (le_of_lt hq))]; ring
    have hsq : X ^ 2 ≤ (2 * C ^ 2 * T_r ^ 2 * (V_r⁻¹ / q) + D / 8) ^ 2 := by
      rw [hX_sq]
      have h1 : 0 ≤ (2 * C ^ 2 * T_r ^ 2 * (V_r⁻¹ / q) - D / 8) ^ 2 := sq_nonneg _
      have h2 : (2 * C ^ 2 * T_r ^ 2 * (V_r⁻¹ / q) + D / 8) ^ 2 -
          (2 * C ^ 2 * T_r ^ 2 * (V_r⁻¹ / q) - D / 8) ^ 2 = (C ^ 2 * T_r ^ 2 * (V_r⁻¹ / q)) * D := by ring
      linarith
    have habs := abs_le_of_sq_le_sq hsq (by positivity)
    rwa [abs_of_nonneg (by dsimp only [X]; positivity)] at habs

open Classical in
private lemma eq17_crossTerm_le {d l N A : ℕ} (hd : 3 ≤ d) (hA0 : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    {β q p J_star : ℝ} (hβ : 1 ≤ β) (hAβ : 16 * Real.exp 1 * (d : ℝ) * β ≤ (A : ℝ))
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hN : N17 d l A β ≤ N) (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d) (hJ0 : 0 ≤ J_star)
    (T : Finset (X d l)) (hT : T.Nonempty) (G : Exposure d l N → Prop)
    (hsparse : ∀ k ≤ N, ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ex ∈ univ.filter (fun ex => G ex ∧ S ⊆ expBlocked ex (k * K_edge d l)),
        expProb d l N (β / (N : ℝ)) q T ex ≤ p ^ S.card)
    (isFwd : Bool)
    (hJ_hyp : ∀ u : Fin N, N / 3 ≤ u.val → u.val ≤ 2 * N / 3 →
      ∑ ex : Exposure d l N, expProb d l N (β / (N : ℝ)) q T ex *
        (if G ex then ∑ e : X d l × Fin d,
          (∑ i ∈ T, torusDetourFlow d l A hd i (expBlocked ex (u.val * K_edge d l))
            (if isFwd then locMassFwd d l N A T (β / (N : ℝ)) i u ex
             else locMassBwd d l N A T (β / (N : ℝ)) i u ex) e) ^ 2 else 0) ≤ J_star) :
    let p_sw := β / (N : ℝ)
    let D_exp := eq17_Dexp N T p_sw q
    let Δ_A : ℝ := C10 d * ((A : ℝ) ^ d * p ^ (2 * d) + Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d)))
    let P_notG : ℝ := ∑ ex : Exposure d l N, if ¬ G ex then expProb d l N p_sw q T ex else 0
    (∑ ex : Exposure d l N, if hval : isValidExposure d l N T ex then
        expProb d l N p_sw q T ex *
          (if isFwd then dotProduct (((1 - q) • (expKernel ex hval p_sw)ᵀ) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval)
           else dotProduct (((1 - q) • expKernel ex hval p_sw) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval)) else 0) ≤
      (T.card : ℝ) * (101 * Δ_A + P_notG + (1 / 2 : ℝ) ^ A + 101 * ((d : ℝ) * (V d l : ℝ) * p_sw)) +
      48 * J_star / β + J_star / (2 * β) + (T.card : ℝ) * ((1 / 2 : ℝ) ^ A / 2) +
      2 * (C16 d) ^ 2 * (T.card : ℝ) ^ 2 * ((V d l : ℝ)⁻¹ / q) + D_exp / 4 := by
  intro p_sw D_exp Δ_A P_notG
  have hN_nash : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
  have hN_err : Nat.ceil (500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (2 : ℝ) ^ A) + 100 ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN100 : 100 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_sw_pos : 0 < p_sw := div_pos (by linarith) hNpos
  have hp_sw_nn : 0 ≤ p_sw := le_of_lt hp_sw_pos
  have hp_sw_half : p_sw ≤ 1 / 2 := by
    dsimp only [p_sw]; rw [div_le_iff₀ hNpos]
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : (2 * Nat.ceil β : ℝ) ≤ (N : ℝ) := by
      unfold N_nash at hN_nash; exact_mod_cast (show 2 * Nat.ceil β ≤ N by omega)
    linarith
  have hp_sw_le1 : p_sw ≤ 1 := by linarith
  have ha0 : 0 ≤ 1 - q := by linarith
  have ha1 : 1 - q < 1 := by linarith
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hN_small : 500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 / (N : ℝ) ≤ (1 / 2 : ℝ) ^ A := by
    have h1 : 500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (2 : ℝ) ^ A ≤ (N : ℝ) := by
      have hc := Nat.le_ceil (500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (2 : ℝ) ^ A)
      have h2 : (Nat.ceil (500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (2 : ℝ) ^ A) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show Nat.ceil (500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (2 : ℝ) ^ A) ≤ N by omega)
      linarith
    rw [div_le_iff₀ hNpos, div_pow, one_pow, one_div, inv_mul_eq_div,
      le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ A)]
    linarith
  have hDexp_nn : 0 ≤ D_exp := by
    apply Finset.sum_nonneg; intro ex _
    by_cases hval : isValidExposure d l N T ex
    · simp only [hval, ↓reduceDIte]
      exact mul_nonneg (expProb_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1 T ex)
        (le_trans (mul_nonneg (le_of_lt hq0) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (eq17_D_coerc hp_sw_nn hp_sw_le1 hq1 ex hval))
    · simp only [hval, ↓reduceDIte, le_rfl]
  let I_mid : Finset (Fin N) := univ.filter (fun u : Fin N => N / 3 ≤ u.val ∧ u.val ≤ 2 * N / 3)
  have hImid_card : N ≤ 3 * I_mid.card := by
    let S_nat : Finset ℕ := Finset.Icc (N / 3) (2 * N / 3)
    have hbij : I_mid.card = S_nat.card := by
      refine Finset.card_bij (fun (u : Fin N) _ => u.val)
        (fun u hu => Finset.mem_Icc.mpr (mem_filter.mp hu).2)
        (fun u₁ _ u₂ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := (Finset.mem_Icc.mp hk).2; omega⟩,
          mem_filter.mpr ⟨mem_univ _, Finset.mem_Icc.mp hk⟩, rfl⟩)
    rw [hbij, Nat.card_Icc]; omega
  have hImid_pos : (0 : ℝ) < (I_mid.card : ℝ) := Nat.cast_pos.mpr (by omega)
  let Y_u : Fin N → Exposure d l N → X d l → ℝ := fun u ex z =>
    if h : isValidExposure d l N T ex ∧ isQuietSlice ex u then
      if isFwd then
        applyPhysSteps ex p_sw (stepRange d l N (u.val * K_edge d l) (M_steps d l N)).reverse (extH0 ex (eq17_g T p_sw q ex h.1)) z
      else
        applyPhysSteps ex p_sw (stepRange d l N 0 (u.val * K_edge d l)) (extH0 ex (eq17_g T p_sw q ex h.1)) z
    else 0
  have hsplit_u : ∀ u ∈ I_mid,
      (∑ ex : Exposure d l N, if hval : isValidExposure d l N T ex then
        expProb d l N p_sw q T ex *
          (if isFwd then dotProduct (((1 - q) • (expKernel ex hval p_sw)ᵀ) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval)
           else dotProduct (((1 - q) • expKernel ex hval p_sw) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval)) else 0) ≤
        (T.card : ℝ) * (101 * Δ_A + P_notG + (1 / 2 : ℝ) ^ A + 101 * ((d : ℝ) * (V d l : ℝ) * p_sw)) +
        Real.sqrt (J_star * ∑ ex : Exposure d l N, expProb d l N p_sw q T ex *
          if G ex then fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y_u u ex) else 0) +
        C16 d * (T.card : ℝ) * ((l + 3 : ℝ) ^ (-(d : ℝ) / 2)) *
          Real.sqrt (∑ ex : Exposure d l N, expProb d l N p_sw q T ex *
            if G ex then ∑ z : X d l, (Y_u u ex z) ^ 2 else 0) := fun u hu =>
    eq17_cross_split_u hd hA0 hL hβ hAβ hq0 hq1 hN hp0 hp T G hsparse isFwd u
      (hJ_hyp u (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2)
  have hY_l2 : ∀ u : Fin N,
      ∑ ex : Exposure d l N, expProb d l N p_sw q T ex * (if G ex then ∑ z : X d l, (Y_u u ex z) ^ 2 else 0) ≤
        D_exp / q := by
    intro u
    rw [le_div_iff₀ hq0, Finset.sum_mul]
    apply Finset.sum_le_sum; intro ex _
    have hw := expProb_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1 T ex
    by_cases hval : isValidExposure d l N T ex
    · simp only [hval, ↓reduceDIte]
      have hY_le_g : ∑ z : X d l, (Y_u u ex z) ^ 2 ≤ ∑ x : H0 ex, (eq17_g T p_sw q ex hval x) ^ 2 := by
        by_cases hq' : isQuietSlice ex u
        · have hnorm_ext : ∑ z : X d l, (extH0 ex (eq17_g T p_sw q ex hval) z) ^ 2 = ∑ x : H0 ex, (eq17_g T p_sw q ex hval x) ^ 2 := by
            rw [← Finset.sum_subset (filter_subset (fun z : X d l => z ∈ expHoles ex 0) univ)]
            · symm
              refine Finset.sum_bij (fun (x : H0 ex) _ => x.1)
                (fun x _ => mem_filter.mpr ⟨mem_univ _, x.2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun z hz => ⟨⟨z, (mem_filter.mp hz).2⟩, mem_univ _, rfl⟩)
                (fun x _ => by simp [extH0, x.2])
            · intro z _ hnot
              have hz : z ∉ expHoles ex 0 := fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
              simp [extH0, hz]
          have hY_eq : ∑ z : X d l, (Y_u u ex z) ^ 2 ≤ ∑ z : X d l, (extH0 ex (eq17_g T p_sw q ex hval) z) ^ 2 := by
            have h1 : ∀ z, Y_u u ex z = if isFwd then
                applyPhysSteps ex p_sw (stepRange d l N (u.val * K_edge d l) (M_steps d l N)).reverse (extH0 ex (eq17_g T p_sw q ex hval)) z
              else applyPhysSteps ex p_sw (stepRange d l N 0 (u.val * K_edge d l)) (extH0 ex (eq17_g T p_sw q ex hval)) z := fun z => by
              dsimp only [Y_u]; simp only [hval, hq', and_self, ↓reduceDIte]
            simp_rw [h1]; split_ifs <;> exact applyPhysSteps_l2_le ex hp_sw_nn hp_sw_le1 _ _
          exact hY_eq.trans (le_of_eq hnorm_ext)
        · have hY0 : ∀ z, Y_u u ex z = 0 := fun z => by
            dsimp only [Y_u]; exact dite_eq_right_iff.mpr fun h => absurd h.2 hq'
          simp only [hY0, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hD := eq17_D_coerc hp_sw_nn hp_sw_le1 hq1 ex hval
      by_cases hG : G ex
      · simp only [hG, ↓reduceIte]
        have h1 := (mul_le_mul_of_nonneg_left hY_le_g (le_of_lt hq0)).trans hD
        have h2 := mul_le_mul_of_nonneg_left h1 hw
        linarith
      · simp only [hG, ↓reduceIte, mul_zero, zero_mul]
        exact mul_nonneg hw (le_trans (mul_nonneg (le_of_lt hq0) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hD)
    · simp only [hval, ↓reduceDIte, expProb_eq_zero_of_not_valid d l N p_sw q T hval, zero_mul, le_rfl]
  have havg := Finset.sum_le_sum hsplit_u
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul] at havg
  let E_dir : Fin N → ℝ := fun u =>
    ∑ ex : Exposure d l N, expProb d l N p_sw q T ex *
      if G ex then fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y_u u ex) else 0
  have hE_dir_nn : ∀ u, 0 ≤ E_dir u := fun u =>
    Finset.sum_nonneg fun ex _ => mul_nonneg (expProb_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1 T ex)
      (by split_ifs; exact fineHoleDirichlet_nonneg _ _ _ _; exact le_rfl)
  have hE_dir_sum : ∑ u ∈ I_mid, E_dir u ≤
      (8 / p_sw) * D_exp + 160 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p_sw ^ 2 := by
    dsimp only [E_dir]; rw [Finset.sum_comm]
    have hper_ex : ∀ ex : Exposure d l N,
        (∑ u ∈ I_mid, expProb d l N p_sw q T ex *
          if G ex then fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y_u u ex) else 0) ≤
        (if hval : isValidExposure d l N T ex then
          expProb d l N p_sw q T ex * ((8 / p_sw) * dirichletForm ((1 - q) • (expKernel ex hval p_sw)ᵀ) (eq17_g T p_sw q ex hval)) else 0) +
        expProb d l N p_sw q T ex * (160 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p_sw ^ 2) := by
      intro ex
      have hw := expProb_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1 T ex
      by_cases hval : isValidExposure d l N T ex
      · simp only [hval, ↓reduceDIte]; rw [← Finset.mul_sum]
        have hmid := sum_mid_quiet_dirichlet_le ex hval hp_sw_pos hp_sw_half ha0 (le_of_lt ha1)
          (eq17_g T p_sw q ex hval)
          (fun x => (eq17_g_bounds hp_sw_nn hp_sw_le1 hq0 hq1 ex hval x).1)
          (fun x => (eq17_g_bounds hp_sw_nn hp_sw_le1 hq0 hq1 ex hval x).2) isFwd
        have hle_mid : (∑ u ∈ I_mid, if G ex then fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y_u u ex) else 0) ≤
            ∑ u ∈ I_mid, if isQuietSlice ex u then
              fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l))
                (if isFwd then applyPhysSteps ex p_sw (stepRange d l N (u.val * K_edge d l) (M_steps d l N)).reverse (extH0 ex (eq17_g T p_sw q ex hval))
                 else applyPhysSteps ex p_sw (stepRange d l N 0 (u.val * K_edge d l)) (extH0 ex (eq17_g T p_sw q ex hval))) else 0 := by
          apply Finset.sum_le_sum; intro u _
          by_cases hq' : isQuietSlice ex u
          · have hY_eq : Y_u u ex = if isFwd then
                applyPhysSteps ex p_sw (stepRange d l N (u.val * K_edge d l) (M_steps d l N)).reverse (extH0 ex (eq17_g T p_sw q ex hval))
              else applyPhysSteps ex p_sw (stepRange d l N 0 (u.val * K_edge d l)) (extH0 ex (eq17_g T p_sw q ex hval)) := by
              funext z; dsimp only [Y_u]; simp only [hval, hq', and_self, ↓reduceDIte]; cases isFwd <;> rfl
            simp only [hq', ↓reduceIte, hY_eq]
            by_cases hG : G ex
            · simp only [hG, ↓reduceIte, le_rfl]
            · simp only [hG, ↓reduceIte]; exact fineHoleDirichlet_nonneg _ _ _ _
          · simp only [hq', ↓reduceIte]
            have hY0 : Y_u u ex = 0 := funext fun z => by
              dsimp only [Y_u]; exact dite_eq_right_iff.mpr fun h => absurd h.2 hq'
            have hd0 : fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y_u u ex) = 0 := by
              rw [hY0]; unfold fineHoleDirichlet; simp
            rw [hd0]; split_ifs <;> exact le_rfl
        have hcomb := mul_le_mul_of_nonneg_left (hle_mid.trans hmid) hw
        linarith
      · simp only [hval, ↓reduceDIte, expProb_eq_zero_of_not_valid d l N p_sw q T hval, zero_mul,
          Finset.sum_const_zero, add_zero, le_rfl]
    calc ∑ ex : Exposure d l N, ∑ u ∈ I_mid, expProb d l N p_sw q T ex *
          (if G ex then fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y_u u ex) else 0)
        ≤ (∑ ex : Exposure d l N, if hval : isValidExposure d l N T ex then
            expProb d l N p_sw q T ex * ((8 / p_sw) * dirichletForm ((1 - q) • (expKernel ex hval p_sw)ᵀ) (eq17_g T p_sw q ex hval)) else 0) +
          ∑ ex : Exposure d l N, expProb d l N p_sw q T ex * (160 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p_sw ^ 2) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun ex _ => hper_ex ex
      _ = (8 / p_sw) * D_exp + 160 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p_sw ^ 2 := by
            rw [← Finset.sum_mul, sum_expProb_eq_one, one_mul]
            congr 1; dsimp only [D_exp, eq17_Dexp]; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ex _
            by_cases hval : isValidExposure d l N T ex
            · simp only [hval, ↓reduceDIte]; ring
            · simp [hval]
  have hL_sq : ((l + 3 : ℝ) ^ (-(d : ℝ) / 2)) ^ 2 = (V d l : ℝ)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (l : ℝ) + 3),
      show -(d : ℝ) / 2 * 2 = -(d : ℝ) by ring, Real.rpow_neg (by positivity),
      Real.rpow_natCast]; unfold V; push_cast; rfl
  have hS_alg : ∑ u ∈ I_mid, E_dir u ≤
      (8 / (β / (N : ℝ))) * D_exp + 160 * (N : ℝ) * ((d : ℝ) ^ 3 * (V d l : ℝ)) * (β / (N : ℝ)) ^ 2 := by
    have heq : 160 * (N : ℝ) * ((d : ℝ) ^ 3 * (V d l : ℝ)) * (β / (N : ℝ)) ^ 2 =
        160 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p_sw ^ 2 := by dsimp only [p_sw]; ring
    rw [heq]; exact hE_dir_sum
  have hSm_alg : 500 * ((d : ℝ) ^ 3 * (V d l : ℝ)) * β ^ 3 / (N : ℝ) ≤ (1 / 2 : ℝ) ^ A := by
    have heq : 500 * ((d : ℝ) ^ 3 * (V d l : ℝ)) * β ^ 3 / (N : ℝ) =
        500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 / (N : ℝ) := by ring
    rw [heq]; exact hN_small
  have halg := eq17_cross_alg (show (1 : ℝ) ≤ (N : ℝ) from by exact_mod_cast (show 1 ≤ N by omega)) hImid_pos
    (by exact_mod_cast hImid_card) hβ hJ0 hDexp_nn
    (show (1 : ℝ) ≤ (T.card : ℝ) from by exact_mod_cast hT.card_pos) (le_of_lt (C16_pos hd)) hVpos hq0 (by positivity)
    (Real.rpow_nonneg (by positivity) _) hL_sq hS_alg hSm_alg
  set M_r : ℝ := (24 / β) * D_exp + 480 * ((d : ℝ) ^ 3 * (V d l : ℝ)) * β ^ 2 / (N : ℝ)
  have hcs_mid : (∑ u ∈ I_mid, Real.sqrt (J_star * E_dir u)) / (I_mid.card : ℝ) ≤
      Real.sqrt (J_star * M_r) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_mid (fun _ => (1 : ℝ)) (fun u => Real.sqrt (J_star * E_dir u))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq_eq : ∑ u ∈ I_mid, (Real.sqrt (J_star * E_dir u)) ^ 2 = J_star * ∑ u ∈ I_mid, E_dir u := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
      exact Real.sq_sqrt (mul_nonneg hJ0 (hE_dir_nn u))
    rw [hsq_eq] at hcs
    have hS_le : ∑ u ∈ I_mid, E_dir u ≤ M_r * (I_mid.card : ℝ) := (div_le_iff₀ hImid_pos).mp halg.1
    have hMr_nn : 0 ≤ M_r := by dsimp only [M_r]; positivity
    have hsq_le : (∑ u ∈ I_mid, Real.sqrt (J_star * E_dir u)) ^ 2 ≤
        ((I_mid.card : ℝ) * Real.sqrt (J_star * M_r)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hJ0 hMr_nn)]
      have hmul := mul_le_mul_of_nonneg_left hS_le (mul_nonneg (le_of_lt hImid_pos) hJ0)
      have hlin : (I_mid.card : ℝ) * J_star * (M_r * (I_mid.card : ℝ)) = (I_mid.card : ℝ) ^ 2 * (J_star * M_r) := by ring
      have hlin2 : (I_mid.card : ℝ) * (J_star * ∑ u ∈ I_mid, E_dir u) = (I_mid.card : ℝ) * J_star * ∑ u ∈ I_mid, E_dir u := by ring
      linarith
    rw [div_le_iff₀ hImid_pos]
    have habs := abs_le_of_sq_le_sq hsq_le (mul_nonneg (le_of_lt hImid_pos) (Real.sqrt_nonneg _))
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)] at habs
    linarith
  have hcut_amgm : (∑ u ∈ I_mid, C16 d * (T.card : ℝ) * ((l + 3 : ℝ) ^ (-(d : ℝ) / 2)) *
        Real.sqrt (∑ ex : Exposure d l N, expProb d l N p_sw q T ex * if G ex then ∑ z : X d l, (Y_u u ex z) ^ 2 else 0)) /
        (I_mid.card : ℝ) ≤
      2 * (C16 d) ^ 2 * (T.card : ℝ) ^ 2 * ((V d l : ℝ)⁻¹ / q) + D_exp / 8 := by
    rw [div_le_iff₀ hImid_pos]
    calc _ ≤ ∑ _u ∈ I_mid, (2 * (C16 d) ^ 2 * (T.card : ℝ) ^ 2 * ((V d l : ℝ)⁻¹ / q) + D_exp / 8) :=
          Finset.sum_le_sum fun u _ =>
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hY_l2 u))
              (mul_nonneg (mul_nonneg (le_of_lt (C16_pos hd)) (le_of_lt hTpos))
                (Real.rpow_nonneg (by positivity) _))).trans halg.2.2
      _ = (2 * (C16 d) ^ 2 * (T.card : ℝ) ^ 2 * ((V d l : ℝ)⁻¹ / q) + D_exp / 8) * (I_mid.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hdiv_avg := div_le_div_of_nonneg_right havg (le_of_lt hImid_pos)
  rw [mul_div_cancel_left₀ _ (ne_of_gt hImid_pos), add_div, add_div,
    mul_div_cancel_left₀ _ (ne_of_gt hImid_pos)] at hdiv_avg
  linarith [hcs_mid, halg.2.1, hcut_amgm]

open Classical in
/-- Master return-probability and Dirichlet-energy inequality eq (17)! -/
theorem return_prob_dirichlet_eq17 {d l N A : ℕ} (hd : 3 ≤ d)
    (hA0 : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    {β q p J_star : ℝ} (hβ : 1 ≤ β) (hAβ : 16 * Real.exp 1 * (d : ℝ) * β ≤ (A : ℝ))
    (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hN : N17 d l A β ≤ N)
    (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d) (hJ0 : 0 ≤ J_star)
    (T : Finset (X d l)) (hT : T.Nonempty)
    (G : Exposure d l N → Prop)
    (hsparse : ∀ k ≤ N, ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ex ∈ univ.filter (fun ex => G ex ∧ S ⊆ expBlocked ex (k * K_edge d l)),
        expProb d l N (β / (N : ℝ)) q T ex ≤ p ^ S.card)
    (hJ_fwd : ∀ u : Fin N, N / 3 ≤ u.val → u.val ≤ 2 * N / 3 →
      ∑ ex : Exposure d l N, expProb d l N (β / (N : ℝ)) q T ex *
        (if G ex then ∑ e : X d l × Fin d,
          (∑ i ∈ T, torusDetourFlow d l A hd i (expBlocked ex (u.val * K_edge d l))
            (locMassFwd d l N A T (β / (N : ℝ)) i u ex) e) ^ 2 else 0) ≤ J_star)
    (hJ_bwd : ∀ u : Fin N, N / 3 ≤ u.val → u.val ≤ 2 * N / 3 →
      ∑ ex : Exposure d l N, expProb d l N (β / (N : ℝ)) q T ex *
        (if G ex then ∑ e : X d l × Fin d,
          (∑ i ∈ T, torusDetourFlow d l A hd i (expBlocked ex (u.val * K_edge d l))
            (locMassBwd d l N A T (β / (N : ℝ)) i u ex) e) ^ 2 else 0) ≤ J_star) :
    let p_sw := β / (N : ℝ)
    let r_T := (1 / (T.card : ℝ)) * ∑ i ∈ T, ∑ ω : SwitchCfg d l N,
      bernWeight d l N p_sw ω * (1 - q) ^ returnTimeTo (permOf d l N ω) T i
    let D_exp := ∑ ex : Exposure d l N,
      if hval : isValidExposure d l N T ex then
        let T_H := hardPinsInH0 T ex
        let M := expKernel ex hval p_sw
        let U : Matrix (H0 ex) (H0 ex) ℝ := (1 - q) • Mᵀ
        let η : H0 ex → ℝ := fun x => if x ∈ T_H then 1 else 0
        let D : Matrix (H0 ex) (H0 ex) ℝ := Matrix.diagonal (fun x => if x ∈ T_H then 0 else 1 - q)
        let g : H0 ex → ℝ := fun x => ((1 - D * M)⁻¹ *ᵥ η) x - η x
        expProb d l N p_sw q T ex * dirichletForm U g
      else 0
    let b_T : ℕ := T.sup (fun i => (T.filter (fun j => torusDist d (l + 3) i j ≤ A)).card)
    let Δ_A : ℝ := C10 d * ((A : ℝ) ^ d * p ^ (2 * d) + Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d)))
    let P_notG : ℝ := ∑ ex : Exposure d l N, if ¬ G ex then expProb d l N p_sw q T ex else 0
    r_T + D_exp / (2 * (T.card : ℝ)) ≤
      C17 d * (Δ_A + P_notG + (1 / 2 : ℝ) ^ A + (b_T : ℝ) * β ^ (-(d : ℝ) / 2) +
        J_star / ((T.card : ℝ) * β) + (T.card : ℝ) * ((V d l : ℝ)⁻¹ / q)) := by
  intro p_sw r_T D_exp b_T Δ_A P_notG
  have hN_nash : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
  have hN_err : Nat.ceil (500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (2 : ℝ) ^ A) + 100 ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN100 : 100 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_sw_nn : 0 ≤ p_sw := div_nonneg (by linarith) (le_of_lt hNpos)
  have hp_sw_le1 : p_sw ≤ 1 := by
    dsimp only [p_sw]; rw [div_le_one hNpos]
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by unfold N_nash at hN_nash; exact_mod_cast (show Nat.ceil β ≤ N by omega)
    linarith
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hN_small : 500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 / (N : ℝ) ≤ (1 / 2 : ℝ) ^ A := by
    have h1 : 500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (2 : ℝ) ^ A ≤ (N : ℝ) := by
      have hc := Nat.le_ceil (500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (2 : ℝ) ^ A)
      have h2 : (Nat.ceil (500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (2 : ℝ) ^ A) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show Nat.ceil (500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (2 : ℝ) ^ A) ≤ N by omega)
      linarith
    rw [div_le_iff₀ hNpos, div_pow, one_pow, one_div, inv_mul_eq_div,
      le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ A)]
    linarith
  have hquiet_err : 302 * ((d : ℝ) * (V d l : ℝ) * p_sw) ≤ (1 / 2 : ℝ) ^ A := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have h1 : (d : ℝ) * (V d l : ℝ) * β ≤ (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 := by
      have hdd : (d : ℝ) ≤ (d : ℝ) ^ 3 := le_self_pow₀ hd1 (by norm_num)
      have hbb : β ≤ β ^ 3 := le_self_pow₀ hβ (by norm_num)
      have hmul := mul_le_mul hdd hbb (by linarith) (by positivity)
      have hmulV := mul_le_mul_of_nonneg_right hmul (le_of_lt hVpos)
      linarith
    dsimp only [p_sw]
    rw [show (d : ℝ) * (V d l : ℝ) * (β / (N : ℝ)) = ((d : ℝ) * (V d l : ℝ) * β) / (N : ℝ) by ring]
    have h2 : 302 * (((d : ℝ) * (V d l : ℝ) * β) / (N : ℝ)) ≤
        500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 / (N : ℝ) := by
      rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ (le_of_lt hNpos)
      have hnn : 0 ≤ (d : ℝ) * (V d l : ℝ) * β := by positivity
      linarith
    exact h2.trans hN_small
  have heq6 := discrete_eq6 d l N T hp_sw_nn hp_sw_le1 hq0 hq1
  let DirTerm : ℝ := ∑ ex : Exposure d l N, if hval : isValidExposure d l N T ex then
    expProb d l N p_sw q T ex * dotProduct (((1 - q) • (expKernel ex hval p_sw)ᵀ) *ᵥ eq17_η T ex) (eq17_η T ex) else 0
  let FwdTerm : ℝ := ∑ ex : Exposure d l N, if hval : isValidExposure d l N T ex then
    expProb d l N p_sw q T ex * dotProduct (((1 - q) • (expKernel ex hval p_sw)ᵀ) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval) else 0
  let BwdTerm : ℝ := ∑ ex : Exposure d l N, if hval : isValidExposure d l N T ex then
    expProb d l N p_sw q T ex * dotProduct (((1 - q) • expKernel ex hval p_sw) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval) else 0
  have hD_eq : D_exp = eq17_Dexp N T p_sw q := rfl
  have hT_rT_eq : (T.card : ℝ) * r_T = DirTerm + FwdTerm + BwdTerm - D_exp := by
    have hmul : (T.card : ℝ) * r_T = ∑ i ∈ T, ∑ ω : SwitchCfg d l N,
        bernWeight d l N p_sw ω * (1 - q) ^ returnTimeTo (permOf d l N ω) T i := by
      dsimp only [r_T]; field_simp [ne_of_gt hTpos]
    rw [hmul, heq6, hD_eq]
    dsimp only [DirTerm, FwdTerm, BwdTerm, eq17_Dexp]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ex _
    by_cases hval : isValidExposure d l N T ex
    · simp only [hval, ↓reduceDIte]
      have hadd : dotProduct ((((1 - q) • (expKernel ex hval p_sw)ᵀ) +
            ((1 - q) • (expKernel ex hval p_sw)ᵀ)ᵀ) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval) =
          dotProduct (((1 - q) • (expKernel ex hval p_sw)ᵀ) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval) +
          dotProduct (((1 - q) • expKernel ex hval p_sw) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval) := by
        rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.add_mulVec, add_dotProduct]
      change expProb d l N p_sw q T ex *
        (dotProduct (((1 - q) • (expKernel ex hval p_sw)ᵀ) *ᵥ eq17_η T ex) (eq17_η T ex) +
         dotProduct ((((1 - q) • (expKernel ex hval p_sw)ᵀ) +
           ((1 - q) • (expKernel ex hval p_sw)ᵀ)ᵀ) *ᵥ eq17_η T ex) (eq17_g T p_sw q ex hval) -
         dirichletForm ((1 - q) • (expKernel ex hval p_sw)ᵀ) (eq17_g T p_sw q ex hval)) = _
      rw [hadd]; ring
    · simp [hval]
  have hDir_le : DirTerm ≤ (T.card : ℝ) * (100 * Δ_A + P_notG + (1 / 2 : ℝ) ^ A +
      100 * ((d : ℝ) * (V d l : ℝ) * p_sw) + C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2)) :=
    eq17_dirTerm_le hd hA0 hL hβ hAβ hq0 hq1 hN hp0 hp T G hsparse
  have hFwd : FwdTerm ≤
      (T.card : ℝ) * (101 * Δ_A + P_notG + (1 / 2 : ℝ) ^ A + 101 * ((d : ℝ) * (V d l : ℝ) * p_sw)) +
      48 * J_star / β + J_star / (2 * β) + (T.card : ℝ) * ((1 / 2 : ℝ) ^ A / 2) +
      2 * (C16 d) ^ 2 * (T.card : ℝ) ^ 2 * ((V d l : ℝ)⁻¹ / q) + D_exp / 4 := by
    simpa only [↓reduceIte, hD_eq] using
      eq17_crossTerm_le hd hA0 hL hβ hAβ hq0 hq1 hN hp0 hp hJ0 T hT G hsparse true (by simpa using hJ_fwd)
  have hBwd : BwdTerm ≤
      (T.card : ℝ) * (101 * Δ_A + P_notG + (1 / 2 : ℝ) ^ A + 101 * ((d : ℝ) * (V d l : ℝ) * p_sw)) +
      48 * J_star / β + J_star / (2 * β) + (T.card : ℝ) * ((1 / 2 : ℝ) ^ A / 2) +
      2 * (C16 d) ^ 2 * (T.card : ℝ) ^ 2 * ((V d l : ℝ)⁻¹ / q) + D_exp / 4 := by
    simpa only [Bool.false_eq_true, ↓reduceIte, hD_eq] using
      eq17_crossTerm_le hd hA0 hL hβ hAβ hq0 hq1 hN hp0 hp hJ0 T hT G hsparse false (by simpa using hJ_bwd)
  have hcomb : (T.card : ℝ) * r_T + D_exp / 2 ≤
      (T.card : ℝ) * (302 * Δ_A + 3 * P_notG + 5 * (1 / 2 : ℝ) ^ A + C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2)) +
      97 * J_star / β + 4 * (C16 d) ^ 2 * (T.card : ℝ) ^ 2 * ((V d l : ℝ)⁻¹ / q) := by
    have h302 : 100 * ((d : ℝ) * (V d l : ℝ) * p_sw) + 101 * ((d : ℝ) * (V d l : ℝ) * p_sw) +
        101 * ((d : ℝ) * (V d l : ℝ) * p_sw) ≤ (1 / 2 : ℝ) ^ A := by linarith
    have hmulT := mul_le_mul_of_nonneg_left h302 (le_of_lt hTpos)
    have hsum3 := add_le_add (add_le_add hDir_le hFwd) hBwd
    have halg : (T.card : ℝ) * (100 * Δ_A + P_notG + (1 / 2 : ℝ) ^ A +
        100 * ((d : ℝ) * (V d l : ℝ) * p_sw) + C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2)) +
        ((T.card : ℝ) * (101 * Δ_A + P_notG + (1 / 2 : ℝ) ^ A + 101 * ((d : ℝ) * (V d l : ℝ) * p_sw)) +
          48 * J_star / β + J_star / (2 * β) + (T.card : ℝ) * ((1 / 2 : ℝ) ^ A / 2) +
          2 * (C16 d) ^ 2 * (T.card : ℝ) ^ 2 * ((V d l : ℝ)⁻¹ / q) + D_exp / 4) +
        ((T.card : ℝ) * (101 * Δ_A + P_notG + (1 / 2 : ℝ) ^ A + 101 * ((d : ℝ) * (V d l : ℝ) * p_sw)) +
          48 * J_star / β + J_star / (2 * β) + (T.card : ℝ) * ((1 / 2 : ℝ) ^ A / 2) +
          2 * (C16 d) ^ 2 * (T.card : ℝ) ^ 2 * ((V d l : ℝ)⁻¹ / q) + D_exp / 4) - D_exp / 2 =
        (T.card : ℝ) * (302 * Δ_A + 3 * P_notG + 5 * (1 / 2 : ℝ) ^ A + C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2)) +
        97 * J_star / β + 4 * (C16 d) ^ 2 * (T.card : ℝ) ^ 2 * ((V d l : ℝ)⁻¹ / q) +
        ((T.card : ℝ) * (100 * ((d : ℝ) * (V d l : ℝ) * p_sw) + 101 * ((d : ℝ) * (V d l : ℝ) * p_sw) +
          101 * ((d : ℝ) * (V d l : ℝ) * p_sw)) - (T.card : ℝ) * (1 / 2 : ℝ) ^ A) := by ring
    linarith
  have hdivT : r_T + D_exp / (2 * (T.card : ℝ)) ≤
      302 * Δ_A + 3 * P_notG + 5 * (1 / 2 : ℝ) ^ A + C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2) +
      97 * (J_star / ((T.card : ℝ) * β)) + 4 * (C16 d) ^ 2 * ((T.card : ℝ) * ((V d l : ℝ)⁻¹ / q)) := by
    have h1 := div_le_div_of_nonneg_right hcomb (le_of_lt hTpos)
    have hlhs : ((T.card : ℝ) * r_T + D_exp / 2) / (T.card : ℝ) = r_T + D_exp / (2 * (T.card : ℝ)) := by
      field_simp [ne_of_gt hTpos]
    have hrhs : ((T.card : ℝ) * (302 * Δ_A + 3 * P_notG + 5 * (1 / 2 : ℝ) ^ A + C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2)) +
        97 * J_star / β + 4 * (C16 d) ^ 2 * (T.card : ℝ) ^ 2 * ((V d l : ℝ)⁻¹ / q)) / (T.card : ℝ) =
        302 * Δ_A + 3 * P_notG + 5 * (1 / 2 : ℝ) ^ A + C_pt d * (b_T : ℝ) * β ^ (-(d : ℝ) / 2) +
        97 * (J_star / ((T.card : ℝ) * β)) + 4 * (C16 d) ^ 2 * ((T.card : ℝ) * ((V d l : ℝ)⁻¹ / q)) := by
      field_simp [ne_of_gt hTpos]
    rw [hlhs, hrhs] at h1; exact h1
  have hC1 : 305 + C_pt d ≤ C17 d := le_max_left _ _
  have hC2 : 100 ≤ C17 d := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3 : 4 * (C16 d) ^ 2 ≤ C17 d := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCpt_nn : 0 ≤ C_pt d := le_trans zero_le_one (C_pt_ge_one hd)
  have hΔ_nn : 0 ≤ Δ_A := by
    dsimp only [Δ_A]; have := C10_pos (by omega : 1 ≤ d); positivity
  have hPG_nn : 0 ≤ P_notG := Finset.sum_nonneg fun ex _ => by
    by_cases hG : G ex
    · simp only [hG, not_true_eq_false, ↓reduceIte, le_rfl]
    · simp only [hG, not_false_eq_true, ↓reduceIte]
      exact expProb_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1 T ex
  have hhalf_nn : 0 ≤ (1 / 2 : ℝ) ^ A := by positivity
  have hbT_nn : 0 ≤ (b_T : ℝ) * β ^ (-(d : ℝ) / 2) := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)
  have hJ_nn : 0 ≤ J_star / ((T.card : ℝ) * β) := by positivity
  have hq_nn : 0 ≤ (T.card : ℝ) * ((V d l : ℝ)⁻¹ / q) := by positivity
  have hm1 := mul_le_mul_of_nonneg_right (show (302 : ℝ) ≤ C17 d by linarith) hΔ_nn
  have hm2 := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ C17 d by linarith) hPG_nn
  have hm3 := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ C17 d by linarith) hhalf_nn
  have hm4 := mul_le_mul_of_nonneg_right (show C_pt d ≤ C17 d by linarith) hbT_nn
  have hm5 := mul_le_mul_of_nonneg_right (show (97 : ℝ) ≤ C17 d by linarith) hJ_nn
  have hm6 := mul_le_mul_of_nonneg_right hC3 hq_nn
  linarith

open Classical in
/-- Master return-probability inequality eq (17) (dropping the nonnegative Dirichlet term on LHS). -/
theorem return_prob_eq17 {d l N A : ℕ} (hd : 3 ≤ d)
    (hA0 : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    {β q p J_star : ℝ} (hβ : 1 ≤ β) (hAβ : 16 * Real.exp 1 * (d : ℝ) * β ≤ (A : ℝ))
    (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hN : N17 d l A β ≤ N)
    (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d) (hJ0 : 0 ≤ J_star)
    (T : Finset (X d l)) (hT : T.Nonempty)
    (G : Exposure d l N → Prop)
    (hsparse : ∀ k ≤ N, ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ex ∈ univ.filter (fun ex => G ex ∧ S ⊆ expBlocked ex (k * K_edge d l)),
        expProb d l N (β / (N : ℝ)) q T ex ≤ p ^ S.card)
    (hJ_fwd : ∀ u : Fin N, N / 3 ≤ u.val → u.val ≤ 2 * N / 3 →
      ∑ ex : Exposure d l N, expProb d l N (β / (N : ℝ)) q T ex *
        (if G ex then ∑ e : X d l × Fin d,
          (∑ i ∈ T, torusDetourFlow d l A hd i (expBlocked ex (u.val * K_edge d l))
            (locMassFwd d l N A T (β / (N : ℝ)) i u ex) e) ^ 2 else 0) ≤ J_star)
    (hJ_bwd : ∀ u : Fin N, N / 3 ≤ u.val → u.val ≤ 2 * N / 3 →
      ∑ ex : Exposure d l N, expProb d l N (β / (N : ℝ)) q T ex *
        (if G ex then ∑ e : X d l × Fin d,
          (∑ i ∈ T, torusDetourFlow d l A hd i (expBlocked ex (u.val * K_edge d l))
            (locMassBwd d l N A T (β / (N : ℝ)) i u ex) e) ^ 2 else 0) ≤ J_star) :
    let p_sw := β / (N : ℝ)
    let r_T := (1 / (T.card : ℝ)) * ∑ i ∈ T, ∑ ω : SwitchCfg d l N,
      bernWeight d l N p_sw ω * (1 - q) ^ returnTimeTo (permOf d l N ω) T i
    let b_T : ℕ := T.sup (fun i => (T.filter (fun j => torusDist d (l + 3) i j ≤ A)).card)
    let Δ_A : ℝ := C10 d * ((A : ℝ) ^ d * p ^ (2 * d) + Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d)))
    let P_notG : ℝ := ∑ ex : Exposure d l N, if ¬ G ex then expProb d l N p_sw q T ex else 0
    r_T ≤
      C17 d * (Δ_A + P_notG + (1 / 2 : ℝ) ^ A + (b_T : ℝ) * β ^ (-(d : ℝ) / 2) +
        J_star / ((T.card : ℝ) * β) + (T.card : ℝ) * ((V d l : ℝ)⁻¹ / q)) := by
  have h := return_prob_dirichlet_eq17 hd hA0 hL hβ hAβ hq0 hq1 hN hp0 hp hJ0 T hT G hsparse hJ_fwd hJ_bwd
  dsimp only at h ⊢
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
    unfold N_nash at this; exact Nat.cast_pos.mpr (by omega)
  have hp_sw_nn : 0 ≤ β / (N : ℝ) := div_nonneg (by linarith) (le_of_lt hNpos)
  have hp_sw_le1 : β / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
    have h3 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by unfold N_nash at h2; exact_mod_cast (show Nat.ceil β ≤ N by omega)
    linarith
  have hD_nn : 0 ≤ eq17_Dexp N T (β / (N : ℝ)) q := by
    apply Finset.sum_nonneg; intro ex _
    by_cases hval : isValidExposure d l N T ex
    · simp only [hval, ↓reduceDIte]
      exact mul_nonneg (expProb_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1 T ex)
        (le_trans (mul_nonneg (le_of_lt hq0) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (eq17_D_coerc hp_sw_nn hp_sw_le1 hq1 ex hval))
    · simp only [hval, ↓reduceDIte, le_rfl]
  have hdiv_nn : 0 ≤ eq17_Dexp N T (β / (N : ℝ)) q / (2 * (T.card : ℝ)) :=
    div_nonneg hD_nn (by positivity)
  have h' : _ + eq17_Dexp N T (β / (N : ℝ)) q / (2 * (T.card : ℝ)) ≤ _ := h
  linarith

open Classical in
/-- Sparse specialization of eq (17): when `IsSparseTorus d l (M0_sp d) α_sp T`, plug in
`J_star = C16s d * T.card * A ^ α_sp` via `DetourFlowPairing.sparse_total_flow_energy`! -/
theorem sparse_return_prob_eq17 {d l N A : ℕ} (hd : 3 ≤ d)
    (hA0 : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    {β q p : ℝ} (hβ : 1 ≤ β) (hAβ : 16 * Real.exp 1 * (d : ℝ) * β ≤ (A : ℝ))
    (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hN : N17 d l A β ≤ N)
    (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d)
    (T : Finset (X d l)) (hT : T.Nonempty) (hTsp : IsSparseTorus d l (M0_sp d) α_sp T)
    (G : Exposure d l N → Prop)
    (hsparse : ∀ k ≤ N, ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ex ∈ univ.filter (fun ex => G ex ∧ S ⊆ expBlocked ex (k * K_edge d l)),
        expProb d l N (β / (N : ℝ)) q T ex ≤ p ^ S.card) :
    let p_sw := β / (N : ℝ)
    let r_T := (1 / (T.card : ℝ)) * ∑ i ∈ T, ∑ ω : SwitchCfg d l N,
      bernWeight d l N p_sw ω * (1 - q) ^ returnTimeTo (permOf d l N ω) T i
    let b_T : ℕ := T.sup (fun i => (T.filter (fun j => torusDist d (l + 3) i j ≤ A)).card)
    let Δ_A : ℝ := C10 d * ((A : ℝ) ^ d * p ^ (2 * d) + Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d)))
    let P_notG : ℝ := ∑ ex : Exposure d l N, if ¬ G ex then expProb d l N p_sw q T ex else 0
    r_T ≤
      C17 d * (Δ_A + P_notG + (1 / 2 : ℝ) ^ A + (b_T : ℝ) * β ^ (-(d : ℝ) / 2) +
        C16s d * (A : ℝ) ^ α_sp / β + (T.card : ℝ) * ((V d l : ℝ)⁻¹ / q)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
    unfold N_nash at this; exact Nat.cast_pos.mpr (by omega)
  have hp_sw_nn : 0 ≤ β / (N : ℝ) := div_nonneg (by linarith) (le_of_lt hNpos)
  have hp_sw_le1 : β / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
    have h3 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by unfold N_nash at h2; exact_mod_cast (show Nat.ceil β ≤ N by omega)
    linarith
  have hJ0 : 0 ≤ C16s d * (T.card : ℝ) * (A : ℝ) ^ α_sp :=
    mul_nonneg (mul_nonneg (le_of_lt (C16s_pos hd)) (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h17 := return_prob_eq17 hd hA0 hL hβ hAβ hq0 hq1 hN hp0 hp hJ0 T hT G hsparse
    (fun u _ _ => sparse_total_flow_energy hd hA0 hL (expProb d l N (β / (N : ℝ)) q T)
      (expProb_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1 T)
      (sum_expProb_eq_one d l N (β / (N : ℝ)) q T) G (fun ex => expBlocked ex (u.val * K_edge d l))
      hp0 hp (hsparse u.val (le_of_lt u.isLt)) T hTsp
      (fun i ex => locMassFwd d l N A T (β / (N : ℝ)) i u ex)
      (fun i _ ex z => locMassFwd_nonneg hp_sw_nn hp_sw_le1 i u ex z)
      (fun i _ ex => locMassFwd_sum_le_one hp_sw_nn hp_sw_le1 i u ex))
    (fun u _ _ => sparse_total_flow_energy hd hA0 hL (expProb d l N (β / (N : ℝ)) q T)
      (expProb_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq0) hq1 T)
      (sum_expProb_eq_one d l N (β / (N : ℝ)) q T) G (fun ex => expBlocked ex (u.val * K_edge d l))
      hp0 hp (hsparse u.val (le_of_lt u.isLt)) T hTsp
      (fun i ex => locMassBwd d l N A T (β / (N : ℝ)) i u ex)
      (fun i _ ex z => locMassBwd_nonneg hp_sw_nn hp_sw_le1 i u ex z)
      (fun i _ ex => locMassBwd_sum_le_one hp_sw_nn hp_sw_le1 i u ex))
  have hTne : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT.card_pos)
  have hcancel : C16s d * (T.card : ℝ) * (A : ℝ) ^ α_sp / ((T.card : ℝ) * β) =
      C16s d * (A : ℝ) ^ α_sp / β := by
    field_simp [hTne, show β ≠ 0 by linarith]
  simpa only [hcancel] using h17


end Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrapBase
