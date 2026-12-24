import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.BernsteinChernoff
import Conjectures.Erdos.P585.Sec6PathCoverHelpers
import Conjectures.Erdos.P585.CyclesSwitches
import Conjectures.Erdos.P585.Lemma61
import Conjectures.Erdos.P585.Lemma62Base
import Conjectures.Erdos.P585.Lemma62Records
import Conjectures.Erdos.P585.Lemma62Chunks

/-!
# Section 6 Lemma 6.2: Path Covers (i) and (ii)

Formalizes Lemma 6.2 of Xiaolin Wang and Guangmiao Yu (`2612.05410v1`, Section 6, pp. 12-13),
proving `lemma62_of_lemma61 : Lemma61Hyp → Spec.Prop_Lemma62` completely unconditionally,
building on `Lemma62Base`, `Lemma62Records`, and `Lemma62Chunks`:
- Parameter threshold arithmetic for `u, K, ℓ, t₁, t₂, h_cut, L₁, L₂`.
- Assembly of Part (i) (`lemma62_part1`) and Part (ii) (`lemma62_part2`) into `lemma62_of_lemma61`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators

/-! ## Section 1: Section 6 Parameter Threshold Arithmetic -/

private lemma exp_two_gt_two : (2 : ℝ) < Real.exp 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith

private lemma two_mul_exp_sub_sq_lt_one {T : ℝ} (hT : 2 ≤ T) :
    2 * Real.exp T * Real.exp (- T ^ 2) < 1 := by
  have hle : T - T ^ 2 ≤ -2 := by nlinarith
  have h1 : Real.exp (T - T ^ 2) ≤ Real.exp (-2) := Real.exp_le_exp.mpr hle
  have h2 : 2 * Real.exp (-2 : ℝ) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 2)]
    exact exp_two_gt_two
  have hrew : 2 * Real.exp T * Real.exp (- T ^ 2) = 2 * Real.exp (T - T ^ 2) := by
    rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  linarith

private lemma sec6_u_bounds {d : ℕ} {T : ℝ} (hd : 100 ≤ d) (hT_d : (d : ℝ) ^ 2 ≤ T) :
    20000 ≤ Spec.sec6_u d T ∧
    (Spec.sec6_u d T : ℝ) ≤ 20000 * (Real.log T / Real.log (d : ℝ)) ∧
    T ^ 2 ≤ (Spec.sec6_K d T : ℝ) := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT_d
  have hlogT_ge : 2 * Real.log (d : ℝ) ≤ Real.log T := by
    have := Real.log_le_log (by positivity) hT_d
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hratio_ge : 2 ≤ Real.log T / Real.log (d : ℝ) := by
    rw [le_div_iff₀ hlogd_pos]; linarith
  have hu_ge_real : (20000 : ℝ) ≤ (10000 : ℝ) * (Real.log T / Real.log (d : ℝ)) := by linarith
  have hu_ge : 20000 ≤ Spec.sec6_u d T := by
    unfold Spec.sec6_u
    exact Nat.le_ceil _ |>.trans' (by exact_mod_cast hu_ge_real) |> fun h => by
      exact_mod_cast h
  have hu_le : (Spec.sec6_u d T : ℝ) ≤ 20000 * (Real.log T / Real.log (d : ℝ)) := by
    have hlt : (Spec.sec6_u d T : ℝ) < (10000 : ℝ) * (Real.log T / Real.log (d : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hK_ge : T ^ 2 ≤ (Spec.sec6_K d T : ℝ) := by
    have hceil : (10000 : ℝ) * (Real.log T / Real.log (d : ℝ)) ≤ (Spec.sec6_u d T : ℝ) :=
      Nat.le_ceil _
    have hlogK : 2 * Real.log T ≤ (Spec.sec6_u d T : ℝ) * Real.log (d : ℝ) := by
      have h1 : 10000 * Real.log T ≤ (Spec.sec6_u d T : ℝ) * Real.log (d : ℝ) := by
        have := (div_le_iff₀ hlogd_pos).mp (by linarith : Real.log T / Real.log (d : ℝ) ≤
          (Spec.sec6_u d T : ℝ) / 10000)
        linarith
      have hlogT_nn : 0 ≤ Real.log T := by linarith
      linarith
    have hexp := Real.exp_le_exp.mpr hlogK
    have hL : Real.exp (2 * Real.log T) = T ^ 2 := by
      rw [show (2 : ℝ) * Real.log T = ((2 : ℕ) : ℝ) * Real.log T by norm_num,
        ← Real.log_pow, Real.exp_log (pow_pos hT_pos 2)]
    have hR : Real.exp ((Spec.sec6_u d T : ℝ) * Real.log (d : ℝ)) = (Spec.sec6_K d T : ℝ) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hd_pos _)]
      unfold Spec.sec6_K; rw [Nat.cast_pow]
    rwa [hL, hR] at hexp
  exact ⟨hu_ge, hu_le, hK_ge⟩

private lemma sec6_q_rec_le {d : ℕ} {T C_part : ℝ} {L_len : ℕ}
    (hd : 100 ≤ d) (hC_pos : 0 < C_part) (hC_sq : C_part ^ 2 ≤ (d : ℝ))
    (hu_pos : 1 ≤ Spec.sec6_u d T) (hL_pos : 1 ≤ L_len)
    (hL_le : L_len ≤ d ^ Spec.sec6_t2 d T) :
    ((4 * L_len + 1 : ℕ) : ℝ) ^ 2 *
      (2 * ((3 * d : ℕ) : ℝ) ^ (40 * Spec.sec6_ell d T)) *
      (C_part / (d : ℝ)) ^ (1000 * Spec.sec6_t2 d T) ≤
      (d : ℝ) ^ (-(50 * Spec.sec6_t2 d T : ℤ)) := by
  let t₂ := Spec.sec6_t2 d T
  let ℓ := Spec.sec6_ell d T
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have ht2_ge : 80 * ℓ + 10 ≤ t₂ := by
    dsimp only [t₂, ℓ, Spec.sec6_t2, Spec.sec6_t1, Spec.sec6_ell]; omega
  have h1 : (4 * L_len + 1) ^ 2 ≤ d ^ (2 * t₂ + 2) := by
    have h4 : 4 * L_len + 1 ≤ d ^ (t₂ + 1) := by
      calc
        4 * L_len + 1 ≤ 5 * L_len := by omega
        _ ≤ d * d ^ t₂ := Nat.mul_le_mul (by omega) hL_le
        _ = d ^ (t₂ + 1) := by rw [pow_succ']
    calc
      (4 * L_len + 1) ^ 2 ≤ (d ^ (t₂ + 1)) ^ 2 := Nat.pow_le_pow_left h4 2
      _ = d ^ (2 * t₂ + 2) := by rw [← pow_mul]; congr 1; ring
  have h2 : 2 * (3 * d) ^ (40 * ℓ) ≤ d ^ t₂ := by
    have h3 : 3 * d ≤ d ^ 2 := by nlinarith
    calc
      2 * (3 * d) ^ (40 * ℓ) ≤ d * (d ^ 2) ^ (40 * ℓ) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h3 _)
      _ = d ^ (80 * ℓ + 1) := by rw [← pow_mul, ← pow_succ']; congr 1; ring
      _ ≤ d ^ t₂ := Nat.pow_le_pow_right (by omega) (by omega)
  have hpref_nat : (4 * L_len + 1) ^ 2 * (2 * (3 * d) ^ (40 * ℓ)) ≤ d ^ (4 * t₂) := by
    calc
      (4 * L_len + 1) ^ 2 * (2 * (3 * d) ^ (40 * ℓ))
          ≤ d ^ (2 * t₂ + 2) * d ^ t₂ := Nat.mul_le_mul h1 h2
      _ = d ^ (3 * t₂ + 2) := by rw [← pow_add]; congr 1; ring
      _ ≤ d ^ (4 * t₂) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpref : ((4 * L_len + 1 : ℕ) : ℝ) ^ 2 * (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) ≤
      (d : ℝ) ^ (4 * t₂) := by
    exact_mod_cast hpref_nat
  have hexp : (C_part / (d : ℝ)) ^ (1000 * t₂) ≤ (d : ℝ) ^ (-(500 * t₂ : ℤ)) := by
    have hsq : (C_part / (d : ℝ)) ^ 2 ≤ (d : ℝ) ^ (-1 : ℤ) := by
      rw [div_pow, zpow_neg_one, div_le_iff₀ (pow_pos hd_pos 2)]
      have hmul : (d : ℝ)⁻¹ * (d : ℝ) ^ 2 = (d : ℝ) := by
        rw [sq, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hd_pos), one_mul]
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hsq (500 * t₂)
    have hL : ((C_part / (d : ℝ)) ^ 2) ^ (500 * t₂) = (C_part / (d : ℝ)) ^ (1000 * t₂) := by
      rw [← pow_mul]; congr 1; ring
    have hR : ((d : ℝ) ^ (-1 : ℤ)) ^ (500 * t₂) = (d : ℝ) ^ (-(500 * t₂ : ℤ)) := by
      rw [← zpow_natCast ((d : ℝ) ^ (-1 : ℤ)), ← zpow_mul]; congr 1; push_cast; ring
    rwa [hL, hR] at hpow
  calc
    ((4 * L_len + 1 : ℕ) : ℝ) ^ 2 * (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) *
        (C_part / (d : ℝ)) ^ (1000 * t₂)
        ≤ (d : ℝ) ^ (4 * t₂) * (d : ℝ) ^ (-(500 * t₂ : ℤ)) :=
          mul_le_mul hpref hexp (by positivity) (by positivity)
    _ = (d : ℝ) ^ ((4 * t₂ : ℤ) + -(500 * t₂ : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hd_pos)]; push_cast; rfl
    _ ≤ (d : ℝ) ^ (-(50 * t₂ : ℤ)) := by
          exact zpow_le_zpow_right₀ hd_ge1 (by omega)

private lemma sec6_forced_union_lt_one {d s : ℕ} {T : ℝ} {card_ι : ℕ}
    (hd : 100 ≤ d) (hT : 2 ≤ T) (hu_pos : 1 ≤ Spec.sec6_u d T)
    (hs_ge : T ^ 2 ≤ (s : ℝ)) (hcard : (card_ι : ℝ) ≤ 2 * Real.exp T) :
    (card_ι : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * (d : ℝ) ^ (-(25 * Spec.sec6_t2 d T : ℤ))) ^ s < 1 := by
  let t₂ := Spec.sec6_t2 d T
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have ht2_ge : 1 ≤ t₂ := by dsimp only [t₂, Spec.sec6_t2, Spec.sec6_t1]; omega
  have hbase : ((2 * d + 1 : ℕ) : ℝ) * (d : ℝ) ^ (-(25 * t₂ : ℤ)) ≤ Real.exp (-1) := by
    have h2d : ((2 * d + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ (2 : ℤ) := by
      have : 2 * d + 1 ≤ d ^ 2 := by nlinarith
      exact_mod_cast this
    have hexp1 : Real.exp 1 ≤ (d : ℝ) := by
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hd100 : (100 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    calc
      ((2 * d + 1 : ℕ) : ℝ) * (d : ℝ) ^ (-(25 * t₂ : ℤ))
          ≤ (d : ℝ) ^ (2 : ℤ) * (d : ℝ) ^ (-(25 * t₂ : ℤ)) :=
            mul_le_mul_of_nonneg_right h2d (by positivity)
      _ = (d : ℝ) ^ ((2 : ℤ) + -(25 * t₂ : ℤ)) := (zpow_add₀ (ne_of_gt hd_pos) _ _).symm
      _ ≤ (d : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hd_ge1 (by omega)
      _ = (d : ℝ)⁻¹ := zpow_neg_one _
      _ ≤ (Real.exp 1)⁻¹ := (inv_le_inv₀ hd_pos (Real.exp_pos 1)).mpr hexp1
      _ = Real.exp (-1) := (Real.exp_neg 1).symm
  have hpow : (((2 * d + 1 : ℕ) : ℝ) * (d : ℝ) ^ (-(25 * t₂ : ℤ))) ^ s ≤ Real.exp (- T ^ 2) := by
    calc
      (((2 * d + 1 : ℕ) : ℝ) * (d : ℝ) ^ (-(25 * t₂ : ℤ))) ^ s
          ≤ (Real.exp (-1)) ^ s := pow_le_pow_left₀ (by positivity) hbase s
      _ = Real.exp (-(s : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (- T ^ 2) := Real.exp_le_exp.mpr (by linarith)
  calc
    (card_ι : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * (d : ℝ) ^ (-(25 * t₂ : ℤ))) ^ s
        ≤ (2 * Real.exp T) * Real.exp (- T ^ 2) :=
          mul_le_mul hcard hpow (by positivity) (by positivity)
    _ < 1 := two_mul_exp_sub_sq_lt_one hT

/-! ## Section 4: Proof of Lemma 6.2 (`lemma62_of_lemma61`) -/

private lemma sum_image_le_sum {α β : Type*} [DecidableEq β]
    {s : Finset α} {g : α → β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

private lemma sum_biUnion_pairNeighborhood_le {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {L : Set V} {U : Finset V}
    {M : SimpleGraph U} [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M)
    {ω : V → ℝ} (hω : ∀ v, 0 ≤ ω v) (S : Finset (LPair L U)) :
    ∑ y ∈ S.biUnion (pairNeighborhood H M hM), ω y ≤ ∑ p ∈ S, pairWeight H M hM ω p := by
  classical
  unfold pairWeight
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu : ∑ y ∈ pairNeighborhood H M hM a ∪ S.biUnion (pairNeighborhood H M hM), ω y ≤
        ∑ y ∈ pairNeighborhood H M hM a, ω y +
          ∑ y ∈ S.biUnion (pairNeighborhood H M hM), ω y := by
      rw [← Finset.sum_union_inter]
      have hnn : 0 ≤ ∑ y ∈ pairNeighborhood H M hM a ∩ S.biUnion (pairNeighborhood H M hM), ω y :=
        Finset.sum_nonneg (fun y _ => hω y)
      linarith
    linarith

private lemma endSet_keepGraph_subset_forced_opt {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {L R : Set V} [DecidablePred (· ∈ L)]
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hdisj : Spec.EdgeDisjoint M F)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    (Forced CutOpt : Finset (LPair L U))
    [DecidableRel (keepGraph hbip M F hMsub hFsub hM hF (Forced ∪ CutOpt)).Adj] :
    (Spec.endSet (keepGraph hbip M F hMsub hFsub hM hF (Forced ∪ CutOpt))).map
        ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      Forced.biUnion (pairNeighborhood H M hM) ∪
        CutOpt.biUnion (cutEdgeVerts hbip M F hMsub hFsub hM hF) := by
  intro v hv
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hv
  rcases hv with ⟨z, hz, rfl⟩
  rw [mem_endSet_keepGraph_iff hbip M F hMsub hFsub hdisj hM hF (Forced ∪ CutOpt)] at hz
  rcases hz with ⟨p, hpCut, rfl | rfl⟩
  · rcases Finset.mem_union.mp hpCut with hpF | hpO
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨p, hpF, by simp [pairNeighborhood, pairVerts]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, hpO, by simp [cutEdgeVerts]⟩)
  · rcases Finset.mem_union.mp hpCut with hpF | hpO
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨p, hpF, cutEdgeVerts_subset_pairNeighborhood hbip M F hMsub hFsub hM hF p
          (by simp [cutEdgeVerts])⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, hpO, by simp [cutEdgeVerts]⟩)

open Classical in
/-- Part (i) of Lemma 6.2: base path cover with component size `≤ K^9`, single-interval
property in `20 ℓ`-balls, and `β_ℓ(endSet) ≤ K^{-7}`. -/
private theorem lemma62_part1 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (U : Finset V) (M J : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel J.Adj]
    {d : ℕ} {T C_part : ℝ}
    (hbip : BipartiteParts H L R)
    (hMsub : M ≤ Spec.induceFinset H U) (hJsub : J ≤ Spec.induceFinset H U)
    (hdisjMJ : Spec.EdgeDisjoint M J) (hM : Spec.IsPerfectMatching M)
    (hd_222 : 2 ^ 22 ≤ d) (hC_pos : 0 < C_part) (hC_sq : C_part ^ 2 ≤ (d : ℝ))
    (hT_ge2 : 2 ≤ T) (hcardV : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hu_ge : 20000 ≤ Spec.sec6_u d T) (hK_ge_T2 : T ^ 2 ≤ (Spec.sec6_K d T : ℝ))
    (hgirth_4h : Spec.girthGt H (4 * (1000 * Spec.sec6_t2 d T)))
    (hdeg_bounds : ∀ x : V, (d : ℝ) / 2 ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ 2 * (d : ℝ))
    (μ : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F} → ℝ)
    (hμ_nn : ∀ F, 0 ≤ μ F) (hμ_sum : ∑ F, μ F = 1)
    (h61_cond : ∀ (F₀ : SimpleGraph U) [DecidableRel F₀.Adj],
      F₀ ≤ J →
      (∀ x : U, F₀.degree x ≤ 1) →
      (∃ F : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F}, F₀ ≤ F.1) →
      (∀ (x : V) (l : ℕ), 1 ≤ l → l ≤ Spec.sec6_u d T →
        (((Finset.univ.filter (fun z : U => F₀.degree z = 1)).map
            ⟨Subtype.val, Subtype.val_injective⟩) ∩
          Spec.ballFinset H x l).card ≤ 10 * (2 * l + 1)) →
      ∀ (a b : U), J.Adj a b → F₀.degree a = 0 → F₀.degree b = 0 →
        (∑ F ∈ Finset.univ.filter (fun F => F₀ ≤ F.1 ∧ F.1.Adj a b), μ F) ≤
          (C_part / (d : ℝ)) *
            (∑ F ∈ Finset.univ.filter (fun F => F₀ ≤ F.1), μ F)) :
    ∃ (F : SimpleGraph U) (_ : DecidableRel F.Adj),
      M ≤ F ∧ F ≤ M ⊔ J ∧ Spec.IsLinearForest F ∧
      (∀ x : U, (Finset.univ.filter (fun y : U => F.Reachable x y)).card ≤
        (Spec.sec6_K d T) ^ 9) ∧
      (∀ (x : V) (u v : U),
        u.1 ∈ Spec.ballFinset H x (20 * Spec.sec6_ell d T) →
        v.1 ∈ Spec.ballFinset H x (20 * Spec.sec6_ell d T) →
        F.Reachable u v →
        ∀ (p : F.Walk u v), p.IsPath →
          ∀ w ∈ p.support, w.1 ∈ Spec.ballFinset H x (20 * Spec.sec6_ell d T)) ∧
      Spec.rwMassLe H (Spec.sec6_ell d T) ((Spec.endSet F).map ⟨Subtype.val, Subtype.val_injective⟩)
        (((Spec.sec6_K d T : ℝ)) ^ (-7 : ℤ)) := by
  let u := Spec.sec6_u d T
  let K := Spec.sec6_K d T
  let ℓ := Spec.sec6_ell d T
  let t₁ := Spec.sec6_t1 d T
  let t₂ := Spec.sec6_t2 d T
  let h_cut := 1000 * t₂
  let s := Nat.ceil (T ^ 2)
  have hd_100 : 100 ≤ d := le_trans (by norm_num) hd_222
  have hu_pos : 1 ≤ u := by omega
  have hu_hcut : u + 1 ≤ h_cut := by dsimp only [h_cut, t₂, t₁, Spec.sec6_t2, Spec.sec6_t1]; omega
  have h2u_40ell : 2 * u ≤ 40 * ℓ := by dsimp only [ℓ, Spec.sec6_ell]; omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hK_ge_d : d ≤ K := by
    dsimp only [K, Spec.sec6_K]
    exact le_trans (by simp) (Nat.pow_le_pow_right (by omega) hu_pos)
  have hK_ge_100 : 100 ≤ K := le_trans hd_100 hK_ge_d
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hs_ge : T ^ 2 ≤ (s : ℝ) := Nat.le_ceil _
  have hs_le : (s : ℝ) ≤ 2 * (K : ℝ) := by
    have hlt : (s : ℝ) < T ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ T ^ 2 := by nlinarith
    linarith
  have hgirth_2h : Spec.girthGt H (2 * h_cut) :=
    fun a c hc => lt_of_le_of_lt (by omega) (hgirth_4h a c hc)
  have hgirth_int : Spec.girthGt H (2 * h_cut + 40 * ℓ + 10) :=
    fun a c hc => lt_of_le_of_lt (by
      dsimp only [h_cut, t₂, t₁, ℓ, Spec.sec6_t2, Spec.sec6_t1, Spec.sec6_ell]; omega)
      (hgirth_4h a c hc)
  have hgirth_4ell : Spec.girthGt H (4 * ℓ) :=
    fun a c hc => lt_of_le_of_lt (by
      dsimp only [h_cut, t₂, t₁, ℓ, Spec.sec6_t2, Spec.sec6_t1, Spec.sec6_ell]; omega)
      (hgirth_4h a c hc)
  have hdegH_le : ∀ x : V, H.degree x ≤ 2 * d := fun x => by exact_mod_cast (hdeg_bounds x).2
  have hdegH_pos : ∀ x : V, 0 < H.degree x := fun x => by
    have h1 := (hdeg_bounds x).1
    have h2 : (1 : ℝ) ≤ (d : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
      linarith
    exact Nat.cast_pos.mp (by linarith : (0 : ℝ) < (H.degree x : ℝ))
  let p_half : ℝ := (d : ℝ) ^ (-(50 * t₂ : ℤ))
  let p_quarter : ℝ := (d : ℝ) ^ (-(25 * t₂ : ℤ))
  have hp_q_pos : 0 < p_quarter := zpow_pos hd_pos _
  have hp_rel : p_half ≤ p_quarter ^ 2 := by
    dsimp only [p_half, p_quarter]
    rw [← zpow_natCast ((d : ℝ) ^ (-(25 * t₂ : ℤ))), ← zpow_mul]
    exact le_of_eq (congrArg _ (by push_cast; ring))
  let L₁ : ℕ := K ^ 8
  have hL₁_pos : 1 ≤ L₁ := Nat.one_le_pow 8 K (by omega)
  have hL₁_le_dt2 : L₁ ≤ d ^ t₂ := by
    dsimp only [L₁, K, t₂, t₁, Spec.sec6_K, Spec.sec6_t2, Spec.sec6_t1]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hq_rec1 := sec6_q_rec_le hd_100 hC_pos hC_sq hu_pos hL₁_pos hL₁_le_dt2
  have hexcl1 : (2 * s * (4 * L₁ + 1) ^ 2 * (3 * d) ^ (2 * u) * (4 * d + 2) : ℝ) ≤
      (K : ℝ) ^ 24 := by
    have h1 : (2 * (s : ℝ)) ≤ 4 * (K : ℝ) := by linarith
    have h2 : ((4 * L₁ + 1 : ℕ) : ℝ) ^ 2 ≤ (K : ℝ) ^ 17 := by
      have hnat : (4 * L₁ + 1) ^ 2 ≤ K ^ 17 := by
        have h5 : 4 * L₁ + 1 ≤ 5 * K ^ 8 := by dsimp only [L₁]; omega
        calc
          (4 * L₁ + 1) ^ 2 ≤ (5 * K ^ 8) ^ 2 := Nat.pow_le_pow_left h5 2
          _ = 25 * K ^ 16 := by ring
          _ ≤ K * K ^ 16 := Nat.mul_le_mul_right _ (by omega)
          _ = K ^ 17 := by ring
      exact_mod_cast hnat
    have h3 : ((3 * d : ℕ) : ℝ) ^ (2 * u) ≤ (K : ℝ) ^ 4 := by
      have hnat : (3 * d) ^ (2 * u) ≤ K ^ 4 := by
        have h3d : 3 * d ≤ d ^ 2 := by nlinarith
        calc
          (3 * d) ^ (2 * u) ≤ (d ^ 2) ^ (2 * u) := Nat.pow_le_pow_left h3d _
          _ = (d ^ u) ^ 4 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
          _ = K ^ 4 := rfl
      exact_mod_cast hnat
    have h4' : ((4 * d + 2 : ℕ) : ℝ) ≤ (K : ℝ) := by
      have hnat : 4 * d + 2 ≤ K := by
        have hd2 : 4 * d + 2 ≤ d ^ 2 := by nlinarith
        have hu2 : 2 ≤ Spec.sec6_u d T := by omega
        exact le_trans hd2 (Nat.pow_le_pow_right (by omega) hu2)
      exact_mod_cast hnat
    have ha : (2 * (s : ℝ)) * ((4 * L₁ + 1 : ℕ) : ℝ) ^ 2 ≤ (4 * (K : ℝ)) * (K : ℝ) ^ 17 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hb : ((3 * d : ℕ) : ℝ) ^ (2 * u) * ((4 * d + 2 : ℕ) : ℝ) ≤ (K : ℝ) ^ 4 * (K : ℝ) :=
      mul_le_mul h3 h4' (by positivity) (by positivity)
    have hc := mul_le_mul ha hb (by positivity) (by positivity)
    have h4K : (4 * (K : ℝ)) * (K : ℝ) ^ 17 * ((K : ℝ) ^ 4 * (K : ℝ)) ≤ (K : ℝ) ^ 24 := by
      have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 4 ≤ K by omega)
      calc
        (4 * (K : ℝ)) * (K : ℝ) ^ 17 * ((K : ℝ) ^ 4 * (K : ℝ))
            = 4 * (K : ℝ) ^ 23 := by ring
        _ ≤ (K : ℝ) * (K : ℝ) ^ 23 := mul_le_mul_of_nonneg_right hK4 (by positivity)
        _ = (K : ℝ) ^ 24 := by ring
    have hcast : (2 * s * (4 * L₁ + 1) ^ 2 * (3 * d) ^ (2 * u) * (4 * d + 2) : ℝ) =
        (2 * (s : ℝ)) * ((4 * L₁ + 1 : ℕ) : ℝ) ^ 2 *
          (((3 * d : ℕ) : ℝ) ^ (2 * u) * ((4 * d + 2 : ℕ) : ℝ)) := by
      push_cast; ring
    linarith
  have hunion1 : (Fintype.card V : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * p_quarter) ^ s < 1 :=
    sec6_forced_union_lt_one hd_100 hT_ge2 hu_pos hs_ge
      (le_trans hcardV (by linarith [Real.exp_pos T]))
  obtain ⟨F_m, hF_forced⟩ := exists_matching_forced_bound H hbip M J hMsub hJsub hdisjMJ hM
    (d := d) (u := u) (ℓ := ℓ) (L_len := L₁) (h_cut := h_cut) (s := s)
    (C_part := C_part) (p_half := p_half) (p_quarter := p_quarter) (exclBound := (K : ℝ) ^ 24)
    (by omega) hC_pos hdegH_le h2u_40ell hu_hcut hgirth_4h hp_q_pos hq_rec1 hp_rel hexcl1
    μ hμ_nn hμ_sum h61_cond
    (ι := V) (ω := fun x y => Spec.rwPow H ℓ x y)
    (W1 := fun _ => 1) (Winf := fun _ => (K : ℝ) ^ (-43 : ℤ))
    (fun x y => l62_rwPow_nonneg H ℓ x y)
    (fun x => le_of_eq (sum_rwPow H hdegH_pos ℓ x))
    (fun _ => by positivity)
    (fun x y => rwPow_sec6_ell_le H hbip hd_222 hgirth_4ell (fun z => (hdeg_bounds z).1) x y)
    hunion1
  have hFsub : F_m.1 ≤ Spec.induceFinset H U := le_trans F_m.2.1 hJsub
  have hdisjMF : Spec.EdgeDisjoint M F_m.1 := fun x y ⟨h1, h2⟩ => hdisjMJ x y ⟨h1, F_m.2.1 h2⟩
  let σ := nextPerm hbip hMsub hFsub hM F_m.2.2
  let Forced : Finset (LPair L U) := Finset.univ.filter
    (fun p => isBadPair hbip M F_m.1 hMsub hFsub hM F_m.2.2 L₁ h_cut (40 * ℓ) p)
  obtain ⟨Chunks, hchunk_card, hchunk_disj, hchunk_win⟩ :=
    perm_chunks_of_forced σ Forced hL₁_pos (fun p k hk0 hkle hret =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        short_orbit_isBad hbip M F_m.1 hMsub hFsub hdisjMF hM F_m.2.2 hgirth_2h hk0 hkle hret⟩)
  have hunion_opt1 : (Fintype.card V : ℝ) * Real.exp (- T ^ 2) < 1 := by
    calc
      (Fintype.card V : ℝ) * Real.exp (- T ^ 2)
          ≤ Real.exp T * Real.exp (- T ^ 2) :=
            mul_le_mul_of_nonneg_right hcardV (le_of_lt (Real.exp_pos _))
      _ ≤ 2 * Real.exp T * Real.exp (- T ^ 2) := by
            nlinarith [Real.exp_pos T, Real.exp_pos (- T ^ 2)]
      _ < 1 := two_mul_exp_sub_sq_lt_one hT_ge2
  obtain ⟨choice, hchoice⟩ := exists_optional_cuts hbip M F_m.1 hMsub hFsub hM F_m.2.2
    Chunks hL₁_pos hchunk_card hchunk_disj
    (ι := V) (ω := fun x y => Spec.rwPow H ℓ x y)
    (W1 := fun _ => 1) (Winf := fun _ => (K : ℝ) ^ (-43 : ℤ)) (T := T)
    (fun x y => l62_rwPow_nonneg H ℓ x y)
    (fun x => le_of_eq (sum_rwPow H hdegH_pos ℓ x))
    (fun _ => by positivity)
    (fun x y => rwPow_sec6_ell_le H hbip hd_222 hgirth_4ell (fun z => (hdeg_bounds z).1) x y)
    hunion_opt1
  let CutOpt : Finset (LPair L U) := Finset.univ.image (fun B => (choice B).1)
  let Cut : Finset (LPair L U) := Forced ∪ CutOpt
  let G₁ := keepGraph hbip M F_m.1 hMsub hFsub hM F_m.2.2 Cut
  have hwin : ∀ p, ∃ t < 4 * L₁, σ^[t] p ∈ Cut := hchunk_win choice
  have hbad_sub : ∀ p, isBadPair hbip M F_m.1 hMsub hFsub hM F_m.2.2 L₁ h_cut (40 * ℓ) p →
      p ∈ Cut := fun p hp => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  obtain ⟨hLF, hcomp, hint⟩ := keepGraph_linearForest_and_structure hbip M F_m.1 hMsub hFsub
    hdisjMF hM F_m.2.2 Cut hwin hbad_sub hgirth_int
  refine ⟨G₁, inferInstance, keepGraph_ge_M hbip M F_m.1 hMsub hFsub hM F_m.2.2 Cut,
    le_trans (keepGraph_le_sup hbip M F_m.1 hMsub hFsub hM F_m.2.2 Cut)
      (sup_le_sup_left F_m.2.1 M), hLF, ?_, hint, ?_⟩
  · intro x
    calc
      (Finset.univ.filter (fun y : U => G₁.Reachable x y)).card ≤ 8 * L₁ := hcomp x
      _ ≤ K * K ^ 8 := Nat.mul_le_mul_right _ (by omega)
      _ = K ^ 9 := by ring
  · intro x
    unfold Spec.rwMass
    let A_forced : Finset V := Forced.biUnion (pairNeighborhood H M hM)
    let A_opt : Finset V := CutOpt.biUnion (cutEdgeVerts hbip M F_m.1 hMsub hFsub hM F_m.2.2)
    have hend_sub : (Spec.endSet G₁).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        A_forced ∪ A_opt :=
      endSet_keepGraph_subset_forced_opt hbip M F_m.1 hMsub hFsub hdisjMF hM F_m.2.2 Forced CutOpt
    have hsum_forced : ∑ y ∈ A_forced, Spec.rwPow H ℓ x y ≤
        (K : ℝ) ^ 24 * (K : ℝ) ^ (-43 : ℤ) + p_quarter * 1 :=
      le_trans (sum_biUnion_pairNeighborhood_le hM (l62_rwPow_nonneg H ℓ x) Forced) (hF_forced x)
    have hsum_opt : ∑ y ∈ A_opt, Spec.rwPow H ℓ x y ≤
        2 * 1 / (L₁ : ℝ) + 2 * T ^ 2 * (K : ℝ) ^ (-43 : ℤ) := by
      have h1 := sum_cutEdgeVerts_le hbip M F_m.1 hMsub hFsub hM F_m.2.2
        (l62_rwPow_nonneg H ℓ x) CutOpt
      have h2 : ∑ p ∈ CutOpt, cutEdgeWeight hbip M F_m.1 hMsub hFsub hM F_m.2.2 (Spec.rwPow H ℓ x) p ≤
          ∑ B : {B // B ∈ Chunks},
            cutEdgeWeight hbip M F_m.1 hMsub hFsub hM F_m.2.2 (Spec.rwPow H ℓ x) (choice B).1 :=
        sum_image_le_sum (fun _ => add_nonneg (l62_rwPow_nonneg H ℓ x _) (l62_rwPow_nonneg H ℓ x _))
      exact le_trans (le_trans h1 h2) (hchoice x)
    have htot_split : ∑ y ∈ (Spec.endSet G₁).map ⟨Subtype.val, Subtype.val_injective⟩,
          Spec.rwPow H ℓ x y ≤
        (∑ y ∈ A_forced, Spec.rwPow H ℓ x y) + (∑ y ∈ A_opt, Spec.rwPow H ℓ x y) := by
      calc
        ∑ y ∈ (Spec.endSet G₁).map ⟨Subtype.val, Subtype.val_injective⟩, Spec.rwPow H ℓ x y
            ≤ ∑ y ∈ A_forced ∪ A_opt, Spec.rwPow H ℓ x y :=
              Finset.sum_le_sum_of_subset_of_nonneg hend_sub (fun y _ _ => l62_rwPow_nonneg H ℓ x y)
        _ ≤ (∑ y ∈ A_forced, Spec.rwPow H ℓ x y) + (∑ y ∈ A_opt, Spec.rwPow H ℓ x y) := by
              rw [← Finset.sum_union_inter]
              have hnn : 0 ≤ ∑ y ∈ A_forced ∩ A_opt, Spec.rwPow H ℓ x y :=
                Finset.sum_nonneg (fun y _ => l62_rwPow_nonneg H ℓ x y)
              linarith
    have hK8_quarter : (K : ℝ) ^ (-8 : ℤ) ≤ (1 / 4 : ℝ) * (K : ℝ) ^ (-7 : ℤ) := by
      have h1 : (K : ℝ) ^ (-8 : ℤ) = (K : ℝ)⁻¹ * (K : ℝ) ^ (-7 : ℤ) := by
        rw [← zpow_neg_one, ← zpow_add₀ (ne_of_gt hK_pos)]; norm_num
      have hinv : (K : ℝ)⁻¹ ≤ (1 / 4 : ℝ) := by
        rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
        exact (inv_le_inv₀ hK_pos (by norm_num)).mpr (by exact_mod_cast (show 4 ≤ K by omega))
      rw [h1]; exact mul_le_mul_of_nonneg_right hinv (by positivity)
    have h2K8_quarter : 2 * (K : ℝ) ^ (-8 : ℤ) ≤ (1 / 4 : ℝ) * (K : ℝ) ^ (-7 : ℤ) := by
      have h1 : (K : ℝ) ^ (-8 : ℤ) = (K : ℝ)⁻¹ * (K : ℝ) ^ (-7 : ℤ) := by
        rw [← zpow_neg_one, ← zpow_add₀ (ne_of_gt hK_pos)]; norm_num
      have hinv : 2 * (K : ℝ)⁻¹ ≤ (1 / 4 : ℝ) := by
        rw [← div_eq_mul_inv, div_le_iff₀ hK_pos]
        have hK8 : (8 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 8 ≤ K by omega)
        linarith
      rw [h1, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hinv (by positivity)
    have ht1 : (K : ℝ) ^ 24 * (K : ℝ) ^ (-43 : ℤ) ≤ (1 / 4 : ℝ) * (K : ℝ) ^ (-7 : ℤ) := by
      rw [← zpow_natCast (K : ℝ) 24, ← zpow_add₀ (ne_of_gt hK_pos)]
      exact le_trans (zpow_le_zpow_right₀ hK_ge1 (by norm_num)) hK8_quarter
    have ht2 : p_quarter * 1 ≤ (1 / 4 : ℝ) * (K : ℝ) ^ (-7 : ℤ) := by
      rw [mul_one]
      have hK8 : (d : ℝ) ^ (-(25 * t₂ : ℤ)) ≤ (K : ℝ) ^ (-8 : ℤ) := by
        have hrew : (K : ℝ) ^ (-8 : ℤ) = (d : ℝ) ^ (-(8 * u : ℤ)) := by
          dsimp only [K, Spec.sec6_K]
          rw [Nat.cast_pow, ← zpow_natCast (d : ℝ), ← zpow_mul]; congr 1; ring
        rw [hrew]
        refine zpow_le_zpow_right₀ hd_ge1 ?_
        dsimp only [t₂, t₁, Spec.sec6_t2, Spec.sec6_t1]; omega
      exact le_trans hK8 hK8_quarter
    have ht3 : 2 * 1 / (L₁ : ℝ) ≤ (1 / 4 : ℝ) * (K : ℝ) ^ (-7 : ℤ) := by
      have hL1_eq : (L₁ : ℝ) = (K : ℝ) ^ (8 : ℤ) := by dsimp only [L₁]; push_cast; rfl
      rw [mul_one, hL1_eq, div_eq_mul_inv, ← zpow_neg]
      exact h2K8_quarter
    have ht4 : 2 * T ^ 2 * (K : ℝ) ^ (-43 : ℤ) ≤ (1 / 4 : ℝ) * (K : ℝ) ^ (-7 : ℤ) := by
      have h1 : 2 * T ^ 2 * (K : ℝ) ^ (-43 : ℤ) ≤ 2 * (K : ℝ) * (K : ℝ) ^ (-43 : ℤ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : 2 * (K : ℝ) * (K : ℝ) ^ (-43 : ℤ) = 2 * (K : ℝ) ^ (-42 : ℤ) := by
        have hsub : (K : ℝ) ^ (-42 : ℤ) = (K : ℝ) * (K : ℝ) ^ (-43 : ℤ) := by
          have h : (-42 : ℤ) = 1 + (-43 : ℤ) := by norm_num
          rw [h, zpow_add₀ (ne_of_gt hK_pos), zpow_one]
        rw [mul_assoc, ← hsub]
      have h3 : (K : ℝ) ^ (-42 : ℤ) ≤ (K : ℝ) ^ (-8 : ℤ) :=
        zpow_le_zpow_right₀ hK_ge1 (by norm_num)
      linarith
    linarith

open Classical in
/-- Part (ii) of Lemma 6.2: path cover whose endpoints split into `A₁ ∪ A₂` with
`|A_i ∩ B_H(x, 2 t_i)| ≤ d^{t_i / 4}`. -/
private theorem lemma62_part2 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (U : Finset V) (M J : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel J.Adj]
    {d : ℕ} {T C_part : ℝ}
    (hbip : BipartiteParts H L R)
    (hMsub : M ≤ Spec.induceFinset H U) (hJsub : J ≤ Spec.induceFinset H U)
    (hdisjMJ : Spec.EdgeDisjoint M J) (hM : Spec.IsPerfectMatching M)
    (hd_100 : 100 ≤ d) (hC_pos : 0 < C_part) (hC_sq : C_part ^ 2 ≤ (d : ℝ))
    (hT_ge2 : 2 ≤ T) (hcardV : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hu_ge : 20000 ≤ Spec.sec6_u d T) (hK_ge_T2 : T ^ 2 ≤ (Spec.sec6_K d T : ℝ))
    (hgirth_4h : Spec.girthGt H (4 * (1000 * Spec.sec6_t2 d T)))
    (hdegH_le : ∀ x : V, H.degree x ≤ 2 * d)
    (μ : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F} → ℝ)
    (hμ_nn : ∀ F, 0 ≤ μ F) (hμ_sum : ∑ F, μ F = 1)
    (h61_cond : ∀ (F₀ : SimpleGraph U) [DecidableRel F₀.Adj],
      F₀ ≤ J →
      (∀ x : U, F₀.degree x ≤ 1) →
      (∃ F : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F}, F₀ ≤ F.1) →
      (∀ (x : V) (l : ℕ), 1 ≤ l → l ≤ Spec.sec6_u d T →
        (((Finset.univ.filter (fun z : U => F₀.degree z = 1)).map
            ⟨Subtype.val, Subtype.val_injective⟩) ∩
          Spec.ballFinset H x l).card ≤ 10 * (2 * l + 1)) →
      ∀ (a b : U), J.Adj a b → F₀.degree a = 0 → F₀.degree b = 0 →
        (∑ F ∈ Finset.univ.filter (fun F => F₀ ≤ F.1 ∧ F.1.Adj a b), μ F) ≤
          (C_part / (d : ℝ)) *
            (∑ F ∈ Finset.univ.filter (fun F => F₀ ≤ F.1), μ F)) :
    ∃ (F : SimpleGraph U) (_ : DecidableRel F.Adj) (A₁ A₂ : Finset V),
      M ≤ F ∧ F ≤ M ⊔ J ∧ Spec.IsLinearForest F ∧
      ((Spec.endSet F).map ⟨Subtype.val, Subtype.val_injective⟩) ⊆ A₁ ∪ A₂ ∧
      (∀ x : V, ((A₁ ∩ Spec.ballFinset H x (2 * Spec.sec6_t1 d T)).card : ℝ) ≤
        (d : ℝ) ^ ((Spec.sec6_t1 d T : ℝ) / 4)) ∧
      (∀ x : V, ((A₂ ∩ Spec.ballFinset H x (2 * Spec.sec6_t2 d T)).card : ℝ) ≤
        (d : ℝ) ^ ((Spec.sec6_t2 d T : ℝ) / 4)) := by
  let u := Spec.sec6_u d T
  let K := Spec.sec6_K d T
  let ℓ := Spec.sec6_ell d T
  let t₁ := Spec.sec6_t1 d T
  let t₂ := Spec.sec6_t2 d T
  let h_cut := 1000 * t₂
  let s := Nat.ceil (T ^ 2)
  have hu_pos : 1 ≤ u := by omega
  have hu_hcut : u + 1 ≤ h_cut := by dsimp only [h_cut, t₂, t₁, Spec.sec6_t2, Spec.sec6_t1]; omega
  have h2u_40ell : 2 * u ≤ 40 * ℓ := by dsimp only [ℓ, Spec.sec6_ell]; omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hK_ge_d : d ≤ K := by
    dsimp only [K, Spec.sec6_K]
    exact le_trans (by simp) (Nat.pow_le_pow_right (by omega) hu_pos)
  have hK_ge_100 : 100 ≤ K := le_trans hd_100 hK_ge_d
  have hs_ge : T ^ 2 ≤ (s : ℝ) := Nat.le_ceil _
  have hs_le : (s : ℝ) ≤ 2 * (K : ℝ) := by
    have hlt : (s : ℝ) < T ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ T ^ 2 := by nlinarith
    linarith
  have hgirth_2h : Spec.girthGt H (2 * h_cut) :=
    fun a c hc => lt_of_le_of_lt (by omega) (hgirth_4h a c hc)
  have hgirth_int : Spec.girthGt H (2 * h_cut + 40 * ℓ + 10) :=
    fun a c hc => lt_of_le_of_lt (by
      dsimp only [h_cut, t₂, t₁, ℓ, Spec.sec6_t2, Spec.sec6_t1, Spec.sec6_ell]; omega)
      (hgirth_4h a c hc)
  let p_half : ℝ := (d : ℝ) ^ (-(50 * t₂ : ℤ))
  let p_quarter : ℝ := (d : ℝ) ^ (-(25 * t₂ : ℤ))
  have hp_q_pos : 0 < p_quarter := zpow_pos hd_pos _
  have hp_rel : p_half ≤ p_quarter ^ 2 := by
    dsimp only [p_half, p_quarter]
    rw [← zpow_natCast ((d : ℝ) ^ (-(25 * t₂ : ℤ))), ← zpow_mul]
    exact le_of_eq (congrArg _ (by push_cast; ring))
  let L₂ : ℕ := d ^ (5 * t₁)
  have hL₂_pos : 1 ≤ L₂ := Nat.one_le_pow _ d (by omega)
  have hL₂_le_dt2 : L₂ ≤ d ^ t₂ := by
    dsimp only [L₂, t₂, Spec.sec6_t2]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hq_rec2 := sec6_q_rec_le hd_100 hC_pos hC_sq hu_pos hL₂_pos hL₂_le_dt2
  have hexcl2 : (2 * s * (4 * L₂ + 1) ^ 2 * (3 * d) ^ (2 * u) * (4 * d + 2) : ℝ) ≤
      (d : ℝ) ^ (15 * t₁) := by
    have h1 : (2 * (s : ℝ)) ≤ (d : ℝ) ^ (u + 1) := by
      have h4d : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 4 ≤ d by omega)
      calc
        2 * (s : ℝ) ≤ 4 * (K : ℝ) := by linarith
        _ ≤ (d : ℝ) * (d : ℝ) ^ u := by
              have hK_eq : (K : ℝ) = (d : ℝ) ^ u := by dsimp only [K, Spec.sec6_K]; push_cast; rfl
              rw [hK_eq]; exact mul_le_mul_of_nonneg_right h4d (by positivity)
        _ = (d : ℝ) ^ (u + 1) := by rw [pow_succ']
    have h2 : ((4 * L₂ + 1 : ℕ) : ℝ) ^ 2 ≤ (d : ℝ) ^ (10 * t₁ + 1) := by
      have hnat : (4 * L₂ + 1) ^ 2 ≤ d ^ (10 * t₁ + 1) := by
        have h5 : 4 * L₂ + 1 ≤ 5 * d ^ (5 * t₁) := by dsimp only [L₂]; omega
        calc
          (4 * L₂ + 1) ^ 2 ≤ (5 * d ^ (5 * t₁)) ^ 2 := Nat.pow_le_pow_left h5 2
          _ = 25 * d ^ (10 * t₁) := by
                rw [mul_pow, ← pow_mul]
                have h25 : 5 ^ 2 = 25 := by norm_num
                have h10 : 5 * t₁ * 2 = 10 * t₁ := by ring
                rw [h25, h10]
          _ ≤ d * d ^ (10 * t₁) := Nat.mul_le_mul_right _ (by omega)
          _ = d ^ (10 * t₁ + 1) := by rw [pow_succ']
      exact_mod_cast hnat
    have h3 : ((3 * d : ℕ) : ℝ) ^ (2 * u) ≤ (d : ℝ) ^ (4 * u) := by
      have hnat : (3 * d) ^ (2 * u) ≤ d ^ (4 * u) := by
        have h3d : 3 * d ≤ d ^ 2 := by nlinarith
        calc
          (3 * d) ^ (2 * u) ≤ (d ^ 2) ^ (2 * u) := Nat.pow_le_pow_left h3d _
          _ = d ^ (4 * u) := by rw [← pow_mul]; congr 1; ring
      exact_mod_cast hnat
    have h4 : ((4 * d + 2 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by
      have hnat : 4 * d + 2 ≤ d ^ 2 := by nlinarith
      exact_mod_cast hnat
    have ha : (2 * (s : ℝ)) * ((4 * L₂ + 1 : ℕ) : ℝ) ^ 2 ≤
        (d : ℝ) ^ (u + 1) * (d : ℝ) ^ (10 * t₁ + 1) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hb : ((3 * d : ℕ) : ℝ) ^ (2 * u) * ((4 * d + 2 : ℕ) : ℝ) ≤
        (d : ℝ) ^ (4 * u) * (d : ℝ) ^ 2 :=
      mul_le_mul h3 h4 (by positivity) (by positivity)
    have hc := mul_le_mul ha hb (by positivity) (by positivity)
    have hpow_le : (d : ℝ) ^ (u + 1) * (d : ℝ) ^ (10 * t₁ + 1) *
          ((d : ℝ) ^ (4 * u) * (d : ℝ) ^ 2) ≤ (d : ℝ) ^ (15 * t₁) := by
      have hcomb : (d : ℝ) ^ (u + 1) * (d : ℝ) ^ (10 * t₁ + 1) *
            ((d : ℝ) ^ (4 * u) * (d : ℝ) ^ 2) =
          (d : ℝ) ^ (10 * t₁ + 5 * u + 4) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      rw [hcomb]
      refine pow_le_pow_right₀ hd_ge1 ?_
      dsimp only [t₁, Spec.sec6_t1]; omega
    have hcast : (2 * s * (4 * L₂ + 1) ^ 2 * (3 * d) ^ (2 * u) * (4 * d + 2) : ℝ) =
        (2 * (s : ℝ)) * ((4 * L₂ + 1 : ℕ) : ℝ) ^ 2 *
          (((3 * d : ℕ) : ℝ) ^ (2 * u) * ((4 * d + 2 : ℕ) : ℝ)) := by
      push_cast; ring
    linarith
  have hcard_pair : (Fintype.card (Fin 2 × V) : ℝ) ≤ 2 * Real.exp T := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hunion2 : (Fintype.card (Fin 2 × V) : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * p_quarter) ^ s < 1 :=
    sec6_forced_union_lt_one hd_100 hT_ge2 hu_pos hs_ge hcard_pair
  let ω₂ : (Fin 2 × V) → V → ℝ := fun ix v =>
    if ix.1 = 0 then (if v ∈ Spec.ballFinset H ix.2 (2 * t₁) then 1 else 0)
    else (if v ∈ Spec.ballFinset H ix.2 (2 * t₂) then 1 else 0)
  let W1₂ : (Fin 2 × V) → ℝ := fun ix =>
    if ix.1 = 0 then (d : ℝ) ^ (3 * t₁) else (d : ℝ) ^ (3 * t₂)
  have hball_le : ∀ (r : ℕ) (x : V), ((Spec.ballFinset H x (2 * r)).card : ℝ) ≤ (d : ℝ) ^ (3 * r) := by
    intro r x
    have hnat : (Spec.ballFinset H x (2 * r)).card ≤ d ^ (3 * r) := by
      have h9 : (2 * d + 1) ^ 2 ≤ d ^ 3 := by
        have h3d : 2 * d + 1 ≤ 3 * d := by omega
        calc
          (2 * d + 1) ^ 2 ≤ (3 * d) ^ 2 := Nat.pow_le_pow_left h3d 2
          _ = 9 * d ^ 2 := by ring
          _ ≤ d * d ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = d ^ 3 := by ring
      calc
        (Spec.ballFinset H x (2 * r)).card ≤ (2 * d + 1) ^ (2 * r) :=
          card_ballFinset_le H hdegH_le x (2 * r)
        _ = ((2 * d + 1) ^ 2) ^ r := by rw [pow_mul]
        _ ≤ (d ^ 3) ^ r := Nat.pow_le_pow_left h9 r
        _ = d ^ (3 * r) := by rw [← pow_mul]
    exact_mod_cast hnat
  have hω₂_nn : ∀ ix v, 0 ≤ ω₂ ix v := fun ix v => by
    dsimp only [ω₂]; split_ifs <;> norm_num
  have hω₂_le1 : ∀ ix v, ω₂ ix v ≤ 1 := fun ix v => by
    dsimp only [ω₂]; split_ifs <;> norm_num
  have hW1₂ : ∀ ix, ∑ v : V, ω₂ ix v ≤ W1₂ ix := by
    intro ix
    dsimp only [ω₂, W1₂]
    split_ifs with h0
    · have hsum : (∑ v : V, if v ∈ Spec.ballFinset H ix.2 (2 * t₁) then (1 : ℝ) else 0) =
          ((Spec.ballFinset H ix.2 (2 * t₁)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
      rw [hsum]; exact hball_le t₁ ix.2
    · have hsum : (∑ v : V, if v ∈ Spec.ballFinset H ix.2 (2 * t₂) then (1 : ℝ) else 0) =
          ((Spec.ballFinset H ix.2 (2 * t₂)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
      rw [hsum]; exact hball_le t₂ ix.2
  obtain ⟨F_m, hF_forced⟩ := exists_matching_forced_bound H hbip M J hMsub hJsub hdisjMJ hM
    (d := d) (u := u) (ℓ := ℓ) (L_len := L₂) (h_cut := h_cut) (s := s)
    (C_part := C_part) (p_half := p_half) (p_quarter := p_quarter) (exclBound := (d : ℝ) ^ (15 * t₁))
    (by omega) hC_pos hdegH_le h2u_40ell hu_hcut hgirth_4h hp_q_pos hq_rec2 hp_rel hexcl2
    μ hμ_nn hμ_sum h61_cond
    (ι := Fin 2 × V) (ω := ω₂) (W1 := W1₂) (Winf := fun _ => 1)
    hω₂_nn hW1₂ (fun _ => by norm_num) hω₂_le1 hunion2
  have hFsub : F_m.1 ≤ Spec.induceFinset H U := le_trans F_m.2.1 hJsub
  have hdisjMF : Spec.EdgeDisjoint M F_m.1 := fun x y ⟨h1, h2⟩ => hdisjMJ x y ⟨h1, F_m.2.1 h2⟩
  let σ := nextPerm hbip hMsub hFsub hM F_m.2.2
  let Forced : Finset (LPair L U) := Finset.univ.filter
    (fun p => isBadPair hbip M F_m.1 hMsub hFsub hM F_m.2.2 L₂ h_cut (40 * ℓ) p)
  obtain ⟨Chunks, hchunk_card, hchunk_disj, hchunk_win⟩ :=
    perm_chunks_of_forced σ Forced hL₂_pos (fun p k hk0 hkle hret =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        short_orbit_isBad hbip M F_m.1 hMsub hFsub hdisjMF hM F_m.2.2 hgirth_2h hk0 hkle hret⟩)
  have hunion_opt2 : (Fintype.card (Fin 2 × V) : ℝ) * Real.exp (- T ^ 2) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcard_pair (le_of_lt (Real.exp_pos _)))
      (two_mul_exp_sub_sq_lt_one hT_ge2)
  obtain ⟨choice, hchoice⟩ := exists_optional_cuts hbip M F_m.1 hMsub hFsub hM F_m.2.2
    Chunks hL₂_pos hchunk_card hchunk_disj
    (ι := Fin 2 × V) (ω := ω₂) (W1 := W1₂) (Winf := fun _ => 1) (T := T)
    hω₂_nn hW1₂ (fun _ => by norm_num) hω₂_le1 hunion_opt2
  let CutOpt : Finset (LPair L U) := Finset.univ.image (fun B => (choice B).1)
  let Cut : Finset (LPair L U) := Forced ∪ CutOpt
  let G₂ := keepGraph hbip M F_m.1 hMsub hFsub hM F_m.2.2 Cut
  let A₁ : Finset V := CutOpt.biUnion (cutEdgeVerts hbip M F_m.1 hMsub hFsub hM F_m.2.2)
  let A₂ : Finset V := Forced.biUnion (pairNeighborhood H M hM)
  have hwin : ∀ p, ∃ t < 4 * L₂, σ^[t] p ∈ Cut := hchunk_win choice
  have hbad_sub : ∀ p, isBadPair hbip M F_m.1 hMsub hFsub hM F_m.2.2 L₂ h_cut (40 * ℓ) p →
      p ∈ Cut := fun p hp => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  obtain ⟨hLF, _, _⟩ := keepGraph_linearForest_and_structure hbip M F_m.1 hMsub hFsub
    hdisjMF hM F_m.2.2 Cut hwin hbad_sub hgirth_int
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨G₂, (inferInstance : DecidableRel G₂.Adj), A₁, A₂,
    keepGraph_ge_M hbip M F_m.1 hMsub hFsub hM F_m.2.2 Cut,
    le_trans (keepGraph_le_sup hbip M F_m.1 hMsub hFsub hM F_m.2.2 Cut)
      (sup_le_sup_left F_m.2.1 M),
    hLF, ?_, ?_, ?_⟩
  · intro v hv
    have hmem := endSet_keepGraph_subset_forced_opt hbip M F_m.1 hMsub hFsub hdisjMF
      hM F_m.2.2 Forced CutOpt hv
    rcases Finset.mem_union.mp hmem with hF | hO
    · exact Finset.mem_union_right _ hF
    · exact Finset.mem_union_left _ hO
  · intro x
    have hcard_eq : ((A₁ ∩ Spec.ballFinset H x (2 * t₁)).card : ℝ) =
        ∑ v ∈ A₁, ω₂ (0, x) v := by
      dsimp only [ω₂]
      simp only [↓reduceIte]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]; simp
    have hle_opt : ∑ v ∈ A₁, ω₂ (0, x) v ≤ 2 * (d : ℝ) ^ (3 * t₁) / (L₂ : ℝ) + 2 * T ^ 2 * 1 := by
      have h1 := sum_cutEdgeVerts_le hbip M F_m.1 hMsub hFsub hM F_m.2.2 (hω₂_nn (0, x)) CutOpt
      have h2 : ∑ p ∈ CutOpt, cutEdgeWeight hbip M F_m.1 hMsub hFsub hM F_m.2.2 (ω₂ (0, x)) p ≤
          ∑ B : {B // B ∈ Chunks},
            cutEdgeWeight hbip M F_m.1 hMsub hFsub hM F_m.2.2 (ω₂ (0, x)) (choice B).1 :=
        sum_image_le_sum (fun _ => add_nonneg (hω₂_nn (0, x) _) (hω₂_nn (0, x) _))
      have h3 := hchoice (0, x)
      simp only [W1₂, ↓reduceIte] at h3
      exact le_trans (le_trans h1 h2) h3
    have hdiv_le : 2 * (d : ℝ) ^ (3 * t₁) / (L₂ : ℝ) ≤ 2 := by
      have hL2_ge : (d : ℝ) ^ (3 * t₁) ≤ (L₂ : ℝ) := by
        dsimp only [L₂]; exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      linarith
    have hrpow_t1 : (d : ℝ) ^ ((t₁ : ℝ) / 4) = (d : ℝ) ^ (25000 * u) := by
      have hdiv : ((t₁ : ℝ) / 4) = ((25000 * u : ℕ) : ℝ) := by
        dsimp only [t₁, Spec.sec6_t1]; push_cast; ring
      rw [hdiv, Real.rpow_natCast]
    rw [hcard_eq, hrpow_t1]
    have h2K : 2 + 2 * T ^ 2 ≤ (d : ℝ) ^ (25000 * u) := by
      have h4K : 2 + 2 * (K : ℝ) ≤ (d : ℝ) ^ (u + 1) := by
        have hK_eq : (K : ℝ) = (d : ℝ) ^ u := by dsimp only [K, Spec.sec6_K]; push_cast; rfl
        have h1 : (2 : ℝ) ≤ 2 * (K : ℝ) := by
          have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
          linarith
        have h4d : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 4 ≤ d by omega)
        calc
          2 + 2 * (K : ℝ) ≤ 4 * (K : ℝ) := by linarith
          _ ≤ (d : ℝ) * (d : ℝ) ^ u := by rw [hK_eq]; exact mul_le_mul_of_nonneg_right h4d (by positivity)
          _ = (d : ℝ) ^ (u + 1) := by rw [pow_succ']
      have hpow_ge : (d : ℝ) ^ (u + 1) ≤ (d : ℝ) ^ (25000 * u) :=
        pow_le_pow_right₀ hd_ge1 (by omega)
      linarith
    linarith
  · intro x
    have hcard_eq : ((A₂ ∩ Spec.ballFinset H x (2 * t₂)).card : ℝ) =
        ∑ v ∈ A₂, ω₂ (1, x) v := by
      dsimp only [ω₂]
      simp only [h10, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]; simp
    have hle_forced : ∑ v ∈ A₂, ω₂ (1, x) v ≤
        (d : ℝ) ^ (15 * t₁) * 1 + p_quarter * (d : ℝ) ^ (3 * t₂) := by
      have hbi := sum_biUnion_pairNeighborhood_le (H := H) hM (hω₂_nn (1, x)) Forced
      have h3 := hF_forced (1, x)
      simp only [W1₂, h10, ↓reduceIte] at h3
      exact le_trans hbi h3
    have hp_term : p_quarter * (d : ℝ) ^ (3 * t₂) ≤ 1 := by
      dsimp only [p_quarter]
      rw [← zpow_natCast (d : ℝ) (3 * t₂), ← zpow_add₀ (ne_of_gt hd_pos)]
      have hle : (d : ℝ) ^ (-(25 * t₂ : ℤ) + (3 * t₂ : ℤ)) ≤ (d : ℝ) ^ (0 : ℤ) :=
        zpow_le_zpow_right₀ hd_ge1 (by omega)
      simpa using hle
    have hrpow_t2 : (d : ℝ) ^ ((t₂ : ℝ) / 4) = (d : ℝ) ^ (25 * t₁) := by
      have hdiv : ((t₂ : ℝ) / 4) = ((25 * t₁ : ℕ) : ℝ) := by
        dsimp only [t₂, Spec.sec6_t2]; push_cast; ring
      rw [hdiv, Real.rpow_natCast]
    rw [hcard_eq, hrpow_t2]
    have h15_25 : (d : ℝ) ^ (15 * t₁) + 1 ≤ (d : ℝ) ^ (25 * t₁) := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) ^ (15 * t₁) := one_le_pow₀ hd_ge1
      have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
      calc
        (d : ℝ) ^ (15 * t₁) + 1 ≤ 2 * (d : ℝ) ^ (15 * t₁) := by linarith
        _ ≤ (d : ℝ) * (d : ℝ) ^ (15 * t₁) := mul_le_mul_of_nonneg_right h2d (by positivity)
        _ = (d : ℝ) ^ (15 * t₁ + 1) := by rw [pow_succ']
        _ ≤ (d : ℝ) ^ (25 * t₁) := pow_le_pow_right₀ hd_ge1 (by
              dsimp only [t₁, Spec.sec6_t1]; omega)
    linarith

open Classical in
/-- **Section 6 Lemma 6.2 (Path covers (i) and (ii))**, deduced from Lemma 6.1. -/
theorem lemma62_of_lemma61 (h61 : Lemma61Hyp) : Spec.Prop_Lemma62 := by
  intro c_J C_J C_P hcJ hJle hCP
  obtain ⟨C_part, d₀_61, hC_pos, hd₀_61, h61_d⟩ := h61 c_J C_J C_P hcJ hJle hCP
  let d₀ : ℕ := max d₀_61 (max (2 ^ 40) (Nat.ceil (C_part ^ 2) + 2))
  refine ⟨d₀, le_trans hd₀_61 (le_max_left _ _), ?_⟩
  intro d hd
  have hd_61 : d₀_61 ≤ d := le_trans (le_max_left _ _) hd
  have hd_240 : 2 ^ 40 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd_100 : 100 ≤ d := le_trans (by norm_num) hd_240
  have hd_222 : 2 ^ 22 ≤ d := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hd_240
  have hC_sq : C_part ^ 2 ≤ (d : ℝ) := by
    have hceil : Nat.ceil (C_part ^ 2) ≤ d :=
      le_trans (Nat.le_add_right _ 2) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  obtain ⟨M_g_61, T₀_61, hMg_61_pos, hT₀_61, h61_T⟩ := h61_d d hd_61
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  let M_g : ℝ := max M_g_61 ((10 : ℝ) ^ 16 / Real.log (d : ℝ) + 1000)
  let T₀ : ℝ := max T₀_61 (max ((d : ℝ) ^ 2) 100)
  refine ⟨M_g, T₀, lt_of_lt_of_le hMg_61_pos (le_max_left _ _), le_trans hT₀_61 (le_max_left _ _), ?_⟩
  intro T hT
  have hT_61 : T₀_61 ≤ T := le_trans (le_max_left _ _) hT
  have hT_d2 : (d : ℝ) ^ 2 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT_100 : (100 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT_ge2 : (2 : ℝ) ≤ T := by linarith
  intro V _ _ _ H _ L R _ _ U M J _ _ D_J
    hbip hcardV hgirth hPH hBH hUne hMsub hJsub hdisjMJ hM hcJD hDJC hPJ hBJ
  have ⟨hu_ge, hu_le, hK_ge_T2⟩ := sec6_u_bounds hd_100 hT_d2
  have hgirth_61 : Spec.girthGt H (Nat.ceil (M_g_61 * Real.log T)) := by
    intro a c hc
    have h1 : M_g_61 * Real.log T ≤ M_g * Real.log T :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg (by linarith))
    exact lt_of_le_of_lt (Nat.ceil_mono h1) (hgirth a c hc)
  have h4hcut_le : 4 * (1000 * Spec.sec6_t2 d T) ≤ Nat.ceil (M_g * Real.log T) := by
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hreal : ((4 * (1000 * Spec.sec6_t2 d T) : ℕ) : ℝ) ≤ M_g * Real.log T := by
      have h4h : ((4 * (1000 * Spec.sec6_t2 d T) : ℕ) : ℝ) =
          (4 * 10 ^ 10 : ℝ) * (Spec.sec6_u d T : ℝ) := by
        dsimp only [Spec.sec6_t2, Spec.sec6_t1]; push_cast; ring
      have hMg_ge : (10 : ℝ) ^ 16 / Real.log (d : ℝ) ≤ M_g :=
        le_trans (by linarith) (le_max_right _ _)
      rw [h4h]
      calc
        (4 * 10 ^ 10 : ℝ) * (Spec.sec6_u d T : ℝ)
            ≤ (4 * 10 ^ 10 : ℝ) * (20000 * (Real.log T / Real.log (d : ℝ))) :=
              mul_le_mul_of_nonneg_left hu_le (by positivity)
        _ = ((8 * 10 ^ 14 : ℝ) / Real.log (d : ℝ)) * Real.log T := by ring
        _ ≤ ((10 : ℝ) ^ 16 / Real.log (d : ℝ)) * Real.log T := by
              refine mul_le_mul_of_nonneg_right ?_ hlogT_nn
              exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hlogd_pos)
        _ ≤ M_g * Real.log T := mul_le_mul_of_nonneg_right hMg_ge hlogT_nn
    exact Nat.le_ceil _ |>.trans' hreal |> fun h => by exact_mod_cast h
  have hgirth_4h : Spec.girthGt H (4 * (1000 * Spec.sec6_t2 d T)) :=
    fun a c hc => lt_of_le_of_lt h4hcut_le (hgirth a c hc)
  have hdeg_bounds : ∀ x : V, (d : ℝ) / 2 ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ 2 * (d : ℝ) :=
    fun x => degree_bounds_of_conditionB hbip hBH (by positivity)
      (rpow_neg_one_div_40_le_half hd_240) x
  have hdegH_le : ∀ x : V, H.degree x ≤ 2 * d := fun x => by exact_mod_cast (hdeg_bounds x).2
  obtain ⟨μ, hμ_nn, hμ_sum, h61_cond⟩ :=
    h61_T T hT_61 H L R U J D_J hbip hcardV hgirth_61 hPH hBH hUne hJsub hcJD hDJC hPJ hBJ
  exact ⟨lemma62_part1 H L R U M J hbip hMsub hJsub hdisjMJ hM hd_222 hC_pos hC_sq
      hT_ge2 hcardV hu_ge hK_ge_T2 hgirth_4h hdeg_bounds μ hμ_nn hμ_sum h61_cond,
    lemma62_part2 H L R U M J hbip hMsub hJsub hdisjMJ hM hd_100 hC_pos hC_sq
      hT_ge2 hcardV hu_ge hK_ge_T2 hgirth_4h hdegH_le μ hμ_nn hμ_sum h61_cond⟩

open Classical in
/-- Discharge `Lemma61Hyp` directly from `lemma61_for_triple`. -/
theorem lemma61Hyp_holds : Lemma61Hyp := by
  intro c_J C_J C_P hcJ hJle hCP
  obtain ⟨C_part, hC_pos, d₀, hd₀, hd_step⟩ := lemma61_for_triple c_J C_J C_P hcJ hJle hCP
  refine ⟨C_part, d₀, hC_pos, hd₀, fun d hd => ?_⟩
  obtain ⟨M_g, T₀, hMg_pos, hT₀, hT_step⟩ := hd_step d hd
  refine ⟨M_g, T₀, hMg_pos, hT₀, fun T hT V _ _ _ H _ L R _ _ U J _ D_J
      hbip hcardV hgirth hPH hBH hUne hJsub hcJD hDJC hPJ hBJ => ?_⟩
  obtain ⟨_, μ, hμ_nn, hμ_sum, hcond⟩ :=
    hT_step T hT H L R U J D_J hbip hcardV hgirth hPH hBH hUne hJsub hcJD hDJC hPJ hBJ
  refine ⟨μ, hμ_nn, hμ_sum, fun F₀ _ hF₀J hdegF₀ hext hsparse a b hab ha0 hb0 => ?_⟩
  have h := hcond F₀ hF₀J hdegF₀ hext hsparse a b hab ha0 hb0
  simpa only [← Finset.sum_filter] using h

/-- **Unconditional Section 6 Lemma 6.2 (Path covers (i) and (ii))**: proves `Spec.Prop_Lemma62`. -/
theorem lemma62_main : Spec.Prop_Lemma62 :=
  lemma62_of_lemma61 lemma61Hyp_holds

end Conjectures.Erdos.P585
