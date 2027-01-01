import Mathlib
import Conjectures.EdgePublic.TothConditionalHistoryPath.Actual
import Conjectures.EdgePublic.TothConditionalHistoryPath.KCouple

/-! ## One-history switching and the bounded-Lipschitz comparison on prefixes -/

/- We adapt the single-word estimates and conjugation argument from
   TothConditionalHistoryPath by uctpexx-hs, Apache-2.0, commit
   5b30b0eb141a10071036010df7b550783ca3cc55. The comparison below
   uses one path and does not take a square root of the final error. -/

section
/- The single-path coupling argument adapts Usha411 in
   Conjectures.EdgePublic.TothQuantitativePrefixLaw, by ushuaia05,
   commit 46f2727af48528cbd27dba887d5f64981926c550 (Apache-2.0),
   and the earlier TothEarlyWindowSharpCovariance argument by overmanou.
   Modifications: the two-edge fork argument of TothConditionalHistoryPath
   (Branch, ForkCollision, Geometry, GoodFork, FixedFork, RawPath) is
   specialised to a single edge word: the centred two-copy product is
   replaced by the one-copy difference, maskBoth by branchVal, realBoth by
   rawSide, and fixed_fork by fixed_single. The final step uses
   TothQuantitativePrefixLaw.jointPrefix with actual = edgeAvg rawSide. -/

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Finset Usha411

namespace Path765

lemma branchVal_bound {k h : ℕ} (hk : 1 ≤ k) (η : ℝ) (F : List (ℕ → ℝ) → ℝ)
    (hf : observable F) (L : List (ℕ → ℝ)) (u : Fin h → Bool) (π : Equiv.Perm (Fin k)) :
    |branchVal η F L u π| ≤ 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold branchVal
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ) ^ (2 * h))]
  have h1 : |∑ p, F (L ++ record η u p π)| ≤ ∑ _p : Fin h → Fin k × Fin k, (1 : ℝ) := by
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => hf.1 _)
  rw [sum_const, card_univ, nsmul_eq_mul, pairCard, mul_one] at h1
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (one_div_mul_cancel (by positivity))

lemma fork_same_single {k h : ℕ} (η : ℝ) (F : List (ℕ → ℝ) → ℝ)
    {u : Fin h → Bool} {p q : Fin h → Fin k × Fin k} (hp : apart u p) (hq : apart u q) :
    unifK k (fun π => F (record η u p π)) = unifK k (fun π => F (record η u q π)) := by
  let m := h
  let S := {i : Fin m // u i = true}
  let e := (Fintype.equivFin S).symm
  have pairs (r : Fin m → Fin k × Fin k) (hr : apart u r) :
      Function.Injective (fun i => (r (e i).1).1) ∧
      Function.Injective (fun i => (r (e i).1).2) ∧ ∀ i j, (r (e i).1).1 ≠ (r (e j).1).2 := by
    have d (i j) := hr _ _ (e i).2 (e j).2
    refine ⟨?_, ?_, fun i j => (d i j).2⟩
    · exact fun i j H => e.injective (Subtype.ext (by_contra fun w => ((d i j).1 w).1 H))
    · exact fun i j H => e.injective (Subtype.ext (by_contra fun w => ((d i j).1 w).2 H))
  obtain ⟨a, b, c⟩ := pairs p hp
  obtain ⟨d, f, g⟩ := pairs q hq
  obtain ⟨γ, hγ⟩ := exists_perm_map_disjoint_pairs _ _ _ _ a b c d f g
  have hei (i) (hi : u i = true) : γ (p i).1 = (q i).1 ∧ γ (p i).2 = (q i).2 := by
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
    simpa only [hj] using hγ j
  have hs (i : Fin m) :
      (if u i then Equiv.swap (q i).1 (q i).2 else 1) =
      MulAut.conj γ (if u i then Equiv.swap (p i).1 (p i).2 else 1) := by
    split
    · rename_i hi
      rw [← (hei i hi).1, ← (hei i hi).2, Equiv.swap_apply_apply, MulAut.conj_apply]
    · exact (map_one _).symm
  rw [← unifK_conj k γ (fun π => F (record η u q π))]
  apply congrArg (unifK k)
  funext π
  have he (a : Fin h → Fin m) :
      record η (u ∘ a) (q ∘ a) (γ * π * γ⁻¹) = record η (u ∘ a) (p ∘ a) π := by
    unfold record
    apply congrArg List.ofFn
    funext j
    simp only [Function.comp_apply, hs]
    rw [show γ * π * γ⁻¹ = MulAut.conj γ π from rfl]
    have heq (L : List (Fin h)) :
        (L.map (fun i => MulAut.conj γ (if u (a i) then
          Equiv.swap (p (a i)).1 (p (a i)).2 else 1))).prod =
        MulAut.conj γ (L.map (fun i => if u (a i) then
          Equiv.swap (p (a i)).1 (p (a i)).2 else 1)).prod := by
      rw [map_list_prod, List.map_map]
      rfl
    rw [heq, ← map_mul, MulAut.conj_apply, readK_conj]
  simpa only [Function.comp_id] using (congrArg F (he id)).symm

lemma fork_collision_single {k m : ℕ} (hk : 1 ≤ k) (η : ℝ)
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F)
    {u : Fin m → Bool} {p : Fin m → Fin k × Fin k} (hp : apart u p) :
    |unifK k (fun π => F (record η u p π)) - unifK k (branchVal η F [] u)| ≤
      8 * (m : ℝ) ^ 2 / k := by
  unfold branchVal
  rw [unifK_smul, unifK_sum]
  exact general_collision hk (fun p => unifK k (fun π => F (record η u p π)))
    (fun p => prefU (fun π => hf.1 _))
    (fun r hr => fork_same_single η F hr hp)

lemma good_single {d l r k R ah n : ℕ} (hk : 1 ≤ k) (hR : 8 ≤ R)
    {z : X d l} {t : BoxInj d l r k} {e : Fin n → E d l} {m : ℕ} {w : Fin m → E d l}
    (hsep : PairSep d l R n e) (hg : GoodH d l r k R ah n z t e m w)
    {η : ℝ} (hη : 0 ≤ η)
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F) :
    let σ := net d l m w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    let u := maskOf R ah e m w
    |unifK k (fun τ => rawSide F e (σ * liftPerm T hT τ)) -
      unifK k (branchVal η F [] u)| ≤
      maxUncut σ T + |cutMass σ T hT - η| +
      ((n:ℝ)+1) * Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) +
      (∑ i : Fin n, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
      (n : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (n : ℝ) ^ 2 / (k : ℝ) := by
  intro σ T hT u
  obtain ⟨p, hp, hr⟩ := word_geometry hk hR hsep hg hη
  have hcol := fork_collision_single hk η F hf (u := u) (p := p) hp
  let dev (π : Equiv.Perm (Fin k)) := (univ : Finset (Fin k)).sup' ⟨⟨0,hk⟩,mem_univ _⟩
    (fun x => |(∑ y ∈ orbitOf π x, segWeight σ T hT y) -
    (lenK k π x : ℝ) * (cutMass σ T hT / (k : ℝ))|)
  have hd (π : Equiv.Perm (Fin k)) : 0 ≤ dev π := by
    exact (abs_nonneg _).trans (le_sup' (f := fun x =>
      |(∑ y ∈ orbitOf π x, segWeight σ T hT y) -
      (lenK k π x : ℝ) * (cutMass σ T hT / (k : ℝ))|) (mem_univ ⟨0,hk⟩))
  let s := segPerm σ T hT
  let ζ (τ : Equiv.Perm (Fin k)) := σ * liftPerm T hT τ
  let W := (∑ i : Fin n, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i))))
  let B := (n : ℝ) * (ah : ℝ) / (V d l : ℝ) + maxUncut σ T + W + |cutMass σ T hT - η|
  let err (τ : Equiv.Perm (Fin k)) : ℝ :=
    |rawSide F e (ζ τ) - F (record η u p (s * τ))|
  have hSide : unifK k err ≤ B + ((n:ℝ)+1) * unifK k dev := by
    refine (sides_avg hk (η := η) (B := B) F hf s ζ e u p dev ?_ hd id Function.injective_id).trans_eq ?_
    · intro L hL hlen τ j π
      refine (hr L hL hlen τ j).trans_eq ?_
      change (n:ℝ)*(ah:ℝ)/(V d l:ℝ) + maxUncut σ T + dev π + W + |cutMass σ T hT - η| = B + dev π
      unfold B
      ring
    · rfl
  let A (τ : Equiv.Perm (Fin k)) := rawSide F e (ζ τ)
  let C (τ : Equiv.Perm (Fin k)) := F (record η u p (s * τ))
  have hdiff : unifK k (fun τ => |A τ - C τ|) ≤ B + ((n:ℝ)+1) * unifK k dev := hSide
  have h1 : |unifK k A - unifK k C| ≤ B + ((n:ℝ)+1) * unifK k dev := by
    rw [← unifK_sub]
    exact (abs_unifK_le _).trans hdiff
  have he : unifK k C = unifK k (fun π => F (record η u p π)) :=
    unifK_mul_left k s (fun π => F (record η u p π))
  rw [he] at h1
  refine (abs_sub_le _ (unifK k (fun π => F (record η u p π))) _).trans
    ((add_le_add h1 hcol).trans ?_)
  have hv : unifK k dev ≤ Real.sqrt (∑ j : Fin k, (segWeight σ T hT j)^2) :=
    unifK_max_cycle_dev_le hk (segWeight σ T hT)
  have hmul : ((n:ℝ)+1) * unifK k dev ≤
      ((n:ℝ)+1) * Real.sqrt (∑ j : Fin k, (segWeight σ T hT j)^2) :=
    mul_le_mul_of_nonneg_left hv (by positivity)
  unfold B W
  linarith only [hmul, maxUncut_nonneg σ T, abs_nonneg (cutMass σ T hT - η)]

lemma fixed_single {d l n : ℕ} (hd : 3 ≤ d) {a M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (hh : (n : ℝ) ≤ Real.sqrt (k_param d l : ℝ) / 4)
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F) :
    let r := r_param d l
    let k := k_param d l
    let R := R_ball_param l
    let ah := a_loc l
    let lam := lambda_ball d l (by omega) R ah a
    let η := eta_L d l a
    |boxCutAvg d l r k (fun z t => edgeAvg d l n (fun e => avg d l a (fun σ =>
        unifK k (fun τ => rawSide F e
          (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))))) -
      unifK k (finitePath k η lam F n)| ≤
      (12 * C_p + 14) * (1 + (n : ℝ)) / Real.sqrt (k : ℝ) := by
  intro r k R ah lam η
  change (n : ℝ) ≤ Real.sqrt (k : ℝ) / 4 at hh
  have hd1 : 1 ≤ d := by omega
  have hk1 : 1 ≤ k := by have := spec.hk_ge16; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hη0 : 0 ≤ η := by linarith [spec.heta_lo]
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
  have hinv_k_le : 1 / (k : ℝ) ≤ 1 / Real.sqrt (k : ℝ) := by
    have hsq : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith [Real.mul_self_sqrt hk_pos.le]
    exact div_le_div_of_nonneg_left zero_le_one hsqrtk_pos hsq
  have h4h2_le : 4 * (n : ℝ) ^ 2 / (k : ℝ) ≤ (n : ℝ) / Real.sqrt (k : ℝ) := by
    have hksq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    have h4h : 4 * (n : ℝ) ≤ Real.sqrt (k : ℝ) := by linarith only [hh]
    have hstep : 4 * (n : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith only [h4h, hksq, hsqrtk_pos]
    rw [div_le_div_iff₀ hk_pos hsqrtk_pos]
    nlinarith only [hstep, Nat.cast_nonneg (α := ℝ) n]
  have hq : 0 ≤ lam := (lambda_ball_bounds hd1 R ah ha0).1
  have hq' : lam ≤ 1 := spec.hlam_hi
  have hΦ_bd : ∀ p : Fin n → Bool, |unifK k (branchVal η F [] p)| ≤ 1 :=
    fun p => prefU (fun π => branchVal_bound hk1 η F hf [] p π)
  let B_2 : ℝ := unifK k (finitePath k η lam F n)
  have hB2_bd : |B_2| ≤ 1 := by
    unfold B_2
    exact prefU (fun π => finite_bound hk1 η lam hq hq' F hf n π)
  let ψ_real (z : X d l) (t : BoxInj d l r k) (e : Fin n → E d l) (σ : Equiv.Perm (X d l)) : ℝ :=
    unifK k (fun τ => rawSide F e
      (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))
  have hψ_bd : ∀ z t e σ, |ψ_real z t e σ| ≤ 1 :=
    fun _ _ _ _ => prefU fun _ => hf.1 _
  have hper_e : ∀ z t e,
      |avg d l a (ψ_real z t e) - B_2| ≤
      2 * (if PairSep d l R n e then (0 : ℝ) else 1) +
      2 * seqAvg d l a (fun m w => if GoodH d l r k R ah n z t e m w then (0 : ℝ) else 1) +
      avg d l a (fun σ => maxUncut σ (shiftedCut t z)) +
      avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|) +
      ((n:ℝ)+1) * avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) +
      avg d l a (fun σ => ∑ i : Fin n,
        (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
         segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))) +
      ((n : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (n : ℝ) ^ 2 / (k : ℝ)) := by
    intro z t e
    let sat (σ : Equiv.Perm (X d l)) : ℝ := ∑ i : Fin n,
      (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
       segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))
    have hsat_nn : ∀ σ, 0 ≤ sat σ := fun σ =>
      Finset.sum_nonneg fun _ _ => add_nonneg (segWeightAt_nonneg _ _ _ _) (segWeightAt_nonneg _ _ _ _)
    by_cases hsep : PairSep d l R n e
    · rw [ite_eq_left hsep, mul_zero, zero_add]
      have hrec : finitePath k η lam F n = fun π => ∑ u : Fin n → Bool, maskWeight lam u * branchVal η F [] u π := by
        funext π
        have a := congrFun (recExpand hk1 η lam F n []) π
        change finitePath k η lam F n π = _ at a
        exact a
      have hB2_eq : B_2 = seqAvg d l a (fun m w => unifK k (branchVal η F [] (maskOf R ah e m w))) := by
        unfold B_2
        rw [hrec]
        simp only [unifK_sum, unifK_smul]
        exact (prefBall hd1 ha0 e hsep (fun u => unifK k (branchVal η F [] u)) hΦ_bd).symm
      rw [hB2_eq, avg_eq_seqAvg]
      let D (σ : Equiv.Perm (X d l)) : ℝ :=
        maxUncut σ (shiftedCut t z) +
        |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η| +
        ((n:ℝ)+1) * Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) +
        sat σ + ((n : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (n : ℝ)^2/k)
      have hpt : ∀ m w, |ψ_real z t e (net d l m w) - unifK k (branchVal η F [] (maskOf R ah e m w))| ≤
          2 * (if GoodH d l r k R ah n z t e m w then (0 : ℝ) else 1) + D (net d l m w) := by
        intro m w
        by_cases hg : GoodH d l r k R ah n z t e m w
        · rw [ite_eq_left hg, mul_zero, zero_add]
          unfold D sat
          refine (good_single hk1 spec.hR_ge8 hsep hg hη0 F hf).trans_eq ?_
          ring
        · rw [ite_eq_right hg, mul_one]
          have hnn : 0 ≤ D (net d l m w) := by
            have hmu' := maxUncut_nonneg (net d l m w) (shiftedCut t z)
            have := hsat_nn (net d l m w)
            unfold D
            positivity
          exact (abs_sub _ _).trans (by
            linarith only [hψ_bd z t e (net d l m w), hΦ_bd (maskOf R ah e m w), hnn])
      refine (seqTransfer ha0 (fun m w => ψ_real z t e (net d l m w))
        (fun m w => unifK k (branchVal η F [] (maskOf R ah e m w)))
        (fun m w => if GoodH d l r k R ah n z t e m w then (0:ℝ) else 1) D
        (fun _ _ => hψ_bd z t e _) (fun _ _ => hΦ_bd _) (by intros; split <;> norm_num) hpt).trans_eq ?_
      unfold D
      simp only [avg_add, avg_mul_const, avg_const, add_assoc, sat]
    · rw [ite_eq_right hsep, mul_one]
      have h2 : |avg d l a (ψ_real z t e) - B_2| ≤ 2 := by
        have havg_bd : |avg d l a (ψ_real z t e)| ≤ 1 :=
          (avg_abs_le d l ha0 _).trans ((avg_mono d l a ha0 _ (fun _ => 1) (hψ_bd z t e)).trans_eq (avg_const d l a 1))
        linarith [abs_sub (avg d l a (ψ_real z t e)) B_2, hB2_bd]
      have hnn_good : 0 ≤ seqAvg d l a (fun m w => if GoodH d l r k R ah n z t e m w then (0 : ℝ) else 1) := by
        calc (0 : ℝ) = seqAvg d l a (fun _ _ => 0) := (seqAvg_const d l a 0).symm
          _ ≤ _ := seqAvg_le_seqAvg d l ha0 (B := 1) zero_le_one (fun _ _ => by simp)
              (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
      have hnn_mu : 0 ≤ avg d l a (fun σ => maxUncut σ (shiftedCut t z)) := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ fun σ => maxUncut_nonneg _ _
      have hnn_cm : 0 ≤ avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|) := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ fun _ => abs_nonneg _
      have hnn_rt : 0 ≤ avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ fun _ => Real.sqrt_nonneg _
      have hnn_sat : 0 ≤ avg d l a sat := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ hsat_nn
      have hnn_rem : 0 ≤ (n : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (n : ℝ) ^ 2 / (k : ℝ) := by positivity
      have hnn_rt' := mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) hnn_rt
      unfold sat at hnn_sat
      linarith only [h2, hnn_good, hnn_mu, hnn_cm, hnn_rt', hnn_sat, hnn_rem]
  have hconst_B2 : B_2 = boxCutAvg d l r k (fun _ _ => edgeAvg d l n (fun _ => B_2)) := by
    rw [edgeAvg_const d l n hd1, boxCutAvg_const spec.hr_le spec.hkr]
  change |boxCutAvg d l r k (fun z t => edgeAvg d l n (fun e => avg d l a (ψ_real z t e))) - B_2| ≤ _
  rw [hconst_B2, ← boxCutAvg_sub]
  have hsep_bd : edgeAvg d l n (fun e =>
      if PairSep d l R n e then (0 : ℝ) else 1) ≤ (n : ℝ) / Real.sqrt (k : ℝ) := by
    calc edgeAvg d l n (fun e => if PairSep d l R n e then (0 : ℝ) else 1)
        ≤ (n : ℝ) ^ 2 * (((4 * R + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) := edgeAvg_not_pairSep_le hd1
      _ ≤ (n : ℝ) ^ 2 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left spec.hball_ovl (sq_nonneg _)
      _ = (n : ℝ) ^ 2 / (k : ℝ) := by ring
      _ ≤ (n : ℝ) / Real.sqrt (k : ℝ) := by
          have hnn : 0 ≤ (n : ℝ) ^ 2 / (k : ℝ) := by positivity
          have h4eq : 4 * (n : ℝ) ^ 2 / (k : ℝ) = 4 * ((n : ℝ) ^ 2 / (k : ℝ)) := by ring
          linarith only [h4h2_le, hnn, h4eq]
  have hCp_nn : 0 ≤ C_p := by
    have h0 : (0 : ℝ) ≤ boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) := by
      calc (0 : ℝ) = boxCutAvg d l r k (fun _ _ => 0) := (boxCutAvg_const spec.hr_le spec.hkr 0).symm
        _ ≤ _ := boxCutAvg_mono fun z t => by
            calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
              _ ≤ _ := avg_mono d l a ha0 _ _ fun σ => maxUncut_nonneg _ _
    have h1 : (0 : ℝ) ≤ C_p / Real.sqrt (k : ℝ) := h0.trans spec.huncut
    by_contra hc; push Not at hc
    have hneg : C_p / Real.sqrt (k : ℝ) < 0 := div_neg_of_neg_of_pos hc hsqrtk_pos
    linarith only [h1, hneg]
  have hsat_avg : boxCutAvg d l r k (fun z t => edgeAvg d l n (fun e =>
      avg d l a (fun σ => ∑ i : Fin n,
        (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
         segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))))) ≤
      2 * C_p * (n : ℝ) / Real.sqrt (k : ℝ) := by
    have hzt : ∀ (z : X d l) (t : BoxInj d l r k), edgeAvg d l n (fun e => avg d l a (fun σ => ∑ i : Fin n,
          (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
           segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i))))) =
        (2 * (n : ℝ)) * avg d l a (fun σ =>
          ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) := fun z t => by
      have hcomm : edgeAvg d l n (fun e => avg d l a (fun σ => ∑ i : Fin n,
            (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
             segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i))))) =
          avg d l a (fun σ => edgeAvg d l n (fun e => ∑ i : Fin n,
            (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
             segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i))))) := by
        unfold edgeAvg; rw [← avg_sum, ← avg_mul_const]
      rw [hcomm, ← avg_mul_const]
      apply congrArg (avg d l a); funext σ
      exact edgeAvg_sum_segWeightAt hd1 σ (shiftedCut t z) (shiftedCut_injective t z)
    simp_rw [hzt]; rw [boxCutAvg_smul]
    calc (2 * (n : ℝ)) * boxCutAvg d l r k (fun z t => avg d l a _)
        ≤ (2 * (n : ℝ)) * (C_p / (k : ℝ)) := mul_le_mul_of_nonneg_left spec.hwsq (by positivity)
      _ = (2 * C_p * (n : ℝ)) * (1 / (k : ℝ)) := by ring
      _ ≤ (2 * C_p * (n : ℝ)) * (1 / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_k_le (by positivity)
      _ = 2 * C_p * (n : ℝ) / Real.sqrt (k : ℝ) := by ring
  have hgood_bd := prob_not_goodH_le hd ha0 spec hh
  have hineff_bd : (n : ℝ) * (ah : ℝ) / (V d l : ℝ) ≤ (n : ℝ) / Real.sqrt (k : ℝ) := by
    calc (n : ℝ) * (ah : ℝ) / (V d l : ℝ)
        = (n : ℝ) * ((ah : ℝ) / (V d l : ℝ)) := by ring
      _ ≤ (n : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left spec.hineff_shift (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * (1 / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left hinv_k_le (Nat.cast_nonneg n)
      _ = (n : ℝ) / Real.sqrt (k : ℝ) := by ring
  calc |boxCutAvg d l r k (fun z t => edgeAvg d l n (fun e => avg d l a (ψ_real z t e)) -
          edgeAvg d l n (fun _ => B_2))|
      ≤ boxCutAvg d l r k (fun z t => edgeAvg d l n (fun e => |avg d l a (ψ_real z t e) - B_2|)) := by
        refine (boxCutAvg_abs_le _).trans (boxCutAvg_mono fun z t => ?_)
        rw [← edgeAvg_sub]; exact edgeAvg_abs_le _
    _ ≤ boxCutAvg d l r k (fun z t => edgeAvg d l n (fun e =>
          2 * (if PairSep d l R n e then (0 : ℝ) else 1) +
          2 * seqAvg d l a (fun m w => if GoodH d l r k R ah n z t e m w then (0 : ℝ) else 1) +
          avg d l a (fun σ => maxUncut σ (shiftedCut t z)) +
          avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|) +
          ((n:ℝ)+1) * avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) +
          avg d l a (fun σ => ∑ i : Fin n,
            (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
             segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))) +
          ((n : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (n : ℝ) ^ 2 / (k : ℝ)))) :=
        boxCutAvg_mono fun z t => edgeAvg_mono (hper_e z t)
    _ = 2 * edgeAvg d l n (fun e => if PairSep d l R n e then (0 : ℝ) else 1) +
        2 * boxCutAvg d l r k (fun z t => edgeAvg d l n (fun e =>
          seqAvg d l a (fun m w => if GoodH d l r k R ah n z t e m w then (0 : ℝ) else 1))) +
        boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) +
        boxCutAvg d l r k (fun z t => avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|)) +
        ((n:ℝ)+1) * boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
          Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) +
        boxCutAvg d l r k (fun z t => edgeAvg d l n (fun e => avg d l a (fun σ => ∑ i : Fin n,
          (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
           segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))))) +
        ((n : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (n : ℝ) ^ 2 / (k : ℝ)) := by
        have hr_le : r ≤ l + 3 := spec.hr_le
        have hkr : k ≤ r ^ d := spec.hkr
        simp only [edgeAvg_add, edgeAvg_smul, edgeAvg_const d l n hd1]
        simp only [boxCutAvg_add, boxCutAvg_smul, boxCutAvg_const hr_le hkr]
    _ ≤ 2 * ((n : ℝ) / Real.sqrt (k : ℝ)) +
        2 * ((2 * C_p + 4) * (n : ℝ) / Real.sqrt (k : ℝ)) +
        (C_p / Real.sqrt (k : ℝ)) +
        (C_p / Real.sqrt (k : ℝ)) +
        ((n:ℝ)+1) * (C_p / Real.sqrt (k : ℝ)) +
        2 * C_p * (n : ℝ) / Real.sqrt (k : ℝ) +
        ((n : ℝ) / Real.sqrt (k : ℝ) + 2 * (n : ℝ) / Real.sqrt (k : ℝ)) := by
        have h1 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) ≤ C_p / Real.sqrt (k : ℝ) := spec.huncut
        have h2 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|)) ≤ C_p / Real.sqrt (k : ℝ) := spec.hmass
        have h3 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) ≤ C_p / Real.sqrt (k : ℝ) := spec.hsqrt_wsq
        change boxCutAvg d l r k (fun z t => edgeAvg d l n (fun e => seqAvg d l a (fun m w => if GoodH d l r k R ah n z t e m w then (0 : ℝ) else 1))) ≤ (2 * C_p + 4) * (n : ℝ) / Real.sqrt (k : ℝ) at hgood_bd
        have h3' := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (n:ℝ)+1 by positivity)
        linarith only [hsep_bd, hgood_bd, h1, h2, h3', hsat_avg, hineff_bd, h4h2_le, show 8 * (n : ℝ)^2 / k = 2 * (4 * (n : ℝ)^2 / k) by ring, show 2 * (n:ℝ) / Real.sqrt k = 2 * ((n:ℝ) / Real.sqrt k) by ring]
    _ = (3 * C_p + (7 * C_p + 13) * (n : ℝ)) / Real.sqrt (k : ℝ) := by ring
    _ ≤ (12 * C_p + 14) * (1 + (n : ℝ)) / Real.sqrt (k : ℝ) := by
        apply div_le_div_of_nonneg_right _ hsqrtk_pos.le
        nlinarith [Nat.cast_nonneg (α := ℝ) n]

end Path765

namespace WindowCoupling
open Path765

theorem single {d l n : ℕ} (hd : 3 ≤ d) {a M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (hh : (n : ℝ) ≤ Real.sqrt (k_param d l : ℝ)/4)
    (F : List (ℕ → ℝ) → ℝ) (hf : Path765.observable F) :
    let k := k_param d l
    let q := lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a
    let u := eta_L d l a
    |avg d l a (Path765.actual d l F n) - unifK k (Path765.finitePath k u q F n)| ≤
      (14*C_p+30)*(1+(n:ℝ))/Real.sqrt (k:ℝ) := by
  intro k q u
  let r := r_param d l
  have hd1 : 1 ≤ d := by omega
  have hk1 : 1 ≤ k := by have := spec.hk_ge16; omega
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := by positivity
  have hCp_nn : 0 ≤ C_p := by
    have h0 : (0 : ℝ) ≤ boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) := by
      calc (0 : ℝ) = boxCutAvg d l r k (fun _ _ => 0) := (boxCutAvg_const spec.hr_le spec.hkr 0).symm
        _ ≤ _ := boxCutAvg_mono fun z t => by
            calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
              _ ≤ _ := avg_mono d l a ha0 _ _ fun σ => maxUncut_nonneg _ _
    have h1 : (0 : ℝ) ≤ C_p / Real.sqrt (k : ℝ) := h0.trans spec.huncut
    by_contra hc; push Not at hc
    have hneg : C_p / Real.sqrt (k : ℝ) < 0 := div_neg_of_neg_of_pos hc hsqrtk_pos
    linarith only [h1, hneg]
  let G (σ : Equiv.Perm (X d l)) := edgeAvg d l n (fun e => rawSide F e σ)
  have hG (σ) : |G σ| ≤ 1 := by
    have h := Path765.actual_bound hd F hf n σ
    rw [Path765.actual_eq] at h
    exact h
  have hq : |boxCutAvg d l r k (fun z t => unifK k (fun τ =>
      avg d l a (fun σ => G (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ)))) -
      avg d l a G| ≤ 3 / Real.sqrt (k:ℝ) := spec.hQ25 G hG
  rw [abs_sub_comm] at hq
  have hfix := fixed_single hd ha0 spec hh F hf
  have hq' : |avg d l a G - boxCutAvg d l r k (fun z t => edgeAvg d l n (fun e =>
      avg d l a (fun σ => unifK k (fun τ =>
    rawSide F e (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ)))))| ≤
      3 / Real.sqrt (k:ℝ) := by
    unfold G at hq
    simp_rw [reconAvg] at hq
    exact hq
  have eqG : Path765.actual d l F n = G := funext (Path765.actual_eq F n)
  rw [eqG]
  refine (abs_sub_le _ _ _).trans ((add_le_add hq' hfix).trans ?_)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hsqrtk_pos.le
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end WindowCoupling

end
end

section
open MeasureTheory
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

noncomputable section
namespace WindowCoupling

open Path765 RefreshPath Finset
open TothMixing (d1 KN PN G)

lemma seen_mono {r r' : ℝ} (h : r ≤ r') {v w : List (ℕ → ℝ)}
    (hs : Seen r v w) : Seen r' v w := by
  obtain ⟨n, x, y, h1, h2, hxy⟩ := hs
  exact ⟨n, x, y, h1, h2, fun i j => (hxy i j).trans h⟩

lemma scl_dist {a a' : ℝ} {x : ℕ → ℝ} (hx : State x) (i : ℕ) :
    |scl a x i - scl a' x i| ≤ |a - a'| := by
  simp only [scl]
  rw [← sub_mul, abs_mul, abs_of_nonneg (hx.2.1 i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (unit (state_mem hx) i)

lemma abs_unifK_le' {k : ℕ} (f : Equiv.Perm (Fin k) → ℝ) {C : ℝ}
    (h : ∀ π, |f π| ≤ C) : |unifK k f| ≤ C := by
  have hlow : unifK k (fun _ => -C) ≤ unifK k f :=
    unifK_mono fun π => (abs_le.mp (h π)).1
  have hhigh : unifK k f ≤ unifK k (fun _ => C) :=
    unifK_mono fun π => (abs_le.mp (h π)).2
  rw [unifK_const] at hlow hhigh
  exact abs_le.mpr ⟨hlow, hhigh⟩

set_option maxHeartbeats 800000 in
lemma rp_seen_bound (F : List (ℕ → ℝ) → ℝ) (hf : observable F) (n : ℕ) :
    ∀ {a p a' p' r : ℝ} {v w : List (ℕ → ℝ)} {x : ℕ → ℝ},
      0 ≤ a → a ≤ 1 → 0 ≤ a' → a' ≤ 1 →
      0 ≤ p → p ≤ 1 → 0 ≤ p' → p' ≤ 1 →
      0 ≤ r → Seen r v w → State x →
      |rp a p F n v x - rp a' p' F n w x| ≤
        r + ((n : ℝ) + 1) * |a - a'| + 2 * (n : ℝ) * |p - p'| := by
  induction n with
  | zero =>
    intro a p a' p' r v w x ha ha1 hA hA1 hp hp1 hp' hp1' hr hseen hx
    have hpush : Seen (r + |a - a'|) (v ++ [scl a x]) (w ++ [scl a' x]) :=
      (seen_mono (le_add_of_nonneg_right (abs_nonneg _)) hseen).push
        (fun i => by linarith [scl_dist (a := a) (a' := a') hx i, hr])
    have htest := hpush.test (add_nonneg hr (abs_nonneg _)) hf
    simpa [rp] using htest
  | succ n ih =>
    intro a p a' p' r v w x ha ha1 hA hA1 hp hp1 hp' hp1' hr hseen hx
    have hseen' : Seen (r + |a - a'|) (v ++ [scl a x]) (w ++ [scl a' x]) :=
      (seen_mono (le_add_of_nonneg_right (abs_nonneg _)) hseen).push
        (fun i => by linarith [scl_dist (a := a) (a' := a') hx i, hr])
    have hr' : 0 ≤ r + |a - a'| := add_nonneg hr (abs_nonneg _)
    have hall : ∀ z : ℕ → ℝ, State z →
        |rp a p F n (v ++ [scl a x]) z - rp a' p' F n (w ++ [scl a' x]) z| ≤
          r + ((n : ℝ) + 2) * |a - a'| + 2 * (n : ℝ) * |p - p'| := by
      intro z hz
      have hz' := ih (a := a) (p := p) (a' := a') (p' := p')
        (r := r + |a - a'|) (v := v ++ [scl a x]) (w := w ++ [scl a' x]) (x := z)
        ha ha1 hA hA1 hp hp1 hp' hp1' hr' hseen' hz
      have heq : (r + |a - a'|) + ((n : ℝ) + 1) * |a - a'| +
          2 * (n : ℝ) * |p - p'| =
          r + ((n : ℝ) + 2) * |a - a'| + 2 * (n : ℝ) * |p - p'| := by ring
      rwa [heq] at hz'
    have he0 := hall x hx
    simp only [rp, op, kernel_eq]
    refine (mix_gap (p := x) (q := x) (x := x) (y := x)
      (u := p) (v := p') (f := rp a p F n (v ++ [scl a x]))
      (g := rp a' p' F n (w ++ [scl a' x])) hx hx hx hx hp hp1
      (fun z hz => rp_bound hp hp1 hf n (v ++ [scl a x]) z hz)
      (fun z hz => rp_bound hp' hp1' hf n (w ++ [scl a' x]) z hz)
      he0 ?_).trans ?_
    · intro i j hi hj
      refine pay_gap hx hx (by positivity : (0:ℝ) ≤ 1 + 2*1*(n:ℝ))
        (by positivity : (0:ℝ) ≤ 1 + 2*1*(n:ℝ))
        (rp_lip ha ha1 hp hp1 hf n (v ++ [scl a x]))
        (rp_lip hA hA1 hp' hp1' hf n (w ++ [scl a' x])) i j ?_ ?_
      · intro t ht
        exact hall (rank (cut x i t))
          (rank_state (cut_nn hx.2.1 i ht) (cut_sum hx.2.2 i t))
      · intro hij
        exact hall (rank (RefreshPath.join x i j))
          (rank_state (join_nn hx.2.1 i j) (join_sum hx.2.2 hij))
    · have hd : d1 x x = 0 := by simp [d1]
      rw [hd]
      push_cast
      linarith

theorem station {k n : ℕ} (hk : 16 ≤ k) (hn : (n:ℝ) ≤ Real.sqrt (k:ℝ)/4)
    {u q η lam : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (he : 0 ≤ η) (he1 : η ≤ 1) (hl : 0 ≤ lam) (hl1 : lam ≤ 1)
    {F : List (ℕ → ℝ) → ℝ} (hf : Path765.observable F)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → (ℕ → ℝ)} (hU : Measurable U) (hP : Measurable P)
    (huu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ, ∀ i,
      P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) :
    |unifK k (Path765.finitePath k u q F n) -
      ∫ θ, Path765.rp η lam F n [] (P θ) ∂ν| ≤
      40*(1+(n:ℝ))*(|η-u|+|lam-q|+1/Real.sqrt (k:ℝ)) := by
  have hk0 : 0 < k := by omega
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk0
  have hs : 0 < Real.sqrt (k:ℝ) := Real.sqrt_pos.mpr hkR
  have hfin : Path765.finitePath k u q F n = Path765.recPath k u q F n [] := by
    funext π
    rfl
  have h1 : |unifK k (Path765.finitePath k u q F n) -
      unifK k (fun π => Path765.rp u q F n [] (TothMixing.PN k π))| ≤
      3*((n:ℝ)+1)^2/(k:ℝ) := by
    rw [hfin, ← unifK_sub]
    exact abs_unifK_le' _ (fun π => Path765.rp_kn hk0 hu hu1 hq hq1 hf n [] π)
  have hcoup : ∀ π : Equiv.Perm (Fin k),
      |Path765.rp u q F n [] (TothMixing.PN k π) -
       Path765.rp η lam F n [] (TothMixing.PN k π)| ≤
      2*((n:ℝ)+1)*(|η-u| + |lam-q|) := by
    intro π
    have h := rp_seen_bound F hf n hu hu1 he he1 hq hq1 hl hl1
      (le_rfl : (0:ℝ) ≤ 0)
      (Path765.Seen.refl (r := 0) [] (le_refl (0:ℝ)))
      (TothMixing.PN_state hk0 π)
    rw [zero_add, abs_sub_comm u η, abs_sub_comm q lam] at h
    refine h.trans ?_
    have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    nlinarith [abs_nonneg (η - u), abs_nonneg (lam - q), hn0]
  have h2 : |unifK k (fun π => Path765.rp u q F n [] (TothMixing.PN k π)) -
      unifK k (fun π => Path765.rp η lam F n [] (TothMixing.PN k π))| ≤
      2*((n:ℝ)+1)*(|η-u| + |lam-q|) := by
    rw [← unifK_sub]
    exact abs_unifK_le' _ hcoup
  have h3 : |unifK k (fun π => Path765.rp η lam F n [] (TothMixing.PN k π)) -
      ∫ θ, Path765.rp η lam F n [] (P θ) ∂ν| ≤
      (1 + 2*1*(n:ℝ)) * (8 / Real.sqrt (k:ℝ)) := by
    exact Usha411.stickPath hk0 hU hP huu hlaw hp
      (fun x => Path765.rp η lam F n [] x)
      (1 + 2*1*(n:ℝ)) (by positivity)
      (fun x hx => Path765.rp_bound hl hl1 hf n [] x hx)
      (fun x y hx hy => Path765.rp_lip he he1 hl hl1 hf n [] x y hx hy)
  have htri1 : |unifK k (Path765.finitePath k u q F n) -
        ∫ θ, Path765.rp η lam F n [] (P θ) ∂ν| ≤
      |unifK k (Path765.finitePath k u q F n) -
          unifK k (fun π => Path765.rp u q F n [] (TothMixing.PN k π))| +
        |unifK k (fun π => Path765.rp u q F n [] (TothMixing.PN k π)) -
          ∫ θ, Path765.rp η lam F n [] (P θ) ∂ν| := abs_sub_le _ _ _
  have htri2 : |unifK k (fun π => Path765.rp u q F n [] (TothMixing.PN k π)) -
          ∫ θ, Path765.rp η lam F n [] (P θ) ∂ν| ≤
      |unifK k (fun π => Path765.rp u q F n [] (TothMixing.PN k π)) -
          unifK k (fun π => Path765.rp η lam F n [] (TothMixing.PN k π))| +
        |unifK k (fun π => Path765.rp η lam F n [] (TothMixing.PN k π)) -
          ∫ θ, Path765.rp η lam F n [] (P θ) ∂ν| := abs_sub_le _ _ _
  have hbound : |unifK k (Path765.finitePath k u q F n) -
      ∫ θ, Path765.rp η lam F n [] (P θ) ∂ν| ≤
      3*((n:ℝ)+1)^2/(k:ℝ) + 2*((n:ℝ)+1)*(|η-u| + |lam-q|) +
      (1 + 2*1*(n:ℝ)) * (8 / Real.sqrt (k:ℝ)) := by
    linarith [h1, h2, h3, htri1, htri2]
  have hstep1 : 3*((n:ℝ)+1)^2/(k:ℝ) ≤ 3*((n:ℝ)+1)/Real.sqrt (k:ℝ) := by
    have h4 : 4 ≤ Real.sqrt (k:ℝ) := by
      rw [← Real.sqrt_sq (show (0:ℝ) ≤ 4 by norm_num)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
    have hm : (n:ℝ)+1 ≤ Real.sqrt (k:ℝ) := by linarith
    have hm0 : (0:ℝ) ≤ (n:ℝ)+1 := by positivity
    have hsq : ((n:ℝ)+1)^2 / (k:ℝ) ≤ ((n:ℝ)+1) / Real.sqrt (k:ℝ) := by
      rw [div_le_div_iff₀ hkR hs]
      have hsk : (Real.sqrt (k:ℝ))^2 = (k:ℝ) := Real.sq_sqrt (le_of_lt hkR)
      have ha := mul_le_mul_of_nonneg_right hm (le_of_lt hs)
      have hb := mul_le_mul_of_nonneg_left ha hm0
      nlinarith [hb, hsk]
    calc 3*((n:ℝ)+1)^2/(k:ℝ)
        = 3 * (((n:ℝ)+1)^2 / (k:ℝ)) := by ring
      _ ≤ 3 * (((n:ℝ)+1) / Real.sqrt (k:ℝ)) := by
          exact mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = 3*((n:ℝ)+1)/Real.sqrt (k:ℝ) := by ring
  have hstep2 : (1 + 2*1*(n:ℝ)) * (8 / Real.sqrt (k:ℝ)) ≤
      16*((n:ℝ)+1)/Real.sqrt (k:ℝ) := by
    have hcoef : (1 + 2*1*(n:ℝ)) * 8 ≤ 16*((n:ℝ)+1) := by ring_nf; linarith
    have heq : (1 + 2*1*(n:ℝ)) * (8 / Real.sqrt (k:ℝ)) =
        ((1 + 2*1*(n:ℝ)) * 8)/Real.sqrt (k:ℝ) := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right hcoef (le_of_lt hs)
  have hfinal : 3*((n:ℝ)+1)^2/(k:ℝ) + 2*((n:ℝ)+1)*(|η-u| + |lam-q|) +
      (1 + 2*1*(n:ℝ)) * (8 / Real.sqrt (k:ℝ)) ≤
      40*(1+(n:ℝ))*(|η-u|+|lam-q|+1/Real.sqrt (k:ℝ)) := by
    have hδ : (0:ℝ) ≤ |η-u| + |lam-q| := by positivity
    have hm0 : (0:ℝ) ≤ (n:ℝ)+1 := by positivity
    have hL : 3*((n:ℝ)+1)^2/(k:ℝ) + 2*((n:ℝ)+1)*(|η-u| + |lam-q|) +
        (1 + 2*1*(n:ℝ)) * (8 / Real.sqrt (k:ℝ)) ≤
        3*((n:ℝ)+1)/Real.sqrt (k:ℝ) + 2*((n:ℝ)+1)*(|η-u| + |lam-q|) +
          16*((n:ℝ)+1)/Real.sqrt (k:ℝ) := by linarith [hstep1, hstep2]
    refine hL.trans ?_
    rw [show 40*(1+(n:ℝ))*(|η-u|+|lam-q|+1/Real.sqrt (k:ℝ)) =
        40*(((n:ℝ)+1)*(|η-u|+|lam-q|)) + 40*(((n:ℝ)+1)/Real.sqrt (k:ℝ)) by ring]
    have hmul : (0:ℝ) ≤ ((n:ℝ)+1)*(|η-u|+|lam-q|) := mul_nonneg hm0 hδ
    have hdiv : (0:ℝ) ≤ ((n:ℝ)+1)/Real.sqrt (k:ℝ) := div_nonneg hm0 (le_of_lt hs)
    have hD : 19 * (((n:ℝ)+1)/Real.sqrt (k:ℝ)) ≤ 40 * (((n:ℝ)+1)/Real.sqrt (k:ℝ)) :=
      mul_le_mul_of_nonneg_right (by norm_num) hdiv
    have hM : 2 * (((n:ℝ)+1)*(|η-u|+|lam-q|)) ≤
        40 * (((n:ℝ)+1)*(|η-u|+|lam-q|)) :=
      mul_le_mul_of_nonneg_right (by norm_num) hmul
    calc
      3*((n:ℝ)+1)/Real.sqrt (k:ℝ) + 2*((n:ℝ)+1)*(|η-u| + |lam-q|) +
          16*((n:ℝ)+1)/Real.sqrt (k:ℝ)
          = 19 * (((n:ℝ)+1)/Real.sqrt (k:ℝ)) +
              2 * (((n:ℝ)+1)*(|η-u|+|lam-q|)) := by ring
      _ ≤ 40 * (((n:ℝ)+1)/Real.sqrt (k:ℝ)) +
              40 * (((n:ℝ)+1)*(|η-u|+|lam-q|)) := add_le_add hD hM
      _ = 40*(((n:ℝ)+1)*(|η-u|+|lam-q|)) +
              40*(((n:ℝ)+1)/Real.sqrt (k:ℝ)) := by ring
  linarith [hbound, hfinal]

end WindowCoupling
end
end
