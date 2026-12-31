import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothJointBridgesEndPieces.LayeredNetwork
import Conjectures.EdgePublic.TothJointBridgesEndPieces.ExposureKernel
import Conjectures.EdgePublic.TothJointBridgesEndPieces.DiscreteHeat
import Conjectures.EdgePublic.TothJointBridgesEndPieces.DelayedTail
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RWKernelBridge
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RWApproxCoupling
import Conjectures.EdgePublic.TothJointBridgesEndPieces.WalkMGF
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TraceCylinder

/-!
# End-Piece Shift Comparison (`refMatchMass_approx_kernel`)

Compares the finite-torus unconstrained reference mass `∑_{j ∈ lapTuples A₀ N_ent} refMatchMassAt j`
to `∑_{j ∈ lapTuples A N_ent} ∏ a, TothGreen.kernel (j a * β) (φ a - a)`.
-/

namespace TothJBE

open scoped Matrix Classical

noncomputable section

/-! ## Section 4: End-Piece Shift Comparison to `TothGreen.kernel` -/

/-- Telescoping difference bound for finite products `|∏ f - ∏ g|` with per-factor bounds `B_i`. -/
private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g B D : ι → ℝ)
    (hB : ∀ i ∈ s, 0 ≤ B i) (hf : ∀ i ∈ s, |f i| ≤ B i) (hg : ∀ i ∈ s, |g i| ≤ B i)
    (hfg : ∀ i ∈ s, |f i - g i| ≤ D i) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤
      ∑ i ∈ s, D i * ∏ j ∈ s.erase i, B j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    have h1 : |(f a - g a) * ∏ i ∈ s, f i| ≤ D a * ∏ i ∈ s, B i := by
      rw [abs_mul, Finset.abs_prod]
      have hpf : ∏ i ∈ s, |f i| ≤ ∏ i ∈ s, B i :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s)) hpf
        (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
        ((abs_nonneg _).trans (hfg a (Finset.mem_insert_self a s)))
    have hih := ih (fun i hi => hB i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have h2 : |g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| ≤
        ∑ i ∈ s, D i * ∏ j ∈ (insert a s).erase i, B j := by
      rw [abs_mul]
      have hmul : |g a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤
          B a * ∑ i ∈ s, D i * ∏ j ∈ s.erase i, B j :=
        mul_le_mul (hg a (Finset.mem_insert_self a s)) hih (abs_nonneg _) (hB a (Finset.mem_insert_self a s))
      refine hmul.trans_eq ?_
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i hi
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      have her : (insert a s).erase i = insert a (s.erase i) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxi, rfl | hxs⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxi, hxs⟩
        · rintro (rfl | ⟨hxi, hxs⟩)
          · exact ⟨hne.symm, Or.inl rfl⟩
          · exact ⟨hxi, Or.inr hxs⟩
      have ha_not : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      rw [her, Finset.prod_insert ha_not]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Triangle inequality `radius(x - y) ≤ radius x + radius y` on `ℤ^d`. -/
private lemma radius_sub_le {d : ℕ} (x y : Fin d → ℤ) :
    TothGreen.radius (fun i => x i - y i) ≤ TothGreen.radius x + TothGreen.radius y := by
  have hnn : 0 ≤ TothGreen.radius x + TothGreen.radius y := by unfold TothGreen.radius; positivity
  apply le_of_sq_le_sq _ hnn
  rw [TothGreen.r_sq, add_sq, TothGreen.r_sq, TothGreen.r_sq]
  have hdecomp : ∑ i : Fin d, ((x i - y i : ℤ) : ℝ) ^ 2 =
      (∑ i : Fin d, (x i : ℝ) ^ 2) + (∑ i : Fin d, (y i : ℝ) ^ 2) -
      2 * ∑ i : Fin d, (x i : ℝ) * (y i : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hcs : -(∑ i : Fin d, (x i : ℝ) * (y i : ℝ)) ≤ TothGreen.radius x * TothGreen.radius y := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d => (x i : ℝ))
      (fun i : Fin d => -(y i : ℝ))
    have hneg : ∑ i : Fin d, (x i : ℝ) * -(y i : ℝ) = -(∑ i : Fin d, (x i : ℝ) * (y i : ℝ)) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    have hsq2 : ∑ i : Fin d, (-(y i : ℝ)) ^ 2 = ∑ i : Fin d, (y i : ℝ) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => neg_sq _)
    rw [hneg, hsq2, ← TothGreen.r_sq, ← TothGreen.r_sq, ← mul_pow] at h1
    exact le_of_sq_le_sq h1 (by unfold TothGreen.radius; positivity)
  linarith only [hdecomp, hcs]

/-- Abstract 2-config L¹ expectation averaging lemma (zero concrete `rwSegMat`/`seqDisp` unfolding!). -/
private lemma refMatchMass_L1_avg_bound
    {d m L N : ℕ} [NeZero L] (hd : 0 < d) (hN : 0 < N) {β h : ℝ} (hβpos : 0 < β) (hhpos : 0 < h)
    (A : Finset (Fin d → ℤ)) (hAm : A.card ≤ m)
    (f : EdgeCfg d L N hd → EdgeCfg d L N hd → ℝ) (cTarget cErr coeff M_bad : ℝ)
    (hcoeff_nn : 0 ≤ coeff) (hcErr_nn : 0 ≤ cErr)
    (GoodL GoodR : EdgeCfg d L N hd → Prop)
    (rL rR : EdgeCfg d L N hd → ↥A → ℝ)
    (hrL_nn : ∀ ωL a, 0 ≤ rL ωL a) (hrR_nn : ∀ ωR a, 0 ≤ rR ωR a)
    (hpt_good : ∀ ωL ωR : EdgeCfg d L N hd, GoodL ωL → GoodR ωR →
      |f ωL ωR - cTarget| ≤
        cErr + coeff * ∑ a : ↥A, (3 * Real.sqrt (h / β) + (rR ωR a + rL ωL a) / Real.sqrt β))
    (hpt_all : ∀ ωL ωR : EdgeCfg d L N hd, |f ωL ωR - cTarget| ≤ 1)
    (hBadL : edgeProb (L := L) (N := N) (hd := hd) β (fun ωL => ¬ GoodL ωL) ≤ M_bad)
    (hBadR : edgeProb (L := L) (N := N) (hd := hd) β (fun ωR => ¬ GoodR ωR) ≤ M_bad)
    (hradL : ∀ a : ↥A, edgeExp β (fun ωL => rL ωL a) ≤ 36 * (d : ℝ) * Real.sqrt h)
    (hradR : ∀ a : ↥A, edgeExp β (fun ωR => rR ωR a) ≤ 36 * (d : ℝ) * Real.sqrt h) :
    (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR * |f ωL ωR - cTarget|) ≤
      coeff * ((m : ℝ) * (3 + 72 * (d : ℝ)) * Real.sqrt (h / β)) + cErr + 2 * M_bad := by
  have hE_const : ∀ c : ℝ,
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR * c = c := by
    intro c
    have hrw : ∀ ωL ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR * c = (edgeMass β ωL * c) * edgeMass β ωR := fun _ _ => by ring
    simp_rw [hrw, ← Finset.mul_sum, sum_edgeMass_eq_one (L := L), mul_one, ← Finset.sum_mul,
      sum_edgeMass_eq_one (L := L), one_mul]
  have hE_L : ∀ F : EdgeCfg d L N hd → ℝ,
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR * F ωL = edgeExp β F := by
    intro F; unfold edgeExp
    apply Finset.sum_congr rfl; intro ωL _
    have : ∀ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR * F ωL = (edgeMass β ωL * F ωL) * edgeMass β ωR :=
      fun _ => by ring
    simp_rw [this, ← Finset.mul_sum, sum_edgeMass_eq_one (L := L), mul_one]
  have hE_R : ∀ F : EdgeCfg d L N hd → ℝ,
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR * F ωR = edgeExp β F := by
    intro F; unfold edgeExp; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ωR _
    have : ∀ ωL : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR * F ωR = (edgeMass β ωR * F ωR) * edgeMass β ωL :=
      fun _ => by ring
    simp_rw [this, ← Finset.mul_sum, sum_edgeMass_eq_one (L := L), mul_one]
  have hE_ind : ∀ P : EdgeCfg d L N hd → Prop,
      edgeExp β (fun ωe => if P ωe then (1 : ℝ) else 0) = edgeProb (L := L) (N := N) (hd := hd) β P := by
    intro P; unfold edgeExp edgeProb; apply Finset.sum_congr rfl; intro ωe _; by_cases hP : P ωe <;> simp [hP]
  let radSum : EdgeCfg d L N hd → EdgeCfg d L N hd → ℝ := fun ωL ωR =>
    ∑ a : ↥A, (3 * Real.sqrt (h / β) + (rR ωR a + rL ωL a) / Real.sqrt β)
  have hpt2 : ∀ ωL ωR : EdgeCfg d L N hd,
      |f ωL ωR - cTarget| ≤
        cErr + coeff * radSum ωL ωR +
        (if ¬ GoodL ωL then (1 : ℝ) else 0) + (if ¬ GoodR ωR then (1 : ℝ) else 0) := by
    intro ωL ωR
    have hrad_nn : 0 ≤ radSum ωL ωR := Finset.sum_nonneg (fun a _ => by
      have := hrL_nn ωL a; have := hrR_nn ωR a; positivity)
    have hmain_nn : 0 ≤ cErr + coeff * radSum ωL ωR := by positivity
    by_cases hL_ok : GoodL ωL
    · by_cases hR_ok : GoodR ωR
      · have h1 := hpt_good ωL ωR hL_ok hR_ok
        simp only [hL_ok, hR_ok, not_true_eq_false, ite_false]; linarith only [h1]
      · have h1 := hpt_all ωL ωR
        simp only [hL_ok, hR_ok, not_true_eq_false, not_false_eq_true, ite_false, ite_true]
        linarith only [h1, hmain_nn]
    · have h1 := hpt_all ωL ωR
      by_cases hR_ok : GoodR ωR <;>
        simp only [hL_ok, hR_ok, not_true_eq_false, not_false_eq_true, ite_false, ite_true] <;>
        linarith only [h1, hmain_nn]
  have havg := Finset.sum_le_sum (s := Finset.univ) (fun ωL _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun ωR _ =>
      mul_le_mul_of_nonneg_left (hpt2 ωL ωR)
        (mul_nonneg (edgeMass_nonneg hβpos hN ωL) (edgeMass_nonneg hβpos hN ωR))))
  refine havg.trans ?_
  have hlin : ∀ ωL ωR : EdgeCfg d L N hd,
      edgeMass β ωL * edgeMass β ωR *
        (cErr + coeff * radSum ωL ωR +
          (if ¬ GoodL ωL then (1 : ℝ) else 0) + (if ¬ GoodR ωR then (1 : ℝ) else 0)) =
      edgeMass β ωL * edgeMass β ωR * cErr +
      coeff * (edgeMass β ωL * edgeMass β ωR * radSum ωL ωR) +
      edgeMass β ωL * edgeMass β ωR * (if ¬ GoodL ωL then (1 : ℝ) else 0) +
      edgeMass β ωL * edgeMass β ωR * (if ¬ GoodR ωR then (1 : ℝ) else 0) := fun _ _ => by ring
  simp_rw [hlin]
  simp only [Finset.sum_add_distrib]
  have hc_out : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
      coeff * (edgeMass β ωL * edgeMass β ωR * radSum ωL ωR)) =
      coeff * (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR * radSum ωL ωR) := by simp_rw [← Finset.mul_sum]
  have hL_ind : (edgeExp β fun ωL => if ¬ GoodL ωL then (1 : ℝ) else 0) =
      edgeProb β (fun ωL => ¬ GoodL ωL) := by
    unfold edgeExp edgeProb; apply Finset.sum_congr rfl; intro ω _
    by_cases h : GoodL ω <;> simp [h]
  have hR_ind : (edgeExp β fun ωR => if ¬ GoodR ωR then (1 : ℝ) else 0) =
      edgeProb β (fun ωR => ¬ GoodR ωR) := by
    unfold edgeExp edgeProb; apply Finset.sum_congr rfl; intro ω _
    by_cases h : GoodR ω <;> simp [h]
  rw [hc_out, hE_const cErr,
    hE_L (fun ωL => if ¬ GoodL ωL then (1 : ℝ) else 0),
    hE_R (fun ωR => if ¬ GoodR ωR then (1 : ℝ) else 0), hL_ind, hR_ind]
  have hE_rad : ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR * radSum ωL ωR ≤
      (m : ℝ) * (3 + 72 * (d : ℝ)) * Real.sqrt (h / β) := by
    have hcomm : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
          edgeMass β ωL * edgeMass β ωR * radSum ωL ωR) =
        ∑ a : ↥A, (3 * Real.sqrt (h / β) +
          (edgeExp β (fun ωR => rR ωR a) + edgeExp β (fun ωL => rL ωL a)) / Real.sqrt β) := by
      dsimp only [radSum]
      simp_rw [Finset.mul_sum]
      conv_lhs => arg 2; ext ωL; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      have hlinA : ∀ ωL ωR : EdgeCfg d L N hd,
          edgeMass β ωL * edgeMass β ωR * (3 * Real.sqrt (h / β) + (rR ωR a + rL ωL a) / Real.sqrt β) =
          edgeMass β ωL * edgeMass β ωR * (3 * Real.sqrt (h / β)) +
          (Real.sqrt β)⁻¹ * (edgeMass β ωL * edgeMass β ωR * rR ωR a) +
          (Real.sqrt β)⁻¹ * (edgeMass β ωL * edgeMass β ωR * rL ωL a) := by
        intro ωL ωR; rw [div_eq_mul_inv]; ring
      simp_rw [hlinA]
      simp only [Finset.sum_add_distrib]
      have h1 : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
          (Real.sqrt β)⁻¹ * (edgeMass β ωL * edgeMass β ωR * rR ωR a)) =
          (Real.sqrt β)⁻¹ * edgeExp β (fun ωR => rR ωR a) := by
        rw [← hE_R]; simp_rw [← Finset.mul_sum]
      have h2 : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
          (Real.sqrt β)⁻¹ * (edgeMass β ωL * edgeMass β ωR * rL ωL a)) =
          (Real.sqrt β)⁻¹ * edgeExp β (fun ωL => rL ωL a) := by
        rw [← hE_L]; simp_rw [← Finset.mul_sum]
      rw [hE_const, h1, h2, div_eq_mul_inv]; ring
    rw [hcomm]
    have hsqrt_div : Real.sqrt h / Real.sqrt β = Real.sqrt (h / β) := (Real.sqrt_div hhpos.le β).symm
    calc ∑ a : ↥A, (3 * Real.sqrt (h / β) +
            (edgeExp β (fun ωR => rR ωR a) + edgeExp β (fun ωL => rL ωL a)) / Real.sqrt β)
        ≤ ∑ _a : ↥A, (3 * Real.sqrt (h / β) +
            (36 * (d : ℝ) * Real.sqrt h + 36 * (d : ℝ) * Real.sqrt h) / Real.sqrt β) :=
          Finset.sum_le_sum (fun a _ => add_le_add le_rfl
            (div_le_div_of_nonneg_right (add_le_add (hradR a) (hradL a)) (Real.sqrt_nonneg _)))
      _ = (A.card : ℝ) * ((3 + 72 * (d : ℝ)) * Real.sqrt (h / β)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          congr 1
          have : (36 * (d : ℝ) * Real.sqrt h + 36 * (d : ℝ) * Real.sqrt h) / Real.sqrt β =
              72 * (d : ℝ) * (Real.sqrt h / Real.sqrt β) := by ring
          rw [this, hsqrt_div]; ring
      _ ≤ (m : ℝ) * ((3 + 72 * (d : ℝ)) * Real.sqrt (h / β)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hAm) (by positivity)
      _ = (m : ℝ) * (3 + 72 * (d : ℝ)) * Real.sqrt (h / β) := by ring
  have hmain := mul_le_mul_of_nonneg_left hE_rad hcoeff_nn
  linarith only [hmain, hBadL, hBadR]

/-- Pointwise bound on `|∏ rwSegMat - ∏ kernel|` for fixed `(j, ωL, ωR)` (zero sums over `EdgeCfg`). -/
private lemma refMatchMass_pt_bound
    {d m L N : ℕ} [NeZero L] (hd : 0 < d) (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N)
    {β : ℝ} (hβ1 : 1 ≤ β) (A : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → (Fin d → ℤ))
    (hAm : A.card ≤ m) (N_ent R_box R_disp : ℕ)
    (hA_box : ∀ x ∈ A, x ∈ cubeZ (0 : Fin d → ℤ) R_box)
    (hφ_box : ∀ x ∈ A, φ x ∈ cubeZ (0 : Fin d → ℤ) R_box)
    (hL_disp : 2 * (2 * R_box + 2 * R_disp) ≤ L)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (r_h : ℕ) (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (hh1 : 1 ≤ (r_h : ℝ) * (β / (N : ℝ)))
    (j : ↥A → ℕ) (hj : j ∈ lapTuples A N_ent) (ωL ωR : EdgeCfg d L N hd) :
    ((∀ a ∈ A, seqJumps hL hd ωL (fwdEndSeq hd hN r_h) (redT (L := L) a) (2 * d * r_h) le_rfl ≤ R_disp) →
     (∀ a ∈ A, seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (redT (L := L) (φ a)) (2 * d * r_h) le_rfl ≤ R_disp) →
      |(∏ a : ↥A, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a))
          (vEnd hL hd hN r_h hr1 (by omega) ωR (redT (L := L) (φ a.1)))
          (uEnd hL hd hN r_h ωL (redT (L := L) a.1))) -
        ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i)| ≤
      (m : ℝ) * ((d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
        4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))))) +
      (2 : ℝ) ^ ((m : ℝ) * ((d : ℝ) / 2)) *
        ((2 : ℝ) ^ (((d : ℝ) / 2) + 2) * (11 * (d : ℝ) + ((d : ℝ) / 2) + 2)) *
        (∏ a : ↥A, ((j a : ℝ) * β) ^ (-((d : ℝ) / 2))) *
        ∑ a : ↥A, (3 * Real.sqrt (((r_h : ℝ) * (β / (N : ℝ))) / β) +
          (TothGreen.radius (seqDisp hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (redT (L := L) (φ a.1)) (2 * d * r_h) le_rfl) +
           TothGreen.radius (seqDisp hL hd ωL (fwdEndSeq hd hN r_h) (redT (L := L) a.1) (2 * d * r_h) le_rfl)) / Real.sqrt β)) ∧
    |(∏ a : ↥A, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a))
        (vEnd hL hd hN r_h hr1 (by omega) ωR (redT (L := L) (φ a.1)))
        (uEnd hL hd hN r_h ωL (redT (L := L) a.1))) -
      ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i)| ≤ 1 := by
  let s : ℝ := (d : ℝ) / 2
  let h : ℝ := (r_h : ℝ) * (β / (N : ℝ))
  let C_ker : ℝ := (2 : ℝ) ^ (s + 2) * (11 * (d : ℝ) + s + 2)
  let err_RW : ℝ := (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
    4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))))
  let dL : (Fin d → ℤ) → (Fin d → ℤ) := fun x =>
    seqDisp hL hd ωL (fwdEndSeq hd hN r_h) (redT (L := L) x) (2 * d * r_h) le_rfl
  let dR : (Fin d → ℤ) → (Fin d → ℤ) := fun y =>
    seqDisp hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (redT (L := L) y) (2 * d * r_h) le_rfl
  change ((∀ a ∈ A, seqJumps hL hd ωL (fwdEndSeq hd hN r_h) (redT (L := L) a) (2 * d * r_h) le_rfl ≤ R_disp) →
     (∀ a ∈ A, seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (redT (L := L) (φ a)) (2 * d * r_h) le_rfl ≤ R_disp) →
      |(∏ a : ↥A, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a))
          (vEnd hL hd hN r_h hr1 (by omega) ωR (redT (L := L) (φ a.1)))
          (uEnd hL hd hN r_h ωL (redT (L := L) a.1))) -
        ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i)| ≤
      (m : ℝ) * err_RW +
      (2 : ℝ) ^ ((m : ℝ) * s) * C_ker * (∏ a : ↥A, ((j a : ℝ) * β) ^ (-s)) *
        ∑ a : ↥A, (3 * Real.sqrt (h / β) +
          (TothGreen.radius (dR (φ a.1)) + TothGreen.radius (dL a.1)) / Real.sqrt β)) ∧
    |(∏ a : ↥A, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a))
        (vEnd hL hd hN r_h hr1 (by omega) ωR (redT (L := L) (φ a.1)))
        (uEnd hL hd hN r_h ωL (redT (L := L) a.1))) -
      ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i)| ≤ 1
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hhpos : 0 < h := lt_of_lt_of_le zero_lt_one hh1
  have h4h_le_β : 4 * h ≤ β := by
    dsimp only [h]
    have h1 : (4 * (r_h : ℝ)) ≤ (N : ℝ) := by exact_mod_cast h4rh
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h2 : 4 * ((r_h : ℝ) * (β / (N : ℝ))) = (4 * (r_h : ℝ) / (N : ℝ)) * β := by ring
    rw [h2]; exact mul_le_of_le_one_left hβpos.le ((div_le_one hNpos).mpr h1)
  have hu_red : ∀ x, uEnd hL hd hN r_h ωL (redT (L := L) x) = redT (L := L) (fun i => x i + dL x i) := by
    intro x; unfold uEnd dL; rw [seqWalk_eq_add_redT_seqDisp]; funext i; simp [redT]
  have hv_red : ∀ y, vEnd hL hd hN r_h hr1 (by omega) ωR (redT (L := L) y) =
      redT (L := L) (fun i => y i + dR y i) := by
    intro y; unfold vEnd dR; rw [seqWalk_eq_add_redT_seqDisp]; funext i; simp [redT]
  have hj_pos : ∀ a : ↥A, 1 ≤ j a := fun a => ((mem_lapTuples.mp hj).1 a).1
  have hj_leN : ∀ a : ↥A, j a ≤ N_ent := fun a => ((mem_lapTuples.mp hj).1 a).2
  let t_of : ↥A → ℝ := fun a => (j a : ℝ) * β
  let t'_of : ↥A → ℝ := fun a => ((j a * N - 2 * r_h : ℕ) : ℝ) * (β / (N : ℝ))
  have ht_ge_β : ∀ a : ↥A, β ≤ t_of a := fun a => by
    dsimp only [t_of]
    calc β = 1 * β := (one_mul β).symm
      _ ≤ (j a : ℝ) * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hj_pos a) hβpos.le
  have ht'_eq : ∀ a : ↥A, t'_of a = t_of a - 2 * h := by
    intro a; dsimp only [t'_of, t_of, h]
    have hsub : 2 * r_h ≤ j a * N := by have := hj_pos a; nlinarith
    rw [Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hNne]
  have ht'_ge_half : ∀ a : ↥A, t_of a / 2 ≤ t'_of a := fun a => by
    rw [ht'_eq a]; linarith only [ht_ge_β a, h4h_le_β]
  have ht'_ge1 : ∀ a : ↥A, 1 ≤ t'_of a := fun a => by
    rw [ht'_eq a]; linarith only [ht_ge_β a, h4h_le_β, hh1]
  have ht'_le_t : ∀ a : ↥A, t'_of a ≤ t_of a := fun a => by
    rw [ht'_eq a]; linarith only [hhpos]
  constructor
  · intro hGL hGR
    have hG : (∀ a ∈ A, seqJumps hL hd ωL (fwdEndSeq hd hN r_h) (redT (L := L) a) (2 * d * r_h) le_rfl ≤ R_disp) ∧
        (∀ a ∈ A, seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (redT (L := L) (φ a)) (2 * d * r_h) le_rfl ≤ R_disp) :=
      ⟨hGL, hGR⟩
    let fRW : ↥A → ℝ := fun a =>
      rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a))
        (vEnd hL hd hN r_h hr1 (by omega) ωR (redT (L := L) (φ a.1)))
        (uEnd hL hd hN r_h ωL (redT (L := L) a.1))
    let fK' : ↥A → ℝ := fun a =>
      TothGreen.kernel (t'_of a) (fun i => (φ a.1 i + dR (φ a.1) i) - (a.1 i + dL a.1 i))
    let fK : ↥A → ℝ := fun a => TothGreen.kernel (t_of a) (fun i => φ a.1 i - a.1 i)
    have htri : |∏ a : ↥A, fRW a - ∏ a : ↥A, fK a| ≤
        |∏ a : ↥A, fRW a - ∏ a : ↥A, fK' a| + |∏ a : ↥A, fK' a - ∏ a : ↥A, fK a| :=
      abs_sub_le _ _ _
    have hpartA : |∏ a : ↥A, fRW a - ∏ a : ↥A, fK' a| ≤ (m : ℝ) * err_RW := by
      have h1 := abs_prod_sub_prod_le Finset.univ fRW fK' (fun _ => 1) (fun _ => err_RW)
        (fun _ _ => zero_le_one)
        (fun a _ => by
          have hst := rwSegMat_doubly_stoch hL hd hN hβpos (midLayer hd hN r_h 0) (midLen d N r_h (j a))
          rw [abs_of_nonneg (hst.1 _ _)]
          calc fRW a ≤ ∑ y : Tor d L, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a)) y _ :=
                Finset.single_le_sum (fun y _ => hst.1 y _) (Finset.mem_univ _)
            _ = 1 := hst.2.2 _)
        (fun a _ => by
          rw [abs_of_nonneg (TothGreen.kernel_nn (zero_le_one.trans (ht'_ge1 a)) _)]
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          exact (TothGreen.kernel_le (ht'_ge1 a) _).trans
            (Real.rpow_le_one_of_one_le_of_nonpos (ht'_ge1 a) (by linarith only [hd_nn] : -(d : ℝ) / 2 ≤ 0)))
        (fun a _ => by
          dsimp only [fRW, fK']
          rw [hu_red, hv_red, midLen_eq_rounds (hj_pos a) (by omega)]
          have hs0_mod : (midLayer hd hN r_h 0).val % (2 * d) = 0 := by
            dsimp only [midLayer]
            have hlt : 2 * d * r_h < numLayers d N := by
              unfold numLayers; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
            rw [Nat.add_zero, Nat.mod_eq_of_lt hlt]; exact Nat.mul_mod_right _ _
          have ht'_le_Nβ : t'_of a ≤ (N_ent : ℝ) * β := by
            calc t'_of a ≤ t_of a := ht'_le_t a
              _ ≤ (N_ent : ℝ) * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hj_leN a) hβpos.le
          have hL_t' : 4 * Real.sqrt (t'_of a) ≤ (L : ℝ) :=
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht'_le_Nβ) (by norm_num)).trans hL_tail
          have hxy : ∀ i : Fin d, 2 * ((φ a.1 i + dR (φ a.1) i) - (a.1 i + dL a.1 i)).natAbs ≤ L := by
            intro i
            have h1 := (mem_cubeZ_zero_iff.mp (hA_box a.1 a.2)) i
            have h2 := (mem_cubeZ_zero_iff.mp (hφ_box a.1 a.2)) i
            have h3 : (dL a.1 i).natAbs ≤ R_disp :=
              (seqDisp_natAbs_le_seqJumps hL hd ωL _ _ _ le_rfl i).trans (hG.1 a.1 a.2)
            have h4 : (dR (φ a.1) i).natAbs ≤ R_disp :=
              (seqDisp_natAbs_le_seqJumps hL hd ωR _ _ _ le_rfl i).trans (hG.2 a.1 a.2)
            have h3z : -(R_disp : ℤ) ≤ dL a.1 i ∧ dL a.1 i ≤ (R_disp : ℤ) :=
              abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast h3)
            have h4z : -(R_disp : ℤ) ≤ dR (φ a.1) i ∧ dR (φ a.1) i ≤ (R_disp : ℤ) :=
              abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast h4)
            have habs : ((φ a.1 i + dR (φ a.1) i) - (a.1 i + dL a.1 i)).natAbs ≤ 2 * R_box + 2 * R_disp := by
              have hz : |(φ a.1 i + dR (φ a.1) i) - (a.1 i + dL a.1 i)| ≤ (2 * R_box + 2 * R_disp : ℤ) :=
                abs_le.mpr ⟨by omega, by omega⟩
              rw [← Int.natCast_natAbs] at hz; exact_mod_cast hz
            omega
          have happrox := rwSegMat_approx_kernel hL hL4 hd hN hβpos (midLayer hd hN r_h 0) hs0_mod
            (j a * N - 2 * r_h) (ht'_ge1 a) hL_t' (fun i => a.1 i + dL a.1 i)
            (fun i => φ a.1 i + dR (φ a.1) i) hxy
          refine happrox.trans ?_
          dsimp only [err_RW]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
          apply add_le_add
          · have hM_le : ((j a * N - 2 * r_h : ℕ) : ℝ) * (β / (N : ℝ)) ^ 2 =
                t'_of a * (β / (N : ℝ)) := by dsimp only [t'_of]; ring
            rw [mul_assoc, hM_le]
            have h8 : 8 * (t'_of a * (β / (N : ℝ))) ≤ 8 * ((N_ent : ℝ) * β * (β / (N : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht'_le_Nβ (by positivity)) (by norm_num)
            linarith only [h8]
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            have hsq_pos : 0 < 4 * Real.sqrt (t'_of a) := by have := ht'_ge1 a; positivity
            have hsq_le : 4 * Real.sqrt (t'_of a) ≤ 4 * Real.sqrt ((N_ent : ℝ) * β) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht'_le_Nβ) (by norm_num)
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg L) hsq_pos hsq_le)
      refine h1.trans ?_
      simp only [Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have herr_nn : 0 ≤ err_RW := by dsimp only [err_RW]; positivity
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hAm) herr_nn
    have hpartB : |∏ a : ↥A, fK' a - ∏ a : ↥A, fK a| ≤
        (2 : ℝ) ^ ((m : ℝ) * s) * C_ker * (∏ a : ↥A, (t_of a) ^ (-s)) *
          ∑ a : ↥A, (3 * Real.sqrt (h / β) +
            (TothGreen.radius (dR (φ a.1)) + TothGreen.radius (dL a.1)) / Real.sqrt β) := by
      let B_of : ↥A → ℝ := fun a => (2 : ℝ) ^ s * (t_of a) ^ (-s)
      let D_of : ↥A → ℝ := fun a =>
        C_ker * (t_of a) ^ (-s) *
          (3 * Real.sqrt (h / β) +
            (TothGreen.radius (dR (φ a.1)) + TothGreen.radius (dL a.1)) / Real.sqrt β)
      have h2s_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := Real.one_le_rpow (by norm_num) (by positivity)
      have hK'_le : ∀ a : ↥A, |fK' a| ≤ B_of a := by
        intro a
        rw [abs_of_nonneg (TothGreen.kernel_nn (zero_le_one.trans (ht'_ge1 a)) _)]
        have h1 := TothGreen.kernel_le (ht'_ge1 a) (fun i => (φ a.1 i + dR (φ a.1) i) - (a.1 i + dL a.1 i))
        rw [show -(d : ℝ) / 2 = -s by dsimp only [s]; ring] at h1
        have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
        have h2 := Real.rpow_le_rpow_of_nonpos (show 0 < t_of a / 2 by linarith only [hβpos, ht_ge_β a])
          (ht'_ge_half a) (by linarith only [hs_nn] : -s ≤ 0)
        rw [Real.div_rpow (by linarith only [hβpos, ht_ge_β a]) (by norm_num : (0 : ℝ) ≤ 2),
            div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm] at h2
        exact h1.trans h2
      have hK_le : ∀ a : ↥A, |fK a| ≤ B_of a := by
        intro a
        have ht1 : 1 ≤ t_of a := hβ1.trans (ht_ge_β a)
        rw [abs_of_nonneg (TothGreen.kernel_nn (zero_le_one.trans ht1) _)]
        have h1 := TothGreen.kernel_le ht1 (fun i => φ a.1 i - a.1 i)
        rw [show -(d : ℝ) / 2 = -s by dsimp only [s]; ring] at h1
        calc fK a ≤ 1 * (t_of a) ^ (-s) := by linarith only [h1]
          _ ≤ (2 : ℝ) ^ s * (t_of a) ^ (-s) :=
              mul_le_mul_of_nonneg_right h2s_ge1 (Real.rpow_nonneg (by linarith only [ht1]) _)
      have hdiff_le : ∀ a : ↥A, |fK' a - fK a| ≤ D_of a := by
        intro a
        have hks := kernel_shift_bound hd (ht'_ge1 a) (ht'_le_t a) (by linarith only [ht'_ge_half a])
          (fun i => φ a.1 i - a.1 i)
          (fun i => (φ a.1 i + dR (φ a.1) i) - (a.1 i + dL a.1 i))
        have hrad_sub : TothGreen.radius (fun i =>
              ((φ a.1 i + dR (φ a.1) i) - (a.1 i + dL a.1 i)) - (φ a.1 i - a.1 i)) ≤
            TothGreen.radius (dR (φ a.1)) + TothGreen.radius (dL a.1) := by
          have hfun : (fun i => ((φ a.1 i + dR (φ a.1) i) - (a.1 i + dL a.1 i)) - (φ a.1 i - a.1 i)) =
              fun i => dR (φ a.1) i - dL a.1 i := by funext i; ring
          rw [hfun]; exact radius_sub_le (dR (φ a.1)) (dL a.1)
        have hhb_le1 : h / β ≤ 1 := (div_le_one hβpos).mpr (by linarith only [h4h_le_β, hhpos])
        have hhb_nn : 0 ≤ h / β := div_nonneg hhpos.le hβpos.le
        have hhb_le_sq : h / β ≤ Real.sqrt (h / β) := by
          have hsq : (h / β) ^ 2 ≤ h / β := by nlinarith only [hhb_nn, hhb_le1]
          calc h / β = Real.sqrt ((h / β) ^ 2) := (Real.sqrt_sq hhb_nn).symm
            _ ≤ Real.sqrt (h / β) := Real.sqrt_le_sqrt hsq
        have hinv_le : (t_of a)⁻¹ ≤ Real.sqrt (h / β) := by
          have h1 : (t_of a)⁻¹ ≤ β⁻¹ := inv_anti₀ hβpos (ht_ge_β a)
          have h2 : β⁻¹ ≤ h / β := by
            rw [div_eq_mul_inv]
            have hinv_nn : 0 ≤ β⁻¹ := inv_nonneg.mpr hβpos.le
            nlinarith only [hinv_nn, hh1]
          linarith only [h1, h2, hhb_le_sq]
        have htime_le : (t_of a - t'_of a) / t_of a ≤ 2 * Real.sqrt (h / β) := by
          rw [ht'_eq a, show t_of a - (t_of a - 2 * h) = 2 * h by ring]
          have h1 : 2 * h / t_of a ≤ 2 * h / β :=
            div_le_div_of_nonneg_left (by linarith only [hhpos]) hβpos (ht_ge_β a)
          have h2 : 2 * h / β = 2 * (h / β) := by ring
          linarith only [h1, h2, hhb_le_sq]
        have hsp_le : TothGreen.radius (fun i =>
              ((φ a.1 i + dR (φ a.1) i) - (a.1 i + dL a.1 i)) - (φ a.1 i - a.1 i)) / Real.sqrt (t_of a) ≤
            (TothGreen.radius (dR (φ a.1)) + TothGreen.radius (dL a.1)) / Real.sqrt β := by
          calc _ ≤ (TothGreen.radius (dR (φ a.1)) + TothGreen.radius (dL a.1)) / Real.sqrt (t_of a) :=
                div_le_div_of_nonneg_right hrad_sub (Real.sqrt_nonneg _)
            _ ≤ (TothGreen.radius (dR (φ a.1)) + TothGreen.radius (dL a.1)) / Real.sqrt β :=
                div_le_div_of_nonneg_left (by unfold TothGreen.radius; positivity)
                  (Real.sqrt_pos.mpr hβpos) (Real.sqrt_le_sqrt (ht_ge_β a))
        refine hks.trans ?_
        dsimp only [D_of, C_ker, s]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hinv_le, htime_le, hsp_le]
      have htel := abs_prod_sub_prod_le Finset.univ fK' fK B_of D_of
        (fun a _ => by dsimp only [B_of]; positivity) (fun a _ => hK'_le a)
        (fun a _ => hK_le a) (fun a _ => hdiff_le a)
      refine htel.trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro a _
      have h2pow_le : (2 : ℝ) ^ (((A.card - 1 : ℕ) : ℝ) * s) ≤ (2 : ℝ) ^ ((m : ℝ) * s) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hle : ((A.card - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show A.card - 1 ≤ m by omega)
        exact mul_le_mul_of_nonneg_right hle (by positivity)
      have hterm_nn : 0 ≤ C_ker * (∏ b : ↥A, (t_of b) ^ (-s)) *
          (3 * Real.sqrt (h / β) + (TothGreen.radius (dR (φ a.1)) + TothGreen.radius (dL a.1)) / Real.sqrt β) := by
        apply mul_nonneg (mul_nonneg (by dsimp only [C_ker]; positivity)
          (Finset.prod_nonneg (fun b _ => Real.rpow_nonneg (by linarith only [hβpos, ht_ge_β b]) _)))
        have : 0 ≤ TothGreen.radius (dR (φ a.1)) := by unfold TothGreen.radius; positivity
        have : 0 ≤ TothGreen.radius (dL a.1) := by unfold TothGreen.radius; positivity
        positivity
      have hcard_er : ∀ (inst : DecidableEq ↥A), (@Finset.erase _ inst Finset.univ a).card = A.card - 1 := by
        intro inst; let _ : DecidableEq ↥A := inst
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_coe]
      have hmul_er : ∀ (inst : DecidableEq ↥A),
          (t_of a) ^ (-s) * ∏ b ∈ @Finset.erase _ inst Finset.univ a, (t_of b) ^ (-s) =
            ∏ b : ↥A, (t_of b) ^ (-s) := by
        intro inst; let _ : DecidableEq ↥A := inst
        exact Finset.mul_prod_erase Finset.univ (fun b : ↥A => (t_of b) ^ (-s)) (Finset.mem_univ a)
      dsimp only [B_of, D_of]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_er,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm s]
      calc _ = (2 : ℝ) ^ (((A.card - 1 : ℕ) : ℝ) * s) *
            (C_ker * ((t_of a) ^ (-s) * ∏ b ∈ @Finset.erase _ (Classical.decEq ↥A) Finset.univ a, (t_of b) ^ (-s)) *
              (3 * Real.sqrt (h / β) + (TothGreen.radius (dR (φ a.1)) + TothGreen.radius (dL a.1)) / Real.sqrt β)) := by ring
        _ = (2 : ℝ) ^ (((A.card - 1 : ℕ) : ℝ) * s) *
            (C_ker * (∏ b : ↥A, (t_of b) ^ (-s)) *
              (3 * Real.sqrt (h / β) + (TothGreen.radius (dR (φ a.1)) + TothGreen.radius (dL a.1)) / Real.sqrt β)) := by
            rw [hmul_er]
        _ ≤ (2 : ℝ) ^ ((m : ℝ) * s) *
            (C_ker * (∏ b : ↥A, (t_of b) ^ (-s)) *
              (3 * Real.sqrt (h / β) + (TothGreen.radius (dR (φ a.1)) + TothGreen.radius (dL a.1)) / Real.sqrt β)) :=
            mul_le_mul_of_nonneg_right h2pow_le hterm_nn
        _ = (2 : ℝ) ^ ((m : ℝ) * s) * C_ker * (∏ b : ↥A, (t_of b) ^ (-s)) *
            (3 * Real.sqrt (h / β) + (TothGreen.radius (dR (φ a.1)) + TothGreen.radius (dL a.1)) / Real.sqrt β) := by ring
    linarith only [htri, hpartA, hpartB]
  · have h1_nn : 0 ≤ ∏ a : ↥A, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a))
        (vEnd hL hd hN r_h hr1 (by omega) ωR (redT (L := L) (φ a.1)))
        (uEnd hL hd hN r_h ωL (redT (L := L) a.1)) :=
      Finset.prod_nonneg (fun a _ => (rwSegMat_doubly_stoch hL hd hN hβpos _ _).1 _ _)
    have h1_le1 : ∏ a : ↥A, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a))
        (vEnd hL hd hN r_h hr1 (by omega) ωR (redT (L := L) (φ a.1)))
        (uEnd hL hd hN r_h ωL (redT (L := L) a.1)) ≤ 1 := by
      calc _ ≤ ∏ _a : ↥A, (1 : ℝ) := Finset.prod_le_prod₀
            (fun a _ => (rwSegMat_doubly_stoch hL hd hN hβpos _ _).1 _ _)
            (fun a _ => by
              have hst := rwSegMat_doubly_stoch hL hd hN hβpos (midLayer hd hN r_h 0) (midLen d N r_h (j a))
              calc _ ≤ ∑ y : Tor d L, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a)) y _ :=
                    Finset.single_le_sum (fun y _ => hst.1 y _) (Finset.mem_univ _)
                _ = 1 := hst.2.2 _)
        _ = 1 := Finset.prod_const_one
    have h2_nn : 0 ≤ ∏ a : ↥A, TothGreen.kernel (t_of a) (fun i => φ a.1 i - a.1 i) :=
      Finset.prod_nonneg (fun a _ => TothGreen.kernel_nn (by linarith only [hβpos, ht_ge_β a]) _)
    have h2_le1 : ∏ a : ↥A, TothGreen.kernel (t_of a) (fun i => φ a.1 i - a.1 i) ≤ 1 := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      calc _ ≤ ∏ _a : ↥A, (1 : ℝ) := Finset.prod_le_prod₀
            (fun a _ => TothGreen.kernel_nn (by linarith only [hβpos, ht_ge_β a]) _)
            (fun a _ => (TothGreen.kernel_le (hβ1.trans (ht_ge_β a)) _).trans
              (Real.rpow_le_one_of_one_le_of_nonpos (hβ1.trans (ht_ge_β a)) (by linarith only [hd_nn] : -(d : ℝ) / 2 ≤ 0)))
        _ = 1 := Finset.prod_const_one
    exact abs_le.mpr ⟨by linarith only [h1_nn, h2_le1], by linarith only [h1_le1, h2_nn]⟩


/-- Reindex `∑_{j ∈ lapTuples A₀ N_ent} refMatchMassAt j` to `lapTuples A N_ent` via `redT`. -/
private lemma reindex_refMatchMass {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (A : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → (Fin d → ℤ))
    (N_ent R_box : ℕ) (hA_box : ∀ x ∈ A, x ∈ cubeZ (0 : Fin d → ℤ) R_box)
    (hRL_box : 2 * R_box < L) (r_h : ℕ) (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N) :
    let A₀ : Finset (Tor d L) := A.image (redT (L := L))
    let φ₀ : Tor d L → Tor d L := fun u =>
      if hx : ∃ x ∈ A, redT (L := L) x = u then redT (L := L) (φ (Classical.choose hx)) else u
    (∑ j ∈ lapTuples A₀ N_ent,
      refMatchMassAt hL hd hN β r_h hr1 (by omega) A₀ φ₀ j) =
    ∑ j ∈ lapTuples A N_ent,
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR *
          ∏ a : ↥A, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a))
            (vEnd hL hd hN r_h hr1 (by omega) ωR (redT (L := L) (φ a.1)))
            (uEnd hL hd hN r_h ωL (redT (L := L) a.1)) := by
  intro A₀ φ₀
  have hinj_A : Set.InjOn (redT (L := L)) (A : Set (Fin d → ℤ)) :=
    fun x hx y hy hxy => redT_inj_on_cubeZ hRL_box (hA_box x hx) (hA_box y hy) hxy
  have hφ₀_eq : ∀ x ∈ A, φ₀ (redT (L := L) x) = redT (L := L) (φ x) := by
    intro x hx; dsimp only [φ₀]
    have hex : ∃ y ∈ A, redT (L := L) y = redT (L := L) x := ⟨x, hx, rfl⟩
    simp only [hex, dite_true]
    rw [hinj_A (Classical.choose_spec hex).1 hx (Classical.choose_spec hex).2]
  let eA : ↥A ≃ ↥A₀ :=
    { toFun := fun a => ⟨redT (L := L) a.1, Finset.mem_image_of_mem _ a.2⟩
      invFun := fun u => ⟨Classical.choose (Finset.mem_image.mp u.2),
        (Classical.choose_spec (Finset.mem_image.mp u.2)).1⟩
      left_inv := fun a => Subtype.ext (hinj_A
        (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem (redT (L := L)) a.2))).1 a.2
        (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem (redT (L := L)) a.2))).2)
      right_inv := fun u => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp u.2)).2 }
  refine Finset.sum_bij (fun j _ => fun a : ↥A => j (eA a)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_lapTuples] at hj ⊢
    refine ⟨fun a => hj.1 (eA a), ?_⟩
    rw [Equiv.sum_comp eA j]; exact hj.2
  · intro j₁ _ j₂ _ heq
    funext u; have := congrFun heq (eA.symm u); simpa using this
  · intro j hj
    refine ⟨fun u => j (eA.symm u), ?_, by funext a; simp⟩
    rw [mem_lapTuples] at hj ⊢
    refine ⟨fun u => hj.1 (eA.symm u), ?_⟩
    rw [Equiv.sum_comp eA.symm j]; exact hj.2
  · intro j _
    rw [refMatchMassAt_eq_exp_prod_rwSegMat hL hd hN β hr1 (by omega)]
    apply Finset.sum_congr rfl; intro ωL _
    apply Finset.sum_congr rfl; intro ωR _
    congr 1
    rw [← Equiv.prod_comp eA]
    apply Finset.prod_congr rfl; intro a _
    have ha_eq : (eA a).1 = redT (L := L) a.1 := rfl
    rw [ha_eq, hφ₀_eq a.1 a.2]

private lemma end_bad_jump_prob_le {d m L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβpos : 0 < β) (A : Finset (Fin d → ℤ)) (hAm : A.card ≤ m)
    (R_disp r_h : ℕ) (h4rh : 4 * r_h ≤ N)
    (seq : Fin (2 * d * r_h) → Fin (numLayers d N)) (hinj : Function.Injective seq)
    (pt : (Fin d → ℤ) → Tor d L) :
    edgeProb (L := L) (N := N) (hd := hd) β
      (fun ωe => ¬ (∀ a ∈ A, seqJumps hL hd ωe seq (pt a) (2 * d * r_h) le_rfl ≤ R_disp)) ≤
      (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)) := by
  have h4h_le_β : 4 * ((r_h : ℝ) * (β / (N : ℝ))) ≤ β := by
    have h1 : (4 * (r_h : ℝ)) ≤ (N : ℝ) := by exact_mod_cast h4rh
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h2 : 4 * ((r_h : ℝ) * (β / (N : ℝ))) = (4 * (r_h : ℝ) / (N : ℝ)) * β := by ring
    rw [h2]; exact mul_le_of_le_one_left hβpos.le ((div_le_one hNpos).mpr h1)
  have hbad_single : ∀ u : Tor d L,
      edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωe => ¬ (seqJumps hL hd ωe seq u (2 * d * r_h) le_rfl ≤ R_disp)) ≤
        Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)) := by
    intro u
    have hmono : edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωe => ¬ (seqJumps hL hd ωe seq u (2 * d * r_h) le_rfl ≤ R_disp)) ≤
        edgeProb (L := L) (N := N) (hd := hd) β
          (fun ωe => (R_disp : ℝ) ≤ (seqJumps hL hd ωe seq u (2 * d * r_h) le_rfl : ℝ)) :=
      edgeProb_mono hβpos hN (fun ωe h => by exact_mod_cast (show R_disp ≤ _ by omega))
    have hch := edgeProb_seqJumps_ge_le hL hd hβpos hN hinj u (2 * d * r_h) le_rfl
      (lam := 1) (R := (R_disp : ℝ)) zero_le_one
    have hexp_le : -(1 : ℝ) * (R_disp : ℝ) + ((2 * d * r_h : ℕ) : ℝ) * pEdge β N * (Real.exp 1 - 1) ≤
        -((R_disp : ℝ) - 4 * (d : ℝ) * β) := by
      have hp_le : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
      have he_le : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
      have hhe_nn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2d : ((2 * d * r_h : ℕ) : ℝ) * pEdge β N * (Real.exp 1 - 1) ≤ 4 * (d : ℝ) * β := by
        have hcast : ((2 * d * r_h : ℕ) : ℝ) = 2 * (d : ℝ) * (r_h : ℝ) := by push_cast; ring
        rw [hcast]
        calc 2 * (d : ℝ) * (r_h : ℝ) * pEdge β N * (Real.exp 1 - 1)
            ≤ 2 * (d : ℝ) * (r_h : ℝ) * (β / (N : ℝ)) * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hp_le (by positivity)) he_le hhe_nn (by positivity)
          _ = 4 * (d : ℝ) * ((r_h : ℝ) * (β / (N : ℝ))) := by ring
          _ ≤ 4 * (d : ℝ) * β := mul_le_mul_of_nonneg_left (by linarith only [h4h_le_β, hβpos]) (by positivity)
      linarith only [h2d]
    exact hmono.trans (hch.trans (Real.exp_le_exp.mpr hexp_le))
  have hsub : edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωe => ¬ (∀ a ∈ A, seqJumps hL hd ωe seq (pt a) (2 * d * r_h) le_rfl ≤ R_disp)) ≤
      edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωe => ∃ a ∈ A, ¬ (seqJumps hL hd ωe seq (pt a) (2 * d * r_h) le_rfl ≤ R_disp)) :=
    edgeProb_mono hβpos hN (fun ωe h => by
      push Not at h; obtain ⟨a, ha, hlt⟩ := h; exact ⟨a, ha, by omega⟩)
  refine hsub.trans ((edgeProb_biUnion_le hβpos hN A _).trans ?_)
  calc ∑ a ∈ A, edgeProb (L := L) (N := N) (hd := hd) β
          (fun ωe => ¬ (seqJumps hL hd ωe seq (pt a) (2 * d * r_h) le_rfl ≤ R_disp))
      ≤ ∑ _a ∈ A, Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)) :=
        Finset.sum_le_sum (fun a _ => hbad_single (pt a))
    _ = (A.card : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)) := by simp
    _ ≤ (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hAm) (Real.exp_pos _).le

/-- Per-tuple L¹ shift bound for fixed `j ∈ lapTuples A N_ent`. -/
theorem refMatchMass_L1_per_j {d m L N : ℕ} [NeZero L] (hd : 0 < d) (hL : Even L) (hL4 : 4 ≤ L)
    (hN : 0 < N) {β : ℝ} (hβ1 : 1 ≤ β) (A : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → (Fin d → ℤ))
    (hAm : A.card ≤ m) (N_ent R_box R_disp : ℕ)
    (hA_box : ∀ x ∈ A, x ∈ cubeZ (0 : Fin d → ℤ) R_box)
    (hφ_box : ∀ x ∈ A, φ x ∈ cubeZ (0 : Fin d → ℤ) R_box)
    (hL_disp : 2 * (2 * R_box + 2 * R_disp) ≤ L)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (r_h : ℕ) (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (hh1 : 1 ≤ (r_h : ℝ) * (β / (N : ℝ)))
    (hN_sqrt : 8 * Real.sqrt ((r_h : ℝ) * (β / (N : ℝ))) * β ≤ (N : ℝ))
    (j : ↥A → ℕ) (hj : j ∈ lapTuples A N_ent) :
    (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR *
          |(∏ a : ↥A, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a))
            (vEnd hL hd hN r_h hr1 (by omega) ωR (redT (L := L) (φ a.1)))
            (uEnd hL hd hN r_h ωL (redT (L := L) a.1))) -
           ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i)|) ≤
    (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) * ((d : ℝ) / 2)) *
      ((2 : ℝ) ^ (((d : ℝ) / 2) + 2) * (11 * (d : ℝ) + ((d : ℝ) / 2) + 2)) *
      (3 + 72 * (d : ℝ)) * (∏ a : ↥A, ((j a : ℝ) * β) ^ (-((d : ℝ) / 2))) *
      Real.sqrt (((r_h : ℝ) * (β / (N : ℝ))) / β) +
    (m : ℝ) * ((d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))))) +
    2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)) := by
  let s : ℝ := (d : ℝ) / 2
  let h : ℝ := (r_h : ℝ) * (β / (N : ℝ))
  let C_ker : ℝ := (2 : ℝ) ^ (s + 2) * (11 * (d : ℝ) + s + 2)
  let err_RW : ℝ := (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
    4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))))
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hhpos : 0 < h := lt_of_lt_of_le zero_lt_one hh1
  let dL : EdgeCfg d L N hd → (Fin d → ℤ) → (Fin d → ℤ) := fun ωL x =>
    seqDisp hL hd ωL (fwdEndSeq hd hN r_h) (redT (L := L) x) (2 * d * r_h) le_rfl
  let dR : EdgeCfg d L N hd → (Fin d → ℤ) → (Fin d → ℤ) := fun ωR y =>
    seqDisp hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (redT (L := L) y) (2 * d * r_h) le_rfl
  let GoodL : EdgeCfg d L N hd → Prop := fun ωL =>
    ∀ a ∈ A, seqJumps hL hd ωL (fwdEndSeq hd hN r_h) (redT (L := L) a) (2 * d * r_h) le_rfl ≤ R_disp
  let GoodR : EdgeCfg d L N hd → Prop := fun ωR =>
    ∀ a ∈ A, seqJumps hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (redT (L := L) (φ a)) (2 * d * r_h) le_rfl ≤ R_disp
  have hBadL_le : edgeProb (L := L) (N := N) (hd := hd) β (fun ωL => ¬ GoodL ωL) ≤
      (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)) :=
    end_bad_jump_prob_le hL hd hN hβpos A hAm R_disp r_h h4rh (fwdEndSeq hd hN r_h)
      (fwdRoundSeq_injective (s₀ := sLStart hd hN) (M := r_h) (by omega)) (fun a => redT (L := L) a)
  have hBadR_le : edgeProb (L := L) (N := N) (hd := hd) β (fun ωR => ¬ GoodR ωR) ≤
      (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)) :=
    end_bad_jump_prob_le hL hd hN hβpos A hAm R_disp r_h h4rh (bwdEndSeq hd hN r_h hr1 (by omega))
      (bwdRoundSeq_injective (s₀ := sRStart hd hN r_h hr1 (by omega)) (M := r_h) (by omega))
      (fun a => redT (L := L) (φ a))
  have hradL : ∀ a : ↥A, edgeExp β (fun ωL => TothGreen.radius (dL ωL a.1)) ≤ 36 * (d : ℝ) * Real.sqrt h := by
    intro a
    have hres := edgeExp_roundDisp_radius_le hL hd hN hβpos (sLStart hd hN) (by simp [sLStart])
      r_h (by omega) true (redT (L := L) a.1) hh1 hN_sqrt
    simpa only [ite_true, dL, fwdEndSeq, h] using hres
  have hradR : ∀ a : ↥A, edgeExp β (fun ωR => TothGreen.radius (dR ωR (φ a.1))) ≤ 36 * (d : ℝ) * Real.sqrt h := by
    intro a
    have hsR_mod : (sRStart hd hN r_h hr1 (by omega)).val % (2 * d) = 0 := by
      dsimp only [sRStart]; exact Nat.mul_mod_right _ _
    have hres := edgeExp_roundDisp_radius_le hL hd hN hβpos (sRStart hd hN r_h hr1 (by omega)) hsR_mod
      r_h (by omega) false (redT (L := L) (φ a.1)) hh1 hN_sqrt
    simpa only [Bool.false_eq_true, ite_false, dR, bwdEndSeq, h] using hres
  have hcoeff_nn : 0 ≤ (2 : ℝ) ^ ((m : ℝ) * s) * C_ker * (∏ a : ↥A, ((j a : ℝ) * β) ^ (-s)) :=
    mul_nonneg (mul_nonneg (by positivity) (by dsimp only [C_ker]; positivity))
      (Finset.prod_nonneg (fun a _ => Real.rpow_nonneg (by positivity) _))
  have herr_nn : 0 ≤ (m : ℝ) * err_RW := by dsimp only [err_RW]; positivity
  have hres := refMatchMass_L1_avg_bound hd hN hβpos hhpos A hAm
    (fun ωL ωR => ∏ a : ↥A, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a))
      (vEnd hL hd hN r_h hr1 (by omega) ωR (redT (L := L) (φ a.1)))
      (uEnd hL hd hN r_h ωL (redT (L := L) a.1)))
    (∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i))
    ((m : ℝ) * err_RW)
    ((2 : ℝ) ^ ((m : ℝ) * s) * C_ker * (∏ a : ↥A, ((j a : ℝ) * β) ^ (-s)))
    ((m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)))
    hcoeff_nn herr_nn GoodL GoodR
    (fun ωL a => TothGreen.radius (dL ωL a.1))
    (fun ωR a => TothGreen.radius (dR ωR (φ a.1)))
    (fun _ _ => by unfold TothGreen.radius; positivity)
    (fun _ _ => by unfold TothGreen.radius; positivity)
    (fun ωL ωR hL_ok hR_ok => (refMatchMass_pt_bound hd hL hL4 hN hβ1 A φ hAm N_ent R_box R_disp
      hA_box hφ_box hL_disp hL_tail r_h hr1 h4rh hh1 j hj ωL ωR).1 hL_ok hR_ok)
    (fun ωL ωR => (refMatchMass_pt_bound hd hL hL4 hN hβ1 A φ hAm N_ent R_box R_disp
      hA_box hφ_box hL_disp hL_tail r_h hr1 h4rh hh1 j hj ωL ωR).2)
    hBadL_le hBadR_le hradL hradR
  refine hres.trans_eq ?_
  dsimp only [s, h, C_ker, err_RW]; ring

/-- Uniform L¹ end-piece shift comparison summed over `j ∈ lapTuples A N_ent`. -/
theorem refMatchMass_L1_approx_kernel {d : ℕ} (hd3 : 3 ≤ d) (m : ℕ) (hm1 : 1 ≤ m) :
    ∃ C_sh : ℝ, 0 < C_sh ∧
      ∀ {β : ℝ}, 1 ≤ β →
      ∀ (A : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → (Fin d → ℤ)),
        A.Nonempty → A.card ≤ m →
      ∀ (N_ent R_box R_disp : ℕ),
        (∀ x ∈ A, x ∈ cubeZ (0 : Fin d → ℤ) R_box) →
        (∀ x ∈ A, φ x ∈ cubeZ (0 : Fin d → ℤ) R_box) →
        5 * (d : ℝ) * β ≤ (R_disp : ℝ) →
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N)
        (hRL_box : 2 * R_box < L)
        (hL_disp : 2 * (2 * R_box + 2 * R_disp) ≤ L)
        (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
        (r_h : ℕ) (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N),
        let h : ℝ := (r_h : ℝ) * (β / (N : ℝ))
        1 ≤ h →
        8 * Real.sqrt h * β ≤ (N : ℝ) →
        let err_RW : ℝ := (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
          4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))))
        ∑ j ∈ lapTuples A N_ent,
          ∑ ωL : EdgeCfg d L N (by omega), ∑ ωR : EdgeCfg d L N (by omega),
            edgeMass β ωL * edgeMass β ωR *
              |(∏ a : ↥A, rwSegMat (L := L) (by omega) β (midLayer (by omega) hN r_h 0) (midLen d N r_h (j a))
                (vEnd hL (by omega) hN r_h hr1 (by omega) ωR (redT (L := L) (φ a.1)))
                (uEnd hL (by omega) hN r_h ωL (redT (L := L) a.1))) -
               ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i)| ≤
          C_sh * β ^ (-((A.card : ℝ) * ((d : ℝ) / 2))) * Real.sqrt (h / β) +
          ((lapTuples A N_ent).card : ℝ) *
            ((m : ℝ) * err_RW + 2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β))) := by
  have hd : 0 < d := by omega
  let s : ℝ := (d : ℝ) / 2
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  let Z : ℝ := max 1 (∑' k : ℕ, ((k : ℝ) + 1) ^ (-s))
  let C_ker : ℝ := (2 : ℝ) ^ (s + 2) * (11 * (d : ℝ) + s + 2)
  let C_sh : ℝ := (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) * s) * C_ker * (3 + 72 * (d : ℝ)) * Z ^ m
  have hZ1 : 1 ≤ Z := le_max_left _ _
  have hCsh_pos : 0 < C_sh := by dsimp only [C_sh, C_ker]; positivity
  refine ⟨C_sh, hCsh_pos, ?_⟩
  intro β hβ1 A φ _ hAm N_ent R_box R_disp hA_box hφ_box _ L N _ hL hL4 hN
    _ hL_disp hL_tail r_h hr1 h4rh h hh1 hN_sqrt err_RW
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hsum_pow : ∑ j ∈ lapTuples A N_ent, (∏ a : ↥A, ((j a : ℝ) * β) ^ (-s)) ≤
      Z ^ m * β ^ (-((A.card : ℝ) * s)) :=
    sum_lapTuples_rpow_le hd3 hβpos A hAm N_ent
  refine (Finset.sum_le_sum (fun j hj =>
    refMatchMass_L1_per_j hd hL hL4 hN hβ1 A φ hAm N_ent R_box R_disp hA_box hφ_box hL_disp hL_tail
      r_h hr1 h4rh hh1 hN_sqrt j hj)).trans ?_
  let A_c : ℝ := (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) * s) * C_ker * (3 + 72 * (d : ℝ)) * Real.sqrt (h / β)
  let B_c : ℝ := (m : ℝ) * err_RW + 2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β))
  have hsum_rew : ∑ j ∈ lapTuples A N_ent,
        ((m : ℝ) * (2 : ℝ) ^ ((m : ℝ) * ((d : ℝ) / 2)) *
          ((2 : ℝ) ^ (((d : ℝ) / 2) + 2) * (11 * (d : ℝ) + ((d : ℝ) / 2) + 2)) *
          (3 + 72 * (d : ℝ)) * (∏ a : ↥A, ((j a : ℝ) * β) ^ (-((d : ℝ) / 2))) *
          Real.sqrt (((r_h : ℝ) * (β / (N : ℝ))) / β) +
        (m : ℝ) * ((d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
          4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))))) +
        2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β))) =
      A_c * (∑ j ∈ lapTuples A N_ent, ∏ a : ↥A, ((j a : ℝ) * β) ^ (-s)) +
        ((lapTuples A N_ent).card : ℝ) * B_c := by
    have hpt : ∀ j ∈ lapTuples A N_ent,
        (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) * ((d : ℝ) / 2)) *
          ((2 : ℝ) ^ (((d : ℝ) / 2) + 2) * (11 * (d : ℝ) + ((d : ℝ) / 2) + 2)) *
          (3 + 72 * (d : ℝ)) * (∏ a : ↥A, ((j a : ℝ) * β) ^ (-((d : ℝ) / 2))) *
          Real.sqrt (((r_h : ℝ) * (β / (N : ℝ))) / β) +
        (m : ℝ) * ((d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
          4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))))) +
        2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)) =
        A_c * (∏ a : ↥A, ((j a : ℝ) * β) ^ (-s)) + B_c := fun j _ => by
      dsimp only [A_c, B_c, s, h, C_ker, err_RW]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_rew]
  have hAc_nn : 0 ≤ A_c := by dsimp only [A_c, C_ker]; positivity
  have hle := add_le_add (mul_le_mul_of_nonneg_left hsum_pow hAc_nn)
    (le_refl (((lapTuples A N_ent).card : ℝ) * B_c))
  exact hle.trans_eq (by dsimp only [A_c, B_c, C_sh, s]; ring)

set_option maxHeartbeats 400000 in
private lemma refMatchMass_per_j {d m L N : ℕ} [NeZero L] (hd : 0 < d) (hL : Even L) (hL4 : 4 ≤ L)
    (hN : 0 < N) {β : ℝ} (hβ1 : 1 ≤ β) (A : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → (Fin d → ℤ))
    (hAm : A.card ≤ m) (N_ent R_box R_disp : ℕ)
    (hA_box : ∀ x ∈ A, x ∈ cubeZ (0 : Fin d → ℤ) R_box)
    (hφ_box : ∀ x ∈ A, φ x ∈ cubeZ (0 : Fin d → ℤ) R_box)
    (hL_disp : 2 * (2 * R_box + 2 * R_disp) ≤ L)
    (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
    (r_h : ℕ) (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (hh1 : 1 ≤ (r_h : ℝ) * (β / (N : ℝ)))
    (hN_sqrt : 8 * Real.sqrt ((r_h : ℝ) * (β / (N : ℝ))) * β ≤ (N : ℝ))
    (j : ↥A → ℕ) (hj : j ∈ lapTuples A N_ent) :
    |(∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR *
          ∏ a : ↥A, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a))
            (vEnd hL hd hN r_h hr1 (by omega) ωR (redT (L := L) (φ a.1)))
            (uEnd hL hd hN r_h ωL (redT (L := L) a.1))) -
      ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i)| ≤
    (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) * ((d : ℝ) / 2)) *
      ((2 : ℝ) ^ (((d : ℝ) / 2) + 2) * (11 * (d : ℝ) + ((d : ℝ) / 2) + 2)) *
      (3 + 72 * (d : ℝ)) * (∏ a : ↥A, ((j a : ℝ) * β) ^ (-((d : ℝ) / 2))) *
      Real.sqrt (((r_h : ℝ) * (β / (N : ℝ))) / β) +
    (m : ℝ) * ((d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))))) +
    2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)) := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  set f : EdgeCfg d L N hd → EdgeCfg d L N hd → ℝ := fun ωL ωR =>
    ∏ a : ↥A, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a))
      (vEnd hL hd hN r_h hr1 (by omega) ωR (redT (L := L) (φ a.1)))
      (uEnd hL hd hN r_h ωL (redT (L := L) a.1))
  set cT : ℝ := ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i)
  have hE_c : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR * cT) = cT := by
    have : ∀ ωL ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR * cT = (edgeMass β ωL * cT) * edgeMass β ωR :=
      fun _ _ => by ring
    simp_rw [this, ← Finset.mul_sum, sum_edgeMass_eq_one (L := L), mul_one, ← Finset.sum_mul,
      sum_edgeMass_eq_one (L := L), one_mul]
  have hsub : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR * f ωL ωR) - cT =
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR * (f ωL ωR - cT) := by
    conv_lhs => rw [← hE_c]
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ωL _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ωR _; ring
  rw [hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : (∑ ωL : EdgeCfg d L N hd,
        |∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR * (f ωL ωR - cT)|) ≤
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR * |f ωL ωR - cT| := by
    apply Finset.sum_le_sum; intro ωL _
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun ωR _ => ?_))
    rw [abs_mul, abs_of_nonneg (mul_nonneg (edgeMass_nonneg hβpos hN ωL) (edgeMass_nonneg hβpos hN ωR))]
  exact h1.trans (by
    dsimp only [f, cT]
    exact refMatchMass_L1_per_j hd hL hL4 hN hβ1 A φ hAm N_ent R_box R_disp hA_box hφ_box
      hL_disp hL_tail r_h hr1 h4rh hh1 hN_sqrt j hj)

/-- Uniform end-piece shift comparison between `∑_{j ∈ lapTuples A₀ N_ent} refMatchMassAt j`
and `∑_{j ∈ lapTuples A N_ent} ∏ a, TothGreen.kernel (j a * β) (φ a - a)`. -/
theorem refMatchMass_approx_kernel {d : ℕ} (hd3 : 3 ≤ d) (m : ℕ) (hm1 : 1 ≤ m) :
    ∃ C_sh : ℝ, 0 < C_sh ∧
      ∀ {β : ℝ}, 1 ≤ β →
      ∀ (A : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → (Fin d → ℤ)),
        A.Nonempty → A.card ≤ m →
      ∀ (N_ent R_box R_disp : ℕ),
        (∀ x ∈ A, x ∈ cubeZ (0 : Fin d → ℤ) R_box) →
        (∀ x ∈ A, φ x ∈ cubeZ (0 : Fin d → ℤ) R_box) →
        5 * (d : ℝ) * β ≤ (R_disp : ℝ) →
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hL4 : 4 ≤ L) (hN : 0 < N)
        (hRL_box : 2 * R_box < L)
        (hL_disp : 2 * (2 * R_box + 2 * R_disp) ≤ L)
        (hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ))
        (r_h : ℕ) (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N),
        let h : ℝ := (r_h : ℝ) * (β / (N : ℝ))
        1 ≤ h →
        8 * Real.sqrt h * β ≤ (N : ℝ) →
        let A₀ : Finset (Tor d L) := A.image (redT (L := L))
        let φ₀ : Tor d L → Tor d L := fun u =>
          if hx : ∃ x ∈ A, redT (L := L) x = u then redT (L := L) (φ (Classical.choose hx)) else u
        let err_RW : ℝ := (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
          4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))))
        |∑ j ∈ lapTuples A₀ N_ent,
            refMatchMassAt hL (by omega) hN β r_h hr1 (by omega) A₀ φ₀ j -
          ∑ j ∈ lapTuples A N_ent,
            ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i)| ≤
          C_sh * β ^ (-((A.card : ℝ) * ((d : ℝ) / 2))) * Real.sqrt (h / β) +
          ((lapTuples A N_ent).card : ℝ) *
            ((m : ℝ) * err_RW + 2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β))) := by
  have hd : 0 < d := by omega
  let s : ℝ := (d : ℝ) / 2
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  let Z : ℝ := max 1 (∑' k : ℕ, ((k : ℝ) + 1) ^ (-s))
  let C_ker : ℝ := (2 : ℝ) ^ (s + 2) * (11 * (d : ℝ) + s + 2)
  let C_sh : ℝ := (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) * s) * C_ker * (3 + 72 * (d : ℝ)) * Z ^ m
  have hZ1 : 1 ≤ Z := le_max_left _ _
  have hCsh_pos : 0 < C_sh := by dsimp only [C_sh, C_ker]; positivity
  refine ⟨C_sh, hCsh_pos, ?_⟩
  intro β hβ1 A φ _ hAm N_ent R_box R_disp hA_box hφ_box _ L N _ hL hL4 hN
    hRL_box hL_disp hL_tail r_h hr1 h4rh h hh1 hN_sqrt A₀ φ₀ err_RW
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hreindex := reindex_refMatchMass hL hd hN β A φ N_ent R_box hA_box hRL_box r_h hr1 h4rh
  dsimp only at hreindex
  rw [hreindex, ← Finset.sum_sub_distrib]
  have hsum_pow : ∑ j ∈ lapTuples A N_ent, (∏ a : ↥A, ((j a : ℝ) * β) ^ (-s)) ≤
      Z ^ m * β ^ (-((A.card : ℝ) * s)) :=
    sum_lapTuples_rpow_le hd3 hβpos A hAm N_ent
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun j hj =>
    refMatchMass_per_j hd hL hL4 hN hβ1 A φ hAm N_ent R_box R_disp hA_box hφ_box hL_disp hL_tail
      r_h hr1 h4rh hh1 hN_sqrt j hj)).trans ?_
  let A_c : ℝ := (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) * s) * C_ker * (3 + 72 * (d : ℝ)) * Real.sqrt (h / β)
  let B_c : ℝ := (m : ℝ) * err_RW + 2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β))
  have hsum_rew : ∑ j ∈ lapTuples A N_ent,
        ((m : ℝ) * (2 : ℝ) ^ ((m : ℝ) * ((d : ℝ) / 2)) *
          ((2 : ℝ) ^ (((d : ℝ) / 2) + 2) * (11 * (d : ℝ) + ((d : ℝ) / 2) + 2)) *
          (3 + 72 * (d : ℝ)) * (∏ a : ↥A, ((j a : ℝ) * β) ^ (-((d : ℝ) / 2))) *
          Real.sqrt (((r_h : ℝ) * (β / (N : ℝ))) / β) +
        (m : ℝ) * ((d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
          4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))))) +
        2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β))) =
      A_c * (∑ j ∈ lapTuples A N_ent, ∏ a : ↥A, ((j a : ℝ) * β) ^ (-s)) +
        ((lapTuples A N_ent).card : ℝ) * B_c := by
    have hpt : ∀ j ∈ lapTuples A N_ent,
        (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) * ((d : ℝ) / 2)) *
          ((2 : ℝ) ^ (((d : ℝ) / 2) + 2) * (11 * (d : ℝ) + ((d : ℝ) / 2) + 2)) *
          (3 + 72 * (d : ℝ)) * (∏ a : ↥A, ((j a : ℝ) * β) ^ (-((d : ℝ) / 2))) *
          Real.sqrt (((r_h : ℝ) * (β / (N : ℝ))) / β) +
        (m : ℝ) * ((d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
          4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))))) +
        2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)) =
        A_c * (∏ a : ↥A, ((j a : ℝ) * β) ^ (-s)) + B_c := fun j _ => by
      dsimp only [A_c, B_c, s, h, C_ker, err_RW]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_rew]
  have hAc_nn : 0 ≤ A_c := by dsimp only [A_c, C_ker]; positivity
  have hle := add_le_add (mul_le_mul_of_nonneg_left hsum_pow hAc_nn)
    (le_refl (((lapTuples A N_ent).card : ℝ) * B_c))
  exact hle.trans_eq (by dsimp only [A_c, B_c, C_sh, s]; ring)

end
end TothJBE
