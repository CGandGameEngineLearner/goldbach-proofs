import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.NonSplitLift

/-!
# RankLift

Reduces non-split quadratics of rank 2 (`exists_prime_lift_rank2`) and rank ≥ 3
(`exists_prime_lift_rank3`) to `exists_prime_lift_conic2`, yielding the unified theorem
`exists_prime_lift_nonsplit`.
-/

namespace PrimeQuadraticDecision

section SplitFromRank2

/-- If `I.card = 2`, `minorDet M I ≠ 0`, and `-minorDet M I` is a rational square,
then `quadSplit p` holds! -/
lemma quadSplit_of_rank2_det_neg_sq (p : QuadInput) (I : Finset (Fin p.1))
    (hI_card : I.card = 2) (hI_det : minorDet (quadMat p) I ≠ 0)
    (hker : ∀ k : Fin p.1, ∀ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) I k j = 0)
    (r : ℚ) (hr : r ^ 2 = -(minorDet (quadMat p) I : ℚ)) :
    quadSplit p := by
  classical
  let Δ : ℤ := minorDet (quadMat p) I
  have hΔQ : (Δ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hI_det
  have hr_ne : r ≠ 0 := by
    intro hr0; rw [hr0, zero_pow (by decide : 2 ≠ 0)] at hr
    exact hΔQ (by linarith)
  obtain ⟨i₁, i₂, hi_ne, hI_eq⟩ := Finset.card_eq_two.mp hI_card
  have hi₁ : i₁ ∈ I := hI_eq ▸ Finset.mem_insert_self _ _
  have hi₂ : i₂ ∈ I := hI_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let a : ℤ := quadMat p i₁ i₁
  let b : ℤ := quadMat p i₁ i₂
  let c : ℤ := quadMat p i₂ i₂
  have hΔ_eq : Δ = a * c - b ^ 2 := by
    let e : Fin 2 ≃ I :=
      { toFun := fun k => if k = 0 then ⟨i₁, hi₁⟩ else ⟨i₂, hi₂⟩
        invFun := fun j => if j.1 = i₁ then 0 else 1
        left_inv := fun k => by fin_cases k <;> simp [hi_ne.symm]
        right_inv := fun ⟨j, hj⟩ => by
          rw [hI_eq] at hj
          rcases Finset.mem_insert.mp hj with rfl | hj2
          · simp
          · apply Subtype.ext; simp [Finset.mem_singleton.mp hj2, hi_ne.symm] }
    have h1 : Δ = ((minorMat (quadMat p) I).reindex e.symm e.symm).det := by
      dsimp [Δ, minorDet]; exact (Matrix.det_reindex_self e.symm (minorMat (quadMat p) I)).symm
    rw [h1, Matrix.det_fin_two]
    simp [minorMat, e, a, b, c, quadMat_symm p i₂ i₁, sq]
  -- Homogeneous linear forms v_lin j x = Δ * x j - ∑_{k ∉ I} x k * kerVec k j
  let v_lin : Fin p.1 → (Fin p.1 → ℚ) → ℚ := fun j x =>
    (Δ : ℚ) * x j - ∑ k : Fin p.1, if k ∈ I then 0 else x k * (kerVec (quadMat p) I k j : ℚ)
  have hquad_2 : ∀ x : Fin p.1 → ℚ,
      2 * (Δ : ℚ) ^ 2 * quadEval p 0 x =
      (a : ℚ) * (v_lin i₁ x) ^ 2 + 2 * (b : ℚ) * (v_lin i₁ x) * (v_lin i₂ x) + (c : ℚ) * (v_lin i₂ x) ^ 2 := by
    intro x
    let v : Fin p.1 → ℚ := fun j => (Δ : ℚ) * x j
    let v' : Fin p.1 → ℚ := fun j => v_lin j x
    have h0 : 2 * (Δ : ℚ) ^ 2 * quadEval p 0 x =
        ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v i * v j := by
      rw [show 2 * (Δ : ℚ) ^ 2 * quadEval p 0 x = (Δ : ℚ) ^ 2 * (2 * quadEval p 0 x) by ring,
          two_mul_quadEval_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by dsimp [v]; ring
    rw [h0]
    have hv'_out : ∀ j, j ∉ I → v' j = 0 := by
      intro j hj
      dsimp [v', v_lin]
      rw [Finset.sum_eq_single j]
      · simp [hj, kerVec]; ring
      · intro k _ hkj
        by_cases hk : k ∈ I
        · simp [hk]
        · simp [hk, kerVec, hkj.symm, hj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hMv' : ∀ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v' j =
        ∑ j : Fin p.1, (quadMat p i j : ℚ) * v j := by
      intro i
      dsimp [v', v_lin, v]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      suffices ∑ j : Fin p.1, (quadMat p i j : ℚ) *
          (∑ k : Fin p.1, if k ∈ I then 0 else x k * (kerVec (quadMat p) I k j : ℚ)) = 0 by linarith
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro k _
      by_cases hk : k ∈ I
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        have h1 : ∑ j : Fin p.1, (quadMat p i j : ℚ) * (x k * (kerVec (quadMat p) I k j : ℚ)) =
            x k * ∑ j : Fin p.1, (quadMat p i j : ℚ) * (kerVec (quadMat p) I k j : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, show ∑ j : Fin p.1, (quadMat p i j : ℚ) * (kerVec (quadMat p) I k j : ℚ) = 0 from by
          exact_mod_cast hker k i, mul_zero]
    have hQeq : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v i * v j =
        ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v' i * v' j := by
      calc ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v i * v j
          = ∑ i : Fin p.1, v i * ∑ j : Fin p.1, (quadMat p i j : ℚ) * v j := by
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin p.1, v i * ∑ j : Fin p.1, (quadMat p i j : ℚ) * v' j := by
            refine Finset.sum_congr rfl fun i _ => by rw [hMv' i]
        _ = ∑ j : Fin p.1, v' j * ∑ i : Fin p.1, (quadMat p j i : ℚ) * v i := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [quadMat_symm p i j]; ring
        _ = ∑ j : Fin p.1, v' j * ∑ i : Fin p.1, (quadMat p j i : ℚ) * v' i := by
            refine Finset.sum_congr rfl fun j _ => by rw [hMv' j]
        _ = ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v' i * v' j := by
            simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hQeq]
    have hsum_I : ∀ f : Fin p.1 → ℚ, (∀ j, j ∉ I → f j = 0) → ∑ j : Fin p.1, f j = f i₁ + f i₂ := by
      intro f hf
      rw [show ∑ j : Fin p.1, f j = ∑ j ∈ I, f j from
        (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hf j hj)).symm,
        hI_eq, Finset.sum_pair hi_ne]
    rw [hsum_I _ (fun i hi => by simp [hv'_out i hi]),
        hsum_I _ (fun j hj => by simp [hv'_out j hj]),
        hsum_I _ (fun j hj => by simp [hv'_out j hj])]
    dsimp [a, b, c, v']; rw [quadMat_symm p i₂ i₁]; ring
  let β₁ : Fin p.1 → ℚ := fun k => (if k = i₁ then (Δ : ℚ) else 0) - (if k ∈ I then 0 else (kerVec (quadMat p) I k i₁ : ℚ))
  let β₂ : Fin p.1 → ℚ := fun k => (if k = i₂ then (Δ : ℚ) else 0) - (if k ∈ I then 0 else (kerVec (quadMat p) I k i₂ : ℚ))
  have hβ₁_i1 : β₁ i₁ = (Δ : ℚ) := by simp [β₁, hi₁]
  have hβ₁_i2 : β₁ i₂ = 0 := by simp [β₁, hi₂, hi_ne.symm]
  have hβ₂_i1 : β₂ i₁ = 0 := by simp [β₂, hi₁, hi_ne]
  have hβ₂_i2 : β₂ i₂ = (Δ : ℚ) := by simp [β₂, hi₂]
  have hv₁_eq : ∀ x, v_lin i₁ x = ∑ k, β₁ k * x k := fun x => by
    dsimp [v_lin, β₁]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ k : Fin p.1, (if k = i₁ then (Δ : ℚ) else 0) * x k = (Δ : ℚ) * x i₁ := by
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ i₁) h
    have h2 : ∑ k : Fin p.1, (if k ∈ I then 0 else (kerVec (quadMat p) I k i₁ : ℚ)) * x k =
        ∑ k : Fin p.1, if k ∈ I then 0 else x k * (kerVec (quadMat p) I k i₁ : ℚ) :=
      Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [h1, h2]
  have hv₂_eq : ∀ x, v_lin i₂ x = ∑ k, β₂ k * x k := fun x => by
    dsimp [v_lin, β₂]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ k : Fin p.1, (if k = i₂ then (Δ : ℚ) else 0) * x k = (Δ : ℚ) * x i₂ := by
      rw [Finset.sum_eq_single i₂]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ i₂) h
    have h2 : ∑ k : Fin p.1, (if k ∈ I then 0 else (kerVec (quadMat p) I k i₂ : ℚ)) * x k =
        ∑ k : Fin p.1, if k ∈ I then 0 else x k * (kerVec (quadMat p) I k i₂ : ℚ) :=
      Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [h1, h2]
  have h2Δ : 2 * (Δ : ℚ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΔQ)
  have hΔ_r : (a : ℚ) * (c : ℚ) - (b : ℚ) ^ 2 = -r ^ 2 := by
    have h1 : (Δ : ℚ) = (a : ℚ) * (c : ℚ) - (b : ℚ) ^ 2 := by exact_mod_cast hΔ_eq
    linarith
  by_cases ha : a ≠ 0
  · have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
    let s := 2 * (Δ : ℚ) ^ 2 * (a : ℚ)
    have hs : s ≠ 0 := mul_ne_zero h2Δ haQ
    refine ⟨fun k => ((a : ℚ) * β₁ k + ((b : ℚ) + r) * β₂ k) / s,
      fun k => (a : ℚ) * β₁ k + ((b : ℚ) - r) * β₂ k, ⟨i₁, i₂, ?_⟩, fun x => ?_⟩
    · dsimp only; rw [hβ₁_i1, hβ₁_i2, hβ₂_i1, hβ₂_i2]
      intro heq
      have hne : -r = 0 := by
        have h1 : (((a : ℚ) * (Δ : ℚ) + ((b : ℚ) + r) * 0) / s) * ((a : ℚ) * 0 + ((b : ℚ) - r) * (Δ : ℚ)) -
            (((a : ℚ) * 0 + ((b : ℚ) + r) * (Δ : ℚ)) / s) * ((a : ℚ) * (Δ : ℚ) + ((b : ℚ) - r) * 0) = 0 :=
          sub_eq_zero.mpr heq
        dsimp [s] at h1; field_simp [h2Δ, haQ] at h1
        have h2 : -2 * r * (a : ℚ) * (Δ : ℚ) ^ 2 = 0 := by linarith
        have h3 : 2 * (a : ℚ) * (Δ : ℚ) ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) haQ) (pow_ne_zero 2 hΔQ)
        have h4 : (-r) * (2 * (a : ℚ) * (Δ : ℚ) ^ 2) = 0 := by linarith
        exact (mul_eq_zero.mp h4).resolve_right h3
      exact hr_ne (by linarith)
    · have hq := hquad_2 x
      rw [hv₁_eq x, hv₂_eq x] at hq
      have hlin1 : ∑ k, ((a : ℚ) * β₁ k + ((b : ℚ) + r) * β₂ k) / s * x k =
          ((a : ℚ) * (∑ k, β₁ k * x k) + ((b : ℚ) + r) * (∑ k, β₂ k * x k)) / s := by
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1; simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hlin2 : ∑ k, ((a : ℚ) * β₁ k + ((b : ℚ) - r) * β₂ k) * x k =
          (a : ℚ) * (∑ k, β₁ k * x k) + ((b : ℚ) - r) * (∑ k, β₂ k * x k) := by
        simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin1, hlin2]
      dsimp [s]
      field_simp [h2Δ, haQ]
      linear_combination (a : ℚ) * hq + (∑ k, β₂ k * x k) ^ 2 * hΔ_r
  · push Not at ha
    by_cases hc : c ≠ 0
    · have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
      let s := 2 * (Δ : ℚ) ^ 2 * (c : ℚ)
      refine ⟨fun k => ((c : ℚ) * β₂ k + ((b : ℚ) + r) * β₁ k) / s,
        fun k => (c : ℚ) * β₂ k + ((b : ℚ) - r) * β₁ k, ⟨i₁, i₂, ?_⟩, fun x => ?_⟩
      · dsimp only; rw [hβ₁_i1, hβ₁_i2, hβ₂_i1, hβ₂_i2]
        intro heq
        have h1 : (((c : ℚ) * 0 + ((b : ℚ) + r) * (Δ : ℚ)) / s) * ((c : ℚ) * (Δ : ℚ) + ((b : ℚ) - r) * 0) -
            (((c : ℚ) * (Δ : ℚ) + ((b : ℚ) + r) * 0) / s) * ((c : ℚ) * 0 + ((b : ℚ) - r) * (Δ : ℚ)) = 0 :=
          sub_eq_zero.mpr heq
        dsimp [s] at h1; field_simp [h2Δ, hcQ] at h1
        have h3 : 2 * (c : ℚ) * (Δ : ℚ) ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hcQ) (pow_ne_zero 2 hΔQ)
        have h4 : r * (2 * (c : ℚ) * (Δ : ℚ) ^ 2) = 0 := by linarith
        exact hr_ne ((mul_eq_zero.mp h4).resolve_right h3)
      · have hq := hquad_2 x
        rw [hv₁_eq x, hv₂_eq x] at hq
        have hlin1 : ∑ k, ((c : ℚ) * β₂ k + ((b : ℚ) + r) * β₁ k) / s * x k =
            ((c : ℚ) * (∑ k, β₂ k * x k) + ((b : ℚ) + r) * (∑ k, β₁ k * x k)) / s := by
          simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
          congr 1; simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hlin2 : ∑ k, ((c : ℚ) * β₂ k + ((b : ℚ) - r) * β₁ k) * x k =
            (c : ℚ) * (∑ k, β₂ k * x k) + ((b : ℚ) - r) * (∑ k, β₁ k * x k) := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hlin1, hlin2]
        dsimp [s]
        field_simp [h2Δ, hcQ]
        linear_combination (c : ℚ) * hq + (∑ k, β₁ k * x k) ^ 2 * hΔ_r
    · push Not at hc
      have hbQ : (b : ℚ) ≠ 0 := by
        intro hb0
        have h1 : (Δ : ℚ) = (a : ℚ) * (c : ℚ) - (b : ℚ) ^ 2 := by exact_mod_cast hΔ_eq
        rw [ha, hc, Int.cast_zero, hb0] at h1
        exact hΔQ (by linarith)
      refine ⟨fun k => (2 * (b : ℚ) * β₁ k) / (2 * (Δ : ℚ) ^ 2), β₂, ⟨i₁, i₂, ?_⟩, fun x => ?_⟩
      · dsimp only; rw [hβ₁_i1, hβ₁_i2, hβ₂_i1, hβ₂_i2]
        intro heq
        have h1 : (2 * (b : ℚ) * (Δ : ℚ)) / (2 * (Δ : ℚ) ^ 2) * (Δ : ℚ) = 0 := by
          simpa using heq
        field_simp [h2Δ] at h1
        exact hbQ h1
      · have hq := hquad_2 x
        rw [hv₁_eq x, hv₂_eq x, ha, hc, Int.cast_zero, zero_mul, zero_mul, zero_add, add_zero] at hq
        have hlin1 : ∑ k, (2 * (b : ℚ) * β₁ k) / (2 * (Δ : ℚ) ^ 2) * x k =
            (2 * (b : ℚ) * (∑ k, β₁ k * x k)) / (2 * (Δ : ℚ) ^ 2) := by
          simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
          congr 1; simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [hlin1]; field_simp [h2Δ]; linear_combination hq / 2

end SplitFromRank2

section Rank2Lift

/-- Lifting a non-split rank-2 quadratic `p` (`I.card = 2`, `N ≠ 0`, `¬ quadSplit p`). -/
theorem exists_prime_lift_rank2 (p : QuadInput) (I : Finset (Fin p.1))
    (hI_card : I.card = 2) (hI_det : minorDet (quadMat p) I ≠ 0)
    (hker : ∀ k : Fin p.1, ∀ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) I k j = 0)
    (hin : ∀ k : Fin p.1, ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) I k j = 0)
    (hnot_split : ¬ quadSplit p)
    (hN : matQ (quadMat p) (centerVec (quadMat p) (quadLin p) I) -
      2 * (minorDet (quadMat p) I) ^ 2 * quadConst p ≠ 0)
    (hxQ : ∃ x : Fin p.1 → ℚ, quadEval p 1 x = 0)
    (SList : List ℕ) (hSList : ∀ q ∈ SList, q.Prime ∧ Odd q)
    (F : List (ℕ × ℕ)) (hF : ∀ pr ∈ F, pr.1.Prime ∧ Odd pr.2 ∧ pr.1 ∉ SList)
    (hloc : ∀ q : ℕ, q.Prime → q ∉ SList →
      q ∣ (2 * (minorDet (quadMat p) I).natAbs *
        (matQ (quadMat p) (centerVec (quadMat p) (quadLin p) I) -
          2 * (minorDet (quadMat p) I) ^ 2 * quadConst p).natAbs) →
      ∃ z : Fin p.1 → ℤ,
        ((q : ℤ) ^ (2 * multiplicity q
          (matQ (quadMat p) (centerVec (quadMat p) (quadLin p) I) -
            2 * (minorDet (quadMat p) I) ^ 2 * quadConst p).natAbs + 1)) ∣ quadEvalInt p z)
    (N_bound : ℕ) :
    ∃ (q : ℕ), q.Prime ∧ Odd q ∧ N_bound < q ∧
      (∀ pr ∈ F, ∃ r : ZMod pr.1, r ^ pr.2 = (q : ZMod pr.1)) ∧
      quadSol (Algebra.adjoin ℤ ((fun r : ℕ => (r : ℚ)⁻¹) '' ({q} ∪ (SList.toFinset : Set ℕ)))) p := by
  classical
  let Δ : ℤ := minorDet (quadMat p) I
  let u₀ : Fin p.1 → ℤ := centerVec (quadMat p) (quadLin p) I
  let N : ℤ := matQ (quadMat p) u₀ - 2 * Δ ^ 2 * quadConst p
  have hD_nsq : ∀ r : ℚ, r ^ 2 ≠ (-Δ : ℚ) := fun r hr =>
    hnot_split (quadSplit_of_rank2_det_neg_sq p I hI_card hI_det hker r hr)
  obtain ⟨j₁, j₂, hj_ne, hI_eq0⟩ := Finset.card_eq_two.mp hI_card
  -- Ensure quadMat p i₁ i₁ ≠ 0 (if both j₁, j₂ have 0 diagonal, then -Δ = b^2 is a square!)
  have hex_diag : ∃ i₁ i₂ : Fin p.1, i₁ ≠ i₂ ∧ I = {i₁, i₂} ∧ quadMat p i₁ i₁ ≠ 0 := by
    by_cases h1 : quadMat p j₁ j₁ ≠ 0
    · exact ⟨j₁, j₂, hj_ne, hI_eq0, h1⟩
    · by_cases h2 : quadMat p j₂ j₂ ≠ 0
      · exact ⟨j₂, j₁, hj_ne.symm, by rw [hI_eq0, Finset.pair_comm], h2⟩
      · push Not at h1 h2
        exfalso
        have hΔ_sq : Δ = -(quadMat p j₁ j₂) ^ 2 := by
          have hj₁ : j₁ ∈ I := hI_eq0 ▸ Finset.mem_insert_self _ _
          have hj₂ : j₂ ∈ I := hI_eq0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          let e : Fin 2 ≃ I :=
            { toFun := fun k => if k = 0 then ⟨j₁, hj₁⟩ else ⟨j₂, hj₂⟩
              invFun := fun j => if j.1 = j₁ then 0 else 1
              left_inv := fun k => by fin_cases k <;> simp [hj_ne.symm]
              right_inv := fun ⟨j, hj⟩ => by
                rw [hI_eq0] at hj
                rcases Finset.mem_insert.mp hj with rfl | hj2'
                · simp
                · apply Subtype.ext; simp [Finset.mem_singleton.mp hj2', hj_ne.symm] }
          have hdet : Δ = ((minorMat (quadMat p) I).reindex e.symm e.symm).det := by
            dsimp [Δ, minorDet]; exact (Matrix.det_reindex_self e.symm (minorMat (quadMat p) I)).symm
          rw [hdet, Matrix.det_fin_two]
          simp [minorMat, e, h1, h2, quadMat_symm p j₂ j₁, sq]
        exact hD_nsq (quadMat p j₁ j₂ : ℚ) (by rw [hΔ_sq]; push_cast; ring)
  obtain ⟨i₁, i₂, hi_ne, hI_eq, ha⟩ := hex_diag
  have hi₁ : i₁ ∈ I := hI_eq ▸ Finset.mem_insert_self _ _
  have hi₂ : i₂ ∈ I := hI_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let a : ℤ := quadMat p i₁ i₁
  let b : ℤ := quadMat p i₁ i₂
  let c : ℤ := quadMat p i₂ i₂
  have hΔ_eq : Δ = a * c - b ^ 2 := by
    let e : Fin 2 ≃ I :=
      { toFun := fun k => if k = 0 then ⟨i₁, hi₁⟩ else ⟨i₂, hi₂⟩
        invFun := fun j => if j.1 = i₁ then 0 else 1
        left_inv := fun k => by fin_cases k <;> simp [hi_ne.symm]
        right_inv := fun ⟨j, hj⟩ => by
          rw [hI_eq] at hj
          rcases Finset.mem_insert.mp hj with rfl | hj2'
          · simp
          · apply Subtype.ext; simp [Finset.mem_singleton.mp hj2', hi_ne.symm] }
    have hdet : Δ = ((minorMat (quadMat p) I).reindex e.symm e.symm).det := by
      dsimp [Δ, minorDet]; exact (Matrix.det_reindex_self e.symm (minorMat (quadMat p) I)).symm
    rw [hdet, Matrix.det_fin_two]
    simp [minorMat, e, a, b, c, quadMat_symm p i₂ i₁, sq]
  have hD_eq : b ^ 2 - a * c = -Δ := by linarith
  have hD_nsq' : ∀ r : ℚ, r ^ 2 ≠ ((b ^ 2 - a * c : ℤ) : ℚ) := by
    rw [hD_eq]; simpa using hD_nsq
  -- Choose z_mod : Fin p.1 → ℤ by CRT over primes q ∣ 2 * Δ.natAbs * N.natAbs (q ∉ SList)
  let B_ram : ℕ := 2 * Δ.natAbs * N.natAbs
  have hBram_pos : 0 < B_ram := by
    have : 0 < Δ.natAbs := Int.natAbs_pos.mpr hI_det
    have : 0 < N.natAbs := Int.natAbs_pos.mpr hN
    positivity
  let P_ram : List ℕ := (B_ram.primeFactors.filter (fun q => q ∉ SList)).toList
  have hPram_nd : P_ram.Nodup := Finset.nodup_toList _
  have hPram_mem : ∀ q, q ∈ P_ram ↔ q.Prime ∧ q ∣ B_ram ∧ q ∉ SList := fun q => by
    simp only [P_ram, Finset.mem_toList, Finset.mem_filter, Nat.mem_primeFactors, ne_eq,
      hBram_pos.ne', not_false_eq_true, and_true, and_assoc]
  let exp_of : ℕ → ℕ := fun q => 2 * (multiplicity q (a * N).natAbs + 1) + 1
  have hz_of_ex : ∀ q (hq : q ∈ P_ram), ∃ z : Fin p.1 → ℤ, ((q : ℤ) ^ exp_of q) ∣ quadEvalInt p z := by
    intro q hq
    obtain ⟨hq_pr, hqB, hqS⟩ := (hPram_mem q).mp hq
    have : Fact q.Prime := ⟨hq_pr⟩
    obtain ⟨z0, hz0⟩ := hloc q hq_pr hqS hqB
    have hN_ndvd : ¬ ((q : ℤ) ^ (multiplicity q N.natAbs + 1)) ∣ N := by
      intro hd
      have hnat : q ^ (multiplicity q N.natAbs + 1) ∣ N.natAbs := by
        rw [← Int.natCast_dvd_natCast, Int.natCast_pow]; exact Int.dvd_natAbs.mpr hd
      have hle := (multiplicity_dvd_iff_le (Int.natAbs_pos.mpr hN).ne').mp hnat
      change multiplicity q N.natAbs + 1 ≤ multiplicity q N.natAbs at hle; omega
    obtain ⟨z, hz, _⟩ := ramified_local_lift hq_pr p I hker hin (multiplicity q N.natAbs) hN_ndvd z0 hz0 (exp_of q)
    exact ⟨z, hz⟩
  let z_of : ℕ → (Fin p.1 → ℤ) := fun q =>
    if hq : q ∈ P_ram then (hz_of_ex q hq).choose else 0
  have hz_of_spec : ∀ q (hq : q ∈ P_ram), ((q : ℤ) ^ exp_of q) ∣ quadEvalInt p (z_of q) := by
    intro q hq
    simp only [z_of, hq, ↓reduceDIte]
    exact (hz_of_ex q hq).choose_spec
  have hpw_ram : (P_ram.map fun q => (z_of q, q ^ exp_of q)).Pairwise (fun x y => Nat.Coprime x.2 y.2) := by
    rw [List.pairwise_map]
    have hsub : ∀ l : List ℕ, l.Nodup → (∀ q ∈ l, q.Prime) →
        l.Pairwise (fun q1 q2 => Nat.Coprime (q1 ^ exp_of q1) (q2 ^ exp_of q2)) := by
      intro l hnd hpr; induction l with
      | nil => exact List.Pairwise.nil
      | cons x tl ih =>
        obtain ⟨hx_not, htl_nd⟩ := List.nodup_cons.mp hnd
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih htl_nd (fun q hq => hpr q (List.mem_cons_of_mem x hq))⟩
        have hne : x ≠ y := fun h => hx_not (h ▸ hy)
        exact (((Nat.coprime_primes (hpr x List.mem_cons_self) (hpr y (List.mem_cons_of_mem x hy))).mpr hne).pow_left _).pow_right _
    exact hsub P_ram hPram_nd (fun q hq => ((hPram_mem q).mp hq).1)
  obtain ⟨z_mod, hz_mod⟩ := crt_vec_list (P_ram.map fun q => (z_of q, q ^ exp_of q))
    (fun x hx => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact pow_pos ((hPram_mem q).mp hq).1.pos _)
    hpw_ram
  -- Slice x(s, t): x i₁ = s, x i₂ = t, x k = z_mod k for k ∉ I
  let x_base : Fin p.1 → ℤ := fun k => if k ∈ I then 0 else z_mod k
  let d₁ : ℤ := ∑ k : Fin p.1, quadMat p i₁ k * x_base k + quadLin p i₁
  let d₂ : ℤ := ∑ k : Fin p.1, quadMat p i₂ k * x_base k + quadLin p i₂
  let f₀ : ℤ := quadEvalInt p x_base
  -- Verify 2 * quadEval p 1 (x_base + s e_{i₁} + t e_{i₂}) = a s^2 + 2 b s t + c t^2 + 2 d₁ s + 2 d₂ t + 2 f₀
  let x_st : ℚ → ℚ → (Fin p.1 → ℚ) := fun s t k =>
    (x_base k : ℚ) + (if k = i₁ then s else 0) + (if k = i₂ then t else 0)
  have h2f_st : ∀ s t : ℚ,
      2 * quadEval p 1 (x_st s t) =
      (a : ℚ) * s ^ 2 + 2 * (b : ℚ) * s * t + (c : ℚ) * t ^ 2 +
        2 * (d₁ : ℚ) * s + 2 * (d₂ : ℚ) * t + 2 * (f₀ : ℚ) := by
    intro s t
    rw [quadEval_one_eq, mul_add, mul_add, two_mul_quadEval_zero]
    have hf0 : 2 * (f₀ : ℚ) =
        (∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (x_base i : ℚ) * (x_base j : ℚ)) +
        2 * ∑ i : Fin p.1, (quadLin p i : ℚ) * (x_base i : ℚ) + 2 * (quadConst p : ℚ) := by
      dsimp [f₀]; rw [quadEvalInt_cast, quadEval_one_eq, mul_add, mul_add, two_mul_quadEval_zero]
    rw [hf0]
    have hspQ : ∀ i j : Fin p.1,
        (quadMat p i j : ℚ) * x_st s t i * x_st s t j =
        (quadMat p i j : ℚ) * (x_base i : ℚ) * (x_base j : ℚ) +
        (if i = i₁ then (quadMat p i₁ j : ℚ) * (x_base j : ℚ) * s else 0) +
        (if j = i₁ then (quadMat p i₁ i : ℚ) * (x_base i : ℚ) * s else 0) +
        (if i = i₂ then (quadMat p i₂ j : ℚ) * (x_base j : ℚ) * t else 0) +
        (if j = i₂ then (quadMat p i₂ i : ℚ) * (x_base i : ℚ) * t else 0) +
        (if i = i₁ ∧ j = i₁ then (a : ℚ) * s ^ 2 else 0) +
        (if i = i₁ ∧ j = i₂ then (b : ℚ) * s * t else 0) +
        (if i = i₂ ∧ j = i₁ then (b : ℚ) * s * t else 0) +
        (if i = i₂ ∧ j = i₂ then (c : ℚ) * t ^ 2 else 0) := by
      intro i j; dsimp [x_st, a, b, c]
      by_cases hi1 : i = i₁ <;> by_cases hi2 : i = i₂ <;> by_cases hj1 : j = i₁ <;> by_cases hj2 : j = i₂
      all_goals try (subst hi1; exact absurd hi2 hi_ne)
      all_goals try (subst hj1; exact absurd hj2 hi_ne)
      all_goals simp [hi1, hi2, hj1, hj2, hi_ne, hi_ne.symm]
      all_goals try (subst hi1; subst hj1; ring)
      all_goals try (subst hi1; subst hj2; rw [quadMat_symm p i j]; ring)
      all_goals try (subst hi2; subst hj1; rw [quadMat_symm p i₂ i₁]; ring)
      all_goals try (subst hi2; subst hj2; ring)
      all_goals try (subst hi1; ring)
      all_goals try (subst hi2; ring)
      all_goals try (rw [quadMat_symm p i j]; ring)
      all_goals try (rw [quadMat_symm p i i₁]; ring)
      all_goals try (rw [quadMat_symm p i i₂]; ring)
    simp_rw [hspQ, Finset.sum_add_distrib]
    have hsum1 : ∀ f : Fin p.1 → ℚ, ∀ j₀ : Fin p.1,
        ∑ i : Fin p.1, ∑ j : Fin p.1, (if i = j₀ then f j else 0) = ∑ j : Fin p.1, f j := fun f j₀ => by
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hsum2 : ∀ f : Fin p.1 → ℚ, ∀ j₀ : Fin p.1,
        ∑ i : Fin p.1, ∑ j : Fin p.1, (if j = j₀ then f i else 0) = ∑ i : Fin p.1, f i := fun f j₀ => by
      rw [Finset.sum_comm]; exact hsum1 f j₀
    have hsum_pair : ∀ (v : ℚ) (r₁ r₂ : Fin p.1),
        ∑ i : Fin p.1, ∑ j : Fin p.1, (if i = r₁ ∧ j = r₂ then v else 0) = v := fun v r₁ r₂ => by
      rw [Finset.sum_eq_single r₁]
      · rw [Finset.sum_eq_single r₂]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ r₂) h
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ r₁) h
    rw [hsum1 _ i₁, hsum2 _ i₁, hsum1 _ i₂, hsum2 _ i₂,
        hsum_pair _ i₁ i₁, hsum_pair _ i₁ i₂, hsum_pair _ i₂ i₁, hsum_pair _ i₂ i₂]
    have hlin : ∑ i : Fin p.1, (quadLin p i : ℚ) * x_st s t i =
        (∑ i : Fin p.1, (quadLin p i : ℚ) * (x_base i : ℚ)) +
        (quadLin p i₁ : ℚ) * s + (quadLin p i₂ : ℚ) * t := by
      dsimp [x_st]; simp_rw [mul_add, Finset.sum_add_distrib]
      have hl1 : ∑ i : Fin p.1, (quadLin p i : ℚ) * (if i = i₁ then s else 0) = (quadLin p i₁ : ℚ) * s := by
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      have hl2 : ∑ i : Fin p.1, (quadLin p i : ℚ) * (if i = i₂ then t else 0) = (quadLin p i₂ : ℚ) * t := by
        rw [Finset.sum_eq_single i₂]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ i₂) h
      rw [hl1, hl2]
    rw [hlin]
    have hd1 : (d₁ : ℚ) = (∑ k : Fin p.1, (quadMat p i₁ k : ℚ) * (x_base k : ℚ)) + (quadLin p i₁ : ℚ) := by
      dsimp [d₁]; push_cast; rfl
    have hd2 : (d₂ : ℚ) = (∑ k : Fin p.1, (quadMat p i₂ k : ℚ) * (x_base k : ℚ)) + (quadLin p i₂ : ℚ) := by
      dsimp [d₂]; push_cast; rfl
    rw [hd1, hd2, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  -- Check that N_c = a * N ≠ 0!
  let N_c : ℤ := (b ^ 2 - a * c) ^ 2 * (d₁ ^ 2 - 2 * a * f₀) - (b ^ 2 - a * c) * (a * d₂ - b * d₁) ^ 2
  have hNc_eq : N_c = a * N := by
    -- Evaluate both sides at the center s = (b d₂ - c d₁) / Δ, t = (b d₁ - a d₂) / Δ where the linear part vanishes!
    -- At this (s, t), 2 Δ^2 quadEval p 1 (x_st s t) = -N (since Δ x - u₀ is in ker(M) on I!)
    -- Actually even simpler: compare 2 * Δ^2 * quadEval p 1 (x_st s t) via h2f_st and complete_square at s_0, t_0!
    apply Int.cast_injective (α := ℚ)
    have hΔQ : (Δ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hI_det
    have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
    -- Pick s₀, t₀ so that Δ * x_st s₀ t₀ - u₀ - ∑_{k ∉ I} (x_base k) * kerVec M I k = 0 on I!
    let s₀ : ℚ := ((u₀ i₁ : ℚ) + ∑ k : Fin p.1, if k ∈ I then 0 else (x_base k : ℚ) * (kerVec (quadMat p) I k i₁ : ℚ)) / (Δ : ℚ)
    let t₀ : ℚ := ((u₀ i₂ : ℚ) + ∑ k : Fin p.1, if k ∈ I then 0 else (x_base k : ℚ) * (kerVec (quadMat p) I k i₂ : ℚ)) / (Δ : ℚ)
    have hcs := two_mul_quadEval_complete_square p I hker hin (x_st s₀ t₀)
    -- Show Δ * x_st s₀ t₀ - u₀ is in ker(M), so 2 Δ^2 quadEval p 1 (x_st s₀ t₀) = -N!
    have hker_pt : ∀ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((Δ : ℚ) * x_st s₀ t₀ j - (u₀ j : ℚ)) = 0 := by
      intro i
      have hvec : ∀ j : Fin p.1, (Δ : ℚ) * x_st s₀ t₀ j - (u₀ j : ℚ) =
          ∑ k : Fin p.1, if k ∈ I then 0 else (x_base k : ℚ) * (kerVec (quadMat p) I k j : ℚ) := by
        intro j
        by_cases hj : j ∈ I
        · rw [hI_eq] at hj
          rcases Finset.mem_insert.mp hj with rfl | hj2
          · simp only [x_st, x_base, hi₁, ↓reduceIte, hi_ne, add_zero, Int.cast_zero, zero_add]
            dsimp [s₀]; field_simp [hΔQ]; ring
          · rw [Finset.mem_singleton.mp hj2]
            simp only [x_st, x_base, hi₂, ↓reduceIte, hi_ne.symm, add_zero, Int.cast_zero, zero_add]
            dsimp [t₀]; field_simp [hΔQ]; ring
        · have hj1 : j ≠ i₁ := fun h => hj (h ▸ hi₁)
          have hj2 : j ≠ i₂ := fun h => hj (h ▸ hi₂)
          have hu0 : u₀ j = 0 := by simp [u₀, centerVec, hj]
          simp only [x_st, hj1, hj2, ↓reduceIte, add_zero, hu0, Int.cast_zero, sub_zero]
          rw [Finset.sum_eq_single j]
          · simp [hj, kerVec]; ring
          · intro k _ hkj; by_cases hk : k ∈ I <;> simp [hk, kerVec, hkj.symm, hj]
          · intro h; exact absurd (Finset.mem_univ j) h
      simp_rw [hvec, Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro k _
      by_cases hk : k ∈ I
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        have h1 : ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((x_base k : ℚ) * (kerVec (quadMat p) I k j : ℚ)) =
            (x_base k : ℚ) * ∑ j : Fin p.1, (quadMat p i j : ℚ) * (kerVec (quadMat p) I k j : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, show ∑ j : Fin p.1, (quadMat p i j : ℚ) * (kerVec (quadMat p) I k j : ℚ) = 0 from by
          exact_mod_cast hker k i, mul_zero]
    have hQ0 : ∑ i : Fin p.1, ∑ j : Fin p.1,
        (quadMat p i j : ℚ) * ((Δ : ℚ) * x_st s₀ t₀ i - (u₀ i : ℚ)) * ((Δ : ℚ) * x_st s₀ t₀ j - (u₀ j : ℚ)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have h1 : ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((Δ : ℚ) * x_st s₀ t₀ i - (u₀ i : ℚ)) * ((Δ : ℚ) * x_st s₀ t₀ j - (u₀ j : ℚ)) =
          ((Δ : ℚ) * x_st s₀ t₀ i - (u₀ i : ℚ)) * ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((Δ : ℚ) * x_st s₀ t₀ j - (u₀ j : ℚ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hker_pt i, mul_zero]
    change 2 * (Δ : ℚ) ^ 2 * quadEval p 1 (x_st s₀ t₀) = _ - (N : ℚ) at hcs
    rw [hQ0, zero_sub] at hcs
    -- Also show a * s₀ + b * t₀ + d₁ = 0 and b * s₀ + c * t₀ + d₂ = 0!
    have hMu : ∀ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (u₀ j : ℚ) = -(Δ : ℚ) * (quadLin p i : ℚ) := fun i => by
      have h := congrArg (Int.cast (R := ℚ)) (mat_mul_centerVec (quadMat_symm p) (quadLin p) I hker hin i)
      push_cast at h; linarith
    have hgrad0 : ∀ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * x_st s₀ t₀ j + (quadLin p i : ℚ) = 0 := by
      intro i
      have h1 := hker_pt i
      have h2 : ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((Δ : ℚ) * x_st s₀ t₀ j - (u₀ j : ℚ)) =
          (Δ : ℚ) * (∑ j : Fin p.1, (quadMat p i j : ℚ) * x_st s₀ t₀ j + (quadLin p i : ℚ)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hMu i]
        have h3 : ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((Δ : ℚ) * x_st s₀ t₀ j) =
            (Δ : ℚ) * ∑ j : Fin p.1, (quadMat p i j : ℚ) * x_st s₀ t₀ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h3]; ring
      rw [h2] at h1
      exact (mul_eq_zero.mp h1).resolve_left hΔQ
    have hgrad_st : ∀ i : Fin p.1,
        ∑ j : Fin p.1, (quadMat p i j : ℚ) * x_st s₀ t₀ j + (quadLin p i : ℚ) =
        (quadMat p i i₁ : ℚ) * s₀ + (quadMat p i i₂ : ℚ) * t₀ +
          (∑ k : Fin p.1, (quadMat p i k : ℚ) * (x_base k : ℚ) + (quadLin p i : ℚ)) := by
      intro i; dsimp [x_st]; simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ j : Fin p.1, (quadMat p i j : ℚ) * (if j = i₁ then s₀ else 0) = (quadMat p i i₁ : ℚ) * s₀ := by
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      have h2 : ∑ j : Fin p.1, (quadMat p i j : ℚ) * (if j = i₂ then t₀ else 0) = (quadMat p i i₂ : ℚ) * t₀ := by
        rw [Finset.sum_eq_single i₂]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ i₂) h
      rw [h1, h2]; ring
    have hg1 : (a : ℚ) * s₀ + (b : ℚ) * t₀ + (d₁ : ℚ) = 0 := by
      have h := hgrad0 i₁; rw [hgrad_st i₁] at h; dsimp [a, b, d₁] at h ⊢; push_cast; linarith
    have hg2 : (b : ℚ) * s₀ + (c : ℚ) * t₀ + (d₂ : ℚ) = 0 := by
      have h := hgrad0 i₂; rw [hgrad_st i₂] at h; rw [quadMat_symm p i₂ i₁] at h; dsimp [b, c, d₂] at h ⊢; push_cast; linarith
    have hf0_val := h2f_st s₀ t₀
    have hN_val : (N_c : ℚ) = -(a : ℚ) * ((b : ℚ) ^ 2 - (a : ℚ) * (c : ℚ)) ^ 2 * (2 * quadEval p 1 (x_st s₀ t₀)) := by
      rw [hf0_val]
      have hid : ((b : ℚ) ^ 2 - (a : ℚ) * (c : ℚ)) ^ 2 * ((a : ℚ) * s₀ + (b : ℚ) * t₀ + (d₁ : ℚ)) ^ 2 -
          ((b : ℚ) ^ 2 - (a : ℚ) * (c : ℚ)) * ((a : ℚ) * ((b : ℚ) * s₀ + (c : ℚ) * t₀ + (d₂ : ℚ)) -
            (b : ℚ) * ((a : ℚ) * s₀ + (b : ℚ) * t₀ + (d₁ : ℚ))) ^ 2 =
          (a : ℚ) * ((b : ℚ) ^ 2 - (a : ℚ) * (c : ℚ)) ^ 2 *
            ((a : ℚ) * s₀ ^ 2 + 2 * (b : ℚ) * s₀ * t₀ + (c : ℚ) * t₀ ^ 2 +
              2 * (d₁ : ℚ) * s₀ + 2 * (d₂ : ℚ) * t₀ + 2 * (f₀ : ℚ)) + (N_c : ℚ) := by
        dsimp [N_c]; push_cast; ring
      rw [hg1, hg2] at hid; simp at hid; linarith
    have hD_sq : ((b : ℚ) ^ 2 - (a : ℚ) * (c : ℚ)) ^ 2 = (Δ : ℚ) ^ 2 := by
      have h1 : (b : ℚ) ^ 2 - (a : ℚ) * (c : ℚ) = -(Δ : ℚ) := by exact_mod_cast hD_eq
      rw [h1, neg_sq]
    rw [hN_val, hD_sq]; push_cast
    linear_combination -(a : ℚ) * hcs
  have hNc_ne : N_c ≠ 0 := by rw [hNc_eq]; exact mul_ne_zero ha hN
  -- Build a ℚ-solution (s_Q, t_Q) to the sliced conic by shifting x_Q along kerVec M I k
  obtain ⟨x_Q, hx_Q⟩ := hxQ
  let x_Q' : Fin p.1 → ℚ := fun j =>
    x_Q j + ∑ k : Fin p.1, if k ∈ I then 0 else ((z_mod k : ℚ) - x_Q k) / (Δ : ℚ) * (kerVec (quadMat p) I k j : ℚ)
  have hxQ'_eq : quadEval p 1 x_Q' = 0 := by
    have hshift : ∀ s : Finset (Fin p.1),
        quadEval p 1 (fun j => x_Q j + ∑ k ∈ s, if k ∈ I then 0 else ((z_mod k : ℚ) - x_Q k) / (Δ : ℚ) * (kerVec (quadMat p) I k j : ℚ)) = 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using hx_Q
      | insert k s hk ih =>
        have hstep : (fun j => x_Q j + ∑ r ∈ insert k s, if r ∈ I then 0 else ((z_mod r : ℚ) - x_Q r) / (Δ : ℚ) * (kerVec (quadMat p) I r j : ℚ)) =
            fun j => (x_Q j + ∑ r ∈ s, if r ∈ I then 0 else ((z_mod r : ℚ) - x_Q r) / (Δ : ℚ) * (kerVec (quadMat p) I r j : ℚ)) +
              (if k ∈ I then 0 else ((z_mod k : ℚ) - x_Q k) / (Δ : ℚ)) * (kerVec (quadMat p) I k j : ℚ) := by
          funext j; rw [Finset.sum_insert hk]; split_ifs <;> ring
        rw [hstep, quadEval_shift_ker p (kerVec (quadMat p) I k) (hker k)]
        have hlin0 : ∑ j : Fin p.1, (quadLin p j : ℚ) * (kerVec (quadMat p) I k j : ℚ) = 0 := by
          exact_mod_cast hin k
        rw [hlin0, mul_zero, add_zero, ih]
    exact hshift Finset.univ
  have hxQ'_out : ∀ k : Fin p.1, k ∉ I → x_Q' k = (z_mod k : ℚ) := by
    intro k hk
    dsimp [x_Q']
    rw [Finset.sum_eq_single k]
    · simp only [hk, kerVec, ↓reduceIte]
      have hΔQ : (Δ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hI_det
      change x_Q k + ((z_mod k : ℚ) - x_Q k) / (Δ : ℚ) * (Δ : ℚ) = (z_mod k : ℚ)
      rw [div_mul_cancel₀ _ hΔQ]; ring
    · intro r _ hrk; by_cases hr : r ∈ I <;> simp [hr, kerVec, hrk.symm, hk]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hxQ'_st : x_st (x_Q' i₁) (x_Q' i₂) = x_Q' := by
    funext k
    by_cases hk : k ∈ I
    · rw [hI_eq] at hk
      rcases Finset.mem_insert.mp hk with rfl | hk2
      · simp [x_st, x_base, hi₁, hi_ne]
      · rw [Finset.mem_singleton.mp hk2]; simp [x_st, x_base, hi₂, hi_ne.symm]
    · have hk1 : k ≠ i₁ := fun h => hk (h ▸ hi₁)
      have hk2 : k ≠ i₂ := fun h => hk (h ▸ hi₂)
      simp [x_st, x_base, hk, hk1, hk2, hxQ'_out k hk]
  have hstQ : (a : ℚ) * (x_Q' i₁) ^ 2 + 2 * (b : ℚ) * (x_Q' i₁) * (x_Q' i₂) + (c : ℚ) * (x_Q' i₂) ^ 2 +
      2 * (d₁ : ℚ) * (x_Q' i₁) + 2 * (d₂ : ℚ) * (x_Q' i₂) + 2 * (f₀ : ℚ) = 0 := by
    rw [← h2f_st, hxQ'_st, hxQ'_eq, mul_zero]
  -- Local solutions mod q^m for every q ∉ SList
  have hloc_conic : ∀ q : ℕ, q.Prime → q ∉ SList →
      q ∣ (2 * (b ^ 2 - a * c).natAbs * N_c.natAbs * a.natAbs * (F.map Prod.fst).prod) →
      ∀ m : ℕ, ∃ s t : ℤ,
        ((q : ℤ) ^ m) ∣ (a * s ^ 2 + 2 * b * s * t + c * t ^ 2 + 2 * d₁ * s + 2 * d₂ * t + 2 * f₀) := by
    intro q hq hqS _ m
    have h2f_int : ∀ s t : ℤ,
        a * s ^ 2 + 2 * b * s * t + c * t ^ 2 + 2 * d₁ * s + 2 * d₂ * t + 2 * f₀ =
        2 * quadEvalInt p (fun k => x_base k + (if k = i₁ then s else 0) + (if k = i₂ then t else 0)) := by
      intro s t
      apply Int.cast_injective (α := ℚ); push_cast
      have hst_eq_vec : (fun k => ((x_base k + (if k = i₁ then s else 0) + (if k = i₂ then t else 0) : ℤ) : ℚ)) =
          x_st (s : ℚ) (t : ℚ) := by
        funext k; dsimp [x_st]; split_ifs <;> push_cast <;> ring
      conv_rhs => rw [quadEvalInt_cast, hst_eq_vec]
      exact (h2f_st (s : ℚ) (t : ℚ)).symm
    by_cases hqB : q ∣ B_ram
    · have hqPram : q ∈ P_ram := (hPram_mem q).mpr ⟨hq, hqB, hqS⟩
      have : Fact q.Prime := ⟨hq⟩
      let kq := multiplicity q (a * N).natAbs
      have hz_dvd : ((q : ℤ) ^ (2 * (kq + 1) + 1)) ∣ quadEvalInt p z_mod := by
        have h1 := hz_of_spec q hqPram
        have hdiff : ∀ k : Fin p.1, ((q : ℤ) ^ (2 * (kq + 1) + 1)) ∣ (z_mod k - z_of q k) := by
          intro k
          have := hz_mod (z_of q, q ^ exp_of q) (List.mem_map.mpr ⟨q, hqPram, rfl⟩) k
          simpa [exp_of, kq] using this
        have hcongr : ((q : ℤ) ^ (2 * (kq + 1) + 1)) ∣ (quadEvalInt p z_mod - quadEvalInt p (z_of q)) := by
          have hmod_eq : (quadEvalInt p z_mod : ZMod (q ^ (2 * (kq + 1) + 1))) =
              (quadEvalInt p (z_of q) : ZMod (q ^ (2 * (kq + 1) + 1))) := by
            have hz_eq : ∀ k : Fin p.1, (z_mod k : ZMod (q ^ (2 * (kq + 1) + 1))) =
                (z_of q k : ZMod (q ^ (2 * (kq + 1) + 1))) := fun k =>
              sub_eq_zero.mp (by
                have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (z_mod k - z_of q k) (q ^ (2 * (kq + 1) + 1))).mpr
                  (by simpa using hdiff k)
                simpa using h)
            unfold quadEvalInt
            simp only [Int.cast_list_sum, List.map_map]
            congr 1; apply List.map_congr_left; intro t _
            simp only [Function.comp_apply, Int.cast_mul]
            congr 1
            · congr 1; split_ifs with h0 h1 <;> simp [hz_eq]
            · split_ifs with h0 h1 <;> simp [hz_eq]
          have hsub0 : ((quadEvalInt p z_mod - quadEvalInt p (z_of q) : ℤ) : ZMod (q ^ (2 * (kq + 1) + 1))) = 0 := by
            push_cast; exact sub_eq_zero.mpr hmod_eq
          have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ (2 * (kq + 1) + 1))).mp hsub0
          simpa using hd
        have heq : quadEvalInt p z_mod = (quadEvalInt p z_mod - quadEvalInt p (z_of q)) + quadEvalInt p (z_of q) := by ring
        rw [heq]; exact dvd_add hcongr (by simpa [exp_of, kq] using h1)
      -- z_mod = x_base + (z_mod i₁) e_{i₁} + (z_mod i₂) e_{i₂}
      have hz_eq_st : (fun k => x_base k + (if k = i₁ then z_mod i₁ else 0) + (if k = i₂ then z_mod i₂ else 0)) = z_mod := by
        funext k; by_cases hk : k ∈ I
        · rw [hI_eq] at hk; rcases Finset.mem_insert.mp hk with rfl | hk2
          · simp [x_base, hi₁, hi_ne]
          · rw [Finset.mem_singleton.mp hk2]; simp [x_base, hi₂, hi_ne.symm]
        · have hk1 : k ≠ i₁ := fun h => hk (h ▸ hi₁)
          have hk2 : k ≠ i₂ := fun h => hk (h ▸ hi₂)
          simp [x_base, hk, hk1, hk2]
      let g_int : ℤ → ℤ → ℤ := fun s t => a * s ^ 2 + 2 * b * s * t + c * t ^ 2 + 2 * d₁ * s + 2 * d₂ * t + 2 * f₀
      have hg0 : ((q : ℤ) ^ (2 * (kq + 1) + 1)) ∣ g_int (z_mod i₁) (z_mod i₂) := by
        dsimp [g_int]; rw [h2f_int, hz_eq_st]; exact dvd_mul_of_dvd_right hz_dvd 2
      have hnd_Nc : ¬ ((q : ℤ) ^ (kq + 1)) ∣ N_c := by
        intro hd; rw [hNc_eq] at hd
        have hnat : q ^ (kq + 1) ∣ (a * N).natAbs := by
          rw [← Int.natCast_dvd_natCast, Int.natCast_pow]; exact Int.dvd_natAbs.mpr hd
        have hle := (multiplicity_dvd_iff_le (Int.natAbs_pos.mpr (mul_ne_zero ha hN)).ne').mp hnat
        change kq + 1 ≤ kq at hle; omega
      have hsq_id : ∀ s t : ℤ,
          ((b ^ 2 - a * c) * (a * s + b * t + d₁)) ^ 2 - (b ^ 2 - a * c) * (-(b ^ 2 - a * c) * t + (a * d₂ - b * d₁)) ^ 2 =
            a * (b ^ 2 - a * c) ^ 2 * g_int s t + N_c := fun s t => by dsimp [N_c, g_int]; ring
      have hgrad : ¬ ((q : ℤ) ^ (kq + 1)) ∣ (a * z_mod i₁ + b * z_mod i₂ + d₁) ∨
                   ¬ ((q : ℤ) ^ (kq + 1)) ∣ (b * z_mod i₁ + c * z_mod i₂ + d₂) := by
        by_contra hboth; push Not at hboth; apply hnd_Nc
        have hv_d := dvd_mul_of_dvd_right hboth.1 (b ^ 2 - a * c)
        have hu_eq : -(b ^ 2 - a * c) * z_mod i₂ + (a * d₂ - b * d₁) =
            a * (b * z_mod i₁ + c * z_mod i₂ + d₂) - b * (a * z_mod i₁ + b * z_mod i₂ + d₁) := by ring
        have hu_d : ((q : ℤ) ^ (kq + 1)) ∣ (-(b ^ 2 - a * c) * z_mod i₂ + (a * d₂ - b * d₁)) := by
          rw [hu_eq]; exact dvd_sub (dvd_mul_of_dvd_right hboth.2 a) (dvd_mul_of_dvd_right hboth.1 b)
        have hsq_d : ((q : ℤ) ^ (kq + 1)) ∣ (((b ^ 2 - a * c) * (a * z_mod i₁ + b * z_mod i₂ + d₁)) ^ 2 -
            (b ^ 2 - a * c) * (-(b ^ 2 - a * c) * z_mod i₂ + (a * d₂ - b * d₁)) ^ 2) :=
          dvd_sub (dvd_pow hv_d (by decide : 2 ≠ 0))
            (dvd_mul_of_dvd_right (dvd_pow hu_d (by decide : 2 ≠ 0)) (b ^ 2 - a * c))
        have hg_d : ((q : ℤ) ^ (kq + 1)) ∣ (a * (b ^ 2 - a * c) ^ 2 * g_int (z_mod i₁) (z_mod i₂)) :=
          dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (q : ℤ) (show kq + 1 ≤ 2 * (kq + 1) + 1 by omega)) hg0) (a * (b ^ 2 - a * c) ^ 2)
        have hNc_e : N_c = (((b ^ 2 - a * c) * (a * z_mod i₁ + b * z_mod i₂ + d₁)) ^ 2 -
            (b ^ 2 - a * c) * (-(b ^ 2 - a * c) * z_mod i₂ + (a * d₂ - b * d₁)) ^ 2) -
            a * (b ^ 2 - a * c) ^ 2 * g_int (z_mod i₁) (z_mod i₂) := by linarith [hsq_id (z_mod i₁) (z_mod i₂)]
        rw [hNc_e]; exact dvd_sub hsq_d hg_d
      have h2_nd : ∀ w : ℤ, ¬ ((q : ℤ) ^ (kq + 1)) ∣ w → ¬ ((q : ℤ) ^ ((kq + 1) + 1)) ∣ (2 * w) := by
        intro w hw hd; apply hw
        by_cases hq2 : q = 2
        · subst hq2; obtain ⟨r, hr⟩ := hd; refine ⟨r, ?_⟩
          have h1 : (2 : ℤ) ^ (kq + 1 + 1) * r = 2 * ((2 : ℤ) ^ (kq + 1) * r) := by rw [pow_succ']; ring
          push_cast at hr ⊢; rw [h1] at hr; linarith
        · have hcop : IsCoprime ((q : ℤ) ^ (kq + 1)) 2 :=
            (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)).pow_left
          exact hcop.dvd_of_dvd_mul_left (dvd_trans (pow_dvd_pow (q : ℤ) (by dsimp only [kq]; omega)) hd)
      rcases hgrad with hs_nd | ht_nd
      · obtain ⟨dt, _, hdt⟩ := hensel_quad_int hq a (2 * (a * z_mod i₁ + b * z_mod i₂ + d₁))
          (g_int (z_mod i₁) (z_mod i₂)) (kq + 1) hg0 (h2_nd _ hs_nd) m
        refine ⟨z_mod i₁ + dt, z_mod i₂, ?_⟩
        have hsh : a * (z_mod i₁ + dt) ^ 2 + 2 * b * (z_mod i₁ + dt) * z_mod i₂ + c * (z_mod i₂) ^ 2 +
            2 * d₁ * (z_mod i₁ + dt) + 2 * d₂ * z_mod i₂ + 2 * f₀ =
            a * dt ^ 2 + 2 * (a * z_mod i₁ + b * z_mod i₂ + d₁) * dt + g_int (z_mod i₁) (z_mod i₂) := by
          dsimp [g_int]; ring
        rw [hsh]; exact hdt
      · obtain ⟨dt, _, hdt⟩ := hensel_quad_int hq c (2 * (b * z_mod i₁ + c * z_mod i₂ + d₂))
          (g_int (z_mod i₁) (z_mod i₂)) (kq + 1) hg0 (h2_nd _ ht_nd) m
        refine ⟨z_mod i₁, z_mod i₂ + dt, ?_⟩
        have hsh : a * (z_mod i₁) ^ 2 + 2 * b * z_mod i₁ * (z_mod i₂ + dt) + c * (z_mod i₂ + dt) ^ 2 +
            2 * d₁ * z_mod i₁ + 2 * d₂ * (z_mod i₂ + dt) + 2 * f₀ =
            c * dt ^ 2 + 2 * (b * z_mod i₁ + c * z_mod i₂ + d₂) * dt + g_int (z_mod i₁) (z_mod i₂) := by
          dsimp [g_int]; ring
        rw [hsh]; exact hdt
    · -- q ∤ 2 * Δ * N, so q is odd and q ∤ Δ and q ∤ N!
      have hq_odd : Odd q := hq.odd_of_ne_two (fun h2 => hqB (h2 ▸ dvd_mul_of_dvd_left (dvd_mul_right 2 _) _))
      have hΔq : ¬ (q : ℤ) ∣ Δ := fun hd => hqB (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)) 2) _)
      have hNq : ¬ (q : ℤ) ∣ N := fun hd => hqB (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)) _)
      obtain ⟨z, hz⟩ := unramified_local_sol hq hq_odd p I (by omega) hker hin hΔq hNq m
      -- Shift z along kerVec M I k (invertible mod q^m since q ∤ Δ!) so that z k ≡ z_mod k (mod q^m) for all k ∉ I!
      have hcop_Δ : Nat.Coprime (q ^ m) Δ.natAbs :=
        (hq.coprime_iff_not_dvd.mpr (fun hd => hΔq (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)))).pow_left m
      obtain ⟨u_inv, v_inv, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop_Δ
      have hΔ_inv : ∃ invΔ : ℤ, ((q : ℤ) ^ m) ∣ (Δ * invΔ - 1) := by
        rcases Int.natAbs_eq Δ with h | h
        · refine ⟨v_inv, ⟨-u_inv, ?_⟩⟩; rw [h]; rw [Int.natCast_pow] at huv; linear_combination huv
        · refine ⟨-v_inv, ⟨-u_inv, ?_⟩⟩; rw [h]; rw [Int.natCast_pow] at huv; linear_combination huv
      obtain ⟨invΔ, hinvΔ⟩ := hΔ_inv
      let z' : Fin p.1 → ℤ := fun j =>
        z j + ∑ k : Fin p.1, if k ∈ I then 0 else ((z_mod k - z k) * invΔ) * kerVec (quadMat p) I k j
      have hz'_f : ((q : ℤ) ^ m) ∣ quadEvalInt p z' := by
        have h1 : quadEvalInt p z' = quadEvalInt p z := by
          apply Int.cast_injective (α := ℚ); rw [quadEvalInt_cast, quadEvalInt_cast]
          have hsh : ∀ s : Finset (Fin p.1),
              quadEval p 1 (fun j => (z j : ℚ) + ∑ k ∈ s, if k ∈ I then 0 else (((z_mod k - z k) * invΔ : ℤ) : ℚ) * (kerVec (quadMat p) I k j : ℚ)) =
              quadEval p 1 (fun j => (z j : ℚ)) := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert k s hk ih =>
              have hstep : (fun j => (z j : ℚ) + ∑ r ∈ insert k s, if r ∈ I then 0 else (((z_mod r - z r) * invΔ : ℤ) : ℚ) * (kerVec (quadMat p) I r j : ℚ)) =
                  fun j => ((z j : ℚ) + ∑ r ∈ s, if r ∈ I then 0 else (((z_mod r - z r) * invΔ : ℤ) : ℚ) * (kerVec (quadMat p) I r j : ℚ)) +
                    (if k ∈ I then 0 else (((z_mod k - z k) * invΔ : ℤ) : ℚ)) * (kerVec (quadMat p) I k j : ℚ) := by
                funext j; rw [Finset.sum_insert hk]; split_ifs <;> ring
              rw [hstep, quadEval_shift_ker p (kerVec (quadMat p) I k) (hker k)]
              have hlin0 : ∑ j : Fin p.1, (quadLin p j : ℚ) * (kerVec (quadMat p) I k j : ℚ) = 0 := by
                exact_mod_cast hin k
              rw [hlin0, mul_zero, add_zero, ih]
          have hfinal := hsh Finset.univ
          have hvec : (fun j => (z' j : ℚ)) =
              (fun j => (z j : ℚ) + ∑ k ∈ Finset.univ, if k ∈ I then 0 else (((z_mod k - z k) * invΔ : ℤ) : ℚ) * (kerVec (quadMat p) I k j : ℚ)) := by
            funext j; dsimp [z']; push_cast; rfl
          rw [hvec]; exact hfinal
        rw [h1]; exact hz
      have hz'_out : ∀ k : Fin p.1, k ∉ I → ((q : ℤ) ^ m) ∣ (z' k - z_mod k) := by
        intro k hk
        dsimp [z']
        rw [Finset.sum_eq_single k]
        · simp only [hk, kerVec, ↓reduceIte]
          change ((q : ℤ) ^ m) ∣ (z k + (z_mod k - z k) * invΔ * Δ - z_mod k)
          have heq : z k + (z_mod k - z k) * invΔ * Δ - z_mod k = (z_mod k - z k) * (Δ * invΔ - 1) := by ring
          rw [heq]; exact dvd_mul_of_dvd_right hinvΔ _
        · intro r _ hrk; by_cases hr : r ∈ I <;> simp [hr, kerVec, hrk.symm, hk]
        · intro h; exact absurd (Finset.mem_univ k) h
      refine ⟨z' i₁, z' i₂, ?_⟩
      rw [h2f_int]
      apply dvd_mul_of_dvd_right
      have hmod_eq : (quadEvalInt p (fun k => x_base k + (if k = i₁ then z' i₁ else 0) + (if k = i₂ then z' i₂ else 0)) : ZMod (q ^ m)) =
          (quadEvalInt p z' : ZMod (q ^ m)) := by
        have hpt : ∀ k : Fin p.1,
            ((x_base k + (if k = i₁ then z' i₁ else 0) + (if k = i₂ then z' i₂ else 0) : ℤ) : ZMod (q ^ m)) =
            (z' k : ZMod (q ^ m)) := by
          intro k
          by_cases hk : k ∈ I
          · rw [hI_eq] at hk
            rcases Finset.mem_insert.mp hk with rfl | hk2
            · simp [x_base, hi₁, hi_ne]
            · rw [Finset.mem_singleton.mp hk2]; simp [x_base, hi₂, hi_ne.symm]
          · have hk1 : k ≠ i₁ := fun h => hk (h ▸ hi₁)
            have hk2 : k ≠ i₂ := fun h => hk (h ▸ hi₂)
            simp only [x_base, hk, hk1, hk2, ↓reduceIte, add_zero]
            symm; apply sub_eq_zero.mp
            have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (z' k - z_mod k) (q ^ m)).mpr (by simpa using hz'_out k hk)
            simpa using h
        unfold quadEvalInt
        simp only [Int.cast_list_sum, List.map_map]
        congr 1; apply List.map_congr_left; intro t _
        simp only [Function.comp_apply, Int.cast_mul]
        congr 1
        · congr 1
          by_cases h0 : t.2.1 = 0
          · simp [h0]
          · by_cases h1 : t.2.1 - 1 < p.1
            · simp only [h0, h1, ↓reduceIte, ↓reduceDIte]; exact hpt _
            · simp [h0, h1]
        · by_cases h0 : t.2.2 = 0
          · simp [h0]
          · by_cases h1 : t.2.2 - 1 < p.1
            · simp only [h0, h1, ↓reduceIte, ↓reduceDIte]; exact hpt _
            · simp [h0, h1]
      have h0 : (quadEvalInt p (fun k => x_base k + (if k = i₁ then z' i₁ else 0) + (if k = i₂ then z' i₂ else 0)) : ZMod (q ^ m)) = 0 := by
        rw [hmod_eq]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ m)).mpr (by simpa using hz'_f)
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ m)).mp h0
  obtain ⟨q, s, t, hq_pr, hq_odd, hq_gt, hq_F, hst_eq, hsL, htL⟩ :=
    exists_prime_lift_conic2 a b c d₁ d₂ f₀ ha hD_nsq' hNc_ne (x_Q' i₁) (x_Q' i₂) hstQ SList hSList F hF hloc_conic N_bound
  refine ⟨q, hq_pr, hq_odd, hq_gt, hq_F, x_st s t, ?_, ?_⟩
  · intro k; dsimp [x_st]
    let L' := Algebra.adjoin ℤ ((fun r : ℕ => (r : ℚ)⁻¹) '' ({q} ∪ (SList.toFinset : Set ℕ)))
    have h1 : (x_base k : ℚ) ∈ L' := L'.intCast_mem _
    have h2 : (if k = i₁ then s else 0) ∈ L' := by split_ifs <;> [exact hsL; exact L'.zero_mem]
    have h3 : (if k = i₂ then t else 0) ∈ L' := by split_ifs <;> [exact htL; exact L'.zero_mem]
    exact (((⟨_, h1⟩ : L') + ⟨_, h2⟩) + ⟨_, h3⟩).2
  · have h2 := h2f_st s t; rw [hst_eq] at h2; linarith

end Rank2Lift

end PrimeQuadraticDecision
