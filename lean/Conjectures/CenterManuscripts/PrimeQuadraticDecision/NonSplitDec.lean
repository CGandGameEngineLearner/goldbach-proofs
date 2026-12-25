import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.Rank3Lift
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.CompHelpers
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.SplitOracleProof

/-!
# NonSplitDec

1. `computablePred_of_re_and_re_compl`: Post's theorem (`REPred P → REPred (¬ P) → ComputablePred P`).
2. `exists_prime_lift_cert`: Certificate-based lifting for rank ≥ 2 non-split quadratics
   (reducing `(I_list, Δ, adj)` certificates directly to `exists_prime_lift_rank2` and
   `exists_prime_lift_rank3` without computing determinants or adjugates inside `Computable`).
3. Elementary characterizations for `¬ quadSplit p ∧ ¬ quadSol L p` (congruence obstruction,
   rank 0, rank 1, anisotropic `N = 0`).
-/

namespace PrimeQuadraticDecision

section PostTheorem

/-- Effective Post's theorem: if `P x ↔ ∃ n, f x n = true` and `¬ P x ↔ ∃ n, g x n = true`
with `f, g : α → ℕ → Bool` computable, then `ComputablePred P`. -/
lemma computablePred_of_bool_witnesses {α : Type*} [Primcodable α] {P : α → Prop}
    {f g : α → ℕ → Bool} (hf : Computable₂ f) (hg : Computable₂ g)
    (hP : ∀ x, P x ↔ ∃ n, f x n = true)
    (hnP : ∀ x, ¬ P x ↔ ∃ n, g x n = true) : ComputablePred P := by
  let step : α → ℕ → Bool := fun x s => f x s || g x s
  have hstep_comp : Computable₂ step := (Primrec.or.to_comp.comp hf hg).to₂
  have hterm : ∀ x : α, ∃ s : ℕ, step x s = true := fun x => by
    by_cases hx : P x
    · obtain ⟨n, hn⟩ := (hP x).mp hx; exact ⟨n, by simp [step, hn]⟩
    · obtain ⟨n, hn⟩ := (hnP x).mp hx; exact ⟨n, by simp [step, hn]⟩
  let findS : α → ℕ := fun x => Nat.find (hterm x)
  have hfindS_comp : Computable findS := by
    have hpr : Partrec (fun x : α => Nat.rfind (PFun.lift (step x))) :=
      Partrec.rfind (p := fun x => PFun.lift (step x)) hstep_comp
    refine hpr.of_eq fun x => ?_
    change Nat.rfind (PFun.lift (step x)) = Part.some (findS x)
    rw [Part.eq_some_iff]
    refine Nat.mem_rfind.mpr ⟨by simpa using Nat.find_spec (hterm x), fun {m} hm => ?_⟩
    exact Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (hterm x) hm)).symm
  let decBool : α → Bool := fun x => f x (findS x)
  have hdec_comp : Computable decBool := hf.comp Computable.id hfindS_comp
  refine ComputablePred.computable_iff.mpr ⟨decBool, hdec_comp, funext fun x => propext ?_⟩
  have hspec := Nat.find_spec (hterm x)
  dsimp [decBool]
  constructor
  · intro hx
    rcases Bool.or_eq_true_iff.mp hspec with h1 | h2
    · exact h1
    · exact absurd hx ((hnP x).mpr ⟨findS x, h2⟩)
  · intro h; exact (hP x).mpr ⟨findS x, h⟩

end PostTheorem

section SmoothLocalHelpers

/-- For `N ≠ 0`, any integer point `z` with `q^(2 * v_q(N) + 1) ∣ quadEvalInt p z` automatically
has a smooth coordinate `j` with `q^(v_q(N) + 1) ∤ (M z + ℓ)_j`! -/
lemma smooth_of_N_ne_zero (p : QuadInput) (I : Finset (Fin p.1))
    (hker : ∀ k : Fin p.1, ∀ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) I k j = 0)
    (hin : ∀ k : Fin p.1, ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) I k j = 0)
    (hN : matQ (quadMat p) (centerVec (quadMat p) (quadLin p) I) -
      2 * (minorDet (quadMat p) I) ^ 2 * quadConst p ≠ 0)
    (q : ℕ) (hq : q.Prime) (z : Fin p.1 → ℤ)
    (hz : ((q : ℤ) ^ (2 * multiplicity q
      (matQ (quadMat p) (centerVec (quadMat p) (quadLin p) I) -
        2 * (minorDet (quadMat p) I) ^ 2 * quadConst p).natAbs + 1)) ∣ quadEvalInt p z) :
    ∃ j : Fin p.1,
      ¬ ((q : ℤ) ^ (multiplicity q
        (matQ (quadMat p) (centerVec (quadMat p) (quadLin p) I) -
          2 * (minorDet (quadMat p) I) ^ 2 * quadConst p).natAbs + 1)) ∣
        (∑ r : Fin p.1, quadMat p j r * z r + quadLin p j) := by
  let Δ := minorDet (quadMat p) I
  let u₀ := centerVec (quadMat p) (quadLin p) I
  let N := matQ (quadMat p) u₀ - 2 * Δ ^ 2 * quadConst p
  let k := multiplicity q N.natAbs
  have : Fact q.Prime := ⟨hq⟩
  by_contra hall; push Not at hall
  -- Identity: N = Δ * ∑ i, (Δ z i - u₀ i) * (M z + ℓ)_i - 2 * Δ^2 * quadEvalInt p z
  have hN_id : N = Δ * (∑ i : Fin p.1, (Δ * z i - u₀ i) * (∑ r : Fin p.1, quadMat p i r * z r + quadLin p i)) -
      2 * Δ ^ 2 * quadEvalInt p z := by
    apply Int.cast_injective (α := ℚ)
    have hcs := two_mul_quadEval_complete_square p I hker hin (fun i => (z i : ℚ))
    rw [← quadEvalInt_cast] at hcs
    have hMu : ∀ i : Fin p.1, ∑ r : Fin p.1, (quadMat p i r : ℚ) * (u₀ r : ℚ) =
        -((Δ : ℚ) * (quadLin p i : ℚ)) := fun i => by
      exact_mod_cast mat_mul_centerVec (quadMat_symm p) (quadLin p) I hker hin i
    have hsum : (Δ : ℚ) * ∑ i : Fin p.1, ((Δ : ℚ) * (z i : ℚ) - (u₀ i : ℚ)) *
          (∑ r : Fin p.1, (quadMat p i r : ℚ) * (z r : ℚ) + (quadLin p i : ℚ)) =
        ∑ i : Fin p.1, ∑ r : Fin p.1,
          (quadMat p i r : ℚ) * ((Δ : ℚ) * (z i : ℚ) - (u₀ i : ℚ)) * ((Δ : ℚ) * (z r : ℚ) - (u₀ r : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrow : (Δ : ℚ) * (∑ r : Fin p.1, (quadMat p i r : ℚ) * (z r : ℚ) + (quadLin p i : ℚ)) =
          ∑ r : Fin p.1, (quadMat p i r : ℚ) * ((Δ : ℚ) * (z r : ℚ) - (u₀ r : ℚ)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hMu i, mul_add, Finset.mul_sum]
        have : ∑ r : Fin p.1, (Δ : ℚ) * ((quadMat p i r : ℚ) * (z r : ℚ)) =
            ∑ r : Fin p.1, (quadMat p i r : ℚ) * ((Δ : ℚ) * (z r : ℚ)) :=
          Finset.sum_congr rfl fun r _ => by ring
        rw [this]; ring
      calc (Δ : ℚ) * (((Δ : ℚ) * (z i : ℚ) - (u₀ i : ℚ)) *
            (∑ r : Fin p.1, (quadMat p i r : ℚ) * (z r : ℚ) + (quadLin p i : ℚ)))
          = ((Δ : ℚ) * (z i : ℚ) - (u₀ i : ℚ)) *
            ((Δ : ℚ) * (∑ r : Fin p.1, (quadMat p i r : ℚ) * (z r : ℚ) + (quadLin p i : ℚ))) := by ring
        _ = ((Δ : ℚ) * (z i : ℚ) - (u₀ i : ℚ)) *
            ∑ r : Fin p.1, (quadMat p i r : ℚ) * ((Δ : ℚ) * (z r : ℚ) - (u₀ r : ℚ)) := by rw [hrow]
        _ = ∑ r : Fin p.1, (quadMat p i r : ℚ) * ((Δ : ℚ) * (z i : ℚ) - (u₀ i : ℚ)) * ((Δ : ℚ) * (z r : ℚ) - (u₀ r : ℚ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    push_cast; linarith
  have hd1 : ((q : ℤ) ^ (k + 1)) ∣ (Δ * ∑ i : Fin p.1, (Δ * z i - u₀ i) * (∑ r : Fin p.1, quadMat p i r * z r + quadLin p i)) :=
    dvd_mul_of_dvd_right (Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hall i) _) Δ
  have hd2 : ((q : ℤ) ^ (k + 1)) ∣ (2 * Δ ^ 2 * quadEvalInt p z) :=
    dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (q : ℤ) (show k + 1 ≤ 2 * k + 1 by omega)) hz) _
  have hdN : ((q : ℤ) ^ (k + 1)) ∣ N := by rw [hN_id]; exact dvd_sub hd1 hd2
  have hnat : q ^ (k + 1) ∣ N.natAbs := by
    rw [← Int.natCast_dvd_natCast, Int.natCast_pow]; exact Int.dvd_natAbs.mpr hdN
  have hle := (multiplicity_dvd_iff_le (Int.natAbs_pos.mpr hN).ne').mp hnat
  change k + 1 ≤ k at hle; omega

/-- For `N ≠ 0`, any `ℚ`-solution `x_Q` is automatically smooth (`M x_Q + ℓ ≠ 0`). -/
lemma smooth_rat_of_N_ne_zero (p : QuadInput) (I : Finset (Fin p.1))
    (hker : ∀ k : Fin p.1, ∀ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) I k j = 0)
    (hin : ∀ k : Fin p.1, ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) I k j = 0)
    (hN : matQ (quadMat p) (centerVec (quadMat p) (quadLin p) I) -
      2 * (minorDet (quadMat p) I) ^ 2 * quadConst p ≠ 0)
    (x_Q : Fin p.1 → ℚ) (hx_Q : quadEval p 1 x_Q = 0) :
    ∃ j : Fin p.1, ∑ r : Fin p.1, (quadMat p j r : ℚ) * x_Q r + (quadLin p j : ℚ) ≠ 0 := by
  by_contra hall; push Not at hall
  let Δ := minorDet (quadMat p) I
  let u₀ := centerVec (quadMat p) (quadLin p) I
  let N := matQ (quadMat p) u₀ - 2 * Δ ^ 2 * quadConst p
  have hcs := two_mul_quadEval_complete_square p I hker hin x_Q
  dsimp only at hcs
  rw [hx_Q, mul_zero] at hcs
  have hMu : ∀ i : Fin p.1, ∑ r : Fin p.1, (quadMat p i r : ℚ) * (u₀ r : ℚ) =
      -((Δ : ℚ) * (quadLin p i : ℚ)) := fun i => by
    exact_mod_cast mat_mul_centerVec (quadMat_symm p) (quadLin p) I hker hin i
  have hQ0 : ∑ i : Fin p.1, ∑ j : Fin p.1,
      (quadMat p i j : ℚ) * ((Δ : ℚ) * x_Q i - (u₀ i : ℚ)) * ((Δ : ℚ) * x_Q j - (u₀ j : ℚ)) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    have hrow : ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((Δ : ℚ) * x_Q j - (u₀ j : ℚ)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hMu i]
      have h1 : ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((Δ : ℚ) * x_Q j) =
          (Δ : ℚ) * ∑ j : Fin p.1, (quadMat p i j : ℚ) * x_Q j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1]; linear_combination (Δ : ℚ) * hall i
    calc ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((Δ : ℚ) * x_Q i - (u₀ i : ℚ)) * ((Δ : ℚ) * x_Q j - (u₀ j : ℚ))
        = ((Δ : ℚ) * x_Q i - (u₀ i : ℚ)) * ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((Δ : ℚ) * x_Q j - (u₀ j : ℚ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hrow, mul_zero]
  rw [hQ0, zero_sub] at hcs
  exact Int.cast_ne_zero.mpr hN (by linarith : (N : ℚ) = 0)

/-- For `N = 0` with an isotropic vector `z_iso : Fin p.1 → ℤ` (`z_iso^T M z_iso = 0`) and
`g_iso := (M z_iso)_{j_iso} ≠ 0`, any integer solution `x_0` mod `q^(4 * k_iso + 1)`
(where `k_iso = multiplicity q g_iso.natAbs`) yields a smooth local solution! -/
lemma smooth_of_iso_local (p : QuadInput)
    (z_iso : Fin p.1 → ℤ) (hz_iso : matQ (quadMat p) z_iso = 0)
    (j_iso : Fin p.1) (hg_iso : ∑ r : Fin p.1, quadMat p j_iso r * z_iso r ≠ 0)
    (q : ℕ) (hq : q.Prime) (x₀ : Fin p.1 → ℤ)
    (hx₀ : ((q : ℤ) ^ (4 * multiplicity q (∑ r : Fin p.1, quadMat p j_iso r * z_iso r).natAbs + 1)) ∣ quadEvalInt p x₀) :
    ∃ (k : ℕ) (z : Fin p.1 → ℤ) (j : Fin p.1),
      ((q : ℤ) ^ (2 * k + 1)) ∣ quadEvalInt p z ∧
      ¬ ((q : ℤ) ^ (k + 1)) ∣ (∑ r : Fin p.1, quadMat p j r * z r + quadLin p j) := by
  let g_iso : ℤ := ∑ r : Fin p.1, quadMat p j_iso r * z_iso r
  let k_iso : ℕ := multiplicity q g_iso.natAbs
  have : Fact q.Prime := ⟨hq⟩
  by_cases hex : ∃ j : Fin p.1, ¬ ((q : ℤ) ^ (2 * k_iso + 1)) ∣ (∑ r : Fin p.1, quadMat p j r * x₀ r + quadLin p j)
  · obtain ⟨j, hj⟩ := hex
    exact ⟨2 * k_iso, x₀, j, by simpa [show 2 * (2 * k_iso) + 1 = 4 * k_iso + 1 by omega] using hx₀, hj⟩
  · push Not at hex
    -- Shift x₀ by z_iso: quadEvalInt p (x₀ + z_iso) = quadEvalInt p x₀ + ∑ i, (M x₀ + ℓ)_i * z_iso i!
    let z₁ : Fin p.1 → ℤ := fun i => x₀ i + z_iso i
    have hf_z1 : quadEvalInt p z₁ =
        quadEvalInt p x₀ + ∑ i : Fin p.1, (∑ r : Fin p.1, quadMat p i r * x₀ r + quadLin p i) * z_iso i := by
      apply Int.cast_injective (α := ℚ)
      have h1 : 2 * (quadEvalInt p z₁ : ℚ) =
          2 * (quadEvalInt p x₀ : ℚ) +
          2 * ∑ i : Fin p.1, (∑ r : Fin p.1, (quadMat p i r : ℚ) * (x₀ r : ℚ) + (quadLin p i : ℚ)) * (z_iso i : ℚ) := by
        rw [quadEvalInt_cast, quadEvalInt_cast, quadEval_one_eq, quadEval_one_eq,
          mul_add, mul_add, mul_add, mul_add, two_mul_quadEval_zero, two_mul_quadEval_zero]
        have hz_q : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (z_iso i : ℚ) * (z_iso j : ℚ) = 0 := by
          exact_mod_cast hz_iso
        have hsp : ∀ i j : Fin p.1,
            (quadMat p i j : ℚ) * (z₁ i : ℚ) * (z₁ j : ℚ) =
            (quadMat p i j : ℚ) * (x₀ i : ℚ) * (x₀ j : ℚ) +
            (quadMat p i j : ℚ) * (x₀ i : ℚ) * (z_iso j : ℚ) +
            (quadMat p j i : ℚ) * (x₀ j : ℚ) * (z_iso i : ℚ) +
            (quadMat p i j : ℚ) * (z_iso i : ℚ) * (z_iso j : ℚ) := fun i j => by
          dsimp [z₁]; push_cast; rw [quadMat_symm p j i]; ring
        simp_rw [hsp, Finset.sum_add_distrib]
        rw [hz_q, add_zero]
        have hcross : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (x₀ i : ℚ) * (z_iso j : ℚ) =
            ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p j i : ℚ) * (x₀ j : ℚ) * (z_iso i : ℚ) := by
          rw [Finset.sum_comm]
        rw [hcross]
        have hlin : ∑ i : Fin p.1, (quadLin p i : ℚ) * (z₁ i : ℚ) =
            (∑ i : Fin p.1, (quadLin p i : ℚ) * (x₀ i : ℚ)) +
            ∑ i : Fin p.1, (quadLin p i : ℚ) * (z_iso i : ℚ) := by
          dsimp [z₁]; simp_rw [Int.cast_add, mul_add, Finset.sum_add_distrib]
        rw [hlin]
        have hsum_rhs : ∑ i : Fin p.1, (∑ r : Fin p.1, (quadMat p i r : ℚ) * (x₀ r : ℚ) + (quadLin p i : ℚ)) * (z_iso i : ℚ) =
            (∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p j i : ℚ) * (x₀ j : ℚ) * (z_iso i : ℚ)) +
            ∑ i : Fin p.1, (quadLin p i : ℚ) * (z_iso i : ℚ) := by
          simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [quadMat_symm p j i]
        rw [hsum_rhs]; ring
      push_cast at h1 ⊢; linarith
    refine ⟨k_iso, z₁, j_iso, ?_, ?_⟩
    · rw [hf_z1]
      exact dvd_add (dvd_trans (pow_dvd_pow (q : ℤ) (show 2 * k_iso + 1 ≤ 4 * k_iso + 1 by omega)) hx₀)
        (Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hex i) _)
    · have hgrad_z1 : ∑ r : Fin p.1, quadMat p j_iso r * z₁ r + quadLin p j_iso =
          (∑ r : Fin p.1, quadMat p j_iso r * x₀ r + quadLin p j_iso) + g_iso := by
        dsimp [z₁, g_iso]; simp_rw [mul_add, Finset.sum_add_distrib]; ring
      rw [hgrad_z1]
      intro hd
      have h1 : ((q : ℤ) ^ (k_iso + 1)) ∣ (∑ r : Fin p.1, quadMat p j_iso r * x₀ r + quadLin p j_iso) :=
        dvd_trans (pow_dvd_pow (q : ℤ) (show k_iso + 1 ≤ 2 * k_iso + 1 by omega)) (hex j_iso)
      have hdg : ((q : ℤ) ^ (k_iso + 1)) ∣ g_iso := by
        have := dvd_sub hd h1; simpa using this
      have hnat : q ^ (k_iso + 1) ∣ g_iso.natAbs := by
        rw [← Int.natCast_dvd_natCast, Int.natCast_pow]; exact Int.dvd_natAbs.mpr hdg
      have hle := (multiplicity_dvd_iff_le (Int.natAbs_pos.mpr hg_iso).ne').mp hnat
      change k_iso + 1 ≤ k_iso at hle; omega

/-- For `N = 0` with an isotropic vector `z_iso`, `u₀ / Δ + z_iso` gives a smooth `ℤ_q`-solution
at every prime `q ∤ Δ * g_iso`! -/
lemma smooth_of_iso_unramified (p : QuadInput) (I : Finset (Fin p.1))
    (hker : ∀ k : Fin p.1, ∀ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) I k j = 0)
    (hin : ∀ k : Fin p.1, ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) I k j = 0)
    (hN0 : matQ (quadMat p) (centerVec (quadMat p) (quadLin p) I) -
      2 * (minorDet (quadMat p) I) ^ 2 * quadConst p = 0)
    (z_iso : Fin p.1 → ℤ) (hz_iso : matQ (quadMat p) z_iso = 0)
    (j_iso : Fin p.1) (q : ℕ) (hq : q.Prime)
    (hΔq : ¬ (q : ℤ) ∣ minorDet (quadMat p) I)
    (hgq : ¬ (q : ℤ) ∣ (∑ r : Fin p.1, quadMat p j_iso r * z_iso r)) :
    ∃ (z : Fin p.1 → ℤ),
      (q : ℤ) ∣ quadEvalInt p z ∧
      ¬ (q : ℤ) ∣ (∑ r : Fin p.1, quadMat p j_iso r * z r + quadLin p j_iso) := by
  let Δ := minorDet (quadMat p) I
  let u₀ := centerVec (quadMat p) (quadLin p) I
  -- Invert Δ mod 2*q (or mod q for q odd, and mod 2 for q = 2):
  -- Actually `quadEvalInt p z` satisfies `2 * Δ^2 * quadEvalInt p z = (Δ z - u₀)^T M (Δ z - u₀)`.
  -- Pick `invΔ` with `q^2 ∣ Δ * invΔ - 1` (works for q = 2 too since q ∤ Δ -> gcd(q^2, Δ) = 1!).
  have hcop : Nat.Coprime (q ^ 2) Δ.natAbs :=
    (hq.coprime_iff_not_dvd.mpr fun hd => hΔq (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))).pow_left 2
  obtain ⟨u_inv, v_inv, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have hinv_ex : ∃ invΔ : ℤ, ((q : ℤ) ^ 2) ∣ (Δ * invΔ - 1) := by
    rcases Int.natAbs_eq Δ with h | h
    · refine ⟨v_inv, ⟨-u_inv, ?_⟩⟩; rw [h]; rw [Int.natCast_pow] at huv; linear_combination huv
    · refine ⟨-v_inv, ⟨-u_inv, ?_⟩⟩; rw [h]; rw [Int.natCast_pow] at huv; linear_combination huv
  obtain ⟨invΔ, hinvΔ⟩ := hinv_ex
  let z : Fin p.1 → ℤ := fun i => invΔ * u₀ i + z_iso i
  refine ⟨z, ?_, ?_⟩
  · -- 2 * Δ^2 * quadEvalInt p z = (Δ z - u₀)^T M (Δ z - u₀), and Δ z - u₀ ≡ Δ z_iso (mod q^2)!
    have hcs_int : 2 * Δ ^ 2 * quadEvalInt p z =
        matQ (quadMat p) (fun i => Δ * z i - u₀ i) := by
      apply Int.cast_injective (α := ℚ)
      have hcs := two_mul_quadEval_complete_square p I hker hin (fun i => (z i : ℚ))
      rw [← quadEvalInt_cast] at hcs
      have hN0Q : ((matQ (quadMat p) u₀ - 2 * Δ ^ 2 * quadConst p : ℤ) : ℚ) = 0 := by exact_mod_cast hN0
      unfold matQ matB; push_cast; linarith
    have hdiff : ∀ i : Fin p.1, ((q : ℤ) ^ 2) ∣ ((Δ * z i - u₀ i) - Δ * z_iso i) := fun i => by
      have heq : (Δ * z i - u₀ i) - Δ * z_iso i = u₀ i * (Δ * invΔ - 1) := by dsimp [z]; ring
      rw [heq]; exact dvd_mul_of_dvd_right hinvΔ _
    have hq2_mat : ((q : ℤ) ^ 2) ∣ matQ (quadMat p) (fun i => Δ * z i - u₀ i) := by
      have hmod : (matQ (quadMat p) (fun i => Δ * z i - u₀ i) : ZMod (q ^ 2)) =
          (matQ (quadMat p) (fun i => Δ * z_iso i) : ZMod (q ^ 2)) := by
        have hpt : ∀ i, (Δ : ZMod (q ^ 2)) * (z i : ZMod (q ^ 2)) - (u₀ i : ZMod (q ^ 2)) =
            (Δ : ZMod (q ^ 2)) * (z_iso i : ZMod (q ^ 2)) := fun i =>
          sub_eq_zero.mp (by
            have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ 2)).mpr (by simpa using hdiff i)
            push_cast at h; linear_combination h)
        unfold matQ matB; push_cast
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hpt i, hpt j]
      have h0 : matQ (quadMat p) (fun i => Δ * z_iso i) = 0 := by
        have heq : matQ (quadMat p) (fun i => Δ * z_iso i) = Δ ^ 2 * matQ (quadMat p) z_iso := by
          unfold matQ matB; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [heq, hz_iso, mul_zero]
      rw [h0, Int.cast_zero] at hmod
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ 2)).mp hmod
    rw [← hcs_int] at hq2_mat
    -- Since q ∤ Δ, gcd(q^2, Δ^2) = 1, so q^2 ∣ 2 * quadEvalInt p z, hence q ∣ quadEvalInt p z!
    have hcop2 : IsCoprime ((q : ℤ) ^ 2) (Δ ^ 2) := by
      have h1 : IsCoprime (q : ℤ) Δ := by
        rcases Int.natAbs_eq Δ with h | h
        · rw [h]; exact Nat.isCoprime_iff_coprime.mpr (hq.coprime_iff_not_dvd.mpr fun hd =>
            hΔq (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)))
        · rw [h]; exact (Nat.isCoprime_iff_coprime.mpr (hq.coprime_iff_not_dvd.mpr fun hd =>
            hΔq (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)))).neg_right
      exact (h1.pow_left).pow_right
    have hq2_2f : ((q : ℤ) ^ 2) ∣ (2 * quadEvalInt p z) := by
      have hre : 2 * Δ ^ 2 * quadEvalInt p z = Δ ^ 2 * (2 * quadEvalInt p z) := by ring
      rw [hre] at hq2_mat
      exact hcop2.dvd_of_dvd_mul_left hq2_mat
    by_cases hq2 : q = 2
    · subst hq2
      obtain ⟨r, hr⟩ := hq2_2f
      refine ⟨r, ?_⟩
      have : (2 : ℤ) ^ 2 * r = 2 * (2 * r) := by ring
      push_cast at hr ⊢; linarith
    · have hcop_2 : IsCoprime (q : ℤ) 2 :=
        Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)
      exact hcop_2.dvd_of_dvd_mul_left (dvd_trans (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)) hq2_2f)
  · -- Δ * (M z + ℓ)_{j_iso} ≡ Δ * (M z_iso)_{j_iso} (mod q) since M u₀ = -Δ ℓ and Δ * invΔ ≡ 1 (mod q)!
    intro hd
    have hMu := mat_mul_centerVec (quadMat_symm p) (quadLin p) I hker hin j_iso
    have hid : Δ * (∑ r : Fin p.1, quadMat p j_iso r * z r + quadLin p j_iso) =
        Δ * (∑ r : Fin p.1, quadMat p j_iso r * z_iso r) - Δ * quadLin p j_iso * (Δ * invΔ - 1) := by
      dsimp [z]
      have h1 : ∑ r : Fin p.1, quadMat p j_iso r * (invΔ * u₀ r + z_iso r) =
          invΔ * (∑ r : Fin p.1, quadMat p j_iso r * u₀ r) + ∑ r : Fin p.1, quadMat p j_iso r * z_iso r := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun r _ => by ring
      rw [h1, hMu]; ring
    have hq_inv : (q : ℤ) ∣ (Δ * invΔ - 1) := dvd_trans (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)) hinvΔ
    have hd_prod : (q : ℤ) ∣ (Δ * (∑ r : Fin p.1, quadMat p j_iso r * z_iso r)) := by
      have h1 : Δ * (∑ r : Fin p.1, quadMat p j_iso r * z_iso r) =
          Δ * (∑ r : Fin p.1, quadMat p j_iso r * z r + quadLin p j_iso) + Δ * quadLin p j_iso * (Δ * invΔ - 1) := by
        linarith
      rw [h1]; exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hq_inv _)
    rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hd_prod with h1 | h2
    · exact hΔq h1
    · exact hgq h2

end SmoothLocalHelpers

section ElementaryObstructions

/-- Any congruence obstruction mod `M > 0` coprime to `S` implies `¬ quadSol L p`. -/
lemma not_quadSol_of_congr_obstruction {S : Set ℕ} (hSpr : ∀ q ∈ S, q.Prime)
    (p : QuadInput) (M : ℕ) (hM_pos : 0 < M) (hM_cop : ∀ q ∈ S, Nat.Coprime M q)
    (hno : ∀ x : Fin p.1 → ℤ, ¬ ((M : ℤ) ∣ quadEvalInt p x)) :
    ¬ quadSol (Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)) p := by
  let L := Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)
  rintro ⟨x, hxL, hxq⟩
  have : NeZero M := ⟨hM_pos.ne'⟩
  let r : Fin p.1 → ℤ := fun i => ((modMap M (x i)).val : ℤ)
  have hmod_r : ∀ i, modMap M (x i) = (r i : ZMod M) := fun i => by
    simp [r, ZMod.natCast_zmod_val]
  have hmod_int : ∀ a : ℤ, modMap M (a : ℚ) = (a : ZMod M) := fun a => by unfold modMap; simp
  have hzero : (quadEvalInt p r : ZMod M) = 0 := by
    have hterm : ∀ t ∈ p.2,
        modMap M ((t.1 : ℚ) * evalY p.1 1 x t.2.1 * evalY p.1 1 x t.2.2) =
        ((t.1 * (if t.2.1 = 0 then 1 else if h : t.2.1 - 1 < p.1 then r ⟨t.2.1 - 1, h⟩ else 0) *
                (if t.2.2 = 0 then 1 else if h : t.2.2 - 1 < p.1 then r ⟨t.2.2 - 1, h⟩ else 0) : ℤ) : ZMod M) := by
      intro t _
      have hY : ∀ k : ℕ, evalY p.1 1 x k ∈ L ∧
          modMap M (evalY p.1 1 x k) =
            ((if k = 0 then (1 : ℤ) else if h : k - 1 < p.1 then r ⟨k - 1, h⟩ else 0 : ℤ) : ZMod M) := by
        intro k; unfold evalY; split_ifs with h0 h1
        · exact ⟨L.one_mem, by simpa using hmod_int 1⟩
        · exact ⟨hxL ⟨k - 1, h1⟩, by rw [hmod_r ⟨k - 1, h1⟩]⟩
        · exact ⟨L.zero_mem, by simpa using hmod_int 0⟩
      have h1 := hY t.2.1; have h2 := hY t.2.2
      have hmul1 : (t.1 : ℚ) * evalY p.1 1 x t.2.1 ∈ L := L.mul_mem (L.intCast_mem t.1) h1.1
      rw [modMap_mul hSpr hM_cop hmul1 h2.1,
          modMap_mul hSpr hM_cop (L.intCast_mem t.1) h1.1,
          hmod_int t.1, h1.2, h2.2]
      push_cast; rfl
    have hsum_mem : ∀ l : List (ℤ × ℕ × ℕ),
        (∀ t ∈ l, (t.1 : ℚ) * evalY p.1 1 x t.2.1 * evalY p.1 1 x t.2.2 ∈ L) →
        (l.map (fun t => (t.1 : ℚ) * evalY p.1 1 x t.2.1 * evalY p.1 1 x t.2.2)).sum ∈ L ∧
        modMap M (l.map (fun t => (t.1 : ℚ) * evalY p.1 1 x t.2.1 * evalY p.1 1 x t.2.2)).sum =
          (l.map (fun t => modMap M ((t.1 : ℚ) * evalY p.1 1 x t.2.1 * evalY p.1 1 x t.2.2))).sum := by
      intro l hl; induction l with
      | nil => exact ⟨L.zero_mem, by simpa using hmod_int 0⟩
      | cons a tl ih =>
        have ha := hl a List.mem_cons_self
        have htl := ih (fun t ht => hl t (List.mem_cons_of_mem a ht))
        simp only [List.map_cons, List.sum_cons]
        refine ⟨((⟨_, ha⟩ : L) + ⟨_, htl.1⟩).2, ?_⟩
        rw [modMap_add hSpr hM_cop ha htl.1, htl.2]
    have hall : ∀ t ∈ p.2, (t.1 : ℚ) * evalY p.1 1 x t.2.1 * evalY p.1 1 x t.2.2 ∈ L := fun t _ => by
      have hY : ∀ k, evalY p.1 1 x k ∈ L := fun k => by
        unfold evalY; split_ifs with h0 h1; exact L.one_mem; exact hxL ⟨k - 1, h1⟩; exact L.zero_mem
      exact L.mul_mem (L.mul_mem (L.intCast_mem t.1) (hY t.2.1)) (hY t.2.2)
    have hmap := (hsum_mem p.2 hall).2
    change modMap M (quadEval p 1 x) = _ at hmap
    rw [hxq, show modMap M (0 : ℚ) = 0 from by simpa using hmod_int 0] at hmap
    unfold quadEvalInt; rw [Int.cast_list_sum, List.map_map, hmap]
    congr 1; apply List.map_congr_left; intro t ht; exact (hterm t ht).symm
  exact hno r ((ZMod.intCast_zmod_eq_zero_iff_dvd (quadEvalInt p r) M).mp hzero)

/-- Rank 1 characterization: when `I = {i₀}`, `a = quadMat p i₀ i₀ ≠ 0`, `hker`, `hin`,
`quadSol L p ↔ ∃ s : ℤ, s^2 = a * N ∧ (∃ y : Fin p.1 → ℤ, nonSPart inS (a * a).natAbs ∣ (a * u₀ i₀ + s + ∑ k ≠ i₀, y k * ...))` —
even simpler: `a * (Δ x_{i₀} - u₀_{i₀} - ∑_{k ≠ i₀} x_k * kerVec k i₀) = ± s`! -/
lemma rank1_sol_iff {S : Set ℕ} {inS : ℕ → Bool}
    (hinS : ∀ q, inS q = true ↔ q ∈ S) (hSpr : ∀ q ∈ S, q.Prime)
    (p : QuadInput) (i₀ : Fin p.1) (ha : quadMat p i₀ i₀ ≠ 0)
    (hker : ∀ k : Fin p.1, ∀ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) {i₀} k j = 0)
    (hin : ∀ k : Fin p.1, ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) {i₀} k j = 0) :
    let L := Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)
    let a := quadMat p i₀ i₀
    let u₀ := centerVec (quadMat p) (quadLin p) {i₀}
    let N := matQ (quadMat p) u₀ - 2 * a ^ 2 * quadConst p
    let M₁ := nonSPart inS (a * a).natAbs
    quadSol L p ↔ ∃ s : ℤ, s ^ 2 = a * N ∧
      ∃ y : Fin p.1 → ℤ,
        (M₁ : ℤ) ∣ (a * u₀ i₀ + s + ∑ k : Fin p.1, if k = i₀ then 0 else y k * (a * kerVec (quadMat p) {i₀} k i₀)) := by
  intro L a u₀ N M₁
  have hΔ_eq : minorDet (quadMat p) {i₀} = a := by
    unfold minorDet; rw [Matrix.det_unique]; rfl
  have hM₁_pos : 0 < M₁ := nonSPart_pos inS (a * a).natAbs
  have hM₁_cop : ∀ q ∈ S, Nat.Coprime M₁ q := nonSPart_coprime hinS hSpr (a * a).natAbs
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  -- Identity for any x : Fin p.1 → ℚ:
  -- 2 * a^2 * quadEval p 1 x = a * (a * x i₀ - u₀ i₀ - ∑_{k ≠ i₀} x k * kerVec k i₀)^2 - N!
  have hid : ∀ x : Fin p.1 → ℚ,
      2 * (a : ℚ) ^ 2 * quadEval p 1 x =
      (a : ℚ) * ((a : ℚ) * x i₀ - (u₀ i₀ : ℚ) - ∑ k : Fin p.1, if k = i₀ then 0 else x k * (kerVec (quadMat p) {i₀} k i₀ : ℚ)) ^ 2 - (N : ℚ) := by
    intro x
    have hcs := two_mul_quadEval_complete_square p {i₀} hker hin x
    rw [hΔ_eq] at hcs
    change 2 * (a : ℚ) ^ 2 * quadEval p 1 x =
      (∑ i : Fin p.1, ∑ j : Fin p.1,
        (quadMat p i j : ℚ) * ((a : ℚ) * x i - (u₀ i : ℚ)) * ((a : ℚ) * x j - (u₀ j : ℚ))) - (N : ℚ) at hcs
    rw [hcs]; congr 1
    let v : Fin p.1 → ℚ := fun j => (a : ℚ) * x j - (u₀ j : ℚ)
    let v' : Fin p.1 → ℚ := fun j => v j - ∑ k : Fin p.1, if k = i₀ then 0 else x k * (kerVec (quadMat p) {i₀} k j : ℚ)
    have hv'_out : ∀ j, j ≠ i₀ → v' j = 0 := fun j hj => by
      dsimp [v', v]
      have hu0 : u₀ j = 0 := by simp [u₀, centerVec, hj]
      rw [hu0, Int.cast_zero, sub_zero, Finset.sum_eq_single j]
      · simp [hj, kerVec, hΔ_eq]; ring
      · intro k _ hkj; by_cases hk : k = i₀ <;> simp [hk, kerVec, hkj.symm, hj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hMv' : ∀ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v' j =
        ∑ j : Fin p.1, (quadMat p i j : ℚ) * v j := fun i => by
      dsimp [v']; simp_rw [mul_sub, Finset.sum_sub_distrib]
      suffices ∑ j : Fin p.1, (quadMat p i j : ℚ) *
          (∑ k : Fin p.1, if k = i₀ then 0 else x k * (kerVec (quadMat p) {i₀} k j : ℚ)) = 0 by linarith
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro k _
      by_cases hk : k = i₀
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        have h1 : ∑ j : Fin p.1, (quadMat p i j : ℚ) * (x k * (kerVec (quadMat p) {i₀} k j : ℚ)) =
            x k * ∑ j : Fin p.1, (quadMat p i j : ℚ) * (kerVec (quadMat p) {i₀} k j : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, show ∑ j : Fin p.1, (quadMat p i j : ℚ) * (kerVec (quadMat p) {i₀} k j : ℚ) = 0 from by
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
    rw [hQeq, Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single i₀]
      · dsimp [a, v', v]; ring
      · intro j _ hj; simp [hv'_out j hj]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hv'_out i hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  constructor
  · rintro ⟨x, hxL, hxq⟩
    have h1 := hid x; rw [hxq, mul_zero] at h1
    let rQ : ℚ := (a : ℚ) * ((a : ℚ) * x i₀ - (u₀ i₀ : ℚ) - ∑ k : Fin p.1, if k = i₀ then 0 else x k * (kerVec (quadMat p) {i₀} k i₀ : ℚ))
    have hrQ_sq : rQ ^ 2 = ((a * N : ℤ) : ℚ) := by
      dsimp [rQ]; push_cast; linear_combination (a : ℚ) * h1.symm
    obtain ⟨s, hs⟩ := int_eq_rat_sq_iff.mp ⟨rQ, hrQ_sq⟩
    -- rQ = s or rQ = -s; pick s' = s or -s so rQ = s'!
    have hpm : rQ = (s : ℚ) ∨ rQ = -(s : ℚ) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hrQ_sq]; exact_mod_cast hs.symm)
    obtain ⟨s', hs'_sq, hs'_eq⟩ : ∃ s' : ℤ, s' ^ 2 = a * N ∧ rQ = (s' : ℚ) := by
      rcases hpm with h | h
      · exact ⟨s, hs, h⟩
      · exact ⟨-s, by rw [neg_sq]; exact hs, by push_cast; exact h⟩
    refine ⟨s', hs'_sq, ?_⟩
    have : NeZero M₁ := ⟨hM₁_pos.ne'⟩
    let y : Fin p.1 → ℤ := fun k => ((modMap M₁ (x k)).val : ℤ)
    have hmod_y : ∀ k, modMap M₁ (x k) = (y k : ZMod M₁) := fun k => by simp [y, ZMod.natCast_zmod_val]
    have hmod_int : ∀ c : ℤ, modMap M₁ (c : ℚ) = (c : ZMod M₁) := fun c => by unfold modMap; simp
    -- a^2 * x i₀ = a * u₀ i₀ + s' + ∑_{k ≠ i₀} x k * (a * kerVec k i₀)
    have heq_a2 : ((a * a : ℤ) : ℚ) * x i₀ =
        ((a * u₀ i₀ + s' : ℤ) : ℚ) + ∑ k : Fin p.1, if k = i₀ then 0 else x k * ((a * kerVec (quadMat p) {i₀} k i₀ : ℤ) : ℚ) := by
      have hsum : (a : ℚ) * ∑ k : Fin p.1, (if k = i₀ then 0 else x k * (kerVec (quadMat p) {i₀} k i₀ : ℚ)) =
          ∑ k : Fin p.1, if k = i₀ then 0 else x k * ((a * kerVec (quadMat p) {i₀} k i₀ : ℤ) : ℚ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> push_cast <;> ring
      dsimp [rQ] at hs'_eq; push_cast at hsum ⊢; linarith
    -- Apply modMap M₁ to both sides! Since M₁ ∣ (a * a).natAbs, modMap M₁ ((a * a) * x i₀) = 0!
    have hM₁_dvd : (M₁ : ℤ) ∣ (a * a) := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (nonSPart_dvd inS (Int.natAbs_ne_zero.mpr (mul_ne_zero ha ha))))
    have hmod_lhs : modMap M₁ (((a * a : ℤ) : ℚ) * x i₀) = 0 := by
      rw [modMap_mul hSpr hM₁_cop (L.intCast_mem _) (hxL i₀), hmod_int]
      have h0 : ((a * a : ℤ) : ZMod M₁) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hM₁_dvd
      rw [h0, zero_mul]
    have hsum_mod : ∀ fs : Finset (Fin p.1),
        (∑ k ∈ fs, if k = i₀ then (0 : ℚ) else x k * ((a * kerVec (quadMat p) {i₀} k i₀ : ℤ) : ℚ)) ∈ L ∧
        modMap M₁ (∑ k ∈ fs, if k = i₀ then (0 : ℚ) else x k * ((a * kerVec (quadMat p) {i₀} k i₀ : ℤ) : ℚ)) =
          ∑ k ∈ fs, if k = i₀ then (0 : ZMod M₁) else (y k : ZMod M₁) * ((a * kerVec (quadMat p) {i₀} k i₀ : ℤ) : ZMod M₁) := by
      intro fs; induction fs using Finset.induction_on with
      | empty => exact ⟨L.zero_mem, by simpa using hmod_int 0⟩
      | insert k fs hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        have hkL : (if k = i₀ then (0 : ℚ) else x k * ((a * kerVec (quadMat p) {i₀} k i₀ : ℤ) : ℚ)) ∈ L := by
          split_ifs; exact L.zero_mem; exact L.mul_mem (hxL k) (L.intCast_mem _)
        refine ⟨((⟨_, hkL⟩ : L) + ⟨_, ih.1⟩).2, ?_⟩
        rw [modMap_add hSpr hM₁_cop hkL ih.1, ih.2]
        congr 1; split_ifs
        · simpa using hmod_int 0
        · rw [modMap_mul hSpr hM₁_cop (hxL k) (L.intCast_mem _), hmod_y k, hmod_int]
    have hmod_rhs : modMap M₁ (((a * u₀ i₀ + s' : ℤ) : ℚ) +
        ∑ k : Fin p.1, if k = i₀ then 0 else x k * ((a * kerVec (quadMat p) {i₀} k i₀ : ℤ) : ℚ)) =
        ((a * u₀ i₀ + s' + ∑ k : Fin p.1, if k = i₀ then 0 else y k * (a * kerVec (quadMat p) {i₀} k i₀) : ℤ) : ZMod M₁) := by
      rw [modMap_add hSpr hM₁_cop (L.intCast_mem _) (hsum_mod Finset.univ).1, hmod_int, (hsum_mod Finset.univ).2]
      push_cast; rfl
    rw [heq_a2, hmod_rhs] at hmod_lhs
    exact ⟨y, (ZMod.intCast_zmod_eq_zero_iff_dvd _ M₁).mp hmod_lhs⟩
  · rintro ⟨s, hs, y, ⟨q_div, hq_div⟩⟩
    have ha2_pos : 0 < (a * a).natAbs := Int.natAbs_pos.mpr (mul_ne_zero ha ha)
    have hM₁_dvd : M₁ ∣ (a * a).natAbs := nonSPart_dvd inS ha2_pos.ne'
    let u : ℕ := (a * a).natAbs / M₁
    have hu_mul : M₁ * u = (a * a).natAbs := Nat.mul_div_cancel' hM₁_dvd
    have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd ha2_pos hM₁_dvd) hM₁_pos
    have hu_inv : (u : ℚ)⁻¹ ∈ L := inv_nat_mem_adjoin rfl hu_pos (nonSPart_quot_inS hinS hSpr ha2_pos.ne')
    have ha2_eq : ((a * a).natAbs : ℤ) = a * a := Int.natAbs_of_nonneg (mul_self_nonneg a)
    let x : Fin p.1 → ℚ := fun k =>
      if k = i₀ then ((a * u₀ i₀ + s + ∑ r : Fin p.1, if r = i₀ then 0 else y r * (a * kerVec (quadMat p) {i₀} r i₀) : ℤ) : ℚ) / ((a * a : ℤ) : ℚ)
      else (y k : ℚ)
    refine ⟨x, fun k => ?_, ?_⟩
    · dsimp [x]; split_ifs with hk
      · have hval : ((a * u₀ i₀ + s + ∑ r : Fin p.1, if r = i₀ then 0 else y r * (a * kerVec (quadMat p) {i₀} r i₀) : ℤ) : ℚ) / ((a * a : ℤ) : ℚ) =
            (q_div : ℚ) * (u : ℚ)⁻¹ := by
          have h1 : ((a * u₀ i₀ + s + ∑ r : Fin p.1, if r = i₀ then 0 else y r * (a * kerVec (quadMat p) {i₀} r i₀) : ℤ) : ℚ) =
              (M₁ : ℚ) * (q_div : ℚ) := by exact_mod_cast hq_div
          have h2 : ((a * a : ℤ) : ℚ) = (M₁ : ℚ) * (u : ℚ) := by
            rw [← ha2_eq, ← hu_mul]; push_cast; rfl
          have hM₁0 : (M₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁_pos.ne'
          have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
          rw [h1, h2]; field_simp [hM₁0, hu0]
        rw [hval]; exact L.mul_mem (L.intCast_mem q_div) hu_inv
      · exact L.intCast_mem (y k)
    · have h1 := hid x
      have hlin : (a : ℚ) * ((a : ℚ) * x i₀ - (u₀ i₀ : ℚ) - ∑ k : Fin p.1, if k = i₀ then 0 else x k * (kerVec (quadMat p) {i₀} k i₀ : ℚ)) = (s : ℚ) := by
        have hxi0 : (a : ℚ) ^ 2 * x i₀ =
            (a : ℚ) * (u₀ i₀ : ℚ) + (s : ℚ) + ∑ r : Fin p.1, if r = i₀ then 0 else (y r : ℚ) * ((a : ℚ) * (kerVec (quadMat p) {i₀} r i₀ : ℚ)) := by
          dsimp [x]; rw [if_pos rfl]
          have ha2Q : ((a * a : ℤ) : ℚ) = (a : ℚ) ^ 2 := by push_cast; ring
          rw [ha2Q, mul_div_cancel₀ _ (pow_ne_zero 2 haQ)]
          push_cast; rfl
        have hsum_x : (a : ℚ) * ∑ k : Fin p.1, (if k = i₀ then 0 else x k * (kerVec (quadMat p) {i₀} k i₀ : ℚ)) =
            ∑ r : Fin p.1, if r = i₀ then 0 else (y r : ℚ) * ((a : ℚ) * (kerVec (quadMat p) {i₀} r i₀ : ℚ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
            by_cases hk : k = i₀ <;> simp [hk, x]; ring
        linarith
      have h2 : 2 * (a : ℚ) ^ 3 * quadEval p 1 x = 0 := by
        have hsQ : (s : ℚ) ^ 2 = (a : ℚ) * (N : ℚ) := by exact_mod_cast hs
        linear_combination (a : ℚ) * h1 +
          ((a : ℚ) * ((a : ℚ) * x i₀ - (u₀ i₀ : ℚ) - ∑ k : Fin p.1, if k = i₀ then 0 else x k * (kerVec (quadMat p) {i₀} k i₀ : ℚ)) + (s : ℚ)) * hlin +
          hsQ
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 haQ))

/-- Anisotropic `N = 0` characterization: when `minorDet M I ≠ 0`, `hker`, `hin`, `N = 0`,
and `M_I` is anisotropic over `ℚ`, `quadSol L p ↔ ∃ y : Fin p.1 → ℤ, ∀ i ∈ I, M_Δ ∣ (u₀ i + ∑_{k ∉ I} y k * kerVec k i)`
where `M_Δ = nonSPart inS Δ.natAbs`. -/
lemma aniso_N0_sol_iff {S : Set ℕ} {inS : ℕ → Bool}
    (hinS : ∀ q, inS q = true ↔ q ∈ S) (hSpr : ∀ q ∈ S, q.Prime)
    (p : QuadInput) (I : Finset (Fin p.1)) (hI_det : minorDet (quadMat p) I ≠ 0)
    (hker : ∀ k : Fin p.1, ∀ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) I k j = 0)
    (hin : ∀ k : Fin p.1, ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) I k j = 0)
    (hN0 : matQ (quadMat p) (centerVec (quadMat p) (quadLin p) I) -
      2 * (minorDet (quadMat p) I) ^ 2 * quadConst p = 0)
    (haniso : ∀ w : Fin p.1 → ℚ, (∀ j, j ∉ I → w j = 0) →
      (∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * w i * w j = 0) → ∀ i ∈ I, w i = 0) :
    let L := Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)
    let Δ := minorDet (quadMat p) I
    let u₀ := centerVec (quadMat p) (quadLin p) I
    let MΔ := nonSPart inS Δ.natAbs
    quadSol L p ↔ ∃ y : Fin p.1 → ℤ, ∀ i ∈ I,
      (MΔ : ℤ) ∣ (u₀ i + ∑ k : Fin p.1, if k ∈ I then 0 else y k * kerVec (quadMat p) I k i) := by
  intro L Δ u₀ MΔ
  have hΔQ : (Δ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hI_det
  have hMΔ_pos : 0 < MΔ := nonSPart_pos inS Δ.natAbs
  have hMΔ_cop : ∀ q ∈ S, Nat.Coprime MΔ q := nonSPart_coprime hinS hSpr Δ.natAbs
  -- Helper: projection of `v = Δ x - u₀` onto `I`
  let v_proj : (Fin p.1 → ℚ) → (Fin p.1 → ℚ) := fun x j =>
    (Δ : ℚ) * x j - (u₀ j : ℚ) - ∑ k : Fin p.1, if k ∈ I then 0 else x k * (kerVec (quadMat p) I k j : ℚ)
  have hv_out : ∀ x j, j ∉ I → v_proj x j = 0 := fun x j hj => by
    dsimp [v_proj]
    have hu0 : u₀ j = 0 := by simp [u₀, centerVec, hj]
    rw [hu0, Int.cast_zero, sub_zero, Finset.sum_eq_single j]
    · simp [hj, kerVec]; ring
    · intro k _ hkj; by_cases hk : k ∈ I <;> simp [hk, kerVec, hkj.symm, hj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hv_quad : ∀ x : Fin p.1 → ℚ,
      2 * (Δ : ℚ) ^ 2 * quadEval p 1 x =
      ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v_proj x i * v_proj x j := by
    intro x
    have hcs := two_mul_quadEval_complete_square p I hker hin x
    have hN0Q : ((matQ (quadMat p) u₀ - 2 * Δ ^ 2 * quadConst p : ℤ) : ℚ) = 0 := by exact_mod_cast hN0
    change 2 * (Δ : ℚ) ^ 2 * quadEval p 1 x =
      (∑ i : Fin p.1, ∑ j : Fin p.1,
        (quadMat p i j : ℚ) * ((Δ : ℚ) * x i - (u₀ i : ℚ)) * ((Δ : ℚ) * x j - (u₀ j : ℚ))) -
      ((matQ (quadMat p) u₀ - 2 * Δ ^ 2 * quadConst p : ℤ) : ℚ) at hcs
    rw [hN0Q, sub_zero] at hcs; rw [hcs]
    let v : Fin p.1 → ℚ := fun j => (Δ : ℚ) * x j - (u₀ j : ℚ)
    have hMv' : ∀ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v_proj x j =
        ∑ j : Fin p.1, (quadMat p i j : ℚ) * v j := fun i => by
      dsimp [v_proj, v]; simp_rw [mul_sub, Finset.sum_sub_distrib]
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
    calc ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v i * v j
        = ∑ i : Fin p.1, v i * ∑ j : Fin p.1, (quadMat p i j : ℚ) * v j := by
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin p.1, v i * ∑ j : Fin p.1, (quadMat p i j : ℚ) * v_proj x j := by
          refine Finset.sum_congr rfl fun i _ => by rw [hMv' i]
      _ = ∑ j : Fin p.1, v_proj x j * ∑ i : Fin p.1, (quadMat p j i : ℚ) * v i := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [quadMat_symm p i j]; ring
      _ = ∑ j : Fin p.1, v_proj x j * ∑ i : Fin p.1, (quadMat p j i : ℚ) * v_proj x i := by
          refine Finset.sum_congr rfl fun j _ => by rw [hMv' j]
      _ = ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v_proj x i * v_proj x j := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  constructor
  · rintro ⟨x, hxL, hxq⟩
    have hv0 : ∀ i ∈ I, v_proj x i = 0 :=
      haniso (v_proj x) (hv_out x) (by rw [← hv_quad x, hxq, mul_zero])
    have : NeZero MΔ := ⟨hMΔ_pos.ne'⟩
    let y : Fin p.1 → ℤ := fun k => ((modMap MΔ (x k)).val : ℤ)
    have hmod_y : ∀ k, modMap MΔ (x k) = (y k : ZMod MΔ) := fun k => by simp [y, ZMod.natCast_zmod_val]
    have hmod_int : ∀ c : ℤ, modMap MΔ (c : ℚ) = (c : ZMod MΔ) := fun c => by unfold modMap; simp
    refine ⟨y, fun i hi => ?_⟩
    have heq : (Δ : ℚ) * x i = (u₀ i : ℚ) + ∑ k : Fin p.1, if k ∈ I then 0 else x k * (kerVec (quadMat p) I k i : ℚ) := by
      have := hv0 i hi; dsimp [v_proj] at this; linarith
    have hMΔ_dvd : (MΔ : ℤ) ∣ Δ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (nonSPart_dvd inS (Int.natAbs_ne_zero.mpr hI_det)))
    have hmod_lhs : modMap MΔ ((Δ : ℚ) * x i) = 0 := by
      rw [modMap_mul hSpr hMΔ_cop (L.intCast_mem Δ) (hxL i), hmod_int,
        (ZMod.intCast_zmod_eq_zero_iff_dvd Δ MΔ).mpr hMΔ_dvd, zero_mul]
    have hsum_mod : ∀ fs : Finset (Fin p.1),
        (∑ k ∈ fs, if k ∈ I then (0 : ℚ) else x k * (kerVec (quadMat p) I k i : ℚ)) ∈ L ∧
        modMap MΔ (∑ k ∈ fs, if k ∈ I then (0 : ℚ) else x k * (kerVec (quadMat p) I k i : ℚ)) =
          ∑ k ∈ fs, if k ∈ I then (0 : ZMod MΔ) else (y k : ZMod MΔ) * (kerVec (quadMat p) I k i : ZMod MΔ) := by
      intro fs; induction fs using Finset.induction_on with
      | empty => exact ⟨L.zero_mem, by simpa using hmod_int 0⟩
      | insert k fs hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        have hkL : (if k ∈ I then (0 : ℚ) else x k * (kerVec (quadMat p) I k i : ℚ)) ∈ L := by
          split_ifs; exact L.zero_mem; exact L.mul_mem (hxL k) (L.intCast_mem _)
        refine ⟨((⟨_, hkL⟩ : L) + ⟨_, ih.1⟩).2, ?_⟩
        rw [modMap_add hSpr hMΔ_cop hkL ih.1, ih.2]
        congr 1; split_ifs
        · simpa using hmod_int 0
        · rw [modMap_mul hSpr hMΔ_cop (hxL k) (L.intCast_mem _), hmod_y k, hmod_int]
    have hmod_rhs : modMap MΔ ((u₀ i : ℚ) + ∑ k : Fin p.1, if k ∈ I then 0 else x k * (kerVec (quadMat p) I k i : ℚ)) =
        ((u₀ i + ∑ k : Fin p.1, if k ∈ I then 0 else y k * kerVec (quadMat p) I k i : ℤ) : ZMod MΔ) := by
      rw [modMap_add hSpr hMΔ_cop (L.intCast_mem _) (hsum_mod Finset.univ).1, hmod_int, (hsum_mod Finset.univ).2]
      push_cast; rfl
    rw [heq, hmod_rhs] at hmod_lhs
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ MΔ).mp hmod_lhs
  · rintro ⟨y, hy⟩
    have hΔ_pos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hI_det
    have hMΔ_dvd : MΔ ∣ Δ.natAbs := nonSPart_dvd inS hΔ_pos.ne'
    let u : ℕ := Δ.natAbs / MΔ
    have hu_mul : MΔ * u = Δ.natAbs := Nat.mul_div_cancel' hMΔ_dvd
    have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd hΔ_pos hMΔ_dvd) hMΔ_pos
    have hu_inv : (u : ℚ)⁻¹ ∈ L := inv_nat_mem_adjoin rfl hu_pos (nonSPart_quot_inS hinS hSpr hΔ_pos.ne')
    let x : Fin p.1 → ℚ := fun i =>
      if i ∈ I then ((u₀ i + ∑ k : Fin p.1, if k ∈ I then 0 else y k * kerVec (quadMat p) I k i : ℤ) : ℚ) / (Δ : ℚ)
      else (y i : ℚ)
    refine ⟨x, fun i => ?_, ?_⟩
    · dsimp [x]; split_ifs with hi
      · obtain ⟨q_div, hq_div⟩ := hy i hi
        have hMΔ0 : (MΔ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hMΔ_pos.ne'
        have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
        have h1 : ((u₀ i + ∑ k : Fin p.1, if k ∈ I then 0 else y k * kerVec (quadMat p) I k i : ℤ) : ℚ) =
            (MΔ : ℚ) * (q_div : ℚ) := by exact_mod_cast hq_div
        have hprod : (Δ.natAbs : ℚ) = (MΔ : ℚ) * (u : ℚ) := by exact_mod_cast hu_mul.symm
        rcases Int.natAbs_eq Δ with h | h
        · have hΔeq : (Δ : ℚ) = (MΔ : ℚ) * (u : ℚ) := by
            rw [← hprod]; simpa using congrArg (Int.cast (R := ℚ)) h
          rw [h1, hΔeq, show (MΔ : ℚ) * (q_div : ℚ) / ((MΔ : ℚ) * (u : ℚ)) = (q_div : ℚ) * (u : ℚ)⁻¹ by field_simp [hMΔ0, hu0]]
          exact L.mul_mem (L.intCast_mem q_div) hu_inv
        · have hΔeq : (Δ : ℚ) = -((MΔ : ℚ) * (u : ℚ)) := by
            rw [← hprod]; simpa using congrArg (Int.cast (R := ℚ)) h
          rw [h1, hΔeq, show (MΔ : ℚ) * (q_div : ℚ) / -((MΔ : ℚ) * (u : ℚ)) = (-(q_div : ℚ)) * (u : ℚ)⁻¹ by field_simp [hMΔ0, hu0]]
          exact L.mul_mem (L.neg_mem (L.intCast_mem q_div)) hu_inv
      · exact L.intCast_mem (y i)
    · have hv_zero : ∀ j : Fin p.1, v_proj x j = 0 := fun j => by
        by_cases hj : j ∈ I
        · have hsum : ∑ k : Fin p.1, (if k ∈ I then (0 : ℚ) else x k * (kerVec (quadMat p) I k j : ℚ)) =
              ∑ k : Fin p.1, if k ∈ I then (0 : ℚ) else (y k : ℚ) * (kerVec (quadMat p) I k j : ℚ) :=
            Finset.sum_congr rfl fun k _ => by by_cases hk : k ∈ I <;> simp [hk, x]
          dsimp [v_proj]; rw [hsum]; dsimp [x]; rw [if_pos hj, mul_div_cancel₀ _ hΔQ]
          push_cast; ring
        · exact hv_out x j hj
      have h1 := hv_quad x
      have h0 : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v_proj x i * v_proj x j = 0 := by
        apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _; simp [hv_zero i]
      rw [h0] at h1
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hΔQ))

end ElementaryObstructions

end PrimeQuadraticDecision
