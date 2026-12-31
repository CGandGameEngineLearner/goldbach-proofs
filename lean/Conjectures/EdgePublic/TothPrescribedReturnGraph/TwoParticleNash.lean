import Mathlib
import Conjectures.EdgePublic.TothPuncturedLatticeNashExtension
import Conjectures.EdgePublic.TothPrescribedReturnGraph.LayeredNetwork
import Conjectures.EdgePublic.TothPrescribedReturnGraph.DiscreteHeat
import Conjectures.EdgePublic.TothPrescribedReturnGraph.NashDecay
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RWApproxCoupling
import Conjectures.EdgePublic.TothPrescribedReturnGraph.WalkMGF
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TorusBootstrap
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TwoParticleQuotient

/-!
# Two-Particle Relative-Displacement Nash Decay and Pointwise Bound

Continues `TwoParticleQuotient` with:
- Section 4: `L²` energy dissipation, fiberwise punctured-lattice Nash (`|B| ≤ 1`) via
  `TothPuncturedLatticeNashExtension`, discrete Nash `L²` decay, and midpoint Cauchy-Schwarz.
- Section 5: `two_particle_diff_prob_le` uniform pointwise upper bound `≤ C_2p * (M*β/N)^(-d/2)`
  independent of `diam(T), L, N`.
-/

namespace TothPRG

open scoped Matrix Classical

noncomputable section

/-! ## Section 4: `L²` Energy Dissipation, Fiberwise Nash, and Midpoint Pointwise Bound -/

/-- Squared `L²` norm on `QState d L`. -/
def normSqQ {d L : ℕ} [NeZero L] (u : QState d L → ℝ) : ℝ :=
  ∑ q : QState d L, (u q) ^ 2

/-- Single-matching Dirichlet energy on `QState d L`. -/
def dirQ {d L N : ℕ} [NeZero L] (hL : Even L) (β : ℝ) (m : Fin (2 * d))
    (u : QState d L → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ q : QState d L, ∑ q' : QState d L,
    QMat (N := N) hL β m q' q * (u q' - u q) ^ 2

lemma dirQ_nonneg {d L N : ℕ} [NeZero L] (hL : Even L) {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (m : Fin (2 * d)) (u : QState d L → ℝ) : 0 ≤ dirQ (N := N) hL β m u :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => mul_nonneg (QMat_nonneg hL hβ hN m _ _) (sq_nonneg _))))

lemma dirQ_eq_inner {d L N : ℕ} [NeZero L] (hL : Even L) (β : ℝ)
    (m : Fin (2 * d)) (u : QState d L → ℝ) :
    dirQ (N := N) hL β m u =
      ∑ q : QState d L, u q * (u q - (QMat (N := N) hL β m *ᵥ u) q) := by
  unfold dirQ
  have hexp : ∀ q q' : QState d L,
      QMat (N := N) hL β m q' q * (u q' - u q) ^ 2 =
      QMat (N := N) hL β m q' q * (u q') ^ 2 + QMat (N := N) hL β m q' q * (u q) ^ 2 -
      2 * (u q * (QMat (N := N) hL β m q' q * u q')) := fun _ _ => by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hS1 : ∑ q : QState d L, ∑ q' : QState d L, QMat (N := N) hL β m q' q * (u q') ^ 2 =
      ∑ q' : QState d L, (u q') ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q' _
    simp_rw [QMat_symm hL β m q' _]
    rw [← Finset.sum_mul, QMat_col_sum hL β m q', one_mul]
  have hS2 : ∑ q : QState d L, ∑ q' : QState d L, QMat (N := N) hL β m q' q * (u q) ^ 2 =
      ∑ q : QState d L, (u q) ^ 2 := by
    apply Finset.sum_congr rfl; intro q _
    rw [← Finset.sum_mul, QMat_col_sum hL β m q, one_mul]
  have hS3 : ∑ q : QState d L, u q * ∑ q' : QState d L, QMat (N := N) hL β m q' q * u q' =
      ∑ q : QState d L, u q * (QMat (N := N) hL β m *ᵥ u) q := by
    apply Finset.sum_congr rfl; intro q _
    congr 1; simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl; intro q' _; rw [QMat_symm]
  rw [hS1, hS2, hS3]
  have hRHS : ∑ q : QState d L, u q * (u q - (QMat (N := N) hL β m *ᵥ u) q) =
      (∑ q : QState d L, (u q) ^ 2) - ∑ q : QState d L, u q * (QMat (N := N) hL β m *ᵥ u) q := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro q _; ring
  rw [hRHS]; ring

lemma QMat_step_sq_le {d L N : ℕ} [NeZero L] (hL : Even L) {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (m : Fin (2 * d)) (u : QState d L → ℝ) :
    normSqQ (QMat (N := N) hL β m *ᵥ u - u) ≤ 4 * pEdge β N * dirQ (N := N) hL β m u := by
  unfold normSqQ dirQ
  have hpt : ∀ q : QState d L,
      ((QMat (N := N) hL β m *ᵥ u - u) q) ^ 2 ≤
        2 * pEdge β N * ∑ q' : QState d L, QMat (N := N) hL β m q' q * (u q' - u q) ^ 2 := by
    intro q
    have hdiff : (QMat (N := N) hL β m *ᵥ u - u) q =
        ∑ q' ∈ Finset.univ.erase q, QMat (N := N) hL β m q' q * (u q' - u q) := by
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
      have hrow : ∑ q' : QState d L, QMat (N := N) hL β m q q' * u q' - u q =
          ∑ q' : QState d L, QMat (N := N) hL β m q' q * (u q' - u q) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, QMat_col_sum hL β m q, one_mul]
        congr 1; apply Finset.sum_congr rfl; intro q' _; rw [QMat_symm]
      rw [hrow, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q)]; simp
    rw [hdiff]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase q)
      (fun q' => Real.sqrt (QMat (N := N) hL β m q' q))
      (fun q' => Real.sqrt (QMat (N := N) hL β m q' q) * (u q' - u q))
    have hL_eq : ∑ q' ∈ Finset.univ.erase q,
        Real.sqrt (QMat (N := N) hL β m q' q) * (Real.sqrt (QMat (N := N) hL β m q' q) * (u q' - u q)) =
        ∑ q' ∈ Finset.univ.erase q, QMat (N := N) hL β m q' q * (u q' - u q) := by
      apply Finset.sum_congr rfl; intro q' _
      rw [← mul_assoc, Real.mul_self_sqrt (QMat_nonneg hL hβ hN m q' q)]
    have hR1 : ∑ q' ∈ Finset.univ.erase q, (Real.sqrt (QMat (N := N) hL β m q' q)) ^ 2 =
        1 - QMat (N := N) hL β m q q := by
      have hsq : ∀ q' ∈ Finset.univ.erase q, (Real.sqrt (QMat (N := N) hL β m q' q)) ^ 2 =
          QMat (N := N) hL β m q' q := fun q' _ => Real.sq_sqrt (QMat_nonneg hL hβ hN m q' q)
      rw [Finset.sum_congr rfl hsq]
      have htot := QMat_col_sum (N := N) hL β m q
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q)] at htot
      linarith
    have hR2 : ∑ q' ∈ Finset.univ.erase q, (Real.sqrt (QMat (N := N) hL β m q' q) * (u q' - u q)) ^ 2 =
        ∑ q' : QState d L, QMat (N := N) hL β m q' q * (u q' - u q) ^ 2 := by
      have hsq : ∀ q' ∈ Finset.univ.erase q, (Real.sqrt (QMat (N := N) hL β m q' q) * (u q' - u q)) ^ 2 =
          QMat (N := N) hL β m q' q * (u q' - u q) ^ 2 := fun q' _ => by
        rw [mul_pow, Real.sq_sqrt (QMat_nonneg hL hβ hN m q' q)]
      rw [Finset.sum_congr rfl hsq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q)]; simp
    rw [hL_eq, hR1, hR2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (QMat_one_sub_diag_le hL hβ hN m q)
      (Finset.sum_nonneg (fun _ _ => mul_nonneg (QMat_nonneg hL hβ hN m _ _) (sq_nonneg _))))
  calc ∑ q : QState d L, ((QMat (N := N) hL β m *ᵥ u - u) q) ^ 2
      ≤ ∑ q : QState d L, 2 * pEdge β N * ∑ q' : QState d L, QMat (N := N) hL β m q' q * (u q' - u q) ^ 2 :=
        Finset.sum_le_sum (fun q _ => hpt q)
    _ = 4 * pEdge β N * ((1 / 2 : ℝ) * ∑ q : QState d L, ∑ q' : QState d L, QMat (N := N) hL β m q' q * (u q' - u q) ^ 2) := by
        rw [← Finset.mul_sum]; ring

lemma QBoxMat_energy_drop_and_step {d L N : ℕ} [NeZero L] (hL : Even L)
    {β : ℝ} (hβ : 0 < β) (hN : 0 < N) (h4β : 4 * β ≤ (N : ℝ))
    (m : Fin (2 * d)) (U : Finset (QState d L)) (u : QState d L → ℝ)
    (hsupp : ∀ q, q ∉ U → u q = 0) :
    dirQ (N := N) hL β m u ≤ normSqQ u - normSqQ (QBoxMat (N := N) hL β m U *ᵥ u) ∧
    normSqQ (QBoxMat (N := N) hL β m U *ᵥ u - u) ≤ 4 * pEdge β N * dirQ (N := N) hL β m u := by
  have hbox_eq : ∀ q : QState d L, (QBoxMat (N := N) hL β m U *ᵥ u) q =
      if q ∈ U then (QMat (N := N) hL β m *ᵥ u) q else 0 := by
    intro q; simp only [Matrix.mulVec, dotProduct, QBoxMat]
    by_cases hq : q ∈ U
    · simp only [hq, true_and, ite_true]
      apply Finset.sum_congr rfl; intro r _
      by_cases hr : r ∈ U
      · simp [hr]
      · simp [hr, hsupp r hr]
    · simp [hq]
  have hnorm_le : normSqQ (QBoxMat (N := N) hL β m U *ᵥ u) ≤ normSqQ (QMat (N := N) hL β m *ᵥ u) := by
    unfold normSqQ; apply Finset.sum_le_sum; intro q _
    rw [hbox_eq q]; split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  have hstep_le : normSqQ (QBoxMat (N := N) hL β m U *ᵥ u - u) ≤ normSqQ (QMat (N := N) hL β m *ᵥ u - u) := by
    unfold normSqQ; apply Finset.sum_le_sum; intro q _
    simp only [Pi.sub_apply, hbox_eq q]; by_cases hq : q ∈ U
    · simp [hq]
    · simp [hq, hsupp q hq]; exact sq_nonneg _
  have hid : normSqQ u - normSqQ (QMat (N := N) hL β m *ᵥ u) =
      2 * dirQ (N := N) hL β m u - normSqQ (QMat (N := N) hL β m *ᵥ u - u) := by
    rw [dirQ_eq_inner]; unfold normSqQ
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q _; simp only [Pi.sub_apply]; ring
  have hstep := QMat_step_sq_le (N := N) hL hβ hN m u
  have hp4 : 4 * pEdge β N ≤ 1 := by
    have h1 : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
    have h2 : 4 * (β / (N : ℝ)) ≤ 1 := by rw [← mul_div_assoc]; exact (div_le_one (Nat.cast_pos.mpr hN)).mpr h4β
    linarith
  have hdir_nn := dirQ_nonneg (N := N) hL hβ hN m u
  exact ⟨by nlinarith, hstep_le.trans hstep⟩

lemma dirQ_le_four_p_normSqQ {d L N : ℕ} [NeZero L] (hL : Even L) {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (m : Fin (2 * d)) (w : QState d L → ℝ) :
    dirQ (N := N) hL β m w ≤ 4 * pEdge β N * normSqQ w := by
  unfold dirQ normSqQ
  have hpt : ∀ q q' : QState d L,
      QMat (N := N) hL β m q' q * (w q' - w q) ^ 2 ≤
        if q' = q then 0 else 2 * QMat (N := N) hL β m q' q * ((w q') ^ 2 + (w q) ^ 2) := by
    intro q q'; split_ifs with heq
    · subst heq; simp
    · have hsq : (w q' - w q) ^ 2 ≤ 2 * ((w q') ^ 2 + (w q) ^ 2) := by nlinarith [sq_nonneg (w q' + w q)]
      have hnn := QMat_nonneg (N := N) hL hβ hN m q' q
      nlinarith
  have hsum_off : ∀ q : QState d L,
      ∑ q' : QState d L, (if q' = q then 0 else QMat (N := N) hL β m q' q) = 1 - QMat (N := N) hL β m q q := by
    intro q
    have htot := QMat_col_sum (N := N) hL β m q
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q)] at htot ⊢
    simp only [ite_true, zero_add]
    have hcongr : ∑ q' ∈ Finset.univ.erase q, (if q' = q then 0 else QMat (N := N) hL β m q' q) =
        ∑ q' ∈ Finset.univ.erase q, QMat (N := N) hL β m q' q :=
      Finset.sum_congr rfl (fun q' hq' => by simp [(Finset.mem_erase.mp hq').1])
    rw [hcongr]; linarith
  have hsum1 : ∑ q : QState d L, ∑ q' : QState d L,
      (if q' = q then 0 else 2 * QMat (N := N) hL β m q' q * (w q') ^ 2) ≤
      4 * pEdge β N * ∑ q' : QState d L, (w q') ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum; intro q' _
    have hrew : ∑ q : QState d L, (if q' = q then 0 else 2 * QMat (N := N) hL β m q' q * (w q') ^ 2) =
        2 * (w q') ^ 2 * ∑ q : QState d L, (if q = q' then 0 else QMat (N := N) hL β m q q') := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _
      by_cases h : q = q'
      · subst h; simp
      · simp [h, Ne.symm h, QMat_symm]; ring
    rw [hrew, hsum_off q']
    have hle := QMat_one_sub_diag_le (N := N) hL hβ hN m q'
    nlinarith [sq_nonneg (w q')]
  have hsum2 : ∑ q : QState d L, ∑ q' : QState d L,
      (if q' = q then 0 else 2 * QMat (N := N) hL β m q' q * (w q) ^ 2) ≤
      4 * pEdge β N * ∑ q : QState d L, (w q) ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro q _
    have hrew : ∑ q' : QState d L, (if q' = q then 0 else 2 * QMat (N := N) hL β m q' q * (w q) ^ 2) =
        2 * (w q) ^ 2 * ∑ q' : QState d L, (if q' = q then 0 else QMat (N := N) hL β m q' q) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q' _; split_ifs <;> ring
    rw [hrew, hsum_off q]
    have hle := QMat_one_sub_diag_le (N := N) hL hβ hN m q
    nlinarith [sq_nonneg (w q)]
  have hsplit : ∑ q : QState d L, ∑ q' : QState d L, QMat (N := N) hL β m q' q * (w q' - w q) ^ 2 ≤
      (∑ q : QState d L, ∑ q' : QState d L, (if q' = q then 0 else 2 * QMat (N := N) hL β m q' q * (w q') ^ 2)) +
      (∑ q : QState d L, ∑ q' : QState d L, (if q' = q then 0 else 2 * QMat (N := N) hL β m q' q * (w q) ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro q _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro q' _
    refine (hpt q q').trans_eq ?_; split_ifs <;> ring
  linarith

/-- One-round box-killed quotient matrix in arbitrary matching ordering `ord : Fin (2 * d) ≃ Fin (2 * d)`. -/
def QRoundBox {d L N : ℕ} [NeZero L] (hL : Even L) (β : ℝ)
    (ord : Fin (2 * d) ≃ Fin (2 * d)) (U : Finset (QState d L)) :
    (k : ℕ) → k ≤ 2 * d → Matrix (QState d L) (QState d L) ℝ
  | 0, _ => 1
  | k + 1, hk => QBoxMat (N := N) hL β (ord ⟨k, by omega⟩) U * QRoundBox (N := N) hL β ord U k (by omega)

/-- One-round energy dissipation on `QState d L` (works for both forward and backward round order!). -/
lemma one_round_dissipation_QBox {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (ord : Fin (2 * d) ≃ Fin (2 * d)) (U : Finset (QState d L)) (u : QState d L → ℝ)
    (hsupp : ∀ q, q ∉ U → u q = 0) :
    (1 / 4 : ℝ) * (∑ m : Fin (2 * d), dirQ (N := N) hL β m u) ≤
      normSqQ u - normSqQ (QRoundBox (N := N) hL β ord U (2 * d) le_rfl *ᵥ u) := by
  have h4β : 4 * β ≤ (N : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  let f : Fin (2 * d + 1) → QState d L → ℝ := fun k =>
    QRoundBox (N := N) hL β ord U k.val (Nat.le_of_lt_succ k.isLt) *ᵥ u
  have hf_supp : ∀ k : Fin (2 * d + 1), ∀ q, q ∉ U → f k q = 0 := by
    intro k
    induction k using Fin.induction with
    | zero => simpa [f, QRoundBox] using hsupp
    | succ k ih =>
      intro q hq
      have hsucc : f k.succ = QBoxMat (N := N) hL β (ord k) U *ᵥ f k.castSucc := by
        change (QBoxMat (N := N) hL β (ord k) U * QRoundBox (N := N) hL β ord U k.val _) *ᵥ u = _
        rw [← Matrix.mulVec_mulVec]; rfl
      rw [hsucc]; simp [Matrix.mulVec, dotProduct, QBoxMat, hq]
  have hf_succ : ∀ k : Fin (2 * d), f k.succ = QBoxMat (N := N) hL β (ord k) U *ᵥ f k.castSucc := by
    intro k
    change (QBoxMat (N := N) hL β (ord k) U * QRoundBox (N := N) hL β ord U k.val _) *ᵥ u = _
    rw [← Matrix.mulVec_mulVec]; rfl
  have hdrop : ∀ k : Fin (2 * d),
      dirQ (N := N) hL β (ord k) (f k.castSucc) ≤ normSqQ (f k.castSucc) - normSqQ (f k.succ) ∧
      normSqQ (f k.succ - f k.castSucc) ≤ 4 * pEdge β N * dirQ (N := N) hL β (ord k) (f k.castSucc) := by
    intro k; rw [hf_succ k]
    exact QBoxMat_energy_drop_and_step hL hβ hN h4β (ord k) U (f k.castSucc) (hf_supp k.castSucc)
  have htele : ∑ k : Fin (2 * d), (normSqQ (f k.castSucc) - normSqQ (f k.succ)) =
      normSqQ u - normSqQ (QRoundBox (N := N) hL β ord U (2 * d) le_rfl *ᵥ u) := by
    have ht := sum_sub_tele (fun i : Fin (2 * d + 1) => normSqQ (f i))
    have h0 : f 0 = u := by simp [f, QRoundBox]
    have hlast : f ⟨2 * d, by omega⟩ = QRoundBox (N := N) hL β ord U (2 * d) le_rfl *ᵥ u := rfl
    rw [h0, hlast] at ht
    exact ht
  set E_step := ∑ k : Fin (2 * d), dirQ (N := N) hL β (ord k) (f k.castSucc)
  have hE_le_drop : E_step ≤ normSqQ u - normSqQ (QRoundBox (N := N) hL β ord U (2 * d) le_rfl *ᵥ u) := by
    rw [← htele]; exact Finset.sum_le_sum (fun k _ => (hdrop k).1)
  have hdir_tri : ∀ (m : Fin (2 * d)) (a b : QState d L → ℝ),
      dirQ (N := N) hL β m a ≤ 2 * dirQ (N := N) hL β m b + 2 * dirQ (N := N) hL β m (a - b) := by
    intro m a b; unfold dirQ
    have hpt : ∀ q q' : QState d L,
        QMat (N := N) hL β m q' q * (a q' - a q) ^ 2 ≤
          2 * (QMat (N := N) hL β m q' q * (b q' - b q) ^ 2) +
          2 * (QMat (N := N) hL β m q' q * ((a - b) q' - (a - b) q) ^ 2) := by
      intro q q'
      have hsq : (a q' - a q) ^ 2 ≤ 2 * (b q' - b q) ^ 2 + 2 * ((a q' - b q') - (a q - b q)) ^ 2 := by
        nlinarith [sq_nonneg ((b q' - b q) - ((a q' - b q') - (a q - b q)))]
      have hnn := QMat_nonneg (N := N) hL hβ hN m q' q
      simp only [Pi.sub_apply]; nlinarith
    have hsum : ∑ q : QState d L, ∑ q' : QState d L, QMat (N := N) hL β m q' q * (a q' - a q) ^ 2 ≤
        2 * (∑ q : QState d L, ∑ q' : QState d L, QMat (N := N) hL β m q' q * (b q' - b q) ^ 2) +
        2 * (∑ q : QState d L, ∑ q' : QState d L, QMat (N := N) hL β m q' q * ((a - b) q' - (a - b) q) ^ 2) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun q _ => Finset.sum_le_sum (fun q' _ => hpt q q'))
    linarith
  have hdiff_norm : ∀ k : Fin (2 * d),
      normSqQ (u - f k.castSucc) ≤ (2 * (d : ℝ)) * (4 * pEdge β N * E_step) := by
    intro k
    have htele_pt : ∀ q : QState d L, (u - f k.castSucc) q =
        -∑ j : Fin (2 * d), if j.val < k.val then (f j.succ - f j.castSucc) q else 0 := by
      intro q
      have hind : ∀ (r : ℕ) (hr : r ≤ 2 * d),
          f ⟨r, by omega⟩ q - u q = ∑ j : Fin (2 * d), if j.val < r then (f j.succ - f j.castSucc) q else 0 := by
        intro r hr; induction r with
        | zero => simp [f, QRoundBox]
        | succ r ihr =>
          rw [show ∑ j : Fin (2 * d), (if j.val < r + 1 then (f j.succ - f j.castSucc) q else 0) =
              (∑ j : Fin (2 * d), if j.val < r then (f j.succ - f j.castSucc) q else 0) +
              (f ⟨r + 1, by omega⟩ q - f ⟨r, by omega⟩ q) by
            have hsingle : (f ⟨r + 1, by omega⟩ q - f ⟨r, by omega⟩ q) =
                ∑ j : Fin (2 * d), if j.val = r then (f j.succ - f j.castSucc) q else 0 := by
              rw [Finset.sum_eq_single ⟨r, by omega⟩]
              · simp
              · intro j _ hne; simp [show j.val ≠ r from fun h => hne (Fin.ext h)]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsingle, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _
            by_cases h1 : j.val < r
            · simp [h1, show j.val < r + 1 by omega, show j.val ≠ r by omega]
            · by_cases h2 : j.val = r
              · simp [h2]
              · simp [h1, h2, show ¬ j.val < r + 1 by omega]]
          rw [← ihr (by omega)]; ring
      have hfin := hind k.val (Nat.le_of_lt k.isLt)
      have hfeq : f ⟨k.val, by omega⟩ q = f k.castSucc q := rfl
      rw [hfeq] at hfin
      simp only [Pi.sub_apply] at hfin ⊢; linarith only [hfin]
    unfold normSqQ
    have hpt_sq : ∀ q : QState d L, ((u - f k.castSucc) q) ^ 2 ≤
        (2 * (d : ℝ)) * ∑ j : Fin (2 * d), ((f j.succ - f j.castSucc) q) ^ 2 := by
      intro q
      rw [htele_pt q, neg_sq]
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (2 * d))))
        (f := fun j : Fin (2 * d) => if j.val < k.val then (f j.succ - f j.castSucc) q else 0)
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hcs
      refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => ?_)) (by positivity))
      split_ifs
      · exact le_rfl
      · rw [zero_pow two_ne_zero]; exact sq_nonneg _
    calc ∑ q : QState d L, ((u - f k.castSucc) q) ^ 2
        ≤ ∑ q : QState d L, (2 * (d : ℝ)) * ∑ j : Fin (2 * d), ((f j.succ - f j.castSucc) q) ^ 2 :=
          Finset.sum_le_sum (fun q _ => hpt_sq q)
      _ = (2 * (d : ℝ)) * ∑ j : Fin (2 * d), normSqQ (f j.succ - f j.castSucc) := by
          rw [← Finset.mul_sum, Finset.sum_comm]; rfl
      _ ≤ (2 * (d : ℝ)) * ∑ j : Fin (2 * d), (4 * pEdge β N * dirQ (N := N) hL β (ord j) (f j.castSucc)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => (hdrop j).2)) (by positivity)
      _ = (2 * (d : ℝ)) * (4 * pEdge β N * E_step) := by rw [← Finset.mul_sum]
  have h8dp : 8 * (d : ℝ) * pEdge β N ≤ 1 := by
    have h1 : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
    have h2 : 8 * (d : ℝ) * (β / (N : ℝ)) ≤ 1 := by
      rw [← mul_div_assoc]; exact (div_le_one (Nat.cast_pos.mpr hN)).mpr hN_big
    nlinarith
  have hsum_ord : ∑ m : Fin (2 * d), dirQ (N := N) hL β m u =
      ∑ k : Fin (2 * d), dirQ (N := N) hL β (ord k) u := (Equiv.sum_comp ord _).symm
  rw [hsum_ord]
  have hsum_le : ∑ k : Fin (2 * d), dirQ (N := N) hL β (ord k) u ≤ 4 * E_step := by
    calc ∑ k : Fin (2 * d), dirQ (N := N) hL β (ord k) u
        ≤ ∑ k : Fin (2 * d), (2 * dirQ (N := N) hL β (ord k) (f k.castSucc) +
            2 * dirQ (N := N) hL β (ord k) (u - f k.castSucc)) :=
          Finset.sum_le_sum (fun k _ => hdir_tri (ord k) u (f k.castSucc))
      _ ≤ ∑ k : Fin (2 * d), (2 * dirQ (N := N) hL β (ord k) (f k.castSucc) +
            2 * (4 * pEdge β N * ((2 * (d : ℝ)) * (4 * pEdge β N * E_step)))) := by
          apply Finset.sum_le_sum; intro k _
          have hstep_k : dirQ (N := N) hL β (ord k) (u - f k.castSucc) ≤
              4 * pEdge β N * ((2 * (d : ℝ)) * (4 * pEdge β N * E_step)) :=
            le_trans (dirQ_le_four_p_normSqQ (N := N) hL hβ hN (ord k) (u - f k.castSucc))
              (mul_le_mul_of_nonneg_left (hdiff_norm k)
                (show (0 : ℝ) ≤ 4 * pEdge β N by have := (pEdge_pos hβ hN).le; positivity))
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hstep_k (by norm_num))
      _ = 2 * E_step + 2 * (8 * (d : ℝ) * pEdge β N) ^ 2 * E_step := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; dsimp only [E_step]; push_cast; ring
      _ ≤ 2 * E_step + 2 * 1 * E_step := by
          have hE_nn : 0 ≤ E_step := Finset.sum_nonneg (fun k _ => dirQ_nonneg hL hβ hN _ _)
          have hsq1 : (8 * (d : ℝ) * pEdge β N) ^ 2 ≤ 1 := by
            have hnn : 0 ≤ 8 * (d : ℝ) * pEdge β N := by have := (pEdge_pos hβ hN).le; positivity
            nlinarith
          nlinarith
      _ = 4 * E_step := by ring
  linarith

/-- Reindexing a sum over `Tor d L` vanishing at `0` to `{Δ : Tor d L // Δ ≠ 0}`. -/
private lemma sum_tor_eq_sum_ne_zero {d L : ℕ} [NeZero L] (f : Tor d L → ℝ) (hf0 : f 0 = 0) :
    ∑ Δ : Tor d L, f Δ = ∑ Δ : {Δ : Tor d L // Δ ≠ 0}, f Δ.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.erase (0 : Tor d L)))
    (fun x _ hx => by
      have : x = 0 := by by_contra h; exact hx (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
      subst this; exact hf0)]
  refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun y _ => ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ => rfl)

/-- Lower bound on total matching Dirichlet energy by `(1/2) * p * (1 - p)` times the sum of
fiberwise punctured-torus Dirichlet energies `dirAll {0}`. -/
lemma sum_dirQ_ge_fiber_dirAll {d L N : ℕ} [NeZero L] (hL : Even L) {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (u : QState d L → ℝ) :
    let fib : (Fin d → Bool) → Tor d L → ℝ := fun p Δ => if h : Δ ≠ 0 then u (p, ⟨Δ, h⟩) else 0
    (1 / 2 : ℝ) * (pEdge β N * (1 - pEdge β N)) * (∑ p : Fin d → Bool, dirAll {(0 : Tor d L)} (fib p)) ≤
      ∑ m : Fin (2 * d), dirQ (N := N) hL β m u := by
  intro fib
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
  have hp1 : 0 ≤ 1 - pEdge β N := sub_nonneg.mpr pEdge_lt_one.le
  let mOf : (Fin d → Bool) → Tor d L → Fin d → Fin (2 * d) := fun p Δ i =>
    ⟨2 * i.val + ((repX (L := L) p - stepT Δ i) i).val % 2, by omega⟩
  have hmOf_dir : ∀ p Δ i, mdir (mOf p Δ i) = i := fun p Δ i => by
    apply Fin.ext; dsimp only [mdir, mOf]; omega
  have hmOf_inj : ∀ p Δ, Function.Injective (mOf p Δ) := fun p Δ a b h => by
    have := congrArg mdir h; rwa [hmOf_dir, hmOf_dir] at this
  -- Rewrite LHS as a sum over `q : QState d L` and `i : Fin d`:
  have hLHS_eq : (∑ p : Fin d → Bool, dirAll {(0 : Tor d L)} (fib p)) =
      ∑ q : QState d L, ∑ i : Fin d,
        if h' : stepT q.2.1 i ≠ 0 then (u (q.1, ⟨stepT q.2.1 i, h'⟩) - u q) ^ 2 else 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro p _
    unfold dirAll
    rw [sum_tor_eq_sum_ne_zero _ (by simp)]
    apply Finset.sum_congr rfl; intro Δ _
    apply Finset.sum_congr rfl; intro i _
    have hΔ : Δ.1 ≠ 0 := Δ.2
    by_cases h' : stepT Δ.1 i ≠ 0
    · simp only [Finset.mem_singleton, hΔ, h', not_false_eq_true, and_self, ite_true]
      rw [dite_eq_left_of_eq_true (eq_true h')]
      dsimp only [fib]
      rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true hΔ)]
    · simp only [Finset.mem_singleton, h', and_false, ite_false, dite_false]
  -- Bound each `q` term against `∑ m, ∑ q', QMat m q' q * (u q' - u q)^2`:
  have hq_le : ∀ q : QState d L,
      pEdge β N * (1 - pEdge β N) *
        (∑ i : Fin d, if h' : stepT q.2.1 i ≠ 0 then (u (q.1, ⟨stepT q.2.1 i, h'⟩) - u q) ^ 2 else 0) ≤
      ∑ m : Fin (2 * d), ∑ q' : QState d L, QMat (N := N) hL β m q' q * (u q' - u q) ^ 2 := by
    intro q
    rw [Finset.mul_sum]
    have hstep : ∀ i : Fin d,
        pEdge β N * (1 - pEdge β N) *
          (if h' : stepT q.2.1 i ≠ 0 then (u (q.1, ⟨stepT q.2.1 i, h'⟩) - u q) ^ 2 else 0) ≤
        ∑ q' : QState d L, QMat (N := N) hL β (mOf q.1 q.2.1 i) q' q * (u q' - u q) ^ 2 := by
      intro i
      by_cases h' : stepT q.2.1 i ≠ 0
      · rw [dite_eq_left_of_eq_true (eq_true h')]
        let q' : QState d L := (q.1, ⟨stepT q.2.1 i, h'⟩)
        have hge := QMat_fiber_edge_ge (N := N) hL hβ hN q.1 i q.2.2 h'
        calc pEdge β N * (1 - pEdge β N) * (u q' - u q) ^ 2
            ≤ QMat (N := N) hL β (mOf q.1 q.2.1 i) q' q * (u q' - u q) ^ 2 :=
              mul_le_mul_of_nonneg_right hge (sq_nonneg _)
          _ ≤ ∑ r : QState d L, QMat (N := N) hL β (mOf q.1 q.2.1 i) r q * (u r - u q) ^ 2 :=
              Finset.single_le_sum (f := fun r => QMat (N := N) hL β (mOf q.1 q.2.1 i) r q * (u r - u q) ^ 2)
                (fun r _ => mul_nonneg (QMat_nonneg hL hβ hN _ r q) (sq_nonneg _)) (Finset.mem_univ q')
      · simp only [h', dite_false, mul_zero]
        exact Finset.sum_nonneg (fun r _ => mul_nonneg (QMat_nonneg hL hβ hN _ r q) (sq_nonneg _))
    calc ∑ i : Fin d, pEdge β N * (1 - pEdge β N) *
            (if h' : stepT q.2.1 i ≠ 0 then (u (q.1, ⟨stepT q.2.1 i, h'⟩) - u q) ^ 2 else 0)
        ≤ ∑ i : Fin d, ∑ q' : QState d L, QMat (N := N) hL β (mOf q.1 q.2.1 i) q' q * (u q' - u q) ^ 2 :=
          Finset.sum_le_sum (fun i _ => hstep i)
      _ = ∑ m ∈ Finset.univ.image (mOf q.1 q.2.1),
            ∑ q' : QState d L, QMat (N := N) hL β m q' q * (u q' - u q) ^ 2 :=
          (Finset.sum_image (f := fun m => ∑ q' : QState d L, QMat (N := N) hL β m q' q * (u q' - u q) ^ 2)
            (fun a _ b _ h => hmOf_inj q.1 q.2.1 h)).symm
      _ ≤ ∑ m : Fin (2 * d), ∑ q' : QState d L, QMat (N := N) hL β m q' q * (u q' - u q) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun m _ _ => Finset.sum_nonneg (fun r _ => mul_nonneg (QMat_nonneg hL hβ hN m r q) (sq_nonneg _)))
  -- Sum over `q : QState d L` and multiply by `1/2`:
  rw [hLHS_eq, mul_assoc, Finset.mul_sum]
  have hRHS_eq : ∑ m : Fin (2 * d), dirQ (N := N) hL β m u =
      (1 / 2 : ℝ) * ∑ q : QState d L, ∑ m : Fin (2 * d), ∑ q' : QState d L,
        QMat (N := N) hL β m q' q * (u q' - u q) ^ 2 := by
    unfold dirQ; rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hRHS_eq]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun q _ => hq_le q)) (by norm_num)

/-- Power-sum Jensen inequality: `(∑_{i ∈ S} a i) ^ r ≤ |S| ^ (r - 1) * ∑_{i ∈ S} (a i) ^ r`
for `r ≥ 1` and `a i ≥ 0`. -/
private lemma rpow_sum_le_card_rpow_mul_sum_rpow {ι : Type*} (S : Finset ι) (hSne : S.Nonempty)
    (a : ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i) {r : ℝ} (hr : 1 ≤ r) :
    (∑ i ∈ S, a i) ^ r ≤ (S.card : ℝ) ^ (r - 1) * ∑ i ∈ S, (a i) ^ r := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
  have hconv := convexOn_rpow hr
  have hmap := hconv.map_sum_le (t := S) (w := fun _ => (S.card : ℝ)⁻¹) (p := a)
    (fun _ _ => inv_nonneg.mpr hcard_pos.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
    (fun i hi => ha i hi)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hmap
  have hsum_nn : 0 ≤ ∑ i ∈ S, a i := Finset.sum_nonneg ha
  rw [Real.mul_rpow (inv_nonneg.mpr hcard_pos.le) hsum_nn] at hmap
  have hmul := mul_le_mul_of_nonneg_left hmap (Real.rpow_pos_of_pos hcard_pos r).le
  have hcancel : (S.card : ℝ) ^ r * ((S.card : ℝ)⁻¹) ^ r = 1 := by
    rw [← Real.mul_rpow hcard_pos.le (inv_nonneg.mpr hcard_pos.le),
      mul_inv_cancel₀ hcard_pos.ne', Real.one_rpow]
  have hrhs : (S.card : ℝ) ^ r * (S.card : ℝ)⁻¹ = (S.card : ℝ) ^ (r - 1) := by
    rw [Real.rpow_sub hcard_pos, Real.rpow_one, div_eq_mul_inv]
  rw [← mul_assoc, hcancel, one_mul, ← mul_assoc, hrhs] at hmul
  exact hmul

/-- Helper: discrete Nash `L²` decay over `R` rounds on `QState d L`. -/
private lemma discrete_nash_Q_l2_decay {d : ℕ} (hd3 : 3 ≤ d) {C_eff : ℝ} (hCe : 0 < C_eff)
    {β : ℝ} (hβ : 0 < β) {N R : ℕ} (hN : 0 < N) (hR : 0 < R)
    (h : Fin (R + 1) → ℝ) (hnn : ∀ r : Fin (R + 1), 0 ≤ h r)
    (hdec : ∀ r : Fin R, h r.succ ≤ h r.castSucc)
    (hstep : ∀ r : Fin R,
      (β / (C_eff * (N : ℝ))) * (h r.castSucc) ^ (1 + 2 / (d : ℝ)) ≤ h r.castSucc - h r.succ) :
    h ⟨R, by omega⟩ ≤
      (((d : ℝ) * C_eff / 2) ^ ((d : ℝ) / 2)) * (((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  set p : ℝ := 2 / (d : ℝ)
  have hp : 0 < p := by unfold p; positivity
  by_cases hEnd : 0 < h ⟨R, by omega⟩
  · have hall_pos : ∀ r : Fin (R + 1), 0 < h r := by
      intro r
      have hmono : ∀ (m : ℕ) (hm : r.val + m ≤ R), h ⟨r.val + m, by omega⟩ ≤ h r := by
        intro m; induction m with
        | zero => intro _; exact le_of_eq (congrArg h (Fin.ext (by simp)))
        | succ m ih =>
          intro hm
          have h1 := hdec ⟨r.val + m, by omega⟩
          have h2 : (⟨r.val + m, by omega⟩ : Fin R).succ = ⟨r.val + (m + 1), by omega⟩ := Fin.ext (by simp; omega)
          have h3 : (⟨r.val + m, by omega⟩ : Fin R).castSucc = ⟨r.val + m, by omega⟩ := Fin.ext (by simp)
          rw [h2, h3] at h1
          exact h1.trans (ih (by omega))
      have hr_le : r.val ≤ R := Nat.le_of_lt_succ r.isLt
      have hres := hmono (R - r.val) (by omega)
      have heq : (⟨r.val + (R - r.val), by omega⟩ : Fin (R + 1)) = ⟨R, by omega⟩ := Fin.ext (by simp; omega)
      rw [heq] at hres
      exact lt_of_lt_of_le hEnd hres
    have htele : h ⟨R, by omega⟩ ^ (-p) - h 0 ^ (-p) =
        ∑ r : Fin R, (h r.succ ^ (-p) - h r.castSucc ^ (-p)) := by
      have ht := sum_sub_tele (fun i : Fin (R + 1) => -(h i ^ (-p)))
      simp only [neg_sub_neg] at ht
      exact ht.symm
    have hsum_ge : (R : ℝ) * (p * (β / (C_eff * (N : ℝ)))) ≤
        ∑ r : Fin R, (h r.succ ^ (-p) - h r.castSucc ^ (-p)) := by
      calc (R : ℝ) * (p * (β / (C_eff * (N : ℝ))))
          = ∑ _r : Fin R, (p * (β / (C_eff * (N : ℝ)))) := by simp
        _ ≤ ∑ r : Fin R, (h r.succ ^ (-p) - h r.castSucc ^ (-p)) :=
            Finset.sum_le_sum (fun r _ => rpow_neg_step_lower (hall_pos r.succ) (hdec r) hp (hstep r))
    have h0_nn : 0 ≤ h 0 ^ (-p) := Real.rpow_nonneg (hnn 0) _
    have hgain : ((R : ℝ) * β / (N : ℝ)) / ((d : ℝ) * C_eff / 2) ≤ h ⟨R, by omega⟩ ^ (-p) := by
      have hsimp : (R : ℝ) * (p * (β / (C_eff * (N : ℝ)))) = ((R : ℝ) * β / (N : ℝ)) / ((d : ℝ) * C_eff / 2) := by
        unfold p; field_simp
      linarith
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hgain (show -(d : ℝ) / 2 ≤ 0 by linarith)
    rw [← Real.rpow_mul (hnn _), show (-p) * (-(d : ℝ) / 2) = 1 by unfold p; field_simp,
      Real.rpow_one] at hpow
    have hdiv_pow : (((R : ℝ) * β / (N : ℝ)) / ((d : ℝ) * C_eff / 2)) ^ (-(d : ℝ) / 2) =
        ((d : ℝ) * C_eff / 2) ^ ((d : ℝ) / 2) * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
      rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
        ← Real.rpow_neg (by positivity), show -(-(d : ℝ) / 2) = (d : ℝ) / 2 by ring]
      ring
    linarith
  · exact (le_of_not_gt hEnd).trans (by positivity)

/-- Pointwise Nash upper bound for the box-killed two-particle quotient chain `QSegBox`
over `M ≥ 2` full rounds (both forward and backward round order!). -/
theorem QSegBox_pointwise_nash {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (A₀ C_Q : ℝ), 1 ≤ A₀ ∧ 0 < C_Q ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
        {β : ℝ} (hβ : 0 < β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
        (x₀ : Fin d → ℤ) {A : ℝ} (hA : A₀ ≤ A) (R_lift : ℕ)
        (hRA : A + 4 ≤ (R_lift : ℝ)) (hRL : 2 * R_lift < L)
        (s₀ : Fin (numLayers d N)) (hs₀ : s₀.val % (2 * d) = 0)
        (M : ℕ) (hM2 : 2 ≤ M) (hMN : M ≤ N) (fwd : Bool)
        (q₀ q₁ : QState d L),
        let seq := if fwd then fwdRoundSeq s₀ M else bwdRoundSeq s₀ M
        let U : Finset (QState d L) := Finset.univ.filter (fun q => q.2.1 ∈ boxT x₀ A)
        QSegBox (N := N) hL (by omega) β seq U (2 * d * M) le_rfl q₁ q₀ ≤
          C_Q * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)) := by
  have hd : 0 < d := by omega
  obtain ⟨M_nash, A₀, C_nash, _hM_gt, hA₀_ge, hCn_pos, _, hNash⟩ :=
    Conjectures.EdgePublic.TothPuncturedLatticeNashExtension d hd3
  let C_eff : ℝ := 128 * C_nash
  have hCe_pos : 0 < C_eff := by unfold C_eff; positivity
  let C_Q : ℝ := (2 * (d : ℝ) * C_eff) ^ ((d : ℝ) / 2)
  refine ⟨A₀, C_Q, hA₀_ge, by positivity, ?_⟩
  intro L N _ hL hN β hβ hN_big x₀ A hA R_lift hRA hRL s₀ hs₀ M hM2 hMN fwd q₀ q₁ seq U
  have hA0 : 0 ≤ A := by linarith
  have hβN_le : β / (N : ℝ) ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by nlinarith)
  have h4β : 4 * β ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hpmp_ge : β / (4 * (N : ℝ)) ≤ pEdge β N * (1 - pEdge β N) := by
    have hp_ge : β / (2 * (N : ℝ)) ≤ pEdge β N := pEdge_ge_half_div hβ.le hN (by linarith)
    have h1mp_ge : 1 / 2 ≤ 1 - pEdge β N := by linarith [pEdge_le_div (β := β) (N := N)]
    have hmul := mul_le_mul hp_ge h1mp_ge (by norm_num) (pEdge_pos hβ hN).le
    linarith only [hmul, show β / (4 * (N : ℝ)) = β / (2 * (N : ℝ)) * (1 / 2) by ring]
  -- Fiberwise Nash inequality for `B = {(0 : Tor d L)}` (`B_lift.card ≤ 1 < 2*d`!):
  have hsp0 : nashSparseT ({(0 : Tor d L)} : Finset (Tor d L)) x₀ A M_nash R_lift := by
    intro z _
    set B_lift := (cubeZ x₀ R_lift).filter (fun w => redT (L := L) w ∈ ({(0 : Tor d L)} : Finset (Tor d L)))
    have hcard1 : B_lift.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have ha1 := (Finset.mem_filter.mp ha).1
      have ha2 : redT (L := L) a = 0 := Finset.mem_singleton.mp (Finset.mem_filter.mp ha).2
      have hb1 := (Finset.mem_filter.mp hb).1
      have hb2 : redT (L := L) b = 0 := Finset.mem_singleton.mp (Finset.mem_filter.mp hb).2
      have ha0 : a - x₀ ∈ cubeZ (0 : Fin d → ℤ) R_lift := by
        rw [mem_cubeZ_iff_rhoZ_le] at ha1 ⊢; simpa [rhoZ] using ha1
      have hb0 : b - x₀ ∈ cubeZ (0 : Fin d → ℤ) R_lift := by
        rw [mem_cubeZ_iff_rhoZ_le] at hb1 ⊢; simpa [rhoZ] using hb1
      have hred_eq : redT (L := L) (a - x₀) = redT (L := L) (b - x₀) := by
        funext i; simp only [redT, Pi.sub_apply, Int.cast_sub]
        have hi1 := congrFun ha2 i; have hi2 := congrFun hb2 i
        simp only [redT] at hi1 hi2; rw [hi1, hi2]
      have hsub_eq := redT_inj_on_cubeZ hRL ha0 hb0 hred_eq
      exact sub_left_inj.mp hsub_eq
    have hfilt_le : (B_lift.filter (fun y => rhoZ y z ≤ (M_nash : ℝ))).card ≤ B_lift.card :=
      Finset.card_filter_le _ _
    omega
  have hfiber_nash : ∀ u : QState d L → ℝ,
      (∀ q, q ∉ U → u q = 0) →
      (∑ q : QState d L, |u q|) ≤ 1 →
      (normSqQ u) ^ (1 + 2 / (d : ℝ)) ≤
        4 * C_nash * ∑ p : Fin d → Bool,
          dirAll {(0 : Tor d L)} (fun Δ => if h : Δ ≠ 0 then u (p, ⟨Δ, h⟩) else 0) := by
    intro u hu_supp hu_l1
    let fib : (Fin d → Bool) → Tor d L → ℝ := fun p Δ => if h : Δ ≠ 0 then u (p, ⟨Δ, h⟩) else 0
    have hnorm_split : normSqQ u = ∑ p : Fin d → Bool, normSqT (fib p) := by
      unfold normSqQ normSqT
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro p _
      rw [sum_tor_eq_sum_ne_zero _ (by simp [fib])]
      apply Finset.sum_congr rfl; intro Δ _
      dsimp only [fib]; rw [dite_eq_left_of_eq_true (eq_true Δ.2)]
    have hl1_p : ∀ p : Fin d → Bool, (∑ Δ : Tor d L, |fib p Δ|) ≤ 1 := by
      intro p
      have h1 : (∑ Δ : Tor d L, |fib p Δ|) = ∑ Δ : {Δ : Tor d L // Δ ≠ 0}, |u (p, Δ)| := by
        rw [sum_tor_eq_sum_ne_zero _ (by simp [fib])]
        apply Finset.sum_congr rfl; intro Δ _
        dsimp only [fib]; rw [dite_eq_left_of_eq_true (eq_true Δ.2)]
      rw [h1]
      rw [Fintype.sum_prod_type] at hu_l1
      exact (Finset.single_le_sum (f := fun p' => ∑ Δ : {Δ : Tor d L // Δ ≠ 0}, |u (p', Δ)|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ p)).trans hu_l1
    have hsingle_nash : ∀ p : Fin d → Bool,
        (normSqT (fib p)) ^ (1 + 2 / (d : ℝ)) ≤ C_nash * dirAll {(0 : Tor d L)} (fib p) := by
      intro p
      have hsupp_p : ∀ Δ : Tor d L, A < rhoT Δ (redT x₀) → fib p Δ = 0 := by
        intro Δ hgt; dsimp only [fib]; split_ifs with hΔ
        · exact hu_supp (p, ⟨Δ, hΔ⟩) (by
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, boxT]; exact not_le_of_gt hgt)
        · rfl
      have hRA2 : A + 2 ≤ (R_lift : ℝ) := by linarith only [hRA]
      have hRL_half : (R_lift : ℝ) < (L : ℝ) / 2 := by
        have hRL' : (2 * (R_lift : ℝ)) < (L : ℝ) := by exact_mod_cast hRL
        linarith only [hRL']
      obtain ⟨hfin, hL2, hL1, hDir⟩ := dirAll_lift_eq x₀ hA0 hRA2 hRL_half {(0 : Tor d L)} (fib p) hsupp_p
      set B_lift := (cubeZ x₀ R_lift).filter (fun z => redT (L := L) z ∈ ({(0 : Tor d L)} : Finset (Tor d L)))
      set v_lift : (Fin d → ℤ) → ℝ := fun z => if rhoZ z x₀ ≤ A then fib p (redT (L := L) z) else 0
      have hv_blk : ∀ z ∈ B_lift, v_lift z = 0 := by
        intro z hz
        have hred : redT (L := L) z = 0 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).2
        dsimp only [v_lift]; split_ifs
        · rw [hred]; simp [fib]
        · rfl
      have hv_out : ∀ z : Fin d → ℤ, A < rhoZ z x₀ → v_lift z = 0 := fun z hz => by
        dsimp only [v_lift]; simp [not_le_of_gt hz]
      have hNres := (hNash B_lift x₀ A v_lift hA hsp0 hfin hv_blk hv_out).2
      dsimp only at hNres
      rw [hL2, hL1, hDir] at hNres
      have hl1_pow : (∑ Δ : Tor d L, |fib p Δ|) ^ ((4 : ℝ) / (d : ℝ)) ≤ 1 := by
        simpa using Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (hl1_p p) (by positivity)
      calc (normSqT (fib p)) ^ (1 + 2 / (d : ℝ))
          ≤ C_nash * dirAll {(0 : Tor d L)} (fib p) * (∑ Δ : Tor d L, |fib p Δ|) ^ ((4 : ℝ) / (d : ℝ)) := hNres
        _ ≤ C_nash * dirAll {(0 : Tor d L)} (fib p) * 1 :=
            mul_le_mul_of_nonneg_left hl1_pow (mul_nonneg hCn_pos.le (dirAll_nonneg _ _))
        _ = C_nash * dirAll {(0 : Tor d L)} (fib p) := mul_one _
    have hcard_p : ((Finset.univ : Finset (Fin d → Bool)).card : ℝ) ^ (2 / (d : ℝ)) = 4 := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (d : ℝ) * (2 / (d : ℝ)) = (2 : ℝ) by field_simp [(show (0 : ℝ) < (d : ℝ) by exact_mod_cast hd).ne']]
      norm_num
    rw [hnorm_split]
    calc (∑ p : Fin d → Bool, normSqT (fib p)) ^ (1 + 2 / (d : ℝ))
        ≤ ((Finset.univ : Finset (Fin d → Bool)).card : ℝ) ^ ((1 + 2 / (d : ℝ)) - 1) *
            ∑ p : Fin d → Bool, (normSqT (fib p)) ^ (1 + 2 / (d : ℝ)) :=
          rpow_sum_le_card_rpow_mul_sum_rpow Finset.univ Finset.univ_nonempty
            (fun p => normSqT (fib p)) (fun p _ => normSqT_nonneg _)
            (by have h2d : (0 : ℝ) ≤ 2 / (d : ℝ) := by positivity
                linarith only [h2d])
      _ = 4 * ∑ p : Fin d → Bool, (normSqT (fib p)) ^ (1 + 2 / (d : ℝ)) := by
          rw [show (1 + 2 / (d : ℝ)) - 1 = 2 / (d : ℝ) by ring, hcard_p]
      _ ≤ 4 * ∑ p : Fin d → Bool, (C_nash * dirAll {(0 : Tor d L)} (fib p)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ => hsingle_nash p)) (by norm_num)
      _ = 4 * C_nash * ∑ p : Fin d → Bool, dirAll {(0 : Tor d L)} (fib p) := by rw [← Finset.mul_sum]; ring
  -- Define matching ordering `ord` of one round of `seq` (identical in every round!):
  let ord : Fin (2 * d) ≃ Fin (2 * d) :=
    if fwd then Equiv.refl _ else
      { toFun := fun k => ⟨2 * d - 1 - k.val, by omega⟩
        invFun := fun k => ⟨2 * d - 1 - k.val, by omega⟩
        left_inv := fun k => Fin.ext (by simp; omega)
        right_inv := fun k => Fin.ext (by simp; omega) }
  have hlayer_round : ∀ (r : ℕ) (hr : r < M) (j : Fin (2 * d)),
      layerM hd (seq ⟨2 * d * r + j.val, by have := j.isLt; nlinarith⟩) = ord j := by
    intro r hr j
    have hmod_cyc : ∀ k : ℕ, (cycLayer s₀ k).val % (2 * d) = k % (2 * d) := by
      intro k; dsimp only [cycLayer]
      have h2d_dvd : (2 * d) ∣ numLayers d N := ⟨N, by unfold numLayers; ring⟩
      rw [Nat.mod_mod_of_dvd _ h2d_dvd, Nat.add_mod, hs₀, zero_add, Nat.mod_mod]
    apply Fin.ext; dsimp only [layerM, seq, ord]; cases fwd
    · simp only [Bool.false_eq_true, ite_false, bwdRoundSeq, hmod_cyc]
      have hrew : 2 * d * M - 1 - (2 * d * r + j.val) = 2 * d * (M - 1 - r) + (2 * d - 1 - j.val) := by
        have hlt1 : 2 * d * r + j.val < 2 * d * M := by have := j.isLt; nlinarith
        have h1 : 2 * d * (M - 1 - r) + 2 * d * r + 2 * d = 2 * d * M := by
          have : (M - 1 - r) + r + 1 = M := by omega
          calc 2 * d * (M - 1 - r) + 2 * d * r + 2 * d = 2 * d * ((M - 1 - r) + r + 1) := by ring
            _ = 2 * d * M := by rw [this]
        have := j.isLt; omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; rfl
    · simp only [ite_true, fwdRoundSeq, hmod_cyc, Equiv.refl_apply]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  let RMat : Matrix (QState d L) (QState d L) ℝ := QRoundBox (N := N) hL β ord U (2 * d) le_rfl
  let I_U : Matrix (QState d L) (QState d L) ℝ := fun q' q => if q' = q ∧ q ∈ U then 1 else 0
  have hseg_eq_pow : ∀ (r : ℕ) (hr : r ≤ M),
      QSegBox (N := N) hL hd β seq U (2 * d * r) (by nlinarith) = RMat ^ r * I_U := by
    intro r hr; induction r with
    | zero => simp only [pow_zero, Matrix.one_mul]; rfl
    | succ r ihr =>
      have hstep_inner : ∀ (k : ℕ) (hk : k ≤ 2 * d),
          QSegBox (N := N) hL hd β seq U (2 * d * r + k) (by nlinarith) =
            QRoundBox (N := N) hL β ord U k hk * QSegBox (N := N) hL hd β seq U (2 * d * r) (by nlinarith) := by
        intro k hk; induction k with
        | zero => simp [QRoundBox]
        | succ k ihk =>
          have hidx : 2 * d * r + (k + 1) = (2 * d * r + k) + 1 := by omega
          have hrew : QSegBox (N := N) hL hd β seq U (2 * d * r + (k + 1)) (by nlinarith) =
              QBoxMat (N := N) hL β (layerM hd (seq ⟨2 * d * r + k, by nlinarith⟩)) U *
                QSegBox (N := N) hL hd β seq U (2 * d * r + k) (by nlinarith) := by
            generalize_proofs hp1 hp2
            revert hp1; rw [hidx]; intro hp1; rfl
          rw [hrew, hlayer_round r (by omega) ⟨k, by omega⟩, ihk (by omega), ← Matrix.mul_assoc]; rfl
      have hfull := hstep_inner (2 * d) le_rfl
      have hmul_eq : 2 * d * (r + 1) = 2 * d * r + 2 * d := by ring
      have hcast : QSegBox (N := N) hL hd β seq U (2 * d * (r + 1)) (by nlinarith) =
          QSegBox (N := N) hL hd β seq U (2 * d * r + 2 * d) (by nlinarith) := by
        generalize_proofs hp1 hp2; revert hp1; rw [hmul_eq]; intro hp1; rfl
      rw [hcast, hfull, ihr (by omega), ← Matrix.mul_assoc, pow_succ']
  -- Check `RMatᵀ = QRoundBox ord.symm_rev` (reversed ordering of `ord`):
  let ordRev : Fin (2 * d) ≃ Fin (2 * d) :=
    { toFun := fun k => ord ⟨2 * d - 1 - k.val, by omega⟩
      invFun := fun m => ⟨2 * d - 1 - (ord.symm m).val, by omega⟩
      left_inv := fun k => Fin.ext (by simp; omega)
      right_inv := fun m => by
        have h1 : (⟨2 * d - 1 - (2 * d - 1 - (ord.symm m).val), by omega⟩ : Fin (2 * d)) = ord.symm m :=
          Fin.ext (by simp; omega)
        simp only [h1, Equiv.apply_symm_apply] }
  have hRMat_transp : RMatᵀ = QRoundBox (N := N) hL β ordRev U (2 * d) le_rfl := by
    have hind : ∀ (k : ℕ) (hk : k ≤ 2 * d),
        (QRoundBox (N := N) hL β ord U k hk)ᵀ *
          QRoundBox (N := N) hL β ordRev U (2 * d - k) (by omega) =
        QRoundBox (N := N) hL β ordRev U (2 * d) le_rfl := by
      intro k hk; induction k with
      | zero => simp [QRoundBox]
      | succ k ihk =>
        have hstep : (QRoundBox (N := N) hL β ord U (k + 1) hk)ᵀ =
            (QRoundBox (N := N) hL β ord U k (by omega))ᵀ *
              QBoxMat (N := N) hL β (ord ⟨k, by omega⟩) U := by
          simp only [QRoundBox, Matrix.transpose_mul]
          congr 1; ext q' q; exact QBoxMat_symm hL β _ U q q'
        have hrev_idx : ordRev ⟨2 * d - (k + 1), by omega⟩ = ord ⟨k, by omega⟩ := by
          show ord ⟨2 * d - 1 - (2 * d - (k + 1)), by omega⟩ = ord ⟨k, by omega⟩
          congr 1; apply Fin.ext; simp; omega
        have hrev_step : QBoxMat (N := N) hL β (ord ⟨k, by omega⟩) U *
            QRoundBox (N := N) hL β ordRev U (2 * d - (k + 1)) (by omega) =
            QRoundBox (N := N) hL β ordRev U (2 * d - k) (by omega) := by
          rw [← hrev_idx]
          have hlen : 2 * d - k = (2 * d - (k + 1)) + 1 := by omega
          generalize_proofs hp1 hp2 hp3
          revert hp3; rw [hlen]; intro hp3; rfl
        rw [hstep, Matrix.mul_assoc, hrev_step, ihk (by omega)]
    have hfull := hind (2 * d) le_rfl
    have hzero : 2 * d - 2 * d = 0 := Nat.sub_self _
    generalize_proofs hp1 hp2 hp3 at hfull
    revert hp2 hfull; rw [hzero]; intro hp2 hfull
    simp only [QRoundBox, RMat, Matrix.mul_one] at hfull
    exact hfull
  -- Nonnegativity, `U`-support, and `L¹` contraction for any `QRoundBox ord'`:
  have hQRound_props : ∀ (ord' : Fin (2 * d) ≃ Fin (2 * d)) (u : QState d L → ℝ),
      (∀ q, 0 ≤ u q) → (∀ q, q ∉ U → u q = 0) → (∑ q : QState d L, u q) ≤ 1 →
      let v := QRoundBox (N := N) hL β ord' U (2 * d) le_rfl *ᵥ u
      (∀ q, 0 ≤ v q) ∧ (∀ q, q ∉ U → v q = 0) ∧ (∑ q : QState d L, v q) ≤ 1 ∧
      (β / (C_eff * (N : ℝ))) * (normSqQ u) ^ (1 + 2 / (d : ℝ)) ≤ normSqQ u - normSqQ v := by
    intro ord' u hu_nn hu_supp hu_l1 v
    have hstep_props : ∀ (k : ℕ) (hk : k ≤ 2 * d),
        let w := QRoundBox (N := N) hL β ord' U k hk *ᵥ u
        (∀ q, 0 ≤ w q) ∧ (∀ q, q ∉ U → w q = 0) ∧ (∑ q : QState d L, w q) ≤ 1 := by
      intro k hk; induction k with
      | zero => simp only [QRoundBox, Matrix.one_mulVec]; exact ⟨hu_nn, hu_supp, hu_l1⟩
      | succ k ihk =>
        obtain ⟨hnn, hsp, hl1⟩ := ihk (by omega)
        have hsucc : QRoundBox (N := N) hL β ord' U (k + 1) hk *ᵥ u =
            QBoxMat (N := N) hL β (ord' ⟨k, by omega⟩) U *ᵥ (QRoundBox (N := N) hL β ord' U k (by omega) *ᵥ u) := by
          change (QBoxMat (N := N) hL β (ord' ⟨k, by omega⟩) U * QRoundBox (N := N) hL β ord' U k (by omega)) *ᵥ u = _
          rw [← Matrix.mulVec_mulVec]
        dsimp only; rw [hsucc]
        refine ⟨fun q => Finset.sum_nonneg (fun r _ => mul_nonneg (QBoxMat_nonneg hL hβ hN _ U q r) (hnn r)),
          fun q hq => by simp [Matrix.mulVec, dotProduct, QBoxMat, hq], ?_⟩
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        calc ∑ r : QState d L, ∑ q : QState d L, QBoxMat (N := N) hL β (ord' ⟨k, by omega⟩) U q r *
                (QRoundBox (N := N) hL β ord' U k (by omega) *ᵥ u) r
            = ∑ r : QState d L, (∑ q : QState d L, QBoxMat (N := N) hL β (ord' ⟨k, by omega⟩) U q r) *
                (QRoundBox (N := N) hL β ord' U k (by omega) *ᵥ u) r := by
              apply Finset.sum_congr rfl; intro r _; rw [Finset.sum_mul]
          _ ≤ ∑ r : QState d L, 1 * (QRoundBox (N := N) hL β ord' U k (by omega) *ᵥ u) r :=
              Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_right
                (QBoxMat_col_sum_le (N := N) hL hβ hN (ord' ⟨k, by omega⟩) U r) (hnn r))
          _ ≤ 1 := by simp only [one_mul]; exact hl1
    obtain ⟨hv_nn, hv_supp, hv_l1⟩ := hstep_props (2 * d) le_rfl
    refine ⟨hv_nn, hv_supp, hv_l1, ?_⟩
    have hu_abs_l1 : (∑ q : QState d L, |u q|) ≤ 1 := by
      have habs : ∑ q : QState d L, |u q| = ∑ q : QState d L, u q :=
        Finset.sum_congr rfl (fun q _ => abs_of_nonneg (hu_nn q))
      linarith only [habs, hu_l1]
    have h1 := hfiber_nash u hu_supp hu_abs_l1
    have h2 := sum_dirQ_ge_fiber_dirAll (N := N) hL hβ hN u
    have h3 := one_round_dissipation_QBox hL hd hN hβ hN_big ord' U u hu_supp
    have hdir_nn : 0 ≤ ∑ p : Fin d → Bool, dirAll {(0 : Tor d L)} (fun Δ => if h : Δ ≠ 0 then u (p, ⟨Δ, h⟩) else 0) :=
      Finset.sum_nonneg (fun _ _ => dirAll_nonneg _ _)
    have hcomb1 : (β / (8 * (N : ℝ))) * (∑ p : Fin d → Bool, dirAll {(0 : Tor d L)} (fun Δ => if h : Δ ≠ 0 then u (p, ⟨Δ, h⟩) else 0)) ≤
        ∑ m : Fin (2 * d), dirQ (N := N) hL β m u := by
      calc (β / (8 * (N : ℝ))) * _ = (1 / 2 : ℝ) * (β / (4 * (N : ℝ))) * _ := by ring
        _ ≤ (1 / 2 : ℝ) * (pEdge β N * (1 - pEdge β N)) * _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpmp_ge (by norm_num)) hdir_nn
        _ ≤ ∑ m : Fin (2 * d), dirQ (N := N) hL β m u := h2
    have hcomb2 : (β / (C_eff * (N : ℝ))) * (normSqQ u) ^ (1 + 2 / (d : ℝ)) ≤
        (1 / 4 : ℝ) * (∑ m : Fin (2 * d), dirQ (N := N) hL β m u) := by
      have hratio : β / (C_eff * (N : ℝ)) * (4 * C_nash) = (1 / 4 : ℝ) * (β / (8 * (N : ℝ))) := by
        unfold C_eff; field_simp [hCn_pos.ne', (Nat.cast_pos.mpr hN).ne']; ring
      calc (β / (C_eff * (N : ℝ))) * (normSqQ u) ^ (1 + 2 / (d : ℝ))
          ≤ (β / (C_eff * (N : ℝ))) * (4 * C_nash * ∑ p : Fin d → Bool, dirAll {(0 : Tor d L)} (fun Δ => if h : Δ ≠ 0 then u (p, ⟨Δ, h⟩) else 0)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / 4 : ℝ) * ((β / (8 * (N : ℝ))) * ∑ p : Fin d → Bool, dirAll {(0 : Tor d L)} (fun Δ => if h : Δ ≠ 0 then u (p, ⟨Δ, h⟩) else 0)) := by
            rw [← mul_assoc, hratio, mul_assoc]
        _ ≤ (1 / 4 : ℝ) * (∑ m : Fin (2 * d), dirQ (N := N) hL β m u) :=
            mul_le_mul_of_nonneg_left hcomb1 (by norm_num)
    exact hcomb2.trans h3
  -- Midpoint split `M = M₁ + M₂` (`M₁ = M / 2`, `M₂ = M - M₁`):
  let M₁ : ℕ := M / 2
  let M₂ : ℕ := M - M₁
  have hM_sum : M₁ + M₂ = M := Nat.add_sub_of_le (Nat.div_le_self M 2)
  have hM1_pos : 0 < M₁ := by omega
  have hM2_pos : 0 < M₂ := by omega
  have hM1_ge : (M : ℝ) / 4 ≤ (M₁ : ℝ) := by
    have : M ≤ 4 * M₁ := by omega
    have : (M : ℝ) ≤ 4 * (M₁ : ℝ) := by exact_mod_cast this
    linarith
  have hM2_ge : (M : ℝ) / 4 ≤ (M₂ : ℝ) := by
    have : M ≤ 4 * M₂ := by omega
    have : (M : ℝ) ≤ 4 * (M₂ : ℝ) := by exact_mod_cast this
    linarith
  let δ₀ : QState d L → ℝ := fun q => if q = q₀ ∧ q₀ ∈ U then 1 else 0
  let δ₁ : QState d L → ℝ := fun q => if q = q₁ ∧ q₁ ∈ U then 1 else 0
  have hIU_mul_RMat : I_U * RMat = RMat := by
    ext q' q; rw [Matrix.mul_apply]; simp only [I_U, RMat]
    by_cases hq' : q' ∈ U
    · rw [Finset.sum_eq_single q']
      · simp [hq']
      · intro r _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ q') h
    · have hzero : ∀ r : QState d L, (if q' = r ∧ r ∈ U then (1 : ℝ) else 0) = 0 := by
        intro r; by_cases hr : q' = r
        · subst hr; simp [hq']
        · simp [hr]
      simp_rw [hzero, zero_mul, Finset.sum_const_zero]
      have hR0 : QRoundBox (N := N) hL β ord U (2 * d) le_rfl q' q = 0 := by
        have hcast : ∀ (k : ℕ) (hk : k ≤ 2 * d), k = (2 * d - 1) + 1 →
            QRoundBox (N := N) hL β ord U k hk =
              QBoxMat (N := N) hL β (ord ⟨2 * d - 1, by omega⟩) U *
                QRoundBox (N := N) hL β ord U (2 * d - 1) (by omega) := by
          rintro _ hk rfl; rfl
        rw [hcast (2 * d) le_rfl (by omega)]; simp [Matrix.mul_apply, QBoxMat, hq']
      exact hR0.symm
  have hRMat_pow_split : (QSegBox (N := N) hL hd β seq U (2 * d * M) le_rfl) q₁ q₀ =
      ∑ q : QState d L, ((RMatᵀ ^ M₂) *ᵥ δ₁) q * ((RMat ^ M₁) *ᵥ δ₀) q := by
    rw [hseg_eq_pow M le_rfl, ← hM_sum, add_comm M₁ M₂, pow_add]
    have hδ0 : I_U *ᵥ (fun q => if q = q₀ then 1 else 0) = δ₀ := by
      funext q; simp only [Matrix.mulVec, dotProduct, I_U, δ₀]
      rw [Finset.sum_eq_single q₀]
      · by_cases h : q = q₀ <;> by_cases hu : q₀ ∈ U <;> simp [h, hu]
      · intro r _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ q₀) h
    have hRpow_l : I_U * (RMat ^ M₂) = RMat ^ M₂ := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hM2_pos)
      rw [hk, pow_succ', ← Matrix.mul_assoc, hIU_mul_RMat]
    have hLHS : (RMat ^ M₂ * RMat ^ M₁ * I_U) q₁ q₀ =
        ∑ q : QState d L, (I_U * RMat ^ M₂) q₁ q * ((RMat ^ M₁) *ᵥ δ₀) q := by
      rw [hRpow_l, Matrix.mul_assoc]
      have h1 : (RMat ^ M₂ * (RMat ^ M₁ * I_U)) q₁ q₀ =
          ((RMat ^ M₂ * (RMat ^ M₁ * I_U)) *ᵥ (fun q => if q = q₀ then 1 else 0)) q₁ := by
        simp [Matrix.mulVec, dotProduct]
      rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hδ0]
      simp [Matrix.mulVec, dotProduct]
    rw [hLHS]
    apply Finset.sum_congr rfl; intro q _
    congr 1
    have htr : ((RMatᵀ ^ M₂) *ᵥ δ₁) q = (I_U * RMat ^ M₂) q₁ q := by
      rw [← Matrix.transpose_pow, Matrix.mul_apply]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, δ₁, I_U]
      by_cases h1 : q₁ ∈ U
      · simp only [h1, and_true]
        rw [Finset.sum_eq_single q₁, Finset.sum_eq_single q₁]
        · simp [h1]
        · intro r _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ q₁) h
        · intro r _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ q₁) h
      · simp only [h1, and_false, ite_false, mul_zero, Finset.sum_const_zero]
        symm; apply Finset.sum_eq_zero; intro r _
        by_cases hr : q₁ = r
        · subst hr; simp [h1]
        · simp [hr]
    exact htr.symm
  -- Apply `discrete_nash_Q_l2_decay` to both halves:
  have hhalf_decay : ∀ (ord' : Fin (2 * d) ≃ Fin (2 * d)) (K : ℕ) (hK : 0 < K) (qInit : QState d L),
      let δInit : QState d L → ℝ := fun q => if q = qInit ∧ qInit ∈ U then 1 else 0
      let Mstep := QRoundBox (N := N) hL β ord' U (2 * d) le_rfl
      normSqQ ((Mstep ^ K) *ᵥ δInit) ≤
        (((d : ℝ) * C_eff / 2) ^ ((d : ℝ) / 2)) * (((K : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)) := by
    intro ord' K hK qInit δInit Mstep
    let uf : Fin (K + 1) → QState d L → ℝ := fun r => (Mstep ^ r.val) *ᵥ δInit
    have huf_props : ∀ r : Fin (K + 1),
        (∀ q, 0 ≤ uf r q) ∧ (∀ q, q ∉ U → uf r q = 0) ∧ (∑ q : QState d L, uf r q) ≤ 1 := by
      intro r; induction r using Fin.induction with
      | zero =>
        refine ⟨fun q => by dsimp only [uf, δInit]; rw [Fin.val_zero, pow_zero, Matrix.one_mulVec]; split_ifs <;> norm_num,
          fun q hq => by
            dsimp only [uf, δInit]; rw [Fin.val_zero, pow_zero, Matrix.one_mulVec]
            by_cases heq : q = qInit
            · subst heq; simp [hq]
            · simp [heq],
          by
            dsimp only [uf, δInit]; rw [Fin.val_zero, pow_zero, Matrix.one_mulVec]
            by_cases hU : qInit ∈ U
            · rw [Finset.sum_eq_single qInit (fun r _ hr => by simp [hr]) (fun h => absurd (Finset.mem_univ _) h)]
              simp [hU]
            · simp only [hU, and_false, ite_false, Finset.sum_const_zero]; norm_num⟩
      | succ r ihr =>
        have hstep_r : uf r.succ = Mstep *ᵥ uf r.castSucc := by
          dsimp only [uf]; rw [Fin.val_succ, pow_succ', ← Matrix.mulVec_mulVec]; rfl
        rw [hstep_r]
        have hp := hQRound_props ord' (uf r.castSucc) ihr.1 ihr.2.1 ihr.2.2
        exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    have hdec := discrete_nash_Q_l2_decay hd3 hCe_pos hβ hN hK (fun r => normSqQ (uf r))
      (fun r => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (fun r => by
        have hstep_r : uf r.succ = Mstep *ᵥ uf r.castSucc := by
          dsimp only [uf]; rw [Fin.val_succ, pow_succ', ← Matrix.mulVec_mulVec]; rfl
        rw [hstep_r]
        have hp := (hQRound_props ord' (uf r.castSucc) (huf_props r.castSucc).1 (huf_props r.castSucc).2.1 (huf_props r.castSucc).2.2).2.2.2
        have hnn : 0 ≤ (β / (C_eff * (N : ℝ))) * (normSqQ (uf r.castSucc)) ^ (1 + 2 / (d : ℝ)) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) _)
        linarith only [hp, hnn])
      (fun r => by
        have hstep_r : uf r.succ = Mstep *ᵥ uf r.castSucc := by
          dsimp only [uf]; rw [Fin.val_succ, pow_succ', ← Matrix.mulVec_mulVec]; rfl
        rw [hstep_r]
        exact (hQRound_props ord' (uf r.castSucc) (huf_props r.castSucc).1 (huf_props r.castSucc).2.1 (huf_props r.castSucc).2.2).2.2.2)
    simpa [uf] using hdec
  have hu_dec := hhalf_decay ord M₁ hM1_pos q₀
  have hw_dec := hhalf_decay ordRev M₂ hM2_pos q₁
  rw [← hRMat_transp] at hw_dec
  have hM1_pow : ((M₁ : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
      (4 : ℝ) ^ ((d : ℝ) / 2) * ((M : ℝ) * (β / (N : ℝ))) ^ (-(d : ℝ) / 2) := by
    have hle : ((M : ℝ) * (β / (N : ℝ))) / 4 ≤ (M₁ : ℝ) * β / (N : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [div_le_div_iff₀ (by norm_num) hNpos]
      have : (M : ℝ) * (β / (N : ℝ)) * (N : ℝ) = (M : ℝ) * β := by field_simp [hNpos.ne']
      rw [this]; nlinarith only [hM1_ge, hβ]
    have hneg_exp : -(d : ℝ) / 2 ≤ 0 := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith only [hd_nn]
    have hp := Real.rpow_le_rpow_of_nonpos (by positivity) hle hneg_exp
    rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 4),
        show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul] at hp
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring]
    exact hp.trans_eq (mul_comm _ _)
  have hM2_pow : ((M₂ : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
      (4 : ℝ) ^ ((d : ℝ) / 2) * ((M : ℝ) * (β / (N : ℝ))) ^ (-(d : ℝ) / 2) := by
    have hle : ((M : ℝ) * (β / (N : ℝ))) / 4 ≤ (M₂ : ℝ) * β / (N : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [div_le_div_iff₀ (by norm_num) hNpos]
      have : (M : ℝ) * (β / (N : ℝ)) * (N : ℝ) = (M : ℝ) * β := by field_simp [hNpos.ne']
      rw [this]; nlinarith only [hM2_ge, hβ]
    have hneg_exp : -(d : ℝ) / 2 ≤ 0 := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith only [hd_nn]
    have hp := Real.rpow_le_rpow_of_nonpos (by positivity) hle hneg_exp
    rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 4),
        show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul] at hp
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring]
    exact hp.trans_eq (mul_comm _ _)
  have hcs_bound : ∀ (a b : QState d L → ℝ) (B : ℝ), 0 ≤ B → normSqQ a ≤ B → normSqQ b ≤ B →
      ∑ q : QState d L, a q * b q ≤ B := by
    intro a b B hB ha hb
    apply le_of_sq_le_sq _ hB
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hmul : normSqQ a * normSqQ b ≤ B ^ 2 := by
      rw [sq]; exact mul_le_mul ha hb (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hB
    exact hcs.trans hmul
  rw [hRMat_pow_split]
  have hconst_eq : ((d : ℝ) * C_eff / 2) ^ ((d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) = C_Q := by
    dsimp only [C_Q]
    rw [← Real.mul_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1; ring
  have hB_eq : ((d : ℝ) * C_eff / 2) ^ ((d : ℝ) / 2) *
      ((4 : ℝ) ^ ((d : ℝ) / 2) * ((M : ℝ) * (β / (N : ℝ))) ^ (-(d : ℝ) / 2)) =
      C_Q * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)) := by
    rw [← mul_assoc, hconst_eq, neg_div]
  refine hcs_bound _ _ _ (by positivity) ?_ ?_
  · rw [← hB_eq]
    exact hw_dec.trans (mul_le_mul_of_nonneg_left hM2_pow (by positivity))
  · rw [← hB_eq]
    exact hu_dec.trans (mul_le_mul_of_nonneg_left hM1_pow (by positivity))

/-! ## Section 5: Main Two-Particle Relative-Displacement Pointwise Bound -/

/-- Uniform pointwise upper bound on the relative displacement distribution of two distinct
particles evolved over `M` contiguous rounds (forward or backward in time), with constant `C_2p`
depending ONLY on `d` (completely independent of `diam(T)`, `L`, and `N`!). -/
theorem two_particle_diff_prob_le {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (C_2p A₀ : ℝ), 0 < C_2p ∧ 1 ≤ A₀ ∧
      ∀ {β : ℝ} (hβ1 : 1 ≤ β) {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
        (hL_big : 4 * (max (Nat.ceil A₀) (2 * Nat.ceil (5 * (d : ℝ) * β)) + 5) < L)
        (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
        (s₀ : Fin (numLayers d N)) (hs₀ : s₀.val % (2 * d) = 0)
        (M : ℕ) (hM2 : 2 ≤ M) (hMN : M ≤ N) (ht1 : 1 ≤ (M : ℝ) * (β / (N : ℝ)))
        (fwd : Bool) {a₁ a₂ : Tor d L} (hne : a₁ ≠ a₂) (v : Tor d L),
        let seq := if fwd then fwdRoundSeq s₀ M else bwdRoundSeq s₀ M
        edgeProb (L := L) (N := N) (hd := by omega) β
          (fun ωe => seqWalk hL (by omega) ωe seq a₁ (2 * d * M) le_rfl -
                     seqWalk hL (by omega) ωe seq a₂ (2 * d * M) le_rfl = v) ≤
          C_2p * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)) := by
  have hd : 0 < d := by omega
  obtain ⟨A₀, C_Q, hA₀_ge, hCQ_pos, hQ_nash⟩ := QSegBox_pointwise_nash hd3
  let C_2p : ℝ := (2 : ℝ) ^ d * C_Q + 2 * (d.factorial : ℝ)
  refine ⟨C_2p, A₀, by positivity, hA₀_ge, ?_⟩
  intro β hβ1 L N _ hL hN hL_big hN_big s₀ hs₀ M hM2 hMN ht1 fwd a₁ a₂ hne v seq
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hinj : Function.Injective seq := by
    dsimp only [seq]; cases fwd
    · exact bwdRoundSeq_injective hMN
    · exact fwdRoundSeq_injective hMN
  by_cases hv : v = 0
  · subst hv
    have hempty : ∀ ωe : EdgeCfg d L N hd,
        ¬ (seqWalk hL hd ωe seq a₁ (2 * d * M) le_rfl - seqWalk hL hd ωe seq a₂ (2 * d * M) le_rfl = 0) :=
      fun ωe h => seqWalk_ne hL hd ωe seq hne (2 * d * M) le_rfl (sub_eq_zero.mp h)
    have h0 : edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωe => seqWalk hL hd ωe seq a₁ (2 * d * M) le_rfl - seqWalk hL hd ωe seq a₂ (2 * d * M) le_rfl = 0) = 0 := by
      unfold edgeProb; apply Finset.sum_eq_zero; intro ωe _; simp [hempty ωe]
    rw [h0]; positivity
  · -- Pick canonical integer lift `x₀` of `a₁ - a₂`:
    let x₀ : Fin d → ℤ := fun i => (((a₁ - a₂) i).val : ℤ)
    have hred_x₀ : redT (L := L) x₀ = a₁ - a₂ := by
      funext i; simp [redT, x₀]
    let R_exit : ℕ := Nat.ceil (5 * (d : ℝ) * β)
    let A_nat : ℕ := max (Nat.ceil A₀) (2 * R_exit)
    let A : ℝ := (A_nat : ℝ)
    let R_lift : ℕ := A_nat + 5
    have hA_ge : A₀ ≤ A := (Nat.le_ceil A₀).trans (by
      dsimp only [A, A_nat]; exact_mod_cast le_max_left (Nat.ceil A₀) (2 * R_exit))
    have hRA : A + 4 ≤ (R_lift : ℝ) := by dsimp only [A, R_lift]; push_cast; linarith
    have hRL : 2 * R_lift < L := by dsimp only [R_lift, A_nat, R_exit]; omega
    let U : Finset (QState d L) := Finset.univ.filter (fun q => q.2.1 ∈ boxT x₀ A)
    let inU : EdgeCfg d L N hd → Prop := fun ωe =>
      ∀ (j : ℕ) (hj : j ≤ 2 * d * M),
        projQ (seqWalk hL hd ωe seq a₁ j hj) (seqWalk hL hd ωe seq a₂ j hj)
          (seqWalk_ne hL hd ωe seq hne j hj) ∈ U
    -- Split into `inU` and `¬ inU`:
    have hsplit : edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωe => seqWalk hL hd ωe seq a₁ (2 * d * M) le_rfl - seqWalk hL hd ωe seq a₂ (2 * d * M) le_rfl = v) ≤
        edgeProb (L := L) (N := N) (hd := hd) β
          (fun ωe => inU ωe ∧ seqWalk hL hd ωe seq a₁ (2 * d * M) le_rfl - seqWalk hL hd ωe seq a₂ (2 * d * M) le_rfl = v) +
        edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ¬ inU ωe) := by
      refine (edgeProb_mono hβpos hN (fun ωe h => ?_)).trans (edgeProb_union_le hβpos hN _ _)
      by_cases hU : inU ωe
      · exact Or.inl ⟨hU, h⟩
      · exact Or.inr hU
    -- Part 1: In-box probability summed over `2^d` final parities `p'`:
    have hpart1 : edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωe => inU ωe ∧ seqWalk hL hd ωe seq a₁ (2 * d * M) le_rfl - seqWalk hL hd ωe seq a₂ (2 * d * M) le_rfl = v) ≤
        (2 : ℝ) ^ d * C_Q * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)) := by
      let vInd : QState d L → ℝ := fun q => if q.2.1 = v then 1 else 0
      have heq_exp : edgeProb (L := L) (N := N) (hd := hd) β
          (fun ωe => inU ωe ∧ seqWalk hL hd ωe seq a₁ (2 * d * M) le_rfl - seqWalk hL hd ωe seq a₂ (2 * d * M) le_rfl = v) =
          edgeExp β (fun ωe => if inU ωe then vInd (projQ (seqWalk hL hd ωe seq a₁ (2 * d * M) le_rfl)
            (seqWalk hL hd ωe seq a₂ (2 * d * M) le_rfl) (seqWalk_ne hL hd ωe seq hne (2 * d * M) le_rfl)) else 0) := by
        unfold edgeProb edgeExp; apply Finset.sum_congr rfl; intro ωe _
        dsimp only [vInd, projQ]
        by_cases hU : inU ωe <;> by_cases hv' : seqWalk hL hd ωe seq a₁ (2 * d * M) le_rfl -
            seqWalk hL hd ωe seq a₂ (2 * d * M) le_rfl = v <;> simp [hU, hv']
      rw [heq_exp, edgeExp_two_particle_in_box hL hd β hinj U hne (2 * d * M) le_rfl vInd]
      have hsum_eq : ∑ q' : QState d L, vInd q' * QSegBox (N := N) hL hd β seq U (2 * d * M) le_rfl q' (projQ a₁ a₂ hne) =
          ∑ p' : Fin d → Bool, QSegBox (N := N) hL hd β seq U (2 * d * M) le_rfl (p', ⟨v, hv⟩) (projQ a₁ a₂ hne) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro p' _
        rw [Finset.sum_eq_single (⟨v, hv⟩ : {Δ : Tor d L // Δ ≠ 0})]
        · simp [vInd]
        · intro Δ _ hneΔ; have : Δ.1 ≠ v := fun h => hneΔ (Subtype.ext h); simp [vInd, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_eq]
      calc ∑ p' : Fin d → Bool, QSegBox (N := N) hL hd β seq U (2 * d * M) le_rfl (p', ⟨v, hv⟩) (projQ a₁ a₂ hne)
          ≤ ∑ _p' : Fin d → Bool, C_Q * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)) :=
            Finset.sum_le_sum (fun p' _ =>
              hQ_nash hL hN hβpos hN_big x₀ hA_ge R_lift hRA hRL s₀ hs₀ M hM2 hMN fwd (projQ a₁ a₂ hne) (p', ⟨v, hv⟩))
        _ = (2 : ℝ) ^ d * C_Q * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
    -- Part 2: Exit probability via `edgeProb_seqJumps_ge_le`:
    have hpart2 : edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ¬ inU ωe) ≤
        2 * (d.factorial : ℝ) * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)) := by
      have hexit_imp : ∀ ωe : EdgeCfg d L N hd, ¬ inU ωe →
          (R_exit : ℝ) ≤ (seqJumps hL hd ωe seq a₁ (2 * d * M) le_rfl : ℝ) ∨
          (R_exit : ℝ) ≤ (seqJumps hL hd ωe seq a₂ (2 * d * M) le_rfl : ℝ) := by
        intro ωe hnot
        dsimp only [inU] at hnot; push Not at hnot
        obtain ⟨j, hj, hjnot⟩ := hnot
        by_contra hboth; push Not at hboth
        have h1 : seqJumps hL hd ωe seq a₁ j hj < R_exit := by
          have : (seqJumps hL hd ωe seq a₁ (2 * d * M) le_rfl : ℝ) < (R_exit : ℝ) := hboth.1
          have : seqJumps hL hd ωe seq a₁ (2 * d * M) le_rfl < R_exit := by exact_mod_cast this
          exact lt_of_le_of_lt (seqJumps_mono hL hd ωe seq a₁ hj le_rfl) this
        have h2 : seqJumps hL hd ωe seq a₂ j hj < R_exit := by
          have : (seqJumps hL hd ωe seq a₂ (2 * d * M) le_rfl : ℝ) < (R_exit : ℝ) := hboth.2
          have : seqJumps hL hd ωe seq a₂ (2 * d * M) le_rfl < R_exit := by exact_mod_cast this
          exact lt_of_le_of_lt (seqJumps_mono hL hd ωe seq a₂ hj le_rfl) this
        apply hjnot
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, boxT, projQ]
        -- Compute `rhoT (X_j - Y_j) (redT x₀) ≤ 2 * R_exit ≤ A`:
        let dz : Fin d → ℤ := fun i => seqDisp hL hd ωe seq a₁ j hj i - seqDisp hL hd ωe seq a₂ j hj i
        have hdiff_eq : seqWalk hL hd ωe seq a₁ j hj - seqWalk hL hd ωe seq a₂ j hj =
            redT (L := L) (x₀ + dz) := by
          rw [seqWalk_eq_add_redT_seqDisp, seqWalk_eq_add_redT_seqDisp]
          funext i; simp only [Pi.sub_apply, Pi.add_apply, redT, dz, Int.cast_add, Int.cast_sub]
          have hx0i := congrFun hred_x₀ i; simp only [redT, Pi.sub_apply] at hx0i
          rw [hx0i]; ring
        rw [hdiff_eq]
        have hrho_le : rhoT (redT (L := L) (x₀ + dz)) (redT (L := L) x₀) ≤ rhoZ (x₀ + dz) x₀ :=
          rhoT_redT_le_rhoZ (x₀ + dz) x₀
        have hrhoZ_le : rhoZ (x₀ + dz) x₀ ≤ (2 * R_exit : ℝ) := by
          unfold rhoZ
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro i
          rw [Real.norm_eq_abs]
          have hsub : ((x₀ + dz) i : ℝ) - (x₀ i : ℝ) = (dz i : ℝ) := by simp
          rw [hsub]
          have ha1 := seqDisp_natAbs_le_seqJumps hL hd ωe seq a₁ j hj i
          have ha2 := seqDisp_natAbs_le_seqJumps hL hd ωe seq a₂ j hj i
          have htri : (dz i).natAbs ≤ (seqDisp hL hd ωe seq a₁ j hj i).natAbs + (seqDisp hL hd ωe seq a₂ j hj i).natAbs :=
            Int.natAbs_sub_le _ _
          have hnat : (dz i).natAbs ≤ 2 * R_exit := by omega
          have hcast : ((dz i).natAbs : ℝ) ≤ (2 * R_exit : ℝ) := by exact_mod_cast hnat
          have habs : |(dz i : ℝ)| = ((dz i).natAbs : ℝ) := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
          rw [habs]; exact hcast
        have h2R_le_A : (2 * R_exit : ℝ) ≤ A := by
          dsimp only [A, A_nat]
          have : 2 * R_exit ≤ max (Nat.ceil A₀) (2 * R_exit) := le_max_right _ _
          exact_mod_cast this
        linarith
      have hsingle_exit : ∀ a : Tor d L,
          edgeProb (L := L) (N := N) (hd := hd) β
            (fun ωe => (R_exit : ℝ) ≤ (seqJumps hL hd ωe seq a (2 * d * M) le_rfl : ℝ)) ≤
            (d.factorial : ℝ) * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)) := by
        intro a
        have hch := edgeProb_seqJumps_ge_le hL hd hβpos hN hinj a (2 * d * M) le_rfl (lam := 1) (R := (R_exit : ℝ)) zero_le_one
        have he_sub : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
        have hM_le : (M : ℝ) * (β / (N : ℝ)) ≤ β := by
          have hMN' : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
          have h1 : (M : ℝ) / (N : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).mpr hMN'
          calc (M : ℝ) * (β / (N : ℝ)) = ((M : ℝ) / (N : ℝ)) * β := by ring
            _ ≤ 1 * β := mul_le_mul_of_nonneg_right h1 hβpos.le
            _ = β := one_mul β
        have hexp_le : -(1 : ℝ) * (R_exit : ℝ) + ((2 * d * M : ℕ) : ℝ) * pEdge β N * (Real.exp 1 - 1) ≤ -β := by
          have h1 : ((2 * d * M : ℕ) : ℝ) * pEdge β N * (Real.exp 1 - 1) ≤ 4 * (d : ℝ) * β := by
            have hp_le : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
            have hcast : ((2 * d * M : ℕ) : ℝ) = 2 * (d : ℝ) * (M : ℝ) := by push_cast; ring
            rw [hcast]
            calc 2 * (d : ℝ) * (M : ℝ) * pEdge β N * (Real.exp 1 - 1)
                ≤ 2 * (d : ℝ) * (M : ℝ) * (β / (N : ℝ)) * 2 := by
                  have hnn : 0 ≤ 2 * (d : ℝ) * (M : ℝ) := by positivity
                  have hnn2 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hp_le hnn) he_sub hnn2 (by positivity)
              _ = 4 * (d : ℝ) * ((M : ℝ) * (β / (N : ℝ))) := by ring
              _ ≤ 4 * (d : ℝ) * β := mul_le_mul_of_nonneg_left hM_le (by positivity)
          have hR_ge : 5 * (d : ℝ) * β ≤ (R_exit : ℝ) := Nat.le_ceil _
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith
        have hexp_neg_β : Real.exp (-β) ≤ (d.factorial : ℝ) * β ^ (-((d : ℝ) / 2)) := by
          have hfac := Real.pow_div_factorial_le_exp β hβpos.le d
          have hpow_ge : β ^ ((d : ℝ) / 2) ≤ β ^ d := by
            rw [← Real.rpow_natCast]
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hd_nn])
          have h1 : β ^ ((d : ℝ) / 2) / (d.factorial : ℝ) ≤ Real.exp β :=
            (div_le_div_of_nonneg_right hpow_ge (by positivity)).trans hfac
          have hinv := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-β)).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hinv
          have h2 : Real.exp (-β) * β ^ ((d : ℝ) / 2) ≤ (d.factorial : ℝ) := by
            have := mul_le_mul_of_nonneg_right hinv (show (0 : ℝ) ≤ (d.factorial : ℝ) by positivity)
            rwa [mul_div_assoc', div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_mul] at this
          have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hβpos (-((d : ℝ) / 2))).le
          rw [mul_assoc, ← Real.rpow_add hβpos, add_neg_cancel, Real.rpow_zero, mul_one] at h3
          exact h3
        have hβ_le_t : β ^ (-((d : ℝ) / 2)) ≤ ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)) := by
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          exact Real.rpow_le_rpow_of_nonpos (by linarith) hM_le (by linarith only [hd_nn])
        calc edgeProb (L := L) (N := N) (hd := hd) β
              (fun ωe => (R_exit : ℝ) ≤ (seqJumps hL hd ωe seq a (2 * d * M) le_rfl : ℝ))
            ≤ Real.exp (-1 * (R_exit : ℝ) + ((2 * d * M : ℕ) : ℝ) * pEdge β N * (Real.exp 1 - 1)) := hch
          _ ≤ Real.exp (-β) := Real.exp_le_exp.mpr hexp_le
          _ ≤ (d.factorial : ℝ) * β ^ (-((d : ℝ) / 2)) := hexp_neg_β
          _ ≤ (d.factorial : ℝ) * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hβ_le_t (by positivity)
      calc edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ¬ inU ωe)
          ≤ edgeProb (L := L) (N := N) (hd := hd) β
              (fun ωe => (R_exit : ℝ) ≤ (seqJumps hL hd ωe seq a₁ (2 * d * M) le_rfl : ℝ)) +
            edgeProb (L := L) (N := N) (hd := hd) β
              (fun ωe => (R_exit : ℝ) ≤ (seqJumps hL hd ωe seq a₂ (2 * d * M) le_rfl : ℝ)) :=
            (edgeProb_mono hβpos hN hexit_imp).trans (edgeProb_union_le hβpos hN _ _)
        _ ≤ (d.factorial : ℝ) * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)) +
            (d.factorial : ℝ) * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)) := by
            exact add_le_add (hsingle_exit a₁) (hsingle_exit a₂)
        _ = 2 * (d.factorial : ℝ) * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)) := by ring
    dsimp only [C_2p]; linarith only [hsplit, hpart1, hpart2]

end
end TothPRG


