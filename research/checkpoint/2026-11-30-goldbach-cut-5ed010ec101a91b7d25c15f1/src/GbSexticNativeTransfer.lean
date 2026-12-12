import GbSexticAnalyticArithmetic

open scoped BigOperators Classical

namespace GoldbachSexticDyadicSummation

private theorem rpow_two_pow (j : ℕ) (p : ℝ) : ((2 : ℝ) ^ j) ^ p = ((2 : ℝ) ^ p) ^ j := by
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]

theorem sum_two_geometric_envelopes {t p q : ℝ} (ht : 0 < t) (hp : 0 < p) (hq : 0 < q)
    (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hs : ∀ j, f j ≤ (t * (2 : ℝ) ^ j) ^ p)
    (hl : ∀ j, f j ≤ (t * (2 : ℝ) ^ j) ^ (-q)) :
    Summable f ∧ (∑' j, f j) ≤ (1 - (2 : ℝ) ^ (-p))⁻¹ + (1 - (2 : ℝ) ^ (-q))⁻¹ := by
  have hps : 0 ≤ (2 : ℝ) ^ (-p) := by positivity
  have hqs : 0 ≤ (2 : ℝ) ^ (-q) := by positivity
  have hpr : (2 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hp)
  have hqr : (2 : ℝ) ^ (-q) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hq)
  have hsGeom := summable_geometric_of_lt_one hps hpr
  have hlGeom := summable_geometric_of_lt_one hqs hqr
  have hsum : Summable f := by
    apply Summable.of_nonneg_of_le hf _ (hlGeom.mul_left (t ^ (-q)))
    intro j
    simpa only [Real.mul_rpow ht.le (by positivity : 0 ≤ (2 : ℝ) ^ j), rpow_two_pow] using hl j
  refine ⟨hsum, ?_⟩
  have hT : Filter.Tendsto (fun j : ℕ => (2 : ℝ) ^ j) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨j, hj⟩ := (hT.eventually (Filter.eventually_ge_atTop (1 / t))).exists
  have hex : ∃ j : ℕ, 1 ≤ t * (2 : ℝ) ^ j :=
    ⟨j, by simpa only [mul_comm] using (div_le_iff₀ ht).mp hj⟩
  let m := Nat.find hex
  have hm : 1 ≤ t * (2 : ℝ) ^ m := Nat.find_spec hex
  have hhead : (∑ j ∈ Finset.range m, f j) ≤ (1 - (2 : ℝ) ^ (-p))⁻¹ := by
    rw [← Finset.sum_range_reflect f]
    calc
      _ ≤ ∑ j ∈ Finset.range m, ((2 : ℝ) ^ (-p)) ^ j := by
        apply Finset.sum_le_sum
        intro j hj'
        have hjm := Finset.mem_range.mp hj'
        have hm' : t * (2 : ℝ) ^ (m - 1) ≤ 1 :=
          (lt_of_not_ge (Nat.find_min hex (show m - 1 < m by omega))).le
        have hind : m - 1 - j + j = m - 1 := by omega
        apply (hs (m - 1 - j)).trans
        calc
          _ ≤ (1 / (2 : ℝ) ^ j) ^ p := by
            apply Real.rpow_le_rpow (by positivity) _ hp.le
            apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)).mpr
            rw [mul_assoc, ← pow_add, hind]
            exact hm'
          _ = _ := by
            rw [one_div, ← Real.rpow_neg_eq_inv_rpow, rpow_two_pow]
      _ ≤ ∑' j : ℕ, ((2 : ℝ) ^ (-p)) ^ j := hsGeom.sum_le_tsum _ (fun _ _ => by positivity)
      _ = _ := tsum_geometric_of_lt_one hps hpr
  have hTailTerm (j : ℕ) : f (j + m) ≤ ((2 : ℝ) ^ (-q)) ^ j := by
    apply (hl (j + m)).trans
    rw [← rpow_two_pow]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hq.le)
    rw [pow_add, ← mul_assoc, mul_comm t ((2 : ℝ) ^ j), mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hm
  have htail : (∑' j, f (j + m)) ≤ (1 - (2 : ℝ) ^ (-q))⁻¹ := by
    rw [← tsum_geometric_of_lt_one hqs hqr]
    exact ((summable_nat_add_iff m).2 hsum).tsum_le_tsum hTailTerm hlGeom
  rw [← hsum.sum_add_tsum_nat_add m]
  exact add_le_add hhead htail

theorem sum_normalized_dyadic_decay {p : ℝ} {N : ℕ} (hp : 0 < p) (hN : p < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      Summable (fun j : ℕ => (t * (2 : ℝ) ^ j) ^ p / (1 + t * (2 : ℝ) ^ j) ^ N) ∧
      (∑' j : ℕ, (t * (2 : ℝ) ^ j) ^ p / (1 + t * (2 : ℝ) ^ j) ^ N) ≤ C := by
  let q : ℝ := N - p
  have hq : 0 < q := sub_pos.mpr hN
  let C := (1 - (2 : ℝ) ^ (-p))⁻¹ + (1 - (2 : ℝ) ^ (-q))⁻¹
  have hC : 0 < C := by
    apply add_pos <;> apply inv_pos.mpr <;> apply sub_pos.mpr <;>
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by assumption))
  refine ⟨C, hC, fun t ht => ?_⟩
  let f := fun j : ℕ => (t * (2 : ℝ) ^ j) ^ p / (1 + t * (2 : ℝ) ^ j) ^ N
  have hf (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  have hsmall (j : ℕ) : f j ≤ (t * (2 : ℝ) ^ j) ^ p := by
    exact div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hlarge (j : ℕ) : f j ≤ (t * (2 : ℝ) ^ j) ^ (-q) := by
    let x := t * (2 : ℝ) ^ j
    have hx : 0 < x := by dsimp [x]; positivity
    change x ^ p / (1 + x) ^ N ≤ x ^ (-q)
    calc
      _ ≤ x ^ p / x ^ N := by
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hx N)
          (pow_le_pow_left₀ hx.le (by linarith only [] : x ≤ 1 + x) N)
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_sub hx]
        congr 1
        simp [q]
  exact sum_two_geometric_envelopes ht hp hq f hf hsmall hlarge

theorem sum_two_dyadic_block_bounds {p q : ℝ} {N : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hpN : p < N) (hqN : q < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ P Q : ℝ, 0 ≤ P → 0 ≤ Q →
      ∀ b : ℕ → ℂ,
        (∀ j, ‖b j‖ ≤ (P * (t * (2 : ℝ) ^ j) ^ p + Q * (t * (2 : ℝ) ^ j) ^ q) /
          (1 + t * (2 : ℝ) ^ j) ^ N) →
        Summable (fun j => ‖b j‖) ∧ ‖∑' j, b j‖ ≤ C * (P + Q) := by
  obtain ⟨Cp, hCp, hpSum⟩ := sum_normalized_dyadic_decay hp hpN
  obtain ⟨Cq, hCq, hqSum⟩ := sum_normalized_dyadic_decay hq hqN
  refine ⟨max Cp Cq, hCp.trans_le (le_max_left _ _), fun t ht P Q hP hQ b hb => ?_⟩
  let f (s : ℝ) (j : ℕ) : ℝ := (t * (2 : ℝ) ^ j) ^ s / (1 + t * (2 : ℝ) ^ j) ^ N
  obtain ⟨hps, hpb⟩ : Summable (f p) ∧ (∑' j, f p j) ≤ Cp := hpSum t ht
  obtain ⟨hqs, hqb⟩ : Summable (f q) ∧ (∑' j, f q j) ≤ Cq := hqSum t ht
  have hEnv := (hps.mul_left P).add (hqs.mul_left Q)
  have hpoint (j : ℕ) : ‖b j‖ ≤ P * f p j + Q * f q j := by
    simpa only [f, add_div, mul_div_assoc] using hb j
  have hs : Summable (fun j => ‖b j‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint hEnv
  refine ⟨hs, (norm_tsum_le_tsum_norm hs).trans ?_⟩
  calc
    _ ≤ (∑' j : ℕ, (P * f p j + Q * f q j)) := hs.tsum_le_tsum hpoint hEnv
    _ = P * (∑' j, f p j) + Q * (∑' j, f q j) := by
      rw [(hps.mul_left P).tsum_add (hqs.mul_left Q), tsum_mul_left, tsum_mul_left]
    _ ≤ P * max Cp Cq + Q * max Cp Cq := add_le_add
      (mul_le_mul_of_nonneg_left (hpb.trans (le_max_left _ _)) hP)
      (mul_le_mul_of_nonneg_left (hqb.trans (le_max_right _ _)) hQ)
    _ = _ := by ring

end GoldbachSexticDyadicSummation

#print axioms GoldbachSexticDyadicSummation.sum_normalized_dyadic_decay
#print axioms GoldbachSexticDyadicSummation.sum_two_dyadic_block_bounds


namespace GoldbachSexticTransferScale

private theorem scaled_rpow {A B D p : ℝ} (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) :
    A * (D * B ^ 2 / A) ^ p = D ^ p * A ^ (1 - p) * B ^ (2 * p) := by
  have hPa : A / A ^ p = A ^ (1 - p) := by
    rw [Real.rpow_sub hA, Real.rpow_one]
  have hPb : (B ^ 2) ^ p = B ^ (2 * p) := by
    simpa using (Real.rpow_natCast_mul hB.le 2 p).symm
  calc
    _ = D ^ p * (A / A ^ p) * (B ^ 2) ^ p := by
      rw [Real.div_rpow (by positivity) hA.le, Real.mul_rpow hD.le (by positivity)]
      ring
    _ = _ := by rw [hPa, hPb]

theorem poisson_transfer_two_terms {A B D α : ℝ} (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) :
    (A / B) * ((D * B ^ 2 / A) ^ α + D * B * (D * B ^ 2 / A) ^ (1 / 6 : ℝ)) =
      D ^ α * (A ^ (1 - α) * B ^ (2 * α - 1)) +
        D ^ (7 / 6 : ℝ) * (A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ)) := by
  have hαB : B ^ (2 * α) / B = B ^ (2 * α - 1) := by
    rw [Real.rpow_sub hB, Real.rpow_one]
  have hDpow : D * D ^ (1 / 6 : ℝ) = D ^ (7 / 6 : ℝ) := by
    rw [show D * D ^ (1 / 6 : ℝ) = D ^ (1 : ℝ) * D ^ (1 / 6 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hD]
    norm_num
  calc
    _ = (A * (D * B ^ 2 / A) ^ α) / B + D * (A * (D * B ^ 2 / A) ^ (1 / 6 : ℝ)) := by
      field_simp [hB.ne']
    _ = D ^ α * (A ^ (1 - α) * (B ^ (2 * α) / B)) +
        (D * D ^ (1 / 6 : ℝ)) * (A ^ (1 - 1 / 6 : ℝ) * B ^ (2 * (1 / 6) : ℝ)) := by
      rw [scaled_rpow hA hB hD, scaled_rpow hA hB hD]
      ring
    _ = _ := by rw [hαB, hDpow]; norm_num

theorem poisson_transfer_loss {A B D δ : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    (D ^ 2 * B ^ 3 / A) ^ δ ≤ D ^ (2 * δ) * (A * B) ^ (3 * δ) := by
  have hh : D ^ 2 * B ^ 3 / A ≤ D ^ 2 * (A * B) ^ 3 := by
    calc
      _ ≤ D ^ 2 * B ^ 3 := div_le_self (by positivity) hA
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hB (le_mul_of_one_le_left hB hA) 3) (sq_nonneg _)
  apply (Real.rpow_le_rpow (by positivity) hh hδ).trans_eq
  rw [Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  · simpa using (Real.rpow_natCast_mul hD 2 δ).symm
  · simpa using (Real.rpow_natCast_mul (mul_nonneg (zero_le_one.trans hA) hB) 3 δ).symm

end GoldbachSexticTransferScale

#print axioms GoldbachSexticTransferScale.poisson_transfer_two_terms
#print axioms GoldbachSexticTransferScale.poisson_transfer_loss


namespace GoldbachSexticTransferEnvelope

noncomputable def completedBound (α δ X L : ℝ) : ℝ :=
  (X * L) ^ δ * (X ^ α + X ^ (1 / 6 : ℝ) * L)

private theorem normalized_side {α δ V X L C U R : ℝ}
    (hα : 1 ≤ α) (hδ : 0 ≤ δ) (hV : 1 ≤ V) (hX : 0 ≤ X) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hR : 0 < R)
    (hXV : X ≤ C * R / V) (hLV : L ≤ U / V) :
    V * completedBound α δ X L ≤ (U * C) ^ δ *
      (C ^ α * R ^ (α + δ) + U * C ^ (1 / 6 : ℝ) * R ^ (1 / 6 + δ)) := by
  obtain ⟨hmain, hscale⟩ := GoldbachSexticPoissonDyads.normalized_block_envelope
    hX hL hV hC hR.le hU hα hXV hLV
  calc
    _ = (X * L) ^ δ * (V * (X ^ α + X ^ (1 / 6 : ℝ) * L)) := by unfold completedBound; ring
    _ ≤ (U * C * R) ^ δ * (C ^ α * R ^ α + U * C ^ (1 / 6 : ℝ) * R ^ (1 / 6 : ℝ)) :=
      mul_le_mul (Real.rpow_le_rpow (mul_nonneg hX hL) hscale hδ) hmain
        (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (mul_nonneg hU hC) hR.le, Real.rpow_add hR, Real.rpow_add hR]
      ring

theorem sum_crossed_blocks {α δ : ℝ} {N : ℕ}
    (hα : 1 ≤ α) (hδ : 0 ≤ δ) (hpN : α + δ < N) (hqN : 1 / 6 + δ < N) :
    ∃ J : ℝ, 0 < J ∧ ∀ t C U W : ℝ, 0 < t → 0 ≤ C → 0 ≤ U → 0 ≤ W →
      ∀ (V : Bool → ℝ) (X L : Bool → ℕ → ℝ) (b : ℕ → ℂ),
        (∀ s, 1 ≤ V s) → (∀ s j, 0 ≤ X s j) → (∀ s j, 0 ≤ L s j) →
        (∀ s j, X s j ≤ C * (t * (2 : ℝ) ^ j) / V s) → (∀ s j, L s j ≤ U / V s) →
        (∀ j, ‖b j‖ ≤ W * (Real.sqrt (V false * completedBound α δ (X false j) (L false j)) *
            Real.sqrt (V true * completedBound α δ (X true j) (L true j))) /
              (1 + t * (2 : ℝ) ^ j) ^ N) →
        Summable (fun j => ‖b j‖) ∧
          ‖∑' j, b j‖ ≤ J * W * (U * C) ^ δ * (C ^ α + U * C ^ (1 / 6 : ℝ)) := by
  have hp : 0 < α + δ := by linarith only [hα, hδ]
  have hq : 0 < (1 / 6 : ℝ) + δ := by linarith only [hδ]
  obtain ⟨J, hJ, hsum⟩ := GoldbachSexticDyadicSummation.sum_two_dyadic_block_bounds hp hq hpN hqN
  refine ⟨J, hJ, fun t C U W ht hC hU hW V X L b hV hX hL hXP hLP hb => ?_⟩
  let P := W * (U * C) ^ δ * C ^ α
  let Q := W * (U * C) ^ δ * (U * C ^ (1 / 6 : ℝ))
  have hpoint (j : ℕ) : ‖b j‖ ≤
      (P * (t * (2 : ℝ) ^ j) ^ (α + δ) + Q * (t * (2 : ℝ) ^ j) ^ (1 / 6 + δ)) /
        (1 + t * (2 : ℝ) ^ j) ^ N := by
    let R := t * (2 : ℝ) ^ j
    have hR : 0 < R := by dsimp [R]; positivity
    let M := (U * C) ^ δ * (C ^ α * R ^ (α + δ) + U * C ^ (1 / 6 : ℝ) * R ^ (1 / 6 + δ))
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hs (s : Bool) : V s * completedBound α δ (X s j) (L s j) ≤ M :=
      normalized_side hα hδ (hV s) (hX s j) (hL s j) hC hU hR (hXP s j) (hLP s j)
    have hsqrt : Real.sqrt (V false * completedBound α δ (X false j) (L false j)) *
        Real.sqrt (V true * completedBound α δ (X true j) (L true j)) ≤ M := by
      rw [← Real.mul_self_sqrt hM]
      exact mul_le_mul (Real.sqrt_le_sqrt (hs false)) (Real.sqrt_le_sqrt (hs true))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    apply (hb j).trans
    calc
      _ ≤ W * M / (1 + R) ^ N := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt hW) (by positivity)
      _ = _ := by congr 1; dsimp only [P, Q, M, R]; ring
  obtain ⟨hbSum, hbound⟩ := hsum t ht P Q (by dsimp [P]; positivity) (by dsimp [Q]; positivity) b hpoint
  refine ⟨hbSum, hbound.trans_eq ?_⟩
  dsimp [P, Q]
  ring

theorem sum_poisson_transfer {α δ : ℝ} {N : ℕ}
    (hα : 1 ≤ α) (hδ : 0 ≤ δ) (hpN : α + δ < N) (hqN : 1 / 6 + δ < N)
    (D : ℝ) (hD : 0 < D) :
    ∃ J : ℝ, 0 < J ∧ ∀ A B t W : ℝ, 1 ≤ A → 1 ≤ B → 0 < t → 0 ≤ W →
      ∀ (V : Bool → ℝ) (X L : Bool → ℕ → ℝ) (b : ℕ → ℂ),
        (∀ s, 1 ≤ V s) → (∀ s j, 0 ≤ X s j) → (∀ s j, 0 ≤ L s j) →
        (∀ s j, X s j ≤ (D * B ^ 2 / A) * (t * (2 : ℝ) ^ j) / V s) →
        (∀ s j, L s j ≤ (D * B) / V s) →
        (∀ j, ‖b j‖ ≤ (W * (A / B)) *
          (Real.sqrt (V false * completedBound α δ (X false j) (L false j)) *
            Real.sqrt (V true * completedBound α δ (X true j) (L true j))) /
            (1 + t * (2 : ℝ) ^ j) ^ N) →
        Summable (fun j => ‖b j‖) ∧ ‖∑' j, b j‖ ≤ J * W * (A * B) ^ (3 * δ) *
          (A ^ (1 - α) * B ^ (2 * α - 1) + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ)) := by
  obtain ⟨J₀, hJ₀, hsum⟩ := sum_crossed_blocks hα hδ hpN hqN
  let F := D ^ α + D ^ (7 / 6 : ℝ)
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨J₀ * (D ^ (2 * δ) * F), by positivity, ?_⟩
  intro A B t W hA hB ht hW V X L b hV hX hL hXR hLB hb
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  let C := D * B ^ 2 / A
  let U := D * B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨hSummable, hBound⟩ := hsum t C U (W * (A / B)) ht hC hU (by positivity)
    V X L b hV hX hL hXR hLB hb
  refine ⟨hSummable, hBound.trans ?_⟩
  let P := A ^ (1 - α) * B ^ (2 * α - 1)
  let Q := A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hMain : (A / B) * (C ^ α + U * C ^ (1 / 6 : ℝ)) = D ^ α * P + D ^ (7 / 6 : ℝ) * Q :=
    GoldbachSexticTransferScale.poisson_transfer_two_terms hA₀ hB₀ hD
  have hLoss : (U * C) ^ δ ≤ D ^ (2 * δ) * (A * B) ^ (3 * δ) := by
    rw [show U * C = D ^ 2 * B ^ 3 / A by dsimp [U, C]; ring]
    exact GoldbachSexticTransferScale.poisson_transfer_loss hA hB₀.le hD.le hδ
  have hMain' : D ^ α * P + D ^ (7 / 6 : ℝ) * Q ≤ F * (P + Q) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hP)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hQ)
  calc
    _ = (J₀ * W) * ((U * C) ^ δ * ((A / B) * (C ^ α + U * C ^ (1 / 6 : ℝ)))) := by ring
    _ ≤ (J₀ * W) * ((D ^ (2 * δ) * (A * B) ^ (3 * δ)) * (F * (P + Q))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hMain]
      exact mul_le_mul hLoss hMain' (by positivity) (by positivity)
    _ = _ := by ring

end GoldbachSexticTransferEnvelope

#print axioms GoldbachSexticTransferEnvelope.sum_crossed_blocks
#print axioms GoldbachSexticTransferEnvelope.sum_poisson_transfer
