import Mathlib

private lemma leg_zmod_eq_zero {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a = 0) :
    (legendreSym p (a.val : ℤ) : ℝ) = 0 := by
  subst ha
  simp [legendreSym.at_zero]

private lemma leg_zmod_mul {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (legendreSym p ((a * b).val : ℤ) : ℝ) =
      (legendreSym p (a.val : ℤ) : ℝ) * (legendreSym p (b.val : ℤ) : ℝ) := by
  have h1 : (((a * b).val : ℤ) : ZMod p) = ((a.val : ℤ) * (b.val : ℤ) : ℤ) := by
    push_cast
    simp
  have h2 : legendreSym p ((a * b).val : ℤ) = legendreSym p ((a.val : ℤ) * (b.val : ℤ)) := by
    simp only [legendreSym, h1]
  rw [h2, legendreSym.mul]
  push_cast
  rfl

private lemma leg_zmod_cast_int {p : ℕ} [Fact p.Prime] (x : ℤ) :
    (legendreSym p (((x : ZMod p).val : ℤ)) : ℝ) = (legendreSym p x : ℝ) := by
  have h1 : ((((x : ZMod p).val : ℤ)) : ZMod p) = (x : ZMod p) := by
    push_cast
    simp
  simp only [legendreSym, h1]

private lemma leg_zmod_cast_nat {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (legendreSym p (((n : ZMod p).val : ℤ)) : ℝ) = (legendreSym p (n : ℤ) : ℝ) := by
  simpa using leg_zmod_cast_int (p := p) (n : ℤ)

private lemma leg_zmod_neg {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (legendreSym p ((-a).val : ℤ) : ℝ) =
      (legendreSym p (-1) : ℝ) * (legendreSym p (a.val : ℤ) : ℝ) := by
  have h : -a = (-1 : ZMod p) * a := by ring
  rw [h, leg_zmod_mul]
  congr 1
  simpa using leg_zmod_cast_int (p := p) (-1 : ℤ)

private lemma leg_zmod_sq_eq_one {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    (legendreSym p (a.val : ℤ) : ℝ) ^ 2 = 1 := by
  have hne : ((a.val : ℤ) : ZMod p) ≠ 0 := by
    simpa using ha
  have hsq : legendreSym p (a.val : ℤ) * legendreSym p (a.val : ℤ) = 1 := by
    rcases legendreSym.eq_one_or_neg_one p hne with h | h <;> rw [h] <;> norm_num
  have hsqR : (legendreSym p (a.val : ℤ) : ℝ) * (legendreSym p (a.val : ℤ) : ℝ) = 1 := by
    exact_mod_cast hsq
  simpa [pow_two] using hsqR

private lemma leg_zmod_eq_one_or_neg_one {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    (legendreSym p (a.val : ℤ) : ℝ) = 1 ∨ (legendreSym p (a.val : ℤ) : ℝ) = -1 := by
  have hne : ((a.val : ℤ) : ZMod p) ≠ 0 := by
    simpa using ha
  rcases legendreSym.eq_one_or_neg_one p hne with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

private lemma leg_zmod_inv {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (legendreSym p ((a⁻¹).val : ℤ) : ℝ) = (legendreSym p (a.val : ℤ) : ℝ) := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hmul : (legendreSym p (a.val : ℤ) : ℝ) * (legendreSym p ((a⁻¹).val : ℤ) : ℝ) = 1 := by
      rw [← leg_zmod_mul, mul_inv_cancel₀ ha]
      have h1 : (legendreSym p ((1 : ZMod p).val : ℤ) : ℝ) = 1 := by
        have := leg_zmod_cast_int (p := p) (1 : ℤ)
        simp only [Int.cast_one] at this
        rw [this]
        simp [legendreSym.at_one]
      exact h1
    rcases leg_zmod_eq_one_or_neg_one (p := p) ha with h | h <;> rw [h] at hmul ⊢ <;> linarith

private lemma leg_zmod_int_eq_one_or_neg_one {p : ℕ} [Fact p.Prime] {x : ℤ}
    (hx : ¬ ((p : ℤ) ∣ x)) :
    (legendreSym p x : ℝ) = 1 ∨ (legendreSym p x : ℝ) = -1 := by
  have hne : (x : ZMod p) ≠ 0 := by
    intro h0
    exact hx ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h0)
  rcases legendreSym.eq_one_or_neg_one p hne with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

private lemma leg_zmod_nat_sq {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : ¬ (p ∣ n)) :
    (legendreSym p (n : ℤ) : ℝ) ^ 2 = 1 := by
  have hne : ¬ ((p : ℤ) ∣ (n : ℤ)) := by exact_mod_cast hn
  rcases leg_zmod_int_eq_one_or_neg_one (p := p) hne with h | h <;> rw [h] <;> norm_num

private lemma card_sq_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) :
    (((Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = a)).card : ℝ) =
      1 + (legendreSym p (a.val : ℤ) : ℝ) := by
  have hq : quadraticChar (ZMod p) a = legendreSym p (a.val : ℤ) := by
    simp [legendreSym]
  have hring : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp2
  have hchar : ((Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = a)).card =
      (quadraticChar (ZMod p) a + 1).toNat := by
    have hcard := quadraticChar_card_sqrts hring a
    have hset : (Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = a) =
        {u : ZMod p | u ^ 2 = a}.toFinset := by
      ext u; simp
    rw [hset]
    have hc : ({x : ZMod p | x ^ 2 = a}.toFinset.card : ℤ) = quadraticChar (ZMod p) a + 1 := by
      simpa using hcard
    omega
  rw [hchar, hq]
  by_cases ha : a = 0
  · subst ha; simp [legendreSym.at_zero]
  · have hne : ((a.val : ℤ) : ZMod p) ≠ 0 := by simpa using ha
    rcases legendreSym.eq_one_or_neg_one p hne with h | h <;> rw [h] <;> norm_num

private lemma sum_leg_all {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ a : ZMod p, (legendreSym p (a.val : ℤ) : ℝ) = 0 := by
  have hq : ∀ a : ZMod p, (legendreSym p (a.val : ℤ) : ℝ) = (quadraticChar (ZMod p) a : ℝ) := by
    intro a
    have h' : legendreSym p (a.val : ℤ) = quadraticChar (ZMod p) a := by
      simp [legendreSym]
    exact_mod_cast h'
  simp_rw [hq]
  have hsum : ∑ a : ZMod p, quadraticChar (ZMod p) a = 0 := by
    have hne : quadraticChar (ZMod p) ≠ 1 :=
      quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact hp2)
    exact MulChar.sum_eq_zero_of_ne_one hne
  exact_mod_cast hsum

private lemma sum_leg_mul_neg {p : ℕ} [Fact p.Prime] :
    ∑ a : ZMod p, (legendreSym p (a.val : ℤ) : ℝ) * (legendreSym p ((-a).val : ℤ) : ℝ) =
      ((p : ℝ) - 1) * (legendreSym p (-1) : ℝ) := by
  have hterm : ∀ a : ZMod p,
      (legendreSym p (a.val : ℤ) : ℝ) * (legendreSym p ((-a).val : ℤ) : ℝ) =
        if a = 0 then 0 else (legendreSym p (-1) : ℝ) := by
    intro a
    by_cases ha : a = 0
    · simp [ha, leg_zmod_eq_zero]
    · simp only [ha, if_false, leg_zmod_neg]
      have hsq := leg_zmod_sq_eq_one (p := p) ha
      calc (legendreSym p (a.val : ℤ) : ℝ) *
            ((legendreSym p (-1) : ℝ) * (legendreSym p (a.val : ℤ) : ℝ))
          = (legendreSym p (a.val : ℤ) : ℝ) ^ 2 * (legendreSym p (-1) : ℝ) := by ring
        _ = (legendreSym p (-1) : ℝ) := by rw [hsq, one_mul]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ : Finset (ZMod p)).filter (fun a => a ≠ 0)).card = p - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card]
  rw [hcard]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  push_cast [hp1]
  ring

private lemma sum_jacobsthal {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {N : ZMod p} (hN : N ≠ 0) :
    ∑ a : ZMod p, (legendreSym p (a.val : ℤ) : ℝ) * (legendreSym p ((N - a).val : ℤ) : ℝ) =
      -(legendreSym p (-1) : ℝ) := by
  let S : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter (fun a => a ≠ 0 ∧ a ≠ N)
  let T : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter (fun w => w ≠ 0 ∧ w ≠ -1)
  have hreduce :
      ∑ a : ZMod p, (legendreSym p (a.val : ℤ) : ℝ) * (legendreSym p ((N - a).val : ℤ) : ℝ) =
        ∑ a ∈ S, (legendreSym p (a.val : ℤ) : ℝ) * (legendreSym p ((N - a).val : ℤ) : ℝ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a _ ha
    have ha' : a = 0 ∨ a = N := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      tauto
    rcases ha' with rfl | rfl
    · simp [leg_zmod_eq_zero]
    · simp [leg_zmod_eq_zero]
  rw [hreduce]
  have hbij :
      ∑ a ∈ S, (legendreSym p (a.val : ℤ) : ℝ) * (legendreSym p ((N - a).val : ℤ) : ℝ) =
        ∑ w ∈ T, (legendreSym p (w.val : ℤ) : ℝ) := by
    refine Finset.sum_bij (fun a _ => N * a⁻¹ - 1) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h0
        apply ha.2
        have h1 : N * a⁻¹ = 1 := sub_eq_zero.mp h0
        have h2 : N = a := by
          calc N = N * (a⁻¹ * a) := by rw [inv_mul_cancel₀ ha.1, mul_one]
            _ = (N * a⁻¹) * a := by ring
            _ = a := by rw [h1, one_mul]
        exact h2.symm
      · intro h1
        have h0 : N * a⁻¹ = 0 := by
          calc N * a⁻¹ = (N * a⁻¹ - 1) + 1 := by ring
            _ = -1 + 1 := by rw [h1]
            _ = 0 := by ring
        rcases mul_eq_zero.mp h0 with hN0 | hai0
        · exact hN hN0
        · exact ha.1 (inv_eq_zero.mp hai0)
    · intro a1 ha1 a2 ha2 heq
      have hinv : a1⁻¹ = a2⁻¹ := by
        have h1 : N * a1⁻¹ = N * a2⁻¹ := by
          calc N * a1⁻¹ = (N * a1⁻¹ - 1) + 1 := by ring
            _ = (N * a2⁻¹ - 1) + 1 := by rw [heq]
            _ = N * a2⁻¹ := by ring
        exact mul_left_cancel₀ hN h1
      exact inv_injective hinv
    · intro w hw
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hw1 : w + 1 ≠ 0 := by
        intro h0
        apply hw.2
        exact eq_neg_of_add_eq_zero_left h0
      refine ⟨N * (w + 1)⁻¹, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact mul_ne_zero hN (inv_ne_zero hw1)
        · intro heq
          have h1 : (w + 1)⁻¹ = 1 := by
            have heq' : N * (w + 1)⁻¹ = N * 1 := by simpa using heq
            exact mul_left_cancel₀ hN heq'
          have h2 : w + 1 = 1 := inv_eq_one.mp h1
          apply hw.1
          linear_combination h2
      · field_simp [hN, hw1]
        ring
    · intro a ha
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hrew : N - a = a * (N * a⁻¹ - 1) := by
        field_simp [ha.1]
      rw [hrew, leg_zmod_mul]
      have hsq := leg_zmod_sq_eq_one (p := p) ha.1
      calc (legendreSym p (a.val : ℤ) : ℝ) *
            ((legendreSym p (a.val : ℤ) : ℝ) * (legendreSym p ((N * a⁻¹ - 1).val : ℤ) : ℝ))
          = (legendreSym p (a.val : ℤ) : ℝ) ^ 2 * (legendreSym p ((N * a⁻¹ - 1).val : ℤ) : ℝ) := by
            ring
        _ = (legendreSym p ((N * a⁻¹ - 1).val : ℤ) : ℝ) := by rw [hsq, one_mul]
  rw [hbij]
  have hneg1_ne : (-1 : ZMod p) ≠ 0 := by
    intro h0
    have h1 : (1 : ZMod p) = 0 := by linear_combination -h0
    exact one_ne_zero h1
  have hsplit :
      ∑ w : ZMod p, (legendreSym p (w.val : ℤ) : ℝ) =
        ∑ w ∈ T, (legendreSym p (w.val : ℤ) : ℝ) +
          (legendreSym p ((0 : ZMod p).val : ℤ) : ℝ) +
          (legendreSym p ((-1 : ZMod p).val : ℤ) : ℝ) := by
    have hmem0 : (0 : ZMod p) ∉ T := by simp [T]
    have hmem1 : (-1 : ZMod p) ∉ T := by simp [T]
    have hsub : Finset.univ = insert (-1 : ZMod p) (insert (0 : ZMod p) T) := by
      ext w
      simp only [T, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      tauto
    rw [hsub, Finset.sum_insert (by simp [hmem1, hneg1_ne]), Finset.sum_insert hmem0]
    ring
  have hall := sum_leg_all (p := p) hp2
  have h0 : (legendreSym p ((0 : ZMod p).val : ℤ) : ℝ) = 0 := leg_zmod_eq_zero rfl
  have hm1 : (legendreSym p ((-1 : ZMod p).val : ℤ) : ℝ) = (legendreSym p (-1) : ℝ) := by
    simpa using leg_zmod_cast_int (p := p) (-1 : ℤ)
  linarith

private lemma card_diag_all {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {c1 c2 : ℕ} (hc1 : ¬ (p ∣ c1)) (hc2 : ¬ (p ∣ c2)) {a : ZMod p} (ha : a ≠ 0) :
    (((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
      (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 = a)).card : ℝ) =
      (p : ℝ) - (legendreSym p (-((c1 * c2 : ℕ) : ℤ)) : ℝ) := by
  have hc1z : (c1 : ZMod p) ≠ 0 := by
    intro h0; exact hc1 ((ZMod.natCast_eq_zero_iff c1 p).mp h0)
  have hc2z : (c2 : ZMod p) ≠ 0 := by
    intro h0; exact hc2 ((ZMod.natCast_eq_zero_iff c2 p).mp h0)
  have hfiber :
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
        (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 = a)).card =
      ∑ w : ZMod p,
        (((Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = (c1 : ZMod p)⁻¹ * w)).card *
         ((Finset.univ : Finset (ZMod p)).filter (fun v => v ^ 2 = (c2 : ZMod p)⁻¹ * (a - w))).card) := by
    let F := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
      (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 = a)
    have hmap := Finset.card_eq_sum_card_fiberwise
      (s := F) (t := (Finset.univ : Finset (ZMod p)))
      (f := fun uv => (c1 : ZMod p) * uv.1 ^ 2)
      (by intro uv _; exact Finset.mem_univ _)
    rw [hmap]
    refine Finset.sum_congr rfl ?_
    intro w _
    let A := (Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = (c1 : ZMod p)⁻¹ * w)
    let B := (Finset.univ : Finset (ZMod p)).filter (fun v => v ^ 2 = (c2 : ZMod p)⁻¹ * (a - w))
    rw [← Finset.card_product]
    congr 1
    ext ⟨u, v⟩
    simp only [F, A, B, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨heq, hw⟩
      constructor
      · field_simp [hc1z]; linear_combination hw
      · field_simp [hc2z]; linear_combination heq - hw
    · rintro ⟨hu, hv⟩
      have hw : (c1 : ZMod p) * u ^ 2 = w := by
        calc (c1 : ZMod p) * u ^ 2 = (c1 : ZMod p) * ((c1 : ZMod p)⁻¹ * w) := by rw [hu]
          _ = w := by field_simp [hc1z]
      have hv' : (c2 : ZMod p) * v ^ 2 = a - w := by
        calc (c2 : ZMod p) * v ^ 2 = (c2 : ZMod p) * ((c2 : ZMod p)⁻¹ * (a - w)) := by rw [hv]
          _ = a - w := by field_simp [hc2z]
      exact ⟨by linear_combination hw + hv', hw⟩
  rw [hfiber]
  push_cast
  simp_rw [card_sq_eq hp2, leg_zmod_mul, leg_zmod_inv, leg_zmod_cast_nat]
  have hsum1 : ∑ w : ZMod p, (legendreSym p (w.val : ℤ) : ℝ) = 0 := sum_leg_all hp2
  have hsum2 : ∑ w : ZMod p, (legendreSym p ((a - w).val : ℤ) : ℝ) = 0 := by
    have heq : ∑ w : ZMod p, (legendreSym p ((a - w).val : ℤ) : ℝ) =
        ∑ w : ZMod p, (legendreSym p (w.val : ℤ) : ℝ) := by
      exact Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun _ => rfl)
    rw [heq, hsum1]
  have hjac : ∑ w : ZMod p,
      (legendreSym p (w.val : ℤ) : ℝ) * (legendreSym p ((a - w).val : ℤ) : ℝ) =
      -(legendreSym p (-1) : ℝ) := sum_jacobsthal hp2 ha
  have hexp :
      ∑ w : ZMod p,
        (1 + (legendreSym p (c1 : ℤ) : ℝ) * (legendreSym p (w.val : ℤ) : ℝ)) *
        (1 + (legendreSym p (c2 : ℤ) : ℝ) * (legendreSym p ((a - w).val : ℤ) : ℝ)) =
      (p : ℝ) +
        (legendreSym p (c1 : ℤ) : ℝ) * ∑ w : ZMod p, (legendreSym p (w.val : ℤ) : ℝ) +
        (legendreSym p (c2 : ℤ) : ℝ) * ∑ w : ZMod p, (legendreSym p ((a - w).val : ℤ) : ℝ) +
        (legendreSym p (c1 : ℤ) : ℝ) * (legendreSym p (c2 : ℤ) : ℝ) *
          ∑ w : ZMod p, (legendreSym p (w.val : ℤ) : ℝ) * (legendreSym p ((a - w).val : ℤ) : ℝ) := by
    have hpt : ∀ w : ZMod p,
        (1 + (legendreSym p (c1 : ℤ) : ℝ) * (legendreSym p (w.val : ℤ) : ℝ)) *
        (1 + (legendreSym p (c2 : ℤ) : ℝ) * (legendreSym p ((a - w).val : ℤ) : ℝ)) =
        1 + (legendreSym p (c1 : ℤ) : ℝ) * (legendreSym p (w.val : ℤ) : ℝ) +
        (legendreSym p (c2 : ℤ) : ℝ) * (legendreSym p ((a - w).val : ℤ) : ℝ) +
        (legendreSym p (c1 : ℤ) : ℝ) * (legendreSym p (c2 : ℤ) : ℝ) *
          ((legendreSym p (w.val : ℤ) : ℝ) * (legendreSym p ((a - w).val : ℤ) : ℝ)) := by
      intro w; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [ZMod.card]
  rw [hexp, hsum1, hsum2, hjac]
  have hnegD :
      (legendreSym p (-((c1 : ℤ) * (c2 : ℤ))) : ℝ) =
        (legendreSym p (-1) : ℝ) * (legendreSym p (c1 : ℤ) : ℝ) * (legendreSym p (c2 : ℤ) : ℝ) := by
    have h : -((c1 : ℤ) * (c2 : ℤ)) = (-1 : ℤ) * (c1 : ℤ) * (c2 : ℤ) := by ring
    rw [h, legendreSym.mul, legendreSym.mul]
    push_cast
    rfl
  rw [hnegD]
  ring

private lemma part1_good {c1 c2 p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hD : ¬ (p ∣ c1 * c2)) :
    let D : ℕ := c1 * c2
    let leg : ℤ → ℝ := fun x => (legendreSym p x : ℝ)
    let χ : ℝ := leg (-(D : ℤ))
    let tp : ℝ := -leg (c2 : ℤ) / ((p : ℝ) - 1 - χ)
    let sols : ZMod p → ℕ := fun a =>
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
        uv.1 ≠ 0 ∧ (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 = a)).card
    let tot : ℕ :=
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
        uv.1 ≠ 0 ∧ (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 ≠ 0)).card
    0 < tot ∧
    ∀ a : ZMod p, a ≠ 0 →
      (sols a : ℝ) / (tot : ℝ) = (1 + tp * leg (a.val : ℤ)) / ((p : ℝ) - 1) := by
  intro D leg χ tp sols tot
  have hc1 : ¬ (p ∣ c1) := fun h => hD (dvd_mul_of_dvd_left h c2)
  have hc2 : ¬ (p ∣ c2) := fun h => hD (dvd_mul_of_dvd_right h c1)
  have hc2z : (c2 : ZMod p) ≠ 0 := by
    intro h0; exact hc2 ((ZMod.natCast_eq_zero_iff c2 p).mp h0)
  have hp3 : 3 ≤ p := by
    have hp := (Fact.out : p.Prime).two_le
    omega
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  have hχ_pm : χ = 1 ∨ χ = -1 := by
    apply leg_zmod_int_eq_one_or_neg_one
    intro hd
    apply hD
    have h1 : (p : ℤ) ∣ (D : ℤ) := by
      have : (p : ℤ) ∣ -(-(D : ℤ)) := dvd_neg.mpr hd
      simpa using this
    exact_mod_cast h1
  have hden_pos : (0 : ℝ) < (p : ℝ) - 1 - χ := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    rcases hχ_pm with h | h <;> linarith
  have hsols_eq : ∀ a : ZMod p, a ≠ 0 →
      (sols a : ℝ) = ((p : ℝ) - 1 - χ) - leg (c2 : ℤ) * leg (a.val : ℤ) := by
    intro a ha
    let Pall := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
      (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 = a)
    let P0 := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
      uv.1 = 0 ∧ (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 = a)
    let Pne := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
      uv.1 ≠ 0 ∧ (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 = a)
    have hcard_add : Pne.card + P0.card = Pall.card := by
      have hdisj : Disjoint Pne P0 := by
        rw [Finset.disjoint_left]
        intro uv h1 h2
        simp only [Pne, P0, Finset.mem_filter] at h1 h2
        exact h1.2.1 h2.2.1
      have hunion : Pne ∪ P0 = Pall := by
        ext uv
        simp only [Pne, P0, Pall, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcard_P0 : P0.card =
        ((Finset.univ : Finset (ZMod p)).filter (fun v => v ^ 2 = (c2 : ZMod p)⁻¹ * a)).card := by
      refine Finset.card_bij (fun uv _ => uv.2) ?_ ?_ ?_
      · intro uv huv
        simp only [P0, Finset.mem_filter, Finset.mem_univ, true_and] at huv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (c2 : ZMod p) * uv.2 ^ 2 = a := by simpa [huv.1] using huv.2
        field_simp [hc2z]; linear_combination h1
      · intro uv1 huv1 uv2 huv2 heq
        simp only [P0, Finset.mem_filter, Finset.mem_univ, true_and] at huv1 huv2
        apply Prod.ext
        · rw [huv1.1, huv2.1]
        · exact heq
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨(0, v), ?_, rfl⟩
        simp only [P0, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsq0 : (c1 : ZMod p) * (0 : ZMod p) ^ 2 + (c2 : ZMod p) * v ^ 2 = a := by
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
          calc (c2 : ZMod p) * v ^ 2 = (c2 : ZMod p) * ((c2 : ZMod p)⁻¹ * a) := by rw [hv]
            _ = a := by field_simp [hc2z]
        exact hsq0
    have hcard_R : (Pne.card : ℝ) + (P0.card : ℝ) = (Pall.card : ℝ) := by
      exact_mod_cast hcard_add
    have hPall := card_diag_all (p := p) hp2 hc1 hc2 ha
    have hP0R : (P0.card : ℝ) = 1 + leg (c2 : ℤ) * leg (a.val : ℤ) := by
      rw [hcard_P0, card_sq_eq hp2, leg_zmod_mul, leg_zmod_inv, leg_zmod_cast_nat]
    change (Pne.card : ℝ) = ((p : ℝ) - 1 - χ) - leg (c2 : ℤ) * leg (a.val : ℤ)
    linarith
  have htot_eq : (tot : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) - 1 - χ) := by
    have hfib : tot = ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, sols a := by
      let T := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
        uv.1 ≠ 0 ∧ (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 ≠ 0)
      have hmap := Finset.card_eq_sum_card_fiberwise
        (s := T) (t := (Finset.univ : Finset (ZMod p)).erase 0)
        (f := fun uv => (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2)
        (by
          intro uv huv
          simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and] at huv
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
          exact huv.2)
      change T.card = _
      rw [hmap]
      refine Finset.sum_congr rfl ?_
      intro a ha
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha
      congr 1
      ext uv
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.symm ▸ ha⟩, h2⟩
    rw [hfib]
    push_cast
    have hcong :
        ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, (sols a : ℝ) =
        ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          (((p : ℝ) - 1 - χ) - leg (c2 : ℤ) * leg (a.val : ℤ)) := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      exact hsols_eq a (Finset.mem_erase.mp ha).1
    rw [hcong, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hcard_er : ((Finset.univ : Finset (ZMod p)).erase 0).card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have hsum_er : ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, leg (a.val : ℤ) = 0 := by
      have h1 := sum_leg_all (p := p) hp2
      have h2 := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
        (fun a => leg (a.val : ℤ)) (Finset.mem_univ (0 : ZMod p))
      have h0 : leg ((0 : ZMod p).val : ℤ) = 0 := leg_zmod_eq_zero rfl
      linarith
    rw [hcard_er, hsum_er]
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
    push_cast [hp1]
    ring
  have htot_pos : 0 < tot := by
    have hR : (0 : ℝ) < (tot : ℝ) := by
      rw [htot_eq]; exact mul_pos hp1_pos hden_pos
    exact_mod_cast hR
  refine ⟨htot_pos, ?_⟩
  intro a ha
  rw [hsols_eq a ha, htot_eq]
  dsimp only [tp]
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hp1_pos
  have hden_ne : (p : ℝ) - 1 - χ ≠ 0 := ne_of_gt hden_pos
  field_simp [hp1_ne, hden_ne]
  ring

private lemma part1_bad_c2 {c1 c2 p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hcop : Nat.Coprime c1 c2) (hc2 : p ∣ c2) :
    let leg : ℤ → ℝ := fun x => (legendreSym p x : ℝ)
    let sols : ZMod p → ℕ := fun a =>
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
        uv.1 ≠ 0 ∧ (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 = a)).card
    let tot : ℕ :=
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
        uv.1 ≠ 0 ∧ (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 ≠ 0)).card
    0 < tot ∧
    ∀ a : ZMod p, a ≠ 0 →
      (sols a : ℝ) / (tot : ℝ) = (1 + leg (c1 : ℤ) * leg (a.val : ℤ)) / ((p : ℝ) - 1) := by
  intro leg sols tot
  have hc2z : (c2 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c2 p).mpr hc2
  have hc1 : ¬ (p ∣ c1) := by
    intro h
    have hd : p ∣ Nat.gcd c1 c2 := Nat.dvd_gcd h hc2
    rw [hcop.gcd_eq_one] at hd
    exact (Fact.out : p.Prime).not_dvd_one hd
  have hc1z : (c1 : ZMod p) ≠ 0 := by
    intro h0; exact hc1 ((ZMod.natCast_eq_zero_iff c1 p).mp h0)
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  have htot_eq : tot = (p - 1) * p := by
    have hset : (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
        uv.1 ≠ 0 ∧ (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 ≠ 0) =
        ((Finset.univ : Finset (ZMod p)).erase 0) ×ˢ (Finset.univ : Finset (ZMod p)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
        true_and, and_true, hc2z, zero_mul, add_zero]
      constructor
      · exact And.left
      · intro hu
        exact ⟨hu, mul_ne_zero hc1z (pow_ne_zero 2 hu)⟩
    change ((Finset.univ : Finset (ZMod p × ZMod p)).filter _).card = _
    rw [hset, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  have htot_pos : 0 < tot := by
    rw [htot_eq]; exact Nat.mul_pos (by omega) (by omega)
  refine ⟨htot_pos, ?_⟩
  intro a ha
  have hsols_eq : sols a =
      ((Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = (c1 : ZMod p)⁻¹ * a)).card * p := by
    have hset : (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
        uv.1 ≠ 0 ∧ (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 = a) =
        ((Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = (c1 : ZMod p)⁻¹ * a)) ×ˢ
          (Finset.univ : Finset (ZMod p)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true,
        hc2z, zero_mul, add_zero]
      constructor
      · rintro ⟨_, heq⟩
        field_simp [hc1z]; linear_combination heq
      · intro hu
        have heq : (c1 : ZMod p) * u ^ 2 = a := by
          calc (c1 : ZMod p) * u ^ 2 = (c1 : ZMod p) * ((c1 : ZMod p)⁻¹ * a) := by rw [hu]
            _ = a := by field_simp [hc1z]
        refine ⟨?_, heq⟩
        intro hu0
        rw [hu0] at heq
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at heq
        exact ha heq.symm
    change ((Finset.univ : Finset (ZMod p × ZMod p)).filter _).card = _
    rw [hset, Finset.card_product, Finset.card_univ, ZMod.card]
  rw [hsols_eq, htot_eq]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  push_cast [hp1]
  rw [card_sq_eq hp2, leg_zmod_mul, leg_zmod_inv, leg_zmod_cast_nat]
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hp1_pos
  dsimp only [leg]
  field_simp [hp_ne, hp1_ne]

private lemma part1_bad_c1 {c1 c2 p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hcop : Nat.Coprime c1 c2) (hc1 : p ∣ c1) :
    let leg : ℤ → ℝ := fun x => (legendreSym p x : ℝ)
    let sols : ZMod p → ℕ := fun a =>
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
        uv.1 ≠ 0 ∧ (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 = a)).card
    let tot : ℕ :=
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
        uv.1 ≠ 0 ∧ (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 ≠ 0)).card
    0 < tot ∧
    ∀ a : ZMod p, a ≠ 0 →
      (sols a : ℝ) / (tot : ℝ) = (1 + leg (c2 : ℤ) * leg (a.val : ℤ)) / ((p : ℝ) - 1) := by
  intro leg sols tot
  have hc1z : (c1 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c1 p).mpr hc1
  have hc2 : ¬ (p ∣ c2) := by
    intro h
    have hd : p ∣ Nat.gcd c1 c2 := Nat.dvd_gcd hc1 h
    rw [hcop.gcd_eq_one] at hd
    exact (Fact.out : p.Prime).not_dvd_one hd
  have hc2z : (c2 : ZMod p) ≠ 0 := by
    intro h0; exact hc2 ((ZMod.natCast_eq_zero_iff c2 p).mp h0)
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  have htot_eq : tot = (p - 1) * (p - 1) := by
    have hset : (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
        uv.1 ≠ 0 ∧ (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 ≠ 0) =
        ((Finset.univ : Finset (ZMod p)).erase 0) ×ˢ ((Finset.univ : Finset (ZMod p)).erase 0) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
        true_and, and_true, hc1z, zero_mul, zero_add]
      constructor
      · rintro ⟨hu, hv⟩
        refine ⟨hu, ?_⟩
        intro hv0
        apply hv
        simp [hv0]
      · rintro ⟨hu, hv⟩
        exact ⟨hu, mul_ne_zero hc2z (pow_ne_zero 2 hv)⟩
    change ((Finset.univ : Finset (ZMod p × ZMod p)).filter _).card = _
    rw [hset, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  have htot_pos : 0 < tot := by
    rw [htot_eq]; exact Nat.mul_pos (by omega) (by omega)
  refine ⟨htot_pos, ?_⟩
  intro a ha
  have hsols_eq : sols a =
      (p - 1) * ((Finset.univ : Finset (ZMod p)).filter (fun v => v ^ 2 = (c2 : ZMod p)⁻¹ * a)).card := by
    have hset : (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
        uv.1 ≠ 0 ∧ (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 = a) =
        ((Finset.univ : Finset (ZMod p)).erase 0) ×ˢ
          ((Finset.univ : Finset (ZMod p)).filter (fun v => v ^ 2 = (c2 : ZMod p)⁻¹ * a)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
        true_and, and_true, hc1z, zero_mul, zero_add]
      constructor
      · rintro ⟨hu, heq⟩
        exact ⟨hu, by field_simp [hc2z]; linear_combination heq⟩
      · rintro ⟨hu, hv⟩
        refine ⟨hu, ?_⟩
        calc (c2 : ZMod p) * v ^ 2 = (c2 : ZMod p) * ((c2 : ZMod p)⁻¹ * a) := by rw [hv]
          _ = a := by field_simp [hc2z]
    change ((Finset.univ : Finset (ZMod p × ZMod p)).filter _).card = _
    rw [hset, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  rw [hsols_eq, htot_eq]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  push_cast [hp1]
  rw [card_sq_eq hp2, leg_zmod_mul, leg_zmod_inv, leg_zmod_cast_nat]
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hp1_pos
  dsimp only [leg]
  field_simp [hp1_ne]

theorem Conjectures.Goldbach.RoughDiagonalFormLocalSingularSeries : (by
  classical
  exact
    (∀ (c1 c2 p : ℕ) [Fact p.Prime], 0 < c1 → 0 < c2 → Nat.Coprime c1 c2 → p ≠ 2 →
      let D : ℕ := c1 * c2
      let leg : ℤ → ℝ := fun x => (legendreSym p x : ℝ)
      let χ : ℝ := leg (-(D : ℤ))
      let tp : ℝ :=
        if ¬ (p ∣ D) then -leg (c2 : ℤ) / ((p : ℝ) - 1 - χ)
        else if p ∣ c2 then leg (c1 : ℤ)
        else leg (c2 : ℤ)
      let sols : ZMod p → ℕ := fun a =>
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
          uv.1 ≠ 0 ∧ (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 = a)).card
      let tot : ℕ :=
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uv =>
          uv.1 ≠ 0 ∧ (c1 : ZMod p) * uv.1 ^ 2 + (c2 : ZMod p) * uv.2 ^ 2 ≠ 0)).card
      0 < tot ∧
      ∀ a : ZMod p, a ≠ 0 →
        (sols a : ℝ) / (tot : ℝ) = (1 + tp * leg (a.val : ℤ)) / ((p : ℝ) - 1)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      let leg : ℤ → ℝ := fun x => (legendreSym p x : ℝ)
      let law : ℝ → ZMod p → ℝ := fun t a =>
        if a = 0 then 0 else (1 + t * leg (a.val : ℤ)) / ((p : ℝ) - 1)
      let Gp : ℝ → ℝ → ZMod p → ℝ := fun t s N =>
        (p : ℝ) * ∑ a : ZMod p, law t a * law s (N - a)
      (∀ t s : ℝ, ∀ N : ZMod p,
        Gp t s N =
          if N = 0 then (p : ℝ) * (1 + t * s * leg (-1)) / ((p : ℝ) - 1)
          else (p : ℝ) * ((p : ℝ) - 2 - (t + s) * leg (N.val : ℤ) - t * s * leg (-1)) /
            ((p : ℝ) - 1) ^ 2) ∧
      (∀ t : ℝ, |t| ≤ 1 → (5 ≤ p ∨ |t| < 1) → ∀ N : ZMod p, 0 < Gp t 0 N) ∧
      (p = 3 → ∀ t : ℝ, |t| = 1 → ∀ N : ZMod p,
        (Gp t 0 N = 0 ↔ N ≠ 0 ∧ leg (N.val : ℤ) = t)) ∧
      (∀ t : ℝ, |t| < 1 → ∀ N : ZMod p, 0 < Gp t t N) ∧
      (∀ t : ℝ, |t| = 1 → (0 < Gp t t 0 ↔ p % 4 = 1)) ∧
      (∀ t : ℝ, |t| = 1 → 7 ≤ p → ∀ N : ZMod p, N ≠ 0 → 0 < Gp t t N) ∧
      (∀ t : ℝ, |t| = 1 → (p = 3 ∨ p = 5) → ∀ N : ZMod p, N ≠ 0 →
        (0 < Gp t t N ↔ leg (N.val : ℤ) = -t))) ∧
    (let ch18LP : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop :=
      fun m r s u v ge t0 de ze eta xMin =>
        0 < r ∧ xMin ≤ 1 ∧
        0 < ge - eta ∧
        0 < t0 - ge - r ∧
        0 < (1 / 4 : ℝ) - r - eta ∧
        0 < (1 / 4 : ℝ) - t0 ∧
        0 < (1 / 2 : ℝ) - t0 - eta ∧
        0 < (1 / 2 : ℝ) - (u + v) / 2 - m * ge - (9 / 2 : ℝ) * r - eta ∧
        0 < u - (1 / 2 : ℝ) ∧
        0 < 1 - u - v ∧
        0 < de / 2 - eta ∧
        0 < (u - (1 / 2 : ℝ)) - (de + r + ze) ∧
        0 < v / 2 - (2 * de + ge) ∧
        0 < (u - (1 / 2 : ℝ)) - (9 / 2 : ℝ) * (de + r + ze) - r - eta ∧
        0 < u - (11 / 2 : ℝ) * (de + ze) - (15 / 2 : ℝ) * r - eta ∧
        0 < (1 / 4 : ℝ) - (9 / 2 : ℝ) * (de + r + ze) - r - ge - eta ∧
        0 < t0 - (ge + de + 2 * r + ze) ∧
        0 < (1 / 2 : ℝ) - 3 * t0 - 2 * r - eta ∧
        0 < ze ∧
        0 < xMin * r - s ∧
        0 < eta - 3 * s
     (∃ u v ge t0 de ze eta xMin : ℝ, ch18LP 3 (1 / 198) (1 / 199) u v ge t0 de ze eta xMin) ∧
     (∀ r s u v ge t0 de ze eta xMin : ℝ, ch18LP 3 r s u v ge t0 de ze eta xMin → s < (1 / 197 : ℝ)) ∧
     (∃ u v ge t0 de ze eta xMin : ℝ, ch18LP 2 (1 / 186) (1 / 187) u v ge t0 de ze eta xMin) ∧
     (∀ r s u v ge t0 de ze eta xMin : ℝ, ch18LP 2 r s u v ge t0 de ze eta xMin → s < (1 / 185 : ℝ)))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro c1 c2 p _ _ _ hcop hp2
    dsimp only
    by_cases hD : ¬ (p ∣ c1 * c2)
    · rw [if_pos hD]
      exact part1_good hp2 hD
    · push Not at hD
      rw [if_neg (not_not.mpr hD)]
      by_cases hc2 : p ∣ c2
      · rw [if_pos hc2]
        exact part1_bad_c2 hp2 hcop hc2
      · rw [if_neg hc2]
        have hc1 : p ∣ c1 := ((Fact.out : p.Prime).dvd_mul.mp hD).resolve_right hc2
        exact part1_bad_c1 hp2 hcop hc1
  · intro p _ hp2
    dsimp only
    let leg : ℤ → ℝ := fun x => (legendreSym p x : ℝ)
    let law : ℝ → ZMod p → ℝ := fun t a =>
      if a = 0 then 0 else (1 + t * leg (a.val : ℤ)) / ((p : ℝ) - 1)
    let Gp : ℝ → ℝ → ZMod p → ℝ := fun t s N =>
      (p : ℝ) * ∑ a : ZMod p, law t a * law s (N - a)
    have hp3 : 3 ≤ p := by
      have := (Fact.out : p.Prime).two_le
      omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hp1_pos
    have hleg_m1_pm : leg (-1) = 1 ∨ leg (-1) = -1 := by
      apply leg_zmod_int_eq_one_or_neg_one
      intro hd
      have h1 : (p : ℤ) ∣ 1 := by simpa using dvd_neg.mpr hd
      exact (Fact.out : p.Prime).not_dvd_one (by exact_mod_cast h1)
    have hleg_m1_iff : leg (-1) = 1 ↔ p % 4 = 1 := by
      have h := legendreSym.at_neg_one (p := p) hp2
      change (legendreSym p (-1) : ℝ) = 1 ↔ p % 4 = 1
      have h1 : legendreSym p (-1) = 1 ↔ p % 4 = 1 := by
        rw [h]
        have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
        have hm4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hm4 with h4 | h4
        · rw [ZMod.χ₄_nat_one_mod_four h4]; simp [h4]
        · rw [ZMod.χ₄_nat_three_mod_four h4]; simp [h4]
      constructor
      · intro hR
        exact h1.mp (by exact_mod_cast hR)
      · intro hm
        have := h1.mpr hm
        exact_mod_cast this
    have hGp_eq : ∀ t s : ℝ, ∀ N : ZMod p,
        Gp t s N =
          if N = 0 then (p : ℝ) * (1 + t * s * leg (-1)) / ((p : ℝ) - 1)
          else (p : ℝ) * ((p : ℝ) - 2 - (t + s) * leg (N.val : ℤ) - t * s * leg (-1)) /
            ((p : ℝ) - 1) ^ 2 := by
      intro t s N
      by_cases hN : N = 0
      · subst hN
        rw [if_pos rfl]
        have hsum :
            ∑ a : ZMod p, law t a * law s (0 - a) =
              ∑ a : ZMod p,
                ((if a = 0 then (0 : ℝ) else 1) +
                  (t + s) * 0 +
                  t * leg (a.val : ℤ) +
                  s * leg ((-a).val : ℤ) +
                  t * s * (leg (a.val : ℤ) * leg ((-a).val : ℤ))) / ((p : ℝ) - 1) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro a _
          by_cases ha : a = 0
          · subst ha
            simp [law, leg, leg_zmod_eq_zero]
          · have hna : -a ≠ 0 := neg_ne_zero.mpr ha
            simp only [law, ha, hna, ite_false, zero_sub]
            field_simp [hp1_ne]
            ring
        have hsum2 :
            ∑ a : ZMod p, law t a * law s (0 - a) =
              (∑ a : ZMod p,
                ((if a = 0 then (0 : ℝ) else 1) +
                  t * leg (a.val : ℤ) +
                  s * leg ((-a).val : ℤ) +
                  t * s * (leg (a.val : ℤ) * leg ((-a).val : ℤ)))) / ((p : ℝ) - 1) ^ 2 := by
          rw [hsum, ← Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro a _; ring
        have hcnt : ∑ a : ZMod p, (if a = 0 then (0 : ℝ) else 1) = (p : ℝ) - 1 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
            mul_one]
          have hc : ((Finset.univ : Finset (ZMod p)).filter (fun a => a ≠ 0)).card = p - 1 := by
            rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              ZMod.card]
          rw [hc]
          have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
          push_cast [hp1]
          ring
        have hs1 : ∑ a : ZMod p, leg (a.val : ℤ) = 0 := sum_leg_all hp2
        have hs2 : ∑ a : ZMod p, leg ((-a).val : ℤ) = 0 := by
          have heq : ∑ a : ZMod p, leg ((-a).val : ℤ) = ∑ a : ZMod p, leg (a.val : ℤ) :=
            Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun _ => rfl)
          rw [heq, hs1]
        have hs3 : ∑ a : ZMod p, leg (a.val : ℤ) * leg ((-a).val : ℤ) =
            ((p : ℝ) - 1) * leg (-1) := sum_leg_mul_neg
        dsimp only [Gp]
        rw [hsum2]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hcnt, hs1, hs2, hs3]
        field_simp [hp1_ne]
        ring
      · rw [if_neg hN]
        have hterm : ∀ a : ZMod p,
            law t a * law s (N - a) =
              ((if a = 0 ∨ a = N then (0 : ℝ) else 1) +
                t * (if a = N then 0 else leg (a.val : ℤ)) +
                s * (if a = 0 then 0 else leg ((N - a).val : ℤ)) +
                t * s * (leg (a.val : ℤ) * leg ((N - a).val : ℤ))) / ((p : ℝ) - 1) ^ 2 := by
          intro a
          by_cases ha0 : a = 0
          · subst ha0
            have hN0 : N ≠ 0 := hN
            simp [law, leg, hN0.symm, leg_zmod_eq_zero]
          · by_cases haN : a = N
            · subst haN
              simp [law, leg, ha0, leg_zmod_eq_zero]
            · have hna : N - a ≠ 0 := sub_ne_zero.mpr (Ne.symm haN)
              have hor : ¬ (a = 0 ∨ a = N) := by tauto
              simp only [law, ha0, haN, hna, hor, ite_false, or_self]
              field_simp [hp1_ne]
              ring
        dsimp only [Gp]
        simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hcnt : ∑ a : ZMod p, (if a = 0 ∨ a = N then (0 : ℝ) else 1) = (p : ℝ) - 2 := by
          have hsub : (Finset.univ : Finset (ZMod p)).filter (fun a => ¬ (a = 0 ∨ a = N)) =
              ((Finset.univ : Finset (ZMod p)).erase 0).erase N := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
            tauto
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
            mul_one, hsub,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hN, Finset.mem_univ N⟩),
            Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
          have hp2' : 2 ≤ p := by omega
          have hsub_cast : ((p - 1 - 1 : ℕ) : ℝ) = (p : ℝ) - 2 := by
            have : p - 1 - 1 = p - 2 := by omega
            rw [this]
            push_cast [hp2']
            ring
          rw [hsub_cast]
        have hs1 : ∑ a : ZMod p, (if a = N then (0 : ℝ) else leg (a.val : ℤ)) =
            -leg (N.val : ℤ) := by
          have hall := sum_leg_all (p := p) hp2
          have hsplit : ∑ a : ZMod p, leg (a.val : ℤ) =
              leg (N.val : ℤ) + ∑ a : ZMod p, (if a = N then (0 : ℝ) else leg (a.val : ℤ)) := by
            have hpt : ∀ a : ZMod p, leg (a.val : ℤ) =
                (if a = N then leg (N.val : ℤ) else 0) +
                (if a = N then 0 else leg (a.val : ℤ)) := by
              intro a; by_cases h : a = N
              · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, add_zero]
              · rw [ite_eq_right h, ite_eq_right h, zero_add]
            have hsum_add : ∑ a : ZMod p, leg (a.val : ℤ) =
                ∑ a : ZMod p, (if a = N then leg (N.val : ℤ) else 0) +
                ∑ a : ZMod p, (if a = N then 0 else leg (a.val : ℤ)) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl (fun a _ => hpt a)
            rw [hsum_add, Finset.sum_ite_eq' Finset.univ N (fun _ => leg (N.val : ℤ))]
            rw [ite_eq_left (Finset.mem_univ N)]
          linarith
        have hs2 : ∑ a : ZMod p, (if a = 0 then (0 : ℝ) else leg ((N - a).val : ℤ)) =
            -leg (N.val : ℤ) := by
          have hall : ∑ a : ZMod p, leg ((N - a).val : ℤ) = 0 := by
            have heq : ∑ a : ZMod p, leg ((N - a).val : ℤ) = ∑ a : ZMod p, leg (a.val : ℤ) :=
              Fintype.sum_equiv (Equiv.subLeft N) _ _ (fun _ => rfl)
            rw [heq, sum_leg_all hp2]
          have hsplit : ∑ a : ZMod p, leg ((N - a).val : ℤ) =
              leg (N.val : ℤ) +
                ∑ a : ZMod p, (if a = 0 then (0 : ℝ) else leg ((N - a).val : ℤ)) := by
            have hpt : ∀ a : ZMod p, leg ((N - a).val : ℤ) =
                (if a = 0 then leg (N.val : ℤ) else 0) +
                (if a = 0 then 0 else leg ((N - a).val : ℤ)) := by
              intro a; by_cases h : a = 0
              · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, add_zero, sub_zero]
              · rw [ite_eq_right h, ite_eq_right h, zero_add]
            have hsum_add : ∑ a : ZMod p, leg ((N - a).val : ℤ) =
                ∑ a : ZMod p, (if a = 0 then leg (N.val : ℤ) else 0) +
                ∑ a : ZMod p, (if a = 0 then 0 else leg ((N - a).val : ℤ)) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl (fun a _ => hpt a)
            rw [hsum_add, Finset.sum_ite_eq' Finset.univ (0 : ZMod p) (fun _ => leg (N.val : ℤ))]
            rw [ite_eq_left (Finset.mem_univ (0 : ZMod p))]
          linarith
        have hs3 : ∑ a : ZMod p, leg (a.val : ℤ) * leg ((N - a).val : ℤ) = -leg (-1) :=
          sum_jacobsthal hp2 hN
        rw [hcnt, hs1, hs2, hs3]
        ring
    refine ⟨hGp_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht hcond N
      change 0 < Gp t 0 N
      rw [hGp_eq t 0 N]
      by_cases hN : N = 0
      · rw [if_pos hN]
        have : (0 : ℝ) < (p : ℝ) * (1 + t * 0 * leg (-1)) / ((p : ℝ) - 1) := by
          apply div_pos _ hp1_pos
          linarith
        exact this
      · rw [if_neg hN]
        apply div_pos _ (pow_pos hp1_pos 2)
        apply mul_pos hp_pos
        have hlam : leg (N.val : ℤ) = 1 ∨ leg (N.val : ℤ) = -1 :=
          leg_zmod_eq_one_or_neg_one (p := p) hN
        have htle : |t * leg (N.val : ℤ)| = |t| := by
          rw [abs_mul]
          rcases hlam with h | h <;> rw [h] <;> simp
        have hbound : t * leg (N.val : ℤ) ≤ |t| := by
          calc t * leg (N.val : ℤ) ≤ |t * leg (N.val : ℤ)| := le_abs_self _
            _ = |t| := htle
        rcases hcond with hp5 | htl
        · have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
          linarith
        · have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          linarith
    · intro hp3' t ht N
      change Gp t 0 N = 0 ↔ _
      rw [hGp_eq t 0 N]
      have hp3R : (p : ℝ) = 3 := by exact_mod_cast hp3'
      by_cases hN : N = 0
      · rw [if_pos hN]
        simp only [hN, ne_eq, not_true_eq_false, false_and, iff_false]
        rw [hp3R]
        norm_num
      · rw [if_neg hN]
        simp only [hN, ne_eq, not_false_eq_true, true_and]
        have hden : ((p : ℝ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hp1_ne
        have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
        constructor
        · intro h0
          have hnum : (p : ℝ) - 2 - (t + 0) * leg (N.val : ℤ) - t * 0 * leg (-1) = 0 := by
            have := (div_eq_zero_iff.mp h0).resolve_right hden
            exact (mul_eq_zero.mp this).resolve_left hp_ne
          have hprod : t * leg (N.val : ℤ) = 1 := by linarith
          have ht_sq : t ^ 2 = 1 := by
            have := sq_abs t
            rw [ht] at this
            linarith
          have hmul : leg (N.val : ℤ) = t := by
            calc leg (N.val : ℤ) = t ^ 2 * leg (N.val : ℤ) := by rw [ht_sq, one_mul]
              _ = t * (t * leg (N.val : ℤ)) := by ring
              _ = t := by rw [hprod, mul_one]
          exact hmul
        · intro heq
          have heq' : leg (N.val : ℤ) = t := heq
          have ht_sq : t ^ 2 = 1 := by
            have := sq_abs t
            rw [ht] at this
            linarith
          rw [heq', hp3R]
          have : 3 - 2 - (t + 0) * t - t * 0 * leg (-1) = 1 - t ^ 2 := by ring
          rw [this, ht_sq]
          norm_num
    · intro t ht N
      change 0 < Gp t t N
      rw [hGp_eq t t N]
      have ht_sq : t ^ 2 < 1 := by
        have := sq_abs t
        have habs : |t| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ ht (abs_nonneg t) (by norm_num)
        linarith
      by_cases hN : N = 0
      · rw [if_pos hN]
        apply div_pos _ hp1_pos
        apply mul_pos hp_pos
        rcases hleg_m1_pm with h | h <;> rw [h] <;> nlinarith
      · rw [if_neg hN]
        apply div_pos _ (pow_pos hp1_pos 2)
        apply mul_pos hp_pos
        have hlam : leg (N.val : ℤ) = 1 ∨ leg (N.val : ℤ) = -1 :=
          leg_zmod_eq_one_or_neg_one (p := p) hN
        have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have hterm1 : (t + t) * leg (N.val : ℤ) ≤ 2 * |t| := by
          have : (t + t) * leg (N.val : ℤ) = 2 * (t * leg (N.val : ℤ)) := by ring
          rw [this]
          have hle : t * leg (N.val : ℤ) ≤ |t| := by
            calc t * leg (N.val : ℤ) ≤ |t * leg (N.val : ℤ)| := le_abs_self _
              _ = |t| := by rw [abs_mul]; rcases hlam with h | h <;> rw [h] <;> simp
          linarith
        have hterm2 : t * t * leg (-1) ≤ t ^ 2 := by
          rcases hleg_m1_pm with h | h <;> rw [h] <;> nlinarith
        have hquad : 2 * |t| + t ^ 2 ≥ 0 := by
          have : t ^ 2 ≥ 0 := sq_nonneg t
          have : |t| ≥ 0 := abs_nonneg t
          linarith
        have hlt1 : 1 - t ^ 2 > 0 := by linarith
        have hp_minus : (p : ℝ) - 2 ≥ 1 := by linarith
        have hneg_lt : 2 * |t| + t ^ 2 < 3 := by
          nlinarith [abs_nonneg t]
        rcases hleg_m1_pm with hm | hm
        · rw [hm]
          have hp5R : (5 : ℝ) ≤ (p : ℝ) := by
            have h4 : p % 4 = 1 := hleg_m1_iff.mp hm
            have : 5 ≤ p := by omega
            exact_mod_cast this
          have h2 : (t + 1) ^ 2 < 4 := by
            have := abs_lt.mp ht; nlinarith
          have h3 : (1 - t) ^ 2 < 4 := by
            have := abs_lt.mp ht; nlinarith
          rcases hlam with hl | hl <;> rw [hl] <;> nlinarith
        · rw [hm]
          have h2 : (t - 1) ^ 2 ≥ 0 := sq_nonneg (t - 1)
          have h3 : (t + 1) ^ 2 ≥ 0 := sq_nonneg (t + 1)
          rcases hlam with hl | hl <;> rw [hl] <;> nlinarith
    · intro t ht
      change 0 < Gp t t 0 ↔ _
      rw [hGp_eq t t 0, ite_eq_left rfl]
      have ht_sq : t ^ 2 = 1 := by
        have := sq_abs t; rw [ht] at this; linarith
      have hrew : t * t * leg (-1) = leg (-1) := by
        calc t * t * leg (-1) = t ^ 2 * leg (-1) := by ring
          _ = leg (-1) := by rw [ht_sq, one_mul]
      rw [hrew, ← hleg_m1_iff]
      constructor
      · intro hpos
        have hnum : 0 < 1 + leg (-1) := by
          have h1 : 0 < (p : ℝ) * (1 + leg (-1)) := by
            exact (div_pos_iff_of_pos_right hp1_pos).mp hpos
          exact pos_of_mul_pos_right h1 (le_of_lt hp_pos)
        rcases hleg_m1_pm with h | h
        · exact h
        · linarith
      · intro h1
        rw [h1]
        apply div_pos _ hp1_pos
        linarith
    · intro t ht hp7 N hN
      change 0 < Gp t t N
      rw [hGp_eq t t N, ite_eq_right hN]
      have ht_sq : t ^ 2 = 1 := by
        have := sq_abs t; rw [ht] at this; linarith
      have hlam : leg (N.val : ℤ) = 1 ∨ leg (N.val : ℤ) = -1 :=
          leg_zmod_eq_one_or_neg_one (p := p) hN
      have hp7R : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
      have htle : t * leg (N.val : ℤ) ≤ 1 := by
        calc t * leg (N.val : ℤ) ≤ |t * leg (N.val : ℤ)| := le_abs_self _
          _ = 1 := by rw [abs_mul, ht]; rcases hlam with h | h <;> rw [h] <;> simp
      apply div_pos _ (pow_pos hp1_pos 2)
      apply mul_pos hp_pos
      rcases hleg_m1_pm with hm | hm <;> rw [hm]
      · nlinarith
      · nlinarith
    · intro t ht hp35 N hN
      change 0 < Gp t t N ↔ _
      rw [hGp_eq t t N, ite_eq_right hN]
      have ht_sq : t ^ 2 = 1 := by
        have := sq_abs t; rw [ht] at this; linarith
      have hlam : leg (N.val : ℤ) = 1 ∨ leg (N.val : ℤ) = -1 :=
          leg_zmod_eq_one_or_neg_one (p := p) hN
      have ht_pm : t = 1 ∨ t = -1 := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ht
      have hiff_num :
          0 < (p : ℝ) * ((p : ℝ) - 2 - (t + t) * leg (N.val : ℤ) - t * t * leg (-1)) /
            ((p : ℝ) - 1) ^ 2 ↔
          0 < (p : ℝ) - 2 - 2 * t * leg (N.val : ℤ) - leg (-1) := by
        rw [div_pos_iff_of_pos_right (pow_pos hp1_pos 2)]
        have heq : (p : ℝ) - 2 - (t + t) * leg (N.val : ℤ) - t * t * leg (-1) =
            (p : ℝ) - 2 - 2 * t * leg (N.val : ℤ) - leg (-1) := by
          calc (p : ℝ) - 2 - (t + t) * leg (N.val : ℤ) - t * t * leg (-1)
              = (p : ℝ) - 2 - 2 * t * leg (N.val : ℤ) - t ^ 2 * leg (-1) := by ring
            _ = (p : ℝ) - 2 - 2 * t * leg (N.val : ℤ) - leg (-1) := by rw [ht_sq, one_mul]
        rw [heq]
        constructor
        · intro h; exact pos_of_mul_pos_right h (le_of_lt hp_pos)
        · intro h; exact mul_pos hp_pos h
      rw [hiff_num]
      rcases hp35 with hp3' | hp5'
      · have hp3R : (p : ℝ) = 3 := by exact_mod_cast hp3'
        have hm1 : leg (-1) = -1 := by
          rcases hleg_m1_pm with h | h
          · have := hleg_m1_iff.mp h; omega
          · exact h
        rw [hp3R, hm1]
        have hl' : leg (N.val : ℤ) = 1 ∨ leg (N.val : ℤ) = -1 := hlam
        change _ ↔ leg (N.val : ℤ) = -t
        rcases ht_pm with rfl | rfl <;> rcases hl' with hl | hl <;> rw [hl] <;> norm_num
      · have hp5R : (p : ℝ) = 5 := by exact_mod_cast hp5'
        have hm1 : leg (-1) = 1 := hleg_m1_iff.mpr (by omega)
        rw [hp5R, hm1]
        have hl' : leg (N.val : ℤ) = 1 ∨ leg (N.val : ℤ) = -1 := hlam
        change _ ↔ leg (N.val : ℤ) = -t
        rcases ht_pm with rfl | rfl <;> rcases hl' with hl | hl <;> rw [hl] <;> norm_num
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨680357 / 1000000, 152393 / 1000000, 15224 / 1000000, 158225 / 1000000,
        30449 / 1000000, 75 / 1000000, 15150 / 1000000, 996 / 1000, ?_⟩
      norm_num
    · intro r s u v ge t0 de ze eta xMin h
      rcases h with ⟨hr, hx, h1, _h2, _h3, _h4, _h5, h6, _h7, _h8, h9, _h10, h11, h12,
        _h13, _h14, _h15, _h16, h17, h18, h19⟩
      have hrs : 0 < r - s := by linarith [mul_le_of_le_one_left (le_of_lt hr) hx]
      linarith
    · refine ⟨692063 / 1000000, 162282 / 1000000, 16211 / 1000000, 157679 / 1000000,
        32423 / 1000000, 84 / 1000000, 16127 / 1000000, 995 / 1000, ?_⟩
      norm_num
    · intro r s u v ge t0 de ze eta xMin h
      rcases h with ⟨hr, hx, h1, _h2, _h3, _h4, _h5, h6, _h7, _h8, h9, _h10, h11, h12,
        _h13, _h14, _h15, _h16, h17, h18, h19⟩
      have hrs : 0 < r - s := by linarith [mul_le_of_le_one_left (le_of_lt hr) hx]
      linarith
