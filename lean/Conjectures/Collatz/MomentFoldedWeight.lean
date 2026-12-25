import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

private lemma geom_sum_mul_c (z : ℂ) (m : ℕ) :
    (∑ r ∈ Finset.range m, z ^ r) * (z - 1) = z ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring

private lemma exp_zmod_eq (m : ℕ) [NeZero m] (a : ZMod m) (r : ℕ) (h : (r : ZMod m) = a) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (m : ℂ)) =
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (m : ℂ)) := by
  have hmod : a.val = r % m := by
    rw [← h, ZMod.val_natCast]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hdiv : (r : ℂ) = ((r / m : ℕ) : ℂ) * (m : ℂ) + ((r % m : ℕ) : ℂ) := by
    have := (Nat.div_add_mod r m).symm
    have hcast : (r : ℂ) = ((m * (r / m) + r % m : ℕ) : ℂ) := by exact_mod_cast this
    push_cast at hcast
    linear_combination hcast
  rw [hmod]
  have hdiff : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (m : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((r % m : ℕ) : ℂ) / (m : ℂ) +
      ((r / m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hdiv]
    field_simp [hm0]
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma exp_zmod_add (m : ℕ) [NeZero m] (a b : ZMod m) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a + b).val : ℂ) / (m : ℂ)) =
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (m : ℂ)) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (m : ℂ)) := by
  have h := exp_zmod_eq m (a + b) (a.val + b.val) (by simp)
  rw [h, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma exp_zmod_pow (m : ℕ) [NeZero m] (a : ZMod m) (r : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (m : ℂ)) ^ r =
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * (r : ZMod m)).val : ℂ) / (m : ℂ)) := by
  rw [← Complex.exp_nat_mul]
  have h := exp_zmod_eq m (a * (r : ZMod m)) (a.val * r) (by simp)
  rw [h]
  congr 1
  push_cast
  ring

private lemma norm_exp_zmod (m r : ℕ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (m : ℂ))‖ = 1 := by
  have hrew : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (m : ℂ) =
      ((2 * Real.pi * (r : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

private lemma conj_exp_zmod (m : ℕ) [NeZero m] (a : ZMod m) :
    starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (m : ℂ))) =
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-a).val : ℂ) / (m : ℂ)) := by
  have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (m : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-a).val : ℂ) / (m : ℂ)) = 1 := by
    rw [← exp_zmod_add, add_neg_cancel, ZMod.val_zero]
    simp
  have h2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (m : ℂ)) *
      starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (m : ℂ))) = 1 := by
    rw [Complex.mul_conj', norm_exp_zmod]
    simp
  have hne : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (m : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

private lemma sum_exp_zmod (m : ℕ) [NeZero m] (d : ZMod m) :
    ∑ k : ZMod m, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d * k).val : ℂ) / (m : ℂ)) =
    if d = 0 then (m : ℂ) else 0 := by
  split_ifs with hd
  · subst hd
    simp [ZMod.card]
  · let z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d.val : ℂ) / (m : ℂ))
    have hz_ne : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨t, ht⟩
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (d.val : ℂ) / (m : ℂ) = (t : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc 2 * (Real.pi : ℂ) * Complex.I * ((d.val : ℂ) / (m : ℂ))
            = 2 * (Real.pi : ℂ) * Complex.I * (d.val : ℂ) / (m : ℂ) := by ring
          _ = (t : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := ht
          _ = 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) := by ring
      have hR : (d.val : ℝ) / (m : ℝ) = (t : ℝ) := by
        apply Complex.ofReal_injective
        push_cast
        exact hdiv
      have hdpos : 0 < d.val := Nat.pos_of_ne_zero (fun h0 => hd ((ZMod.val_eq_zero d).mp h0))
      have hdlt : d.val < m := d.val_lt
      have h0lt : (0 : ℝ) < (t : ℝ) := by
        rw [← hR]; exact div_pos (by exact_mod_cast hdpos) hmpos
      have hlt1 : (t : ℝ) < 1 := by
        rw [← hR, div_lt_one hmpos]; exact_mod_cast hdlt
      have ht1 : (0 : ℤ) < t := by exact_mod_cast h0lt
      have ht2 : t < 1 := by exact_mod_cast hlt1
      omega
    have hzm : z ^ m = 1 := by
      dsimp only [z]
      rw [exp_zmod_pow, ZMod.natCast_self, mul_zero, ZMod.val_zero]
      simp
    have hsum_eq : ∑ k : ZMod m, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d * k).val : ℂ) / (m : ℂ)) =
        ∑ r ∈ Finset.range m, z ^ r := by
      apply Finset.sum_bij (fun k _ => k.val)
      · intro k _; exact Finset.mem_range.mpr k.val_lt
      · intro k1 _ k2 _ h; exact ZMod.val_injective m h
      · intro r hr
        refine ⟨(r : ZMod m), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
      · intro k _
        dsimp only [z]
        rw [exp_zmod_pow, ZMod.natCast_zmod_val]
    rw [hsum_eq]
    have hg := geom_sum_mul_c z m
    rw [hzm, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hz_ne)

private lemma parseval_zmod (m : ℕ) [NeZero m] (w : ZMod m → ℝ) :
    (∑ k : ZMod m, ‖∑ i : ZMod m, (w i : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i * k).val : ℂ) / (m : ℂ))‖ ^ 2 / (m : ℝ)) =
    ∑ i : ZMod m, (w i) ^ 2 := by
  let S : ZMod m → ℂ := fun k =>
    ∑ i : ZMod m, (w i : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i * k).val : ℂ) / (m : ℂ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hterm : ∀ k : ZMod m, ((‖S k‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : ZMod m, ∑ j : ZMod m,
        (w i : ℂ) * (w j : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((i - j) * k).val : ℂ) / (m : ℂ)) := by
    intro k
    have hmul : ((‖S k‖ ^ 2 : ℝ) : ℂ) = S k * starRingEnd ℂ (S k) := by
      rw [Complex.mul_conj']; push_cast; rfl
    rw [hmul]
    dsimp only [S]
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, Complex.conj_ofReal, conj_exp_zmod m (j * k)]
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i * k).val : ℂ) / (m : ℂ)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(j * k)).val : ℂ) / (m : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((i - j) * k).val : ℂ) / (m : ℂ)) := by
      rw [← exp_zmod_add]
      have : i * k + -(j * k) = (i - j) * k := by ring
      rw [this]
    calc (w i : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i * k).val : ℂ) / (m : ℂ)) *
          ((w j : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(j * k)).val : ℂ) / (m : ℂ)))
        = (w i : ℂ) * (w j : ℂ) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i * k).val : ℂ) / (m : ℂ)) *
             Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(j * k)).val : ℂ) / (m : ℂ))) := by ring
      _ = (w i : ℂ) * (w j : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((i - j) * k).val : ℂ) / (m : ℂ)) := by
          rw [hexp]
  have hnorm_sum : (∑ k : ZMod m, ((‖S k‖ ^ 2 : ℝ) : ℂ)) = (m : ℂ) * ∑ i : ZMod m, (w i : ℂ) ^ 2 := by
    simp_rw [hterm]
    rw [Finset.sum_comm]
    calc ∑ i : ZMod m, ∑ k : ZMod m, ∑ j : ZMod m,
            (w i : ℂ) * (w j : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((i - j) * k).val : ℂ) / (m : ℂ))
        = ∑ i : ZMod m, ∑ j : ZMod m, ∑ k : ZMod m,
            (w i : ℂ) * (w j : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((i - j) * k).val : ℂ) / (m : ℂ)) := by
            apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      _ = ∑ i : ZMod m, ∑ j : ZMod m,
            (w i : ℂ) * (w j : ℂ) * (if i - j = 0 then (m : ℂ) else 0) := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            rw [← Finset.mul_sum, sum_exp_zmod m (i - j)]
      _ = ∑ i : ZMod m, (m : ℂ) * (w i : ℂ) ^ 2 := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_eq_single i]
            · simp [sq]; ring
            · intro j _ hji
              have hne : i - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hji)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ i) h
      _ = (m : ℂ) * ∑ i : ZMod m, (w i : ℂ) ^ 2 := by rw [← Finset.mul_sum]
  have hR : (∑ k : ZMod m, ‖S k‖ ^ 2) = (m : ℝ) * ∑ i : ZMod m, (w i) ^ 2 := by
    apply Complex.ofReal_injective
    simpa using hnorm_sum
  change ∑ k : ZMod m, ‖S k‖ ^ 2 / (m : ℝ) = _
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hR, mul_comm (m : ℝ), mul_assoc, mul_inv_cancel₀ (ne_of_gt hm_pos), mul_one]

private lemma odd_vanish_zmod (n : ℕ) [NeZero n] [NeZero (2 * n)]
    (w : ZMod (2 * n) → ℝ) (hper : ∀ i, w (i + (n : ZMod (2 * n))) = w i)
    (k : ZMod (2 * n)) (hkodd : Odd k.val) :
    ‖∑ i : ZMod (2 * n), (w i : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i * k).val : ℂ) / ((2 * n : ℕ) : ℂ))‖ ^ 2 /
      ((2 * n : ℕ) : ℝ) = 0 := by
  let S : ℂ := ∑ i : ZMod (2 * n), (w i : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i * k).val : ℂ) / ((2 * n : ℕ) : ℂ))
  have hnk : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((n : ZMod (2 * n)) * k).val : ℂ) / ((2 * n : ℕ) : ℂ)) = -1 := by
    rw [exp_zmod_eq (2 * n) ((n : ZMod (2 * n)) * k) (n * k.val) (by simp)]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((n * k.val : ℕ) : ℂ) / ((2 * n : ℕ) : ℂ) =
        (k.val : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      push_cast
      field_simp [hn0]
    rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    exact hkodd.neg_one_pow
  let f : ZMod (2 * n) → ℂ := fun i => (w i : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i * k).val : ℂ) / ((2 * n : ℕ) : ℂ))
  have hf : ∀ i : ZMod (2 * n), f (i + (n : ZMod (2 * n))) = -f i := by
    intro i
    dsimp only [f]
    rw [hper i]
    have hmul : (i + (n : ZMod (2 * n))) * k = i * k + (n : ZMod (2 * n)) * k := by ring
    rw [hmul, exp_zmod_add, hnk]
    ring
  have hSneg : S = -S := by
    have h1 : ∑ i : ZMod (2 * n), f (i + (n : ZMod (2 * n))) = ∑ i : ZMod (2 * n), f i :=
      Fintype.sum_equiv (Equiv.addRight (n : ZMod (2 * n))) _ _ (fun _ => rfl)
    have h2 : ∑ i : ZMod (2 * n), f (i + (n : ZMod (2 * n))) = -∑ i : ZMod (2 * n), f i := by
      rw [Finset.sum_congr rfl (fun i _ => hf i), Finset.sum_neg_distrib]
    exact h1.symm.trans h2
  have hS0 : S = 0 := by
    have : (2 : ℂ) * S = 0 := by
      have h1 : S + S = S + -S := congrArg (fun z => S + z) hSneg
      rw [add_neg_cancel] at h1
      linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  change ‖S‖ ^ 2 / ((2 * n : ℕ) : ℝ) = 0
  rw [hS0]
  simp

private lemma cap_zmod (m : ℕ) [NeZero m] (w : ZMod m → ℝ) (hw : ∀ i, 0 ≤ w i) (k : ZMod m) :
    ‖∑ i : ZMod m, (w i : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i * k).val : ℂ) / (m : ℂ))‖ ^ 2 / (m : ℝ) ≤
    (∑ i : ZMod m, w i) ^ 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have htri : ‖∑ i : ZMod m, (w i : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i * k).val : ℂ) / (m : ℂ))‖ ≤ ∑ i : ZMod m, w i := by
    calc ‖∑ i : ZMod m, (w i : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i * k).val : ℂ) / (m : ℂ))‖
        ≤ ∑ i : ZMod m, ‖(w i : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i * k).val : ℂ) / (m : ℂ))‖ := norm_sum_le _ _
      _ = ∑ i : ZMod m, w i := by
          apply Finset.sum_congr rfl; intro i _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i), norm_exp_zmod, mul_one]
  have hsq : ‖∑ i : ZMod m, (w i : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i * k).val : ℂ) / (m : ℂ))‖ ^ 2 ≤
      (∑ i : ZMod m, w i) ^ 2 := by
    have hnn := norm_nonneg (∑ i : ZMod m, (w i : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i * k).val : ℂ) / (m : ℂ)))
    nlinarith
  exact div_le_div_of_nonneg_right hsq (le_of_lt hm_pos)

theorem Conjectures.Collatz.MomentFoldedWeight : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (w : ZMod (2 * n) → ℝ), (∀ i, 0 ≤ w i) →
      (∀ i, w (i + (n : ZMod (2 * n))) = w i) →
      let e : ℕ → ℕ → ℂ := fun d r => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (d : ℂ))
      let W : ZMod (2 * n) → ℝ := fun k =>
        ‖∑ i : ZMod (2 * n), (w i : ℂ) * e (2 * n) (i * k).val‖ ^ 2 / ((2 * n : ℕ) : ℝ)
      (∑ k, W k) = (∑ i, (w i) ^ 2) ∧
      (∀ k : ZMod (2 * n), Odd k.val → W k = 0) ∧
      ∀ k, W k ≤ (∑ i, w i) ^ 2 / ((2 * n : ℕ) : ℝ)) := by
  classical
  intro n hn w hw hper
  dsimp only
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  exact ⟨parseval_zmod (2 * n) w, odd_vanish_zmod n w hper, cap_zmod (2 * n) w hw⟩
