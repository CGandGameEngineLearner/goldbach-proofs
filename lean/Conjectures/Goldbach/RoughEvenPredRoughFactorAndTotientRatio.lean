import Mathlib

open scoped BigOperators

private lemma part1a :
  ∀ (K M : ℕ) (P : Fin K → Finset ℕ),
    (∀ i, (P i).Nonempty) → (∀ i, ∀ p ∈ P i, Nat.Prime p) →
    (∏ i : Fin K,
      (∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) ^ (-(M : ℤ)) *
        (∑ f : Fin M → {p // p ∈ P i}, ∏ r : Fin M, (1 : ℝ) / ((f r).val : ℝ))) = 1 := by
  intro K M P hne hprime
  have hterm : ∀ i : Fin K,
      (∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) ^ (-(M : ℤ)) *
        (∑ f : Fin M → {p // p ∈ P i}, ∏ r : Fin M, (1 : ℝ) / ((f r).val : ℝ)) = 1 := by
    intro i
    have hSpos : 0 < ∑ p ∈ P i, (1 : ℝ) / (p : ℝ) := by
      apply Finset.sum_pos
      · intro p hp
        have hp_prime := hprime i p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
        exact div_pos one_pos hp_pos
      · exact hne i
    have hsum : (∑ f : Fin M → {p // p ∈ P i}, ∏ r : Fin M, (1 : ℝ) / ((f r).val : ℝ))
          = (∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) ^ M := by
      induction M with
      | zero =>
          simp
      | succ M ih =>
          let α := {p // p ∈ P i}
          let e := Fin.consEquiv (fun _ : Fin (M + 1) => α)
          have hf : ∀ x : α × (Fin M → α),
              (∏ r : Fin (M + 1), (1 : ℝ) / (((e x) r).val : ℝ))
                = (1 : ℝ) / (x.1.val : ℝ) * (∏ r : Fin M, (1 : ℝ) / ((x.2 r).val : ℝ)) := by
            intro x
            rw [Fin.prod_univ_succ]
            simp [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
          calc
            (∑ f : Fin (M + 1) → α, ∏ r : Fin (M + 1), (1 : ℝ) / ((f r).val : ℝ))
              = ∑ x : α × (Fin M → α), ∏ r : Fin (M + 1), (1 : ℝ) / (((e x) r).val : ℝ) := by
                rw [← Equiv.sum_comp e (fun f : Fin (M + 1) → α =>
                  ∏ r : Fin (M + 1), (1 : ℝ) / ((f r).val : ℝ))]
            _ = ∑ x : α × (Fin M → α), (1 : ℝ) / (x.1.val : ℝ) *
                  (∏ r : Fin M, (1 : ℝ) / ((x.2 r).val : ℝ)) := by
                apply Finset.sum_congr rfl
                intro x hx
                exact hf x
            _ = ∑ a : α, ∑ g : Fin M → α, (1 : ℝ) / (a.val : ℝ) *
                  (∏ r : Fin M, (1 : ℝ) / ((g r).val : ℝ)) := by
                rw [Fintype.sum_prod_type]
            _ = (∑ a : α, (1 : ℝ) / (a.val : ℝ)) *
                  (∑ g : Fin M → α, ∏ r : Fin M, (1 : ℝ) / ((g r).val : ℝ)) := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro a ha
                rw [Finset.mul_sum]
            _ = (∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) *
                  (∑ g : Fin M → α, ∏ r : Fin M, (1 : ℝ) / ((g r).val : ℝ)) := by
                rw [Finset.sum_coe_sort (P i) (fun p => (1 : ℝ) / (p : ℝ))]
            _ = (∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) ^ (M + 1) := by
                rw [ih, pow_succ']
    rw [hsum]
    have hz : (∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) ^ (-(M : ℤ)) =
        ((∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) ^ M)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hz]
    exact inv_mul_cancel₀ (pow_ne_zero M (ne_of_gt hSpos))
  rw [Finset.prod_congr rfl (fun i _ => hterm i)]
  simp

private lemma part2a : ∀ h k : ℕ, 1 ≤ h → 1 ≤ k →
    Nat.totient h * Nat.totient k ≤ Nat.totient (h * k) := by
  intro h k _ _
  exact Nat.totient_super_multiplicative h k

private lemma part2b :
    ∀ h : ℕ, 1 ≤ h → Squarefree h →
      (1 : ℝ) / (Nat.totient h : ℝ) =
        (1 / (h : ℝ)) * ∏ p ∈ h.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
  intro h h1 hsq
  have hpos : 0 < h := by omega
  have hprod : (∏ p ∈ h.primeFactors, p) = h := Nat.prod_primeFactors_of_squarefree hsq
  have htot : Nat.totient h = ∏ p ∈ h.primeFactors, (p - 1) := by
    have ht := Nat.totient_eq_div_primeFactors_mul h
    rw [hprod, Nat.div_self hpos] at ht
    simpa using ht
  have hp2 : ∀ p ∈ h.primeFactors, 2 ≤ p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).two_le
  have htotR : (Nat.totient h : ℝ) = ∏ p ∈ h.primeFactors, ((p : ℝ) - 1) := by
    rw [htot]
    push_cast
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := (hp2 p hp).trans' (by omega)
    rw [Nat.cast_sub hp1]
    simp
  have hhR : (h : ℝ) = ∏ p ∈ h.primeFactors, (p : ℝ) := by
    calc
      (h : ℝ) = ((∏ p ∈ h.primeFactors, p : ℕ) : ℝ) := by rw [hprod]
      _ = ∏ p ∈ h.primeFactors, (p : ℝ) := by push_cast; rfl
  rw [htotR, hhR]
  have hne1 : ∀ p ∈ h.primeFactors, ((p : ℝ) - 1) ≠ 0 := by
    intro p hp
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2 p hp
    linarith
  have hne0 : ∀ p ∈ h.primeFactors, (p : ℝ) ≠ 0 := by
    intro p hp
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2 p hp
    linarith
  have hRHS : (1 / (∏ p ∈ h.primeFactors, (p : ℝ))) *
      ∏ p ∈ h.primeFactors, (1 + 1 / ((p : ℝ) - 1))
      = ∏ p ∈ h.primeFactors, (1 / ((p : ℝ) - 1)) := by
    have h1div : (1 / (∏ p ∈ h.primeFactors, (p : ℝ)))
        = ∏ p ∈ h.primeFactors, (1 / (p : ℝ)) := by
      rw [one_div, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      rw [one_div]
    rw [h1div, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpne1 : ((p : ℝ) - 1) ≠ 0 := hne1 p hp
    have hpn0 : (p : ℝ) ≠ 0 := hne0 p hp
    field_simp
    ring
  rw [hRHS]
  rw [one_div, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [one_div]


private lemma part3 :
    ∀ C x : ℕ, 1 ≤ C → 1 ≤ x →
      ((∑ v ∈ Finset.Icc 1 (C * x), (C * x) / v : ℕ) : ℝ) ≤
        ((C * x : ℕ) : ℝ) *
          ∑ v ∈ Finset.Icc 1 (C * x), ∑ r ∈ Finset.Icc 1 ((C * x) / v),
            (1 : ℝ) / ((v * r : ℕ) : ℝ) := by
  intro C x hC hx
  set n := C * x with hn_def
  have hnpos : 0 < n := Nat.mul_pos hC hx
  have hstep : ∀ v ∈ Finset.Icc 1 n,
      ((n / v : ℕ) : ℝ) ≤
        (n : ℝ) * ∑ r ∈ Finset.Icc 1 (n / v), (1 : ℝ) / ((v * r : ℕ) : ℝ) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    have hsum_ge : ∑ r ∈ Finset.Icc 1 (n / v), (1 : ℝ) ≤
        ∑ r ∈ Finset.Icc 1 (n / v), (n : ℝ) * (1 / ((v * r : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hrpos : 0 < r := by omega
      have hvrpos : 0 < v * r := Nat.mul_pos (by omega) hrpos
      have hvrle : v * r ≤ n := by
        have hrmul : v * r ≤ v * (n / v) := Nat.mul_le_mul_left v hr.2
        have hvdiv : v * (n / v) ≤ n := Nat.mul_div_le n v
        exact hrmul.trans hvdiv
      have hcastpos : (0 : ℝ) < ((v * r : ℕ) : ℝ) := by exact_mod_cast hvrpos
      have hcastle : ((v * r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hvrle
      have hge : (1 : ℝ) ≤ (n : ℝ) / ((v * r : ℕ) : ℝ) := by
        rw [le_div_iff₀ hcastpos]
        simpa using hcastle
      have hrew : (n : ℝ) * (1 / ((v * r : ℕ) : ℝ)) =
          (n : ℝ) / ((v * r : ℕ) : ℝ) := by
        field_simp
      rw [hrew]
      exact hge
    have hcard : (Finset.Icc 1 (n / v)).card = n / v := by simp
    calc
      ((n / v : ℕ) : ℝ) = ((Finset.Icc 1 (n / v)).card : ℝ) := by rw [hcard]
      _ = ∑ r ∈ Finset.Icc 1 (n / v), (1 : ℝ) := by simp
      _ ≤ ∑ r ∈ Finset.Icc 1 (n / v), (n : ℝ) * (1 / ((v * r : ℕ) : ℝ)) := hsum_ge
      _ = (n : ℝ) * ∑ r ∈ Finset.Icc 1 (n / v), (1 : ℝ) / ((v * r : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
  calc
    ((∑ v ∈ Finset.Icc 1 n, (n / v : ℕ) : ℕ) : ℝ)
      = ∑ v ∈ Finset.Icc 1 n, ((n / v : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ v ∈ Finset.Icc 1 n,
          (n : ℝ) * ∑ r ∈ Finset.Icc 1 (n / v), (1 : ℝ) / ((v * r : ℕ) : ℝ) :=
        Finset.sum_le_sum hstep
    _ = (n : ℝ) * ∑ v ∈ Finset.Icc 1 n,
          ∑ r ∈ Finset.Icc 1 (n / v), (1 : ℝ) / ((v * r : ℕ) : ℝ) := by
        rw [Finset.mul_sum]

private lemma part4a :
    ∀ F f : ℕ, 1 ≤ F → F < f → f ≤ 2 * F →
      (1 : ℝ) / (Nat.totient f : ℝ) <
        (1 / (F : ℝ)) * ((f : ℝ) / (Nat.totient f : ℝ)) := by
  intro F f hF hFf hf2F
  have hFpos : (0 : ℝ) < (F : ℝ) := by
    have : 0 < F := by omega
    exact_mod_cast this
  have hfpos : 0 < f := by omega
  have hφpos : (0 : ℝ) < (Nat.totient f : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hfpos
  have hFltf : (F : ℝ) < (f : ℝ) := by exact_mod_cast hFf
  have h1 : (1 : ℝ) < (f : ℝ) / (F : ℝ) := by
    rw [lt_div_iff₀ hFpos]
    simpa using hFltf
  have h2 : (1 : ℝ) * (1 / (Nat.totient f : ℝ)) <
      ((f : ℝ) / (F : ℝ)) * (1 / (Nat.totient f : ℝ)) :=
    mul_lt_mul_of_pos_right h1 (by positivity)
  calc
    (1 : ℝ) / (Nat.totient f : ℝ) = (1 : ℝ) * (1 / (Nat.totient f : ℝ)) := by ring
    _ < ((f : ℝ) / (F : ℝ)) * (1 / (Nat.totient f : ℝ)) := h2
    _ = (1 / (F : ℝ)) * ((f : ℝ) / (Nat.totient f : ℝ)) := by
      field_simp

private lemma part4b :
    ∀ (F : ℕ) (A : ℕ → ℝ), 1 ≤ F → (∀ f, 0 ≤ A f) →
      (∑ f ∈ Finset.Ioc F (2 * F), A f / (Nat.totient f : ℝ)) ≤
        (1 / (F : ℝ)) * ∑ f ∈ Finset.Ioc F (2 * F),
          ((f : ℝ) / (Nat.totient f : ℝ)) * A f := by
  intro F A hF hA
  have hpoint : ∀ f ∈ Finset.Ioc F (2 * F),
      A f / (Nat.totient f : ℝ) ≤
        (1 / (F : ℝ)) * (((f : ℝ) / (Nat.totient f : ℝ)) * A f) := by
    intro f hf
    rw [Finset.mem_Ioc] at hf
    have hlt := part4a F f hF hf.1 hf.2
    have h3 : A f * ((1 : ℝ) / (Nat.totient f : ℝ)) ≤
        A f * ((1 / (F : ℝ)) * ((f : ℝ) / (Nat.totient f : ℝ))) :=
      mul_le_mul_of_nonneg_left (le_of_lt hlt) (hA f)
    calc
      A f / (Nat.totient f : ℝ) = A f * ((1 : ℝ) / (Nat.totient f : ℝ)) := by
        rw [mul_one_div]
      _ ≤ A f * ((1 / (F : ℝ)) * ((f : ℝ) / (Nat.totient f : ℝ))) := h3
      _ = (1 / (F : ℝ)) * (((f : ℝ) / (Nat.totient f : ℝ)) * A f) := by ring
  calc
    ∑ f ∈ Finset.Ioc F (2 * F), A f / (Nat.totient f : ℝ) ≤
        ∑ f ∈ Finset.Ioc F (2 * F),
          (1 / (F : ℝ)) * (((f : ℝ) / (Nat.totient f : ℝ)) * A f) :=
      Finset.sum_le_sum hpoint
    _ = (1 / (F : ℝ)) * ∑ f ∈ Finset.Ioc F (2 * F),
          ((f : ℝ) / (Nat.totient f : ℝ)) * A f := by
      rw [Finset.mul_sum]

private lemma two_mul_tri (e : ℕ) : 2 * ((e + 1) * (e + 2) / 2) = (e + 1) * (e + 2) := by
  have h : Even ((e + 1) * (e + 2)) := by
    have hh := Nat.even_mul_succ_self (e + 1)
    simpa [Nat.add_assoc] using hh
  exact Nat.two_mul_div_two_of_even h

private lemma pairBox_card (e : ℕ) :
    (((Finset.range (e + 1) ×ˢ Finset.range (e + 1)).filter
      (fun q : ℕ × ℕ => q.1 + q.2 ≤ e))).card = (e + 1) * (e + 2) / 2 := by
  rw [Finset.card_filter, Finset.sum_product]
  have hinner : ∀ i ∈ Finset.range (e + 1),
      (∑ j ∈ Finset.range (e + 1), if i + j ≤ e then (1 : ℕ) else 0) = e - i + 1 := by
    intro i hi
    rw [← Finset.card_filter]
    have hfilt : (Finset.range (e + 1)).filter (fun j => i + j ≤ e) =
        Finset.range (e - i + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      have hi' : i < e + 1 := Finset.mem_range.mp hi
      omega
    rw [hfilt, Finset.card_range]
  rw [Finset.sum_congr rfl hinner]
  have hrefl : (∑ i ∈ Finset.range (e + 1), (e - i + 1)) =
      ∑ i ∈ Finset.range (e + 1), (i + 1) := by
    have h := Finset.sum_range_reflect (fun i => i + 1) (e + 1)
    simpa using h
  rw [hrefl]
  have hsplit : (∑ i ∈ Finset.range (e + 1), (i + 1 : ℕ)) =
      (∑ i ∈ Finset.range (e + 1), i) + (e + 1) := by
    rw [Finset.sum_add_distrib]
    simp
  rw [hsplit, Finset.sum_range_id]
  have hsub : (e + 1) - 1 = e := by omega
  rw [hsub]
  apply Nat.eq_div_of_mul_eq_right (by norm_num : (2 : ℕ) ≠ 0)
  rw [mul_add]
  have heven : 2 * ((e + 1) * e / 2) = (e + 1) * e := by
    have hh := Nat.even_mul_succ_self e
    have hm : (e + 1) * e = e * (e + 1) := by ring
    rw [hm]
    exact Nat.two_mul_div_two_of_even hh
  rw [heven]
  ring

private lemma succ_le_two_mul_pow_three (e : ℕ) : e + 2 ≤ 2 * 3 ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
      calc
        e + 1 + 2 = (e + 2) + 1 := by omega
        _ ≤ 2 * 3 ^ e + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 * 3 ^ e + 4 * 3 ^ e := by
            have h1 : 1 ≤ 3 ^ e := Nat.one_le_pow e 3 (by norm_num)
            omega
        _ = 2 * 3 ^ (e + 1) := by
            rw [pow_succ]
            ring

private lemma tri_le_three_pow (e : ℕ) : (e + 1) * (e + 2) / 2 ≤ 3 ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
      have hdiff : (e + 1 + 1) * (e + 1 + 2) / 2 =
          (e + 1) * (e + 2) / 2 + (e + 2) := by
        have h1 : ((e + 1) * (e + 2) / 2 + (e + 2)) * 2 =
            (e + 1 + 1) * (e + 1 + 2) := by
          rw [add_mul]
          rw [mul_comm ((e + 1) * (e + 2) / 2) 2, two_mul_tri e]
          rw [mul_comm (e + 2) 2]
          ring
        have h2 : (((e + 1 + 1) * (e + 1 + 2)) / 2) * 2 =
            (e + 1 + 1) * (e + 1 + 2) := by
          rw [mul_comm]
          exact two_mul_tri (e + 1)
        omega
      rw [hdiff]
      have h := succ_le_two_mul_pow_three e
      calc
        (e + 1) * (e + 2) / 2 + (e + 2)
            ≤ 3 ^ e + 2 * 3 ^ e := Nat.add_le_add ih h
        _ = 3 ^ (e + 1) := by
          rw [pow_succ]
          ring

private lemma part1b :
    (by classical exact
    ∀ W n : ℕ, 1 ≤ n →
      let cnt : ℕ := (((Nat.divisors n) ×ˢ (Nat.divisors n)).filter
        (fun t : ℕ × ℕ => t.1 * t.2 ∣ n ∧
          (∀ p : ℕ, Nat.Prime p → p ≤ W → ¬ p ∣ t.1 ∧ ¬ p ∣ t.2))).card
      cnt = ∏ p ∈ n.primeFactors.filter (fun p => W < p),
        ((padicValNat p n + 1) * (padicValNat p n + 2) / 2) ∧
      cnt ≤ 3 ^ (∑ p ∈ n.primeFactors.filter (fun p => W < p), padicValNat p n)) := by
  intro W n hn
  classical
  have hn0 : n ≠ 0 := by omega
  have hnpos : 0 < n := by omega
  let S : Finset ℕ := n.primeFactors.filter (fun p => W < p)
  let E : ℕ → Finset (ℕ × ℕ) := fun p =>
    (Finset.range (n.factorization p + 1) ×ˢ Finset.range (n.factorization p + 1)).filter
      (fun q => q.1 + q.2 ≤ n.factorization p)
  let X : Finset (ℕ × ℕ) :=
    ((Nat.divisors n) ×ˢ (Nat.divisors n)).filter
      (fun t => t.1 * t.2 ∣ n ∧
        (∀ p : ℕ, Nat.Prime p → p ≤ W → ¬ p ∣ t.1 ∧ ¬ p ∣ t.2))
  let Y : Finset ((p : ℕ) → p ∈ S → ℕ × ℕ) := S.pi E
  let expToNat : (ℕ →₀ ℕ) → ℕ := fun f => f.prod (fun p k => p ^ k)
  let mk : (∀ p, p ∈ S → ℕ) → ℕ →₀ ℕ := fun sel =>
    Finsupp.onFinset S (fun p => if hp : p ∈ S then sel p hp else 0) (by
      intro p hne
      by_contra hpS
      simp [hpS] at hne)
  have mk_apply_mem : ∀ (sel : ∀ p, p ∈ S → ℕ) (p : ℕ) (hp : p ∈ S),
      (mk sel) p = sel p hp := by
    intro sel p hp
    simp [mk, Finsupp.onFinset_apply, hp]
  have mk_apply_notmem : ∀ (sel : ∀ p, p ∈ S → ℕ) (p : ℕ), p ∉ S → (mk sel) p = 0 := by
    intro sel p hp
    simp [mk, Finsupp.onFinset_apply, hp]
  have mk_support_subset : ∀ (sel : ∀ p, p ∈ S → ℕ), (mk sel).support ⊆ S := by
    intro sel p hp
    by_contra hpS
    have hzero : (mk sel) p = 0 := mk_apply_notmem sel p hpS
    exact (Finsupp.mem_support_iff.mp hp) hzero
  have mk_prime : ∀ (sel : ∀ p, p ∈ S → ℕ) (p : ℕ) (hp : p ∈ (mk sel).support),
      Nat.Prime p := by
    intro sel p hp
    have hpS := mk_support_subset sel hp
    have hmem := Finset.mem_filter.mp hpS
    exact (Nat.mem_primeFactors.mp hmem.1).1
  have mk_fact : ∀ (sel : ∀ p, p ∈ S → ℕ),
      (expToNat (mk sel)).factorization = mk sel := by
    intro sel
    exact Nat.factorization_prod_pow_eq_self (mk_prime sel)
  let toF : (a : ℕ × ℕ) → a ∈ X → ((p : ℕ) → p ∈ S → ℕ × ℕ) :=
    fun a ha p hp => (a.1.factorization p, a.2.factorization p)
  let fromF : (g : (p : ℕ) → p ∈ S → ℕ × ℕ) → g ∈ Y → ℕ × ℕ :=
    fun g hg =>
      let aF := mk (fun p hp => (g p hp).1)
      let bF := mk (fun p hp => (g p hp).2)
      (expToNat aF, expToNat bF)
  have hi_mem : ∀ (a : ℕ × ℕ) (ha : a ∈ X), toF a ha ∈ Y := by
    intro a ha
    rw [Finset.mem_pi]
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have haX := ha
    simp only [X, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at haX
    obtain ⟨⟨⟨h1dvd, _⟩, ⟨h2dvd, _⟩⟩, habdiv, _⟩ := haX
    have h1ne : a.1 ≠ 0 := ne_zero_of_dvd_ne_zero hn0 h1dvd
    have h2ne : a.2 ≠ 0 := ne_zero_of_dvd_ne_zero hn0 h2dvd
    have hle : (a.1 * a.2).factorization ≤ n.factorization :=
      (Nat.factorization_le_iff_dvd (mul_ne_zero h1ne h2ne) hn0).mpr habdiv
    have hsum : a.1.factorization p + a.2.factorization p ≤ n.factorization p := by
      have h := (Finsupp.le_def.mp hle) p
      rw [Nat.factorization_mul h1ne h2ne] at h
      simpa using h
    dsimp only [toF]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · omega
    · omega
    · exact hsum
  have hj_mem : ∀ (g : (p : ℕ) → p ∈ S → ℕ × ℕ) (hg : g ∈ Y), fromF g hg ∈ X := by
    intro g hg
    let aF := mk (fun p hp => (g p hp).1)
    let bF := mk (fun p hp => (g p hp).2)
    let a := expToNat aF
    let b := expToNat bF
    have haF_fact : a.factorization = aF := mk_fact (fun p hp => (g p hp).1)
    have hbF_fact : b.factorization = bF := mk_fact (fun p hp => (g p hp).2)
    have hgE : ∀ p (hp : p ∈ S), (g p hp).1 + (g p hp).2 ≤ n.factorization p := by
      intro p hp
      have hmem := (Finset.mem_pi.mp hg) p hp
      simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem
      exact hmem.2
    have haF_le : aF ≤ n.factorization := by
      rw [Finsupp.le_def]
      intro p
      by_cases hp : p ∈ S
      · rw [mk_apply_mem _ p hp]
        have h := hgE p hp
        omega
      · rw [mk_apply_notmem _ p hp]
        exact Nat.zero_le _
    have hbF_le : bF ≤ n.factorization := by
      rw [Finsupp.le_def]
      intro p
      by_cases hp : p ∈ S
      · rw [mk_apply_mem _ p hp]
        have h := hgE p hp
        omega
      · rw [mk_apply_notmem _ p hp]
        exact Nat.zero_le _
    have ha_dvd : a ∣ n := by
      simpa [a, expToNat] using Nat.prod_pow_dvd_of_le_factorization (n := n) (f := aF) haF_le
    have hb_dvd : b ∣ n := by
      simpa [b, expToNat] using Nat.prod_pow_dvd_of_le_factorization (n := n) (f := bF) hbF_le
    have ha_ne : a ≠ 0 := ne_zero_of_dvd_ne_zero hn0 ha_dvd
    have hb_ne : b ≠ 0 := ne_zero_of_dvd_ne_zero hn0 hb_dvd
    have habF_le : aF + bF ≤ n.factorization := by
      rw [Finsupp.le_def]
      intro p
      by_cases hp : p ∈ S
      · rw [Finsupp.add_apply, mk_apply_mem _ p hp, mk_apply_mem _ p hp]
        exact hgE p hp
      · rw [Finsupp.add_apply, mk_apply_notmem _ p hp, mk_apply_notmem _ p hp]
        simp
    have hab_dvd : a * b ∣ n := by
      have hle : (a * b).factorization ≤ n.factorization := by
        rw [Nat.factorization_mul ha_ne hb_ne, haF_fact, hbF_fact]
        exact habF_le
      exact (Nat.factorization_le_iff_dvd (mul_ne_zero ha_ne hb_ne) hn0).mp hle
    have hrough : ∀ p : ℕ, Nat.Prime p → p ≤ W → ¬ p ∣ a ∧ ¬ p ∣ b := by
      intro p hp hpW
      have hpS : p ∉ S := by
        intro hpS'
        have hmem := Finset.mem_filter.mp hpS'
        have hW : W < p := hmem.2
        omega
      have ha0 : a.factorization p = 0 := by
        rw [haF_fact]
        exact mk_apply_notmem _ p hpS
      have hb0 : b.factorization p = 0 := by
        rw [hbF_fact]
        exact mk_apply_notmem _ p hpS
      constructor
      · intro hpa
        have h1 : 1 ≤ a.factorization p := (hp.dvd_iff_one_le_factorization ha_ne).mp hpa
        omega
      · intro hpb
        have h1 : 1 ≤ b.factorization p := (hp.dvd_iff_one_le_factorization hb_ne).mp hpb
        omega
    have hmemX : (a, b) ∈ X := by
      simp only [X, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨⟨ha_dvd, hn0⟩, ⟨hb_dvd, hn0⟩⟩, hab_dvd, hrough⟩
    simpa [fromF, a, b, aF, bF] using hmemX
  have hleft : ∀ (a : ℕ × ℕ) (ha : a ∈ X),
      fromF (toF a ha) (hi_mem a ha) = a := by
    intro a ha
    have haX := ha
    simp only [X, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at haX
    obtain ⟨⟨⟨h1dvd, _⟩, ⟨h2dvd, _⟩⟩, habdiv, hrough⟩ := haX
    have h1ne : a.1 ≠ 0 := ne_zero_of_dvd_ne_zero hn0 h1dvd
    have h2ne : a.2 ≠ 0 := ne_zero_of_dvd_ne_zero hn0 h2dvd
    let aF := mk (fun p hp => (toF a ha p hp).1)
    let bF := mk (fun p hp => (toF a ha p hp).2)
    have hzero_a : ∀ p, p ∉ S → a.1.factorization p = 0 := by
      intro p hpS
      by_cases hp_prime : Nat.Prime p
      · have hnotdvd : ¬ p ∣ a.1 := by
          intro hpa
          have hpn : p ∣ n := dvd_trans hpa h1dvd
          have hp_mem_n : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpn, hn0⟩
          by_cases hW : W < p
          · have : p ∈ S := Finset.mem_filter.mpr ⟨hp_mem_n, hW⟩
            exact hpS this
          · have hpW : p ≤ W := by omega
            exact (hrough p hp_prime hpW).1 hpa
        exact Nat.factorization_eq_zero_of_not_dvd hnotdvd
      · exact (Nat.factorization_eq_zero_iff a.1 p).mpr (Or.inl hp_prime)
    have hzero_b : ∀ p, p ∉ S → a.2.factorization p = 0 := by
      intro p hpS
      by_cases hp_prime : Nat.Prime p
      · have hnotdvd : ¬ p ∣ a.2 := by
          intro hpa
          have hpn : p ∣ n := dvd_trans hpa h2dvd
          have hp_mem_n : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpn, hn0⟩
          by_cases hW : W < p
          · have : p ∈ S := Finset.mem_filter.mpr ⟨hp_mem_n, hW⟩
            exact hpS this
          · have hpW : p ≤ W := by omega
            exact (hrough p hp_prime hpW).2 hpa
        exact Nat.factorization_eq_zero_of_not_dvd hnotdvd
      · exact (Nat.factorization_eq_zero_iff a.2 p).mpr (Or.inl hp_prime)
    have haF_eq : aF = a.1.factorization := by
      ext p
      by_cases hp : p ∈ S
      · rw [mk_apply_mem _ p hp]
      · rw [mk_apply_notmem _ p hp]
        exact (hzero_a p hp).symm
    have hbF_eq : bF = a.2.factorization := by
      ext p
      by_cases hp : p ∈ S
      · rw [mk_apply_mem _ p hp]
      · rw [mk_apply_notmem _ p hp]
        exact (hzero_b p hp).symm
    have hja : expToNat aF = a.1 := by
      calc
        expToNat aF = (a.1.factorization).prod (fun p k => p ^ k) := by
          rw [show aF = a.1.factorization from haF_eq]
        _ = a.1 := Nat.prod_factorization_pow_eq_self h1ne
    have hjb : expToNat bF = a.2 := by
      calc
        expToNat bF = (a.2.factorization).prod (fun p k => p ^ k) := by
          rw [show bF = a.2.factorization from hbF_eq]
        _ = a.2 := Nat.prod_factorization_pow_eq_self h2ne
    simp [fromF, aF, bF, hja, hjb]
  have hright : ∀ (g : (p : ℕ) → p ∈ S → ℕ × ℕ) (hg : g ∈ Y),
      toF (fromF g hg) (hj_mem g hg) = g := by
    intro g hg
    funext p hp
    let aF := mk (fun q hq => (g q hq).1)
    let bF := mk (fun q hq => (g q hq).2)
    have ha_eq : (expToNat aF).factorization = aF :=
      mk_fact (fun q hq => (g q hq).1)
    have hb_eq : (expToNat bF).factorization = bF :=
      mk_fact (fun q hq => (g q hq).2)
    have h1 : (fromF g hg).1.factorization p = (g p hp).1 := by
      change (expToNat aF).factorization p = (g p hp).1
      rw [ha_eq]
      exact mk_apply_mem _ p hp
    have h2 : (fromF g hg).2.factorization p = (g p hp).2 := by
      change (expToNat bF).factorization p = (g p hp).2
      rw [hb_eq]
      exact mk_apply_mem _ p hp
    simp only [toF]
    rw [h1, h2]
  have hXY : X.card = Y.card := by
    apply Finset.card_bij' toF fromF hi_mem hj_mem hleft hright
  have hcardY : Y.card = ∏ p ∈ S, ((n.factorization p + 1) * (n.factorization p + 2) / 2) := by
    rw [show Y = S.pi E from rfl, Finset.card_pi]
    apply Finset.prod_congr rfl
    intro p hp
    exact pairBox_card (n.factorization p)
  have hpadic : ∀ p ∈ S, n.factorization p = padicValNat p n := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hprime : Nat.Prime p := (Nat.mem_primeFactors.mp hp'.1).1
    rw [Nat.factorization_def n hprime, Nat.padicValNat_def]
  have hcnt_eq : X.card = ∏ p ∈ n.primeFactors.filter (fun p => W < p),
      ((padicValNat p n + 1) * (padicValNat p n + 2) / 2) := by
    rw [hXY, hcardY]
    apply Finset.prod_congr rfl
    intro p hp
    rw [hpadic p hp]
  have hcnt_le : X.card ≤ 3 ^ (∑ p ∈ n.primeFactors.filter (fun p => W < p),
      padicValNat p n) := by
    calc
      X.card = ∏ p ∈ S, ((padicValNat p n + 1) * (padicValNat p n + 2) / 2) := hcnt_eq
      _ ≤ ∏ p ∈ S, 3 ^ (padicValNat p n) := by
        apply Finset.prod_le_prod
        intro p hp
        exact tri_le_three_pow (padicValNat p n)
      _ = 3 ^ (∑ p ∈ S, padicValNat p n) := by
        rw [Finset.prod_pow_eq_pow_sum]
  dsimp only
  exact ⟨hcnt_eq, hcnt_le⟩

namespace Conjectures.Goldbach

theorem RoughEvenPredRoughFactorAndTotientRatio :
    (by
      classical
      exact
        ((∀ (K M : ℕ) (P : Fin K → Finset ℕ),
            (∀ i, (P i).Nonempty) → (∀ i, ∀ p ∈ P i, Nat.Prime p) →
            (∏ i : Fin K,
              (∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) ^ (-(M : ℤ)) *
                (∑ f : Fin M → {p // p ∈ P i}, ∏ r : Fin M, (1 : ℝ) / ((f r).val : ℝ))) = 1) ∧
          (∀ W n : ℕ, 1 ≤ n →
            let cnt : ℕ := (((Nat.divisors n) ×ˢ (Nat.divisors n)).filter
              (fun t => t.1 * t.2 ∣ n ∧
                (∀ p : ℕ, Nat.Prime p → p ≤ W → ¬ p ∣ t.1 ∧ ¬ p ∣ t.2))).card
            cnt = ∏ p ∈ n.primeFactors.filter (fun p => W < p),
              ((padicValNat p n + 1) * (padicValNat p n + 2) / 2) ∧
            cnt ≤ 3 ^ (∑ p ∈ n.primeFactors.filter (fun p => W < p), padicValNat p n))) ∧
        ((∀ h k : ℕ, 1 ≤ h → 1 ≤ k → Nat.totient h * Nat.totient k ≤ Nat.totient (h * k)) ∧
          (∀ h : ℕ, 1 ≤ h → Squarefree h →
            (1 : ℝ) / (Nat.totient h : ℝ) =
              (1 / (h : ℝ)) * ∏ p ∈ h.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)))) ∧
        (∀ C x : ℕ, 1 ≤ C → 1 ≤ x →
          ((∑ v ∈ Finset.Icc 1 (C * x), (C * x) / v : ℕ) : ℝ) ≤
            ((C * x : ℕ) : ℝ) *
              ∑ v ∈ Finset.Icc 1 (C * x), ∑ r ∈ Finset.Icc 1 ((C * x) / v),
                (1 : ℝ) / ((v * r : ℕ) : ℝ)) ∧
        ((∀ F f : ℕ, 1 ≤ F → F < f → f ≤ 2 * F →
            (1 : ℝ) / (Nat.totient f : ℝ) < (1 / (F : ℝ)) * ((f : ℝ) / (Nat.totient f : ℝ))) ∧
          (∀ (F : ℕ) (A : ℕ → ℝ), 1 ≤ F → (∀ f, 0 ≤ A f) →
            (∑ f ∈ Finset.Ioc F (2 * F), A f / (Nat.totient f : ℝ)) ≤
              (1 / (F : ℝ)) * ∑ f ∈ Finset.Ioc F (2 * F), ((f : ℝ) / (Nat.totient f : ℝ)) * A f))) := by
  exact ⟨⟨part1a, part1b⟩, ⟨part2a, part2b⟩, part3, ⟨part4a, part4b⟩⟩

end Conjectures.Goldbach
