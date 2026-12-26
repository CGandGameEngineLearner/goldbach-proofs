import Mathlib
import Conjectures.Bsd.ClosureHwPatchSplitCountUniform

/- Chebyshev prime-count input for the uniform patch constant:
the primorial bound `prod_{p <= n} p <= 4^n` (strong induction,
odd case via the central binomial coefficient) gives
`theta(x) <= (log 4) x`.  Patch primes with `shift = logp` lie
in `logp in [d-1, d+1]`, so their count is at most
`8 exp d / d` for `d >= 2`; the `shift = 2 logp` part adds at
most `2 exp d / d`.  Hence patch card `<= 10 exp d / d`, and by
the F24 count-to-uniform equivalence the patch sum is at most
`30 exp (d/2)` for `d >= 2`, and at most `30 exp (d/2)` for all
`d >= -1` using the F24 split bound below `2`.  So a uniform
patch constant `C = 30` exists unconditionally.  This is the
patch-mass input only; uniform Budgets itself is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open ClosureHwPatchSplitCountUniformAux

namespace ClosureHwPatchChebyshevUniformAux

lemma prime_dvd_choose {m p : ℕ} (hp : p.Prime)
    (hlo : m + 1 < p) (hhi : p ≤ 2 * m + 1) :
    p ∣ Nat.choose (2 * m + 1) m := by
  have hfact : Nat.choose (2 * m + 1) m * (Nat.factorial m * Nat.factorial (m + 1)) =
      Nat.factorial (2 * m + 1) := by
    have h := Nat.choose_mul_factorial_mul_factorial
      (show m ≤ 2 * m + 1 by omega)
    have heq : 2 * m + 1 - m = m + 1 := by omega
    rw [heq] at h
    linarith only [h]
  have hdvd : p ∣ Nat.factorial (2 * m + 1) :=
    (Nat.Prime.dvd_factorial hp).mpr hhi
  rw [← hfact] at hdvd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
  · exact h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h2
    · have := (Nat.Prime.dvd_factorial hp).mp h1
      omega
    · have := (Nat.Prime.dvd_factorial hp).mp h2
      omega

lemma choose_le_four_pow (m : ℕ) :
    Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have hsymm : Nat.choose (2 * m + 1) m =
      Nat.choose (2 * m + 1) (m + 1) := by
    rw [← Nat.choose_symm (show m ≤ 2 * m + 1 by omega)]
    congr 1
    omega
  have hsum : ∑ k ∈ Finset.range (2 * m + 2),
      Nat.choose (2 * m + 1) k = 2 ^ (2 * m + 1) := by
    rw [Nat.sum_range_choose]
  have hmem1 : m ∈ Finset.range (2 * m + 2) := by
    rw [Finset.mem_range]
    omega
  have hmem2 : m + 1 ∈ Finset.range (2 * m + 2) := by
    rw [Finset.mem_range]
    omega
  have hpair : Nat.choose (2 * m + 1) m +
      Nat.choose (2 * m + 1) (m + 1) ≤
      ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k := by
    have hmne : m ≠ m + 1 := by omega
    have hsub : ({m, m + 1} : Finset ℕ) ⊆
        Finset.range (2 * m + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmem1
      · exact hmem2
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => Nat.choose (2 * m + 1) k) hsub
      (fun x _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hmne] at h
    exact h
  rw [hsymm] at hpair
  have hpow : (2 : ℕ) ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, show (4 : ℕ) ^ m = 2 ^ (2 * m) by
      rw [pow_mul]
      norm_num]
    ring
  omega

lemma prime_dvd_prod_exists {a : ℕ} (ha : a.Prime) :
    ∀ s : Finset ℕ, a ∣ ∏ p ∈ s, p → ∃ q ∈ s, a ∣ q := by
  intro s
  induction s using Finset.induction with
  | empty =>
    intro h
    simp only [Finset.prod_empty] at h
    have hle := Nat.le_of_dvd one_pos h
    have h2 := ha.two_le
    omega
  | insert b s hb ih =>
    intro h
    rw [Finset.prod_insert hb] at h
    rcases (Nat.Prime.dvd_mul ha).mp h with h1 | h2
    · exact ⟨b, Finset.mem_insert_self b s, h1⟩
    · obtain ⟨q, hq, haq⟩ := ih h2
      exact ⟨q, Finset.mem_insert_of_mem hq, haq⟩

lemma prod_primes_dvd_of_dvd {n : ℕ} :
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∀ p ∈ s, p ∣ n) → ∏ p ∈ s, p ∣ n := by
  intro s
  induction s using Finset.induction with
  | empty => intro _ _; simp
  | insert a s has ih =>
    intro hprime hdvd
    rw [Finset.prod_insert has]
    have ha_prime : a.Prime := hprime a (Finset.mem_insert_self a s)
    have hprod_dvd : ∏ p ∈ s, p ∣ n :=
      ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have ha_dvd : a ∣ n := hdvd a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      rw [Nat.Prime.coprime_iff_not_dvd ha_prime]
      intro hdvd_prod
      obtain ⟨q, hq, haq⟩ :=
        prime_dvd_prod_exists ha_prime s hdvd_prod
      have hq_prime : q.Prime :=
        hprime q (Finset.mem_insert_of_mem hq)
      have h_eq : a = q :=
        ((Nat.Prime.dvd_iff_eq hq_prime
          ha_prime.ne_one).mp haq).symm
      rw [h_eq] at has
      exact has hq
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop ha_dvd hprod_dvd

lemma primorial_le : ∀ n : ℕ,
    ∏ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), p ≤
      4 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n ≤ 2
    · interval_cases n <;> decide
    · push_neg at hn
      by_cases heven : Even n
      · obtain ⟨m, hm⟩ := heven
        have hn_not_prime : ¬ n.Prime := by
          intro hp
          have h2dvd : 2 ∣ n := ⟨m, by omega⟩
          rcases (Nat.Prime.dvd_iff_eq hp (by omega)).mp h2dvd with
            h | h <;> omega
        have hfilter_eq :
            Finset.filter Nat.Prime (Finset.range (n + 1)) =
            Finset.filter Nat.Prime (Finset.range ((n - 1) + 1)) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hp_lt, hp_prime⟩
            refine ⟨?_, hp_prime⟩
            by_cases hpn : p = n
            · rw [hpn] at hp_prime
              exact absurd hp_prime hn_not_prime
            · omega
          · rintro ⟨hp_lt, hp_prime⟩
            exact ⟨by omega, hp_prime⟩
        rw [hfilter_eq]
        have h := ih (n - 1) (by omega)
        have hpow : (4 : ℕ) ^ (n - 1) ≤ 4 ^ n :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        exact le_trans h hpow
      · -- n odd, n = 2m+1 with m ≥ 1
        obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := by
          obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp heven
          exact ⟨m, by omega⟩
        have hm1 : 1 ≤ m := by omega
        subst hm
        set S := Finset.filter Nat.Prime
          (Finset.range (2 * m + 1 + 1)) with hSdef
        have hsplit : ∏ p ∈ S, p =
            (∏ p ∈ S.filter (fun p => p ≤ m + 1), p) *
            (∏ p ∈ S.filter (fun p => ¬ p ≤ m + 1), p) :=
          (Finset.prod_filter_mul_prod_filter_not S
            (fun p => p ≤ m + 1) (fun p => p)).symm
        have hlow_eq : S.filter (fun p => p ≤ m + 1) =
            Finset.filter Nat.Prime (Finset.range (m + 1 + 1)) := by
          ext p
          simp only [hSdef, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨⟨-, hp_prime⟩, hp_le⟩
            exact ⟨by omega, hp_prime⟩
          · rintro ⟨hp_lt, hp_prime⟩
            exact ⟨⟨by omega, hp_prime⟩, by omega⟩
        have hlow : ∏ p ∈ S.filter (fun p => p ≤ m + 1), p ≤
            4 ^ (m + 1) := by
          rw [hlow_eq]
          exact ih (m + 1) (by omega)
        have hhigh_dvd :
            ∏ p ∈ S.filter (fun p => ¬ p ≤ m + 1), p ∣
              Nat.choose (2 * m + 1) m := by
          apply prod_primes_dvd_of_dvd
          · intro p hp
            simp only [hSdef, Finset.mem_filter, Finset.mem_range] at hp
            exact hp.1.2
          · intro p hp
            simp only [hSdef, Finset.mem_filter, Finset.mem_range] at hp
            exact prime_dvd_choose hp.1.2 (by omega) (by omega)
        have hhigh : ∏ p ∈ S.filter (fun p => ¬ p ≤ m + 1), p ≤
            4 ^ m :=
          le_trans (Nat.le_of_dvd (Nat.choose_pos (by omega))
            hhigh_dvd) (choose_le_four_pow m)
        rw [hsplit]
        calc (∏ p ∈ S.filter (fun p => p ≤ m + 1), p) *
              (∏ p ∈ S.filter (fun p => ¬ p ≤ m + 1), p)
            ≤ 4 ^ (m + 1) * 4 ^ m :=
              Nat.mul_le_mul hlow hhigh
          _ = 4 ^ (2 * m + 1) := by
              rw [← pow_add]
              congr 1
              omega

lemma theta_le (x : ℝ) (hx : 0 ≤ x) :
    ∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)),
        Real.log p ≤ Real.log 4 * x := by
  have hprod_pos : (0 : ℝ) <
      ∏ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)),
        (p : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact_mod_cast hp.2.pos
  have hsum_eq : ∑ p ∈ Finset.filter Nat.Prime
        (Finset.range (⌊x⌋₊ + 1)), Real.log p =
      Real.log (∏ p ∈ Finset.filter Nat.Prime
        (Finset.range (⌊x⌋₊ + 1)), (p : ℝ)) := by
    symm
    apply Real.log_prod
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact_mod_cast hp.2.ne_zero
  have hprod_le : (∏ p ∈ Finset.filter Nat.Prime
        (Finset.range (⌊x⌋₊ + 1)), (p : ℝ)) ≤
      (4 : ℝ) ^ ⌊x⌋₊ := by
    have hcast : (∏ p ∈ Finset.filter Nat.Prime
          (Finset.range (⌊x⌋₊ + 1)), (p : ℝ)) =
        ((∏ p ∈ Finset.filter Nat.Prime
          (Finset.range (⌊x⌋₊ + 1)), p : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hcast]
    have h := primorial_le ⌊x⌋₊
    have h2 : ((∏ p ∈ Finset.filter Nat.Prime
          (Finset.range (⌊x⌋₊ + 1)), p : ℕ) : ℝ) ≤
        ((4 ^ ⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast h
    have h3 : ((4 ^ ⌊x⌋₊ : ℕ) : ℝ) = (4 : ℝ) ^ ⌊x⌋₊ := by
      push_cast
      rfl
    linarith only [h2, h3]
  rw [hsum_eq]
  calc Real.log (∏ p ∈ Finset.filter Nat.Prime
          (Finset.range (⌊x⌋₊ + 1)), (p : ℝ))
      ≤ Real.log ((4 : ℝ) ^ ⌊x⌋₊) :=
        Real.log_le_log hprod_pos hprod_le
    _ = (⌊x⌋₊ : ℝ) * Real.log 4 := by
        rw [Real.log_pow]
    _ ≤ x * Real.log 4 := by
        apply mul_le_mul_of_nonneg_right (Nat.floor_le hx)
        exact Real.log_nonneg (by norm_num)
    _ = Real.log 4 * x := by ring

lemma log_four_le : Real.log 4 ≤ 7 / 5 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h]
  have h2 := Real.log_two_lt_d9
  linarith only [h2]

lemma exp_logp' (p : Nat.Primes) :
    Real.exp (logp p) = (p.val : ℝ) := by
  unfold logp
  exact Real.exp_log (by exact_mod_cast p.property.pos)

lemma patch_card_le (S : Set Nat.Primes) (d : ℝ) (hd : 2 ≤ d) :
    ((patch S d).card : ℝ) ≤ 10 * Real.exp d / d := by
  have hd_pos : (0 : ℝ) < d := by linarith only [hd]
  set Tf := (patch S d).filter (fun q : PPIdx => q.2 = false) with hTf
  set Tt := (patch S d).filter (fun q : PPIdx => ¬ q.2 = false) with hTt
  have hcard_split : (patch S d).card = Tf.card + Tt.card := by
    rw [hTf, hTt]
    exact (Finset.card_filter_add_card_filter_not
      (fun q : PPIdx => q.2 = false)).symm
  -- false part via theta
  have hfalse_card : ((Tf.card : ℝ)) ≤ 8 * Real.exp d / d := by
    have hshift_false : ∀ q ∈ Tf, shift q = logp q.1 := by
      intro q hq
      rw [hTf, Finset.mem_filter] at hq
      have h := ClosureHwPatchMassCLower2357Aux.shift_false q.1
      have heta : (q.1, false) = q := by rw [← hq.2]
      rw [heta] at h
      exact h
    have hlogp_bounds : ∀ q ∈ Tf,
        d - 1 ≤ logp q.1 ∧ logp q.1 ≤ d + 1 := by
      intro q hq
      have hq_patch : q ∈ patch S d := by
        rw [hTf, Finset.mem_filter] at hq
        exact hq.1
      obtain ⟨hlo, hhi⟩ := shift_bounds hq_patch
      rw [hshift_false q hq] at hlo hhi
      exact ⟨hlo, hhi⟩
    -- sum of logp over Tf bounded by theta
    have hinj : Set.InjOn (fun q : PPIdx => q.1.val) Tf := by
      intro q hq q' hq' heq
      rw [Finset.mem_coe, hTf, Finset.mem_filter] at hq hq'
      have hp_eq : q.1 = q'.1 := Subtype.ext heq
      cases q with
      | mk p b =>
        cases q' with
        | mk p' b' =>
          simp only [] at hp_eq hq hq'
          rw [hp_eq, hq.2, hq'.2]
    have hsum_image : ∑ q ∈ Tf, logp q.1 =
        ∑ p ∈ Tf.image (fun q : PPIdx => q.1.val), Real.log p := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rfl
      · intro q hq q' hq' heq
        exact hinj (Finset.mem_coe.mpr hq) (Finset.mem_coe.mpr hq')
          heq
    have himage_subset : Tf.image (fun q : PPIdx => q.1.val) ⊆
        Finset.filter Nat.Prime
          (Finset.range (⌊Real.exp (d + 1)⌋₊ + 1)) := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, q.1.property⟩
      have hle : (q.1.val : ℝ) ≤ Real.exp (d + 1) := by
        have h1 : (q.1.val : ℝ) = Real.exp (logp q.1) :=
          (exp_logp' q.1).symm
        rw [h1]
        exact Real.exp_le_exp.mpr (hlogp_bounds q hq).2
      have hfloor : q.1.val ≤ ⌊Real.exp (d + 1)⌋₊ :=
        Nat.le_floor hle
      omega
    have hsum_le_theta : ∑ q ∈ Tf, logp q.1 ≤
        Real.log 4 * Real.exp (d + 1) := by
      rw [hsum_image]
      refine le_trans ?_ (theta_le _ (Real.exp_pos _).le)
      apply Finset.sum_le_sum_of_subset_of_nonneg himage_subset
      intro p hp _
      rw [Finset.mem_filter, Finset.mem_range] at hp
      apply Real.log_nonneg
      exact_mod_cast hp.2.one_le
    have hsum_ge : ((Tf.card : ℝ)) * (d - 1) ≤
        ∑ q ∈ Tf, logp q.1 := by
      have h := Finset.card_nsmul_le_sum Tf
        (fun q => logp q.1) (d - 1)
        (fun q hq => (hlogp_bounds q hq).1)
      rwa [nsmul_eq_mul] at h
    have hexp_split : Real.exp (d + 1) =
        Real.exp d * Real.exp 1 := by
      rw [Real.exp_add]
    have hcard_mul : ((Tf.card : ℝ)) * (d / 2) ≤
        (7 / 5) * (14 / 5) * Real.exp d := by
      have h1 : ((Tf.card : ℝ)) * (d / 2) ≤
          ((Tf.card : ℝ)) * (d - 1) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        linarith only [hd]
      have h2 : Real.log 4 * Real.exp (d + 1) ≤
          (7 / 5) * (14 / 5) * Real.exp d := by
        rw [hexp_split]
        have hexp1 : Real.exp 1 ≤ 14 / 5 := by
          linarith only [Real.exp_one_lt_d9]
        have hexpd_pos : (0 : ℝ) < Real.exp d := Real.exp_pos _
        nlinarith only [log_four_le, hexp1, hexpd_pos,
          Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num),
          mul_nonneg (sub_nonneg.mpr log_four_le)
            (mul_nonneg hexpd_pos.le (Real.exp_pos 1).le),
          mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 7 / 5 by norm_num)
            hexpd_pos.le) (sub_nonneg.mpr hexp1)]
      linarith only [h1, hsum_ge, hsum_le_theta, h2]
    rw [le_div_iff₀ hd_pos]
    nlinarith only [hcard_mul, hd_pos,
      Nat.cast_nonneg (α := ℝ) Tf.card]
  -- true part via trivial count
  have htrue_card : ((Tt.card : ℝ)) ≤ 2 * Real.exp d / d := by
    have hcard_exp : ((Tt.card : ℝ)) ≤ Real.exp ((d + 1) / 2) := by
      refine @count_le_exp S d ((d + 1) / 2) Tt ?_ ?_ ?_ ?_
      · intro q hq
        rw [hTt, Finset.mem_filter] at hq
        exact hq.1
      · intro q hq
        rw [hTt, Finset.mem_filter] at hq
        cases hb : q.2 with
        | false => exact absurd hb hq.2
        | true => exact Or.inr rfl
      · intro q hq q' hq'
        rw [hTt, Finset.mem_filter] at hq hq'
        have hq2 : q.2 = true := by
          cases hb : q.2 with
          | false => exact absurd hb hq.2
          | true => rfl
        have hq2' : q'.2 = true := by
          cases hb : q'.2 with
          | false => exact absurd hb hq'.2
          | true => rfl
        rw [hq2, hq2']
      · intro q hq
        rw [hTt, Finset.mem_filter] at hq
        obtain ⟨-, hhi⟩ := shift_bounds hq.1
        have hq2 : q.2 = true := by
          cases hb : q.2 with
          | false => exact absurd hb hq.2
          | true => rfl
        have hshift : shift q = 2 * logp q.1 := by
          have h := ClosureHwPatchMassCLower2357Aux.shift_true q.1
          have heta : (q.1, true) = q := by rw [← hq2]
          rw [heta] at h
          exact h
        have hlogp_le : logp q.1 ≤ (d + 1) / 2 := by
          linarith only [hhi, hshift]
        have heq : (q.1.val : ℝ) = Real.exp (logp q.1) :=
          (exp_logp' q.1).symm
        rw [heq]
        exact Real.exp_le_exp.mpr hlogp_le
    rw [le_div_iff₀ hd_pos]
    -- d * exp((d+1)/2) ≤ 2 exp d
    have hkey : d ≤ 2 * Real.exp ((d - 1) / 2) := by
      have h := Real.add_one_le_exp ((d - 1) / 2)
      linarith only [h, hd]
    have hexp_eq : Real.exp d =
        Real.exp ((d + 1) / 2) * Real.exp ((d - 1) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc ((Tt.card : ℝ)) * d
        ≤ Real.exp ((d + 1) / 2) * d :=
          mul_le_mul_of_nonneg_right hcard_exp hd_pos.le
      _ ≤ Real.exp ((d + 1) / 2) *
            (2 * Real.exp ((d - 1) / 2)) :=
          mul_le_mul_of_nonneg_left hkey (Real.exp_pos _).le
      _ = 2 * Real.exp d := by
          rw [hexp_eq]
          ring
  have hcast : ((patch S d).card : ℝ) =
      ((Tf.card : ℝ)) + ((Tt.card : ℝ)) := by
    rw [hcard_split]
    push_cast
    ring
  rw [hcast]
  have heq : 10 * Real.exp d / d =
      8 * Real.exp d / d + 2 * Real.exp d / d := by ring
  rw [heq]
  exact add_le_add hfalse_card htrue_card

end ClosureHwPatchChebyshevUniformAux

open ClosureHwPatchChebyshevUniformAux in
theorem Conjectures.Bsd.ClosureHwPatchChebyshevUniform :
    (∀ n : ℕ, ∏ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), p ≤ 4 ^ n) ∧ (∀ x : ℝ, 0 ≤ x → ∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), Real.log (p : ℝ) ≤ Real.log 4 * x) ∧ (∀ (S : Set Nat.Primes) (d : ℝ), 2 ≤ d → ((Conjectures.Bsd.SeedTests.Window.patch S d).card : ℝ) ≤ 10 * Real.exp d / d) ∧ (∀ (S : Set Nat.Primes) (d : ℝ), -1 ≤ d → (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) ≤ 30 * Real.exp (d / 2)) ∧ (∀ (S : Set Nat.Primes), ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, -1 ≤ d → (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) ≤ C * Real.exp (d / 2)) := by
  refine ⟨fun n => primorial_le n, fun x hx => theta_le x hx,
    fun S d hd => patch_card_le S d hd, ?_, ?_⟩
  · intro S d hd
    by_cases hd2 : 2 ≤ d
    · have h := uniform_of_count S 10 (by norm_num)
        (fun d' hd' => patch_card_le S d' hd') d hd2
      linarith only [h, Real.exp_pos (d / 2)]
    · push_neg at hd2
      have h := patch_split_bound S d hd
      have hexp_pos : (0 : ℝ) < Real.exp (d / 2) := Real.exp_pos _
      nlinarith only [h, hexp_pos, hd, hd2,
        mul_nonneg (show (0 : ℝ) ≤ 2 - d by linarith only [hd2])
          hexp_pos.le]
  · intro S
    refine ⟨30, by norm_num, fun d hd => ?_⟩
    by_cases hd2 : 2 ≤ d
    · have h := uniform_of_count S 10 (by norm_num)
        (fun d' hd' => patch_card_le S d' hd') d hd2
      linarith only [h, Real.exp_pos (d / 2)]
    · push_neg at hd2
      have h := patch_split_bound S d hd
      have hexp_pos : (0 : ℝ) < Real.exp (d / 2) := Real.exp_pos _
      nlinarith only [h, hexp_pos, hd, hd2,
        mul_nonneg (show (0 : ℝ) ≤ 2 - d by linarith only [hd2])
          hexp_pos.le]
