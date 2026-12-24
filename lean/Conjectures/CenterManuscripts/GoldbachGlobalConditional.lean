import Mathlib
import Conjectures.Goldbach.ZwsEffective
import Conjectures.Goldbach.ZwsAllSpectral.Finite01
import Conjectures.Goldbach.ZwsMiddle

namespace GoldbachGlobalCondAux

private def zwsChunk0 : List ℕ := [2, 3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3]
private def zwsChunk1 : List ℕ := [5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5]
private def zwsChunk2 : List ℕ := [3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3]
private def zwsChunk3 : List ℕ := [3, 5, 7, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5]
private def zwsChunk4 : List ℕ := [7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 73, 3, 5, 7, 3]

private def small11 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def primorial11 : ℕ := 200560490130

private def isPrime1000 (p : ℕ) : Bool :=
  decide (2 ≤ p) && (small11.contains p || Nat.gcd p primorial11 == 1)

private theorem prime_of_isPrime1000 {p : ℕ} (hp : isPrime1000 p = true) (hhi : p ≤ 1000) :
    p.Prime := by
  simp only [isPrime1000, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, beq_iff_eq] at hp
  obtain ⟨h2, hmem | hgcd⟩ := hp
  · simp only [small11, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  · by_contra hnp
    have hm : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hmle : p.minFac ≤ 31 := by nlinarith
    have hdvd_p : p.minFac ∣ p := Nat.minFac_dvd p
    have hdvd_prim : p.minFac ∣ primorial11 := by
      interval_cases hval : p.minFac <;> first | decide | (exfalso; norm_num at hm)
    have hdvd_g : p.minFac ∣ Nat.gcd p primorial11 := Nat.dvd_gcd hdvd_p hdvd_prim
    rw [hgcd] at hdvd_g
    exact hm.not_dvd_one hdvd_g

private def zwsCheck : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps =>
    isPrime1000 p && isPrime1000 (n - p) && decide (p ≤ n) && zwsCheck (n + 2) ps

private theorem zwsCover (ps : List ℕ) (n : ℕ) (h : zwsCheck n ps = true)
    (hhi : n + 2 * ps.length ≤ 1002)
    (k : ℕ) (hk : k < ps.length) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n + 2 * k = p + q := by
  induction ps generalizing n k with
  | nil => simp at hk
  | cons p ps ih =>
    simp only [List.length_cons] at hhi hk
    simp only [zwsCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp, hq⟩, hle⟩, hrest⟩ := h
    cases k with
    | zero =>
      exact ⟨p, n - p, prime_of_isPrime1000 hp (by omega), prime_of_isPrime1000 hq (by omega),
        by omega⟩
    | succ k =>
      rw [show n + 2 * (k + 1) = n + 2 + 2 * k by omega]
      exact ih (n + 2) hrest (by omega) k (Nat.lt_of_succ_lt_succ hk)

private theorem zwsCheck0 : zwsCheck 4 zwsChunk0 = true := by decide
private theorem zwsCheck1 : zwsCheck 204 zwsChunk1 = true := by decide
private theorem zwsCheck2 : zwsCheck 404 zwsChunk2 = true := by decide
private theorem zwsCheck3 : zwsCheck 604 zwsChunk3 = true := by decide
private theorem zwsCheck4 : zwsCheck 804 zwsChunk4 = true := by decide

private theorem small_case (n : ℕ) (hl : 4 ≤ n) (hu : n ≤ 1000) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q := by
  obtain ⟨a, ha⟩ := he
  by_cases h0 : n < 204
  · obtain ⟨p, q, hp, hq, hs⟩ := zwsCover zwsChunk0 4 zwsCheck0 (by decide) (a - 2) (by
      change a - 2 < 100; omega)
    exact ⟨p, q, hp, hq, by omega⟩
  by_cases h1 : n < 404
  · obtain ⟨p, q, hp, hq, hs⟩ := zwsCover zwsChunk1 204 zwsCheck1 (by decide) (a - 102) (by
      change a - 102 < 100; omega)
    exact ⟨p, q, hp, hq, by omega⟩
  by_cases h2 : n < 604
  · obtain ⟨p, q, hp, hq, hs⟩ := zwsCover zwsChunk2 404 zwsCheck2 (by decide) (a - 202) (by
      change a - 202 < 100; omega)
    exact ⟨p, q, hp, hq, by omega⟩
  by_cases h3 : n < 804
  · obtain ⟨p, q, hp, hq, hs⟩ := zwsCover zwsChunk3 604 zwsCheck3 (by decide) (a - 302) (by
      change a - 302 < 100; omega)
    exact ⟨p, q, hp, hq, by omega⟩
  · obtain ⟨p, q, hp, hq, hs⟩ := zwsCover zwsChunk4 804 zwsCheck4 (by decide) (a - 402) (by
      change a - 402 < 99; omega)
    exact ⟨p, q, hp, hq, by omega⟩

private def primorial21 : ℕ := 40729680599249024150621323470

private def isRough (q : ℕ) : Bool := Nat.gcd q primorial21 == 1

private def roughSumAux : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a ≤ b && isRough a then 1 else 0
  | k + 1, a, b =>
    if b < a then 0
    else if a = b then if isRough a then 1 else 0
    else
      let m := (a + b) / 2
      roughSumAux k a m + roughSumAux k (m + 1) b

private theorem card_filter_rough_le (k a b : ℕ) (h : b - a < 2 ^ k) :
    ((Finset.Icc a b).filter (fun q => isRough q = true)).card ≤ roughSumAux k a b := by
  induction k generalizing a b with
  | zero =>
    have hba : b ≤ a := by simp at h; omega
    simp only [roughSumAux]
    by_cases hab : a ≤ b
    · have heq : b = a := by omega
      subst heq
      rw [Finset.Icc_self]
      simp only [le_refl, decide_true, Bool.true_and]
      by_cases hr : isRough b = true
      · rw [ite_eq_left hr]
        exact (Finset.card_filter_le _ _).trans (by simp)
      · rw [ite_eq_right hr]
        simp [Finset.filter_singleton, hr]
    · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
      simp [hemp, hab]
  | succ k ih =>
    simp only [roughSumAux]
    by_cases hlt : b < a
    · simp [hlt]
    · rw [ite_eq_right hlt]
      by_cases heq : a = b
      · subst heq
        rw [ite_eq_left rfl, Finset.Icc_self]
        by_cases hr : isRough a = true
        · rw [ite_eq_left hr]
          exact (Finset.card_filter_le _ _).trans (by simp)
        · rw [ite_eq_right hr]
          simp [Finset.filter_singleton, hr]
      · rw [ite_eq_right heq]
        set m := (a + b) / 2 with hm_def
        have hsub : Finset.Icc a b ⊆ Finset.Icc a m ∪ Finset.Icc (m + 1) b := by
          intro x hx
          rw [Finset.mem_Icc] at hx
          rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
          omega
        have hcard :
            ((Finset.Icc a b).filter (fun q => isRough q = true)).card ≤
            ((Finset.Icc a m).filter (fun q => isRough q = true)).card +
            ((Finset.Icc (m + 1) b).filter (fun q => isRough q = true)).card := by
          calc
            ((Finset.Icc a b).filter (fun q => isRough q = true)).card
              ≤ ((Finset.Icc a m ∪ Finset.Icc (m + 1) b).filter (fun q => isRough q = true)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ hsub)
            _ = (((Finset.Icc a m).filter (fun q => isRough q = true)) ∪
                 ((Finset.Icc (m + 1) b).filter (fun q => isRough q = true))).card := by
                rw [Finset.filter_union]
            _ ≤ _ := Finset.card_union_le _ _
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        have h1 : m - a < 2 ^ k := by omega
        have h2 : b - (m + 1) < 2 ^ k := by omega
        exact hcard.trans (Nat.add_le_add (ih a m h1) (ih (m + 1) b h2))

private theorem isRough_of_prime {q : ℕ} (hq : q.Prime) (hgt : 73 < q) :
    isRough q = true := by
  have hlt : primorial21.gcd q = 1 → isRough q = true := by
    intro hg
    simp only [isRough, beq_iff_eq]
    rw [Nat.gcd_comm]
    exact hg
  apply hlt
  have hcop : ∀ d : ℕ, d ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
      41, 43, 47, 53, 59, 61, 67, 71, 73] → d.Coprime q := by
    intro d hd
    have hpd : d.Prime ∧ d ≤ 73 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by decide, by omega⟩
    exact (Nat.coprime_primes hpd.1 hq).mpr (by omega)
  have hprod : ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
      41, 43, 47, 53, 59, 61, 67, 71, 73] : List ℕ).prod = primorial21 := by decide
  rw [← hprod]
  have aux : ∀ l : List ℕ, (∀ d ∈ l, d.Coprime q) → l.prod.Coprime q := by
    intro l hl
    induction l with
    | nil => simp
    | cons d ds ih =>
      simp only [List.prod_cons]
      exact (hl d (by simp)).mul_left (ih fun e he => hl e (by simp [he]))
  exact (aux _ hcop).gcd_eq_one

private theorem rough_le_76 : roughSumAux 10 550 1060 = 76 := by decide
private theorem rough_le_88 : roughSumAux 10 612 1218 = 88 := by decide
private theorem rough_le_118 : roughSumAux 10 703 1549 = 118 := by decide
private theorem rough_le_165 : roughSumAux 11 894 2121 = 165 := by decide
private theorem rough_le_272 : roughSumAux 12 1224 3354 = 272 := by decide
private theorem rough_le_428 : roughSumAux 12 1936 5477 = 428 := by decide

private theorem card_prime_Icc_le_rough (k a b C : ℕ) (hgt : 73 < a) (hk : b - a < 2 ^ k)
    (hC : roughSumAux k a b = C) :
    ((Finset.Icc a b).filter Nat.Prime).card ≤ C := by
  calc
    ((Finset.Icc a b).filter Nat.Prime).card
      ≤ ((Finset.Icc a b).filter (fun q => isRough q = true)).card := by
        apply Finset.card_le_card
        intro q hq
        rw [Finset.mem_filter] at hq ⊢
        refine ⟨hq.1, isRough_of_prime hq.2 ?_⟩
        exact lt_of_lt_of_le hgt (Finset.mem_Icc.mp hq.1).1
    _ ≤ roughSumAux k a b := card_filter_rough_le k a b hk
    _ = C := hC

private theorem log_le_rat {n Ln Ld : ℕ} (hn : 0 < n) (hLd : 0 < Ld)
    (hexp : ((n : ℝ) ^ Ld) ≤ (2.718281828 : ℝ) ^ Ln) :
    Real.log (n : ℝ) ≤ (Ln : ℝ) / (Ld : ℝ) := by
  have h1 : (n : ℝ) ^ Ld ≤ Real.exp (Ln : ℝ) := by
    refine hexp.trans ?_
    rw [show (Ln : ℝ) = (Ln : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    have he : (2.718281828 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    exact pow_le_pow_left₀ (by norm_num) he Ln
  have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) ^ Ld) h1
  rw [Real.log_pow, Real.log_exp] at h2
  exact (le_div_iff₀' (by positivity : (0 : ℝ) < (Ld : ℝ))).mpr h2

private theorem interval_bound {n A B qlo qhi k C Ln Ld : ℕ}
    (hA0 : 1 ≤ A) (hA : A < n) (hB : n ≤ B)
    (hqlo : 4 * qlo ^ 2 ≤ A) (hqhi : 3 * B < 4 * (qhi + 1) ^ 2)
    (hgt : 73 < qlo) (hk : qhi - qlo < 2 ^ k) (hC : roughSumAux k qlo qhi = C)
    (hLn : 0 < Ln) (hLd : 0 < Ld) (hexp : ((B : ℝ) ^ Ld) ≤ (2.718281828 : ℝ) ^ Ln)
    (hcnt : 74 * Ln ^ 2 * C ≤ A * Ld ^ 2) :
    (((Finset.Icc (Nat.sqrt (n / 4)) (Nat.sqrt (3 * n / 4))).filter Nat.Prime).card : ℝ) ≤
      (n : ℝ) / (74 * Real.log (n : ℝ) ^ 2) := by
  have hsub : Finset.Icc (Nat.sqrt (n / 4)) (Nat.sqrt (3 * n / 4)) ⊆ Finset.Icc qlo qhi := by
    intro q hq
    rw [Finset.mem_Icc] at hq ⊢
    constructor
    · have h1 : qlo ^ 2 ≤ n / 4 := by omega
      exact (Nat.le_sqrt.mpr (by simpa [sq] using h1)).trans hq.1
    · have h2 : 3 * n / 4 < (qhi + 1) ^ 2 := by omega
      have h3 : Nat.sqrt (3 * n / 4) < qhi + 1 := Nat.sqrt_lt'.mpr (by simpa [sq] using h2)
      omega
  have hcard :
      ((Finset.Icc (Nat.sqrt (n / 4)) (Nat.sqrt (3 * n / 4))).filter Nat.Prime).card ≤ C :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans
      (card_prime_Icc_le_rough k qlo qhi C hgt hk hC)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hLn_pos : (0 : ℝ) < (Ln : ℝ) := by exact_mod_cast hLn
  have hLd_pos : (0 : ℝ) < (Ld : ℝ) := by exact_mod_cast hLd
  have hlog : Real.log (n : ℝ) ≤ (Ln : ℝ) / (Ld : ℝ) := by
    refine (Real.log_le_log hn_pos (by exact_mod_cast hB : (n : ℝ) ≤ B)).trans ?_
    exact log_le_rat (by omega) hLd hexp
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  calc
    (((Finset.Icc (Nat.sqrt (n / 4)) (Nat.sqrt (3 * n / 4))).filter Nat.Prime).card : ℝ)
      ≤ (C : ℝ) := by exact_mod_cast hcard
    _ ≤ (A : ℝ) / (74 * ((Ln : ℝ) / (Ld : ℝ)) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hcntR : (74 : ℝ) * (Ln : ℝ) ^ 2 * (C : ℝ) ≤ (A : ℝ) * (Ld : ℝ) ^ 2 := by
          exact_mod_cast hcnt
        field_simp [hLd_pos.ne']
        linarith
    _ ≤ (n : ℝ) / (74 * Real.log (n : ℝ) ^ 2) := by
        apply div_le_div₀ (by positivity) (by exact_mod_cast hA.le) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le hlog 2) (by norm_num)

private theorem card_prime_wheel30 (s : ℕ) :
    ((Finset.Icc 0 s).filter (fun q => q.Prime ∧ 7 ≤ q)).card ≤ 8 * (s / 30 + 1) := by
  let R : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}
  let S : Finset (ℕ × ℕ) := Finset.range (s / 30 + 1) ×ˢ R
  have hsub : (Finset.Icc 0 s).filter (fun q => q.Prime ∧ 7 ≤ q) ⊆
      S.image (fun p => 30 * p.1 + p.2) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨_, hqs⟩, hp, h7⟩ := hq
    rw [Finset.mem_image]
    refine ⟨(q / 30, q % 30), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩,
      by omega⟩
    have h2 : q % 2 ≠ 0 := fun h0 => by
      rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have h3 : q % 3 ≠ 0 := fun h0 => by
      rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have h5 : q % 5 ≠ 0 := fun h0 => by
      rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have hmod_lt : q % 30 < 30 := Nat.mod_lt q (by norm_num)
    simp only [R, Finset.mem_insert, Finset.mem_singleton]
    interval_cases hmod : q % 30 <;> omega
  calc
    ((Finset.Icc 0 s).filter (fun q => q.Prime ∧ 7 ≤ q)).card
      ≤ (S.image (fun p => 30 * p.1 + p.2)).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = (s / 30 + 1) * 8 := by
        rw [Finset.card_product, Finset.card_range]
        rfl
    _ = 8 * (s / 30 + 1) := mul_comm _ _

private theorem exp35_upper : Real.exp 1 ^ 35 ≤ (40000000 : ℝ) ^ 2 := by
  rw [show (35 : ℕ) = 5 * 7 by rfl, pow_mul]
  have h5 : Real.exp 1 ^ 5 ≤ (148.4132 : ℝ) := by
    calc
      Real.exp 1 ^ 5 ≤ (2.718281829 : ℝ) ^ 5 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 5
      _ ≤ 148.4132 := by norm_num
  calc
    (Real.exp 1 ^ 5) ^ 7 ≤ (148.4132 : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) h5 7
    _ ≤ (40000000 : ℝ) ^ 2 := by norm_num

private theorem exp35_lower : (6300 : ℝ) ^ 4 ≤ Real.exp 1 ^ 35 := by
  rw [show (35 : ℕ) = 5 * 7 by rfl, pow_mul]
  have h5 : (148.41315 : ℝ) ≤ Real.exp 1 ^ 5 := by
    have he : (2.718281828 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    calc
      (148.41315 : ℝ) ≤ (2.718281828 : ℝ) ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he 5
  calc
    (6300 : ℝ) ^ 4 ≤ (148.41315 : ℝ) ^ 7 := by norm_num
    _ ≤ (Real.exp 1 ^ 5) ^ 7 := pow_le_pow_left₀ (by norm_num) h5 7

private theorem tail_bound (n : ℕ) (hn : 40000000 < n) :
    (((Finset.Icc (Nat.sqrt (n / 4)) (Nat.sqrt (3 * n / 4))).filter Nat.Prime).card : ℝ) ≤
      (n : ℝ) / (74 * Real.log (n : ℝ) ^ 2) := by
  have hsub : (Finset.Icc (Nat.sqrt (n / 4)) (Nat.sqrt (3 * n / 4))).filter Nat.Prime ⊆
      (Finset.Icc 0 (Nat.sqrt (3 * n / 4))).filter (fun q => q.Prime ∧ 7 ≤ q) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    refine ⟨⟨Nat.zero_le _, hq.1.2⟩, hq.2, ?_⟩
    have h49 : 7 ≤ Nat.sqrt (n / 4) := Nat.le_sqrt.mpr (by omega)
    omega
  have hcard :
      ((Finset.Icc (Nat.sqrt (n / 4)) (Nat.sqrt (3 * n / 4))).filter Nat.Prime).card ≤
        8 * (Nat.sqrt (3 * n / 4) / 30 + 1) :=
    (Finset.card_le_card hsub).trans (card_prime_wheel30 _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs_le : (Nat.sqrt (3 * n / 4) : ℝ) ≤ (87 / 100 : ℝ) * Real.sqrt (n : ℝ) := by
    have h1 : (Nat.sqrt (3 * n / 4) : ℝ) ^ 2 ≤ ((87 / 100 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      have hsq : Nat.sqrt (3 * n / 4) * Nat.sqrt (3 * n / 4) ≤ 3 * n / 4 := Nat.sqrt_le _
      have hsqR : (Nat.sqrt (3 * n / 4) : ℝ) ^ 2 ≤ (3 * (n : ℝ)) / 4 := by
        have : (Nat.sqrt (3 * n / 4) ^ 2 : ℝ) ≤ ((3 * n / 4 : ℕ) : ℝ) := by
          exact_mod_cast (by simpa [sq] using hsq)
        have hdiv : ((3 * n / 4 : ℕ) : ℝ) ≤ (3 * (n : ℝ)) / 4 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
          exact_mod_cast (Nat.div_mul_le_self (3 * n) 4)
        exact this.trans hdiv
      nlinarith
    nlinarith [Real.sqrt_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) (Nat.sqrt (3 * n / 4))]
  have hsqrt_ge : (6000 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [show (6000 : ℝ) = Real.sqrt (6000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 6000 ^ 2 ≤ n))
  have hbound1 :
      (((Finset.Icc (Nat.sqrt (n / 4)) (Nat.sqrt (3 * n / 4))).filter Nat.Prime).card : ℝ) ≤
        (24 / 100 : ℝ) * Real.sqrt (n : ℝ) := by
    have hc : (((Finset.Icc (Nat.sqrt (n / 4)) (Nat.sqrt (3 * n / 4))).filter Nat.Prime).card : ℝ) ≤
        8 * (((Nat.sqrt (3 * n / 4) / 30 : ℕ) : ℝ) + 1) := by exact_mod_cast hcard
    have hd : ((Nat.sqrt (3 * n / 4) / 30 : ℕ) : ℝ) ≤ (Nat.sqrt (3 * n / 4) : ℝ) / 30 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 30)]
      exact_mod_cast (Nat.div_mul_le_self (Nat.sqrt (3 * n / 4)) 30)
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hy_ge : (35 / 4 : ℝ) ≤ Real.log (n : ℝ) / 2 := by
    have hexp35 : Real.exp (35 : ℝ) ≤ ((n : ℝ) ^ 2) := by
      rw [show (35 : ℝ) = (35 : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
      exact exp35_upper.trans
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 40000000 ≤ n)) 2)
    have hlog := Real.log_le_log (Real.exp_pos 35) hexp35
    rw [Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hexp_ge : (18 : ℝ) * Real.log (n : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) := by
    set y : ℝ := Real.log (n : ℝ) / 2 with hy_def
    set u : ℝ := y - 35 / 4 with hu_def
    have hu_nn : 0 ≤ u := by linarith
    have heq_sqrt : Real.sqrt (n : ℝ) = Real.exp y := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, hy_def]
      congr 1
      ring
    have hexp_base : (6300 : ℝ) ≤ Real.exp (35 / 4 : ℝ) := by
      have h4 : (6300 : ℝ) ^ 4 ≤ Real.exp (35 / 4 : ℝ) ^ 4 := by
        rw [← Real.exp_nat_mul]
        rw [show (4 : ℕ) * (35 / 4 : ℝ) = (35 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact exp35_lower
      by_contra hlt
      have hlt' : Real.exp (35 / 4 : ℝ) < 6300 := lt_of_not_ge hlt
      have hpow : Real.exp (35 / 4 : ℝ) ^ 4 < (6300 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hlt' (Real.exp_pos _).le (by norm_num)
      linarith
    have hexp_u : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
      have hsum := Real.sum_le_exp_of_nonneg hu_nn 3
      simpa [Finset.sum_range_succ, Nat.factorial] using hsum
    have hexp_y : (6300 : ℝ) * (1 + u + u ^ 2 / 2) ≤ Real.exp y := by
      rw [show y = (35 / 4 : ℝ) + u by linarith [hu_def], Real.exp_add]
      exact mul_le_mul hexp_base hexp_u (by positivity) (Real.exp_pos _).le
    rw [heq_sqrt, show Real.log (n : ℝ) = 2 * (35 / 4 + u) by linarith [hy_def, hu_def]]
    nlinarith
  calc
    (((Finset.Icc (Nat.sqrt (n / 4)) (Nat.sqrt (3 * n / 4))).filter Nat.Prime).card : ℝ)
      ≤ (24 / 100 : ℝ) * Real.sqrt (n : ℝ) := hbound1
    _ ≤ (n : ℝ) / (74 * Real.log (n : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        nlinarith [sq_nonneg (Real.log (n : ℝ)), Real.sqrt_nonneg (n : ℝ)]

private theorem prime_square_bound (n : ℕ) (hn : 1210000 < n) :
    (((Finset.Icc (Nat.sqrt (n / 4)) (Nat.sqrt (3 * n / 4))).filter Nat.Prime).card : ℝ) ≤
      (n : ℝ) / (74 * Real.log (n : ℝ) ^ 2) := by
  by_cases h1 : n ≤ 1500000
  · exact interval_bound (A := 1210000) (B := 1500000) (Ln := 29) (Ld := 2)
      (by norm_num) hn h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rough_le_76 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : n ≤ 1980000
  · exact interval_bound (A := 1500000) (B := 1980000) (Ln := 29) (Ld := 2)
      (by norm_num) (by omega) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rough_le_88 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : n ≤ 3200000
  · exact interval_bound (A := 1980000) (B := 3200000) (Ln := 15) (Ld := 1)
      (by norm_num) (by omega) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rough_le_118 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : n ≤ 6000000
  · exact interval_bound (A := 3200000) (B := 6000000) (Ln := 16) (Ld := 1)
      (by norm_num) (by omega) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rough_le_165 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h5 : n ≤ 15000000
  · exact interval_bound (A := 6000000) (B := 15000000) (Ln := 17) (Ld := 1)
      (by norm_num) (by omega) h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rough_le_272 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h6 : n ≤ 40000000
  · exact interval_bound (A := 15000000) (B := 40000000) (Ln := 18) (Ld := 1)
      (by norm_num) (by omega) h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rough_le_428 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact tail_bound n (by omega)

end GoldbachGlobalCondAux

theorem Conjectures.CenterManuscripts.GoldbachGlobalConditional : (by
  classical
  exact (∀ q : ℕ, ∀ [NeZero q], ∀ (χ : DirichletCharacter ℂ q) (s : ℂ), 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) → ∀ n : ℕ, 4 ≤ n → Even n → ∃ p : ℕ, p.Prime ∧ ((∃ q : ℕ, q.Prime ∧ n = p+q) ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = p+q*r)) := by
  classical
  intro _ n hn he
  by_cases h1 : n ≤ 1000
  · obtain ⟨p, q, hp, hq, hs⟩ := GoldbachGlobalCondAux.small_case n hn h1 he
    exact ⟨p, hp, Or.inl ⟨q, hq, hs⟩⟩
  by_cases h2 : n ≤ 100000
  · obtain ⟨a, ha⟩ := he
    obtain ⟨p, q, hp, hq, _, hs, _⟩ :=
      Conjectures.Goldbach.ZwsMiddle_aux.cover (a - 1) (by omega) (by omega)
    exact ⟨p, hp, Or.inl ⟨q, hq, by omega⟩⟩
  by_cases h3 : n ≤ 1210000
  · have hm : n < 360 * (ChenMiddle.binary n).card :=
      ChenMiddle.many_binary (by omega) h3 he
    have hpos : 0 < (ChenMiddle.binary n).card := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    simp only [ChenMiddle.binary, ChenMiddle.middle, Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨p, hp.2.1, Or.inl ⟨n - p, hp.2.2, by omega⟩⟩
  · have heff := Conjectures.Goldbach.ZwsEffective n (by omega) he
    dsimp only at heff
    let P := fun m : ℕ => m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q * r
    let I := (Finset.range n).filter (fun m : ℕ => n ≤ 4 * m ∧ 4 * m ≤ 3 * n ∧ m.Coprime n)
    let tot := I.filter (fun p => p.Prime ∧ P (n - p))
    let bad := I.filter (fun p => ∃ q : ℕ, q.Prime ∧ n - p = q * q)
    have hbad_le :
        bad.card ≤ ((Finset.Icc (Nat.sqrt (n / 4)) (Nat.sqrt (3 * n / 4))).filter Nat.Prime).card := by
      have hinj : Set.InjOn (fun p => Nat.sqrt (n - p)) (bad : Set ℕ) := by
        intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        rw [Finset.mem_coe] at hp₁ hp₂
        simp only [bad, I, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
        obtain ⟨q₁, _, hq₁⟩ := hp₁.2
        obtain ⟨q₂, _, hq₂⟩ := hp₂.2
        rw [hq₁, hq₂, Nat.sqrt_eq, Nat.sqrt_eq] at heq
        subst heq
        omega
      rw [← Finset.card_image_of_injOn hinj]
      apply Finset.card_le_card
      intro s hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      simp only [bad, I, Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨q, hqp, hqeq⟩ := hp.2
      rw [hqeq, Nat.sqrt_eq, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by rw [← Nat.sqrt_eq q]; exact Nat.sqrt_le_sqrt (by omega), Nat.le_sqrt.mpr (by omega)⟩, hqp⟩
    have hltR : (bad.card : ℝ) < (tot.card : ℝ) :=
      ((Nat.cast_le.mpr hbad_le).trans (GoldbachGlobalCondAux.prime_square_bound n (by omega))).trans_lt heff
    have hlt : bad.card < tot.card := by exact_mod_cast hltR
    have hne : (tot \ bad).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.le_card_sdiff bad tot
      omega
    obtain ⟨p, hp⟩ := hne
    rw [Finset.mem_sdiff] at hp
    obtain ⟨htot, hnbad⟩ := hp
    have hmemI : p ∈ I := (Finset.mem_filter.mp htot).1
    have htot' := htot
    simp only [tot, I, P, Finset.mem_filter, Finset.mem_range] at htot'
    obtain ⟨⟨hpn, _, _, _⟩, hpp, hqr⟩ := htot'
    refine ⟨p, hpp, ?_⟩
    rcases hqr with hpr | ⟨q, r, hqp, hrp, hmul⟩
    · exact Or.inl ⟨n - p, hpr, by omega⟩
    · refine Or.inr ⟨q, r, hqp, hrp, ?_, by omega⟩
      intro heq
      subst heq
      exact hnbad (Finset.mem_filter.mpr ⟨hmemI, q, hqp, hmul⟩)
