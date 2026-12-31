import Mathlib
import Conjectures.TriangleLogSaving.Mv01.Primes
import Conjectures.TriangleLogSaving.Mv01.Psum

open Filter Topology Finset MeasureTheory
open scoped BigOperators Classical

namespace Mv01Sum1

def Qset (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun q =>
    n < 2 * q ∧ 4 * q ≤ 3 * n ∧ ¬ (n - q).Prime ∧ n < (n - q).minFac ^ 3

noncomputable def wfn (n q : ℕ) : ℝ :=
  if (n - q).minFac ^ 5 ≤ n ^ 2 then (-7 : ℝ) else 3

noncomputable def wpfn (n p : ℕ) : ℝ :=
  if p ^ 5 ≤ n ^ 2 then (-7 : ℝ) else 3

noncomputable def Pall (n : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ (Nat.sqrt (n / 2))).filter Nat.Prime

def lpf (n p : ℕ) : ℕ := max p (n / (4 * p))
def upf (n p : ℕ) : ℕ := n / (2 * p)

def Tset (n p : ℕ) : Finset ℕ :=
  (Finset.Ioc (lpf n p) (upf n p)).filter Nat.Prime

lemma q_decomp {n q : ℕ} (hn : 4 ^ 12 ≤ n) (hq : q ∈ Qset n) :
    let x := n - q
    let p := x.minFac
    let t := x / p
    p.Prime ∧ t.Prime ∧ x = p * t ∧ p ≤ t ∧ n < p ^ 3 ∧ p ≤ Nat.sqrt (n / 2) ∧
    n ≤ 4 * (p * t) ∧ 2 * (p * t) < n ∧ q = n - p * t ∧ n / 2 < q ∧ 4 * q ≤ 3 * n := by
  have hqf := Finset.mem_filter.mp hq
  have hqn : q < n := Finset.mem_range.mp hqf.1
  obtain ⟨h2q, h4q, hnp, hmf3⟩ := hqf.2
  dsimp only
  set x := n - q
  set p := x.minFac
  set t := x / p
  have hx_lo : n ≤ 4 * x := by omega
  have hx_hi : 2 * x < n := by omega
  have hx2 : 2 ≤ x := by omega
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hmul : p * t = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hp_sq : p * p ≤ x := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hpt : p ≤ t := Nat.le_of_mul_le_mul_left (hmul.symm ▸ hp_sq) hp.pos
  have ht : t.Prime := by
    by_contra htnp
    have ht1 : 1 < t := by have := hp.two_le; omega
    have htm_dvd : t.minFac ∣ x := dvd_trans (Nat.minFac_dvd t) ⟨p, by rw [← hmul, mul_comm]⟩
    have htm_p : t.minFac.Prime := Nat.minFac_prime (by omega)
    have hp_le_tm : p ≤ t.minFac := Nat.minFac_le_of_dvd htm_p.two_le htm_dvd
    have htm_sq : t.minFac ^ 2 ≤ t := Nat.minFac_sq_le_self (by omega) htnp
    have hcube : p ^ 3 ≤ x := by
      calc p ^ 3 = p * p ^ 2 := by ring
        _ ≤ p * t.minFac ^ 2 := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp_le_tm 2)
        _ ≤ p * t := Nat.mul_le_mul_left p htm_sq
        _ = x := hmul
    omega
  have hp_sqrt : p ≤ Nat.sqrt (n / 2) := Nat.le_sqrt.mpr (by omega)
  exact ⟨hp, ht, hmul.symm, hpt, hmf3, hp_sqrt, by linarith,
    by linarith, by omega, by omega, h4q⟩

lemma p_t_mem_Q {n p t : ℕ} (hp : p.Prime) (ht : t.Prime)
    (hpt : p < t) (hmf3 : n < p ^ 3) (hlo : n < 4 * (p * t)) (hhi : 2 * (p * t) < n) :
    n - p * t ∈ Qset n ∧ (n - (n - p * t)).minFac = p := by
  have hx : n - (n - p * t) = p * t := by omega
  have hmf : (p * t).minFac = p := by
    apply le_antisymm
    · exact Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p t)
    · have hmp : (p * t).minFac.Prime := Nat.minFac_prime (by have := hp.two_le; have := ht.two_le; nlinarith)
      have hdvd := Nat.minFac_dvd (p * t)
      rcases hmp.dvd_mul.mp hdvd with h1 | h2
      · rw [((Nat.dvd_prime hp).mp h1).resolve_left hmp.ne_one]
      · rw [((Nat.dvd_prime ht).mp h2).resolve_left hmp.ne_one]; exact hpt.le
  have hnp : ¬ (p * t).Prime := by
    rw [Nat.prime_mul_iff]
    exact fun h => h.elim (fun e => ht.ne_one e.2) (fun e => hp.ne_one e.2)
  have hlt_n : p * t < n := by omega
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.mul_pos hp.pos ht.pos; omega),
    by omega, by omega, by rw [hx]; exact hnp, by rw [hx, hmf]; exact hmf3⟩, by rw [hx, hmf]⟩

lemma coprime_of_dvd_q {n p t m : ℕ} (hp : p.Prime) (ht : t.Prime)
    (hm1 : 1 ≤ m) (hmp : m < p) (hpt : p ≤ t) (hx : p * t < n)
    (hd : m ∣ n - p * t) : m.Coprime n := by
  by_contra hnc
  set g := Nat.gcd m n
  have hg_gt : 1 < g := by
    by_contra hle
    have : g = 1 := by have := Nat.gcd_pos_of_pos_left n hm1; omega
    exact hnc this
  have hgm : g ∣ m := Nat.gcd_dvd_left m n
  have hgn : g ∣ n := Nat.gcd_dvd_right m n
  have hgd : g ∣ n - p * t := dvd_trans hgm hd
  have hgpt : g ∣ p * t := by
    have : p * t = n - (n - p * t) := by omega
    rw [this]; exact Nat.dvd_sub hgn hgd
  have hgp_pr := Nat.minFac_prime (by omega : g ≠ 1)
  have hgp_dvd : g.minFac ∣ p * t := dvd_trans (Nat.minFac_dvd g) hgpt
  have hgp_le : g.minFac ≤ m := (Nat.minFac_le (by omega)).trans (Nat.le_of_dvd hm1 hgm)
  rcases hgp_pr.dvd_mul.mp hgp_dvd with h1 | h2
  · have := ((Nat.dvd_prime hp).mp h1).resolve_left hgp_pr.ne_one; omega
  · have := ((Nat.dvd_prime ht).mp h2).resolve_left hgp_pr.ne_one; omega

lemma S_expand_div_ge2 (c q : ℕ) (hq : 2 ≤ q) :
    (∑ k ∈ q.divisors.filter (· ≤ c),
      (ArithmeticFunction.moebius k : ℝ) *
        (Real.log ((q / k : ℕ) : ℝ) -
          ∑ e ∈ (q / k).divisors.filter (· ≤ c), ArithmeticFunction.vonMangoldt e)) / Real.log q =
      (∑ k ∈ Finset.Icc 1 c, (ArithmeticFunction.moebius k : ℝ) * (if k ∣ q then (1 : ℝ) else 0)) -
      Real.log c * (∑ k ∈ Finset.Icc 1 c,
        (ArithmeticFunction.moebius k : ℝ) * (if k ∣ q then (1 : ℝ) / Real.log q else 0)) +
      (∑ k ∈ Finset.Icc 1 c,
        (ArithmeticFunction.moebius k : ℝ) * (Real.log c - Real.log k) *
          (if k ∣ q then (1 : ℝ) / Real.log q else 0)) -
      (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
        (ArithmeticFunction.moebius k : ℝ) * ArithmeticFunction.vonMangoldt e *
          (if k * e ∣ q then (1 : ℝ) / Real.log q else 0)) := by
  have hlog : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < q by omega))).ne'
  have hfilt (m : ℕ) (hm : 1 ≤ m) :
      m.divisors.filter (· ≤ c) = (Finset.Icc 1 c).filter (· ∣ m) := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd, _⟩, hle⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hm, hle⟩, hd⟩
    · rintro ⟨⟨h1, hle⟩, hd⟩; exact ⟨⟨hd, by omega⟩, hle⟩
  have hS : (∑ k ∈ q.divisors.filter (· ≤ c),
        (ArithmeticFunction.moebius k : ℝ) *
          (Real.log ((q / k : ℕ) : ℝ) -
            ∑ e ∈ (q / k).divisors.filter (· ≤ c), ArithmeticFunction.vonMangoldt e)) =
      (∑ k ∈ Finset.Icc 1 c,
        if k ∣ q then (ArithmeticFunction.moebius k : ℝ) * (Real.log q - Real.log k) else 0) -
      (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
        if k * e ∣ q then (ArithmeticFunction.moebius k : ℝ) * ArithmeticFunction.vonMangoldt e else 0) := by
    rw [hfilt q (by omega), Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hkd : k ∣ q
    · rw [ite_eq_left hkd, ite_eq_left hkd, mul_sub]
      have hqk_pos : 1 ≤ q / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkd) hk1
      have hlog' : Real.log ((q / k : ℕ) : ℝ) = Real.log q - Real.log k := by
        rw [Nat.cast_div hkd (by exact_mod_cast (show k ≠ 0 by omega)),
          Real.log_div (by exact_mod_cast (show q ≠ 0 by omega))
            (by exact_mod_cast (show k ≠ 0 by omega))]
      rw [hlog', hfilt (q / k) hqk_pos, Finset.sum_filter, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      have hiff : e ∣ q / k ↔ k * e ∣ q := by
        constructor
        · rintro ⟨t, ht⟩; exact ⟨t, by rw [← Nat.mul_div_cancel' hkd, ht]; ring⟩
        · rintro ⟨t, ht⟩
          exact ⟨t, Nat.eq_of_mul_eq_mul_left hk1 (by rw [Nat.mul_div_cancel' hkd, ht]; ring)⟩
      by_cases hed : e ∣ q / k
      · rw [ite_eq_left hed, ite_eq_left (hiff.mp hed)]
      · rw [ite_eq_right hed, ite_eq_right (fun h => hed (hiff.mpr h)), mul_zero]
    · rw [ite_eq_right hkd, ite_eq_right hkd, zero_sub, eq_comm, neg_eq_zero]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [ite_eq_right (fun h => hkd (dvd_trans (dvd_mul_right k e) h))]
  rw [hS, sub_div, Finset.sum_div, Finset.sum_div]
  simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hkd : k ∣ q
  · simp only [ite_eq_left hkd]
    have hinner : (∑ e ∈ Finset.Icc 1 c,
          (if k * e ∣ q then (ArithmeticFunction.moebius k : ℝ) * ArithmeticFunction.vonMangoldt e else 0) / Real.log q) =
        ∑ e ∈ Finset.Icc 1 c,
          (ArithmeticFunction.moebius k : ℝ) * ArithmeticFunction.vonMangoldt e *
            (if k * e ∣ q then (1 : ℝ) / Real.log q else 0) :=
      Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [hinner]; field_simp [hlog]; ring
  · simp only [ite_eq_right hkd, zero_div, mul_zero, sub_zero, add_zero]
    congr 1; refine Finset.sum_congr rfl fun e _ => ?_
    simp [show ¬ k * e ∣ q from fun h => hkd (dvd_trans (dvd_mul_right k e) h)]

lemma floor_cbrt_lt_iff {n p : ℕ} :
    ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p ↔ n < p ^ 3 := by
  constructor
  · intro h
    have h1 : (n : ℝ) ^ (1 / 3 : ℝ) < (p : ℝ) := (Nat.floor_lt (by positivity)).mp h
    have h2 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) < (p : ℝ) ^ (3 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
    rw [← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact_mod_cast h2
  · intro h
    refine (Nat.floor_lt (by positivity)).mpr ?_
    have h1 : (n : ℝ) < (p : ℝ) ^ (3 : ℝ) := by exact_mod_cast h
    have h2 : (n : ℝ) ^ (1 / 3 : ℝ) < ((p : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
    rw [← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2

lemma wfn_abs_le (n q : ℕ) : |wfn n q| ≤ 7 := by
  unfold wfn; split_ifs <;> norm_num

lemma wpfn_abs_le (n p : ℕ) : |wpfn n p| ≤ 7 := by
  unfold wpfn; split_ifs <;> norm_num

lemma q_rect_decomp {n : ℕ} (hn : 4 ^ 12 ≤ n) (F : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hFQ : ∀ q ∈ Qset n, |F q| ≤ M)
    (hFT : ∀ p ∈ Pall n, ∀ t ∈ Tset n p, |F (n - p * t)| ≤ M) :
    |(∑ q ∈ Qset n, wfn n q * F q) -
      ∑ p ∈ Pall n, wpfn n p * ∑ t ∈ Tset n p, F (n - p * t)| ≤
      21 * M * Real.sqrt (n : ℝ) := by
  let Qgood := (Qset n).filter fun q => (n - q).minFac < (n - q) / (n - q).minFac ∧ n < 4 * (n - q)
  let Qbad := (Qset n).filter fun q => ¬ ((n - q).minFac < (n - q) / (n - q).minFac ∧ n < 4 * (n - q))
  let Ppairs := ((Pall n).sigma (Tset n)).filter fun pt => 2 * (pt.1 * pt.2) < n
  let Pbad := ((Pall n).sigma (Tset n)).filter fun pt => ¬ (2 * (pt.1 * pt.2) < n)
  have hQsplit : (∑ q ∈ Qset n, wfn n q * F q) =
      (∑ q ∈ Qgood, wfn n q * F q) + (∑ q ∈ Qbad, wfn n q * F q) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hPsplit : (∑ p ∈ Pall n, wpfn n p * ∑ t ∈ Tset n p, F (n - p * t)) =
      (∑ pt ∈ Ppairs, wpfn n pt.1 * F (n - pt.1 * pt.2)) +
      (∑ pt ∈ Pbad, wpfn n pt.1 * F (n - pt.1 * pt.2)) := by
    have heq : (∑ p ∈ Pall n, wpfn n p * ∑ t ∈ Tset n p, F (n - p * t)) =
        ∑ pt ∈ (Pall n).sigma (Tset n), wpfn n pt.1 * F (n - pt.1 * pt.2) := by
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    rw [heq]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hbij : (∑ q ∈ Qgood, wfn n q * F q) =
      ∑ pt ∈ Ppairs, wpfn n pt.1 * F (n - pt.1 * pt.2) := by
    refine Finset.sum_nbij' (fun q => ⟨(n - q).minFac, (n - q) / (n - q).minFac⟩)
      (fun pt => n - pt.1 * pt.2) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      have hqf := Finset.mem_filter.mp hq
      obtain ⟨hp, ht, hmul, _, hmf3, hpsq, _, hhi, _, _, _⟩ := q_decomp hn hqf.1
      have hlt_pt := hqf.2.1
      have hlo_q := hqf.2.2
      have h4d : n / (4 * (n - q).minFac) < (n - q) / (n - q).minFac := by
        have hp_pos : 0 < (n - q).minFac := hp.pos
        have hlt4 : n < 4 * (n - q).minFac * ((n - q) / (n - q).minFac) := by
          rw [mul_assoc, ← hmul]; exact hlo_q
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
      have h2d : (n - q) / (n - q).minFac ≤ upf n (n - q).minFac := by
        unfold upf; exact (Nat.le_div_iff_mul_le (by have := hp.pos; omega)).mpr (by
          rw [mul_comm, mul_assoc, ← hmul]; exact by rw [hmul]; exact hhi.le)
      refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨floor_cbrt_lt_iff.mpr hmf3, hpsq⟩, hp⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨max_lt hlt_pt h4d, h2d⟩, ht⟩⟩, ?_⟩
      exact hhi
    · intro ⟨p, t⟩ hpt
      have hf := Finset.mem_filter.mp hpt
      have hsig := Finset.mem_sigma.mp hf.1
      have hpf := Finset.mem_filter.mp hsig.1
      have htf := Finset.mem_filter.mp hsig.2
      have hp := hpf.2; have ht := htf.2
      have hmf3 := floor_cbrt_lt_iff.mp (Finset.mem_Ioc.mp hpf.1).1
      have hlt_l := (Finset.mem_Ioc.mp htf.1).1
      have hpt_lt : p < t := lt_of_le_of_lt (le_max_left _ _) hlt_l
      have h4_lt : n / (4 * p) < t := lt_of_le_of_lt (le_max_right _ _) hlt_l
      have hlo : n < 4 * (p * t) := by
        have h1 : n / (4 * p) + 1 ≤ t := h4_lt
        have h2 : n < 4 * p * (n / (4 * p) + 1) := by
          have hd := Nat.div_add_mod n (4 * p)
          have hm := Nat.mod_lt n (Nat.mul_pos (by decide : 0 < 4) hp.pos)
          rw [mul_add, mul_one]; linarith
        have h3 : 4 * p * (n / (4 * p) + 1) ≤ 4 * p * t := Nat.mul_le_mul_left _ h1
        linarith
      have hhi2 : 2 * (p * t) < n := hf.2
      obtain ⟨hmem, hmf⟩ := p_t_mem_Q hp ht hpt_lt hmf3 hlo hhi2
      have hx : n - (n - p * t) = p * t := by omega
      have hdiv : (p * t) / p = t := Nat.mul_div_cancel_left t hp.pos
      rw [hx] at hmf
      exact Finset.mem_filter.mpr ⟨hmem, by
        change (n - (n - p * t)).minFac < (n - (n - p * t)) / (n - (n - p * t)).minFac ∧
          n < 4 * (n - (n - p * t))
        rw [hx, hmf, hdiv]; exact ⟨hpt_lt, hlo⟩⟩
    · intro q hq
      obtain ⟨_, _, hmul, _, _, _, _, _, hqeq, _, _⟩ := q_decomp hn (Finset.mem_filter.mp hq).1
      exact hqeq.symm
    · intro ⟨p, t⟩ hpt
      have hf := Finset.mem_filter.mp hpt
      have hsig := Finset.mem_sigma.mp hf.1
      have hp := (Finset.mem_filter.mp hsig.1).2
      have ht := (Finset.mem_filter.mp hsig.2).2
      have hmf3 := floor_cbrt_lt_iff.mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hsig.1).1).1
      have hlt_l := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hsig.2).1).1
      have hpt_lt : p < t := lt_of_le_of_lt (le_max_left _ _) hlt_l
      have h4_lt : n / (4 * p) < t := lt_of_le_of_lt (le_max_right _ _) hlt_l
      have hlo : n < 4 * (p * t) := by
        have h1 : n / (4 * p) + 1 ≤ t := h4_lt
        have h2 : n < 4 * p * (n / (4 * p) + 1) := by
          have hd := Nat.div_add_mod n (4 * p)
          have hm := Nat.mod_lt n (Nat.mul_pos (by decide : 0 < 4) hp.pos)
          rw [mul_add, mul_one]; linarith
        have h3 : 4 * p * (n / (4 * p) + 1) ≤ 4 * p * t := Nat.mul_le_mul_left _ h1
        linarith
      have hhi2 : 2 * (p * t) < n := hf.2
      obtain ⟨_, hmf⟩ := p_t_mem_Q hp ht hpt_lt hmf3 hlo hhi2
      have hx : n - (n - p * t) = p * t := by omega
      have hdiv : (p * t) / p = t := Nat.mul_div_cancel_left t hp.pos
      rw [hx] at hmf
      exact Sigma.ext (by change (n - (n - p * t)).minFac = p; rw [hx]; exact hmf)
        (heq_of_eq (by change (n - (n - p * t)) / (n - (n - p * t)).minFac = t; rw [hx, hmf, hdiv]))
    · intro q hq
      obtain ⟨_, _, _, _, _, _, _, _, hqeq, _, _⟩ := q_decomp hn (Finset.mem_filter.mp hq).1
      dsimp only [wfn, wpfn]
      rw [← hqeq]
  have hQbad_card : (Qbad.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    let Qdiag := Qbad.filter fun q => (n - q).minFac = (n - q) / (n - q).minFac
    let Q4 := Qbad.filter fun q => n = 4 * (n - q)
    have hsub : Qbad ⊆ Qdiag ∪ Q4 := fun q hq => by
      have hf := Finset.mem_filter.mp hq
      obtain ⟨_, _, _, hpt, _, _, hlo, _, _, _, _⟩ := q_decomp hn hf.1
      by_cases h1 : (n - q).minFac = (n - q) / (n - q).minFac
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, by omega⟩)
    have hdiag_le : Qdiag.card ≤ Nat.sqrt n := by
      have hinj : Set.InjOn (fun q => (n - q).minFac) (Qdiag : Set ℕ) := fun q1 h1 q2 h2 heq => by
        have hd1 := (Finset.mem_filter.mp h1).2
        have hd2 := (Finset.mem_filter.mp h2).2
        obtain ⟨_, _, hm1, _, _, _, _, _, hq1, _, _⟩ := q_decomp hn (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
        obtain ⟨_, _, hm2, _, _, _, _, _, hq2, _, _⟩ := q_decomp hn (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
        dsimp only at heq
        calc q1 = n - (n - q1).minFac * ((n - q1) / (n - q1).minFac) := hq1
          _ = n - (n - q1).minFac * (n - q1).minFac := by rw [← hd1]
          _ = n - (n - q2).minFac * (n - q2).minFac := by rw [heq]
          _ = n - (n - q2).minFac * ((n - q2) / (n - q2).minFac) :=
              congrArg (fun k => n - (n - q2).minFac * k) hd2
          _ = q2 := hq2.symm
      have him_sub : Qdiag.image (fun q => (n - q).minFac) ⊆ Finset.Icc 1 (Nat.sqrt n) := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hpr, _, _, _, _, hpsq, _, _, _, _, _⟩ :=
          q_decomp hn (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact Finset.mem_Icc.mpr ⟨hpr.pos, hpsq.trans (Nat.sqrt_le_sqrt (by omega))⟩
      calc Qdiag.card = (Qdiag.image (fun q => (n - q).minFac)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_le_card him_sub
        _ = Nat.sqrt n := by simp
    have h4_le : Q4.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun q1 h1 q2 h2 => ?_
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      have hq1_lt : q1 < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1
      have hq2_lt : q2 < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1
      omega
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
    have hnat : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact_mod_cast Nat.sqrt_le' n
    have hcard_n : Qbad.card ≤ Nat.sqrt n + 1 := by
      have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le Qdiag Q4)
      omega
    have hcard_r : (Qbad.card : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 := by exact_mod_cast hcard_n
    linarith
  have hPbad_card : (Pbad.card : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hinj : Set.InjOn (fun pt : (Σ _ : ℕ, ℕ) => pt.1) (Pbad : Set (Σ _ : ℕ, ℕ)) := by
      intro ⟨p1, t1⟩ h1 ⟨p2, t2⟩ h2 heq
      dsimp only at heq; subst heq
      have hge1 := (Finset.mem_filter.mp h1).2
      have hge2 := (Finset.mem_filter.mp h2).2
      have hle1 : 2 * (p1 * t1) ≤ n := by
        have ht1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h1).1).2).1).2
        unfold upf at ht1
        have hp_pos := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h1).1).1).2.pos
        have := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) hp_pos)).mp ht1; linarith
      have hle2 : 2 * (p1 * t2) ≤ n := by
        have ht2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h2).1).2).1).2
        unfold upf at ht2
        have hp_pos := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h2).1).1).2.pos
        have := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) hp_pos)).mp ht2; linarith
      have hp_pos := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h1).1).1).2.pos
      have ht_eq : t1 = t2 := by nlinarith
      subst ht_eq; rfl
    have him_sub : Pbad.image (fun pt => pt.1) ⊆ Finset.Icc 1 (Nat.sqrt n) := by
      intro p hp
      obtain ⟨⟨p', t'⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
      have hpf := Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hmem).1).1
      exact Finset.mem_Icc.mpr ⟨hpf.2.pos,
        (Finset.mem_Ioc.mp hpf.1).2.trans (Nat.sqrt_le_sqrt (by omega))⟩
    calc (Pbad.card : ℝ) = ((Pbad.image (fun pt => pt.1)).card : ℝ) := by
          rw [Finset.card_image_of_injOn hinj]
      _ ≤ ((Finset.Icc 1 (Nat.sqrt n)).card : ℝ) := by exact_mod_cast Finset.card_le_card him_sub
      _ = (Nat.sqrt n : ℝ) := by simp
      _ ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          exact_mod_cast Nat.sqrt_le' n
  have hb1 : |∑ q ∈ Qbad, wfn n q * F q| ≤ 14 * M * Real.sqrt (n : ℝ) := by
    calc |∑ q ∈ Qbad, wfn n q * F q|
        ≤ ∑ q ∈ Qbad, |wfn n q| * |F q| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
      _ ≤ ∑ _q ∈ Qbad, 7 * M := Finset.sum_le_sum fun q hq =>
          mul_le_mul (wfn_abs_le n q) (hFQ q (Finset.mem_filter.mp hq).1) (abs_nonneg _) (by norm_num)
      _ = (Qbad.card : ℝ) * (7 * M) := by simp
      _ ≤ 2 * Real.sqrt (n : ℝ) * (7 * M) := by gcongr
      _ = 14 * M * Real.sqrt (n : ℝ) := by ring
  have hb2 : |∑ pt ∈ Pbad, wpfn n pt.1 * F (n - pt.1 * pt.2)| ≤ 7 * M * Real.sqrt (n : ℝ) := by
    calc |∑ pt ∈ Pbad, wpfn n pt.1 * F (n - pt.1 * pt.2)|
        ≤ ∑ pt ∈ Pbad, |wpfn n pt.1| * |F (n - pt.1 * pt.2)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
      _ ≤ ∑ _pt ∈ Pbad, 7 * M := Finset.sum_le_sum fun ⟨p, t⟩ hpt => by
          have hs := Finset.mem_sigma.mp (Finset.mem_filter.mp hpt).1
          exact mul_le_mul (wpfn_abs_le n p) (hFT p hs.1 t hs.2) (abs_nonneg _) (by norm_num)
      _ = (Pbad.card : ℝ) * (7 * M) := by simp
      _ ≤ Real.sqrt (n : ℝ) * (7 * M) := by gcongr
      _ = 7 * M * Real.sqrt (n : ℝ) := by ring
  rw [hQsplit, hPsplit, hbij, add_sub_add_left_eq_sub]
  linarith [abs_sub (∑ q ∈ Qbad, wfn n q * F q) (∑ pt ∈ Pbad, wpfn n pt.1 * F (n - pt.1 * pt.2))]


lemma sqrt_upf_sum_le {n : ℕ} (hn : 4 ^ 12 ≤ n) :
    ∑ p ∈ Pall n, Real.sqrt (upf n p : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hM_sq : 1 ≤ Nat.sqrt (n / 2) := Nat.le_sqrt.mpr (by omega)
  calc ∑ p ∈ Pall n, Real.sqrt (upf n p : ℝ)
      ≤ ∑ p ∈ Finset.Icc 1 (Nat.sqrt (n / 2)), Real.sqrt ((n : ℝ) / (p : ℝ)) := by
        refine (Finset.sum_le_sum fun p hp => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.pos,
              (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩)
            (fun _ _ _ => Real.sqrt_nonneg _))
        refine Real.sqrt_le_sqrt ?_
        have hpr := (Finset.mem_filter.mp hp).2
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        rw [le_div_iff₀ hp0]
        have h1 : upf n p * (2 * p) ≤ n := Nat.div_mul_le_self n (2 * p)
        have h1r : 2 * ((upf n p : ℝ) * (p : ℝ)) ≤ (n : ℝ) := by
          exact_mod_cast (by linarith : 2 * (upf n p * p) ≤ n)
        linarith
    _ = Real.sqrt (n : ℝ) * ∑ p ∈ Finset.Icc 1 (Nat.sqrt (n / 2)), (1 : ℝ) / Real.sqrt (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by
          rw [Real.sqrt_div hn0.le, mul_one_div]
    _ ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (Nat.sqrt (n / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left (Mv01Psum.inv_sqrt_sum_le _ hM_sq) (Real.sqrt_nonneg _)
    _ ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
        have hs : Real.sqrt (Nat.sqrt (n / 2) : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 : (Nat.sqrt (n / 2) : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) hn0.le]
            exact_mod_cast (Nat.sqrt_le' (n / 2)).trans (Nat.div_le_self n 2)
          calc Real.sqrt (Nat.sqrt (n / 2) : ℝ) ≤ Real.sqrt ((n : ℝ) ^ (1 / 2 : ℝ)) := Real.sqrt_le_sqrt h1
            _ = (n : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]; norm_num
        rw [show Real.sqrt (n : ℝ) * (2 * Real.sqrt (Nat.sqrt (n / 2) : ℝ)) =
          2 * (Real.sqrt (n : ℝ) * Real.sqrt (Nat.sqrt (n / 2) : ℝ)) by ring]
        calc 2 * (Real.sqrt (n : ℝ) * Real.sqrt (Nat.sqrt (n / 2) : ℝ))
            ≤ 2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
              rw [Real.sqrt_eq_rpow]; gcongr
          _ = 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hn0]; norm_num

lemma rpow_mul_log_pow_le {x α : ℝ} {k : ℕ} (hx : 1 ≤ x) (hα : 0 < α) (hk : 0 < k) :
    x ^ (-α) * (Real.log x) ^ k ≤ ((k : ℝ) / α) ^ k := by
  have hx0 : 0 < x := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : Real.log x ≤ ((k : ℝ) / α) * x ^ (α / (k : ℝ)) := by
    have h0 := Mv01Psum.log_le_rpow hx0 (div_pos hα hk_pos)
    have hrew : x ^ (α / (k : ℝ)) / (α / (k : ℝ)) = ((k : ℝ) / α) * x ^ (α / (k : ℝ)) := by
      field_simp [hα.ne', hk_pos.ne']
    linarith
  have h2 : (Real.log x) ^ k ≤ ((k : ℝ) / α) ^ k * x ^ α := by
    calc (Real.log x) ^ k ≤ (((k : ℝ) / α) * x ^ (α / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (Real.log_nonneg hx) h1 k
      _ = ((k : ℝ) / α) ^ k * (x ^ (α / (k : ℝ))) ^ (k : ℕ) := mul_pow _ _ _
      _ = ((k : ℝ) / α) ^ k * x ^ α := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, div_mul_cancel₀ α hk_pos.ne']
  calc x ^ (-α) * (Real.log x) ^ k
      ≤ x ^ (-α) * (((k : ℝ) / α) ^ k * x ^ α) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx0.le _)
    _ = ((k : ℝ) / α) ^ k * (x ^ (-α) * x ^ α) := by ring
    _ = ((k : ℝ) / α) ^ k := by rw [← Real.rpow_add hx0]; simp


private lemma tset_hint_hi {n p : ℕ} (hl2 : 2 ≤ lpf n p) (hlu : lpf n p ≤ upf n p)
    (hp_pos : (0 : ℝ) < (p : ℝ)) (hlog_np_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (n : ℝ) - Real.log (p : ℝ))
    (hln10 : (10 : ℝ) ≤ Real.log (n : ℝ))
    (hlen_hi : (upf n p : ℝ) - (lpf n p : ℝ) ≤ (n : ℝ) / (4 * (p : ℝ)) + 1)
    (hlog_lo : Real.log (n : ℝ) - Real.log (p : ℝ) - 9 / 4 ≤ Real.log (lpf n p : ℝ))
    (hcont : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume (lpf n p : ℝ) (upf n p : ℝ)) :
    (∫ t in (lpf n p : ℝ)..(upf n p : ℝ), 1 / Real.log t) ≤
      (n : ℝ) / (4 * (p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) +
        5 * (n : ℝ) / ((p : ℝ) * (Real.log (n : ℝ)) ^ 2) + 2 := by
  have hlog_lp_pos : 0 < Real.log (lpf n p : ℝ) := by linarith
  have hlog_np_pos : 0 < Real.log (n : ℝ) - Real.log (p : ℝ) := by linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := Mv01Psum.log_two_ge_half
  have h1l2 : 1 / Real.log (lpf n p : ℝ) ≤ 2 := by
    have : Real.log 2 ≤ Real.log (lpf n p : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hl2)
    rw [div_le_iff₀ hlog_lp_pos]; linarith
  have hgap : 1 / Real.log (lpf n p : ℝ) - 1 / (Real.log (n : ℝ) - Real.log (p : ℝ)) ≤
      18 / (Real.log (n : ℝ)) ^ 2 := by
    have hsub : 1 / Real.log (lpf n p : ℝ) - 1 / (Real.log (n : ℝ) - Real.log (p : ℝ)) =
        ((Real.log (n : ℝ) - Real.log (p : ℝ)) - Real.log (lpf n p : ℝ)) /
          (Real.log (lpf n p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) := by
      rw [div_sub_div 1 1 hlog_lp_pos.ne' hlog_np_pos.ne']; ring
    have hden_ge : (Real.log (n : ℝ)) ^ 2 / 8 ≤
        Real.log (lpf n p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ)) := by
      have h1 : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ Real.log (lpf n p : ℝ) := by linarith
      have hm := mul_le_mul h1 hlog_np_ge (by linarith) (by linarith)
      linarith [show (1 / 4 : ℝ) * Real.log (n : ℝ) * ((1 / 2 : ℝ) * Real.log (n : ℝ)) =
        (Real.log (n : ℝ)) ^ 2 / 8 by ring]
    have hnum : (Real.log (n : ℝ) - Real.log (p : ℝ)) - Real.log (lpf n p : ℝ) ≤ 9 / 4 := by linarith
    rw [hsub]
    calc ((Real.log (n : ℝ) - Real.log (p : ℝ)) - Real.log (lpf n p : ℝ)) /
            (Real.log (lpf n p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ)))
        ≤ (9 / 4) / ((Real.log (n : ℝ)) ^ 2 / 8) :=
          div_le_div₀ (by norm_num) hnum (by positivity) hden_ge
      _ = 18 / (Real.log (n : ℝ)) ^ 2 := by ring
  have hmul_hi := mul_le_mul_of_nonneg_right hlen_hi (div_nonneg zero_le_one hlog_lp_pos.le)
  have h1 : (∫ t in (lpf n p : ℝ)..(upf n p : ℝ), 1 / Real.log t) ≤
      ((n : ℝ) / (4 * (p : ℝ)) + 1) * (1 / Real.log (lpf n p : ℝ)) :=
    calc ∫ t in (lpf n p : ℝ)..(upf n p : ℝ), 1 / Real.log t
        ≤ ∫ _t in (lpf n p : ℝ)..(upf n p : ℝ), 1 / Real.log (lpf n p : ℝ) :=
          intervalIntegral.integral_mono_on (by exact_mod_cast hlu) hcont intervalIntegrable_const
            fun t ht => by
              have hl2r : (2 : ℝ) ≤ (lpf n p : ℝ) := by exact_mod_cast hl2
              exact one_div_le_one_div_of_le hlog_lp_pos (Real.log_le_log (by linarith) ht.1)
      _ = ((upf n p : ℝ) - (lpf n p : ℝ)) * (1 / Real.log (lpf n p : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ((n : ℝ) / (4 * (p : ℝ)) + 1) * (1 / Real.log (lpf n p : ℝ)) := hmul_hi
  have hterm : (n : ℝ) / (4 * (p : ℝ)) *
      (1 / Real.log (lpf n p : ℝ) - 1 / (Real.log (n : ℝ) - Real.log (p : ℝ))) ≤
      (n : ℝ) / (4 * (p : ℝ)) * (18 / (Real.log (n : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left hgap (by positivity)
  have hrew : (n : ℝ) / (4 * (p : ℝ)) * (1 / (Real.log (n : ℝ) - Real.log (p : ℝ))) =
      (n : ℝ) / (4 * (p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) := by
    rw [mul_one_div, div_div]
  have h5 : (n : ℝ) / (4 * (p : ℝ)) * (18 / (Real.log (n : ℝ)) ^ 2) ≤
      5 * (n : ℝ) / ((p : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
    rw [show (n : ℝ) / (4 * (p : ℝ)) * (18 / (Real.log (n : ℝ)) ^ 2) =
      (9 / 2 : ℝ) * ((n : ℝ) / ((p : ℝ) * (Real.log (n : ℝ)) ^ 2)) by ring,
      show 5 * (n : ℝ) / ((p : ℝ) * (Real.log (n : ℝ)) ^ 2) =
      5 * ((n : ℝ) / ((p : ℝ) * (Real.log (n : ℝ)) ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith [show ((n : ℝ) / (4 * (p : ℝ)) + 1) * (1 / Real.log (lpf n p : ℝ)) =
    (n : ℝ) / (4 * (p : ℝ)) * (1 / (Real.log (n : ℝ) - Real.log (p : ℝ))) +
    (n : ℝ) / (4 * (p : ℝ)) * (1 / Real.log (lpf n p : ℝ) - 1 / (Real.log (n : ℝ) - Real.log (p : ℝ))) +
    1 / Real.log (lpf n p : ℝ) by ring]

lemma tset_count_bounds {Cp : ℝ} (hCp : 0 < Cp)
    (hpa : ∀ q a l u : ℕ, 1 ≤ q → Nat.Coprime a q → 2 ≤ l → l ≤ u →
      |(∑ _p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ)) -
        (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) / (q.totient : ℝ)| ≤
        Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2)
    {n p : ℕ} (hn : 4 ^ 12 ≤ n) (hp : p ∈ Pall n)
    (hp_half : 2 * p ≤ Nat.sqrt n) :
    let E := Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2
    (n : ℝ) / (4 * (p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) - E ≤
      ∑ _t ∈ Tset n p, (1 : ℝ) ∧
    (∑ _t ∈ Tset n p, (1 : ℝ)) ≤
      (n : ℝ) / (4 * (p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) +
        5 * (n : ℝ) / ((p : ℝ) * (Real.log (n : ℝ)) ^ 2) + E := by
  intro E
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hln10 : (10 : ℝ) ≤ Real.log (n : ℝ) := Mv01Psum.log_n_ge_10 hn
  have hpf := Finset.mem_filter.mp hp
  have hpr := hpf.2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
  have hp_gt : ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p := (Finset.mem_Ioc.mp hpf.1).1
  have h256 : (256 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have : (256 : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast (show 256 ^ 3 ≤ n by omega)
    have h := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [show ((256 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 256 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num] at h
    exact h
  have hp256 : (256 : ℝ) ≤ (p : ℝ) :=
    h256.trans (Nat.floor_lt (by positivity) |>.mp hp_gt).le
  have h4p2 : 4 * p * p ≤ n := by
    have := Nat.sqrt_le n; nlinarith
  have hlp_eq : lpf n p = n / (4 * p) := by
    unfold lpf
    refine max_eq_right ?_
    exact (Nat.le_div_iff_mul_le (by have := hpr.pos; omega)).mpr (by linarith)
  have hl2 : 2 ≤ lpf n p := by
    rw [hlp_eq]
    have hdiv : p ≤ n / (4 * p) :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 4) hpr.pos)).mpr (by linarith : p * (4 * p) ≤ n)
    exact hpr.two_le.trans hdiv
  have hlu : lpf n p ≤ upf n p := by
    rw [hlp_eq]; unfold upf; exact Nat.div_le_div_left (by omega) (Nat.mul_pos (by decide : 0 < 2) hpr.pos)
  have hup_ge2 : (2 : ℝ) ≤ (upf n p : ℝ) := by exact_mod_cast (hl2.trans hlu)
  have hpa0 := hpa 1 1 (lpf n p) (upf n p) (by decide) (by decide) hl2 hlu
  simp only [Nat.mod_one, and_true, Nat.totient_one, Nat.cast_one, div_one, mul_one] at hpa0
  have hlog2u : Real.log (2 * (upf n p : ℝ)) ≤ Real.log (n : ℝ) := by
    refine Real.log_le_log (by linarith) ?_
    have h1 : upf n p * (2 * p) ≤ n := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) hpr.pos)).mp le_rfl
    have h1r : 2 * (p : ℝ) * (upf n p : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by linarith : 2 * p * upf n p ≤ n)
    nlinarith
  have hlog2u_nn : 0 ≤ Real.log (2 * (upf n p : ℝ)) := Real.log_nonneg (by linarith)
  have hpa_bd : |(∑ _t ∈ Tset n p, (1 : ℝ)) - ∫ t in (lpf n p : ℝ)..(upf n p : ℝ), 1 / Real.log t| ≤
      Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    refine hpa0.trans ?_
    have hsq : (Real.log (2 * (upf n p : ℝ))) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hcont : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume (lpf n p : ℝ) (upf n p : ℝ) := by
    have hl2r : (2 : ℝ) ≤ (lpf n p : ℝ) := by exact_mod_cast hl2
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by exact_mod_cast hlu)]
    exact continuousOn_const.div
      (Real.continuousOn_log.mono fun t ht => by change t ≠ 0; linarith [ht.1])
      fun t ht => (Real.log_pos (by linarith [ht.1])).ne'
  have hlen_lo : (n : ℝ) / (4 * (p : ℝ)) - 1 ≤ (upf n p : ℝ) - (lpf n p : ℝ) := by
    rw [hlp_eq]
    have h1 : (n : ℝ) / (2 * (p : ℝ)) - 1 ≤ (upf n p : ℝ) := by
      have hd := Nat.div_add_mod n (2 * p)
      have hm := Nat.mod_lt n (Nat.mul_pos (by decide : 0 < 2) hpr.pos)
      have h1n : n ≤ 2 * p * (upf n p + 1) := by unfold upf; rw [mul_add, mul_one]; linarith
      have h1r : (n : ℝ) ≤ 2 * (p : ℝ) * ((upf n p : ℝ) + 1) := by exact_mod_cast h1n
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; nlinarith
    have h2 : ((n / (4 * p) : ℕ) : ℝ) ≤ (n : ℝ) / (4 * (p : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h2n : n / (4 * p) * (4 * p) ≤ n := by have := Nat.mul_div_le n (4 * p); linarith
      exact_mod_cast h2n
    have hhalf : (n : ℝ) / (2 * (p : ℝ)) = 2 * ((n : ℝ) / (4 * (p : ℝ))) := by ring
    linarith
  have hlen_hi : (upf n p : ℝ) - (lpf n p : ℝ) ≤ (n : ℝ) / (4 * (p : ℝ)) + 1 := by
    rw [hlp_eq]
    have h1 : (upf n p : ℝ) ≤ (n : ℝ) / (2 * (p : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1n : upf n p * (2 * p) ≤ n := by unfold upf; have := Nat.mul_div_le n (2 * p); linarith
      exact_mod_cast h1n
    have h2 : (n : ℝ) / (4 * (p : ℝ)) - 1 ≤ ((n / (4 * p) : ℕ) : ℝ) := by
      have hd := Nat.div_add_mod n (4 * p)
      have hm := Nat.mod_lt n (Nat.mul_pos (by decide : 0 < 4) hpr.pos)
      have h1n : n ≤ 4 * p * (n / (4 * p) + 1) := by rw [mul_add, mul_one]; linarith
      have h1r : (n : ℝ) ≤ 4 * (p : ℝ) * (((n / (4 * p) : ℕ) : ℝ) + 1) := by exact_mod_cast h1n
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; nlinarith
    have hhalf : (n : ℝ) / (2 * (p : ℝ)) = 2 * ((n : ℝ) / (4 * (p : ℝ))) := by ring
    linarith
  have hp_le_half : Real.log (p : ℝ) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    have h1 : (p : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) hn0.le]
      have hpp : p ^ 2 ≤ n := by rw [sq]; nlinarith
      exact_mod_cast hpp
    have h2 := Real.log_le_log hp_pos h1
    rwa [Real.log_rpow hn0] at h2
  have hlog_np_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (n : ℝ) - Real.log (p : ℝ) := by linarith
  have hlog_up : Real.log (upf n p : ℝ) ≤ Real.log (n : ℝ) - Real.log (p : ℝ) := by
    have h1 : (upf n p : ℝ) ≤ (n : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      have h1n : upf n p * (2 * p) ≤ n := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) hpr.pos)).mp le_rfl
      have h1r : 2 * ((upf n p : ℝ) * (p : ℝ)) ≤ (n : ℝ) := by exact_mod_cast (by linarith : 2 * (upf n p * p) ≤ n)
      linarith
    have h2 := Real.log_le_log (by linarith) h1
    rwa [Real.log_div hn0.ne' hp_pos.ne'] at h2
  have hlog_lo : Real.log (n : ℝ) - Real.log (p : ℝ) - 9 / 4 ≤ Real.log (lpf n p : ℝ) := by
    rw [hlp_eq]
    have h1 : (n : ℝ) / (8 * (p : ℝ)) ≤ ((n / (4 * p) : ℕ) : ℝ) := by
      have hge2 : (2 : ℝ) ≤ (n : ℝ) / (4 * (p : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hp256n : 256 ≤ p := by exact_mod_cast hp256
        have h8p : 2 * (4 * p) ≤ n := by nlinarith
        exact_mod_cast h8p
      have hd := Nat.div_add_mod n (4 * p)
      have hm := Nat.mod_lt n (Nat.mul_pos (by decide : 0 < 4) hpr.pos)
      have h1n : n ≤ 4 * p * (n / (4 * p) + 1) := by rw [mul_add, mul_one]; linarith
      have h1r : (n : ℝ) ≤ 4 * (p : ℝ) * (((n / (4 * p) : ℕ) : ℝ) + 1) := by exact_mod_cast h1n
      have hdiv : (n : ℝ) / (4 * (p : ℝ)) ≤ ((n / (4 * p) : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hhalf : (n : ℝ) / (8 * (p : ℝ)) = (n : ℝ) / (4 * (p : ℝ)) / 2 := by ring
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div hn0.ne' (by positivity), Real.log_mul (by norm_num) hp_pos.ne'] at h2
    have hlog2_le : Real.log 2 ≤ 3 / 4 := by
      have h32 : Real.log (3 / 2 : ℝ) ≤ 5 / 12 := Mv01Primes.log_three_halves_le
      have h43 : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
      have hmul : Real.log 2 = Real.log (4 / 3) + Real.log (3 / 2) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      linarith
    have hlog8 : Real.log 8 ≤ 9 / 4 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num; linarith
    linarith
  have hlog_lp_pos : 0 < Real.log (lpf n p : ℝ) := by linarith
  have hlog_np_pos : 0 < Real.log (n : ℝ) - Real.log (p : ℝ) := by linarith
  have hint_lo : (n : ℝ) / (4 * (p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) - 2 ≤
      ∫ t in (lpf n p : ℝ)..(upf n p : ℝ), 1 / Real.log t := by
    calc (n : ℝ) / (4 * (p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) - 2
        ≤ ((upf n p : ℝ) - (lpf n p : ℝ)) / (Real.log (n : ℝ) - Real.log (p : ℝ)) := by
          have : 1 / (Real.log (n : ℝ) - Real.log (p : ℝ)) ≤ 2 := by
            rw [div_le_iff₀ hlog_np_pos]; linarith
          have h1 : ((n : ℝ) / (4 * (p : ℝ)) - 1) / (Real.log (n : ℝ) - Real.log (p : ℝ)) ≤
              ((upf n p : ℝ) - (lpf n p : ℝ)) / (Real.log (n : ℝ) - Real.log (p : ℝ)) :=
            div_le_div_of_nonneg_right hlen_lo hlog_np_pos.le
          rw [sub_div, div_div] at h1; linarith
      _ = ∫ _t in (lpf n p : ℝ)..(upf n p : ℝ), 1 / (Real.log (n : ℝ) - Real.log (p : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ t in (lpf n p : ℝ)..(upf n p : ℝ), 1 / Real.log t :=
          intervalIntegral.integral_mono_on (by exact_mod_cast hlu) intervalIntegrable_const hcont
            fun t ht => by
              have hl2r : (2 : ℝ) ≤ (lpf n p : ℝ) := by exact_mod_cast hl2
              exact one_div_le_one_div_of_le
                (Real.log_pos (by linarith [ht.1]))
                ((Real.log_le_log (by linarith [ht.1]) ht.2).trans hlog_up)
  have hint_hi : (∫ t in (lpf n p : ℝ)..(upf n p : ℝ), 1 / Real.log t) ≤
      (n : ℝ) / (4 * (p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) +
        5 * (n : ℝ) / ((p : ℝ) * (Real.log (n : ℝ)) ^ 2) + 2 :=
    tset_hint_hi hl2 hlu hp_pos hlog_np_ge hln10 hlen_hi hlog_lo hcont
  exact ⟨by linarith [(abs_le.mp hpa_bd).1], by linarith [(abs_le.mp hpa_bd).2]⟩

private lemma sum1_hi_bd {Cπ : ℝ} (hCπ : 0 < Cπ)
    (hpi : ∀ x : ℕ, 2 ≤ x → (((Finset.Icc 1 x).filter Nat.Prime).card : ℝ) ≤ Cπ * (x : ℝ) / Real.log (x : ℝ))
    {n : ℕ} (hn : 4 ^ 12 ≤ n)
    (hT_inv_bd : ∀ p ∈ Pall n, ∀ t ∈ Tset n p,
      1 / Real.log (n : ℝ) ≤ 1 / Real.log ((n - p * t : ℕ) : ℝ) ∧
      1 / Real.log ((n - p * t : ℕ) : ℝ) ≤ 1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2) :
    let P_hi := (Finset.Ioc (Nat.sqrt n / 2) (Nat.sqrt (n / 2))).filter Nat.Prime
    0 ≤ ∑ p ∈ P_hi, ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) ∧
      ∑ p ∈ P_hi, ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) ≤
        32 * Cπ ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
  intro P_hi
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hln10 : (10 : ℝ) ≤ Real.log (n : ℝ) := Mv01Psum.log_n_ge_10 hn
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hsn_ge2 : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hpi_sn : (((Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime).card : ℝ) ≤
      4 * Cπ * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
    have h1 := hpi (Nat.sqrt n) hsn_ge2
    have hsq_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hn0.le]; exact_mod_cast Nat.sqrt_le' n
    have hsq_ge : (1 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤ (Nat.sqrt n : ℝ) := by
      have hlt : Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
        rw [Real.sqrt_lt' (by positivity)]; exact_mod_cast Nat.lt_succ_sqrt' n
      have h4 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hn0.le]; exact_mod_cast (show 4 ≤ n by omega)
      linarith
    have hlog_ge : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ Real.log (Nat.sqrt n : ℝ) := by
      have h2 := Real.log_le_log (by positivity) hsq_ge
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hn0).ne', Real.sqrt_eq_rpow,
        Real.log_rpow hn0, one_div, Real.log_inv] at h2
      linarith [Mv01Psum.log_two_le_one]
    calc (((Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime).card : ℝ)
        ≤ Cπ * (Nat.sqrt n : ℝ) / Real.log (Nat.sqrt n : ℝ) := h1
      _ ≤ Cπ * Real.sqrt (n : ℝ) / ((1 / 4 : ℝ) * Real.log (n : ℝ)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq_le hCπ.le)
            (by positivity) hlog_ge
      _ = 4 * Cπ * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by ring
  have hP_hi_sub : P_hi ⊆ Pall n := fun p hp => by
    have hf := Finset.mem_filter.mp hp; have hi := Finset.mem_Ioc.mp hf.1
    have hfloor_lt : ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p := by
      have h1 : (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      have h2 : (4 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := by
        have h3 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
          have : (4 : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast (show 64 ≤ n by omega)
          have h := Real.rpow_le_rpow (by norm_num) this (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [show ((4 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 4 by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num] at h; exact h
        have h4 : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn0]; norm_num
        nlinarith [Real.rpow_nonneg hn0.le (2 / 3 : ℝ)]
      have hsq : (2 * ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊) * (2 * ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊) ≤ n := by
        have hp2 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hn0.le]; norm_num
        have hsr : (2 * (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ)) * (2 * (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ)) ≤ (n : ℝ) := by
          nlinarith [Real.rpow_nonneg hn0.le (1 / 3 : ℝ)]
        exact_mod_cast hsr
      have := Nat.le_sqrt.mpr hsq; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hfloor_lt, hi.2⟩, hf.2⟩
  have hP_hi_card : (P_hi.card : ℝ) ≤ 4 * Cπ * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
    have hsub : P_hi ⊆ (Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime := fun p hp => by
      have hf := Finset.mem_filter.mp hp; have hi := Finset.mem_Ioc.mp hf.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf.2.pos, hi.2.trans (Nat.sqrt_le_sqrt (by omega))⟩, hf.2⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : (P_hi.card : ℝ) ≤ _).trans hpi_sn
  refine ⟨Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun t ht =>
    (by positivity : (0 : ℝ) ≤ 1 / Real.log (n : ℝ)).trans (hT_inv_bd p (hP_hi_sub hp) t ht).1, ?_⟩
  have h2div : 2 / (Real.log (n : ℝ)) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hln_pos]; nlinarith [hln10]
  have hadd2 : 1 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 2 / Real.log (n : ℝ) := by ring
  calc ∑ p ∈ P_hi, ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ)
      ≤ ∑ p ∈ P_hi, ∑ _t ∈ Tset n p, (2 / Real.log (n : ℝ)) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun t ht => by
          linarith [(hT_inv_bd p (hP_hi_sub hp) t ht).2, h2div, hadd2]
    _ ≤ ∑ _p ∈ P_hi, (4 * Cπ * Real.sqrt (n : ℝ) / Real.log (n : ℝ)) * (2 / Real.log (n : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hsub : Tset n p ⊆ (Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime := fun t ht => by
          have hf := Finset.mem_filter.mp ht
          have hup : t ≤ Nat.sqrt n := by
            have h2p : Nat.sqrt n + 1 ≤ 2 * p := by
              have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; omega
            have hle1 : t ≤ n / (2 * p) := (Finset.mem_Ioc.mp hf.1).2
            have hle2 : n / (2 * p) ≤ n / (Nat.sqrt n + 1) := Nat.div_le_div_left h2p (by positivity)
            have hle3 : n / (Nat.sqrt n + 1) ≤ Nat.sqrt n :=
              Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
                (by simpa [sq] using Nat.lt_succ_sqrt' n))
            exact hle1.trans (hle2.trans hle3)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf.2.pos, hup⟩, hf.2⟩
        exact (by exact_mod_cast Finset.card_le_card hsub : ((Tset n p).card : ℝ) ≤ _).trans hpi_sn
    _ = (P_hi.card : ℝ) * (8 * Cπ * Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (4 * Cπ * Real.sqrt (n : ℝ) / Real.log (n : ℝ)) *
        (8 * Cπ * Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hP_hi_card (by positivity)
    _ = 32 * Cπ ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
        field_simp [hln_pos.ne']; rw [show (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) by exact Real.sq_sqrt hn0.le]; ring

private lemma sum1_lo_hi_bd {Cp Kp : ℝ} (hCp : 0 < Cp) (hKp : 0 < Kp)
    (hpa : ∀ q a l u : ℕ, 1 ≤ q → Nat.Coprime a q → 2 ≤ l → l ≤ u →
      |(∑ _p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ)) -
        (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) / (q.totient : ℝ)| ≤
        Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2)
    {n : ℕ} (hn : 4 ^ 12 ≤ n) {P_lo : Finset ℕ}
    (hP_lo_bd : P_lo ⊆ Pall n) (hlo_half : ∀ p ∈ P_lo, 2 * p ≤ Nat.sqrt n)
    (hwp_lo : ∀ p ∈ P_lo, wpfn n p = -7)
    (hT_inv_bd : ∀ p ∈ Pall n, ∀ t ∈ Tset n p,
      1 / Real.log (n : ℝ) ≤ 1 / Real.log ((n - p * t : ℕ) : ℝ) ∧
      1 / Real.log ((n - p * t : ℕ) : ℝ) ≤ 1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2)
    (hE : ∑ p ∈ P_lo, (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2) ≤
      2 ^ 17 * (Cp + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2)
    (hlo_s_lo : (9 / 32 : ℝ) / Real.log (n : ℝ) - Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 3 ≤
      ∑ p ∈ P_lo, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ)))) :
    ∑ p ∈ P_lo, wpfn n p * ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) ≤
      -(7 * (9 / 32 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) +
        (7 * Kp * 48 ^ 4 + 7 * 2 ^ 17 * (Cp + 1)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hln10 : (10 : ℝ) ≤ Real.log (n : ℝ) := Mv01Psum.log_n_ge_10 hn
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hstep : ∑ p ∈ P_lo, wpfn n p * ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) ≤
      (-7 / Real.log (n : ℝ)) *
        ((n : ℝ) / 4 * ∑ p ∈ P_lo, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) -
          ∑ p ∈ P_lo, (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [hwp_lo p hp]
    have hts := (tset_count_bounds hCp hpa hn (hP_lo_bd hp) (hlo_half p hp)).1
    have hsum_ge : (1 / Real.log (n : ℝ)) * ∑ _t ∈ Tset n p, (1 : ℝ) ≤
        ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t ht => by
        simpa using (hT_inv_bd p (hP_lo_bd hp) t ht).1
    have h1 := (mul_le_mul_of_nonneg_left hts (by positivity : 0 ≤ 1 / Real.log (n : ℝ))).trans hsum_ge
    have h2 := mul_le_mul_of_nonpos_left h1 (by norm_num : (-7 : ℝ) ≤ 0)
    linarith [show (-7 : ℝ) * ((1 / Real.log (n : ℝ)) *
        ((n : ℝ) / (4 * (p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) -
          (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2))) =
      (-7 / Real.log (n : ℝ)) *
        ((n : ℝ) / 4 * (1 / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ)))) -
          (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2)) by
      simp only [div_eq_mul_inv, mul_inv]; ring]
  have hmul_lo := mul_le_mul_of_nonneg_left hlo_s_lo (by positivity : 0 ≤ (n : ℝ) / 4)
  calc ∑ p ∈ P_lo, wpfn n p * ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ)
      ≤ (-7 / Real.log (n : ℝ)) *
          ((n : ℝ) / 4 * ((9 / 32 : ℝ) / Real.log (n : ℝ) - Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 3) -
            2 ^ 17 * (Cp + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) :=
        hstep.trans (mul_le_mul_of_nonpos_left (sub_le_sub hmul_lo hE)
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hln_pos.le))
    _ = -(7 * (9 / 32 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) +
        (7 * Kp * 48 ^ 4 / 4 / Real.log (n : ℝ) + 7 * 2 ^ 17 * (Cp + 1)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
        field_simp [hln_pos.ne']; ring
    _ ≤ -(7 * (9 / 32 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) +
        (7 * Kp * 48 ^ 4 + 7 * 2 ^ 17 * (Cp + 1)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
        have hq : 7 * Kp * 48 ^ 4 / 4 / Real.log (n : ℝ) ≤ 7 * Kp * 48 ^ 4 := by
          rw [div_le_iff₀ hln_pos]; nlinarith [hln10, hKp]
        have hm := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 3)
        simp only [mul_div_assoc] at hm ⊢
        linarith

private lemma sum1_lo_lo_bd {Cp Kp : ℝ} (hCp : 0 < Cp) (hKp : 0 < Kp)
    (hpa : ∀ q a l u : ℕ, 1 ≤ q → Nat.Coprime a q → 2 ≤ l → l ≤ u →
      |(∑ _p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ)) -
        (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) / (q.totient : ℝ)| ≤
        Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2)
    {n : ℕ} (hn : 4 ^ 12 ≤ n) {P_lo : Finset ℕ}
    (hP_lo_bd : P_lo ⊆ Pall n) (hlo_half : ∀ p ∈ P_lo, 2 * p ≤ Nat.sqrt n)
    (hwp_lo : ∀ p ∈ P_lo, wpfn n p = -7)
    (hT_inv_bd : ∀ p ∈ Pall n, ∀ t ∈ Tset n p,
      1 / Real.log (n : ℝ) ≤ 1 / Real.log ((n - p * t : ℕ) : ℝ) ∧
      1 / Real.log ((n - p * t : ℕ) : ℝ) ≤ 1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2)
    (hE : ∑ p ∈ P_lo, (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2) ≤
      2 ^ 17 * (Cp + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2)
    (hlo_s_hi : ∑ p ∈ P_lo, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) ≤
      (1 / 3 : ℝ) / Real.log (n : ℝ) + Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 3)
    (h1p : ∑ p ∈ P_lo, (1 : ℝ) / (p : ℝ) ≤ 1 / 3 + Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2) :
    -(7 * (1 / 3 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) -
        (7 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 ≤
      ∑ p ∈ P_lo, wpfn n p * ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hln10 : (10 : ℝ) ≤ Real.log (n : ℝ) := Mv01Psum.log_n_ge_10 hn
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hstep : (-7 * (1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2)) *
        ((n : ℝ) / 4 * ∑ p ∈ P_lo, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) +
          5 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * ∑ p ∈ P_lo, (1 : ℝ) / (p : ℝ) +
          ∑ p ∈ P_lo, (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2)) ≤
      ∑ p ∈ P_lo, wpfn n p * ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) := by
    rw [mul_add, mul_add]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [hwp_lo p hp]
    have hts := (tset_count_bounds hCp hpa hn (hP_lo_bd hp) (hlo_half p hp)).2
    have hsum_le : ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) ≤
        (1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2) * ∑ _t ∈ Tset n p, (1 : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t ht => by
        simpa using (hT_inv_bd p (hP_lo_bd hp) t ht).2
    have h1 := hsum_le.trans (mul_le_mul_of_nonneg_left hts (by positivity))
    have h2 := mul_le_mul_of_nonpos_left h1 (by norm_num : (-7 : ℝ) ≤ 0)
    rw [← Finset.mul_sum]
    linarith [show (-7 : ℝ) * ((1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2) *
        ((n : ℝ) / (4 * (p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) +
          5 * (n : ℝ) / ((p : ℝ) * (Real.log (n : ℝ)) ^ 2) +
          (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2))) =
      (-7 * (1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2)) *
        ((n : ℝ) / 4 * (1 / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ)))) +
          5 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * (1 / (p : ℝ)) +
          (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2)) by
      simp only [div_eq_mul_inv, mul_inv]; ring]
  have h1 : (n : ℝ) / 4 * ∑ p ∈ P_lo, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) ≤
      (1 / 12 : ℝ) * (n : ℝ) / Real.log (n : ℝ) + Kp * 48 ^ 4 / 4 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
    have hm := mul_le_mul_of_nonneg_left hlo_s_hi (by positivity : 0 ≤ (n : ℝ) / 4)
    linarith [show (n : ℝ) / 4 * ((1 / 3 : ℝ) / Real.log (n : ℝ) + Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 3) =
      (1 / 12 : ℝ) * (n : ℝ) / Real.log (n : ℝ) + Kp * 48 ^ 4 / 4 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 by ring]
  have h2 : 5 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * ∑ p ∈ P_lo, (1 : ℝ) / (p : ℝ) ≤
      (5 / 3 + 5 * Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left h1p (by positivity : 0 ≤ 5 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2)
    linarith [show 5 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * (1 / 3 + Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2) =
      (5 / 3 + 5 * Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 by ring]
  have h3 : Kp * 48 ^ 4 / 4 / Real.log (n : ℝ) + 5 * Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2 ≤ Kp * 48 ^ 4 := by
    have ha : 1 / (4 * Real.log (n : ℝ)) ≤ 1 / 40 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hb : 5 / (Real.log (n : ℝ)) ^ 2 ≤ 5 / 100 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith [hln10])
    have hm := mul_le_mul_of_nonneg_left (by linarith : 1 / (4 * Real.log (n : ℝ)) + 5 / (Real.log (n : ℝ)) ^ 2 ≤ 1)
      (by positivity : 0 ≤ Kp * 48 ^ 4)
    linarith [show Kp * 48 ^ 4 * (1 / (4 * Real.log (n : ℝ)) + 5 / (Real.log (n : ℝ)) ^ 2) =
      Kp * 48 ^ 4 / 4 / Real.log (n : ℝ) + 5 * Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2 by ring]
  have h3' := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2)
  set Lerr := Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 2
  have hB_le : (n : ℝ) / 4 * ∑ p ∈ P_lo, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) +
        5 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * ∑ p ∈ P_lo, (1 : ℝ) / (p : ℝ) +
        ∑ p ∈ P_lo, (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2) ≤
      (1 / 12 : ℝ) * (n : ℝ) / Real.log (n : ℝ) + Lerr * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    have hsplit : (Kp * 48 ^ 4 / 4 / Real.log (n : ℝ) + 5 * Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2) *
        ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) =
        Kp * 48 ^ 4 / 4 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 +
        5 * Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
    have hLsplit : (5 / 3 + 5 * Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 =
        (5 / 3 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 +
        5 * Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
    have h53 : (5 / 3 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hn0.le) (by positivity)
    have hLrhs : Lerr * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 =
        Kp * 48 ^ 4 * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) +
        2 ^ 17 * (Cp + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 +
        2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by dsimp only [Lerr]; ring
    linarith
  have hmul := mul_le_mul_of_nonpos_left hB_le
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-7 : ℝ) ≤ 0)
      (by positivity : 0 ≤ 1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2))
  have hexp : (-7 * (1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2)) *
      ((1 / 12 : ℝ) * (n : ℝ) / Real.log (n : ℝ) + Lerr * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) =
      -(7 * (1 / 3 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) -
        (7 * (1 / 6 : ℝ) + 7 * Lerr + 14 * Lerr / Real.log (n : ℝ)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
    field_simp [hln_pos.ne']; ring
  have hcoef : 7 * (1 / 6 : ℝ) + 7 * Lerr + 14 * Lerr / Real.log (n : ℝ) ≤
      7 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1) := by
    have hLerr_pos : 0 ≤ Lerr := by positivity
    have hq : 14 * Lerr / Real.log (n : ℝ) ≤ 2 * Lerr := by
      rw [div_le_iff₀ hln_pos]; nlinarith [hln10, hLerr_pos]
    dsimp only [Lerr] at hq ⊢; linarith
  have hcoef' := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 3)
  rw [show (7 * (1 / 6 : ℝ) + 7 * Lerr + 14 * Lerr / Real.log (n : ℝ)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) =
      (7 * (1 / 6 : ℝ) + 7 * Lerr + 14 * Lerr / Real.log (n : ℝ)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 by ring,
    show 7 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) =
      7 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 by ring] at hcoef'
  rw [show (n : ℝ) / 4 * ∑ p ∈ P_lo, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) +
        5 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * ∑ p ∈ P_lo, (1 : ℝ) / (p : ℝ) +
        ∑ p ∈ P_lo, (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2) =
      (n : ℝ) / 4 * ∑ p ∈ P_lo, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) +
        5 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * ∑ p ∈ P_lo, (1 : ℝ) / (p : ℝ) +
        ∑ p ∈ P_lo, (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2) from rfl] at hstep
  exact (show -(7 * (1 / 3 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) -
        (7 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 ≤
      -(7 * (1 / 3 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) -
        (7 * (1 / 6 : ℝ) + 7 * Lerr + 14 * Lerr / Real.log (n : ℝ)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3
      by linarith [hcoef']).trans ((hexp.symm.trans_le hmul).trans hstep)

private lemma sum1_mid_hi_bd {Cp Kp : ℝ} (hCp : 0 < Cp) (hKp : 0 < Kp)
    (hpa : ∀ q a l u : ℕ, 1 ≤ q → Nat.Coprime a q → 2 ≤ l → l ≤ u →
      |(∑ _p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ)) -
        (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) / (q.totient : ℝ)| ≤
        Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2)
    {n : ℕ} (hn : 4 ^ 12 ≤ n) {P_mid : Finset ℕ}
    (hP_mid_sub : P_mid ⊆ Pall n) (hP_mid_half : ∀ p ∈ P_mid, 2 * p ≤ Nat.sqrt n)
    (hwp_mid : ∀ p ∈ P_mid, wpfn n p = 3)
    (hT_inv_bd : ∀ p ∈ Pall n, ∀ t ∈ Tset n p,
      1 / Real.log (n : ℝ) ≤ 1 / Real.log ((n - p * t : ℕ) : ℝ) ∧
      1 / Real.log ((n - p * t : ℕ) : ℝ) ≤ 1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2)
    (hE : ∑ p ∈ P_mid, (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2) ≤
      2 ^ 17 * (Cp + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2)
    (hmid_s_hi : ∑ p ∈ P_mid, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) ≤
      (5 / 12 : ℝ) / Real.log (n : ℝ) + Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 3)
    (h1p : ∑ p ∈ P_mid, (1 : ℝ) / (p : ℝ) ≤ 5 / 12 + Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2) :
    ∑ p ∈ P_mid, wpfn n p * ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) ≤
      (3 * (5 / 12 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) +
        (3 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hln10 : (10 : ℝ) ≤ Real.log (n : ℝ) := Mv01Psum.log_n_ge_10 hn
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hstep : ∑ p ∈ P_mid, wpfn n p * ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) ≤
      (3 * (1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2)) *
        ((n : ℝ) / 4 * ∑ p ∈ P_mid, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) +
          5 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * ∑ p ∈ P_mid, (1 : ℝ) / (p : ℝ) +
          ∑ p ∈ P_mid, (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2)) := by
    rw [mul_add, mul_add]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [hwp_mid p hp]
    have hts := (tset_count_bounds hCp hpa hn (hP_mid_sub hp) (hP_mid_half p hp)).2
    have hsum_le : ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) ≤
        (1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2) * ∑ _t ∈ Tset n p, (1 : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t ht => by
        simpa using (hT_inv_bd p (hP_mid_sub hp) t ht).2
    have h1 := hsum_le.trans (mul_le_mul_of_nonneg_left hts (by positivity))
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
    rw [← Finset.mul_sum]
    linarith [show (3 : ℝ) * ((1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2) *
        ((n : ℝ) / (4 * (p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) +
          5 * (n : ℝ) / ((p : ℝ) * (Real.log (n : ℝ)) ^ 2) +
          (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2))) =
      (3 * (1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2)) *
        ((n : ℝ) / 4 * (1 / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ)))) +
          5 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * (1 / (p : ℝ)) +
          (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2)) by
      simp only [div_eq_mul_inv, mul_inv]; ring]
  have h1 : (n : ℝ) / 4 * ∑ p ∈ P_mid, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) ≤
      (5 / 48 : ℝ) * (n : ℝ) / Real.log (n : ℝ) + Kp * 48 ^ 4 / 4 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
    have hm := mul_le_mul_of_nonneg_left hmid_s_hi (by positivity : 0 ≤ (n : ℝ) / 4)
    linarith [show (n : ℝ) / 4 * ((5 / 12 : ℝ) / Real.log (n : ℝ) + Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 3) =
      (5 / 48 : ℝ) * (n : ℝ) / Real.log (n : ℝ) + Kp * 48 ^ 4 / 4 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 by ring]
  have h2 : 5 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * ∑ p ∈ P_mid, (1 : ℝ) / (p : ℝ) ≤
      (25 / 12 + 5 * Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left h1p (by positivity : 0 ≤ 5 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2)
    linarith [show 5 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * (5 / 12 + Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2) =
      (25 / 12 + 5 * Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 by ring]
  have h3 : Kp * 48 ^ 4 / 4 / Real.log (n : ℝ) + 5 * Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2 ≤ Kp * 48 ^ 4 := by
    have ha : 1 / (4 * Real.log (n : ℝ)) ≤ 1 / 40 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hb : 5 / (Real.log (n : ℝ)) ^ 2 ≤ 5 / 100 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith [hln10])
    have hm := mul_le_mul_of_nonneg_left (by linarith : 1 / (4 * Real.log (n : ℝ)) + 5 / (Real.log (n : ℝ)) ^ 2 ≤ 1)
      (by positivity : 0 ≤ Kp * 48 ^ 4)
    linarith [show Kp * 48 ^ 4 * (1 / (4 * Real.log (n : ℝ)) + 5 / (Real.log (n : ℝ)) ^ 2) =
      Kp * 48 ^ 4 / 4 / Real.log (n : ℝ) + 5 * Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2 by ring]
  have h3' := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2)
  set Merr := Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 3
  have hB_le : (n : ℝ) / 4 * ∑ p ∈ P_mid, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) +
        5 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * ∑ p ∈ P_mid, (1 : ℝ) / (p : ℝ) +
        ∑ p ∈ P_mid, (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2) ≤
      (5 / 48 : ℝ) * (n : ℝ) / Real.log (n : ℝ) + Merr * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    have hsplit : (Kp * 48 ^ 4 / 4 / Real.log (n : ℝ) + 5 * Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2) *
        ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) =
        Kp * 48 ^ 4 / 4 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 +
        5 * Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
    have hMsplit : (25 / 12 + 5 * Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 =
        (25 / 12 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 +
        5 * Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
    have h25 : (25 / 12 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ 3 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hn0.le) (by positivity)
    have hMrhs : Merr * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 =
        Kp * 48 ^ 4 * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) +
        2 ^ 17 * (Cp + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 +
        3 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by dsimp only [Merr]; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hB_le
    (by positivity : 0 ≤ 3 * (1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2))
  have hexp : (3 * (1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2)) *
      ((5 / 48 : ℝ) * (n : ℝ) / Real.log (n : ℝ) + Merr * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) =
      (3 * (5 / 12 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) +
        (5 / 8 + 3 * Merr + 6 * Merr / Real.log (n : ℝ)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
    field_simp [hln_pos.ne']; ring
  have hcoef : 5 / 8 + 3 * Merr + 6 * Merr / Real.log (n : ℝ) ≤
      3 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1) := by
    have hMerr_pos : 0 ≤ Merr := by positivity
    have hq : 6 * Merr / Real.log (n : ℝ) ≤ Merr := by
      rw [div_le_iff₀ hln_pos]; nlinarith [hln10, hMerr_pos]
    dsimp only [Merr] at hq ⊢; linarith
  have hcoef' := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 3)
  rw [show (5 / 8 + 3 * Merr + 6 * Merr / Real.log (n : ℝ)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) =
      (5 / 8 + 3 * Merr + 6 * Merr / Real.log (n : ℝ)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 by ring,
    show 3 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) =
      3 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 by ring] at hcoef'
  exact (hstep.trans (hmul.trans_eq hexp)).trans (by linarith [hcoef'])

private lemma sum1_E_bd {Cp : ℝ} (hCp : 0 < Cp) {n : ℕ} (hn : 4 ^ 12 ≤ n)
    (hsqrt_sum : ∑ p ∈ Pall n, Real.sqrt (upf n p : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ))
    (S : Finset ℕ) (hS : S ⊆ Pall n) :
    ∑ p ∈ S, (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2) ≤
      2 ^ 17 * (Cp + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hln10 : (10 : ℝ) ≤ Real.log (n : ℝ) := Mv01Psum.log_n_ge_10 hn
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hcard_S : (S.card : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
    have hsub : S ⊆ Finset.Icc 1 (Nat.sqrt n) := fun p hp =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp (hS hp)).2.pos,
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hS hp)).1).2.trans (Nat.sqrt_le_sqrt (by omega))⟩
    calc (S.card : ℝ) ≤ ((Finset.Icc 1 (Nat.sqrt n)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (Nat.sqrt n : ℝ) := by simp
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) hn0.le]
          exact_mod_cast Nat.sqrt_le' n
      _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hsqrt_S : ∑ p ∈ S, Real.sqrt (upf n p : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => Real.sqrt_nonneg _).trans hsqrt_sum
  have hlp : (n : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.log (n : ℝ)) ^ 4 ≤ 16 ^ 4 := by
    have h := rpow_mul_log_pow_le hn1 (by norm_num : (0 : ℝ) < 1 / 4) (by decide : 0 < 4)
    norm_num at h ⊢; exact h
  have hlog1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith [hln10]
  calc ∑ p ∈ S, (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2)
      = Cp * (Real.log (n : ℝ)) ^ 2 * (∑ p ∈ S, Real.sqrt (upf n p : ℝ)) + 2 * (S.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        congr 1; · refine Finset.sum_congr rfl fun _ _ => by ring
        · ring
    _ ≤ Cp * (Real.log (n : ℝ)) ^ 2 * (2 * (n : ℝ) ^ (3 / 4 : ℝ)) +
        2 * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        have hs1 := mul_le_mul_of_nonneg_left hsqrt_S (by positivity : 0 ≤ Cp * (Real.log (n : ℝ)) ^ 2)
        have hs2 := mul_le_mul_of_nonneg_left hlog1 (by positivity : 0 ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ))
        linarith [mul_le_mul_of_nonneg_left hcard_S (by norm_num : (0 : ℝ) ≤ 2)]
    _ = 2 * (Cp + 1) * ((n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 4) / (Real.log (n : ℝ)) ^ 2 := by
        field_simp [hln_pos.ne']
    _ ≤ 2 * (Cp + 1) * (16 ^ 4 * (n : ℝ)) / (Real.log (n : ℝ)) ^ 2 := by
        have hmul : (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 4 ≤ 16 ^ 4 * (n : ℝ) := by
          have heq : (n : ℝ) * ((n : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.log (n : ℝ)) ^ 4) =
              (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
            rw [← mul_assoc, ← Real.rpow_one_add' hn0.le (by norm_num)]; norm_num
          rw [← heq]; nlinarith [hn0, hlp]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by positivity)) (by positivity)
    _ = 2 ^ 17 * (Cp + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by norm_num; ring

private lemma sum1_inv_p_bd {Kp : ℝ} (hKp : 0 < Kp) {n : ℕ} (hn : 4 ^ 12 ≤ n)
    (hlog_inv_err : (n : ℝ) ^ (-(1 / 12 : ℝ)) * (Real.log (n : ℝ)) ^ 4 ≤ 48 ^ 4)
    (S : Finset ℕ) (hS : ∀ p ∈ S, (p : ℝ) < (n : ℝ))
    {U : ℝ} (_hU : 0 ≤ U)
    (hbd : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) ≤
      U / Real.log (n : ℝ) + Kp * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ)) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ U + Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2 := by
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith [Mv01Psum.log_n_ge_10 hn]
  have h1 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
      Real.log (n : ℝ) * ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    by_cases h0 : p = 0
    · subst h0; simp
    · have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hdiff_pos : 0 < Real.log (n : ℝ) - Real.log (p : ℝ) := by
        linarith [Real.log_lt_log hp0 (hS p hp)]
      have hdiff_le : Real.log (n : ℝ) - Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
        have hp1 : 1 ≤ p := by omega
        linarith [Real.log_nonneg (by exact_mod_cast hp1 : (1 : ℝ) ≤ p)]
      rw [mul_one_div, div_le_div_iff₀ hp0 (mul_pos hp0 hdiff_pos)]
      nlinarith
  have h2 : Real.log (n : ℝ) * (U / Real.log (n : ℝ) + Kp * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ)) =
      U + Kp * ((n : ℝ) ^ (-(1 / 12 : ℝ)) * (Real.log (n : ℝ)) ^ 4) / (Real.log (n : ℝ)) ^ 2 := by
    field_simp [hln_pos.ne']
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
      ≤ Real.log (n : ℝ) * (U / Real.log (n : ℝ) + Kp * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ)) :=
        h1.trans (mul_le_mul_of_nonneg_left hbd hln_pos.le)
    _ = U + Kp * ((n : ℝ) ^ (-(1 / 12 : ℝ)) * (Real.log (n : ℝ)) ^ 4) / (Real.log (n : ℝ)) ^ 2 := h2
    _ ≤ U + Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 2 := by gcongr

private lemma sum1_rect_err_bd {n : ℕ} (hn : 4 ^ 12 ≤ n) :
    21 * (2 / Real.log (n : ℝ)) * Real.sqrt (n : ℝ) ≤
      9072 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith [Mv01Psum.log_n_ge_10 hn]
  have hlp : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ 16 := by
    have h := rpow_mul_log_pow_le hn1 (by norm_num : (0 : ℝ) < 1 / 2) (by decide : 0 < 2)
    norm_num at h ⊢; exact h
  have h1 : Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ 16 * (n : ℝ) := by
    have heq : (n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ 2) =
        Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_one_add' hn0.le (by norm_num)]; norm_num
    rw [← heq]; nlinarith [hn0, hlp]
  have heq2 : 21 * (2 / Real.log (n : ℝ)) * Real.sqrt (n : ℝ) =
      42 * (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2) / (Real.log (n : ℝ)) ^ 3 := by
    field_simp [hln_pos.ne']; ring
  rw [heq2]
  calc 42 * (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2) / (Real.log (n : ℝ)) ^ 3
      ≤ 42 * (16 * (n : ℝ)) / (Real.log (n : ℝ)) ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
    _ ≤ 9072 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma sum1_rect_bd {n : ℕ} (hn : 4 ^ 12 ≤ n) :
    (∀ p ∈ Pall n, ∀ t ∈ Tset n p,
      1 / Real.log (n : ℝ) ≤ 1 / Real.log ((n - p * t : ℕ) : ℝ) ∧
      1 / Real.log ((n - p * t : ℕ) : ℝ) ≤ 1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2) ∧
    |(∑ q ∈ Qset n, wfn n q * (1 / Real.log (q : ℝ))) -
      ∑ p ∈ Pall n, wpfn n p * ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ)| ≤
      21 * (2 / Real.log (n : ℝ)) * Real.sqrt (n : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hln10 : (10 : ℝ) ≤ Real.log (n : ℝ) := Mv01Psum.log_n_ge_10 hn
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hq_inv_bd : ∀ q ∈ Qset n, 1 / Real.log (n : ℝ) ≤ 1 / Real.log (q : ℝ) ∧
      1 / Real.log (q : ℝ) ≤ 1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2 := fun q hq => by
    have hq_hi : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp (Finset.mem_filter.mp hq).1).le
    have hq_lo : (n : ℝ) / 2 ≤ (q : ℝ) := by
      have hq2r : (n : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.le
      linarith
    have hlog_hi : Real.log (q : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) hq_hi
    have hlog_lo : Real.log (n : ℝ) - 1 ≤ Real.log (q : ℝ) := by
      have h1 := Real.log_le_log (by linarith) hq_lo
      rw [Real.log_div hn0.ne' (by norm_num)] at h1; linarith [Mv01Psum.log_two_le_one]
    have hlog_q_pos : 0 < Real.log (q : ℝ) := by linarith
    refine ⟨one_div_le_one_div_of_le hlog_q_pos hlog_hi, ?_⟩
    have hdiff : 1 / Real.log (q : ℝ) - 1 / Real.log (n : ℝ) =
        (Real.log (n : ℝ) - Real.log (q : ℝ)) / (Real.log (q : ℝ) * Real.log (n : ℝ)) := by
      rw [div_sub_div 1 1 hlog_q_pos.ne' hln_pos.ne']; ring
    have h1 : (Real.log (n : ℝ) - Real.log (q : ℝ)) / (Real.log (q : ℝ) * Real.log (n : ℝ)) ≤
        1 / ((1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) :=
      div_le_div₀ zero_le_one (by linarith) (by positivity) (by nlinarith [hln10, hlog_lo])
    linarith [show 1 / ((1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) = 2 / (Real.log (n : ℝ)) ^ 2 by ring]
  have hT_inv_bd : ∀ p ∈ Pall n, ∀ t ∈ Tset n p,
      1 / Real.log (n : ℝ) ≤ 1 / Real.log ((n - p * t : ℕ) : ℝ) ∧
      1 / Real.log ((n - p * t : ℕ) : ℝ) ≤ 1 / Real.log (n : ℝ) + 2 / (Real.log (n : ℝ)) ^ 2 := by
    intro p hp t ht
    have hpr := (Finset.mem_filter.mp hp).2
    have hle : 2 * p * t ≤ n := by
      have h1 := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) hpr.pos)).mp
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1).2
      linarith
    have hq_lo : (n : ℝ) / 2 ≤ ((n - p * t : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by linarith : p * t ≤ n), Nat.cast_mul]
      have : 2 * ((p : ℝ) * (t : ℝ)) ≤ (n : ℝ) := by exact_mod_cast (by linarith : 2 * (p * t) ≤ n)
      linarith
    have hq_hi : ((n - p * t : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (p * t)
    have hlog_hi : Real.log ((n - p * t : ℕ) : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) hq_hi
    have hlog_lo : Real.log (n : ℝ) - 1 ≤ Real.log ((n - p * t : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (by linarith) hq_lo
      rw [Real.log_div hn0.ne' (by norm_num)] at h1; linarith [Mv01Psum.log_two_le_one]
    have hlog_q_pos : 0 < Real.log ((n - p * t : ℕ) : ℝ) := by linarith
    refine ⟨one_div_le_one_div_of_le hlog_q_pos hlog_hi, ?_⟩
    have hdiff : 1 / Real.log ((n - p * t : ℕ) : ℝ) - 1 / Real.log (n : ℝ) =
        (Real.log (n : ℝ) - Real.log ((n - p * t : ℕ) : ℝ)) /
          (Real.log ((n - p * t : ℕ) : ℝ) * Real.log (n : ℝ)) := by
      rw [div_sub_div 1 1 hlog_q_pos.ne' hln_pos.ne']; ring
    have h1 : (Real.log (n : ℝ) - Real.log ((n - p * t : ℕ) : ℝ)) /
        (Real.log ((n - p * t : ℕ) : ℝ) * Real.log (n : ℝ)) ≤
        1 / ((1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) :=
      div_le_div₀ zero_le_one (by linarith) (by positivity) (by nlinarith [hln10, hlog_lo])
    linarith [show 1 / ((1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) = 2 / (Real.log (n : ℝ)) ^ 2 by ring]
  have h2le : 2 / (Real.log (n : ℝ)) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hln_pos]; nlinarith [hln10]
  have hadd : 1 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 2 / Real.log (n : ℝ) := by ring
  refine ⟨hT_inv_bd, q_rect_decomp hn (fun q => 1 / Real.log (q : ℝ)) (by positivity : 0 ≤ 2 / Real.log (n : ℝ))
    (fun q hq => by
      have h := hq_inv_bd q hq
      have hpos : 0 ≤ 1 / Real.log (q : ℝ) := (by positivity : 0 ≤ 1 / Real.log (n : ℝ)).trans h.1
      rw [abs_of_nonneg hpos]; linarith [h.2, h2le, hadd])
    (fun p hp t ht => by
      have h := hT_inv_bd p hp t ht
      have hpos : 0 ≤ 1 / Real.log ((n - p * t : ℕ) : ℝ) := (by positivity : 0 ≤ 1 / Real.log (n : ℝ)).trans h.1
      rw [abs_of_nonneg hpos]; linarith [h.2, h2le, hadd])⟩

private lemma sum1_combine {Cp Kp Cπ : ℝ} (hCp : 0 < Cp) (hKp : 0 < Kp)
    {n : ℕ} (hn : 4 ^ 12 ≤ n)
    {S1 S_lo S_mid S_hi : ℝ}
    (hrect : |S1 - (S_lo + S_mid + S_hi)| ≤ 21 * (2 / Real.log (n : ℝ)) * Real.sqrt (n : ℝ))
    (hS_lo_hi : S_lo ≤ -(7 * (9 / 32 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) +
      (7 * Kp * 48 ^ 4 + 7 * 2 ^ 17 * (Cp + 1)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3)
    (hS_lo_lo : -(7 * (1 / 3 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) -
      (7 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 ≤ S_lo)
    (hS_mid_nn : 0 ≤ S_mid)
    (hS_mid_hi : S_mid ≤ (3 * (5 / 12 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) +
      (3 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3)
    (hS_hi_nn : 0 ≤ S_hi)
    (hS_hi_hi : S_hi ≤ 3 * (32 * Cπ ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3)) :
    S1 ≤ -((23 / 128 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) +
        10 ^ 12 * (Kp + Cp + Cπ ^ 2 + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 ∧
    |S1| ≤ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 +
        10 ^ 12 * (Kp + Cp + Cπ ^ 2 + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith [Mv01Psum.log_n_ge_10 hn]
  have hrect_err := sum1_rect_err_bd hn
  have hrect_b := abs_le.mp hrect
  have hK1_big : 9072 + (7 * Kp * 48 ^ 4 + 7 * 2 ^ 17 * (Cp + 1)) +
        3 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1) + 96 * Cπ ^ 2 ≤
      10 ^ 12 * (Kp + Cp + Cπ ^ 2 + 1) := by linarith [hKp, hCp, sq_nonneg Cπ]
  have hK1_big' : 9072 + 7 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1) ≤
      10 ^ 12 * (Kp + Cp + Cπ ^ 2 + 1) := by linarith [hKp, hCp, sq_nonneg Cπ]
  have hub : S1 ≤ -((23 / 128 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) +
      10 ^ 12 * (Kp + Cp + Cπ ^ 2 + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
    have hmain : -(7 * (9 / 32 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) +
        (3 * (5 / 12 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) =
        -((23 / 128 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by ring
    have hK : (9072 + (7 * Kp * 48 ^ 4 + 7 * 2 ^ 17 * (Cp + 1)) +
        3 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1) + 96 * Cπ ^ 2) *
          (n : ℝ) / (Real.log (n : ℝ)) ^ 3 ≤
        10 ^ 12 * (Kp + Cp + Cπ ^ 2 + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK1_big hn0.le) (by positivity)
    have hsplit : (9072 + (7 * Kp * 48 ^ 4 + 7 * 2 ^ 17 * (Cp + 1)) +
        3 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1) + 96 * Cπ ^ 2) *
          (n : ℝ) / (Real.log (n : ℝ)) ^ 3 =
        9072 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 +
        (7 * Kp * 48 ^ 4 + 7 * 2 ^ 17 * (Cp + 1)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 +
        3 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 +
        3 * (32 * Cπ ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3) := by ring
    linarith [hrect_b.2, hS_lo_hi, hS_mid_hi, hS_hi_hi, hrect_err, hmain, hK, hsplit]
  have hlb : -(2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 +
      10 ^ 12 * (Kp + Cp + Cπ ^ 2 + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3) ≤ S1 := by
    have hmain : (7 * (1 / 3 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) ≤
        2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right (by norm_num : (7 / 12 : ℝ) ≤ 2)
        (by positivity : 0 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2)
      linarith [show (7 / 12 : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) =
        (7 * (1 / 3 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) by ring,
        show (2 : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) = 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 by ring]
    have hK : (9072 + 7 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1)) *
          (n : ℝ) / (Real.log (n : ℝ)) ^ 3 ≤
        10 ^ 12 * (Kp + Cp + Cπ ^ 2 + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK1_big' hn0.le) (by positivity)
    have hsplit : (9072 + 7 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1)) *
          (n : ℝ) / (Real.log (n : ℝ)) ^ 3 =
        9072 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 +
        7 * 100 * (Kp * 48 ^ 4 + 2 ^ 17 * (Cp + 1) + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by ring
    have hneg : -(7 * (1 / 3 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) =
        -((7 * (1 / 3 : ℝ)) * (n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2)) := by ring
    linarith [hrect_b.1, hS_lo_lo, hS_mid_nn, hS_hi_nn, hrect_err, hmain, hK, hsplit, hneg]
  refine ⟨hub, abs_le.mpr ⟨hlb, ?_⟩⟩
  have hpos : 0 ≤ (23 / 128 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 +
      2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by positivity
  linarith [hub, hpos]

lemma sum1_bounds {Cp : ℝ} (hCp : 0 < Cp)
    (hpa : ∀ q a l u : ℕ, 1 ≤ q → Nat.Coprime a q → 2 ≤ l → l ≤ u →
      |(∑ _p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ)) -
        (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) / (q.totient : ℝ)| ≤
        Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2) :
    ∃ K1 : ℝ, 0 < K1 ∧ ∀ n : ℕ, 4 ^ 12 ≤ n →
      (∑ q ∈ Qset n, wfn n q / Real.log (q : ℝ)) ≤
        -((23 / 128 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) + K1 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 ∧
      |∑ q ∈ Qset n, wfn n q / Real.log (q : ℝ)| ≤
        2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 + K1 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
  obtain ⟨Kp, hKp, hpsum⟩ := Mv01Psum.p_sum_inv_log_bound hCp hpa
  obtain ⟨Cπ, hCπ, hpi⟩ := Mv01Psum.pi_bound hCp hpa
  refine ⟨10 ^ 12 * (Kp + Cp + Cπ ^ 2 + 1), by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hln10 : (10 : ℝ) ≤ Real.log (n : ℝ) := Mv01Psum.log_n_ge_10 hn
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  obtain ⟨hT_inv_bd, hrect⟩ := sum1_rect_bd hn
  have hsqrt_sum : ∑ p ∈ Pall n, Real.sqrt (upf n p : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) :=
    sqrt_upf_sum_le hn
  have hS1_eq : (∑ q ∈ Qset n, wfn n q / Real.log (q : ℝ)) =
      ∑ q ∈ Qset n, wfn n q * (1 / Real.log (q : ℝ)) :=
    Finset.sum_congr rfl fun _ _ => div_eq_mul_one_div _ _
  -- Split Pall n into P_lo (p ≤ n^(2/5)), P_mid (n^(2/5) < p ≤ sqrt(n)/2), P_hi (sqrt(n)/2 < p)
  let P_lo := (Finset.Ioc ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊).filter Nat.Prime
  let P_mid := (Finset.Ioc ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ (Nat.sqrt n / 2)).filter Nat.Prime
  let P_hi := (Finset.Ioc (Nat.sqrt n / 2) (Nat.sqrt (n / 2))).filter Nat.Prime
  have hP_lo_bd : P_lo ⊆ Pall n := fun p hp => by
    have hf := Finset.mem_filter.mp hp
    have hi := Finset.mem_Ioc.mp hf.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hi.1, ?_⟩, hf.2⟩
    have h1 : (p : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
      (by exact_mod_cast hi.2 : (p : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have h2 : (p : ℝ) ^ 2 ≤ (n : ℝ) / 2 := by
      have : ((n : ℝ) ^ (2 / 5 : ℝ)) ^ 2 = (n : ℝ) ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
      have h3 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
        have : (2 : ℝ) ^ 5 ≤ (n : ℝ) := by exact_mod_cast (show 32 ≤ n by omega)
        have h := Real.rpow_le_rpow (by norm_num) this (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rw [show ((2 : ℝ) ^ 5) ^ (1 / 5 : ℝ) = 2 by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num] at h; exact h
      have h4 : (n : ℝ) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn0]; norm_num
      nlinarith [Real.rpow_nonneg hn0.le (4 / 5 : ℝ)]
    exact Nat.le_sqrt.mpr (by
      have h2n : p ^ 2 ≤ n / 2 := by
        have h2p2 : 2 * p ^ 2 ≤ n := by exact_mod_cast (by linarith : 2 * (p : ℝ) ^ 2 ≤ (n : ℝ))
        omega
      simpa [sq] using h2n)
  have hlo_half : ∀ p ∈ P_lo, 2 * p ≤ Nat.sqrt n := fun p hp => by
    have h1 : (p : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ _).trans
        (Nat.floor_le (by positivity))
    have h2 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
      have : (4 : ℝ) ^ 5 ≤ (n : ℝ) := by exact_mod_cast (show 4 ^ 5 ≤ n by omega)
      have h := Real.rpow_le_rpow (by norm_num) this (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [show ((4 : ℝ) ^ 5) ^ (1 / 5 : ℝ) = 4 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num] at h; exact h
    have h3 : (4 : ℝ) * ((n : ℝ) ^ (2 / 5 : ℝ)) ^ 2 ≤ (n : ℝ) := by
      rw [show ((n : ℝ) ^ (2 / 5 : ℝ)) ^ 2 = (n : ℝ) ^ (4 / 5 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num]
      have h4 : (n : ℝ) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn0]; norm_num
      nlinarith [Real.rpow_nonneg hn0.le (4 / 5 : ℝ)]
    have h4p2 : (2 * p) * (2 * p) ≤ n := by
      exact_mod_cast (by nlinarith : (2 * (p : ℝ)) * (2 * (p : ℝ)) ≤ (n : ℝ))
    exact Nat.le_sqrt.mpr h4p2
  have hP_lo_hi : ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ ≤ ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hP_mid_lo : ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ ≤ Nat.sqrt n / 2 := by
    have h2 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
      have : (4 : ℝ) ^ 5 ≤ (n : ℝ) := by exact_mod_cast (show 4 ^ 5 ≤ n by omega)
      have h := Real.rpow_le_rpow (by norm_num) this (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [show ((4 : ℝ) ^ 5) ^ (1 / 5 : ℝ) = 4 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num] at h; exact h
    have h3 : 4 * ((n : ℝ) ^ (2 / 5 : ℝ)) ^ 2 ≤ (n : ℝ) := by
      rw [show ((n : ℝ) ^ (2 / 5 : ℝ)) ^ 2 = (n : ℝ) ^ (4 / 5 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num]
      have h4 : (n : ℝ) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn0]; norm_num
      nlinarith [Real.rpow_nonneg hn0.le (4 / 5 : ℝ)]
    have hfl : (⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := Nat.floor_le (by positivity)
    have hsq : (2 * ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊) * (2 * ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊) ≤ n := by
      have hsr : (2 * (⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ)) * (2 * (⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ)) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast hsr
    have := Nat.le_sqrt.mpr hsq; omega
  have hP_hi_lo : Nat.sqrt n / 2 ≤ Nat.sqrt (n / 2) := by
    refine Nat.le_sqrt.mpr ?_
    have hsn := Nat.sqrt_le n
    have hd := Nat.div_mul_le_self (Nat.sqrt n) 2
    have h2 : 2 * ((Nat.sqrt n / 2) * (Nat.sqrt n / 2)) ≤ Nat.sqrt n * Nat.sqrt n := by nlinarith
    omega
  have hP_part : Pall n = P_lo ∪ (P_mid ∪ P_hi) := by
    ext p; simp only [Pall, P_lo, P_mid, P_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases ha : p ≤ ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
      · exact Or.inl ⟨⟨h1, ha⟩, hp⟩
      · by_cases hb : p ≤ Nat.sqrt n / 2
        · exact Or.inr (Or.inl ⟨⟨by omega, hb⟩, hp⟩)
        · exact Or.inr (Or.inr ⟨⟨by omega, h2⟩, hp⟩)
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans (hP_mid_lo.trans hP_hi_lo)⟩, hp⟩
      · exact ⟨⟨by omega, h2.trans hP_hi_lo⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hD1 : Disjoint P_lo (P_mid ∪ P_hi) := Finset.disjoint_left.mpr fun p h1 h2 => by
    have h1' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    rcases Finset.mem_union.mp h2 with h | h
    · have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1; omega
    · have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1; omega
  have hD2 : Disjoint P_mid P_hi := Finset.disjoint_left.mpr fun p h1 h2 => by
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
  have hwp_lo : ∀ p ∈ P_lo, wpfn n p = -7 := fun p hp => by
    unfold wpfn; refine ite_eq_left ?_
    have h1 : (p : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ _).trans
        (Nat.floor_le (by positivity))
    have h2 : (p : ℝ) ^ 5 ≤ (n : ℝ) ^ 2 := by
      calc (p : ℝ) ^ 5 ≤ ((n : ℝ) ^ (2 / 5 : ℝ)) ^ (5 : ℕ) := pow_le_pow_left₀ (by positivity) h1 5
        _ = (n : ℝ) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    exact_mod_cast h2
  have hwp_mid : ∀ p ∈ P_mid, wpfn n p = 3 := fun p hp => by
    unfold wpfn; refine ite_eq_right ?_
    have h1 : (n : ℝ) ^ (2 / 5 : ℝ) < (p : ℝ) :=
      (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have h2 : (n : ℝ) ^ 2 < (p : ℝ) ^ 5 := by
      calc (n : ℝ) ^ 2 = ((n : ℝ) ^ (2 / 5 : ℝ)) ^ (5 : ℕ) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 5 : ℝ)) 5, ← Real.rpow_mul hn0.le]; norm_num
        _ < (p : ℝ) ^ 5 := pow_lt_pow_left₀ h1 (by positivity) (by decide)
    intro hle; have hle_r : (p : ℝ) ^ 5 ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle
    linarith
  have hwp_hi : ∀ p ∈ P_hi, wpfn n p = 3 := fun p hp => by
    unfold wpfn; refine ite_eq_right ?_
    have h1 : (n : ℝ) ^ (2 / 5 : ℝ) < (p : ℝ) := by
      have hfl : (⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) ≤ (Nat.sqrt n / 2 : ℕ) := by exact_mod_cast hP_mid_lo
      have hlt : ((Nat.sqrt n / 2 : ℕ) : ℝ) < (p : ℝ) := by
        exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hlt_fl : (n : ℝ) ^ (2 / 5 : ℝ) < (⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hp_ge : ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ + 1 ≤ p := by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; omega
      have hp_ge_r : (⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_ge
      linarith
    have h2 : (n : ℝ) ^ 2 < (p : ℝ) ^ 5 := by
      calc (n : ℝ) ^ 2 = ((n : ℝ) ^ (2 / 5 : ℝ)) ^ (5 : ℕ) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 5 : ℝ)) 5, ← Real.rpow_mul hn0.le]; norm_num
        _ < (p : ℝ) ^ 5 := pow_lt_pow_left₀ h1 (by positivity) (by decide)
    intro hle; have hle_r : (p : ℝ) ^ 5 ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle
    linarith
  have hE_bd (S : Finset ℕ) (hS : S ⊆ Pall n) := sum1_E_bd hCp hn hsqrt_sum S hS
  have hlog_inv_err : (n : ℝ) ^ (-(1 / 12 : ℝ)) * (Real.log (n : ℝ)) ^ 4 ≤ 48 ^ 4 := by
    have h := rpow_mul_log_pow_le hn1 (by norm_num : (0 : ℝ) < 1 / 12) (by decide : 0 < 4)
    norm_num at h ⊢; exact h
  have hinv_p_bd (S : Finset ℕ) (hS : ∀ p ∈ S, (p : ℝ) < (n : ℝ))
      {U : ℝ} (hU : 0 ≤ U)
      (hbd : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) ≤
        U / Real.log (n : ℝ) + Kp * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ)) :=
    sum1_inv_p_bd hKp hn hlog_inv_err S hS hU hbd
  have hlog_err_3 : (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ) ≤ 48 ^ 4 / (Real.log (n : ℝ)) ^ 3 := by
    rw [le_div_iff₀ (by positivity), mul_assoc,
      show Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 3 = (Real.log (n : ℝ)) ^ 4 by ring]
    exact hlog_inv_err
  have hhi_sum : 0 ≤ ∑ p ∈ P_hi, ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) ∧
      ∑ p ∈ P_hi, ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) ≤
        32 * Cπ ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 :=
    sum1_hi_bd hCπ hpi hn hT_inv_bd
  have hp_lo_sum := hpsum n hn (1 / 3) (2 / 5) (by norm_num) (by norm_num) (by norm_num)
  have hp_lo_log : (Real.log ((2 / 5 : ℝ) / (1 - 2 / 5)) - Real.log ((1 / 3 : ℝ) / (1 - 1 / 3))) =
      Real.log (4 / 3) := by
    rw [show (2 / 5 : ℝ) / (1 - 2 / 5) = 2 / 3 by norm_num,
      show (1 / 3 : ℝ) / (1 - 1 / 3) = 1 / 2 by norm_num,
      ← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [hp_lo_log] at hp_lo_sum
  have hp_mid_sum := hpsum n hn (2 / 5) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hp_mid_log : (Real.log ((1 / 2 : ℝ) / (1 - 1 / 2)) - Real.log ((2 / 5 : ℝ) / (1 - 2 / 5))) =
      Real.log (3 / 2) := by
    rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num,
      show (2 / 5 : ℝ) / (1 - 2 / 5) = 2 / 3 by norm_num,
      Real.log_one, zero_sub, ← Real.log_inv]; norm_num
  rw [hp_mid_log] at hp_mid_sum
  have hP_lo_lt_n : ∀ p ∈ P_lo, (p : ℝ) < (n : ℝ) := fun p hp => by
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have h2 : (p : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := (by exact_mod_cast h1 : (p : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have hn1' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    exact lt_of_le_of_lt h2 ((Real.rpow_lt_rpow_of_exponent_lt hn1' (by norm_num : (2 / 5 : ℝ) < 1)).trans_eq (Real.rpow_one _))
  have hP_mid_lt_n : ∀ p ∈ P_mid, (p : ℝ) < (n : ℝ) := fun p hp => by
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have h2 : (p : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have hpn : p ≤ Nat.sqrt n := h1.trans (Nat.div_le_self _ _)
      exact (by exact_mod_cast hpn : (p : ℝ) ≤ (Nat.sqrt n : ℝ)).trans (by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hn0.le]; exact_mod_cast Nat.sqrt_le' n)
    have hsq_lt : Real.sqrt (n : ℝ) < (n : ℝ) := by
      rw [Real.sqrt_lt' hn0, sq]
      have hn1' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      exact lt_mul_of_one_lt_right hn0 hn1'
    linarith
  have hP_mid_sub_hi : P_mid ⊆ (Finset.Ioc ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ ⌊(n : ℝ) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime := by
    intro p hp; have hf := Finset.mem_filter.mp hp; have hi := Finset.mem_Ioc.mp hf.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hi.1, ?_⟩, hf.2⟩
    refine (hi.2.trans (Nat.div_le_self _ _)).trans (Nat.le_floor ?_)
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) hn0.le]; exact_mod_cast Nat.sqrt_le' n
  have hP_mid_sub : P_mid ⊆ Pall n := fun p hp => by
    have hf := Finset.mem_filter.mp hp; have hi := Finset.mem_Ioc.mp hf.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hi.2.trans hP_hi_lo⟩, hf.2⟩
  have hP_mid_half : ∀ p ∈ P_mid, 2 * p ≤ Nat.sqrt n := fun p hp => by
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2; omega
  have hlo_s_lo : (9 / 32 : ℝ) / Real.log (n : ℝ) - Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 3 ≤
      ∑ p ∈ P_lo, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) := by
    have hlog_kp : Kp * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ) ≤ Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 3 := by
      rw [mul_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlog_err_3 hKp.le
    have h43_lo : (9 / 32 : ℝ) / Real.log (n : ℝ) ≤ Real.log (4 / 3) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right Mv01Primes.log_four_thirds_ge hln_pos.le
    linarith [(abs_le.mp hp_lo_sum).1, h43_lo, hlog_kp]
  have hlo_s_hi : ∑ p ∈ P_lo, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) ≤
      (1 / 3 : ℝ) / Real.log (n : ℝ) + Kp * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ) := by
    have h43 : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    have h43_hi : Real.log (4 / 3 : ℝ) / Real.log (n : ℝ) ≤ (1 / 3 : ℝ) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right h43 hln_pos.le
    linarith [(abs_le.mp hp_lo_sum).2, h43_hi]
  have hmid_s_hi : ∑ p ∈ P_mid, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) ≤
      (5 / 12 : ℝ) / Real.log (n : ℝ) + Kp * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ) := by
    have hsub : ∑ p ∈ P_mid, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) ≤
        ∑ p ∈ (Finset.Ioc ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ ⌊(n : ℝ) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime,
          (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hP_mid_sub_hi fun p hp _ => by
        have hpr := (Finset.mem_filter.mp hp).2
        have hp_le : (p : ℝ) ≤ (n : ℝ) :=
          (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ _).trans
            ((Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hn1 (by norm_num)))
        exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (by
          linarith [Real.log_le_log (by exact_mod_cast hpr.pos : (0 : ℝ) < p) hp_le]))
    have h32_hi : Real.log (3 / 2 : ℝ) / Real.log (n : ℝ) ≤ (5 / 12 : ℝ) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right Mv01Primes.log_three_halves_le hln_pos.le
    linarith [(abs_le.mp hp_mid_sum).2, h32_hi]
  have hlo_s_hi' : ∑ p ∈ P_lo, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) ≤
      (1 / 3 : ℝ) / Real.log (n : ℝ) + Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 3 := by
    have hlog_kp : Kp * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ) ≤ Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 3 := by
      rw [mul_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlog_err_3 hKp.le
    linarith [hlo_s_hi, hlog_kp]
  have hmid_s_hi' : ∑ p ∈ P_mid, (1 : ℝ) / ((p : ℝ) * (Real.log (n : ℝ) - Real.log (p : ℝ))) ≤
      (5 / 12 : ℝ) / Real.log (n : ℝ) + Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 3 := by
    have hlog_kp : Kp * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ) ≤ Kp * 48 ^ 4 / (Real.log (n : ℝ)) ^ 3 := by
      rw [mul_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlog_err_3 hKp.le
    linarith [hmid_s_hi, hlog_kp]
  have hS_lo_hi := sum1_lo_hi_bd hCp hKp hpa hn hP_lo_bd hlo_half hwp_lo hT_inv_bd (hE_bd P_lo hP_lo_bd) hlo_s_lo
  have hS_lo_lo := sum1_lo_lo_bd hCp hKp hpa hn hP_lo_bd hlo_half hwp_lo hT_inv_bd (hE_bd P_lo hP_lo_bd) hlo_s_hi'
    (hinv_p_bd P_lo hP_lo_lt_n (by norm_num : (0 : ℝ) ≤ 1 / 3) hlo_s_hi)
  have hS_mid_nn : 0 ≤ ∑ p ∈ P_mid, wpfn n p * ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) :=
    Finset.sum_nonneg fun p hp => by
      rw [hwp_mid p hp]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun t ht =>
        (by positivity : (0 : ℝ) ≤ 1 / Real.log (n : ℝ)).trans (hT_inv_bd p (hP_mid_sub hp) t ht).1)
  have hS_mid_hi := sum1_mid_hi_bd hCp hKp hpa hn hP_mid_sub hP_mid_half hwp_mid hT_inv_bd (hE_bd P_mid hP_mid_sub) hmid_s_hi'
    (hinv_p_bd P_mid hP_mid_lt_n (by norm_num : (0 : ℝ) ≤ 5 / 12) hmid_s_hi)
  have hS_hi_eq : ∑ p ∈ P_hi, wpfn n p * ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) =
      3 * ∑ p ∈ P_hi, ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p hp => by rw [hwp_hi p hp]
  have hpart_sum : ∑ p ∈ Pall n, wpfn n p * ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ) =
      (∑ p ∈ P_lo, wpfn n p * ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ)) +
      (∑ p ∈ P_mid, wpfn n p * ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ)) +
      (∑ p ∈ P_hi, wpfn n p * ∑ t ∈ Tset n p, (1 : ℝ) / Real.log ((n - p * t : ℕ) : ℝ)) := by
    rw [hP_part, Finset.sum_union hD1, Finset.sum_union hD2, add_assoc]
  rw [hpart_sum] at hrect
  rw [hS1_eq]
  exact sum1_combine hCp hKp hn hrect hS_lo_hi hS_lo_lo hS_mid_nn hS_mid_hi
    (by rw [hS_hi_eq]; linarith [hhi_sum.1]) (by rw [hS_hi_eq]; linarith [hhi_sum.2])


end Mv01Sum1
