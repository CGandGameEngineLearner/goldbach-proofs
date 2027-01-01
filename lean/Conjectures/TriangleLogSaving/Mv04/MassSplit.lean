import Conjectures.TriangleLogSaving.Mv04.Base
import Conjectures.TriangleLogSaving.Mv01

-- Adapted from Conjectures.TriangleLogSaving.Mv01.T3, Goldbach Proofs contributors, Apache-2.0.
namespace MVFour
open Filter Topology Finset MeasureTheory
open scoped BigOperators ArithmeticFunction.Moebius
private lemma minFac_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (p ^ a).minFac = p := by
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hp.two_le (dvd_pow_self p (by omega))
  · have hpos : p ^ a ≠ 1 := by
      have := hp.two_le; have := Nat.le_self_pow (by omega : a ≠ 0) p; omega
    have hmp := Nat.minFac_prime hpos
    have hd := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ a))
    rw [((Nat.dvd_prime hp).mp hd).resolve_left hmp.ne_one]

noncomputable def T1 (m X : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 X).filter (fun k => k.Coprime m),
    (ArithmeticFunction.moebius k : ℝ) / (k.totient : ℝ)
lemma t3_inner_eq (n c : ℕ) (e : ℕ) (he : IsPrimePow e) (hce : e.Coprime n) :
    (∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n),
        (ArithmeticFunction.moebius k : ℝ) / ((k * e).totient : ℝ)) =
      T1 n c / (e.totient : ℝ) +
        T1 (e.minFac * n) (c / e.minFac) / ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2) := by
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).mp he
  have hmf : (p ^ a).minFac = p := minFac_prime_pow hp ha
  rw [hmf]
  have hp_phi : (p ^ a).totient = p ^ (a - 1) * (p - 1) := Nat.totient_prime_pow hp ha
  have hsplit : (∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n),
        (ArithmeticFunction.moebius k : ℝ) / ((k * p ^ a).totient : ℝ)) =
      (∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ ¬ p ∣ k),
        (ArithmeticFunction.moebius k : ℝ) / (k.totient : ℝ)) / ((p ^ a).totient : ℝ) +
      (∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ p ∣ k),
        (ArithmeticFunction.moebius k : ℝ) / ((k * p ^ a).totient : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 c).filter (fun k => k.Coprime n)) (fun k => ¬ p ∣ k)]
    congr 1
    · rw [Finset.sum_div, Finset.filter_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hnd : ¬ p ∣ k := (Finset.mem_filter.mp hk).2.2
      have hcop : Nat.Coprime k (p ^ a) := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right a
      rw [Nat.totient_mul hcop, Nat.cast_mul, div_div]
    · rw [Finset.filter_filter]
      refine Finset.sum_congr (by ext k; simp) (fun _ _ => rfl)
  have hdiv_gen (p : ℕ) (hp : p.Prime) (hpn : p.Coprime n) (A : ℕ) :
      (∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ p ∣ k),
          (ArithmeticFunction.moebius k : ℝ) / ((k * p ^ A).totient : ℝ)) =
        -(T1 (p * n) (c / p) / (((p ^ A : ℕ) : ℝ) * (if A = 0 then (p : ℝ) - 1 else (p : ℝ) - 1))) := by

    have hsub : (Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ p ∣ k) =
        ((Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ p ^ 2 ∣ k)) ∪
        ((Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ p ∣ k ∧ ¬ p ^ 2 ∣ k)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hk, hkn, hd⟩
        by_cases h2 : p ^ 2 ∣ k
        · exact Or.inl ⟨hk, hkn, h2⟩
        · exact Or.inr ⟨hk, hkn, hd, h2⟩
      · rintro (⟨hk, hkn, h2⟩ | ⟨hk, hkn, hd, _⟩)
        · exact ⟨hk, hkn, dvd_trans (dvd_pow_self p (by decide)) h2⟩
        · exact ⟨hk, hkn, hd⟩
    have hdisj : Disjoint ((Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ p ^ 2 ∣ k))
        ((Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ p ∣ k ∧ ¬ p ^ 2 ∣ k)) :=
      Finset.disjoint_left.mpr fun k h1 h2 =>
        (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
    rw [hsub, Finset.sum_union hdisj, Finset.sum_eq_zero (fun k hk => by
      have hns : ¬ Squarefree k := fun hs =>
        hp.not_isUnit (hs p (by rw [← sq]; exact (Finset.mem_filter.mp hk).2.2))
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns, Int.cast_zero, zero_div]),
      zero_add]
    unfold T1
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun k => k / p) (fun m => p * m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hkf := Finset.mem_filter.mp hk
      have hkc := Finset.mem_Icc.mp hkf.1
      have heq := Nat.mul_div_cancel' hkf.2.2.1
      have hm1 : 1 ≤ k / p := Nat.pos_of_ne_zero fun h => by simp [h] at heq; omega
      have hnpm : ¬ p ∣ k / p := fun h => hkf.2.2.2 (by
        obtain ⟨t, ht⟩ := h; exact ⟨t, by rw [← heq, ht]; ring⟩)
      have hmn : (k / p).Coprime n := by
        rw [← heq] at hkf; exact (Nat.coprime_mul_iff_left.mp hkf.2.1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, Nat.div_le_div_right hkc.2⟩,
        Nat.coprime_mul_iff_right.mpr ⟨(hp.coprime_iff_not_dvd.mpr hnpm).symm, hmn⟩⟩
    · intro m hm
      have hmf := Finset.mem_filter.mp hm
      have hmc := Finset.mem_Icc.mp hmf.1
      obtain ⟨hmp, hmn⟩ := Nat.coprime_mul_iff_right.mp hmf.2
      have hpm_le : p * m ≤ c :=
        (Nat.mul_le_mul_left p hmc.2).trans (Nat.mul_div_le c p)
      have hnd2 : ¬ p ^ 2 ∣ p * m := fun h => by
        rw [sq] at h
        exact hp.coprime_iff_not_dvd.mp hmp.symm (Nat.dvd_of_mul_dvd_mul_left hp.pos h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith [hp.pos], hpm_le⟩,
        Nat.coprime_mul_iff_left.mpr ⟨hpn, hmn⟩, dvd_mul_right p m, hnd2⟩
    · intro k hk; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2.2.1
    · intro m _; exact Nat.mul_div_cancel_left m hp.pos
    · intro k hk
      have hkf := Finset.mem_filter.mp hk
      have heq := Nat.mul_div_cancel' hkf.2.2.1
      have hnpm : ¬ p ∣ k / p := fun h => hkf.2.2.2 (by
        obtain ⟨t, ht⟩ := h; exact ⟨t, by rw [← heq, ht]; ring⟩)
      have hcop : Nat.Coprime p (k / p) := hp.coprime_iff_not_dvd.mpr hnpm
      have hcop2 : Nat.Coprime (k / p) (p ^ (A + 1)) := hcop.symm.pow_right (A + 1)
      have hmu : ArithmeticFunction.moebius k = -ArithmeticFunction.moebius (k / p) := by
        have h' := congrArg (fun x => ArithmeticFunction.moebius x) heq
        rw [← h', ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime hp]; ring
      have hphi : (k * p ^ A).totient = (k / p).totient * p ^ A * (p - 1) := by
        have hkp : k * p ^ A = k / p * p ^ (A + 1) := by
          calc k * p ^ A = (p * (k / p)) * p ^ A := by rw [heq]
            _ = k / p * p ^ (A + 1) := by rw [pow_succ]; ring
        rw [hkp, Nat.totient_mul hcop2, Nat.totient_prime_pow hp (by omega)]
        simp [mul_assoc]
      simp only [ite_self]
      rw [hmu, Int.cast_neg, hphi, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_one]
      have hne1 : ((k / p).totient : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (by
          have := (Finset.mem_Icc.mp hkf.1).1
          exact Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at heq; omega)).ne'
      have hne2 : ((p ^ A : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos A).ne'
      have hne3 : (p : ℝ) - 1 ≠ 0 := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith
      field_simp [hne1, hne2, hne3]
  have hpn : p.Coprime n := (Nat.coprime_pow_left_iff ha p n).mp hce
  have hnd_eq : (∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ ¬ p ∣ k),
        (ArithmeticFunction.moebius k : ℝ) / (k.totient : ℝ)) =
      T1 n c + T1 (p * n) (c / p) / ((p : ℝ) - 1) := by
    have hdiv0 := hdiv_gen p hp hpn 0
    simp only [pow_zero, mul_one, Nat.cast_one, one_mul, ite_true] at hdiv0
    have htot := Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 c).filter (fun k => k.Coprime n)) (fun k => ¬ p ∣ k)
      (fun k => (ArithmeticFunction.moebius k : ℝ) / (k.totient : ℝ))
    simp only [Finset.filter_filter, not_not] at htot
    change _ + _ = T1 n c at htot
    linarith
  have hdiv_eq : (∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ p ∣ k),
        (ArithmeticFunction.moebius k : ℝ) / ((k * p ^ a).totient : ℝ)) =
      -(T1 (p * n) (c / p) / (((p ^ a : ℕ) : ℝ) * ((p : ℝ) - 1))) := by
    have h := hdiv_gen p hp hpn a
    simp only [ite_self] at h
    exact h
  rw [hsplit, hnd_eq, hdiv_eq]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  rw [hp_phi, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hp.pos, Nat.cast_one]
  have hpa : (p : ℝ) ^ a = (p : ℝ) ^ (a - 1) * (p : ℝ) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
  rw [hpa]
  field_simp [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) ^ (a - 1) ≠ 0 by positivity]
  ring
end MVFour
