import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.RecoveryBridge
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.RankTwo

open Finset

namespace Conjectures.Goldbach.BlueFareyRecoveryRows

lemma rank_two_mul
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) :
    Recov.rank (r * s) = 2 := by
  classical
  have hcop : r.Coprime s :=
    BlueFareyRankTwo.prime_coprime_of_ne hr hs hrs
  have hperm := Nat.perm_primeFactorsList_mul_of_coprime hcop
  unfold Recov.rank
  calc
    (r * s).primeFactorsList.length =
        (r.primeFactorsList ++ s.primeFactorsList).length :=
      hperm.length_eq
    _ = 2 := by
      simp [Nat.primeFactorsList_prime hr,
        Nat.primeFactorsList_prime hs]

lemma minFac_two_mul
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r < s) :
    Nat.minFac (r * s) = r := by
  have hne : r * s ≠ 1 := by
    nlinarith [hr.two_le, hs.two_le]
  have hmin : (Nat.minFac (r * s)).Prime :=
    Nat.minFac_prime hne
  have hmin2 : 2 ≤ Nat.minFac (r * s) := hmin.two_le
  have hdvd : Nat.minFac (r * s) ∣ r * s :=
    Nat.minFac_dvd _
  have hle : Nat.minFac (r * s) ≤ r :=
    Nat.minFac_le_of_dvd hr.two_le (dvd_mul_right r s)
  rcases hmin.dvd_mul.mp hdvd with hdr | hds
  · rcases (Nat.dvd_prime hr).mp hdr with hone | hrEq
    · omega
    · omega
  · rcases (Nat.dvd_prime hs).mp hds with hone | hsEq
    · omega
    · omega

lemma w_two_eq_one_of_cube
    {N p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hcube : N < p ^ 3) (hbound : p * q ≤ N) :
    Recov.w (p * q) = 1 := by
  apply BlueFareyRankTwo.w_two_eq_one hp hq hpq
  have hp3ltp4 : p ^ 3 < p ^ 4 := by
    have hpos : 0 < p ^ 3 := pow_pos hp.pos 3
    have hmul : p ^ 3 * 1 < p ^ 3 * p :=
      Nat.mul_lt_mul_of_pos_left hp.one_lt hpos
    simpa [pow_succ] using hmul
  have hpqLt : p * q < p ^ 4 :=
    lt_of_le_of_lt hbound (lt_trans hcube hp3ltp4)
  have hpqPos : 0 < p * q :=
    Nat.mul_pos hp.pos hq.pos
  have hpqPosR : (0 : ℝ) < ((p * q : ℕ) : ℝ) := by
    exact_mod_cast hpqPos
  have hpqLtR : ((p * q : ℕ) : ℝ) < ((p ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast hpqLt
  have hlogLt := Real.log_lt_log
    hpqPosR hpqLtR
  have hp4log : Real.log (((p ^ 4 : ℕ) : ℝ)) =
      4 * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  rw [hp4log] at hlogLt
  nlinarith

lemma mem_U_two_mul
    {η : ℝ} {N r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hrs : r < s)
    (hmN : r * s < N) (hc : (r * s).Coprime N)
    (hlow : (N : ℝ) ≤
      ((r * s : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 3)
    (hup : (N : ℝ) ≤
      ((N - r * s : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 3)
    (hrough : (N : ℝ) ^ η ≤ (r : ℝ)) :
    r * s ∈ Recov.U η N := by
  classical
  have hcop : r.Coprime s :=
    BlueFareyRankTwo.prime_coprime_of_ne hr hs (ne_of_lt hrs)
  have hsq : Squarefree (r * s) :=
    (Nat.squarefree_mul hcop).mpr ⟨hr.squarefree, hs.squarefree⟩
  have hmin : Nat.minFac (r * s) = r :=
    minFac_two_mul hr hs hrs
  have hA : r * s ∈ Recov.A η N := by
    unfold Recov.A
    refine Finset.mem_filter.mpr ⟨?_, hsq, hc, hlow, hup, ?_⟩
    · apply Finset.mem_Ico.mpr
      constructor
      · have hr2 : 2 ≤ r := hr.two_le
        have hs2 : 2 ≤ s := hs.two_le
        nlinarith
      · exact hmN
    · rw [hmin]
      exact hrough
  unfold Recov.U
  refine Finset.mem_filter.mpr ⟨hA, ?_⟩
  left
  exact rank_two_mul hr hs (ne_of_lt hrs)

lemma mem_V_of_two_products
    {η : ℝ} {N p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hr : r.Prime) (hs : s.Prime) (hrs : r < s)
    (hsum : r * s + p * q = N)
    (hcopR : (r * s).Coprime N)
    (hcopQ : (p * q).Coprime N)
    (hlowR : (N : ℝ) ≤
      ((r * s : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 3)
    (hupR : (N : ℝ) ≤
      ((p * q : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 3)
    (hlowQ : (N : ℝ) ≤
      ((p * q : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 3)
    (hupQ : (N : ℝ) ≤
      ((r * s : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 3)
    (hroughR : (N : ℝ) ^ η ≤ (r : ℝ))
    (hroughQ : (N : ℝ) ^ η ≤ (p : ℝ)) :
    r * s ∈ Recov.V η N := by
  classical
  have hRpos : 0 < r * s :=
    Nat.mul_pos hr.pos hs.pos
  have hQpos : 0 < p * q :=
    Nat.mul_pos hp.pos hq.pos
  have hmN : r * s < N := by omega
  have hsub : N - r * s = p * q := by omega
  have hQsub : N - p * q = r * s := by omega
  have hRup : (N : ℝ) ≤
      ((N - r * s : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    rw [hsub]
    exact hupR
  have hU : r * s ∈ Recov.U η N :=
    mem_U_two_mul hr hs hrs hmN hcopR hlowR hRup hroughR
  unfold Recov.V
  refine Finset.mem_filter.mpr ⟨hU, ?_⟩
  constructor
  · rw [hsub]
    have hQup : (N : ℝ) ≤
        ((N - p * q : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
      rw [hQsub]
      exact hupQ
    have hQu : p * q ∈ Recov.U η N :=
      mem_U_two_mul hp hq hpq
        (by omega) hcopQ hlowQ hQup hroughQ
    exact (Finset.mem_filter.mp hQu).1
  · rw [hsub]
    exact le_of_eq (rank_two_mul hp hq (ne_of_lt hpq)).symm

end Conjectures.Goldbach.BlueFareyRecoveryRows
