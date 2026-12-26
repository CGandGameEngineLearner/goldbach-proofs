import Conjectures.Goldbach.SurplusAffineIdentity.LocalRealLeftDefs
import Conjectures.Goldbach.SurplusAffineMarks
import Conjectures.Goldbach.SurplusAffineMarkedLog
import Conjectures.Goldbach.SurplusAffineMarkedHinge

/- The marked logarithm and the restriction of the mark set to a divisor
   follow the corresponding reductions of SurplusAffineRealPair. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace SAXILL

variable {N n r : ℕ} {c ε V : ℝ}

lemma hn1 (hn : 4 ≤ N) : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
lemma hn0 (hn : 4 ≤ N) : (0:ℝ) < N := zero_lt_one.trans (hn1 hn)
lemma hl0 (hn : 4 ≤ N) : 0 < L N := Real.log_pos (hn1 hn)
lemma hz0 (hn : 4 ≤ N) (ε : ℝ) : 0 < Z N ε := Real.rpow_pos_of_pos (hn0 hn) _

set_option maxHeartbeats 2500000 in
lemma h_range (hn : 4 ≤ N) (hc : c ≤ 1/2) (hr : r ∈ R N c) :
    0 ≤ h N r ∧ h N r ≤ 2 := by
  obtain ⟨_,hrp,_,hr'⟩ := mem_filter.mp hr
  have hh := Real.log_le_log (show 0 < (r:ℝ) by exact_mod_cast hrp.pos) hr'
  rw [Real.log_rpow (hn0 hn)] at hh
  have hw : Real.log r / L N ≤ 1/2 := (div_le_iff₀ (hl0 hn)).mpr
    (hh.trans (mul_le_mul_of_nonneg_right hc (hl0 hn).le))
  have ht : 0 < 1 - Real.log r / L N := by linarith
  exact ⟨(one_div_pos.mpr ht).le,(div_le_iff₀ ht).mpr (by linarith)⟩

set_option maxHeartbeats 2500000 in
lemma A_sub (hn : n ≤ N) : A N c n ⊆ R N c := by
  intro p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  obtain ⟨hpp,hpd,hpn⟩ := Nat.mem_primeFactors.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.pos,(Nat.le_of_dvd (Nat.pos_of_ne_zero hpn) hpd).trans hn⟩,hpp,h⟩

set_option maxHeartbeats 2500000 in
lemma C_bound (hn : 4 ≤ N) (hc : c ≤ 1/2) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    |C N c n| ≤ 5 := by
  have hs : (A N c n).card ≤ 2 :=
    (card_le_card (show A N c n ⊆ n.primeFactors.filter (fun r => N < r^3) from fun _ hr =>
      mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.1⟩)).trans
        (Conjectures.Goldbach.SurplusAffineMarks N n hn1 hnN)
  have hh : (A N c n).card ≤ (2:ℝ) := by exact_mod_cast hs
  have hu := (abs_sum_le_sum_abs (h N) (A N c n)).trans (sum_le_card_nsmul _ _ (2:ℝ)
    (fun r hr => by
      obtain ⟨h0,h2⟩ := h_range hn hc (A_sub hnN hr)
      rw [abs_of_nonneg h0];exact h2))
  rw [nsmul_eq_mul] at hu
  refine (abs_add_le _ _).trans ?_
  rw [abs_one]
  linarith

set_option maxHeartbeats 2500000 in
lemma S_bound (hn : 4 ≤ N) (hc : c ≤ 1/2) (he : ε < 1/1000)
    (hy : 1 ≤ n) (hy' : n ≤ N) :
    |S N (Z N ε) (C N c) n| ≤ (n.divisors.card:ℝ) * 5 := by
  unfold S
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ ?_
  intro d hd
  have hd0 := Nat.pos_of_mem_divisors hd
  have hdN := (Nat.le_of_dvd hy (Nat.dvd_of_mem_divisors hd)).trans hy'
  have hμ : |mu d| ≤ 1 := by
    unfold mu
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have ht : max (t N (Z N ε) d) 0 ≤ 1 := by
    refine max_le ((div_le_one (hl0 hn)).mpr ?_) zero_le_one
    rw [Real.log_div (hz0 hn ε).ne' (by positivity),Z,Real.log_rpow (hn0 hn)]
    have hl := hl0 hn
    unfold L at *
    nlinarith [Real.log_natCast_nonneg d]
  rw [abs_mul,abs_mul,abs_of_nonneg (le_max_right _ (0:ℝ))]
  exact (mul_le_mul (mul_le_mul hμ (C_bound hn hc hd0 hdN) (abs_nonneg _) zero_le_one)
    ht (le_max_right _ _) (by norm_num)).trans_eq (by ring)

set_option maxHeartbeats 2500000 in
lemma TU (_hn : 4 ≤ N) (hv : 0 < V) (hy : 1 < n) :
    T N V n = ArithmeticFunction.vonMangoldt n / L N := by
  have hh := Conjectures.Goldbach.SurplusAffineMarkedLog n V ∅ (h N) hy hv (by simp)
  simp only [filter_empty,sum_empty,add_zero,sub_zero,mul_one] at hh
  unfold T U t mu
  simp only [mul_one,← mul_div_assoc,← sum_div,hh]

set_option maxHeartbeats 2500000 in
lemma TU_bound (hn : 4 ≤ N) (hv : 0 < V) (hy : 1 < n) (hy' : n ≤ N) :
    |T N V n - P n| ≤ 1 := by
  rw [TU hn hv hy]
  have h0 := div_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)) (hl0 hn).le
  have h1 : ArithmeticFunction.vonMangoldt n / L N ≤ 1 := (div_le_one (hl0 hn)).mpr
    (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
      (show 0 < (n:ℝ) by positivity) (Nat.cast_le.mpr hy')))
  unfold P
  split_ifs <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

set_option maxHeartbeats 2500000 in
private lemma normalized (N : ℕ) (hn : 4 ≤ N) (V : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    S N V f n = (∑ d ∈ n.divisors, mu d * f d * max (Real.log (V/d)) 0) / L N := by
  rw [S,sum_div]
  refine sum_congr rfl fun d _ => ?_
  have hmax := max_div_div_right (hl0 hn).le (Real.log (V/d)) 0
  rw [zero_div] at hmax
  rw [t,hmax,mul_div_assoc]

set_option maxHeartbeats 2500000 in
lemma S_marked (hn : 4 ≤ N) (hv : 0 < V) (hy : 0 < n)
    (hs : ∀ r ∈ A N c n, ¬r^2 ∣ n) :
    S N V (C N c) n =
      S N V U n - ∑ r ∈ A N c n, h N r * S N (V/r) U (n/r) := by
  have hh := Conjectures.Goldbach.SurplusAffineMarkedHinge n V (A N c n) (h N) hy hv (by
    intro r hr
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hr).1
    exact ⟨hp,hd,hs r hr⟩)
  dsimp only at hh
  have he (d : ℕ) (hd : d ∈ n.divisors) :
      A N c d = (A N c n).filter fun r => r ∣ d := by
    have hdv := Nat.dvd_of_mem_divisors hd
    have hd0 := (Nat.pos_of_dvd_of_pos hdv hy).ne'
    ext p
    simp only [A, mem_filter, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨⟨⟨h.1.1,dvd_trans h.1.2.1 hdv,hy.ne'⟩,h.2⟩,h.1.2.1⟩,
      fun h => ⟨⟨h.1.1.1,h.2,hd0⟩,h.1.2⟩⟩
  have hfirst : (∑ d ∈ n.divisors, mu d * C N c d * max (Real.log (V/d)) 0) =
      ∑ d ∈ n.divisors, mu d * (1 + ∑ r ∈ (A N c n).filter (fun r => r ∣ d), h N r) *
        max (Real.log (V/d)) 0 := by
    exact sum_congr rfl fun d hd => by rw [C,he d hd]
  simp_rw [normalized N hn]
  rw [hfirst]
  unfold U mu
  simp only [mul_one]
  rw [hh,sub_div]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun r _ => ?_
  ring

def envelope (N : ℕ) (V : ℝ) (g n : ℕ) :=
  |hinge N (Y N) g n| + |hinge N V g n|
def major (N : ℕ) (c V : ℝ) (n : ℕ) :=
  envelope N V 1 n + ∑ r ∈ R N c, h N r * envelope N V r n

lemma major_nn (hn : 4 ≤ N) (hc : c ≤ 1/2) (V : ℝ) (n : ℕ) : 0 ≤ major N c V n := by
  have hp (g : ℕ) : 0 ≤ envelope N V g n := by unfold envelope; positivity
  exact add_nonneg (hp _) (sum_nonneg fun r hr => mul_nonneg (h_range hn hc hr).1 (hp _))

set_option maxHeartbeats 2500000 in
lemma S_major (hn : 4 ≤ N) (hc : c ≤ 1/2) (hv : 0 < V)
    (hy : 0 < n) (hy' : n ≤ N) (hs : ∀ r ∈ A N c n, ¬r^2 ∣ n) :
    |S N V (C N c) n| ≤ major N c V n := by
  rw [S_marked hn hv hy hs]
  apply (abs_sub _ _).trans
  apply add_le_add
  · unfold envelope
    apply le_add_of_nonneg_of_le (abs_nonneg _)
    simp [hinge]
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun r => h N r * envelope N V r n)
      (A_sub hy') (fun r hr _ => mul_nonneg (h_range hn hc hr).1 (by unfold envelope; positivity)))
    apply sum_le_sum
    intro r hr
    have h0 := (h_range hn hc (A_sub hy' hr)).1
    have hd := (Nat.mem_primeFactors.mp (mem_filter.mp hr).1).2.1
    rw [abs_mul,abs_of_nonneg h0]
    apply mul_le_mul_of_nonneg_left _ h0
    unfold envelope
    apply le_add_of_nonneg_of_le (abs_nonneg _)
    simp [hinge,hd]

end SAXILL
