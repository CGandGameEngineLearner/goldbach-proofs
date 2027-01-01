import Conjectures.TriangleLogSaving.Mv04.SieveLocal

open Finset Filter
open scoped Classical
noncomputable section
namespace MVFour.Sieve
open MvPairEight.Distribution

variable {n m p : ℕ} {S : Finset ℕ}

def test (n m i : ℕ) (p : ℕ) := g n p (m*(i+1))
def event (n m : ℕ) (S : Finset ℕ) (i : ℕ) := ∏ p ∈ S, test n m i p

lemma test_unchanged (n m : ℕ) (hp : p ∈ S) (i j : ℕ) :
    test n m (i+base S*j) p = test n m i p := by
  have hd : p ∣ base S := dvd_prod_of_mem id hp
  have hz : (base S*j) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd j)
  have hm : i + base S*j + 1 ≡ i + 1 [MOD p] := by
    apply Nat.ModEq.add_right 1
    rw [Nat.ModEq, Nat.add_mod, hz, add_zero, Nat.mod_mod]
  have he : (m * (i + base S*j + 1)) % p = (m * (i+1)) % p := hm.mul_left m
  simp only [test,g,he]

lemma event_shift (n m : ℕ) (S : Finset ℕ) (i j : ℕ) :
    event n m S (i+base S*j) = event n m S i :=
  prod_congr rfl fun _ hp => test_unchanged n m hp i j

lemma period_exact (h : Valid n S) (m : ℕ) :
    ∑ i ∈ range (base S), event n m S i = (base S:ℝ) * ∏ p ∈ S, a p := by
  induction S using Finset.induction_on with
  | empty => simp [base,event]
  | @insert p S hp ih =>
    have hs := h.sub (subset_insert p S)
    obtain ⟨hp0,hp2,hn⟩ := h p (mem_insert_self _ _)
    have hnd : ¬p ∣ base S := by
      intro hd
      have hu := Nat.mem_primeFactors.mpr ⟨hp0,hd,hs.pos.ne'⟩
      rw [show (base S).primeFactors = _ from Nat.primeFactors_prod
        (fun z hz => (hs z hz).1)] at hu
      exact hp hu
    have hbase : base (insert p S) = base S*p := by rw [base,base,prod_insert hp,mul_comm]
    have sum_aux (i : ℕ) : (∑ j ∈ range p, event n m (insert p S) (i+base S*j)) =
        ((p:ℝ)*a p) * event n m S i := by
      rw [← g_period hp0 hp2 hn hnd (i+1) m,sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [event,prod_insert hp]
      change g n p (m*(i+base S*j+1))*event n m S (i+base S*j) = _
      rw [event_shift, add_right_comm i (base S*j) 1]
    rw [hbase,split_range,sum_comm]
    simp only [sum_aux,← mul_sum,ih hs,Nat.cast_mul,prod_insert hp]
    ring

lemma period_many (h : Valid n S) (m l : ℕ) :
    ∑ i ∈ range (base S*l), event n m S i = (base S:ℝ)*l * ∏ p ∈ S, a p := by
  rw [split_range]
  simp only [event_shift,period_exact h,sum_const,card_range,nsmul_eq_mul]
  ring

lemma event_bounds (h : Valid n S) (m i : ℕ) : 0 ≤ event n m S i :=
  prod_nonneg fun p hp => (g_bounds (h p hp).2.1 (h p hp).2.2 _).1

lemma aggr (h : Valid n S) : 0 ≤ ∏ p ∈ S, a p ∧ (∏ p ∈ S, a p) ≤ 1 := by
  constructor
  · exact prod_nonneg fun p hp => (a_pos (h p hp).2.1).le
  · exact prod_le_one₀ (fun p hp => (a_pos (h p hp).2.1).le)
      (fun p hp => (a_lt (h p hp).2.1).le)

lemma event_estimate (h : Valid n S) (hm : 1 ≤ m) :
    |(∑ i ∈ range (n/m), event n m S i) - ((n:ℝ)/m) * ∏ p ∈ S, a p| ≤ (base S : ℝ) := by
  let l := (n/m) / base S
  have hd := h.pos
  have h1 : base S*l ≤ n/m := Nat.mul_div_le _ _
  have h2 : n/m < base S*(l+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have h3 : (base S:ℝ)*l ≤ (n:ℝ)/m := by
    rw [le_div_iff₀ (by positivity : 0 < (m:ℝ))]
    exact_mod_cast (Nat.le_div_iff_mul_le hm).mp h1
  have h4 : (n:ℝ)/m ≤ (base S:ℝ)*((l:ℝ)+1) := by
    rw [div_le_iff₀ (by positivity : 0 < (m:ℝ))]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hm).mp h2).le
  have g1 := sum_le_sum_of_subset_of_nonneg (range_mono h1)
    (fun i _ _ => event_bounds h m i)
  have g2 := sum_le_sum_of_subset_of_nonneg (range_mono h2.le)
    (fun i _ _ => event_bounds h m i)
  rw [period_many h] at g1
  rw [period_many h,Nat.cast_add,Nat.cast_one] at g2
  obtain ⟨ha,hb⟩ := aggr h
  have h5 := mul_le_mul_of_nonneg_right h3 ha
  have h6 := mul_le_mul_of_nonneg_right h4 ha
  have h7 := mul_le_of_le_one_right (show 0 ≤ (base S:ℝ) by positivity) hb
  rw [abs_le]
  constructor <;> linarith only [h5,h6,h7,g1,g2]

lemma sum_multiples (hm : 1 ≤ m) (f : ℕ → ℝ) :
    (∑ q ∈ (Icc 1 n).filter (m ∣ ·), f q) =
      ∑ i ∈ range (n/m), f (m*(i+1)) := by
  refine sum_bij' (fun q _ => q/m - 1) (fun i _ => m*(i+1)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    have hd := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp h1).1 h2) hm
    have hle : q/m ≤ n/m := Nat.div_le_div_right (mem_Icc.mp h1).2
    exact mem_range.mpr (by omega)
  · intro i hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm (by omega),
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm).mp (mem_range.mp hi)⟩,dvd_mul_right _ _⟩
  · intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    rw [Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp h1).1 h2) hm),
      Nat.mul_div_cancel' h2]
  · intro i _
    rw [Nat.mul_div_cancel_left _ hm,Nat.add_sub_cancel]
  · intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    rw [Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp h1).1 h2) hm),
      Nat.mul_div_cancel' h2]

end MVFour.Sieve
