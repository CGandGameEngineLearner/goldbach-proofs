import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Tail

/- Apache-2.0. A finite initial reserve with an integral tail. -/
namespace OrdinaryQ
open Finset

def primesTo (N : ℕ) :=
  (List.range (N+1)).filter (fun p => decide (2 < p ∧ Nat.Prime p))

theorem primes_mem {p N : ℕ} : p ∈ primesTo N ↔ p ≤ N ∧ 2 < p ∧ p.Prime := by
  simp [primesTo]

theorem primes_sorted (N : ℕ) : (primesTo N).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

def sieveList : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def keep (p : ℕ) : Bool :=
  Nat.blt 2 p && sieveList.all fun a => Nat.beq a p || !(Nat.beq (Nat.mod p a) 0)

theorem keep_prime {p : ℕ} (hp : p.Prime) (ho : 2 < p) : keep p = true := by
  unfold keep
  rw [Bool.and_eq_true]
  refine ⟨by simpa using ho,List.all_eq_true.mpr ?_⟩
  intro a ha
  have hh : 2 ≤ a := of_decide_eq_true (List.all_eq_true.mp
    (show sieveList.all (fun n => decide (2 ≤ n)) = true by decide) a ha)
  by_cases he : a = p
  · subst a; simp
  have hd : ¬ a ∣ p := fun h => by rcases (Nat.dvd_prime hp).mp h with e|e <;> omega
  have hn : Nat.beq (Nat.mod p a) 0 = false := by
    apply Bool.eq_false_iff.mpr
    exact fun e => hd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true e))
  simp [hn]

def chunk (a n : ℕ) := ((List.range' a n).map (fun p =>
  if keep p then unitN/(p*p)+1 else 0)).sum

theorem chunk_sum (a n : ℕ) : chunk a n =
    ∑ p ∈ Ico a (a+n), if keep p then unitN/(p*p)+1 else 0 := by
  unfold chunk
  rw [← List.sum_toFinset _ (List.nodup_range' 1)]
  congr 1
  ext i
  simp only [List.mem_toFinset,List.mem_range',mem_Ico,one_mul]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  exact fun h => ⟨i-a,by omega,by omega⟩

def qterm (p : ℕ) : ℕ := if keep p then unitN/(p*p)+1 else 0

theorem reserve_init {K t : ℕ} (hk : 0 < K)
    (hu : (∑ p ∈ Ico 0 (K+1), qterm p) + (unitN/K+1) ≤ t) : Reserve {2} t := by
  intro S hs
  let Y := max K (S.sup id)
  have hy : K ≤ Y := le_max_left _ _
  have hb : ∀ p ∈ S, p ≤ Y := fun p h =>
    (le_sup (f:=id) h).trans (le_max_right _ _)
  rw [← sum_filter_add_sum_filter_not S (fun p => p ≤ K),add_mul]
  have hcast : (↑(∑ p ∈ Ico 0 (K+1), qterm p):ℝ) + ↑(unitN/K+1:ℕ) ≤ t := by
    exact_mod_cast hu
  refine le_trans (add_le_add ?_ ?_) hcast
  · rw [sum_mul,Nat.cast_sum]
    refine le_trans (sum_le_sum (g:=fun p => (qterm p:ℝ)) ?_)
      (sum_le_sum_of_subset_of_nonneg (fun p hp => mem_Ico.mpr
        ⟨Nat.zero_le _,Nat.lt_succ_iff.mpr (mem_filter.mp hp).2⟩) (by intros; positivity))
    intro p hp
    obtain ⟨h1,h2,_⟩ := hs p (mem_filter.mp hp).1
    have hpos : 0 < (p:ℝ) := by exact_mod_cast h1.pos
    unfold qterm valQ
    simp only [keep_prime h1 h2,ite_true]
    have hh : (unitN:ℝ) ≤ ↑(unitN/(p*p)+1:ℕ) * ((p:ℝ)*p) := by
      exact_mod_cast (Nat.lt_mul_div_succ unitN (Nat.mul_pos h1.pos h1.pos)).le.trans_eq
        (mul_comm _ _)
    rw [one_div,inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).mpr hh
  · have hsub : (S.filter fun p => ¬ p ≤ K) ⊆ Ioc K Y := fun p hp =>
      mem_Ioc.mpr ⟨lt_of_not_ge (mem_filter.mp hp).2,hb p (mem_filter.mp hp).1⟩
    have hh := (sum_le_sum_of_subset_of_nonneg (f:=valQ) hsub
      (by intros; unfold valQ; positivity)).trans ((reciprocal_tail hk hy).trans
        (sub_le_self _ (by positivity)))
    refine (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ unitN)).trans ?_
    rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity : (0:ℝ) < K)]
    exact_mod_cast (Nat.lt_mul_div_succ unitN hk).le.trans_eq (mul_comm _ _)

end OrdinaryQ
