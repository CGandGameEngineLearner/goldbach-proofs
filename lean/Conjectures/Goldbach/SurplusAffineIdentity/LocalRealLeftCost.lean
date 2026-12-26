import Conjectures.Goldbach.SurplusAffineIdentity.LocalRealLeftWeight
import Conjectures.Goldbach.SurplusAffineIdentity.LocalRealLeftBad
import Conjectures.Goldbach.SurplusAffineMarkCost

/-! Charging the contribution of all singly marked terms to the uniform hinge estimate. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace SAXILL

variable {N : ℕ} {K D c V : ℝ}

set_option maxHeartbeats 2500000 in
lemma M_pos (hn : 4 ≤ N) : 0 < M N := by
  have hσ := zero_lt_one.trans_le (sigma_ge_one N)
  have hl := hl0 hn
  unfold M
  positivity

def Charges (N : ℕ) (c V K : ℝ) : Prop :=
  ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ (N:ℝ)^c →
    (g.totient:ℝ) * br N (P+B N c) (envelope N V g) ≤ K

set_option maxHeartbeats 2500000 in
private lemma charged (hn : 4 ≤ N) (_hc : 0 ≤ c) (hs : Charges N c V K)
    {g : ℕ} (hg : 1 ≤ g) (hg' : (g:ℝ) ≤ (N:ℝ)^c) :
    (∑ x ∈ X N, (P+B N c) x * envelope N V g (N-x)) ≤ (K*M N)/g.totient := by
  have h := hs g hg hg'
  rw [br,← mul_div_assoc,div_le_iff₀ (M_pos hn)] at h
  exact (le_div_iff₀ (show 0 < (g.totient:ℝ) by exact_mod_cast Nat.totient_pos.mpr hg)).mpr
    ((mul_comm _ _).le.trans h)

set_option maxHeartbeats 2500000 in
lemma total_cost (hn : 4 ≤ N) (hc : 0 ≤ c) (hc' : c ≤ 1/2) (hk : 0 < K)
    (hs : Charges N c V K)
    (hd : (∑ r ∈ R N c, h N r / r.totient) ≤ D) :
    (∑ x ∈ X N, (P+B N c) x * major N c V (N-x)) ≤ K*(1+D)*M N := by
  have hu := charged hn hc hs (g := 1) le_rfl
    (by rw [Nat.cast_one]; exact Real.one_le_rpow (hn1 hn).le hc)
  rw [Nat.totient_one,Nat.cast_one,div_one] at hu
  have hsum :
      (∑ r ∈ R N c, ∑ x ∈ X N, (P+B N c) x * (h N r * envelope N V r (N-x))) ≤
      K*M N*D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (mul_nonneg hk.le (M_pos hn).le))
    rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    have hh := charged hn hc hs (mem_Icc.mp (mem_filter.mp hr).1).1 (mem_filter.mp hr).2.2.2
    simp_rw [mul_left_comm ((P+B N c) _) (h N r)]
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left hh (h_range hn hc' hr).1).trans_eq (by ring)
  simp only [major,mul_add,sum_add_distrib]
  simp_rw [mul_sum]
  rw [sum_comm (s := X N) (t := R N c)]
  exact (add_le_add hu hsum).trans_eq (by ring)

set_option maxHeartbeats 2500000 in
lemma obtain_cost (hs : HingeSize) {δ ε : ℝ} (hd : 0 < δ) (hd' : δ < 1/20)
    (he : 0 < ε) (he' : ε < 1/1000) :
    ∃ W : ℝ, 0 < W ∧ ∀ᶠ N : ℕ in atTop, Even N →
      (∑ x ∈ X N, (P+B N (1/2-δ)) x * major N (1/2-δ) (Z N ε) (N-x)) ≤ W*M N := by
  obtain ⟨K,hk,hk'⟩ := hs δ hd hd'
  obtain ⟨N₀,h₀⟩ := hk' ε he he'
  obtain ⟨D,hD,N₁,h₁⟩ := Conjectures.Goldbach.SurplusAffineMarkCost δ hd hd'
  refine ⟨K*(1+D),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop N₁,
    eventually_ge_atTop (4:ℕ)] with N hn₀ hn₁ hn
  intro hEven
  exact total_cost hn (by linarith) (by linarith) hk (h₀ N hn₀ hEven) (h₁ N hn₁ hEven)

end SAXILL
