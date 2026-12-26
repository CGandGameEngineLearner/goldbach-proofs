import Conjectures.Goldbach.SurplusAffineHingeSize.SieveKernel

open Finset Filter
noncomputable section
namespace SASH

def box (N g m : ℕ) := (Icc 1 (N/(g*m))).filter (fun q => q.Prime ∧ g*m*q < N ∧
    (∀ r ∈ (N-g*m*q).primeFactors, N < r^3 ∧ r.Prime) ∧
    Real.log N / 4 ≤ (1 + (m.primeFactorsList.length:ℝ)) * Real.log q)

namespace Kernel

set_option maxHeartbeats 2500000 in
private theorem uniform :
    ∃ D : ℝ, 0 < D ∧ ∀ U N v : ℕ, 2 ≤ U → U ≤ N → 0 < v → Even N →
    ((candidates U N v).card:ℝ) ≤ D * singular N * v / v.totient * U / (Real.log U)^2 := by
  obtain ⟨C,hc,U₀,h⟩ := sieve_kernel
  let D := C + (U₀:ℝ)^2
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D,hd,fun U N v hu hn hv he => ?_⟩
  have hs := singular_ge N
  have hs0 := zero_lt_one.trans_le hs
  have hu' : (1:ℝ) < U := by exact_mod_cast (show 1 < U from hu)
  have hlog := Real.log_pos hu'
  have hv' : (0:ℝ) < v.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hv)
  by_cases hU : U₀ ≤ U
  · apply (h U N v hU hn hv he).trans
    have hd' : C ≤ D := le_add_of_nonneg_right (sq_nonneg _)
    gcongr
  have hU' : (U:ℝ) ≤ U₀ := by exact_mod_cast (le_of_not_ge hU)
  have hcard : ((candidates U N v).card:ℝ) ≤ U := by
    have hh := card_le_card (show candidates U N v ⊆ Icc 1 U from filter_subset _ _)
    rw [Nat.card_Icc] at hh
    exact_mod_cast (show (candidates U N v).card ≤ U by omega)
  have hbound : (Real.log U)^2 ≤ D * singular N * v / v.totient := by
    have hlog' : Real.log U ≤ U₀ := by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hu')]
    calc
      _ ≤ (U₀:ℝ)^2 := pow_le_pow_left₀ hlog.le hlog' _
      _ ≤ D := le_add_of_nonneg_left hc.le
      _ ≤ D * singular N := le_mul_of_one_le_right hd.le hs
      _ ≤ _ := by
        rw [le_div_iff₀ hv']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le v) (by positivity)
  exact hcard.trans ((le_div_iff₀ (by positivity)).mpr
    ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg U))))

set_option maxHeartbeats 2500000 in
private lemma cost (k : ℕ) :
    (4 * (1 + (k:ℝ)))^2 ≤ 1000000 * (1.01:ℝ)^k := by
  have h₁ : 4 * (1 + (k:ℝ)) ≤ 1000 * (1 + 0.004:ℝ)^k := by
    linarith only [one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 0.004) k]
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  rw [mul_pow (1000:ℝ),← pow_mul,pow_mul' (1+0.004:ℝ)] at h₂
  rw [show (1000:ℝ)^2 = 1000000 by norm_num] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (1+0.004:ℝ)^2 ≤ 1.01) k) (by norm_num))

set_option maxHeartbeats 2500000 in
private lemma log_cost {N U k q : ℕ} (hU : 2 ≤ U) (hq : q.Prime) (hqU : q ≤ U)
    (h : Real.log N / 4 ≤ (1+(k:ℝ))*Real.log q) :
    (Real.log N)^2 ≤ (1000000 * (1.01:ℝ)^k) * (Real.log U)^2 := by
  have hu : (1:ℝ) < U := by exact_mod_cast (show 1 < U from hU)
  have hqu := Real.log_le_log (by exact_mod_cast hq.pos : (0:ℝ) < q)
    (by exact_mod_cast hqU : (q:ℝ) ≤ U)
  have hl : Real.log N ≤ (4 * (1 + (k:ℝ))) * Real.log U := by
    linarith [mul_le_mul_of_nonneg_left hqu (show 0 ≤ 1 + (k:ℝ) by positivity)]
  have hs := pow_le_pow_left₀ (Real.log_natCast_nonneg N) hl 2
  rw [mul_pow] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (cost k) (sq_nonneg _))

set_option maxHeartbeats 2500000 in
private lemma rescale {N g m U : ℕ} {D : ℝ} (hD : 0 < D)
    (hN : 2 ≤ N) (hg : 0 < g) (hm : 0 < m) (hU : 2 ≤ U) (hu : g*m*U ≤ N)
    (hl : (Real.log N)^2 ≤ (1000000 * (1.01:ℝ)^m.primeFactorsList.length) * (Real.log U)^2) :
    D * singular N * ((g*m:ℕ):ℝ) / (g*m).totient * U / (Real.log U)^2 ≤
      (1000000*D) * singular N * (N:ℝ) / (Real.log N)^2 / (g.totient : ℝ) *
        ((1.01:ℝ)^m.primeFactorsList.length / (m.totient:ℝ)) := by
  have hs := zero_lt_one.trans_le (singular_ge N)
  have ht := Real.log_pos (by exact_mod_cast (show 1 < U from hU) : (1:ℝ) < U)
  have hr := Real.log_pos (by exact_mod_cast (show 1 < N from hN) : (1:ℝ) < N)
  have hgm : (0:ℝ) < g.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hg)
  have hmm : (0:ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hφ : (g.totient:ℝ) * m.totient ≤ (g*m).totient := by
    exact_mod_cast Nat.totient_super_multiplicative g m
  have hu' : ((g*m:ℕ):ℝ) * U ≤ N := by exact_mod_cast hu
  have hl' : 1 / (Real.log U)^2 ≤ 1000000 * (1.01:ℝ)^m.primeFactorsList.length / (Real.log N)^2 :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rw [one_mul]; exact hl)
  calc
    _ = D * singular N * (((g*m:ℕ):ℝ) * U) / (g*m).totient * (1 / (Real.log U)^2) := by ring
    _ ≤ D * singular N * (N:ℝ) / ((g.totient:ℝ) * m.totient) *
        (1000000 * (1.01:ℝ)^m.primeFactorsList.length / (Real.log N)^2) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
theorem all_boxes : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ g m : ℕ, 1 ≤ g → 1 ≤ m →
      ((box N g m).card:ℝ) ≤ C * singular N * (N:ℝ) / (Real.log N)^2 / (g.totient : ℝ) *
        ((1.01:ℝ)^m.primeFactorsList.length / (m.totient:ℝ)) := by
  obtain ⟨D,hD,h⟩ := uniform
  refine ⟨1000000 * D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with N hN
  intro he g m hg hm
  let U := N / (g*m)
  by_cases hx : (box N g m).Nonempty
  · obtain ⟨q,hq⟩ := hx
    obtain ⟨hi,hpq,_,_,hl⟩ := mem_filter.mp hq
    have hqu : q ≤ U := (mem_Icc.mp hi).2
    have hu := hpq.two_le.trans hqu
    have hs : box N g m ⊆ candidates U N (g*m) := by
      intro p hp
      obtain ⟨hi,hp,hlt,hr,_⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hi,hp,hlt,hr⟩
    have hh := h U N (g*m) hu (Nat.div_le_self _ _) (Nat.mul_pos hg hm) he
    exact ((Nat.cast_le.mpr (card_le_card hs)).trans hh).trans
      (rescale hD hN hg hm hu (Nat.mul_div_le _ _) (log_cost hu hpq hqu hl))
  · rw [not_nonempty_iff_eq_empty.mp hx,card_empty,Nat.cast_zero]
    have hs := zero_lt_one.trans_le (singular_ge N)
    positivity

end Kernel

set_option maxHeartbeats 2500000 in
theorem kernel_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ g m : ℕ, 1 ≤ g → 1 ≤ m →
      ((box N g m).card:ℝ) ≤ C * singular N * (N:ℝ) / (Real.log N)^2 / (g.totient : ℝ) *
        ((1.01:ℝ)^m.primeFactorsList.length / (m.totient:ℝ)) :=
  Kernel.all_boxes

end SASH
