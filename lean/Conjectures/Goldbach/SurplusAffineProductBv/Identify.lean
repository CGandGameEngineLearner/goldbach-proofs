import Conjectures.Goldbach.SurplusAffineProductBv.Grid

noncomputable section
open Finset Filter ArithmeticFunction
open scoped Classical
namespace SAPB

private def Marked (N : ℕ) (c : ℝ) (n : ℕ) : Prop :=
  (∑ r ∈ n.primeFactors, n.factorization r) = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧
    (n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c).Nonempty

private lemma omega_eq (n : ℕ) : cardFactors n = ∑ r ∈ n.primeFactors, n.factorization r :=
  cardFactors_eq_sum_factorization

private lemma pair_data {N p q : ℕ} {c : ℝ} (hN : 2 ≤ N) (hL : 2 ≤ L N)
    (hc : c < 1/2) (hz : (p,q) ∈ pairs N c) :
    p.Prime ∧ q.Prime ∧ (p:ℝ) ≤ Real.sqrt N ∧ Real.sqrt N < q ∧
    p*q ≤ N ∧ (p*q).Coprime N ∧ Marked N c (p*q) := by
  obtain ⟨j, _, hz⟩ := mem_biUnion.mp hz
  obtain ⟨ha,hq⟩ := mem_product.mp hz
  obtain ⟨hp,rfl⟩ := mem_filter.mp ha
  obtain ⟨⟨hp1,_⟩,⟨hpp,hp3,hpc⟩,hpn⟩ := memR hp
  have hN1 : 1 ≤ N := by omega
  have hu := (bin_bounds hL hp1).1
  have hu0 : 0 < U N (bin N p) := (show (0:ℝ) < p by exact_mod_cast hpp.pos).trans_le hu
  obtain ⟨hqs,hqu,hqp,hqn⟩ := (q_iff hN1
    (show 0 ≤ (N:ℝ)/U N (bin N p) by positivity)).mp hq
  have hps : (p:ℝ) ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact hpc.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hc.le)
  have hpqN : (p:ℝ) * q ≤ N := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ q)).trans
      ((le_div_iff₀ hu0).mp hqu)
  have hcop := (hpp.coprime_iff_not_dvd.mpr hpn).mul_left (hqp.coprime_iff_not_dvd.mpr hqn)
  refine ⟨hpp,hqp,hps,hqs,by exact_mod_cast hpqN,hcop,?_,?_,?_⟩
  · rw [← omega_eq, cardFactors_mul hpp.ne_zero hqp.ne_zero,
      cardFactors_apply_prime hpp,cardFactors_apply_prime hqp]
  · intro r hr
    obtain ⟨hrp,hd,_⟩ := Nat.mem_primeFactors.mp hr
    rcases hrp.dvd_mul.mp hd with h|h
    · rwa [(Nat.prime_dvd_prime_iff_eq hrp hpp).mp h]
    · rw [(Nat.prime_dvd_prime_iff_eq hrp hqp).mp h]
      have hq2 : (N:ℝ) < (q:ℝ)^2 := (Real.sqrt_lt (by positivity) (by positivity)).mp hqs
      exact (show N < q^2 by exact_mod_cast hq2).trans_le
        (Nat.pow_le_pow_right hqp.pos (by decide))
  · exact ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hpp,dvd_mul_right _ _,Nat.mul_ne_zero hpp.ne_zero hqp.ne_zero⟩,hp3,hpc⟩⟩

private lemma pair_injective {N : ℕ} {c : ℝ} (hN : 2 ≤ N) (hL : 2 ≤ L N)
    (hc : c < 1/2) : Set.InjOn (fun z : ℕ × ℕ => z.1*z.2) ↑(pairs N c) := by
  rintro ⟨p,q⟩ hpq ⟨p',q'⟩ hpq' he
  change p*q = p'*q' at he
  obtain ⟨hpp,_,hps,_⟩ := pair_data hN hL hc hpq
  obtain ⟨hpp',hqp',_,hqs',_⟩ := pair_data hN hL hc hpq'
  have hpd : p ∣ p'*q' := he ▸ dvd_mul_right p q
  have hpp' : p = p' := by
    rcases hpp.dvd_mul.mp hpd with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hpp hpp').mp h
    have he' := (Nat.prime_dvd_prime_iff_eq hpp hqp').mp h
    subst q'
    linarith
  subst p'
  rw [Nat.eq_of_mul_eq_mul_left hpp.pos he]

private lemma lo_large {c : ℝ} (hc : c < 1/2) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ 2 ≤ L N ∧ (N:ℝ)^c * Real.sqrt N < lo N := by
  have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := (isLittleO_log_rpow_rpow_atTop (300:ℝ) (by linarith : 0 < 1/2-c)).bound
    (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [eventually_ge_atTop 2,hL.eventually (eventually_ge_atTop 2),
    tendsto_natCast_atTop_atTop.eventually hs] with N hN hLN hsN
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL0 : 0 < L N := by change 0 < Real.log N; linarith
  have hpow : L N ^ (300:ℝ) < (N:ℝ)^(1/2-c) := by
    have hpos : 0 < (N:ℝ)^(1/2-c) := by positivity
    change ‖L N ^ (300:ℝ)‖ ≤ 1/2 * ‖(N:ℝ)^(1/2-c)‖ at hsN
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hpos.le] at hsN
    linarith
  refine ⟨hN,hLN,?_⟩
  rw [lo,lt_div_iff₀ (pow_pos hL0 _),Real.sqrt_eq_rpow,← Real.rpow_add hN0,
    ← Real.rpow_natCast (L N),show ((300:ℕ):ℝ) = 300 by norm_num]
  refine (mul_lt_mul_of_pos_left hpow (by positivity : 0 < (N:ℝ)^(c+1/2))).trans_eq ?_
  rw [← Real.rpow_add hN0,show c+1/2+(1/2-c) = 1 by ring,Real.rpow_one]

set_option maxRecDepth 4096 in
private lemma marked_mem {N x : ℕ} {c : ℝ} (hN : 2 ≤ N) (hL : 2 ≤ L N)
    (hlo : (N:ℝ)^c * Real.sqrt N < lo N) (hx : x ∈ X N)
    (hcut : (x:ℝ) ≤ (N:ℝ) - 3*N/L N ^ 8) (hm : Marked N c x) : x ∈ vals N c := by
  obtain ⟨hΩ,_,p,hp⟩ := hm
  obtain ⟨hpf,hp3,hpc⟩ := mem_filter.mp hp
  obtain ⟨hpp,⟨q,rfl⟩,hne⟩ := Nat.mem_primeFactors.mp hpf
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hne
  rw [← omega_eq,cardFactors_mul hpp.ne_zero hq0,cardFactors_apply_prime hpp] at hΩ
  have hqp := cardFactors_eq_one_iff_prime.mp (show cardFactors q = 1 by omega)
  obtain ⟨hi,hcop,hlo',_⟩ := mem_filter.mp hx
  have hpqN : p*q ≤ N := (mem_Icc.mp hi).2.trans (Nat.sub_le _ _)
  have hpN : p ≤ N := (Nat.le_mul_of_pos_right p hqp.pos).trans hpqN
  obtain ⟨hpcop,hqcop⟩ := Nat.coprime_mul_iff_left.mp hcop
  have hr : p ∈ R N c := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hpp.pos,hpN⟩,hpp,hp3,hpc⟩,hpp.coprime_iff_not_dvd.mp hpcop⟩
  refine mem_image.mpr ⟨(p,q), mem_biUnion.mpr
    ⟨bin N p,bin_mem (by linarith) hpp.pos hpN, mem_product.mpr
      ⟨mem_filter.mpr ⟨hr,rfl⟩, ?_⟩⟩,rfl⟩
  obtain ⟨hu,hu'⟩ := bin_bounds hL hpp.pos
  have hu0 := (show (0:ℝ) < p by exact_mod_cast hpp.pos).trans_le hu
  apply (q_iff (by omega : 1 ≤ N) (by positivity : 0 ≤ (N:ℝ)/U N (bin N p))).mpr
  refine ⟨?_,?_,hqp,hqp.coprime_iff_not_dvd.mp hqcop⟩
  · by_contra! h
    rw [Nat.cast_mul] at hlo'
    exact (not_le.mpr hlo) (hlo'.trans (mul_le_mul hpc h (by positivity) (by positivity)))
  · rw [le_div_iff₀ hu0]
    refine (mul_le_mul_of_nonneg_left hu' (by positivity : (0:ℝ) ≤ q)).trans ?_
    rw [Nat.cast_mul] at hcut
    have hpqN' : (p:ℝ)*q ≤ N := by exact_mod_cast hpqN
    have hdiv := div_le_div_of_nonneg_right
      (show 2*((p:ℝ)*q) ≤ 3*N by linarith) (by positivity : 0 ≤ L N^8)
    rw [show (q:ℝ) * (p * (1 + 2 / L N ^ 8)) =
        p*q + 2*((p:ℝ)*q)/L N^8 by ring]
    linarith

set_option maxRecDepth 4096 in
theorem identify {c : ℝ} (hc : c < 1/2) : ∀ᶠ N : ℕ in atTop,
    (Set.InjOn (fun z : ℕ × ℕ => z.1*z.2) ↑(pairs N c)) ∧
    (∀ x ∈ vals N c, 1 ≤ x ∧ x ≤ N ∧ x.Coprime N) ∧
    (∀ x ∈ X N, (x:ℝ) ≤ (N:ℝ) - 3*N/L N ^ 8 →
      B N c x = if x ∈ vals N c then 1 else 0) := by
  filter_upwards [lo_large hc] with N hs
  obtain ⟨hN,hL,hlo⟩ := hs
  refine ⟨pair_injective hN hL hc,?_,?_⟩
  · intro x hx
    obtain ⟨⟨p,q⟩,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hpp,hqp,_,_,hle,hcop,_⟩ := pair_data hN hL hc hz
    exact ⟨Nat.mul_pos hpp.pos hqp.pos,hle,hcop⟩
  · intro x hx hcut
    have he : Marked N c x ↔ x ∈ vals N c := by
      refine ⟨marked_mem hN hL hlo hx hcut,?_⟩
      intro hv
      obtain ⟨⟨p,q⟩,hz,rfl⟩ := mem_image.mp hv
      exact (pair_data hN hL hc hz).2.2.2.2.2.2
    unfold B
    unfold Marked at he
    simp only [he]

end SAPB
