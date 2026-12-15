import Conjectures.Goldbach.PoleLong.PrimeSelection

/-! One untwisted sum on primes congruent to 1 modulo 4 works for all
eight reduced residue classes modulo 30. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Finset Filter
open scoped Classical

def pool (Y : ℕ) :=
  ((Ioc (Y/3) (5*Y/12)).filter Nat.Prime).filter fun p => p%4=1

theorem pool_mem {Y p : ℕ} (h : p ∈ pool Y) : p.Prime ∧ p ≤ Y ∧ p%4=1 := by
  obtain ⟨h,hm⟩ := mem_filter.mp h
  obtain ⟨h,hp⟩ := mem_filter.mp h
  have ht := (mem_Ioc.mp h).2
  exact ⟨hp,by omega,hm⟩

theorem pool_proper (Y : ℕ) : proper (pool Y) := by
  refine ⟨fun _ hi => (pool_mem hi).1,?_⟩
  intro i hi j hj he
  obtain ⟨hp,_,hu⟩ := pool_mem hi
  obtain ⟨hq,_,hv⟩ := pool_mem hj
  change |value i| = |value j| at he
  exact prime_square_injective hp hq (prime_nonzero hp hu) (prime_nonzero hq hv)
    (by rw [← sq_abs,he,sq_abs])

theorem sample_subset {Y : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) :
    samples Y a ⊆ pool Y := by
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(sample_info ha hp).2.2.2.2⟩

theorem square_integer {p : ℕ} (hp : 0 < p) (q : ℕ) :
    4*(p:ℝ)^11*q^11*value p^2 = (coeffTau p:ℝ)^2*q^11 := by
  rw [← Radial.squareLabel_eq,Radial.squareLabel]
  push_cast
  field_simp

theorem loss_bound {Y i j : ℕ} (hY : 1 ≤ Real.log Y)
    (hi : i ∈ pool Y) (hj : j ∈ pool Y) : loss i j ≤ 52*Real.log Y := by
  unfold loss
  split
  · linarith
  · rename_i hn
    obtain ⟨hp,hp',_⟩ := pool_mem hi
    obtain ⟨hq,hq',_⟩ := pool_mem hj
    have hx := hp.pos
    have hy := hq.pos
    have hz : 0 < (Y:ℝ) := by exact_mod_cast hx.trans_le hp'
    have hd := (pool_proper Y).diff hi hj hn
    have he : 1 ≤ |(4*(i:ℝ)^11*j^11)*(value i^2-value j^2)| := by
      refine Scan.integer_lower (mul_ne_zero (by positivity) hd)
        ⟨coeffTau i ^ 2 * (j:ℤ)^11 - coeffTau j ^ 2 * (i:ℤ)^11,?_⟩
      rw [mul_sub,square_integer hx,mul_right_comm (4:ℝ),square_integer hy]
      push_cast
      rfl
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) he 2
    rw [one_pow,sq_abs,mul_pow] at hs
    have hu : 16/(value i^2-value j^2)^2 ≤ 256*(Y:ℝ)^44 := by
      rw [div_le_iff₀ (sq_pos_of_ne_zero hd)]
      have hb : (4*(i:ℝ)^11*j^11)^2 ≤ (4*(Y:ℝ)^11*Y^11)^2 := by gcongr
      have hc := hs.trans (mul_le_mul_of_nonneg_right hb
        (sq_nonneg (value i^2-value j^2)))
      linarith
    apply (Real.log_le_log (by positivity) hu).trans
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
      show (256:ℝ) = 2^8 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem pool_energy : ∀ᶠ Y : ℕ in atTop,
    Real.log Y * energy (pool Y) ≤ 832*(Y:ℝ)^2 := by
  filter_upwards [primes_upper,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with Y hπ hl
  change 1 ≤ Real.log Y at hl
  have hL := Real.log_natCast_nonneg Y
  have hc : ((pool Y).card:ℝ)*Real.log Y ≤ 4*Y := by
    apply le_trans _ hπ
    apply mul_le_mul_of_nonneg_right _ hL
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Nat.cast_le.mpr (card_le_card fun p hp =>
      Nat.mem_primesLE.mpr ⟨(pool_mem hp).2.1,(pool_mem hp).1⟩)
  have he : energy (pool Y) ≤ ((pool Y).card:ℝ)^2 * (52*Real.log Y) := by
    unfold energy charge
    refine (sum_le_sum fun i hi => sum_le_sum fun j hj => loss_bound hl hi hj).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
    ring
  have hh := pow_le_pow_left₀ (by positivity) hc 2
  linarith [mul_le_mul_of_nonneg_left he hL]

end HeckeShadow.Jacobi
