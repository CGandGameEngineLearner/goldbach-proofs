import Mathlib
import Conjectures.TriangleLogSaving.Mv08.Arithmetic
import Conjectures.Goldbach.FixedEvenReflectedPrimesOnFixedFactorSimplex.BVD
import Conjectures.TriangleLogSaving.Dy18.Majorant
import Conjectures.TriangleLogSaving.Dy18.Selberg
import Conjectures.TriangleLogSaving.Dy18.TripleShape
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift

/- SPDX-License-Identifier: Apache-2.0
   Moving Vaughan cutoffs in the three prime bands. Joint proof of MV08 and MV09.
   The two versions use disjoint namespaces for independent reuse.
-/

/-! ## route08.Density -/
section
/-! A direct lower bound for the prime window denominator, using only
the prime number theorem for Chebyshev's theta function in Mathlib. -/

noncomputable section
namespace MvPairEight.Mid
open Finset Filter
open scoped Classical

private lemma theta_interval : ∀ᶠ y : ℝ in atTop,
    y / 2 ≤ ∑ p ∈ (Ioc ⌊y⌋₊ ⌊2*y⌋₊).filter Nat.Prime, Real.log (p:ℝ) := by
  have h := Chebyshev.tendsto_theta_div_atTop
  have h2 : Tendsto (fun y : ℝ => 2*y) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    h.eventually_lt_const (by norm_num : (1:ℝ) < 9/8),
    h2.eventually (h.eventually_const_lt (by norm_num : (7/8:ℝ)<1))] with y hy hhi hlo
  change Chebyshev.theta y / y < 9/8 at hhi
  change 7/8 < Chebyshev.theta (2*y) / (2*y) at hlo
  have hle : ⌊y⌋₊ ≤ ⌊2*y⌋₊ := Nat.floor_mono (by linarith)
  have he : Chebyshev.theta y +
      (∑ p ∈ (Ioc ⌊y⌋₊ ⌊2*y⌋₊).filter Nat.Prime, Real.log (p:ℝ)) =
      Chebyshev.theta (2*y) := by
    simp only [Chebyshev.theta,sum_filter]
    exact sum_Ioc_consecutive _ (Nat.zero_le _) hle
  linarith only [he, (div_lt_iff₀ hy).mp hhi,
    (lt_div_iff₀ (show 0 < 2*y by positivity)).mp hlo, hy]

private lemma cast_pow {a : ℝ} {p k : ℕ} (h : a < (p:ℝ)) (ha : 0 ≤ a) (hk : k ≠ 0) :
    a ^ k < ((p^k:ℕ):ℝ) := by
  rw [Nat.cast_pow]
  exact pow_lt_pow_left₀ h ha hk

set_option maxRecDepth 4096 in
private lemma band_lower {b : ℕ} (hb : 0 < b) (hb' : b ≤ 50) :
    ∀ᶠ X : ℕ in atTop, 1/4 ≤ Real.log (X:ℝ) * h X b := by
  have hL : Tendsto (fun X : ℕ => (X:ℝ) ^ ((b:ℝ) / 100)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < (b:ℝ) / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4:ℕ),hL.eventually theta_interval] with X h4 hθ
  let y := (X:ℝ)^((b:ℝ)/100)
  have hx : (4:ℝ) ≤ X := by exact_mod_cast h4
  have hx1 : (1:ℝ) ≤ X := by linarith
  have hx0 : 0 < (X:ℝ) := by linarith
  have hl := Real.log_nonneg hx1
  have hy : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hy100 : y^100 = (X:ℝ)^b := by
    dsimp [y]
    rw [← Real.rpow_mul_natCast hx0.le,
      show (b:ℝ) / 100 * ((100:ℕ):ℝ) = (b:ℝ) by push_cast; ring, Real.rpow_natCast]
  have hyX : 2*y ≤ (X:ℝ) := by
    have hb50 : (b:ℝ) ≤ 50 := by exact_mod_cast hb'
    have hys : y ≤ Real.sqrt X := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hs : Real.sqrt X ^ 2 = (X:ℝ) := Real.sq_sqrt hx0.le
    have hs2 : (2:ℝ) ≤ Real.sqrt X := by
      rw [Real.le_sqrt (by norm_num) hx0.le]; norm_num; exact h4
    nlinarith only [hs2,hys,hs]
  let S := (Ioc ⌊y⌋₊ ⌊2*y⌋₊).filter Nat.Prime
  have hmem {p : ℕ} (hp : p ∈ S) : p ∈ P X b ∧ (p:ℝ) ≤ 2*y := by
    obtain ⟨hp',hp0⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hp'
    have hpy : y < (p:ℝ) := (Nat.floor_lt hy.le).mp h1
    have hpy' := (Nat.le_floor_iff (by positivity : 0 ≤ 2*y)).mp h2
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp0.two_le,Nat.cast_le.mp (hpy'.trans hyX)⟩,
      hp0, ?_, ?_⟩,hpy'⟩
    · have hu := cast_pow (a:=y) (p:=p) (k:=100) hpy hy.le (by decide)
      rw [hy100] at hu
      exact_mod_cast hu
    · have hu := pow_le_pow_left₀ (Nat.cast_nonneg p) hpy' 100
      rw [mul_pow,hy100] at hu
      exact_mod_cast hu
  have hp (p : ℕ) (hp : p ∈ P X b) : (1:ℝ) < p := by
    exact_mod_cast (mem_filter.mp hp).2.1.one_lt
  have hmain : y/2 ≤ 2*y * (Real.log (X:ℝ) * h X b) := by
    unfold h
    rw [mul_sum,mul_sum]
    refine le_trans hθ ?_
    refine le_trans (b := ∑ p ∈ S, 2*y * (Real.log (X:ℝ) * a p)) ?_ ?_
    · refine sum_le_sum fun p hpS => ?_
      obtain ⟨hpP,hpY⟩ := hmem hpS
      have hp1 := hp p hpP
      have hlog := Real.log_le_log (by linarith only [hp1] : 0 < (p:ℝ)) (hpY.trans hyX)
      unfold a
      rw [mul_one_div,← mul_div_assoc,le_div_iff₀ (by linarith only [hp1])]
      exact (mul_le_mul hlog (by linarith only [hpY] : (p:ℝ)-1 ≤ 2*y) (by linarith only [hp1]) hl).trans_eq
        (mul_comm _ _)
    · refine sum_le_sum_of_subset_of_nonneg (fun p h => (hmem h).1) ?_
      intro p hpP _
      exact mul_nonneg (by positivity) (mul_nonneg hl (one_div_nonneg.mpr (sub_nonneg.mpr (hp p hpP).le)))
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2*y)).mp (by linarith only [hmain])

theorem H_lower : ∀ᶠ X : ℕ in atTop,
    0 < MvPairEight.H X ∧ (1:ℝ)/64 ≤ Real.log (X:ℝ)^3 * MvPairEight.H X := by
  filter_upwards [eventually_gt_atTop (1:ℕ), band_lower (b:=17) (by decide) (by decide),
    band_lower (b:=20) (by decide) (by decide), band_lower (b:=23) (by decide) (by decide)]
      with X hX h1 h2 h3
  have hl : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hH : (1:ℝ)/64 ≤ Real.log (X:ℝ)^3 * MvPairEight.H X := by
    have hp : (0:ℝ) ≤ 1/4 := by norm_num
    calc
      _ = (1:ℝ)/4 * (1/4) * (1/4) := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 hp (hp.trans h1)) h3 hp
        (mul_nonneg (hp.trans h1) (hp.trans h2))
      _ = _ := by unfold MvPairEight.H; ring
  exact ⟨pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hH) (by positivity),hH⟩

end MvPairEight.Mid
end
end

/-! ## High -/
section
/-! Large conductor estimate for the moving divisibility sum.
The triangular large sieve, harmonic estimates and logarithm budgets are
those of OAI.LargePrimeGaps, as ported in the two BVC and BVD modules of
Goldbach.FixedEvenReflectedPrimesOnFixedFactorSimplex, Apache 2.0. -/

noncomputable section
namespace MvPairEight.Mid
open Finset Filter OAI.LargePrimeGaps
open scoped Classical

variable {M N X Q T R k : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ)

/-- Primitive part at conductor q, before division by the totient. -/
def prim (q : ℕ) : ℝ :=
  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
    ‖triangularCharacterSum a b t χ‖

lemma prim_nonneg (q : ℕ) : 0 ≤ prim a b t q := by
  exact sum_nonneg (fun _ _ => norm_nonneg _)

/-- A high conductor interval is dominated by the triangular primitive mean. -/
private lemma interval (Q R k : ℕ) (hk : N ≤ 2 ^ k) :
    (R : ℝ) * (∑ d ∈ Ioc R Q, prim a b t d / (d.totient : ℝ)) ≤
      ((k : ℝ) + 1) * sieveBilinearConstant Q M N * sequenceSize a * sequenceSize b := by
  have hset : Ioc R Q = (Icc 1 Q).filter (fun i => R < i) := by
    ext i
    simp only [mem_Ioc, mem_filter, mem_Icc]
    omega
  rw [hset, sum_filter, sum_Icc_one_eq_sum_fin, mul_sum]
  refine le_trans ?_ (triangular_primitive_mean_le Q M N k hk a b t)
  refine sum_le_sum ?_
  intro q _
  change _ ≤ ((q.val+1:ℕ) : ℝ) / ((q.val+1).totient : ℝ) * prim a b t (q.val+1)
  have hp := prim_nonneg a b t (q.val+1)
  split_ifs with h
  · rw [div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le) hp) (Nat.cast_nonneg _)
  · rw [mul_zero]
    positivity

/-- The dimensions include room for the three factors of two in the prime pools. -/
structure Size (M N X : ℕ) : Prop where
  mn : M * N ≤ 64 * X
  hm : (M : ℝ) ≤ (X : ℝ) ^ (3/4 : ℝ)
  hn : (N : ℝ) ≤ (X : ℝ) ^ (3/4 : ℝ)

private lemma size_param (hX : 1 ≤ X) (hM : (M : ℝ) ≤ (X : ℝ) ^ (3/4 : ℝ))
    (hT : (T : ℝ) ≤ (X : ℝ) ^ (1/16 : ℝ)) :
    (M : ℝ) * ((T+1:ℕ) : ℝ) ≤ 4 * (16 * (X : ℝ)) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx' : 0 < (X : ℝ) := zero_lt_one.trans_le hx
  have h1 := Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/16)
  calc
    _ ≤ (X : ℝ) ^ (3/4 : ℝ) * (2 * (X : ℝ) ^ (1/16 : ℝ)) := by
      refine mul_le_mul hM ?_ (Nat.cast_nonneg _) (by positivity)
      push_cast
      linarith
    _ = 2 * (X : ℝ) ^ (3/4 + 1/16 : ℝ) := by rw [Real.rpow_add hx']; ring
    _ ≤ 2 * (X : ℝ) ^ (1 : ℝ) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by norm_num)
    _ ≤ _ := by rw [Real.rpow_one]; linarith

private lemma sieve_bound (hX : 1 ≤ X) (hs : Size M N X)
    (hT : (T : ℝ) ≤ (X : ℝ) ^ (1/16 : ℝ)) (D : ℕ) :
    sieveBilinearConstant D M N * Real.sqrt M * Real.sqrt N ≤
      16 * vaughanBilinearBound D X T := by
  let Z := (D : ℝ) ^ 2 * (harmonic (D^2) : ℝ)
  have hZ : 0 ≤ Z := mul_nonneg (sq_nonneg _) (harmonic_real_nonneg _)
  have hm : (M : ℝ) * N ≤ 4 * (16 * (X : ℝ)) := by
    rw [← mul_assoc, show (4 : ℝ) * 16 = 64 by norm_num]
    exact_mod_cast hs.mn
  have he : Real.sqrt (16 * (X : ℝ)) = 4 * Real.sqrt X := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by norm_num]
  refine le_trans (sqrt_bilinear_hyperbolic_bound (Nat.cast_nonneg M) (Nat.cast_nonneg N)
    (by positivity) (by positivity) hZ hm (size_param hX hs.hm hT) (size_param hX hs.hn hT)) ?_
  rw [he]
  change 4 * (16 * (X:ℝ)) + Real.sqrt Z * (8 * (16 * (X:ℝ)) / Real.sqrt (T+1:ℕ)) +
    Z * (2 * (4 * Real.sqrt X)) ≤ 16 * (4 * (X : ℝ) + Real.sqrt Z * (8 * (X : ℝ) / Real.sqrt (T+1:ℕ)) +
      Z * (2 * Real.sqrt X))
  simp only [div_eq_mul_inv]
  linarith only [mul_nonneg hZ (Real.sqrt_nonneg X)]

private lemma dyadic_bound {D : ℕ} (hD : 1 ≤ D) (hQ : 2*D ≤ Q)
    (hX : 1 ≤ X) (hs : Size M N X)
    (hT : (T : ℝ) ≤ (X : ℝ) ^ (1/16 : ℝ))
    (hk : N ≤ 2 ^ k) (hk1 : 1 ≤ k)
    (ha : ∀ i, ‖a i‖ ≤ Real.log (X+1:ℕ) / 16) (hb : ∀ i, ‖b i‖ ≤ 1) :
    (∑ d ∈ Ioc D (2*D), prim a b t d / (d.totient : ℝ)) ≤
      highConductorBlockBound Q X T D k := by
  have hL := log_nat_nonneg (X+1)
  have hD' : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D from hD)
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk1
  have hh := sieve_bound hX hs hT (2 * D)
  have hz := vaughanBilinearBound_doubling Q X T D hD hQ
  have hbb := (vaughanBilinearBound_nonneg (2*D) X T)
  have h1 : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) * Real.log (X+1:ℕ) := by positivity
  have hz' := mul_le_mul_of_nonneg_left hz h1
  have h2 := mul_nonneg (by positivity : 0 ≤ 2 * (Q : ℝ)) (vaughanShortBound_nonneg Q X T)
  apply (mul_le_mul_iff_right₀ hD').mp
  calc
    _ ≤ _ := interval a b t (2*D) D k hk
    _ ≤ ((k : ℝ) + 1) * sieveBilinearConstant (2*D) M N *
        (Real.sqrt M * (Real.log (X+1:ℕ) / 16)) * (Real.sqrt N * 1) := by
      have hS := sieveBilinearConstant_nonneg (2*D) M N
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (sequenceSize_le_of_norm_le a (by positivity) ha) (by positivity))
        (sequenceSize_le_of_norm_le b zero_le_one hb) (sequenceSize_nonneg _) (by positivity)
    _ = ((k : ℝ) + 1) * Real.log (X+1:ℕ) / 16 *
        (sieveBilinearConstant (2*D) M N * Real.sqrt M * Real.sqrt N) := by ring
    _ ≤ ((k : ℝ) + 1) * Real.log (X+1:ℕ) / 16 *
        (16 * vaughanBilinearBound (2*D) X T) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = ((k : ℝ) + 1) * Real.log (X+1:ℕ) * vaughanBilinearBound (2*D) X T := by ring
    _ ≤ (k : ℝ) * ((k : ℝ) + 1) * Real.log (X+1:ℕ) * vaughanBilinearBound (2*D) X T := by
      rw [mul_assoc (k : ℝ), mul_assoc (k : ℝ)]
      exact le_mul_of_one_le_left (by positivity) hk'
    _ ≤ _ := hz'
    _ ≤ _ := by
      unfold highConductorBlockBound
      linarith only [mul_nonneg hD'.le h2]

lemma prim_high {r n : ℕ} (hX : 1 ≤ X) (hs : Size M N X)
    (hT : (T : ℝ) ≤ (X : ℝ) ^ (1/16 : ℝ))
    (hk : N ≤ 2 ^ k) (hk1 : 1 ≤ k)
    (ha : ∀ i, ‖a i‖ ≤ Real.log (X+1:ℕ) / 16) (hb : ∀ i, ‖b i‖ ≤ 1) :
    (∑ d ∈ Ioc (2^r) (2^(r+n)), prim a b t d / (d.totient : ℝ)) ≤
      (n : ℝ) * highConductorBlockBound (2^(r+n)) X T (2^r) k := by
  rw [sum_Ioc_dyadic]
  calc
    _ ≤ ∑ _ ∈ range n, highConductorBlockBound (2^(r+n)) X T (2^r) k := by
      refine sum_le_sum ?_
      intro j hj
      have hjn := mem_range.mp hj
      have hD : 1 ≤ (2 : ℕ)^(r+j) := one_le_pow₀ (by decide)
      have hpow : (2 : ℕ)^(r+j+1) = 2*2^(r+j) := by rw [pow_succ]; omega
      have htop : (2 : ℕ)*2^(r+j) ≤ 2^(r+n) := by
        rw [← hpow]
        exact pow_le_pow_right₀ (by decide) (by omega)
      rw [hpow]
      exact (dyadic_bound a b t hD htop hX hs hT hk hk1 ha hb).trans
        (highConductorBlockBound_antitone_radius _ _ _ _ (one_le_pow₀ (by decide))
          (pow_le_pow_right₀ (by decide) (by omega)))
    _ = _ := by simp

end MvPairEight.Mid
end
end

/-! ## Lift -/
section
/-! Grouping all characters by conductor and complementary modulus.
The conductor injection and reciprocal-totient rearrangement adapt
OAI.LargePrimeGaps.induced_primitive_sum_le and
OAI.LargePrimeGaps.reciprocal_totient_divisor_sum_le (BVC, Apache 2.0).
Unlike the prime-weight case, the exact coprimality mask is retained. -/

noncomputable section
namespace MvPairEight.Mid
open Finset Filter OAI.LargePrimeGaps
open scoped Classical

variable {M N X Q T R k : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ)

def crop (u : ℕ) (c : Fin M → ℂ) := sequenceMask (fun m => m.val.Coprime u) c

lemma norm_crop (u : ℕ) (m : Fin M) : ‖crop u a m‖ ≤ ‖a m‖ := by
  unfold crop sequenceMask
  split <;> simp

private lemma crop_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (m : Fin M) :
    a m * χ (m.val : ZMod q) =
      crop (q / χ.conductor) a m * χ.primitiveCharacter (m.val : ZMod χ.conductor) := by
  have hprod := Nat.mul_div_cancel' χ.conductor_dvd_level
  unfold crop sequenceMask
  by_cases hc : m.val.Coprime q
  · have hu := hc.coprime_dvd_right (Nat.div_dvd_of_dvd χ.conductor_dvd_level)
    have hp : χ.primitiveCharacter (m.val : ZMod χ.conductor) = χ (m.val : ZMod q) := by
      simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hc.isCoprime
    rw [ite_eq_left hu, hp]
  · have hzero := χ.map_nonunit (fun h => hc ((ZMod.isUnit_iff_coprime m.val q).mp h))
    rw [hzero, mul_zero]
    split_ifs with hu
    · have hno : ¬ m.val.Coprime χ.conductor := by
        intro hf
        exact hc (hprod ▸ hf.mul_right hu)
      rw [χ.primitiveCharacter.map_nonunit
        (fun h => hno ((ZMod.isUnit_iff_coprime m.val χ.conductor).mp h)), mul_zero]
    · rw [zero_mul]

theorem crop_lift {q : ℕ} (χ : DirichletCharacter ℂ q) :
    triangularCharacterSum a b t χ =
      triangularCharacterSum (crop (q/χ.conductor) a) (crop (q/χ.conductor) b) t χ.primitiveCharacter := by
  unfold triangularCharacterSum
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  split_ifs
  · calc
      _ = (a m * χ (m.val : ZMod q)) * (b n * χ (n.val : ZMod q)) := by ring
      _ = _ := by rw [crop_eq a χ m, crop_eq b χ n]; ring
  · rfl

/-- Contribution of the specified conductor set to the absolute character mean. -/
def mass (P : ℕ → Prop) (q : ℕ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ q,
    if P χ.conductor then ‖triangularCharacterSum a b t χ‖ else 0) / (q.totient : ℝ)

lemma mass_nonneg (P : ℕ → Prop) (q : ℕ) : 0 ≤ mass a b t P q :=
  div_nonneg (sum_nonneg fun _ _ => by split <;> positivity) (Nat.cast_nonneg _)

private lemma induced (P : ℕ → Prop) {q : ℕ} (hq : 0 < q) :
    mass a b t P q ≤
      (∑ d ∈ q.divisors, if P d then prim (crop (q/d) a) (crop (q/d) b) t d else 0) /
        (q.totient : ℝ) := by
  let i : DirichletCharacter ℂ q → Sigma (DirichletCharacter ℂ) :=
    fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
  let lift : Sigma (DirichletCharacter ℂ) → DirichletCharacter ℂ q :=
    fun p => if h : p.1 ∣ q then DirichletCharacter.changeLevel h p.2 else 1
  have hleft (χ : DirichletCharacter ℂ q) : lift (i χ) = χ := by
    dsimp [lift,i]
    rw [dite_eq_left χ.conductor_dvd_level, DirichletCharacter.changeLevel_primitiveCharacter]
  have hi : Function.Injective i := by
    intro χ ψ h
    simpa only [hleft] using congrArg lift h
  let S := q.divisors.sigma (fun d =>
    (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive)
  have hsub : univ.image i ⊆ S := by
    rintro p hp
    obtain ⟨χ, _, rfl⟩ := mem_image.mp hp
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hq.ne'⟩,
      mem_filter.mpr ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
  let f := fun p : Sigma (DirichletCharacter ℂ) =>
    if P p.1 then ‖triangularCharacterSum (crop (q / p.1) a) (crop (q / p.1) b) t p.2‖ else 0
  unfold mass
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = ∑ p ∈ univ.image i, f p := by
      rw [sum_image hi.injOn]
      refine sum_congr rfl fun χ _ => ?_
      rw [crop_lift a b t χ]
    _ ≤ ∑ p ∈ S, f p := sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => by unfold f; split <;> positivity)
    _ = _ := by
      rw [sum_sigma]
      refine sum_congr rfl fun d _ => ?_
      by_cases h : P d <;> simp [f,h,prim]

/-- The cofactor is the second index of the conductor decomposition.
For each fixed cofactor the masks are independent of the conductor. -/
theorem mass_le (P : ℕ → Prop) (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, mass a b t P q) ≤
      ∑ u ∈ Icc 1 Q, (∑ d ∈ (Icc 1 Q).filter P,
        prim (crop u a) (crop u b) t d / (d.totient : ℝ)) / (u.totient : ℝ) := by
  let s := (Icc 1 Q).sigma fun q => q.divisors
  let S := (Icc 1 Q) ×ˢ (Icc 1 Q)
  let e : (q : ℕ) × ℕ → ℕ × ℕ := fun x => (x.1 / x.2, x.2)
  let f := fun u d => if P d then prim (crop u a) (crop u b) t d else 0
  have hf (u d : ℕ) : 0 ≤ f u d := by
    unfold f; split
    · exact prim_nonneg _ _ _ _
    · exact le_rfl
  have hmem : ∀ x ∈ s, e x ∈ S := by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq,hd⟩ := mem_sigma.mp hx
    obtain ⟨hq1,hqQ⟩ := mem_Icc.mp hq
    have hdq := (Nat.mem_divisors.mp hd).1
    have hd0 := Nat.pos_of_dvd_of_pos hdq hq1
    have hle := Nat.le_of_dvd hq1 hdq
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hle hd0,
      (Nat.div_le_self q d).trans hqQ⟩, mem_Icc.mpr ⟨hd0, hle.trans hqQ⟩⟩
  have hinj : Set.InjOn e s := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    have hdq : d ∣ q := (Nat.mem_divisors.mp (mem_sigma.mp hx).2).1
    have hdq' : d' ∣ q' := (Nat.mem_divisors.mp (mem_sigma.mp hy).2).1
    have hed : d = d' := congrArg Prod.snd he
    have heq : q/d = q'/d' := congrArg Prod.fst he
    have hqq : q = q' := by
      rw [← Nat.div_mul_cancel hdq, ← Nat.div_mul_cancel hdq', heq, hed]
    subst d'
    subst q'
    rfl
  let g := fun x : ℕ × ℕ => f x.1 x.2 / x.2.totient / x.1.totient
  calc
    _ ≤ ∑ x ∈ s, g (e x) := by
      rw [sum_sigma]
      refine sum_le_sum ?_
      intro q hq
      have hq0 : 0 < q := (mem_Icc.mp hq).1
      refine (induced a b t P hq0).trans ?_
      rw [sum_div]
      refine sum_le_sum ?_
      intro d hd
      have hdq := (Nat.mem_divisors.mp hd).1
      have hd0 := Nat.pos_of_dvd_of_pos hdq hq0
      have hu0 := Nat.div_pos (Nat.le_of_dvd hq0 hdq) hd0
      have ht : (d.totient:ℝ) * (q/d).totient ≤ q.totient := by
        have h := Nat.totient_super_multiplicative d (q/d)
        rw [Nat.mul_div_cancel' hdq] at h
        exact_mod_cast h
      dsimp only [e,g]
      rw [div_div]
      exact div_le_div_of_nonneg_left (hf _ _) (mul_pos
        (by exact_mod_cast Nat.totient_pos.mpr hd0)
        (by exact_mod_cast Nat.totient_pos.mpr hu0)) ht
    _ = ∑ x ∈ s.image e, g x := by rw [sum_image hinj]
    _ ≤ ∑ x ∈ S, g x := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmem)
      (fun x _ _ => div_nonneg (div_nonneg (hf _ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    _ = _ := by
      rw [sum_product]
      refine sum_congr rfl fun u _ => ?_
      simp only [sum_filter, sum_div, g, f, ite_div, zero_div]

end MvPairEight.Mid
end
end

/-! ## Bound -/
section
/-! Uniform power of logarithm saving on the high conductor part.
The parameter and constant bookkeeping follows the high frequency terms
of OAI.LargePrimeGaps.endpoint_errors_nat_log_bound (BVD, Apache 2.0). -/

noncomputable section
namespace MvPairEight.Mid
open Finset Filter OAI.LargePrimeGaps
open scoped Classical

variable {M N X Q T R k : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ)

lemma mass_mono {P P' : ℕ → Prop} (h : ∀ d, P d → P' d) (q : ℕ) :
    mass a b t P q ≤ mass a b t P' q := by
  unfold mass
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
  intro χ _
  by_cases hχ : P χ.conductor
  · rw [ite_eq_left hχ, ite_eq_left (h _ hχ)]
  · rw [ite_eq_right hχ]
    split <;> positivity

private lemma high_dyadic {r n : ℕ} (hX : 1 ≤ X) (hs : Size M N X)
    (hT : (T : ℝ) ≤ (X : ℝ) ^ (1/16 : ℝ))
    (hk : N ≤ 2 ^ k) (hk1 : 1 ≤ k)
    (ha : ∀ i, ‖a i‖ ≤ Real.log (X+1:ℕ) / 16) (hb : ∀ i, ‖b i‖ ≤ 1) :
    (∑ q ∈ Icc 1 (2^(r+n)), mass a b t (fun d => 2^r < d) q) ≤
      ((n : ℝ) * highConductorBlockBound (2^(r+n)) X T (2^r) k) *
        (harmonic (2^(r+n)) : ℝ)^2 := by
  let S := (n : ℝ) * highConductorBlockBound (2^(r+n)) X T (2^r) k
  have hS : 0 ≤ S := mul_nonneg (Nat.cast_nonneg _) (highConductorBlockBound_nonneg _ _ _ _ _)
  let pred : ℕ → Prop := fun d => 2^r < d
  refine (mass_le a b t pred (2^(r+n))).trans ?_
  calc
    _ ≤ ∑ u ∈ Icc 1 (2^(r+n)), S / (u.totient : ℝ) := by
      refine sum_le_sum fun u _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine le_trans ?_ (prim_high (r:=r) (n:=n) (crop u a) (crop u b) t hX hs hT hk hk1
        (fun i => (norm_crop a u i).trans (ha i)) (fun i => (norm_crop b u i).trans (hb i)))
      refine le_of_eq (sum_congr ?_ (fun _ _ => rfl))
      ext d
      simp only [mem_filter, mem_Icc, mem_Ioc, pred]
      have hpos : 0 ≤ (2:ℕ)^r := Nat.zero_le _
      omega
    _ = S * ∑ u ∈ Icc 1 (2^(r+n)), (1:ℝ) / (u.totient : ℝ) := by
      simp only [mul_sum, mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_totient_reciprocal_le _) hS

/-- The conductor threshold and modulus ceiling are independent of the window, M and N. -/
theorem high_bound {A : ℝ} (hA : 0 < A) (hX : 16 ≤ X) (hL : 2 ≤ Real.log (X:ℝ))
    (hpower : (Real.log (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ))
    (hQ : (Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*(Real.log (X:ℝ))^(-A-10))
    (hs : Size M N X) (ha : ∀ i, ‖a i‖ ≤ Real.log (X+1:ℕ) / 16)
    (hb : ∀ i, ‖b i‖ ≤ 1) :
    (∑ q ∈ Icc 1 Q, mass a b t (fun d => 2 * (Real.log (X : ℝ)) ^ (A+10) < (d:ℝ)) q) ≤
      192000 * (X : ℝ) * (Real.log (X : ℝ)) ^ (-A) := by
  obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩ :=
    exists_vaughan_log_parameters hA hX hL hpower
  let P : ℕ := 2^(r+n)
  let R : ℕ := 2^r
  let L := Real.log (X : ℝ)
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hNP : N ≤ 2^k := by
    have hNX : (N : ℝ) ≤ (X : ℝ) := by
      refine hs.hn.trans ?_
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (3/4:ℝ) ≤ 1)
    have hnx := Nat.cast_le (α:=ℝ) |>.mp hNX
    omega
  have hk1 : 1 ≤ k := by
    by_contra! hj
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk
    omega
  have hQP : Q ≤ P := by change Q ≤ 2^(r+n); exact_mod_cast hQ.trans hcover
  have hH : (harmonic P:ℝ) ≤ 2*L := harmonic_le_twice_log hPX hL1
  have hH2 : (harmonic P:ℝ)^2 ≤ 4*L^2 := by nlinarith [harmonic_real_nonneg P]
  have hhi := highConductorBlockBound_log_le hA (show 2 ≤ X by omega) hL1 hPX
    hP hRlo hkL hT hTroot hpower
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, mass a b t (fun d => R < d) q := by
      refine sum_le_sum fun q _ => ?_
      refine mass_mono a b t (fun d hd => ?_) q
      exact Nat.cast_lt (α:=ℝ) |>.mp (hRhi.trans_lt hd)
    _ ≤ ∑ q ∈ Icc 1 P, mass a b t (fun d => R < d) q :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hQP)
        (fun _ _ _ => mass_nonneg _ _ _ _ _)
    _ ≤ ((n : ℝ)*highConductorBlockBound P X T R k)*(harmonic P:ℝ)^2 :=
      high_dyadic a b t (by omega : 1 ≤ X) hs hT hNP hk1 ha hb
    _ ≤ ((6*L)*(8000*(X:ℝ)*L^(-A-3)))*(4*L^2) :=
      mul_le_mul (mul_le_mul hn hhi (highConductorBlockBound_nonneg _ _ _ _ _) (by positivity))
        hH2 (sq_nonneg _) (by positivity)
    _ = _ := by
      change _ = 192000 * (X : ℝ) * L ^ (-A)
      conv_rhs =>
        rw [show -A=(-A-3)+1+2 by ring, Real.rpow_add hL0, Real.rpow_add hL0,
          Real.rpow_one, Real.rpow_two]
      ring

end MvPairEight.Mid
end
end

/-! ## Twist -/
section
/-!
The five private square-divisor lemmas below are adapted from xiao-qiu-qiu's
Conjectures.TriangleLogSaving.Dy16.LiouvilleAPCore (Apache 2.0).
The following two sources are from CGandGameEngineLearner/goldbach-proofs.
The square divisor argument below adapts
ChowlaLiouvilleTypeI.liouville_eq_moebius_sq_sum from
Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation, Apache-2.0.
The orthogonality calculation follows the method in
Conjectures.Goldbach.ChowlaReflectedTypeICancellation, Apache-2.0.
-/

namespace MvPairEight.Mid

open Finset ArithmeticFunction
open scoped Classical

noncomputable section

/-- Only the square divisor leaving a squarefree quotient contributes.
We use a common outer interval so the two finite sums can be interchanged. -/
private lemma liouville_squares {X n : ℕ} (hn : n ∈ Icc 1 X) :
    (((-1 : ℝ) ^ n.primeFactorsList.length : ℝ) : ℂ) =
      ∑ d ∈ (Icc 1 X).filter (fun d => d ^ 2 ∣ n), (moebius (n / d ^ 2) : ℂ) := by
  obtain ⟨hn1, hnX⟩ := mem_Icc.mp hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn1
  have hliouville : (-1 : ℝ) ^ n.primeFactorsList.length = (liouville n : ℝ) := by
    simp only [liouville_apply hn0, cardFactors_apply, Int.cast_pow, Int.cast_neg, Int.cast_one]
  obtain ⟨b, a, hab, ha⟩ := exists_sq_mul_squarefree n
  have hb : b ≠ 0 := by
    intro h
    apply hn0
    rw [← hab, h]
    simp
  have hb2 : b ^ 2 ∣ n := ⟨a, hab.symm⟩
  have hbn := (dvd_pow_self b two_ne_zero).trans hb2
  have hmem : b ∈ (Icc 1 X).filter (fun d => d ^ 2 ∣ n) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hb, (Nat.le_of_dvd hn1 hbn).trans hnX⟩, hb2⟩
  rw [hliouville, Complex.ofReal_intCast, sum_eq_single_of_mem b hmem]
  · have hsq : liouville (b ^ 2) = 1 := by
      rw [sq, liouville_apply_mul, liouville_apply hb,
        ← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [← hab, Nat.mul_div_cancel_left _ (pow_pos (Nat.pos_of_ne_zero hb) 2),
      liouville_apply_mul, hsq, one_mul, moebius_apply_of_squarefree ha, liouville_apply ha.ne_zero]
  · intro d hd hdb
    suffices hzero : moebius (n / d ^ 2) = 0 by rw [hzero, Int.cast_zero]
    apply moebius_eq_zero_of_not_squarefree
    intro hs
    obtain ⟨hdX, hd2⟩ := mem_filter.mp hd
    have hd0 : d ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hdX).1
    apply hdb
    apply Nat.eq_of_factorization_eq hd0 hb
    intro p
    have heq := congrArg (fun k : ℕ => k.factorization p)
      ((Nat.mul_div_cancel' hd2).trans hab.symm)
    simp only [Nat.factorization_mul (pow_ne_zero 2 hd0) hs.ne_zero,
      Nat.factorization_mul (pow_ne_zero 2 hb) ha.ne_zero, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at heq
    have h1 := ha.natFactorization_le_one p
    have h2 := hs.natFactorization_le_one p
    omega

private lemma sum_multiples_eq {k : ℕ} (hk : 0 < k) (X : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ (Icc 1 X).filter (fun n => k ∣ n), f n) =
      ∑ m ∈ Icc 1 (X / k), f (k * m) := by
  symm
  refine sum_bij (fun m _ => k * m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hm1, hmX⟩ := mem_Icc.mp hm
    have hkm : k * m ≤ X := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hk).mp hmX
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk hm1, hkm⟩, dvd_mul_right k m⟩
  · intro m₁ _ m₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hk h
  · intro n hn
    obtain ⟨hnX, hdiv⟩ := mem_filter.mp hn
    obtain ⟨m, rfl⟩ := hdiv
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hnX
    refine ⟨m, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · apply Nat.pos_of_ne_zero
      intro hm
      simp [hm] at hpos
    · rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm]
      exact hle

private lemma liouville_twist_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ) :
    (∑ n ∈ Icc 1 X, χ (n : ZMod q) * (((-1 : ℝ) ^ n.primeFactorsList.length : ℝ) : ℂ)) =
      ∑ d ∈ Icc 1 X, χ ((d ^ 2 : ℕ) : ZMod q) *
        ∑ m ∈ Icc 1 (X / d ^ 2), χ (m : ZMod q) * (moebius m : ℂ) := by
  calc
    _ = ∑ n ∈ Icc 1 X, ∑ d ∈ Icc 1 X,
        if d ^ 2 ∣ n then χ (n : ZMod q) * (moebius (n / d ^ 2) : ℂ) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [liouville_squares hn, mul_sum, sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      have hd2 : 0 < d ^ 2 := pow_pos (show 0 < d from (mem_Icc.mp hd).1) 2
      rw [← sum_filter, sum_multiples_eq hd2, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [Nat.mul_div_cancel_left m hd2, Nat.cast_mul, map_mul, mul_assoc]

/-- Dividing the length of a sum by a square gives a summable weight. -/
private lemma length_rpow_le (X d : ℕ) (hd : 0 < d) :
    ((X / d ^ 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ) ≤
      (X : ℝ) ^ (4 / 5 : ℝ) * ((d : ℝ) ^ (8 / 5 : ℝ))⁻¹ := by
  have hdiv : ((X / d ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self X (d ^ 2)
  calc
    _ ≤ ((X : ℝ) / (d : ℝ) ^ 2) ^ (4 / 5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv, ← Real.rpow_two,
        ← Real.rpow_mul (Nat.cast_nonneg d)]
      norm_num

private lemma liouville_twist_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ Y : ℕ, 1 ≤ Y →
      ‖∑ m ∈ Icc 1 Y, χ (m : ZMod q) * (moebius m : ℂ)‖ ≤ B * (Y : ℝ) ^ (4 / 5 : ℝ))
    (X : ℕ) :
    ‖∑ n ∈ Icc 1 X, χ (n : ZMod q) * (((-1 : ℝ) ^ n.primeFactorsList.length : ℝ) : ℂ)‖ ≤
      B * (X : ℝ) ^ (4 / 5 : ℝ) * ∑' d : ℕ, ((d : ℝ) ^ (8 / 5 : ℝ))⁻¹ := by
  have hsum : Summable (fun d : ℕ => ((d : ℝ) ^ (8 / 5 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hM' (Y : ℕ) :
      ‖∑ m ∈ Icc 1 Y, χ (m : ZMod q) * (moebius m : ℂ)‖ ≤ B * (Y : ℝ) ^ (4 / 5 : ℝ) := by
    by_cases hY : 1 ≤ Y
    · exact hM Y hY
    · rw [Icc_eq_empty_of_lt (lt_of_not_ge hY), sum_empty, norm_zero]
      positivity
  rw [liouville_twist_eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Icc 1 X, B * (X : ℝ) ^ (4 / 5 : ℝ) * ((d : ℝ) ^ (8 / 5 : ℝ))⁻¹ := by
      refine sum_le_sum fun d hd => ?_
      rw [norm_mul, mul_assoc B]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
        ((hM' _).trans (mul_le_mul_of_nonneg_left (length_rpow_le X d (mem_Icc.mp hd).1) hB))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun _ _ => by positivity))
        (by positivity)


/-- Twisted Möbius estimate available from GoldbachQuasiRh.q9r. -/
def MobInput : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (q X : ℕ) [NeZero q], 1 ≤ X → ∀ χ : DirichletCharacter ℂ q,
    ‖∑ n ∈ Icc 1 X, χ (n : ZMod q) * (moebius n : ℂ)‖ ≤
      C * ((q : ℝ) * 2) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ)

def li (n : ℕ) : ℂ := (((-1 : ℝ) ^ n.primeFactorsList.length : ℝ) : ℂ)

def Twist (C : ℝ) : Prop :=
  ∀ (q X : ℕ) [NeZero q], ∀ χ : DirichletCharacter ℂ q,
    ‖∑ n ∈ Icc 1 X, χ (n : ZMod q) * li n‖ ≤
      C * (q : ℝ) ^ (1/20 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ)

theorem twist_from_mob (h : MobInput) : ∃ C : ℝ, 0 ≤ C ∧ Twist C := by
  obtain ⟨C, hC, hM⟩ := h
  let S := ∑' d : ℕ, ((d : ℝ) ^ (8 / 5 : ℝ))⁻¹
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨C * (2:ℝ) ^ (1/20:ℝ) * S, by positivity, ?_⟩
  intro q X _ χ
  have hB : 0 ≤ C * ((q:ℝ) * 2) ^ (1/20:ℝ) := by positivity
  refine (liouville_twist_le χ hB (fun Y hY => hM q Y hY χ) X).trans_eq ?_
  rw [Real.mul_rpow (Nat.cast_nonneg q) (by norm_num)]
  dsimp [S]
  ring

end
end MvPairEight.Mid
end

/-! ## Low -/
section
/-! The small-conductor contribution is controlled by a twisted Liouville
estimate at the actual modulus. Only character counting uses the conductor.
The conductor counting injection follows OAI.LargePrimeGaps.BVC (Apache 2.0). -/

noncomputable section
namespace MvPairEight.Mid
open Finset Filter OAI.LargePrimeGaps
open scoped Classical

variable {M N X Q : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ)

private lemma small_count {q : ℕ} (hq : 0 < q) (Y : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, if (χ.conductor : ℝ) ≤ Y then (1:ℝ) else 0) ≤
      ∑ d ∈ q.divisors, if (d:ℝ) ≤ Y then (d.totient:ℝ) else 0 := by
  let i : DirichletCharacter ℂ q → Sigma (DirichletCharacter ℂ) :=
    fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
  let lift : Sigma (DirichletCharacter ℂ) → DirichletCharacter ℂ q :=
    fun p => if h : p.1 ∣ q then DirichletCharacter.changeLevel h p.2 else 1
  have hleft (χ : DirichletCharacter ℂ q) : lift (i χ) = χ := by
    dsimp [lift,i]
    rw [dite_eq_left χ.conductor_dvd_level, DirichletCharacter.changeLevel_primitiveCharacter]
  have hi : Function.Injective i := by
    intro χ ψ h
    simpa only [hleft] using congrArg lift h
  let S := q.divisors.sigma (fun d => (univ : Finset (DirichletCharacter ℂ d)))
  have hsub : univ.image i ⊆ S := by
    intro p hp
    obtain ⟨χ, _, rfl⟩ := mem_image.mp hp
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,hq.ne'⟩, mem_univ _⟩
  calc
    _ = ∑ p ∈ univ.image i, if (p.1:ℝ) ≤ Y then (1:ℝ) else 0 := by
      rw [sum_image hi.injOn]
    _ ≤ ∑ p ∈ S, if (p.1:ℝ) ≤ Y then (1:ℝ) else 0 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by split <;> positivity)
    _ = _ := by
      rw [sum_sigma]
      refine sum_congr rfl fun d hd => ?_
      have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hq).ne'⟩
      have hcard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
        simpa only [Nat.card_eq_fintype_card] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
      by_cases h : (d:ℝ) ≤ Y <;> simp [h,hcard]

lemma small_bound_of_uniform {B Y : ℝ} (hB : 0 ≤ B) (hY : 0 ≤ Y)
    (hu : ∀ q ∈ Icc 1 Q, ∀ χ : DirichletCharacter ℂ q,
      ‖triangularCharacterSum a b t χ‖ ≤ B) :
    (∑ q ∈ Icc 1 Q, mass a b t (fun d => (d:ℝ) ≤ Y) q) ≤
      B * (Y * (harmonic Q:ℝ)^2) := by
  let f := fun d : ℕ => if (d:ℝ) ≤ Y then (d.totient:ℝ) else 0
  have hf (d : ℕ) : 0 ≤ f d := by unfold f; split <;> positivity
  have hbudget : (∑ d ∈ Icc 1 Q, f d / (d.totient:ℝ)) ≤ Y := by
    let S := (Icc 1 Q).filter (fun d : ℕ => (d:ℝ) ≤ Y)
    have hsub : S ⊆ Icc 1 ⌊Y⌋₊ := by
      intro d hd
      obtain ⟨hd',h⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp hd').1, Nat.le_floor h⟩
    calc
      _ = ∑ _ ∈ S, (1:ℝ) := by
        rw [sum_filter]
        refine sum_congr rfl fun d hd => ?_
        have hp : 0 < (d.totient:ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hd).1
        unfold f
        split <;> simp [hp.ne']
      _ ≤ ∑ _ ∈ Icc 1 ⌊Y⌋₊, (1:ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le_one)
      _ ≤ Y := by simpa using Nat.floor_le hY
  calc
    _ ≤ B * ∑ q ∈ Icc 1 Q, (∑ d ∈ q.divisors, f d) / (q.totient : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      unfold mass
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (small_count (mem_Icc.mp hq).1 Y) hB)
      rw [mul_sum]
      refine sum_le_sum fun χ _ => ?_
      by_cases h : (χ.conductor:ℝ) ≤ Y
      · simp only [h, ↓reduceIte, mul_one]
        exact hu q hq χ
      · simp [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((reciprocal_totient_divisor_sum_le f hf Q).trans
      (mul_le_mul_of_nonneg_right hbudget (sq_nonneg _))) hB

/-- The zero coefficient is omitted, even for the character modulo one. -/
def liSeq (N : ℕ) (n : Fin N) : ℂ := if n.val = 0 then 0 else li n.val

lemma norm_liSeq (n : Fin N) : ‖liSeq N n‖ ≤ 1 := by
  unfold liSeq li
  split <;> simp [norm_pow]

lemma row_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (m : Fin M) (N : ℕ) :
    (∑ n : Fin N, if n.val < t m then
        a m * liSeq N n * χ (m.val : ZMod q) * χ (n.val : ZMod q) else 0) =
      a m * χ (m.val : ZMod q) *
        (∑ n ∈ Icc 1 (min N (t m) - 1), χ (n:ZMod q) * li n) := by
  let F := fun n : ℕ => χ (n:ZMod q) * li n
  let S := univ.filter (fun n : Fin N => n.val < t m ∧ n.val ≠ 0)
  have he : (∑ n ∈ S, F n.val) = ∑ n ∈ Icc 1 (min N (t m) - 1), F n := by
    refine sum_bij (fun n _ => n.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro n hn
      have h := (mem_filter.mp hn).2
      rw [mem_Icc]
      omega
    · intro i _ j _ h
      exact Fin.ext h
    · intro n hn
      obtain ⟨h1, h2⟩ := mem_Icc.mp hn
      exact ⟨⟨n, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
  change _ = a m * χ (m.val : ZMod q) * (∑ n ∈ Icc 1 (min N (t m) - 1), F n)
  rw [← he, mul_sum, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n.val < t m
  · by_cases hn' : n.val = 0
    · simp [liSeq, hn']
    · simp [liSeq, hn, hn', F]; ring
  · simp [hn]

lemma li_uniform {C D : ℝ} (hC : 0 ≤ C) (htw : Twist C) (hD : 0 ≤ D)
    (ha : ∀ i, ‖a i‖ ≤ D) {q : ℕ} (hq : q ∈ Icc 1 Q) (χ : DirichletCharacter ℂ q) :
    ‖triangularCharacterSum a (liSeq N) t χ‖ ≤
      (M:ℝ) * (D * (C * (Q:ℝ) ^ (1/20:ℝ) * (N:ℝ) ^ (4/5:ℝ))) := by
  obtain ⟨hq1,hqQ⟩ := mem_Icc.mp hq
  have : NeZero q := ⟨Nat.ne_of_gt hq1⟩
  unfold triangularCharacterSum
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin M, D * (C * (Q:ℝ) ^ (1/20:ℝ) * (N:ℝ) ^ (4/5:ℝ)) := by
      refine sum_le_sum fun m _ => ?_
      rw [row_eq, norm_mul, norm_mul]
      have h1 := (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one (m.val : ZMod q))).trans (ha m)
      refine mul_le_mul h1 ((htw q _ χ).trans ?_) (norm_nonneg _) hD
      gcongr
      omega
    _ = _ := by simp

end MvPairEight.Mid
end
end

/-! ## Total -/
section
/-! A triangular Bombieri–Vinogradov estimate for bounded coefficients in one
variable and the Liouville function in the other. The residue is allowed to
vary with the modulus, provided it is coprime to that modulus. -/

noncomputable section
namespace MvPairEight.Mid
open Finset Filter OAI.LargePrimeGaps
open scoped Classical

variable {M N X Q : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ)

def slice (q c : ℕ) : ℂ :=
  ∑ m : Fin M, ∑ n : Fin N,
    if n.val < t m ∧ m.val*n.val ≡ c [MOD q] then a m * b n else 0

lemma slice_char {q c : ℕ} (hq : 0 < q) (hc : c.Coprime q) :
    (∑ χ : DirichletCharacter ℂ q, χ (c : ZMod q)⁻¹ * triangularCharacterSum a b t χ) =
      (q.totient:ℂ) * slice a b t q c := by
  have : NeZero q := ⟨hq.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime c q).mpr hc
  simp only [triangularCharacterSum, slice, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n.val < t m
  · simp only [hn, ↓reduceIte, true_and]
    have he : (c : ZMod q) = ((m.val*n.val:ℕ) : ZMod q) ↔ m.val*n.val ≡ c [MOD q] := by
      rw [eq_comm, ZMod.natCast_eq_natCast_iff]
    calc
      _ = (∑ χ : DirichletCharacter ℂ q, χ (c : ZMod q)⁻¹ * χ ((m.val*n.val:ℕ) : ZMod q)) *
          (a m * b n) := by
        rw [sum_mul]
        refine sum_congr rfl fun χ _ => ?_
        rw [Nat.cast_mul, map_mul]
        ring
      _ = _ := by
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
        simp only [he]
        by_cases hh : m.val*n.val ≡ c [MOD q] <;> simp [hh]
  · simp [hn]

lemma slice_le {q c : ℕ} (hq : 0 < q) (hc : c.Coprime q) (Y : ℝ) :
    ‖slice a b t q c‖ ≤
      mass a b t (fun d => (d:ℝ) ≤ Y) q + mass a b t (fun d => Y < (d:ℝ)) q := by
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold mass
  rw [← add_div, ← sum_add_distrib, le_div_iff₀ hφ, mul_comm]
  calc
    _ = ‖(q.totient:ℂ) * slice a b t q c‖ := by rw [norm_mul,Complex.norm_natCast]
    _ ≤ _ := by
      rw [← slice_char a b t hq hc]
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
      rcases le_or_gt (χ.conductor:ℝ) Y with h | h
      · simp [h,not_lt.mpr h]
      · simp [h,not_le.mpr h]

private lemma small_scale (hs : Size M N X) (hQ : (Q:ℝ) ≤ (X:ℝ)^(1/2:ℝ))
    (hX : 0 < (X:ℝ)) :
    (M : ℝ) * (Q:ℝ) ^ (1/20:ℝ) * (N:ℝ) ^ (4/5:ℝ) ≤
      64 * (X:ℝ)^(39/40:ℝ) := by
  have he : (M:ℝ) ^ (1/5:ℝ) * (M:ℝ) ^ (4/5:ℝ) = M := by
    by_cases hm : M = 0
    · rw [hm, Nat.cast_zero, Real.zero_rpow (by norm_num : (1/5:ℝ) ≠ 0), zero_mul]
    · rw [← Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)),
        show (1/5:ℝ) + 4/5 = 1 by norm_num, Real.rpow_one]
  have hp : (M:ℝ) * N ≤ 64 * (X:ℝ) := by exact_mod_cast hs.mn
  have h64 : (64:ℝ)^(4/5:ℝ) ≤ 64 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 64) (by norm_num : (4/5:ℝ) ≤ 1))
  calc
    _ = (M:ℝ) ^ (1/5:ℝ) * ((M:ℝ) * N) ^ (4/5:ℝ) * (Q:ℝ) ^ (1/20:ℝ) := by
      rw [Real.mul_rpow (Nat.cast_nonneg M) (Nat.cast_nonneg N), ← mul_assoc, he]
      ring
    _ ≤ ((X:ℝ)^(3/4:ℝ)) ^ (1/5:ℝ) * (64 * (X:ℝ)) ^ (4/5:ℝ) *
        ((X:ℝ)^(1/2:ℝ)) ^ (1/20:ℝ) := by
      have hm := hs.hm
      gcongr
    _ ≤ (X:ℝ)^(3/4 * (1/5):ℝ) * (64 * (X:ℝ) ^ (4/5:ℝ)) * (X:ℝ)^(1/2 * (1/20):ℝ) := by
      rw [← Real.rpow_mul hX.le, ← Real.rpow_mul hX.le, Real.mul_rpow (by norm_num) hX.le]
      gcongr
    _ = _ := by
      rw [show (39/40:ℝ) = (3/4 * (1/5) + 4/5) + 1/2 * (1/20) by norm_num,
        Real.rpow_add hX, Real.rpow_add hX]
      ring

private lemma low_bound {A C : ℝ} (hC : 0 ≤ C) (htw : Twist C)
    (hX : 1 ≤ X) (hL : 1 ≤ Real.log (X:ℝ))
    (hpower : (Real.log (X:ℝ))^(2*A+13) ≤ (X:ℝ)^(1/40:ℝ))
    (hQ : (Q:ℝ) ≤ (X:ℝ)^(1/2:ℝ)) (hs : Size M N X)
    (ha : ∀ i, ‖a i‖ ≤ Real.log (X:ℝ)) :
    (∑ q ∈ Icc 1 Q, mass a (liSeq N) t (fun d => (d:ℝ) ≤ 2 * (Real.log (X:ℝ))^(A+10)) q) ≤
      512 * C * (X:ℝ) * (Real.log (X:ℝ)) ^ (-A) := by
  let x : ℝ := X
  let L := Real.log x
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hqx : Q ≤ X := by
    have he : (X:ℝ)^(1/2:ℝ) ≤ X := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/2:ℝ) ≤ 1)
    exact_mod_cast hQ.trans he
  have hh := harmonic_le_twice_log hqx hL
  have hs2 : (harmonic Q : ℝ)^2 ≤ 4 * L^2 := by
    change (harmonic Q:ℝ) ≤ 2 * L at hh
    nlinarith [harmonic_real_nonneg Q]
  let B := (M:ℝ) * (L * (C * (Q:ℝ)^(1/20:ℝ) * (N:ℝ)^(4/5:ℝ)))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB' : B ≤ L * C * (64 * x ^ (39/40:ℝ)) := by
    convert mul_le_mul_of_nonneg_left (small_scale hs hQ hx0) (mul_nonneg hl.le hC) using 1
    dsimp [B]
    ring
  let Y := 2 * L^(A+10)
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  refine (small_bound_of_uniform a (liSeq N) t hB hY
    (fun q hq χ => li_uniform a t hC htw hl.le ha hq χ)).trans ?_
  calc
    _ ≤ L * C * (64 * x ^ (39/40:ℝ)) * (Y * (4 * L^2)) :=
      mul_le_mul hB' (mul_le_mul_of_nonneg_left hs2 hY) (by positivity) (by positivity)
    _ = 512 * C * x ^ (39/40:ℝ) * L ^ (-A) * L ^ (2*A+13) := by
      dsimp only [Y]
      rw [mul_assoc (512 * C * x ^ (39/40:ℝ)), ← Real.rpow_add hl,
        show -A+(2*A+13) = (A+10)+2+1 by ring,
        Real.rpow_add hl (A+10+2) 1, Real.rpow_add hl (A+10) 2, Real.rpow_two, Real.rpow_one]
      ring
    _ ≤ 512 * C * x ^ (39/40:ℝ) * L ^ (-A) * x ^ (1/40:ℝ) :=
      mul_le_mul_of_nonneg_left hpower (by positivity)
    _ = _ := by
      change _ = 512*C*x*L^(-A)
      rw [mul_right_comm _ (L ^ (-A)), mul_assoc (512 * C), ← Real.rpow_add hx0,
        show (39/40:ℝ)+1/40=1 by norm_num, Real.rpow_one]

theorem middle {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (htw : Twist C)
    (hX : 16 ≤ X) (hL : 2 ≤ Real.log (X:ℝ))
    (hpower : (Real.log (X:ℝ))^(2*A+13) ≤ (X:ℝ)^(1/40:ℝ))
    (hQ : (Q:ℝ) ≤ (X:ℝ)^(1/2:ℝ)*(Real.log (X:ℝ))^(-A-10))
    (hs : Size M N X) (ha : ∀ i, ‖a i‖ ≤ Real.log (X:ℝ)/16)
    (s : Finset ℕ) (hsub : s ⊆ Icc 1 Q) (c : ℕ → ℕ) (hc : ∀ q ∈ s, (c q).Coprime q) :
    (∑ q ∈ s, ‖slice a (liSeq N) t q (c q)‖) ≤
      (192000 + 512 * C) * (X : ℝ) * (Real.log (X:ℝ)) ^ (-A) := by
  have hX1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hL1 : 1 ≤ Real.log (X:ℝ) := by linarith
  have hQ' : (Q:ℝ) ≤ (X:ℝ)^(1/2:ℝ) := by
    refine hQ.trans (mul_le_of_le_one_right (by positivity) ?_)
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : -A-10 ≤ 0)
  have hpow := (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : A+10 ≤ 2*A+13)).trans
    (hpower.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1/40:ℝ) ≤ 1/32)))
  have hQ2 : (Q:ℝ) ≤ 2 * (X:ℝ)^(1/2:ℝ)*(Real.log (X:ℝ))^(-A-10) := by
    rw [mul_assoc]
    exact hQ.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have ha1 (i : Fin M) := (ha i).trans (show Real.log (X:ℝ)/16 ≤ Real.log (X:ℝ) by linarith)
  have ha2 (i : Fin M) := (ha i).trans
    (div_le_div_of_nonneg_right (log_nat_monotone (Nat.le_succ X)) (by norm_num))
  let Y := 2 * (Real.log (X:ℝ))^(A+10)
  let Lo := mass a (liSeq N) t (fun d => (d:ℝ) ≤ Y)
  let Hi := mass a (liSeq N) t (fun d => Y < (d:ℝ))
  calc
    _ ≤ ∑ q ∈ s, (Lo q + Hi q) :=
      sum_le_sum (fun q hq => slice_le a (liSeq N) t (mem_Icc.mp (hsub hq)).1 (hc q hq) Y)
    _ ≤ ∑ q ∈ Icc 1 Q, (Lo q + Hi q) := sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => add_nonneg (mass_nonneg _ _ _ _ _) (mass_nonneg _ _ _ _ _))
    _ ≤ _ := by
      rw [sum_add_distrib, add_comm, add_mul, add_mul]
      exact add_le_add
        (high_bound a (liSeq N) t hA hX hL hpow hQ2 hs ha2 norm_liSeq)
        (low_bound a t hC htw (by omega : 1 ≤ X) hL1 hpower hQ' hs ha1)

end MvPairEight.Mid
end
end

/-! ## Prefix -/
section
/-! Prefix sums for odd multiplier sets at dyadic X. Each modulus is a power
of two times an odd integer. The power of two is moved into the Liouville
variable before applying the character estimate. -/

noncomputable section
namespace MvPairEight.Mid
open Finset Filter
open scoped Classical

variable {M N X Q k : ℕ} (D : Finset ℕ) (β : ℕ → ℝ) (v : ℕ → ℕ)

def row (X q : ℕ) := ∑ d ∈ D, β d *
  ∑ n ∈ (Icc 1 (v d)).filter (fun n => d*n ≡ X [MOD q]), L n

private def indicator (m : Fin M) : ℂ := if m.val ∈ D then β m.val else 0

private lemma cast_row (hd : ∀ d ∈ D, d < M) (hv : ∀ d ∈ D, v d < N) (q c : ℕ) :
    ((row D β v c q : ℝ) : ℂ) =
      slice (indicator (M:=M) D β) (liSeq N) (fun m => v m.val + 1) q c := by
  let S := univ.filter (fun m : Fin M => m.val ∈ D)
  let F := fun m : Fin M => ∑ n : Fin N,
    if n.val < v m.val + 1 ∧ m.val*n.val ≡ c [MOD q] then
      indicator D β m * liSeq N n else 0
  have hzero (m : Fin M) (hm : m ∉ S) : F m = 0 := by
    have hm' : m.val ∉ D := by simpa only [S,mem_filter,mem_univ,true_and] using hm
    simp [F,indicator,hm']
  change _ = ∑ m : Fin M, F m
  rw [← sum_subset (subset_univ S) (fun m _ hm => hzero m hm),row,Complex.ofReal_sum]
  symm
  refine sum_bij (fun m _ => m.val) ?_ ?_ ?_ ?_
  · intro m hm
    exact (mem_filter.mp hm).2
  · intro m _ m' _ hh
    exact Fin.ext hh
  · intro d h
    exact ⟨⟨d, hd d h⟩, mem_filter.mpr ⟨mem_univ _,h⟩, rfl⟩
  · intro m hm
    have hmd : m.val ∈ D := (mem_filter.mp hm).2
    let R := univ.filter (fun n : Fin N =>
      n.val < v m.val + 1 ∧ m.val*n.val ≡ c [MOD q] ∧ n.val ≠ 0)
    have he : F m = ∑ n ∈ R, (β m.val:ℂ) * li n.val := by
      rw [sum_filter]
      refine sum_congr rfl fun n _ => ?_
      simp only [indicator,ite_eq_left hmd,liSeq]
      split_ifs <;> simp_all only [and_true,not_true_eq_false,
        true_and,mul_zero,not_false_eq_true]
    rw [he,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
    refine sum_bij (fun n _ => n.val) ?_ ?_ ?_ (fun n hn => rfl)
    · intro n hn
      obtain ⟨hl,hmod,hz⟩ := (mem_filter.mp hn).2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz, by omega⟩,hmod⟩
    · intro n _ n' _ e
      exact Fin.ext e
    · intro n hn
      obtain ⟨hn,hmod⟩ := mem_filter.mp hn
      obtain ⟨h1,h2⟩ := mem_Icc.mp hn
      exact ⟨⟨n, h2.trans_lt (hv m.val hmd)⟩, mem_filter.mpr
        ⟨mem_univ _, Nat.lt_succ_of_le h2, hmod, Nat.ne_of_gt h1⟩,rfl⟩

private lemma row_two (hod : ∀ d ∈ D, Odd d) {j : ℕ} (hj : j ≤ k) (q : ℕ) :
    row D β v (2^k) (2^j*q) =
      L (2^j) * row D β (fun d => v d / 2^j) (2^(k-j)) q := by
  let u := (2:ℕ)^j
  have hu : 0 < u := by unfold u; positivity
  have hprod : (2:ℕ)^k = u * 2^(k-j) := by unfold u; rw [← pow_add, Nat.add_sub_of_le hj]
  unfold row
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_left_comm (L (2^j))]
  congr 1
  rw [mul_sum]
  symm
  refine sum_bij (fun n _ => u * n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hmod⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hu h1, ?_⟩, ?_⟩
    · rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hu).mp h2
    · rw [hprod, mul_left_comm d u]
      exact hmod.mul_left' u
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hu h
  · intro a ha
    obtain ⟨ha,hmod⟩ := mem_filter.mp ha
    obtain ⟨h1,h2⟩ := mem_Icc.mp ha
    have hc := (hod d hd).coprime_two_left.pow_left j
    have hu_dvd : u ∣ d*a := (hmod.dvd_iff (dvd_mul_right u q)).mpr
      (hprod ▸ dvd_mul_right u (2^(k-j)))
    have hua := hc.dvd_of_dvd_mul_left hu_dvd
    obtain ⟨n,rfl⟩ := hua
    refine ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩,rfl⟩
    · by_contra! hn
      have hh : n=0 := by omega
      simp [hh] at h1
    · exact (Nat.le_div_iff_mul_le hu).mpr (by rw [Nat.mul_comm]; exact h2)
    · rw [hprod, mul_left_comm d u] at hmod
      exact Nat.ModEq.mul_left_cancel' hu.ne' hmod
  · intro n hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hn).1).1
    have h := (Nat.perm_primeFactorsList_mul hu.ne' hn0).length_eq
    rw [List.length_append] at h
    unfold L
    rw [h, pow_add]

private lemma cover {k Q : ℕ} (hQ : Q ≤ 2^k) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ q ∈ Icc 1 Q, f q) ≤
      ∑ j ∈ range (k+1), ∑ r ∈ (Icc 1 Q).filter Odd, f (2^j*r) := by
  let S := (range (k+1)) ×ˢ ((Icc 1 Q).filter Odd)
  let g := fun z : ℕ × ℕ => 2^z.1 * z.2
  have hex (q : ℕ) (hq : q ∈ Icc 1 Q) : ∃ z ∈ S, g z = q := by
    obtain ⟨hq1,hqQ⟩ := mem_Icc.mp hq
    obtain ⟨j,r,hr,he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hq1)
    have hr1 : 1 ≤ r := hr.pos
    have hj1 : 1 ≤ (2:ℕ)^j := one_le_pow₀ (by decide)
    have hle : 2^j*r ≤ Q := he ▸ hqQ
    have hj : j ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_mul_of_pos_right _ hr1).trans (hle.trans hQ))
    have hrQ : r ≤ Q := (Nat.le_mul_of_pos_left _ hj1).trans hle
    exact ⟨(j,r), mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hr1,hrQ⟩,hr⟩⟩,he.symm⟩
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ z ∈ S, if g z = q then f q else 0 := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨z,hz,he⟩ := hex q hq
      refine le_trans ?_ (single_le_sum (f:=fun z => if g z = q then f q else 0)
        (fun _ _ => by split <;> simp [hf]) hz)
      rw [ite_eq_left he]
    _ ≤ ∑ z ∈ S, f (g z) := by
      rw [sum_comm]
      refine sum_le_sum fun z _ => ?_
      rw [sum_ite_eq]
      split <;> simp [hf]
    _ = _ := by rw [sum_product]

theorem prefix_bound {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (htw : Twist C)
    (hX : 16 ≤ (2:ℕ)^k) (hL : 2 ≤ Real.log ((2^k:ℕ):ℝ))
    (hpower : (Real.log ((2^k:ℕ):ℝ))^(2*A+13) ≤ ((2^k:ℕ):ℝ)^(1/40:ℝ))
    (hQ : (Q:ℝ) ≤ ((2^k:ℕ):ℝ)^(1/2:ℝ)*(Real.log ((2^k:ℕ):ℝ))^(-A-10))
    (hs : Size M N (2^k))
    (hd : ∀ d ∈ D, d < M) (hod : ∀ d ∈ D, Odd d)
    (hv : ∀ d ∈ D, v d < N) (hb : ∀ d ∈ D, |β d| ≤ Real.log ((2^k:ℕ):ℝ)/16) :
    (∑ q ∈ Icc 1 Q, |row D β v (2^k) q|) ≤
      ((k:ℝ)+1) * ((192000 + 512 * C) * ((2^k:ℕ):ℝ) * (Real.log ((2^k:ℕ):ℝ)) ^ (-A)) := by
  let X := (2:ℕ)^k
  let W := (192000 + 512 * C) * (X:ℝ) * (Real.log (X:ℝ)) ^ (-A)
  have hqx : Q ≤ X := by
    have hx : 1 ≤ (X:ℝ) := by dsimp [X]; exact_mod_cast (show 1 ≤ 2^k by omega)
    have hl : 1 ≤ Real.log (X:ℝ) := by change 1 ≤ Real.log ((2^k:ℕ):ℝ); linarith
    have hsmall : (Real.log (X:ℝ))^(-A-10) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hl (by linarith : -A-10 ≤ 0)
    have hroot : (X:ℝ)^(1/2:ℝ) ≤ X := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/2:ℝ) ≤ 1)
    exact_mod_cast hQ.trans ((mul_le_of_le_one_right (by positivity) hsmall).trans hroot)
  have ha (m : Fin M) : ‖indicator D β m‖ ≤ Real.log ((2^k:ℕ):ℝ)/16 := by
    unfold indicator
    split_ifs with hm
    · simpa using hb _ hm
    · rw [norm_zero]
      linarith
  refine (cover (k:=k) hqx (fun q => |row D β v (2^k) q|) (fun _ => abs_nonneg _)).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (k+1), W := by
      refine sum_le_sum fun j hj => ?_
      have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
      let w := fun d => v d / 2^j
      have hw : ∀ d ∈ D, w d < N := fun d h => (Nat.div_le_self _ _).trans_lt (hv d h)
      refine le_trans ?_ (middle (indicator D β) (fun m : Fin M => w m.val + 1)
        hA hC htw hX hL hpower hQ hs ha _ (filter_subset Odd (Icc 1 Q))
          (fun _ => 2^(k-j)) (fun q hq => (mem_filter.mp hq).2.coprime_two_left.pow_left _))
      refine sum_le_sum fun q _ => ?_
      rw [row_two D β v hod hjk,abs_mul,show |L (2^j)| = 1 by simp [L,abs_pow], one_mul,
        ← cast_row D β w hd hw q (2^(k-j)), Complex.norm_real, Real.norm_eq_abs]
    _ = _ := by simp [W,X]

end MvPairEight.Mid
end
end

/-! ## route09.Bridge -/
section
noncomputable section
namespace MvPairEight
open Finset Filter Mid
open scoped Classical

private def upperV (X V : ℕ) := min V (5*X/8)
private def lowerV (X V : ℕ) := min (upperV X V) ((3*X-1)/8)

private theorem subinterval {X d V m : ℕ} (hX : 1 ≤ X) (hd : 0 < d)
    (hv : V ≤ X) :
    (∑ t ∈ (J X d).filter (fun t => m ∣ X-d*t ∧ d*t ≤ V), L t) =
    (∑ t ∈ (Icc 1 (upperV X V / d)).filter (fun t => d*t ≡ X [MOD m]), L t) -
    (∑ t ∈ (Icc 1 (lowerV X V / d)).filter (fun t => d*t ≡ X [MOD m]), L t) := by
  have hl : lowerV X V ≤ upperV X V := min_le_left _ _
  have hs : (Icc 1 (lowerV X V / d)).filter (fun t => d*t ≡ X [MOD m]) ⊆
      (Icc 1 (upperV X V / d)).filter (fun t => d*t ≡ X [MOD m]) := by
    intro t ht
    obtain ⟨hm, ht'⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
      (mem_Icc.mp hm).2.trans (Nat.div_le_div_right hl)⟩,ht'⟩
  rw [← sum_sdiff_eq_sub hs]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext t
  rw [Finset.mem_sdiff]
  simp only [mem_filter, J, mem_Icc,Nat.le_div_iff_mul_le hd,
    Nat.mul_comm t d,lowerV,upperV]
  have hdt : t ≤ d*t := Nat.le_mul_of_pos_left _ hd
  by_cases h : d*t ≤ X
  · rw [Nat.modEq_iff_dvd' h]
    constructor
    · rintro ⟨⟨⟨h1,_⟩, hlo,hhi⟩, hm,hv'⟩
      exact ⟨⟨⟨h1, by omega⟩, hm⟩, fun h' => by
        have hh := h'.1.2
        omega⟩
    · rintro ⟨⟨⟨h1,h2⟩, hm⟩, hn⟩
      have hne : ¬ d*t ≤ min (min V (5*X/8)) ((3*X-1)/8) :=
        fun h' => hn ⟨⟨h1,h'⟩,hm⟩
      exact ⟨⟨⟨h1, hdt.trans h⟩, by omega, by omega⟩,hm,by omega⟩
  · constructor
    · intro hh
      exact (h (hh.2.2.trans hv)).elim
    · intro hh
      exact (h ((le_min_iff.mp hh.1.1.2).1.trans hv)).elim

theorem prefixRow_middle {X V m : ℕ} (hX : 2^100 ≤ X) (hv : V ≤ X) (β : ℕ → ℝ) :
    prefixRow X m V β =
      row (bandD X) β (fun d => upperV X V/d) X m -
      row (bandD X) β (fun d => lowerV X V/d) X m := by
  unfold prefixRow row
  rw [← sum_sub_distrib, ← sum_bandD hX (fun d => β d *
    ∑ t ∈ (J X d).filter (fun t => m ∣ X-d*t ∧ d*t ≤ V), L t)]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (bandD_shape hX hd).1.pos
  rw [subinterval (le_trans (by norm_num) hX) hd' hv, mul_sub]

def prefixCost (k : ℕ) (A C : ℝ) :=
  ((k:ℝ)+1) * ((192000 + 512 * C) * ((2^k:ℕ):ℝ) * (Real.log ((2^k:ℕ):ℝ))^(-A))

theorem prefixRows_bound {k Q : ℕ} {A C : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (htw : Twist C) (hk : 100 ≤ k)
    (hL : 16 ≤ Real.log ((2^k:ℕ):ℝ))
    (hpower : (Real.log ((2^k:ℕ):ℝ))^(2*A+13) ≤ ((2^k:ℕ):ℝ)^(1/40:ℝ))
    (hQ : (Q:ℝ) ≤ ((2^k:ℕ):ℝ)^(1/2:ℝ)*(Real.log ((2^k:ℕ):ℝ))^(-A-10))
    (β : ℕ → ℝ) (hb : ∀ d, |β d| ≤ 1) (V : ℕ) (hV : V ≤ 2^k) :
    (∑ m ∈ Icc 1 Q, |prefixRow (2^k) m V β|) ≤ 2 * prefixCost k A C := by
  let X := (2:ℕ)^k
  have hx : (2:ℕ)^100 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have hs := box_size hk
  have hmid (w : ℕ) (hw : w ≤ 2^k) :
      (∑ m ∈ Icc 1 Q, |row (bandD X) β (fun d => w/d) X m|) ≤ prefixCost k A C := by
    apply prefix_bound (M:=Mbox k) (N:=Nbox k) _ _ _ hA hC htw (le_trans (by norm_num) hx)
      (by linarith) hpower hQ ⟨hs.1,hs.2.1,hs.2.2⟩
    · exact fun _ hd => (bandD_box hk hd hw).2.1
    · exact fun _ hd => (bandD_box hk hd hw).1
    · exact fun _ hd => (bandD_box hk hd hw).2.2
    · exact fun d _ => (hb d).trans (by linarith)
  have hu : upperV X V ≤ 2^k := (min_le_left _ _).trans hV
  have hl : lowerV X V ≤ 2^k := (min_le_left _ _).trans hu
  rw [two_mul]
  apply le_trans _ (add_le_add (hmid _ hu) (hmid _ hl))
  rw [← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  rw [prefixRow_middle hx hV]
  exact abs_sub _ _

end MvPairEight
end
end

/-! ## route09.Bulk -/
section
noncomputable section
namespace MvPairEight
open Finset Filter Mid
open scoped Classical

def bulk (X d Q : ℕ) :=
  logBlock X d 0 (cut X 4) - divBlock X d (cut X 4) (cut X 4) Q

theorem T_bulk {X d Q : ℕ} (hx : 1 ≤ X) (lo : cut X 4 ≤ Q) (hi : Q ≤ (cut X 4)^2) :
    T X d (cut X 4) = bulk X d Q - divBlock X d (cut X 4) Q ((cut X 4)^2) := by
  rw [T_split (U := 0) hx (Nat.zero_le _), Short_sum hx, Tail, bulk,
    divBlock_split lo hi]
  simp only [show Icc (1:ℕ) 0 = ∅ by decide, sum_empty, zero_add]
  ring

private theorem transpose_blocks (X : ℕ) (β w : ℕ → ℝ) (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    total X (fun p q r => β (p*q*r) * ∑ m ∈ S, w m * f m (p*q*r)) =
      ∑ m ∈ S, w m * total X (fun p q r => β (p*q*r) * f m (p*q*r)) := by
  unfold total
  simp only [mul_sum]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext p
    rw [sum_comm]
    arg 2
    ext q
    rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun m _ => ?_
  ring

private theorem transpose_log (X c : ℕ) (β : ℕ → ℝ) :
    total X (fun p q r => β (p*q*r) * logBlock X (p*q*r) 0 c) =
      ∑ m ∈ Ioc 0 c, mu m * logRow X m β :=
  transpose_blocks X β mu (Ioc 0 c) (fun m d =>
    ∑ t ∈ (J X d).filter (fun t => m ∣ X-d*t), L t * Real.log ((X-d*t : ℕ) : ℝ))

private theorem transpose_div (X c Q : ℕ) (β : ℕ → ℝ) :
    total X (fun p q r => β (p*q*r) * divBlock X (p*q*r) c c Q) =
      ∑ m ∈ Ioc c Q, F c m * prefixRow X m X β := by
  have hwin (d m : ℕ) : (J X d).filter (fun t => m ∣ X-d*t ∧ d*t ≤ X) =
      (J X d).filter (fun t => m ∣ X-d*t) := by
    ext t
    rw [mem_filter,mem_filter]
    refine and_congr_right fun ht => ?_
    have ht' := (mem_filter.mp ht).2.2
    exact and_iff_left (by omega)
  simp only [prefixRow,hwin]
  exact transpose_blocks X β (F c) (Ioc c Q)
    (fun m d => ∑ t ∈ (J X d).filter (fun t => m ∣ X-d*t), L t)

private theorem abs_logBlock {X c Q : ℕ} (hX : 1 ≤ X) (lo : c ≤ Q) (β : ℕ → ℝ)
    {A : ℝ} (h : ∀ V : ℕ, V ≤ X → (∑ m ∈ Icc 1 Q, |prefixRow X m V β|) ≤ A) :
    |total X (fun p q r => β (p*q*r) * logBlock X (p*q*r) 0 c)| ≤ Real.log X * A := by
  rw [transpose_log]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ m ∈ Ioc 0 c, |logRow X m β| := by
      refine sum_le_sum fun m _ => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (MvPairEight.Basic05.abs_muR_le_one m)
    _ ≤ _ := by
      apply logRows_le hX
      intro V hv
      apply le_trans _ (h V hv)
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
      exact fun m hm => mem_Icc.mpr ⟨(mem_Ioc.mp hm).1, (mem_Ioc.mp hm).2.trans lo⟩

private theorem abs_divBlock {X c Q : ℕ} (hQ : Q ≤ X) (β : ℕ → ℝ)
    {A : ℝ} (h : (∑ m ∈ Icc 1 Q, |prefixRow X m X β|) ≤ A) :
    |total X (fun p q r => β (p*q*r) * divBlock X (p*q*r) c c Q)| ≤ Real.log X * A := by
  rw [transpose_div]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ m ∈ Ioc c Q, Real.log X * |prefixRow X m X β| := by
      refine sum_le_sum fun m hm => ?_
      rw [abs_mul]
      have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le c) (mem_Ioc.mp hm).1
      have hmX : m ≤ X := (mem_Ioc.mp hm).2.trans hQ
      exact mul_le_mul_of_nonneg_right ((abs_F_le c m).trans
        (Real.log_le_log (Nat.cast_pos.mpr hm0) (Nat.cast_le.mpr hmX))) (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h) (Real.log_natCast_nonneg X)
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
      exact fun m hm => mem_Icc.mpr ⟨lt_of_le_of_lt (Nat.zero_le c) (mem_Ioc.mp hm).1,
        (mem_Ioc.mp hm).2⟩

theorem bulk_of_rows {X Q : ℕ} {A : ℝ} (hX : 1 ≤ X) (lo : cut X 4 ≤ Q)
    (hQ : Q ≤ X)
    (h : ∀ β : ℕ → ℝ, (∀ d, |β d| ≤ 1) → ∀ V : ℕ, V ≤ X →
      (∑ m ∈ Icc 1 Q, |prefixRow X m V β|) ≤ A) :
    total X (fun p q r => |bulk X (p*q*r) Q|) ≤ 2 * A * Real.log X := by
  let β : ℕ → ℝ := fun d => if 0 ≤ bulk X d Q then 1 else -1
  have hb : ∀ d, |β d| ≤ 1 := by
    intro d
    unfold β
    split <;> norm_num
  have hβ : ∀ d, |bulk X d Q| = β d * bulk X d Q := by
    intro d
    unfold β
    split_ifs with hd
    · rw [abs_of_nonneg hd, one_mul]
    · rw [abs_of_neg (lt_of_not_ge hd), neg_one_mul]
  have heq : total X (fun p q r => |bulk X (p*q*r) Q|) =
      total X (fun p q r => β (p*q*r) * logBlock X (p*q*r) 0 (cut X 4)) -
      total X (fun p q r => β (p*q*r) * divBlock X (p*q*r) (cut X 4) (cut X 4) Q) := by
    simp_rw [hβ]
    unfold total bulk
    simp only [mul_sub, sum_sub_distrib]
  rw [heq]
  apply (le_abs_self _).trans
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_logBlock hX lo β (h β hb))
    (abs_divBlock hQ β (h β hb X le_rfl))).trans
  exact le_of_eq (by ring)

theorem bulk_bound {k Q : ℕ} {A C : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (htw : Twist C) (hk : 100 ≤ k)
    (hL : 16 ≤ Real.log ((2^k:ℕ):ℝ))
    (hpower : (Real.log ((2^k:ℕ):ℝ))^(2*A+13) ≤ ((2^k:ℕ):ℝ)^(1/40:ℝ))
    (hQ : (Q:ℝ) ≤ ((2^k:ℕ):ℝ)^(1/2:ℝ)*(Real.log ((2^k:ℕ):ℝ))^(-A-10))
    (lo : cut (2^k) 4 ≤ Q) (hi : Q ≤ (2:ℕ)^k) :
    total (2^k) (fun p q r => |bulk (2^k) (p*q*r) Q|) ≤
      4 * prefixCost k A C * Real.log ((2^k:ℕ):ℝ) := by
  apply (bulk_of_rows (Nat.one_le_pow k 2 (by decide)) lo hi
    (prefixRows_bound hA hC htw hk hL hpower hQ)).trans
  exact le_of_eq (by ring)

end MvPairEight
end
end

/-! ## route08.Parameters -/
section
/-! Endpoint choice and asymptotic comparison with X times the mass of the
three prime windows. No quantitative version of EB01 is used here. -/

noncomputable section
namespace MvPairEight.Mid
open Finset Filter
open scoped Classical

def level (X : ℕ) := ⌊(X:ℝ)^(1/2:ℝ) * (Real.log X)^(-16:ℝ)⌋₊

private theorem log_at_top : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem pow_at_top : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

theorem scales (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ X : ℕ in atTop, (Real.log (X:ℝ))^a ≤ (X:ℝ)^s := by
  have ht := (isLittleO_log_rpow_rpow_atTop a hs).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,
    log_at_top.eventually_ge_atTop 0] with X hh hlog
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlog a),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) s)] using hh

private lemma cut_strict (X : ℕ) : X < (cut X 4 + 1)^4 := by
  by_contra! h
  have h1 : 1 ≤ cut X 4 + 1 := Nat.succ_pos _
  have hself : cut X 4 + 1 ≤ X := calc
    _ = (cut X 4 + 1)^1 := (pow_one _).symm
    _ ≤ (cut X 4 + 1)^4 := Nat.pow_le_pow_right h1 (by decide)
    _ ≤ _ := h
  have hsub : Icc 1 (cut X 4+1) ⊆ (Icc 1 X).filter (fun n => n^4 ≤ X) := by
    intro n hn
    obtain ⟨hl,hr⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hr.trans hself⟩, (Nat.pow_le_pow_left hr 4).trans h⟩
  have ht := card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at ht
  exact Nat.not_succ_le_self _ ht

theorem level_lower : ∀ᶠ X : ℕ in atTop, cut X 4 ≤ level X ∧ level X ≤ (cut X 4)^2 := by
  filter_upwards [eventually_ge_atTop (1:ℕ),log_at_top.eventually_ge_atTop 2,
      scales 16 (by norm_num : (0:ℝ) < 1/4)] with X hX hL hs
  let x := (X:ℝ)
  let l := Real.log x
  let c := cut X 4
  have hx : 0 < x := Nat.cast_pos.mpr hX
  have hl2 : 2 ≤ l := hL
  have hl : 0 < l := by linarith only [hl2]
  have hc := cut_bounds (j:=4) hX
  have hci : c ≤ x ^ (1/4:ℝ) := by
    apply le_of_pow_le_pow_left₀ (show (4 : ℕ) ≠ 0 by decide) (by positivity)
    rw [← Real.rpow_mul_natCast hx.le,show (1/4:ℝ) * ((4:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
    dsimp [x,c]
    exact_mod_cast hc.2
  have hcl : x ^ (1/2:ℝ) ≤ 4 * (c:ℝ)^2 := by
    have hXc := (cut_strict X).le.trans (Nat.pow_le_pow_left
      (show cut X 4 + 1 ≤ 2 * c by dsimp [c]; omega) 4)
    apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by positivity)
    rw [← Real.rpow_mul_natCast hx.le,show (1/2:ℝ) * ((2:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one, show (4 * (c:ℝ)^2)^2 = (2 * (c:ℝ))^4 by ring]
    dsimp [x]
    exact_mod_cast hXc
  have hl4 : 4 ≤ l ^ (16:ℝ) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ l)
      (by norm_num : (2:ℝ) ≤ 16)
    rw [Real.rpow_two] at hh
    exact (by nlinarith only [hl2] : 4 ≤ l ^ 2).trans hh
  change c ≤ ⌊x^(1/2:ℝ) * l^(-16:ℝ)⌋₊ ∧ ⌊x^(1/2:ℝ) * l^(-16:ℝ)⌋₊ ≤ c^2
  rw [Real.rpow_neg hl.le,← div_eq_mul_inv]
  constructor
  · refine Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ?_)
    calc
      _ ≤ x^(1/4:ℝ) * x^(1/4:ℝ) := mul_le_mul hci hs (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  · apply Nat.floor_le_of_le
    rw [div_le_iff₀ (by positivity),Nat.cast_pow]
    refine hcl.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hl4 (sq_nonneg _)

theorem level_le (X : ℕ) (hX : 1 ≤ X) (hc : level X ≤ (cut X 4)^2) : level X ≤ X := by
  have ht := cut_bounds (j:=4) hX
  exact hc.trans ((Nat.pow_le_pow_right ht.1 (by decide : (2:ℕ) ≤ 4)).trans ht.2)

private lemma cost_aux {k : ℕ} {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hL : 1 ≤ Real.log ((2^k:ℕ):ℝ))
    (hmain : (1:ℝ)/64 ≤ Real.log ((2^k:ℕ):ℝ)^3 * H (2^k))
    (hth : 64 * 12 * (192000+512*C) / ε ≤ Real.log ((2^k:ℕ):ℝ)) :
    4 * prefixCost k 6 C * Real.log ((2^k:ℕ):ℝ) ≤ ε * ((2^k:ℕ):ℝ) * H (2^k) := by
  let l := Real.log ((2^k:ℕ):ℝ)
  let x := ((2^k:ℕ):ℝ)
  let U := 192000 + 512*C
  have hl : 0 < l := zero_lt_one.trans_le hL
  have hx : 0 < x := by dsimp [x]; positivity
  have hu : 0 < U := by dsimp [U]; positivity
  have hk : (k:ℝ) + 1 ≤ 3 * l := by
    have hlog : l = (k:ℝ) * Real.log 2 := by
      dsimp [l]; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have hn := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by
      linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    change 1 ≤ l at hL
    linarith only [hlog,hn,hL]
  have hr : 12 * U ≤ ε * l * (1/64) := by
    change 64 * 12 * U / ε ≤ l at hth
    linarith only [(div_le_iff₀ hε).mp hth]
  have hgoal : 12 * U ≤ ε * H (2^k) * l^4 := by
    calc
      _ ≤ ε * l * (l^3 * H (2^k)) := hr.trans (mul_le_mul_of_nonneg_left hmain (by positivity))
      _ = _ := by ring
  change 4 * (((k:ℝ)+1) * (U * x * l ^ (-6:ℝ))) * l ≤ ε * x * H (2^k)
  calc
    _ ≤ 4 * (3 * l * (U * x * l ^ (-6:ℝ))) * l := by gcongr
    _ = (12 * U) * x / l ^ 4 := by
      rw [Real.rpow_neg hl.le, show l ^ (6:ℝ) = l ^ (6:ℕ) by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast l 6]
      field_simp
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      convert mul_le_mul_of_nonneg_right hgoal hx.le using 1
      ring

theorem cost_small (C : ℝ) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, let X := (2:ℕ)^k; 0 < H X ∧ 4 * prefixCost k 6 C * Real.log (X:ℝ) ≤ ε * (X:ℝ) * H X := by
  filter_upwards [pow_at_top.eventually H_lower,
    pow_at_top.eventually (log_at_top.eventually_ge_atTop 1),
    pow_at_top.eventually (log_at_top.eventually_ge_atTop
      (64 * 12 * (192000+512*C) / ε))] with k hmain hL hth
  exact ⟨hmain.1,cost_aux hC hε hL hmain.2 hth⟩

theorem bulk_small (hm : MobInput) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, let X := (2:ℕ)^k; 0 < H X ∧ total X (fun p q r => |bulk X (p*q*r) (level X)|) ≤ ε * (X:ℝ) * H X := by
  obtain ⟨C,hC,htw⟩ := twist_from_mob hm
  filter_upwards [eventually_ge_atTop (100:ℕ),cost_small C hC ε hε,
    pow_at_top.eventually level_lower, pow_at_top.eventually (log_at_top.eventually_ge_atTop 16),
    pow_at_top.eventually (scales (2*6+13) (by norm_num : (0:ℝ) < 1/40))]
    with k hk hcost hlevel hlog hscale
  have hx : 1 ≤ (2:ℕ)^k := one_le_pow₀ (by decide)
  refine ⟨hcost.1, le_trans ?_ hcost.2⟩
  refine bulk_bound (by norm_num : (0:ℝ) < 6) hC htw hk hlog hscale ?_ hlevel.1
    (level_le _ hx hlevel.2)
  rw [show (-6:ℝ)-10 = -16 by norm_num]
  exact Nat.floor_le (by positivity)

end MvPairEight.Mid
end
end

/-! ## route08.Uniform -/
section
noncomputable section
namespace MvPairEight
open Finset Filter TriangleDensity TriangleDensity.Thin
open scoped Classical

private theorem boundB_over_window {N d : ℕ} (hN : Dyadic N) (hd : 0 < d) :
    |B N d| ≤ (N : ℝ) * mean N (Unmark.hit d) := by
  rw [mean_mirror hN, ← mul_div_assoc, mul_div_cancel_left₀ _ hN.pos.ne']
  have hsub : ∀ t ∈ J N d, d * t ∈ ResidueTable.window N := by
    intro t ht
    obtain ⟨_, hlow, hhi⟩ := mem_filter.mp ht
    rw [ResidueTable.window, mem_Icc]
    omega
  have hinj : Set.InjOn (fun t => d * t) (J N d) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  have hpos (m : ℕ) : 0 ≤ primeLog (N - m) * Unmark.hit d m := by
    unfold Unmark.hit
    split <;> simp [primeLog_nonneg]
  let f := fun m => primeLog (N - m) * Unmark.hit d m
  calc
    _ ≤ ∑ t ∈ J N d, |L t * w (N-d*t)| := abs_sum_le_sum_abs _ _
    _ = ∑ m ∈ (J N d).image (fun t => d * t), f m := by
      rw [sum_image hinj]
      refine sum_congr rfl fun t _ => ?_
      have hw : 0 ≤ w (N - d * t) := primeLog_nonneg _
      simp only [abs_mul, L, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hw,
                 f, Unmark.hit, ite_eq_left (dvd_mul_right d t), mul_one]
      rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hsub) (fun m _ _ => hpos m)

private theorem majorant_total {N d : ℕ} {C : ℝ} (hN : Dyadic N)
    (hm : Majorant C 1 N d) : (d : ℝ) * mean N (Unmark.hit d) ≤ C + 1 := by
  obtain ⟨κ, g, _, hκ, _, hdom, htests⟩ := hm
  have hs : Smooth N 1 := by
    refine ⟨le_rfl, Nat.coprime_one_left _, ?_, by simp⟩
    rw [Nat.cast_one]
    exact Real.one_le_rpow hN.one_le (by norm_num)
  have h1 := (abs_le.mp (htests 1 hs)).2
  have hu : Unmark.hit 1 = fun _ => 1 := by funext n; simp [Unmark.hit]
  rw [hu, show Unmark.density 1 = 1 by simp [Unmark.density], mul_one, mul_one] at h1
  have h0 := hdom (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one] at h0
  exact h0.trans ((sub_le_iff_le_add'.mp h1).trans (add_le_add_left hκ 1))

theorem uniform_B : BBound := by
  obtain ⟨C, hC, hmaj⟩ := majorant selberg_input
  have hlim : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (12 : ℕ), hlim.eventually triple_shape,
    hlim.eventually (hmaj 1 zero_lt_one)] with k hk hfar hmajorant
  let N := 2 ^ k
  have hN : Dyadic N := ⟨k, hk, rfl⟩
  intro p hp q hq r hr
  have hz : (p,q,r) ∈ triples N :=
    mem_product.mpr ⟨hp, mem_product.mpr ⟨hq, hr⟩⟩
  have hd : Far N (p*q*r) := (hfar hN).1 _ hz
  have hm := majorant_total hN (hmajorant hN _ hd)
  let d := p*q*r
  calc
    _ ≤ (d : ℝ) * ((N : ℝ) * mean N (Unmark.hit d)) :=
      mul_le_mul_of_nonneg_left (boundB_over_window hN hd.1) (Nat.cast_nonneg _)
    _ = ((d : ℝ) * mean N (Unmark.hit d)) * (N : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg N)

end MvPairEight
end
end

/-! ## route08.GRH -/
section
/-! The one analytic hypothesis in the middle range is exactly the
critical-line input of the Goldbach project. The specialization at H = 1,
t = 0 follows TriangleLogSaving.Dy16.LiouvilleAP (Apache 2.0). -/

namespace MvPairEight.Mid
open Filter

/-- Signature used by the project's LFunction_eq_zero_re input. -/
def CriticalLine : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ), 0 < z.re →
    z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1/2

theorem mob_of_grh (grh : CriticalLine) : MobInput := by
  have hQ : GoldbachQuasiRh.q7f (1/2) := by
    intro q _ χ z _ hz₀ hz₁ hz
    exact (grh q χ z hz₀ hz₁ hz).le
  obtain ⟨C,hC,hM⟩ := GoldbachQuasiRh.q9r (Θ:=1/2) (eps:=1/20)
    le_rfl (by norm_num) hQ (by norm_num)
  refine ⟨C,hC,?_⟩
  intro q X _ hX χ
  have he : GoldbachQuasiRh.q0a (1/2) + 1/20 = (4/5:ℝ) := by norm_num [GoldbachQuasiRh.q0a]
  have hcop (n : ℕ) [Decidable (n.Coprime 1)] :
      (if n.Coprime 1 then (1:ℂ) else 0) = 1 := ite_eq_left (Nat.coprime_one_right n)
  simpa only [hcop, mul_one, Complex.ofReal_zero, zero_mul, Complex.cpow_zero,
    Nat.cast_one, abs_zero, add_zero, he] using hM q 1 X hX χ 0

theorem bulk_small_of_grh (grh : CriticalLine) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, let X := (2:ℕ)^k; 0 < H X ∧
      total X (fun p q r => |bulk X (p*q*r) (level X)|) ≤ ε * (X:ℝ) * H X :=
  bulk_small (mob_of_grh grh) ε hε

end MvPairEight.Mid
end
