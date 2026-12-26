import Conjectures.Goldbach.Ogp06SquareMobius.Slices
import Conjectures.Goldbach.Anon06Mobius.Sieve

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Shift.Sieve.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon06Mobius.Sieve.
A general positive multiplicative weight, with the two mean estimates
and a prime-power bound, in place of the specific modular form.
-/
noncomputable section
open Finset Filter
open DeltaTransfer (sift small tri tripos total total_nn partial_le slice logCost logCost_nn cutoff)
open scoped Classical
namespace OGP

def Power (W : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ j : ℕ, W (p^j) ≤ ((j:ℝ)+1)^2

namespace Sieve

variable (W : ℕ → ℝ)
def w (n : ℕ) : ℝ := W n / n
def mass (H : ℕ) (P : Finset ℕ) := ∑ n ∈ sift H P, w W n
def term (p k : ℕ) := W (p^k) * Real.log ((p:ℝ)^k)
variable {W} (hW : Weight W)
include hW

lemma wpos (n : ℕ) : 0 ≤ w W n := div_nonneg (hW.pos n) (Nat.cast_nonneg n)
lemma mass_pos (H : ℕ) (P : Finset ℕ) : 0 ≤ mass W H P :=
  sum_nonneg fun n _ => wpos hW n

lemma wmul {m n : ℕ} (_hm : 0 < m) (_hn : 0 < n) (hc : m.Coprime n) :
    w W (m*n) = w W m * w W n := by
  unfold w
  rw [hW.mul _ _ hc,Nat.cast_mul,div_mul_div_comm]

lemma termpos {p : ℕ} (hp : p.Prime) (k : ℕ) : 0 ≤ term W p k :=
  mul_nonneg (hW.pos _) (Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hp.one_le)))

omit hW in
lemma prime_sum (hd : Power W) (H : ℕ) {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) :
    ∑ p ∈ slice H m k, term W p k ≤
      (8 * Real.log 4 * ((H:ℝ)/m)) * tri k := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  let X := 2 * (H:ℝ) / m / 2^k
  have hs : slice H m k ⊆ Nat.primesLE ⌊X⌋₊ := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    have hpr := (Nat.mem_primesLE.mp hp).2
    refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_,hpr⟩
    have hh : p * 2^k * m ≤ 2*H := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [pow_succ]
      rw [pow_succ' p] at h
      calc
        _ = 2 * (p * 2^l * m) := by ring
        _ ≤ 2 * (p * p^l * m) := by gcongr; exact hpr.two_le
        _ ≤ _ := Nat.mul_le_mul_left _ h
    unfold X
    rw [le_div_iff₀ (by positivity),le_div_iff₀ hm0]
    exact_mod_cast hh
  have hb : ∑ p ∈ slice H m k, Real.log p ≤ Real.log 4 * X := by
    have h := Chebyshev.theta_le_log4_mul_x (x := X) (by unfold X; positivity)
    rw [Chebyshev.theta_eq_sum_primesLE] at h
    exact (sum_le_sum_of_subset_of_nonneg hs fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)).trans h
  calc
    _ ≤ ∑ p ∈ slice H m k, 4*(k:ℝ)^3 * Real.log p := by
      refine sum_le_sum fun p hp => ?_
      have hpr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      rw [term,Real.log_pow,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hpr.one_le))
      refine (mul_le_mul_of_nonneg_right (hd _ hpr k) (Nat.cast_nonneg k)).trans ?_
      have ha := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ k+1)
        (by linarith : (k:ℝ)+1 ≤ 2*k) 2
      exact (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg k)).trans_eq (by ring)
    _ ≤ 4*(k:ℝ)^3 * (Real.log 4 * X) := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by unfold X tri; rw [one_div,inv_pow]; ring

lemma log_sum (hd : Power W) (H : ℕ) (P : Finset ℕ) :
    ∑ n ∈ sift H P, W n * Real.log n ≤ logCost * H * mass W H P := by
  let F := fun n p : ℕ => W n * Real.log ((p:ℝ) ^ n.factorization p)
  have hlog : ∑ n ∈ sift H P, W n * Real.log n =
      ∑ t ∈ (sift H P).sigma Nat.primeFactors, F t.1 t.2 := by
    rw [sum_sigma]; dsimp only
    refine sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hn).1).1; omega
    have hex : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn0
    unfold F
    rw [← Finset.mul_sum,← Real.log_prod _]
    · rw [← hex]
    · exact fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [hlog]
  let e : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, Σ _ : ℕ, ℕ) := fun t =>
    ⟨t.1 / t.2 ^ t.1.factorization t.2,t.1.factorization t.2,t.2⟩
  let T := (sift H P).sigma (fun m => (Icc 1 H).sigma (slice H m))
  let G := fun t : (Σ _ : ℕ, Σ _ : ℕ, ℕ) => W t.1 * term W t.2.2 t.2.1
  have inj : Function.Injective e := by
    have li : Function.LeftInverse (fun t : (Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
        (⟨t.2.2^t.2.1 * t.1,t.2.2⟩ : (Σ _ : ℕ, ℕ))) e := by
      rintro ⟨n,p⟩
      simp only [e,Nat.ordProj_mul_ordCompl_eq_self]
    exact li.injective
  refine le_trans (b := ∑ t ∈ T, G t) (sum_le_sum_of_injOn e inj.injOn ?_ ?_ ?_) ?_
  · intro t ht0
    obtain ⟨⟨n,p⟩,ht,rfl⟩ := mem_image.mp ht0
    obtain ⟨hn,hp⟩ := mem_sigma.mp ht
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hx := (mem_Icc.mp (mem_filter.mp hn).1).2
    obtain ⟨ha,hb⟩ := DeltaTransfer.peel hn hpr
    have ha' := mem_filter.mp ha
    have hc : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (by
      have h : p ∈ n.factorization.support := by simpa using hp
      exact Finsupp.mem_support_iff.mp h)
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨ha'.1,fun r hr => ha'.2 _ (mem_insert_of_mem hr)⟩,
      mem_sigma.mpr ⟨mem_Icc.mpr ⟨hc,hb⟩,mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp hn).1).1 (Nat.dvd_of_mem_primeFactors hp)).trans hx,hpr⟩,?_⟩⟩⟩
    exact (Nat.ordProj_mul_ordCompl_eq_self n p).le.trans hx
  · rintro ⟨n,p⟩ ht
    obtain ⟨hn,hp⟩ := mem_sigma.mp ht
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
    have he := hW.mul _ _
      ((Nat.coprime_ordCompl hpr hn0).pow_left (n.factorization p))
    rw [Nat.ordProj_mul_ordCompl_eq_self] at he
    dsimp only [F,G,e,term]
    rw [he]
    exact le_of_eq (by ring)
  · intro t ht _
    have h := (mem_filter.mp (mem_sigma.mp (mem_sigma.mp ht).2).2).1
    exact mul_nonneg (hW.pos _) (termpos hW (Nat.mem_primesLE.mp h).2 _)
  · unfold T G mass
    rw [sum_sigma,Finset.mul_sum]
    refine sum_le_sum fun m hm => ?_
    have hm' := (mem_Icc.mp (mem_filter.mp hm).1).1
    rw [sum_sigma]
    calc
      _ ≤ ∑ k ∈ Icc 1 H, W m * ((8 * Real.log 4 * ((H:ℝ)/m)) * tri k) := by
        refine sum_le_sum fun k hk => ?_
        dsimp only
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (prime_sum hd H hm' (mem_Icc.mp hk).1) (hW.pos m)
      _ ≤ W m * (8 * Real.log 4 * ((H:ℝ)/m) * total) := by
        rw [← Finset.mul_sum,← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (partial_le _)
          (by positivity)) (hW.pos _)
      _ = _ := by unfold logCost w; ring

lemma mean_by_mass (hd : Power W) {H : ℕ} (hl : 1 ≤ Real.log H) (P : Finset ℕ) :
    ∑ n ∈ sift H P, W n ≤ (1+logCost) * H / Real.log H * mass W H P := by
  have hl0 : 0 < Real.log H := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ hl0,sum_mul]
  calc
    _ ≤ ∑ n ∈ sift H P, ((H:ℝ)*w W n + W n * Real.log n) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hn).1
      have hn' : (0:ℝ) < n := Nat.cast_pos.mpr h1
      have hh : (0:ℝ) < H := Nat.cast_pos.mpr (h1.trans h2)
      have hx := Real.log_le_sub_one_of_pos (div_pos hh hn')
      rw [Real.log_div hh.ne' hn'.ne'] at hx
      unfold w
      rw [mul_div_left_comm]
      linarith only [mul_le_mul_of_nonneg_left hx (hW.pos n), hW.pos n]
    _ = H * mass W H P + ∑ n ∈ sift H P, W n * Real.log n := by
      rw [sum_add_distrib,← Finset.mul_sum]; rfl
    _ ≤ _ := by linarith only [log_sum hW hd H P]

lemma local_weight (hd : Power W) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    w W (p^k) ≤ 8 / (p:ℝ) * tri k := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hpow : (p:ℝ) * 2^k ≤ 2 * (p:ℝ)^k := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [pow_succ,pow_succ]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p) l
    linarith only [mul_le_mul_of_nonneg_right h hp0.le]
  have hval : W (p^k) ≤ 4 * (k:ℝ)^3 := by
    refine (hd _ hp k).trans ?_
    have ht := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ k+1) (by linarith : (k:ℝ)+1 ≤ 2*k) 2
    linarith only [ht,mul_le_mul_of_nonneg_right hk1 (sq_nonneg (k:ℝ))]
  unfold w tri
  rw [Nat.cast_pow,one_div,inv_pow]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hpow (hW.pos (p^k)),
    mul_le_mul_of_nonneg_right hval (by positivity : 0 ≤ (p:ℝ)^k)]

lemma local_factor (hd : Power W) {p : ℕ} (hp : p.Prime) (H : ℕ) :
    ∑ k ∈ range (H+1), w W (p^k) ≤ Real.exp (8 * total * (1 / (p:ℝ))) := by
  rw [sum_range_succ',pow_zero,show w W 1 = 1 by simp [w,hW.one]]
  refine le_trans (b := 8 * total * (1 / (p:ℝ)) + 1) ?_ (Real.add_one_le_exp _)
  refine add_le_add_left ?_ _
  have hx : (∑ i ∈ range H, tri (i+1)) ≤ total := by
    have hh := partial_le (range (H+1))
    rw [sum_range_succ'] at hh
    exact le_trans (le_add_of_nonneg_right (tripos 0)) hh
  refine (sum_le_sum (fun i _ => local_weight hW hd hp (Nat.succ_pos i))).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 8/(p:ℝ))).trans_eq (by ring)

lemma put_one (hd : Power W) (H : ℕ) (P : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    mass W H P ≤ Real.exp (8 * total * (1 / (p:ℝ))) * mass W H (insert p P) := by
  let f (n : ℕ) := (n.factorization p,n / p ^ n.factorization p)
  have hi : Function.Injective f :=
    Function.LeftInverse.injective (g := fun t : ℕ × ℕ => p^t.1*t.2)
      (fun n => Nat.ordProj_mul_ordCompl_eq_self n p)
  refine le_trans (b := ∑ t ∈ range (H+1) ×ˢ sift H (insert p P), w W (p^t.1) * w W t.2)
    (sum_le_sum_of_injOn f hi.injOn ?_ ?_ ?_) ?_
  · intro t ht
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (DeltaTransfer.peel hn hp).2),(DeltaTransfer.peel hn hp).1⟩
  · intro n hn
    have hm := (mem_Icc.mp (mem_filter.mp (DeltaTransfer.peel hn hp).1).1).1
    have hn0 := (mem_Icc.mp (mem_filter.mp hn).1).1
    have he := wmul hW (pow_pos hp.pos (n.factorization p)) hm
      ((Nat.coprime_ordCompl hp (by omega : n ≠ 0)).pow_left _)
    rw [Nat.ordProj_mul_ordCompl_eq_self] at he
    exact he.le
  · exact fun _ _ _ => mul_nonneg (wpos hW _) (wpos hW _)
  · rw [sum_product]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (local_factor hW hd hp H) (mass_pos hW _ _)

lemma put_all (hd : Power W) (H : ℕ) (P Q : Finset ℕ) (hq : ∀ p ∈ Q, p.Prime) :
    mass W H P ≤ Real.exp (8 * total * (∑ p ∈ Q, 1 / (p:ℝ))) * mass W H (Q ∪ P) := by
  induction Q using Finset.induction_on generalizing P with
  | empty => simp
  | @insert p Q hp ih =>
    have hpr := hq p (mem_insert_self _ _)
    have h := ih (insert p P) (fun q hq' => hq _ (mem_insert_of_mem hq'))
    refine (put_one hW hd H P hpr).trans ((mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc,← Real.exp_add, sum_insert hp,mul_add,union_insert,insert_union]

lemma harmonic_upper : ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ,
    ∑ n ∈ Icc 1 N, w W n ≤ B * Real.log (N+1:ℝ) + (∑ n ∈ Icc 1 N, W n)/(N+1:ℝ) := by
  obtain ⟨B,hB,h⟩ := hW.upper
  refine ⟨B,hB,?_⟩
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    have hi : Icc 1 (N+1) = insert (N+1) (Icc 1 N) := by ext; simp; omega
    have hh : N+1 ∉ Icc 1 N := by simp
    have hs : (∑ n ∈ Icc 1 (N+1), W n) ≤ B * (N+1:ℝ) := by
      simpa [show Ioc 0 (N+1) = Icc 1 (N+1) by ext; simp; omega] using h (N+1)
    rw [hi,sum_insert hh] at hs
    have hj := Real.one_sub_inv_le_log_of_pos
      (by positivity : 0 < ((N:ℝ)+1+1)/(N+1:ℝ))
    rw [Real.log_div (by positivity) (by positivity),inv_div] at hj
    have hl : 1 / ((N:ℝ)+1+1) ≤ Real.log ((N:ℝ)+1+1) - Real.log (N+1:ℝ) := by
      refine le_trans (le_of_eq ?_) hj
      field_simp
      ring
    rw [hi,sum_insert hh,sum_insert hh,w,Nat.cast_succ]
    have hk : (W (N+1) + ∑ n ∈ Icc 1 N, W n)/((N:ℝ)+1) ≤
        (W (N+1) + ∑ n ∈ Icc 1 N, W n)/((N:ℝ)+1+1) + B * (1 / ((N:ℝ)+1+1)) := by
      field_simp
      linarith only [hs]
    rw [add_div] at hk
    linarith only [hk,ih,mul_le_mul_of_nonneg_left hl hB.le]

lemma upper_square : ∃ B : ℝ, 0 < B ∧ ∀ H : ℕ, 1 ≤ Real.log H →
    ∑ n ∈ Icc 1 (H*H), w W n ≤ B * Real.log H := by
  obtain ⟨B,hB,h⟩ := harmonic_upper hW
  obtain ⟨C,hC,h'⟩ := hW.upper
  refine ⟨3*B+C,by positivity,?_⟩
  intro H hl
  have hp : 1 < (H:ℝ) := (Real.log_pos_iff (Nat.cast_nonneg H)).mp (by linarith)
  have h1 : (H:ℝ)^2+1 ≤ 2 * H^2 := by nlinarith
  have hb := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hb
  have hx : Real.log (((H*H:ℕ):ℝ)+1) ≤ 3*Real.log H := by
    push_cast at *
    rw [← sq]
    linarith only [hl,hb,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hy : (∑ n ∈ Icc 1 (H*H), W n)/(((H*H:ℕ):ℝ)+1) ≤ C := by
    rw [div_le_iff₀ (by positivity),show Icc 1 (H*H) = Ioc 0 (H*H) by ext; simp; omega]
    exact (h' _).trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
  refine (h _).trans ?_
  linarith only [hy,mul_le_mul_of_nonneg_left hx hB.le,mul_le_mul_of_nonneg_left hl hC.le]

lemma pack {H : ℕ} (hl : 1 ≤ Real.log H) :
    (∑ n ∈ Icc 1 (cutoff H), w W n) * mass W H (small H) ≤
    ∑ n ∈ Icc 1 (H*H), w W n := by
  have hh : (0:ℝ) < H := by linarith [(Real.log_pos_iff (Nat.cast_nonneg H)).mp (by linarith : 0 < Real.log H)]
  have hy : cutoff H ≤ H := by
    apply Nat.floor_le_of_le
    exact (Real.exp_le_exp.mpr (by simpa using
      (Real.rpow_le_rpow_of_exponent_le hl (show (1/2:ℝ) ≤ 1 by norm_num)))).trans_eq
       (Real.exp_log hh)
  have hc (n m : ℕ) (hn : n ∈ Icc 1 (cutoff H)) (hm : m ∈ sift H (small H)) :
      n.Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hpn hpm
    have he := (Nat.le_of_dvd (mem_Icc.mp hn).1 hpn).trans (mem_Icc.mp hn).2
    exact (mem_filter.mp hm).2 p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,he⟩,hp⟩) hpm
  unfold mass
  rw [sum_mul_sum]
  rw [← sum_product']
  refine sum_le_sum_of_injOn (fun t : ℕ × ℕ => t.1*t.2) ?_ ?_ ?_ (fun n _ _ => wpos hW n)
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc',hd⟩ := mem_product.mp hcd
    change a*b = c*d at heq
    have h : a = c := Nat.dvd_antisymm
      ((hc a d ha hd).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a b : a ∣ c*d))
      ((hc c b hc' hb).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right c d : c ∣ a*b))
    subst c
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (mem_Icc.mp ha).1 heq)
  · intro t ht
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨ha1,ha2⟩ := mem_Icc.mp ha
    obtain ⟨hb1,hb2⟩ := mem_Icc.mp (mem_filter.mp hb).1
    exact mem_Icc.mpr ⟨Nat.mul_pos ha1 hb1,Nat.mul_le_mul (ha2.trans hy) hb2⟩
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    exact (wmul hW (mem_Icc.mp ha).1 (mem_Icc.mp (mem_filter.mp hb).1).1 (hc a b ha hb)).symm.le

lemma rough : ∃ B : ℝ, 0 < B ∧ ∀ᶠ H : ℕ in atTop,
    mass W H (small H) ≤ B * (Real.log H)^(1/2:ℝ) := by
  obtain ⟨C,hC,hu⟩ := upper_square hW
  obtain ⟨c,hc,hl⟩ := hW.lower
  change ∀ᶠ X : ℕ in atTop, c * Real.log X ≤ ∑ n ∈ Icc 1 X, w W n at hl
  have lim : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim' : Tendsto (fun H : ℕ => (Real.log H) ^ (1/2:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp lim
  have limY : Tendsto cutoff atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp lim')
  refine ⟨2*C/c,by positivity,?_⟩
  filter_upwards [lim.eventually_ge_atTop 1,lim'.eventually_ge_atTop 2,limY.eventually hl]
    with H hH hx hy
  let x := Real.log H ^ (1/2:ℝ)
  have hx2 : 2 ≤ x := hx
  have hx0 : 0 < x := by linarith
  have hx' : x*x = Real.log H := by
    unfold x
    rw [← Real.rpow_add (by linarith : 0 < Real.log H)]
    norm_num
  have hex : Real.exp x < (cutoff H:ℝ) + 1 := Nat.lt_floor_add_one _
  have hxle : x/2 ≤ Real.log (cutoff H) := by
    have hh : 0 < (cutoff H:ℝ) := by linarith [Real.add_one_le_exp x]
    have ht := Real.log_le_log (Real.exp_pos x) (show Real.exp x ≤ 2*cutoff H by
      linarith [Real.add_one_le_exp x])
    rw [Real.log_exp,Real.log_mul (by norm_num) hh.ne'] at ht
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hb := (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hxle hc.le).trans hy) (mass_pos hW H (small H))).trans
    ((pack hW hH).trans (hu H hH))
  rw [← hx'] at hb
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < c * (x/2))).mp
  refine hb.trans_eq ?_
  change C * (x*x) = c * (x/2) * (2*C/c*x)
  field_simp

end Sieve
end OGP
