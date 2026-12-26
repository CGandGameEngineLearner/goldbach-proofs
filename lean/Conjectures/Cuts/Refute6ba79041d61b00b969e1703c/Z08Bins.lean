import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z02Source
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z01Events
import Mathlib
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z07Reciprocal
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z03Mang

section PartBins
noncomputable section
namespace Endpoint
open Finset

def bins := Icc 500 2500
def isBin (B : ℝ) (i u : ℕ) : Prop := B^i ≤ (u:ℝ) ∧ (u:ℝ) < B^(i+1)

instance (B : ℝ) (i u : ℕ) : Decidable (isBin B i u) := by
  unfold isBin;infer_instance

lemma find_bin {B : ℝ} (hb : 2 ≤ B) {u l m k : ℕ} (hl0 : ⌊B^l⌋₊ < u) (hl1 : 1 ≤ l)
    (hh0 : (u:ℝ)^2 ≤ B^k) (hk : k < (m+1)*2) :
    ∃ i ∈ Icc l m, isBin B i u ∧ ∀ j, isBin B j u → j = i := by
  have hb1 : 1 ≤ B := by linarith
  have hp : 0 < B := by linarith
  have hl : B^l < (u:ℝ) := (Nat.floor_lt (by positivity)).mp hl0
  have hh : (u:ℝ) < B^(m+1) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
      rw [← pow_mul]
      exact lt_of_le_of_lt hh0 (pow_lt_pow_right₀ (by linarith) hk))
  have he : ∃ i : ℕ, (u:ℝ) < B^(i+1) := ⟨m,hh⟩
  let i := Nat.find he
  have hi : (u:ℝ) < B^(i+1) := Nat.find_spec he
  have hmin : l ≤ i := by
    by_contra! h
    exact hl.not_ge (hi.le.trans (pow_le_pow_right₀ hb1 h))
  have hmax : i ≤ m := Nat.find_min' he hh
  have hb0 : B^i ≤ (u:ℝ) := by
    by_contra! h
    have hz : i - 1 + 1 = i := by omega
    exact Nat.find_min he (show i - 1 < i by omega) (by rw [hz];exact h)
  refine ⟨i,mem_Icc.mpr ⟨hmin,hmax⟩,⟨hb0,hi⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  exact le_antisymm (le_of_not_gt fun h => hi.not_ge ((pow_le_pow_right₀ hb1 h).trans hj))
    (Nat.find_min' he hj')

def tile (B : ℝ) (i : ℕ) : Finset ℕ :=
  (Icc 1 ⌊B^5001⌋₊).filter (isBin B i)

lemma tile_subset (B : ℝ) (i : ℕ) : tile B i ⊆ Icc 1 ⌊B^5001⌋₊ :=
  filter_subset _ _

lemma tile_bound {B : ℝ} {i u : ℕ} (h : u ∈ tile B i) :
    B^i ≤ (u:ℝ) ∧ (u:ℝ) ≤ B^i*B :=
  ⟨(mem_filter.mp h).2.1, by rw [← pow_succ]; exact (mem_filter.mp h).2.2.le⟩

lemma Window.symmbound {B : ℝ} {s : Finset ℕ} (w : Window B s)
    {u v : ℕ} (he : u*v ∈ s) (huv : u ≤ v) : (u:ℝ)^2 ≤ B^5001 := by
  have hw := (w.bounds _ he).2
  rw [Nat.cast_mul] at hw
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr huv) (Nat.cast_nonneg u)).trans hw

lemma bin_sum {B : ℝ} {s : Finset ℕ} (w : Window B s)
    (F : ℕ → ℕ → ℂ)
    (hn : ∀ u v, F u v ≠ 0 → u*v ∈ s ∧ u ≤ v ∧ ⌊B^500⌋₊ < u) :
    (∑ u ∈ Icc 1 ⌊B^5001⌋₊, ∑ v ∈ Icc 1 ⌊B^5001⌋₊, F u v) =
    ∑ i ∈ bins, ∑ u ∈ tile B i, ∑ v ∈ Icc 1 ⌊B^5001⌋₊, F u v := by
  simp only [tile, sum_filter]
  rw [sum_comm (s := bins)]
  refine sum_congr rfl fun u hu => ?_
  by_cases hz : (∑ v ∈ Icc 1 ⌊B^5001⌋₊, F u v) = 0
  · simp [hz]
  obtain ⟨v, hv, hf⟩ := exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨h1,h2,h3⟩ := hn u v hf
  have hp := w.pos
  obtain ⟨i,hi,hit,uniq⟩ := find_bin w.two
    h3 (by decide) (w.symmbound h1 h2) (show 5001 < (2500+1)*2 by decide)
  change i ∈ bins at hi
  rw [sum_eq_single_of_mem i hi (fun j _ hne =>
    ite_eq_right (fun h => hne (uniq j h))), ite_eq_left hit]

lemma bil_half (N : ℕ) (s : Finset ℕ) (a d : ℕ → ℂ) (z : ℕ → ℂ) :
    bil N s a d z =
    (∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N, a u * d v * (if side true u v ∧ u*v ∈ s then z (u*v) else 0)) +
    (∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N, d u * a v * (if side false u v ∧ u*v ∈ s then z (u*v) else 0)) := by
  conv_rhs => rhs;rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rcases le_or_gt u v with huv|huv
  · simp [side, huv, not_lt.mpr huv]
  · simp [side, huv, not_le.mpr huv, Nat.mul_comm v u, mul_comm (d v)]

end Endpoint
end
end PartBins

section PartDivisors
/- SPDX-License-Identifier: Apache-2.0
Selected lemmas adapted from the public goldbach-proofs library,
Conjectures.Cuts.Task31e1f893f221331ee19710f3. Only the sections used below are included.
The namespace and dependencies have been changed. -/

namespace Endpoint
section Mod_DivisorBound

open Finset Real

namespace PSScratch.DivisorBound

noncomputable section

theorem card_divisors_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η := by


  let B : ℝ := 1 + 1 / (η * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [show 0 ≤ 1 / (η * Real.log 2) by positivity]
  have hBpos : 0 < B := by linarith
  let P : ℕ := ⌈(2 : ℝ) ^ (1 / η)⌉₊ + 1
  let C : ℝ := B ^ P
  refine ⟨C, by dsimp [C]; positivity, ?_⟩

  have hprime_fac : ∀ (p a : ℕ), p.Prime →
      ((a + 1 : ℕ) : ℝ) ≤ (if p < P then B else 1) * ((p ^ a : ℕ) : ℝ) ^ η := by
    intro p a hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hpow_eq : ((p ^ a : ℕ) : ℝ) ^ η = ((p : ℝ) ^ η) ^ a := by
      rw [Nat.cast_pow, ← Real.rpow_natCast ((p : ℝ) ^ η) a, ← Real.rpow_mul (by positivity),
        mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [hpow_eq]
    split_ifs with hlt
    ·
      have h2p : (2 : ℝ) ^ η ≤ (p : ℝ) ^ η := Real.rpow_le_rpow (by norm_num) hp2 hη.le
      have h2η : 1 + η * Real.log 2 ≤ (2 : ℝ) ^ η := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2) η]
        linarith [Real.add_one_le_exp (η * Real.log 2)]
      have h1 : 1 + (a : ℝ) * (η * Real.log 2) ≤ ((2 : ℝ) ^ η) ^ a := by
        calc
          1 + (a : ℝ) * (η * Real.log 2) ≤ (1 + η * Real.log 2) ^ a :=
            one_add_mul_le_pow (by linarith [show 0 < η * Real.log 2 by positivity]) a
          _ ≤ ((2 : ℝ) ^ η) ^ a := pow_le_pow_left₀ (by positivity) h2η a
      have h2 : ((2 : ℝ) ^ η) ^ a ≤ ((p : ℝ) ^ η) ^ a := pow_le_pow_left₀ (by positivity) h2p a
      have h3 : ((a + 1 : ℕ) : ℝ) ≤ B * (1 + (a : ℝ) * (η * Real.log 2)) := by
        push_cast; dsimp [B]
        have hpos : 0 < η * Real.log 2 := by positivity
        have hmul : (1 / (η * Real.log 2)) * ((a : ℝ) * (η * Real.log 2)) = (a : ℝ) := by
          field_simp [hpos.ne']
        nlinarith [show 0 ≤ (1 : ℝ) / (η * Real.log 2) by positivity,
          show 0 ≤ (a : ℝ) * (η * Real.log 2) by positivity]
      exact h3.trans (mul_le_mul_of_nonneg_left (h1.trans h2) hBpos.le)
    ·
      rw [one_mul]
      have hpP : (2 : ℝ) ^ (1 / η) ≤ (p : ℝ) := by
        have h1 : (⌈(2 : ℝ) ^ (1 / η)⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show ⌈(2 : ℝ) ^ (1 / η)⌉₊ ≤ p by omega)
        exact (Nat.le_ceil _).trans h1
      have hp2η : (2 : ℝ) ≤ (p : ℝ) ^ η := by
        calc
          (2 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ η := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ η := Real.rpow_le_rpow (by positivity) hpP hη.le
      have ha2 : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
        have hnat : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
          intro n
          induction n with
          | zero => norm_num
          | succ k ih =>
            calc k + 1 + 1 ≤ 2 ^ k + 2 ^ k :=
                  Nat.add_le_add ih (Nat.one_le_pow k 2 (by norm_num))
              _ = 2 ^ (k + 1) := by ring
        exact_mod_cast hnat a
      exact ha2.trans (pow_le_pow_left₀ (by norm_num) hp2η a)

  have hstrong : ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ (∏ p ∈ n.primeFactors.filter (· < P), B) * (n : ℝ) ^ η := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn1
      rcases eq_or_lt_of_le hn1 with rfl | hgt1
      · simp
      ·
        let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpdvd : p ∣ n := Nat.minFac_dvd n
        let a := n.factorization p
        have ha_pos : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpdvd
        let m := n / p ^ a
        have hpa_dvd : p ^ a ∣ n := Nat.ordProj_dvd n p
        have hnm : p ^ a * m = n := Nat.mul_div_cancel' hpa_dvd
        have hm1 : 1 ≤ m := by
          have : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpa_dvd) (pow_pos hp.pos a)
          omega
        have hmlt : m < n := by
          have h1 : 2 ≤ p ^ a := by
            calc 2 ≤ p := hp.two_le
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_pos
          nlinarith
        have hcop : Nat.Coprime (p ^ a) m := by
          refine Nat.Coprime.pow_left a ?_
          rw [hp.coprime_iff_not_dvd]
          intro hpm
          have hpa1 : p ^ (a + 1) ∣ n := by
            rw [← hnm, pow_succ]
            exact mul_dvd_mul_left (p ^ a) hpm
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpa1
          omega
        have hcard_mul : n.divisors.card = (p ^ a).divisors.card * m.divisors.card := by
          rw [← hnm]
          exact (Nat.Coprime.card_divisors_mul hcop)
        have hpa_card : (p ^ a).divisors.card = a + 1 := by
          rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
        have hpf_eq : n.primeFactors = insert p m.primeFactors := by
          rw [← hnm, Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) (by omega),
            Nat.primeFactors_pow p (by omega), hp.primeFactors]
          simp
        have hp_not_m : p ∉ m.primeFactors := by
          rw [Nat.mem_primeFactors]
          intro h
          have hcop1 : Nat.Coprime p m := Nat.Coprime.coprime_dvd_left (dvd_pow_self p (by omega)) hcop
          exact absurd (hp.coprime_iff_not_dvd.mp hcop1 h.2.1) (by trivial)
        have hprod_eq : (∏ q ∈ n.primeFactors.filter (· < P), B) =
            (if p < P then B else 1) * (∏ q ∈ m.primeFactors.filter (· < P), B) := by
          rw [hpf_eq, Finset.filter_insert]
          split_ifs with hlt
          · rw [Finset.prod_insert (by simp [hp_not_m])]
          · rw [one_mul]
        have hfac := hprime_fac p a hp
        have hih := ih m hmlt hm1
        have hnrpow : (n : ℝ) ^ η = ((p ^ a : ℕ) : ℝ) ^ η * (m : ℝ) ^ η := by
          rw [← hnm, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
        rw [hcard_mul, hpa_card, Nat.cast_mul, hprod_eq, hnrpow]
        calc
          ((a + 1 : ℕ) : ℝ) * (m.divisors.card : ℝ)
            ≤ ((if p < P then B else 1) * ((p ^ a : ℕ) : ℝ) ^ η) *
                ((∏ q ∈ m.primeFactors.filter (· < P), B) * (m : ℝ) ^ η) :=
              mul_le_mul hfac hih (Nat.cast_nonneg _) (by split_ifs <;> positivity)
          _ = _ := by ring
  intro n hn1
  refine (hstrong n hn1).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hsub : n.primeFactors.filter (· < P) ⊆ Finset.range P := by
    intro q hq; exact Finset.mem_range.mpr (Finset.mem_filter.mp hq).2
  calc
    ∏ _q ∈ n.primeFactors.filter (· < P), B = B ^ (n.primeFactors.filter (· < P)).card := by simp
    _ ≤ B ^ (Finset.range P).card := pow_le_pow_right₀ hB1 (Finset.card_le_card hsub)
    _ = C := by simp [C]

end
end PSScratch.DivisorBound
end Mod_DivisorBound

end Endpoint
end PartDivisors

section PartTypeTwo
noncomputable section
namespace Endpoint
open Finset
open scoped ArithmeticFunction.Moebius

variable {B X C : ℝ} {s : Finset ℕ}

lemma half_sum (w : Window B s) (f : Frequency B X)
    (hC : 1 ≤ C) (a d : ℕ → ℂ) (b : Bool)
    (ha : ∀ n ∈ Icc 1 ⌊B^5001⌋₊, ‖a n‖ ≤ C*B)
    (hd : ∀ n ∈ Icc 1 ⌊B^5001⌋₊, ‖d n‖ ≤ C*B)
    (hs : ∀ u, a u ≠ 0 → ⌊B^500⌋₊ < u) :
    ‖∑ u ∈ Icc 1 ⌊B^5001⌋₊, ∑ v ∈ Icc 1 ⌊B^5001⌋₊, a u * d v * hit s b X u v‖ ≤
      4002 * vdcC * C^2 * B^4900 := by
  have hn (u v : ℕ) (h : a u * d v * hit s b X u v ≠ 0) :
      u * v ∈ s ∧ u ≤ v ∧ ⌊B^500⌋₊ < u := by
    have hh := (mul_ne_zero_iff.mp h)
    have ha' := hs u (mul_ne_zero_iff.mp hh.1).1
    have hf : side b u v ∧ u*v ∈ s := by
      by_contra hc
      exact hh.2 (ite_eq_right hc)
    exact ⟨hf.2,side_ge hf.1, ha'⟩
  rw [bin_sum w _ hn]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ bins, 2 * vdcC * C^2 * B^4900 := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hil,hiu⟩ := mem_Icc.mp hi
      exact two_slice w f hC a d b ha hd (pow_le_pow_right₀ w.one hil)
        (pow_le_pow_right₀ w.one hiu) _ (tile_subset _ _) fun _ h => tile_bound h
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,show bins.card = 2001 by simp [bins]]
      push_cast;ring

lemma type_two (w : Window B s) (f : Frequency B X)
    (hC : 1 ≤ C) (a d : ℕ → ℂ)
    (ha : ∀ n ∈ Icc 1 ⌊B^5001⌋₊, ‖a n‖ ≤ C*B)
    (hd : ∀ n ∈ Icc 1 ⌊B^5001⌋₊, ‖d n‖ ≤ C*B)
    (hs : ∀ u, a u ≠ 0 → ⌊B^500⌋₊ < u) (ht : ∀ u, d u ≠ 0 → ⌊B^500⌋₊ < u) :
    ‖bil ⌊B^5001⌋₊ s a d (phase X)‖ ≤ 8004 * vdcC * C^2 * B^4900 := by
  rw [bil_half]
  exact (norm_add_le _ _).trans ((add_le_add (half_sum w f hC a d true ha hd hs)
    (half_sum w f hC d a false hd ha ht)).trans_eq (by ring))

lemma tau_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ B : ℝ, 2 ≤ B →
    ∀ n ∈ Icc 1 ⌊B^5001⌋₊, (n.divisors.card:ℝ) ≤ C*B := by
  obtain ⟨C,hC,h⟩ := PSScratch.DivisorBound.card_divisors_le_rpow
    (show (0:ℝ) < 1 / 5001 by norm_num)
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro B hB n hn
  have hb : 0 < B := by linarith
  obtain ⟨ha,hb'⟩ := mem_Icc.mp hn
  have hi : (n:ℝ) ≤ B^5001 := (Nat.le_floor_iff (by positivity)).mp hb'
  refine (h n ha).trans (mul_le_mul (le_max_right _ _) ?_ (by positivity) (by positivity))
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hi (show (0:ℝ) ≤ 1/5001 by norm_num)).trans_eq
    (by rw [← Real.rpow_natCast_mul hb.le];norm_num)

lemma exponential_modes :
    ∃ C : ℝ, 0 < C ∧ ∀ (B X : ℝ) (s : Finset ℕ), Window B s → Frequency B X →
     ‖∑ d ∈ s, (μ d:ℂ) * phase X d‖ ≤ C * B^4900 ∧
     ‖∑ d ∈ s, phase X d‖ ≤ C * B^4900 := by
  obtain ⟨C,hC,ht⟩ := tau_bound
  have hvc : 0 < vdcC := by linarith [vdcC_ge]
  have hc : 0 < C := by linarith
  refine ⟨8004*vdcC*C^2 + 5002*C*vdcC + vdcC, by positivity,?_⟩
  intro B X s w f
  have hb := w.pos
  have hCB : 1 ≤ C * B := one_le_mul_of_one_le_of_one_le hC w.one
  have htd := ht B w.two
  constructor
  · rw [split_mobius w.subset w.lt]
    let W := ⌊B^500⌋₊
    have h2 := type_two w f hC (high W) (high W * zetaA : ArithmeticFunction ℂ)
      (fun n _ => (high_norm _ _).trans hCB)
      (fun n hn => (conv_norm (high_norm W) zetaA_norm n).trans (htd n hn))
      (fun u hu => lt_of_not_ge fun h => hu (high_eq h)) (fun _ h => high_support h)
    have h1 := type_one w f hC (low W * low W : ArithmeticFunction ℂ)
      (fun n hn => (conv_norm (low_norm W) (low_norm W) n).trans (htd n hn)) (by
        intro u hu
        have hh := Nat.cast_le (α:=ℝ) |>.mpr (low_support hu)
        rw [Nat.cast_pow] at hh
        exact hh.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
          (show 0 ≤ B^500 by positivity)) 2).trans_eq (by ring)))
    exact (norm_sub_le _ _).trans ((add_le_add h2 h1).trans (by
      linarith only [show 0 ≤ vdcC * B^4900 by positivity]))
  · exact (unweighted w f).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity))

end Endpoint
end
end PartTypeTwo

section PartMangBound
noncomputable section
namespace Endpoint
open Finset
open scoped ArithmeticFunction.vonMangoldt

variable {B X C : ℝ} {s : Finset ℕ}

private lemma low_z_sum (w : Window B s) (f : Frequency B X) :
    ‖∑ n ∈ s, (low ⌊B^500⌋₊ * zetaA) n * phase X n‖ ≤
      5002 * vdcC * B^4900 := by
  rw [conv_bil w.subset]
  simpa only [mul_one] using type_one w f (C:=1) le_rfl (low ⌊B^500⌋₊)
    (fun n _ => (low_norm _ _).trans (by simpa using w.one))
    (fun n hn => by
      have h : n ≤ ⌊B^500⌋₊ := le_of_not_gt (fun h => hn (low_eq h))
      have h' := w.pos
      exact ((Nat.le_floor_iff (by positivity)).mp h).trans (pow_le_pow_right₀ w.one (by decide)))

private lemma lnHills (w : Window B s) : Hills s (fun n => Real.log n) := by
  intro i hi j _ k _ h _
  refine (min_le_left _ _).trans (Real.log_le_log ?_ ?_)
  · exact_mod_cast w.npos hi
  · exact_mod_cast h

private lemma low_log_sum (w : Window B s) (f : Frequency B X) :
    ‖∑ n ∈ s, (Real.log n:ℂ) * ((low ⌊B^500⌋₊ * zetaA) n * phase X n)‖ ≤
      (5001*5002)*vdcC * B^4901 := by
  have hB := w.pos
  have hv : 0 < vdcC := by linarith [vdcC_ge]
  apply (abelC (C:=5002*vdcC*B^4900) (by positivity) (fun _ w => low_z_sum w f) s w
    (fun n => Real.log n) (5001*B) (by positivity)
      (fun n hn => ⟨Real.log_natCast_nonneg _,log_scale w.two (w.bounds _ hn).2⟩)
      (lnHills w)).trans_eq
  ring

private lemma log_low_bil (w : Window B s) (f : Frequency B X) :
    ‖bil ⌊B^5001⌋₊ s (logLow ⌊B^500⌋₊) zetaA (phase X)‖ ≤
      5002 * 5001 * vdcC * B^4900 := by
  have hb := w.pos
  refine type_one w f (by norm_num) _ ?_ ?_
  · intro n h
    change ‖low _ n * (Real.log n:ℂ)‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact (mul_le_of_le_one_left (Real.log_natCast_nonneg n) (low_norm ..)).trans
      (log_scale w.two ((Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp h).2))
  · intro n hn
    have h : n ≤ ⌊B^500⌋₊ := le_of_not_gt fun hh => hn (by simp [logLow,low_eq hh])
    exact ((Nat.le_floor_iff (by positivity)).mp h).trans (pow_le_pow_right₀ w.one (by decide))

def Tau (C B : ℝ) := ∀ n ∈ Icc 1 ⌊B^5001⌋₊, (n.divisors.card:ℝ) ≤ C*B

private lemma short_bil (w : Window B s) (f : Frequency B X)
    (hc : 1 ≤ C) (ht : Tau C B) :
    ‖bil ⌊B^5001⌋₊ s (low ⌊B^500⌋₊ * lamS ⌊B^500⌋₊ : ArithmeticFunction ℂ) zetaA (phase X)‖ ≤
      5002 * (5001*C*B) * vdcC * B^4900 := by
  have hb := w.pos
  have hc' : 1 ≤ 5001*C*B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hc) w.one
  refine type_one w f hc' _ ?_ ?_
  · intro n hn
    have hl := log_scale w.two ((Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hn).2)
    exact (small_lam_bound ..).trans ((mul_le_mul (ht _ hn) hl (Real.log_natCast_nonneg _)
      (by have : 0 < C := by linarith
          positivity)).trans_eq (by ring))
  · intro u hu
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (small_lam_support hu)
    rw [Nat.cast_pow] at hh
    exact hh.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
      (show 0 ≤ B^500 by positivity)) 2).trans_eq (by ring))

private lemma long_bil (w : Window B s) (f : Frequency B X)
    (hc : 1 ≤ C) (ht : Tau C B) :
    ‖bil ⌊B^5001⌋₊ s (lamL ⌊B^500⌋₊) (high ⌊B^500⌋₊ * zetaA : ArithmeticFunction ℂ) (phase X)‖ ≤
      8004 * vdcC * (5001+C)^2 * B^4900 := by
  have hb := w.pos
  refine type_two w f (by linarith) _ _ ?_ ?_ ?_ (fun _ h => high_support h)
  · intro n hn
    have hl := log_scale w.two ((Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hn).2)
    exact (lam_bounds ..).2.trans (hl.trans (by gcongr; linarith))
  · intro n hn
    exact (conv_norm (high_norm _) zetaA_norm n).trans ((ht _ hn).trans (by gcongr; linarith))
  · exact fun n hn => lt_of_not_ge (fun h => hn (lamL_zero h))

theorem mang_mode :
    ∃ C : ℝ, 0 < C ∧ ∀ {B X : ℝ} {s : Finset ℕ}, Window B s → Frequency B X →
      ‖∑ n ∈ s, (Λ n:ℂ) * phase X n‖ ≤ C * B^4901 := by
  obtain ⟨C,hC,h⟩ := tau_bound
  have hv : 0 < vdcC := by linarith [vdcC_ge]
  have hc : 0 < C := by linarith
  refine ⟨(5001*5002)*vdcC + 5002*5001*vdcC + 5002*(5001*C)*vdcC +
    8004*vdcC*(5001+C)^2,by positivity,?_⟩
  intro B X s w f
  have hb := w.pos
  rw [lam_identity w.subset w.lt]
  have ha := h B w.two
  have hle : B^4900 ≤ B^4901 := pow_le_pow_right₀ w.one (by decide)
  refine (norm_add_le ..).trans ((add_le_add
    ((norm_sub_le ..).trans (add_le_add
      ((norm_sub_le ..).trans (add_le_add (low_log_sum w f) ((log_low_bil w f).trans
        (mul_le_mul_of_nonneg_left hle (by positivity)))))
      (short_bil w f hC ha)))
    ((long_bil w f hC ha).trans (mul_le_mul_of_nonneg_left hle (by positivity)))).trans_eq ?_)
  ring

end Endpoint
end
end PartMangBound
