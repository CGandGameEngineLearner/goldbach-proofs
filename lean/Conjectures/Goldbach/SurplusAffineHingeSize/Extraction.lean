import Conjectures.Goldbach.SurplusAffineHingeSize.ExtractionBounds
import Conjectures.Goldbach.SurplusAffineHingeSize.KernelBound
import Conjectures.Goldbach.SurplusAffineHingeSize.ExceptionalEuler

/- The largest prime q of a retained row is larger than its repeated
   factor n / rad(n). Hence it occurs once. The location then equals
   log(rad(n)) / log N, independently of how n was split. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace SASH
namespace Extraction
open Rankin

set_option maxHeartbeats 2500000 in
lemma list_bound (l : List ℕ) (q : ℕ) (h : ∀ p ∈ l, p ≤ q) : l.prod ≤ q^l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (h p (by simp)) (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

set_option maxHeartbeats 2500000 in
lemma largest_log {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime)
    (hmax : ∀ p ∈ (m*q).primeFactors, p ≤ q) :
    Real.log ((m*q:ℕ):ℝ) ≤ (1 + (m.primeFactorsList.length:ℝ)) * Real.log q := by
  have hsub : m.primeFactors ⊆ (m*q).primeFactors := by
    rw [Nat.primeFactors_mul (by omega) hq.ne_zero]
    exact subset_union_left
  have hlist := list_bound m.primeFactorsList q (fun p hp =>
    hmax p (hsub (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)))
  rw [Nat.prod_primeFactorsList (show m ≠ 0 by omega)] at hlist
  have hmq : m*q ≤ q^(m.primeFactorsList.length+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ hlist
  have hpos : (0:ℝ) < ((m*q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hm hq.pos
  have hh := Real.log_le_log hpos
    (show ((m*q:ℕ):ℝ) ≤ (q:ℝ)^(m.primeFactorsList.length+1) by exact_mod_cast hmq)
  rw [Real.log_pow] at hh
  push_cast at hh ⊢
  linarith

set_option maxHeartbeats 2500000 in
lemma factor_set {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime) :
    (m*q).primeFactors = insert q m.primeFactors := by
  rw [Nat.primeFactors_mul (by omega) hq.ne_zero,hq.primeFactors]
  ext p
  simp

set_option maxHeartbeats 2500000 in
lemma no_repeat {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime)
    (h : ((m*q:ℕ):ℝ) / rad (m*q) < q) : ¬q ∣ m := by
  intro hd
  have hq' : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩
  have hrad : rad (m*q) = rad m := by
    unfold rad
    rw [factor_set hm hq,insert_eq_of_mem hq']
  obtain ⟨hr0,hr⟩ := rad_bounds (show m ≠ 0 by omega)
  rw [hrad,div_lt_iff₀ hr0,Nat.cast_mul,mul_comm] at h
  exact not_lt.mpr (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg q)) h

set_option maxHeartbeats 2500000 in
lemma log_location {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime) (hd : ¬q ∣ m) (N : ℕ) :
    location N m q = Real.log (rad (m*q)) / Real.log N := by
  have hq' : q ∉ m.primeFactors := fun h => hd (Nat.mem_primeFactors.mp h).2.1
  have hp (p : ℕ) (h : p ∈ (m*q).primeFactors) : (p:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp h).1.ne_zero
  rw [rad,Real.log_prod hp,factor_set hm hq,sum_insert hq',add_div,sum_div]
  rfl

set_option maxHeartbeats 2500000 in
lemma location_close {m q g N : ℕ} (hm : 1 ≤ m) (hq : q.Prime) (hd : ¬q ∣ m)
    (hN : Ready N) (hg : 1 ≤ g) (hg' : (g:ℝ) ≤ Real.sqrt N)
    (hn : m*q ∈ rows N g) (hrep : ((m*q:ℕ):ℝ) / rad (m*q) ≤ (Real.log N)^40) :
    |location N m q - (1 - lx N g)| ≤ width N := by
  obtain ⟨_,hl,hu⟩ := row_log hN hg hg' hn
  have hn0 := Nat.mul_pos hm hq.pos
  have hn0' : (0:ℝ) < ((m*q:ℕ):ℝ) := by exact_mod_cast hn0
  obtain ⟨hr0,hr⟩ := rad_bounds hn0.ne'
  have hL := zero_lt_one.trans_le hN.2.1
  have hr' := Real.log_le_log (by positivity) hrep
  rw [Real.log_div hn0'.ne' hr0.ne',Real.log_pow] at hr'
  norm_num only [Nat.cast_ofNat] at hr'
  have hw : width N * Real.log N = (Real.log N)^(0.02:ℝ) := by
    rw [width,show (0.02:ℝ) = -0.98 + 1 by norm_num, Real.rpow_add hL,Real.rpow_one]
  have hid : (location N m q - (1 - lx N g)) * Real.log N =
      Real.log (rad (m*q)) + Real.log g - Real.log N := by
    rw [log_location hm hq hd,lx,sub_mul,sub_mul,div_mul_cancel₀ _ hL.ne',
      div_mul_cancel₀ _ hL.ne']
    ring
  apply le_of_mul_le_mul_right _ hL
  rw [← abs_of_pos hL,← abs_mul,abs_of_pos hL,hid,hw]
  have hh := Real.log_le_log hr0 hr
  exact abs_le.mpr ⟨by linarith [hN.2.2.2,Real.log_nonneg hN.2.1],
    by linarith [hN.2.2.2,Real.log_nonneg hN.2.1]⟩

end Extraction
open Extraction Rankin

set_option maxHeartbeats 2500000 in
theorem extract : ∀ᶠ N : ℕ in atTop, ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ Real.sqrt N →
    ∀ n ∈ rows N g, n ∉ bad (N/g) → ∃ m ∈ Icc 1 N, ∃ q ∈ box N g m,
      n = m*q ∧ ¬q ∣ m ∧ |location N m q - (1 - lx N g)| ≤ width N := by
  filter_upwards [ready] with N hN
  intro g hg hg' n hn hgood
  have hi := (mem_filter.mp hn).1
  have hn1 := (mem_Icc.mp hi).1
  have hrep : (n:ℝ) / rad n ≤ (Real.log (N/g:ℕ))^40 := by
    by_contra! h
    exact hgood (mem_filter.mpr ⟨hi,Or.inl h⟩)
  have hex : ∃ p ∈ n.primeFactors,
      Real.exp (Real.sqrt (Real.log (N/g:ℕ))) < (p:ℝ) := by
    by_contra! h
    exact hgood (mem_filter.mpr ⟨hi,Or.inr h⟩)
  obtain ⟨p,hp,hbig⟩ := hex
  have hne : n.primeFactors.Nonempty := ⟨p,hp⟩
  let q := n.primeFactors.max' hne
  have hq : q ∈ n.primeFactors := max'_mem _ _
  have hmax : ∀ r ∈ n.primeFactors, r ≤ q := fun r hr => le_max' _ r hr
  have hgN : 0 < N/g := hn1.trans (mem_Icc.mp hi).2
  have hlog := Real.log_le_log (show (0:ℝ) < (N/g:ℕ) by exact_mod_cast hgN)
    (Nat.cast_le.mpr (Nat.div_le_self N g))
  have hrep' := hrep.trans (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 40)
  have hlt : (n:ℝ)/rad n < q :=
    (hrep'.trans (prime_threshold hN hg hg')).trans_lt
      (hbig.trans_le (Nat.cast_le.mpr (hmax p hp)))
  obtain ⟨hqp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨m,hmq⟩ := hd
  rw [mul_comm] at hmq
  have hm : 1 ≤ m := Nat.pos_of_mul_pos_right (hmq ▸ hn1 : 0 < m*q)
  have hmN : m ≤ N := (Nat.le_mul_of_pos_right m hqp.pos).trans
    (hmq ▸ (mem_Icc.mp hi).2.trans (Nat.div_le_self N g))
  rw [hmq] at hlt hrep' hn hmax
  have hnd := no_repeat hm hqp hlt
  have hrow := row_log hN hg hg' hn
  obtain ⟨_,hcut,_,hf⟩ := mem_filter.mp hn
  rw [← mul_assoc] at hcut hf
  refine ⟨m,mem_Icc.mpr ⟨hm,hmN⟩,q,?_,hmq,hnd,location_close hm hqp hnd hN hg hg' hn hrep'⟩
  have hqu : q ≤ N/(g*m) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos hg hm)).mpr (by rw [mul_comm]; exact hcut.le)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hqp.pos,hqu⟩,hqp,hcut,hf,hrow.1.trans
    (largest_log hm hqp hmax)⟩

end SASH
