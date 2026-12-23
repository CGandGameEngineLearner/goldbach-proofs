import Conjectures.CenterManuscripts.FujiiOriginalFailure.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: FiniteRace, Certificate, Abel, SmoothingWeights, Deficit
-/

section
namespace Fujii
namespace FiniteRace

private def wheel : ℕ := 2153953061734645058997800559842582320119368037223572479692622391252235477063111815011213088633324374984892751565414547629666687565735656985823982315192754984030327280552225157154567270113696816757102816543036324757518967865393545350834568058445596551901459663138830008607258429269868569545922555655938854919538189809666602978129826111396844874615503841345699446736862149162972468058349316074573443039077775643737657281052038782346684427450048334008770149875279965487511827586582847932243663969431625603093732619776440083812585997695359515881653098675722538950637289265499858473289759839760657150981463709128623152847858990704125793111742073739972496582405000865963614368058269495751666086773096986831086173265970754275314925059305948666664365340083840000

set_option maxRecDepth 65536 in
private theorem wheel_dvd_factorial : wheel ∣ Nat.factorial 1732 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem dvd_wheel {d : ℕ} (hd : 1 ≤ d) (h : d ≤ 1732) : d ∣ wheel := by
  have hcheck : (List.range 1732).all (fun j => wheel % (j+1) == 0) = true := by decide +kernel
  obtain ⟨j, rfl⟩ : ∃ j, d = j+1 := ⟨d-1, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  exact of_decide_eq_true (List.all_eq_true.mp hcheck j (List.mem_range.mpr (by omega)))

def primeCore (n : ℕ) : Bool :=
  if n ≤ 1732 then decide n.Prime else n.gcd wheel == 1

theorem primeCore_spec {n : ℕ} (hn : n ≤ 3000000) : primeCore n = true ↔ n.Prime := by
  unfold primeCore
  split_ifs with hs
  · simp
  · simp only [beq_iff_eq]
    change n.Coprime wheel ↔ n.Prime
    constructor
    · intro hc
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
      have hlim : n.minFac ≤ 1732 := by
        by_contra! hbad
        have h' : 1733 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hbad 2
        omega
      have hdiv := Nat.dvd_gcd (Nat.minFac_dvd n) (dvd_wheel (Nat.minFac_pos n) hlim)
      rw [show n.gcd wheel = 1 from hc, Nat.dvd_one] at hdiv
      have := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
      omega
    · intro hp
      apply hp.coprime_iff_not_dvd.mpr
      exact fun h => hs (hp.dvd_factorial.mp (h.trans wheel_dvd_factorial))

private def smallWheel : ℕ := 219060189739591200

private lemma dvd_smallWheel {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 42) : d ∣ smallWheel := by
  have hs : (List.range 42).all (fun i => smallWheel % (i+1) == 0) = true := by decide +kernel
  obtain ⟨j, rfl⟩ : ∃ j, d = j+1 := ⟨d-1, by omega⟩
  exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true (List.all_eq_true.mp hs j (List.mem_range.mpr (by omega))))

def fastPrime (n : ℕ) : Bool :=
  if 42 < n ∧ n ≤ 1732 then n.gcd smallWheel == 1 else primeCore n

theorem fastPrime_spec {n : ℕ} (hn : n ≤ 3000000) : fastPrime n = true ↔ n.Prime := by
  unfold fastPrime
  split_ifs with hs
  · simp only [beq_iff_eq]
    change n.Coprime smallWheel ↔ n.Prime
    constructor
    · intro hc
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
      have hlim : n.minFac ≤ 42 := by
        by_contra! hbad
        have := Nat.pow_le_pow_left (show 43 ≤ n.minFac by omega) 2
        omega
      have hdiv := Nat.dvd_gcd (Nat.minFac_dvd n) (dvd_smallWheel (Nat.minFac_pos n) hlim)
      rw [show n.gcd smallWheel = 1 from hc, Nat.dvd_one] at hdiv
      have := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
      omega
    · intro hp
      have hw : smallWheel ∣ Nat.factorial 42 := by decide +kernel
      exact hp.coprime_iff_not_dvd.mpr fun h => hs.1.not_ge (hp.dvd_factorial.mp (h.trans hw))
  · exact primeCore_spec hn

def step (n : ℕ) : ℤ :=
  if n.Prime then (if n % 4 = 3 then 1 else if n % 4 = 1 then -1 else 0) else 0

def fastStep (n : ℕ) : ℤ :=
  if n % 2 == 0 then 0 else if fastPrime n then (if n % 4 == 3 then 1 else -1) else 0

theorem fastStep_spec {n : ℕ} (hn : n ≤ 3000000) : fastStep n = step n := by
  simp only [fastStep, step, beq_iff_eq, fastPrime_spec hn]
  split_ifs <;> first | rfl | omega

def before (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, step k

def delta (n : ℕ) : ℤ := before (n+1)

@[simp] theorem before_zero : before 0 = 0 := by simp [before]
theorem before_succ (n : ℕ) : before (n+1) = before n + step n := Finset.sum_range_succ ..

theorem step_cast (n : ℕ) : (step n : ℝ) = -Fujii.primeCoeff n := by
  rcases le_or_gt n 2 with hn | hn
  · interval_cases n <;> norm_num [step, Fujii.primeCoeff]
  · simp only [step, Fujii.primeCoeff, hn, and_true, ZMod.χ₄_nat_eq_if_mod_four]
    by_cases hp : n.Prime
    · have hodd := hp.odd_of_ne_two (by omega)
      have hm : n % 4 = 1 ∨ n % 4 = 3 := by obtain ⟨k,hk⟩ := hodd; omega
      have h2 : n % 2 ≠ 0 := by obtain ⟨k,hk⟩ := hodd; omega
      rcases hm with hm | hm <;> simp [hp, hm, h2]
    · simp [hp]

end FiniteRace
end Fujii

end

section
namespace Fujii.FiniteRace

def debtBefore (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, (1 - delta k).toNat

theorem debtBefore_succ (n : ℕ) : debtBefore (n+1) = debtBefore n + (1 - delta n).toNat :=
  Finset.sum_range_succ ..

def scan (lb : ℤ) (n : ℕ) (d : ℤ) (cost : ℕ) : ℕ → Option (ℤ × ℕ)
  | 0 => some (d, cost)
  | k+1 =>
    let next := d + fastStep n
    if lb ≤ next then scan lb (n+1) next (cost + (1-next).toNat) k else none

def Segment (lo hi : ℕ) (d e lb : ℤ) (cost : ℕ) : Prop :=
  before lo = d → before hi = e ∧
    (∀ n, lo ≤ n → n < hi → lb ≤ delta n) ∧ debtBefore hi = debtBefore lo + cost

private theorem scan_sound (lb : ℤ) (k n : ℕ) (d e : ℤ) (cost total : ℕ)
    (hr : n+k ≤ 3000001) (hd : before n = d) (hs : scan lb n d cost k = some (e,total)) :
    before (n+k) = e ∧ (∀ i, n ≤ i → i < n+k → lb ≤ delta i) ∧
    debtBefore (n+k) + cost = debtBefore n + total := by
  induction k generalizing n d cost with
  | zero =>
    simp only [scan, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl,rfl⟩ := hs
    simp [hd]
    omega
  | succ k ih =>
    have hx : d + fastStep n = before (n+1) := by rw [fastStep_spec (by omega), before_succ, hd]
    simp only [scan, hx] at hs
    split_ifs at hs with h
    obtain ⟨he, hl, hc⟩ := ih (n+1) _ _ (by omega) rfl hs
    have heq : n+(k+1) = n+1+k := by omega
    rw [heq]
    refine ⟨he, ?_, ?_⟩
    · intro i hni hin
      rcases eq_or_lt_of_le hni with rfl | hi
      · exact h
      · exact hl _ (by omega) hin
    · rw [debtBefore_succ] at hc
      change debtBefore (n+1+k) + (cost + (1-delta n).toNat) = _ at hc
      omega

theorem segment_of_scan {lo hi : ℕ} {d e lb : ℤ} {cost : ℕ}
    (hlo : lo ≤ hi) (hhi : hi ≤ 3000001)
    (hs : scan lb lo d 0 (hi-lo) = some (e,cost)) : Segment lo hi d e lb cost := by
  intro hd
  have h := scan_sound lb (hi-lo) lo d e 0 cost (by omega) hd hs
  simpa [Nat.add_sub_of_le hlo] using h

theorem segment_join {lo mid hi : ℕ} {d e f lb : ℤ} {u v : ℕ}
    (h : Segment lo mid d e lb u) (k : Segment mid hi e f lb v) :
    Segment lo hi d f lb (u+v) := by
  intro hd
  obtain ⟨he, hL, hC⟩ := h hd
  obtain ⟨hf, kL, kC⟩ := k he
  refine ⟨hf, ?_, by omega⟩
  intro n h1 h2
  by_cases h3 : n < mid
  · exact hL n h1 h3
  · exact kL n (by omega) h2

end Fujii.FiniteRace

end

noncomputable section
open Finset
namespace Fujii.FiniteRace

def binMass (w : ℕ → ℝ) (n : ℕ) := w n - w (n+1)

def massBefore (w : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, (delta j : ℝ) * binMass w j

theorem massBefore_succ (w : ℕ → ℝ) (n : ℕ) :
    massBefore w (n+1) = massBefore w n + (delta n : ℝ) * binMass w n := sum_range_succ ..

theorem abel_prefix (w : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, primeCoeff n * w n = -(massBefore w N + (before N : ℝ) * w N) := by
  induction N with
  | zero => simp [massBefore]
  | succ N ih =>
    rw [sum_range_succ, ih, massBefore_succ]
    simp only [binMass, delta, before_succ, Int.cast_add, step_cast]
    ring

theorem mass_segment (w : ℕ → ℝ) {l h : ℕ} {d : ℝ} (hlh : l ≤ h)
    (hw : ∀ n, 0 ≤ binMass w n) (hd : ∀ n, l ≤ n → n < h → d ≤ (delta n : ℝ)) :
    massBefore w l + d * (w l - w h) ≤ massBefore w h := by
  induction h, hlh using Nat.le_induction with
  | base => simp
  | succ h hl ih =>
    have hprev := ih (fun n hn hn' => hd n hn (by omega))
    have hnew := mul_le_mul_of_nonneg_right (hd h hl (by omega)) (hw h)
    rw [massBefore_succ]
    unfold binMass at hnew ⊢
    linarith

end Fujii.FiniteRace

end

noncomputable section
open Finset Set
namespace Fujii
open FiniteRace

def expWeight (a X : ℝ) (n : ℕ) : ℝ := expKernel a (n / X)

theorem expWeight_pos (a X : ℝ) (n : ℕ) : 0 < expWeight a X n := Real.exp_pos _

theorem expWeight_bin_nonneg {a X : ℝ} (ha : 0 ≤ a) (hX : 0 < X) (n : ℕ) :
    0 ≤ binMass (expWeight a X) n := by
  apply sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg _))
  apply Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hX.le) _ ha
  exact div_le_div_of_nonneg_right (by push_cast; linarith) hX.le

private theorem expKernel_derivative {a X t : ℝ} (ht : 0 < t) (hX : 0 < X) :
    HasDerivAt (fun u : ℝ => expKernel a (u/X))
      (-(a/t) * ((t/X)^a * Real.exp (-((t/X)^a)))) t := by
  have h := ((((hasDerivAt_id t).div_const X).rpow_const (p := a) (Or.inl (div_pos ht hX).ne')).neg.exp)
  convert h using 1 <;> try rfl
  dsimp
  rw [Real.rpow_sub_one (div_pos ht hX).ne']
  field_simp

theorem expWeight_bin_le {a X : ℝ} (ha : 0 ≤ a) (hX : 0 < X) (n : ℕ) (hn : 0 < n) :
    binMass (expWeight a X) n ≤ a / (2*n) := by
  let f : ℝ → ℝ := fun t => expKernel a (t / X)
  let f' : ℝ → ℝ := fun t => -(a/t) * ((t/X)^a * Real.exp (-((t/X)^a)))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlt : (n : ℝ) < (n+1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
  have hD (t : ℝ) (ht : t ∈ Icc (n:ℝ) (↑(n+1:ℕ))) : HasDerivAt f (f' t) t :=
    expKernel_derivative (lt_of_lt_of_le hn' ht.1) hX
  obtain ⟨t, hmem, hval⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => hD t (Ioo_subset_Icc_self ht))
  let z : ℝ := (t / X)^a
  have hz : 0 ≤ z := Real.rpow_nonneg (div_nonneg (hn'.trans hmem.1).le hX.le) _
  have hpeak : z * Real.exp (-z) ≤ 1/2 := by
    have h1 : z ≤ Real.exp (z-1) := by linarith [Real.add_one_le_exp (z-1)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-z)).le
    rw [← Real.exp_add, show z-1 + -z = -1 by ring] at h2
    have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    exact h2.trans (by simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) he)
  have hcoef : a/t ≤ a/(n:ℝ) := div_le_div_of_nonneg_left ha hn' hmem.1.le
  have h := mul_le_mul hcoef hpeak (mul_nonneg hz (Real.exp_pos _).le) (by positivity)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, div_one] at hval
  change -(a/t) * (z * Real.exp (-z)) = f ((n:ℝ)+1) - f n at hval
  change f n - f (↑(n+1:ℕ)) ≤ _
  push_cast
  convert (show f n - f ((n:ℝ)+1) ≤ a/n * (1/2) by linarith) using 1; ring

theorem expWeight_tail_le {a X C : ℝ} (ha : 1 ≤ a) (hX : 0 < X) {N : ℕ} (hN : 0 < N)
    (hslope : C * N ≤ a * ((N:ℝ)/X)^a) (k : ℕ) :
    expWeight a X (k+N) ≤ expWeight a X N * Real.exp (-C)^k := by
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  let v : ℝ := (k:ℝ)/N
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hfac : (↑(k+N) : ℝ)/X = (1+v)*((N:ℝ)/X) := by dsimp [v]; push_cast; field_simp; ring
  have hconv := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ v) ha
  have hpow : 0 ≤ ((N:ℝ)/X)^a := Real.rpow_nonneg (by positivity) _
  have hscaled := mul_le_mul_of_nonneg_right hconv hpow
  have hs := mul_le_mul_of_nonneg_right hslope hv
  have heq : C*(N:ℝ)*v = C*(k:ℝ) := by dsimp [v]; field_simp
  rw [heq] at hs
  have hgap : ((N:ℝ)/X)^a + C*(k:ℝ) ≤ (↑(k+N)/X)^a := by
    rw [hfac, Real.mul_rpow (by linarith : 0 ≤ 1+v) (by positivity)]
    linarith only [hscaled, hs]
  unfold expWeight expKernel
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hgap])

theorem expRace_le_of_tail {a X r : ℝ} {N : ℕ} (hr : 0 ≤ r) (hr' : r < 1)
    (ht : ∀ k, expWeight a X (k+N) ≤ expWeight a X N * r^k) :
    expRace a X ≤ -(massBefore (expWeight a X) N + (before N : ℝ) * expWeight a X N)
      + expWeight a X N / (1-r) := by
  let f : ℕ → ℝ := fun n => primeCoeff n * expWeight a X n
  have hsum := (summable_geometric_of_lt_one hr hr').mul_left (expWeight a X N)
  have hmajor k : ‖f (k+N)‖ ≤ expWeight a X N * r^k := by
    rw [Real.norm_eq_abs, show f (k+N) = primeCoeff (k+N) * expWeight a X (k+N) from rfl,
      abs_mul, abs_of_pos (expWeight_pos ..)]
    exact (mul_le_of_le_one_left (expWeight_pos ..).le (abs_primeCoeff_le _)).trans (ht k)
  have hs := hsum.of_norm_bounded hmajor
  have hf : Summable f := (summable_nat_add_iff N).mp hs
  have htail := hs.tsum_le_tsum (fun k => (le_abs_self _).trans (hmajor k)) hsum
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr', ← div_eq_mul_inv] at htail
  change ∑' n, f n ≤ _
  rw [← hf.sum_add_tsum_nat_add N]
  exact add_le_add (abel_prefix (expWeight a X) N).le htail

end Fujii

end

noncomputable section
namespace Fujii.FiniteRace

theorem mass_segment_debt (w : ℕ → ℝ) {l h : ℕ} {B : ℝ} (hlh : l ≤ h)
    (hw : ∀ j, 0 ≤ binMass w j) (hb : ∀ j, l ≤ j → j < h → binMass w j ≤ B) :
    massBefore w l + (w l-w h) - ((debtBefore h : ℝ) - debtBefore l)*B ≤ massBefore w h := by
  induction h, hlh using Nat.le_induction with
  | base => simp
  | succ h hl ih =>
    have prev := ih (fun n hn hn' => hb n hn (by omega))
    let debt := (1 - delta h).toNat
    have hd : (1:ℝ) - delta h ≤ (debt:ℝ) := by
      have hi : (1:ℤ) - delta h ≤ (debt:ℤ) := Int.self_le_toNat _
      exact_mod_cast hi
    have p := mul_le_mul_of_nonneg_right hd (hw h)
    have q := mul_le_mul_of_nonneg_left (hb h hl (by omega)) (Nat.cast_nonneg (α:=ℝ) debt)
    rw [massBefore_succ, debtBefore_succ, Nat.cast_add]
    change _ + _ - ((_ + (debt:ℝ)) - _) * B ≤ _
    unfold binMass at p q ⊢
    linarith only [prev,p,q]

end Fujii.FiniteRace

end
