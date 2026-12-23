import Conjectures.CenterManuscripts.FujiiCriticalExponent.Squares
import Conjectures.CenterManuscripts.FujiiOriginalFailure.ExplicitFormulaBridge
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Bins

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: DusartBound
-/

noncomputable section

namespace Fujii.DusartBound

open Filter MeasureTheory Real Set
open Fujii.EffectiveSquares (DusartLower599 dusartMinorant primeCount)
open Fujii.ExplicitFormulaBridge (liFromTwo primeCounting_sub_liFromTwo_isBigO)

private lemma hasDerivAt_li {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt liFromTwo (1 / log x) x := by
  have hc (t : ℝ) (ht : 1 < t) : ContinuousAt (fun u => 1 / log u) t :=
    continuousAt_const.div (continuousAt_log (by linarith)) (log_pos ht).ne'
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    exact fun t ht => (hc t (one_lt_two.trans_le ht.1)).continuousWithinAt
  · exact (measurable_const.div measurable_log).stronglyMeasurable.stronglyMeasurableAtFilter
  · exact hc x (one_lt_two.trans_le hx)

private lemma hasDerivAt_minorant {x : ℝ} (hx : 1 < x) :
    HasDerivAt dusartMinorant (1 / log x - 2 / (log x)^3) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hl := (log_pos hx).ne'
  have hlog := hasDerivAt_log hx0
  convert ((hasDerivAt_id x).div hlog hl).add
    ((hasDerivAt_id x).div (hlog.pow 2) (pow_ne_zero _ hl)) using 1
  · rfl
  · simp only [Pi.pow_apply, id_eq]
    field_simp
    ring

private lemma hasDerivAt_thirdTerm {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => t / (log t)^3) ((log x - 3) / (log x)^4) x := by
  have hx0 := (zero_lt_one.trans hx).ne'
  have hl := (log_pos hx).ne'
  convert (hasDerivAt_id x).div ((hasDerivAt_log hx0).pow 3) (pow_ne_zero _ hl) using 1
  · rfl
  · simp only [Pi.pow_apply, id_eq]
    field_simp
    ring

theorem dusartMinorant_monoOn : MonotoneOn dusartMinorant (Ici 599) := by
  have h (x : ℝ) (hx : x ∈ Ici 599) := hasDerivAt_minorant (x := x)
    (lt_of_lt_of_le (by norm_num) hx)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have hx599 : 599 ≤ x := interior_subset hx
  have hl : 2 ≤ log x := by
    have h8 := Real.le_log_of_pow_le (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ)^3 ≤ x by linarith)
    norm_num at h8
    linarith [Real.log_two_gt_d9]
  apply sub_nonneg.mpr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (show 0 ≤ log x by linarith) (show 0 ≤ (log x)^2 - 2 by nlinarith)]

theorem liFromTwo_thirdTerm_lower {x : ℝ} (hx : 2 ≤ x) :
    dusartMinorant x + 2 * (x / (log x)^3) - 20 ≤ liFromTwo x := by
  let g := fun t : ℝ => liFromTwo t - dusartMinorant t - 2 * (t / (log t)^3)
  have hd (t : ℝ) (ht : t ∈ Ici 2) : HasDerivAt g (6 / (log t)^4) t := by
    have ht1 := one_lt_two.trans_le (show 2 ≤ t from ht)
    have hl := (log_pos ht1).ne'
    convert ((hasDerivAt_li ht).sub (hasDerivAt_minorant ht1)).sub
      ((hasDerivAt_thirdTerm ht1).const_mul 2) using 1
    field_simp
    ring
  have hm : MonotoneOn g (Ici 2) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t _ => by positivity)
  have hg := hm (show (2 : ℝ) ∈ Ici 2 by simp) hx hx
  have h2 : (0.69 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hbase : dusartMinorant 2 + 2 * (2 / (log 2)^3) ≤ 20 := calc
    _ ≤ 2 / (0.69 : ℝ) + 2 / 0.69^2 + 2 * (2 / 0.69^3) := by unfold dusartMinorant; gcongr
    _ ≤ _ := by norm_num
  dsimp [g] at hg
  rw [show liFromTwo 2 = 0 by simp [liFromTwo]] at hg
  linarith only [hg, hbase]

private def logPrecision (m : ℕ) : ℕ := if m = 1423 then 512 else 32

private lemma dyadic_log_lower {m q : ℕ} (hm : 0 < m) (hq : 0 < q) :
    (((m ^ q).log2 * 69314718 : ℕ) : ℝ) / ((100000000 * q : ℕ) : ℝ) ≤ log m := by
  let k := (m ^ q).log2
  have hpow : (2 : ℝ) ^ k ≤ (m : ℝ) ^ q := by
    exact_mod_cast Nat.log2_self_le (pow_ne_zero q hm.ne')
  have hlog := Real.le_log_of_pow_le (by norm_num : (0 : ℝ) < 2) hpow
  rw [log_pow] at hlog
  have h2 : (69314718 : ℝ) ≤ log 2 * 100000000 := by linarith [log_two_gt_d9]
  change ((k * 69314718 : ℕ) : ℝ) / _ ≤ _
  push_cast
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    (k : ℝ) * 69314718 ≤ k * (log 2 * 100000000) := by gcongr
    _ = ((k : ℝ) * log 2) * 100000000 := by ring
    _ ≤ ((q : ℝ) * log m) * 100000000 := by gcongr
    _ = _ := by ring

private def endpointCheck (m c : ℕ) : Bool :=
  let q := logPrecision m
  let b := (m ^ q).log2 * 69314718
  let d := 100000000 * q
  decide (0 < b ∧ m * d * (b + d) ≤ c * b^2)

private lemma endpointCheck_sound {m c : ℕ} (hm : 0 < m) (hcheck : endpointCheck m c) :
    dusartMinorant (m : ℝ) ≤ c := by
  let q := logPrecision m
  let b := (m ^ q).log2 * 69314718
  let d := 100000000 * q
  have hq : 0 < q := by dsimp [q, logPrecision]; split <;> decide
  obtain ⟨hb, hnum⟩ : 0 < b ∧ m * d * (b + d) ≤ c * b^2 := of_decide_eq_true hcheck
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  let L := (b : ℝ) / d
  have hL : 0 < L := div_pos hb' hd
  have hlog : L ≤ log m := dyadic_log_lower hm hq
  calc
    dusartMinorant (m : ℝ) ≤ m / L + m / L^2 := by unfold dusartMinorant; gcongr
    _ = ((m : ℝ) * d * (b + d)) / (b : ℝ)^2 := by dsimp [L]; field_simp
    _ ≤ c := (div_le_iff₀ (pow_pos hb' 2)).mpr (by exact_mod_cast hnum)

private def primeBit (n : ℕ) : ℕ := if FiniteRace.fastPrime n then 1 else 0

private lemma count_increment {n : ℕ} (hn : n ≤ 3000000) :
    Nat.primeCounting' (n+1) = Nat.primeCounting' n + primeBit n := by
  simp only [Nat.primeCounting', Nat.count_succ, primeBit, FiniteRace.fastPrime_spec hn]

private def blockMass (n : ℕ) : ℕ → ℕ
  | 0 => primeBit n
  | j+1 => blockMass n j + blockMass (n+2^j) j

private lemma blockMass_spec {n j : ℕ} (hn : n+2^j ≤ 3000001) :
    Nat.primeCounting' (n+2^j) = Nat.primeCounting' n + blockMass n j := by
  induction j generalizing n with
  | zero => simpa only [pow_zero, blockMass] using count_increment (n := n) (by rw [pow_zero] at hn; omega)
  | succ j ih =>
    have hj : 0 < 2^j := Nat.two_pow_pos j
    have he : n+2^(j+1) = (n+2^j)+2^j := by rw [pow_succ]; omega
    rw [he] at hn ⊢
    rw [ih hn, ih (n := n) (by omega), blockMass, Nat.add_assoc]

private def covers (n c : ℕ) : ℕ → Bool
  | 0 => endpointCheck (n+1) (c+primeBit n)
  | j+1 => endpointCheck (n+2^(j+1)) (c+primeBit n) ||
      (covers n c j && covers (n+2^j) (c+blockMass n j) j)

private lemma cover_interval {n m c : ℕ} (h599 : 599 ≤ n) (hn : n ≤ 3000000)
    (hc : Nat.primeCounting' n = c) (hcheck : endpointCheck m (c+primeBit n))
    {x : ℝ} (hx : (n : ℝ) ≤ x) (hxm : x ≤ m) : dusartMinorant x ≤ primeCount x := by
  have hbase : (599 : ℝ) ≤ n := by exact_mod_cast h599
  have hm : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  have hcount : c + primeBit n = Nat.primeCounting n := hc ▸ (count_increment hn).symm
  calc
    dusartMinorant x ≤ dusartMinorant m := dusartMinorant_monoOn (hbase.trans hx) ((hbase.trans hx).trans hxm) hxm
    _ ≤ (c + primeBit n : ℕ) := endpointCheck_sound hm hcheck
    _ ≤ primeCount x := by
      rw [hcount, primeCount]
      exact_mod_cast Nat.monotone_primeCounting (Nat.le_floor hx)

private lemma covers_sound {n c j : ℕ} (h599 : 599 ≤ n) (hn : n+2^j ≤ 3000001)
    (hc : Nat.primeCounting' n = c) (h : covers n c j) {x : ℝ}
    (hx : (n : ℝ) ≤ x) (hx' : x ≤ (n+2^j : ℕ)) : dusartMinorant x ≤ primeCount x := by
  have hn' : n ≤ 3000000 := by have := Nat.two_pow_pos j; omega
  induction j generalizing n c with
  | zero => exact cover_interval h599 hn' hc h hx hx'
  | succ j ih =>
    have hj : 0 < 2^j := Nat.two_pow_pos j
    have he : n+2^(j+1) = (n+2^j)+2^j := by rw [pow_succ]; omega
    rw [he] at hn
    rcases Bool.or_eq_true_iff.mp h with hw | hsplit
    · exact cover_interval h599 hn' hc hw hx hx'
    · obtain ⟨hleft, hright⟩ := Bool.and_eq_true_iff.mp hsplit
      rcases le_total x ((n+2^j : ℕ) : ℝ) with hmid | hmid
      · exact ih h599 (by omega) hc hleft hx hmid (by omega)
      · exact ih (by omega) hn (by rw [blockMass_spec (by omega), hc]) hright hmid (he ▸ hx')
          (by have := Nat.two_pow_pos j; omega)

private theorem count_before_599 : Nat.primeCounting' 599 = 108 := by
  have step (n j c d : ℕ) (h : n + 2^j ≤ 3000001) (hd : c + blockMass n j = d)
      (hc : Nat.primeCounting' n = c) : Nat.primeCounting' (n + 2^j) = d := by
    rw [blockMass_spec h, hc, hd]
  refine step 598 0 108 108 (by decide) (by decide +kernel) ?_
  refine step 596 1 108 108 (by decide) (by decide +kernel) ?_
  refine step 592 2 107 108 (by decide) (by decide +kernel) ?_
  refine step 576 4 105 107 (by decide) (by decide +kernel) ?_
  refine step 512 6 97 105 (by decide) (by decide +kernel) ?_
  refine step 0 9 0 97 (by decide) (by decide +kernel) ?_
  rfl

private def Good (n c m d : ℕ) : Prop :=
  Nat.primeCounting' n = c → Nat.primeCounting' m = d ∧
    ∀ x : ℝ, n ≤ x → x ≤ m → dusartMinorant x ≤ primeCount x

private theorem combine {n c m d k e : ℕ} (p : Good n c m d) (q : Good m d k e) :
    Good n c k e := by
  intro hl
  obtain ⟨hm, hp⟩ := p hl
  obtain ⟨hk, hq⟩ := q hm
  refine ⟨hk, fun x hx hx' ↦ ?_⟩
  rcases le_total x m with h | h
  · exact hp x hx h
  · exact hq x h hx'

private theorem certify (n c j d : ℕ) (h : 599 ≤ n) (hm : n+2^j ≤ 3000001)
    (hv : covers n c j = true) (hd : c + blockMass n j = d) :
    Good n c (n+2^j) d := by
  intro hc
  exact ⟨by rw [blockMass_spec hm, hc, hd], fun _ hx hx' ↦ covers_sound h hm hc hv hx hx'⟩

set_option maxRecDepth 65536 in
private theorem piece0 : Good 599 108 8791 1095 :=
  certify 599 108 13 1095 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece1 : Good 8791 1095 16983 1958 :=
  certify 8791 1095 13 1958 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece2 : Good 16983 1958 25175 2779 :=
  certify 16983 1958 13 2779 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece3 : Good 25175 2779 33367 3574 :=
  certify 25175 2779 13 3574 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece4 : Good 33367 3574 41559 4346 :=
  certify 33367 3574 13 4346 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece5 : Good 41559 4346 49751 5109 :=
  certify 41559 4346 13 5109 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece6 : Good 49751 5109 57943 5868 :=
  certify 49751 5109 13 5868 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece7 : Good 57943 5868 66135 6602 :=
  certify 57943 5868 13 6602 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece8 : Good 66135 6602 74327 7333 :=
  certify 66135 6602 13 7333 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece9 : Good 74327 7333 82519 8066 :=
  certify 74327 7333 13 8066 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece10 : Good 82519 8066 90711 8780 :=
  certify 82519 8066 13 8780 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece11 : Good 90711 8780 98903 9494 :=
  certify 90711 8780 13 9494 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece12 : Good 98903 9494 107095 10206 :=
  certify 98903 9494 13 10206 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece13 : Good 107095 10206 115287 10895 :=
  certify 107095 10206 13 10895 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece14 : Good 115287 10895 123479 11602 :=
  certify 115287 10895 13 11602 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece15 : Good 123479 11602 131671 12297 :=
  certify 123479 11602 13 12297 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece16 : Good 131671 12297 139863 12996 :=
  certify 131671 12297 13 12996 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece17 : Good 139863 12996 148055 13676 :=
  certify 139863 12996 13 13676 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece18 : Good 148055 13676 156247 14376 :=
  certify 148055 13676 13 14376 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece19 : Good 156247 14376 164439 15054 :=
  certify 156247 14376 13 15054 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece20 : Good 164439 15054 172631 15722 :=
  certify 164439 15054 13 15722 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece21 : Good 172631 15722 180823 16407 :=
  certify 172631 15722 13 16407 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece22 : Good 180823 16407 189015 17083 :=
  certify 180823 16407 13 17083 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece23 : Good 189015 17083 197207 17751 :=
  certify 189015 17083 13 17751 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece24 : Good 197207 17751 205399 18413 :=
  certify 197207 17751 13 18413 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece25 : Good 205399 18413 213591 19095 :=
  certify 205399 18413 13 19095 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece26 : Good 213591 19095 221783 19760 :=
  certify 213591 19095 13 19760 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece27 : Good 221783 19760 229975 20435 :=
  certify 221783 19760 13 20435 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece28 : Good 229975 20435 238167 21072 :=
  certify 229975 20435 13 21072 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece29 : Good 238167 21072 246359 21742 :=
  certify 238167 21072 13 21742 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece30 : Good 246359 21742 254551 22400 :=
  certify 246359 21742 13 22400 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece31 : Good 254551 22400 262743 23051 :=
  certify 254551 22400 13 23051 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece32 : Good 262743 23051 270935 23721 :=
  certify 262743 23051 13 23721 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece33 : Good 270935 23721 279127 24368 :=
  certify 270935 23721 13 24368 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece34 : Good 279127 24368 287319 25019 :=
  certify 279127 24368 13 25019 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece35 : Good 287319 25019 295511 25652 :=
  certify 287319 25019 13 25652 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece36 : Good 295511 25652 303703 26300 :=
  certify 295511 25652 13 26300 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece37 : Good 303703 26300 311895 26943 :=
  certify 303703 26300 13 26943 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece38 : Good 311895 26943 320087 27618 :=
  certify 311895 26943 13 27618 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece39 : Good 320087 27618 328279 28270 :=
  certify 320087 27618 13 28270 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece40 : Good 328279 28270 336471 28908 :=
  certify 328279 28270 13 28908 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece41 : Good 336471 28908 344663 29551 :=
  certify 336471 28908 13 29551 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece42 : Good 344663 29551 352855 30204 :=
  certify 344663 29551 13 30204 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece43 : Good 352855 30204 361047 30829 :=
  certify 352855 30204 13 30829 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece44 : Good 361047 30829 369239 31472 :=
  certify 361047 30829 13 31472 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece45 : Good 369239 31472 377431 32099 :=
  certify 369239 31472 13 32099 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece46 : Good 377431 32099 385623 32734 :=
  certify 377431 32099 13 32734 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece47 : Good 385623 32734 393815 33385 :=
  certify 385623 32734 13 33385 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece48 : Good 393815 33385 402007 34001 :=
  certify 393815 33385 13 34001 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece49 : Good 402007 34001 410199 34626 :=
  certify 402007 34001 13 34626 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece50 : Good 410199 34626 418391 35265 :=
  certify 410199 34626 13 35265 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece51 : Good 418391 35265 426583 35889 :=
  certify 418391 35265 13 35889 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece52 : Good 426583 35889 434775 36541 :=
  certify 426583 35889 13 36541 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece53 : Good 434775 36541 442967 37172 :=
  certify 434775 36541 13 37172 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece54 : Good 442967 37172 451159 37807 :=
  certify 442967 37172 13 37807 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece55 : Good 451159 37807 459351 38417 :=
  certify 451159 37807 13 38417 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece56 : Good 459351 38417 467543 39025 :=
  certify 459351 38417 13 39025 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece57 : Good 467543 39025 475735 39679 :=
  certify 467543 39025 13 39679 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece58 : Good 475735 39679 483927 40312 :=
  certify 475735 39679 13 40312 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece59 : Good 483927 40312 492119 40933 :=
  certify 483927 40312 13 40933 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece60 : Good 492119 40933 500311 41563 :=
  certify 492119 40933 13 41563 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece61 : Good 500311 41563 508503 42178 :=
  certify 500311 41563 13 42178 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece62 : Good 508503 42178 516695 42799 :=
  certify 508503 42178 13 42799 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
private theorem piece63 : Good 516695 42799 524887 43427 :=
  certify 516695 42799 13 43427 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem dusartMinorant_le_primeCount_verified {x : ℝ} (hx : 599 ≤ x) (hx' : x ≤ 524887) :
    dusartMinorant x ≤ primeCount x := by
  have h : Good 599 108 524887 43427 :=
    (combine (combine (combine (combine (combine (combine piece0 piece1) (combine piece2 piece3)) (combine (combine piece4 piece5) (combine piece6 piece7))) (combine (combine (combine piece8 piece9) (combine piece10 piece11)) (combine (combine piece12 piece13) (combine piece14 piece15)))) (combine (combine (combine (combine piece16 piece17) (combine piece18 piece19)) (combine (combine piece20 piece21) (combine piece22 piece23))) (combine (combine (combine piece24 piece25) (combine piece26 piece27)) (combine (combine piece28 piece29) (combine piece30 piece31))))) (combine (combine (combine (combine (combine piece32 piece33) (combine piece34 piece35)) (combine (combine piece36 piece37) (combine piece38 piece39))) (combine (combine (combine piece40 piece41) (combine piece42 piece43)) (combine (combine piece44 piece45) (combine piece46 piece47)))) (combine (combine (combine (combine piece48 piece49) (combine piece50 piece51)) (combine (combine piece52 piece53) (combine piece54 piece55))) (combine (combine (combine piece56 piece57) (combine piece58 piece59)) (combine (combine piece60 piece61) (combine piece62 piece63))))))
  exact (h count_before_599).2 x (by norm_num; exact hx) (by norm_num; exact hx')

end Fujii.DusartBound

end
