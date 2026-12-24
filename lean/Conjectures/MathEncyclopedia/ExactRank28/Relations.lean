import Mathlib
import Conjectures.MathEncyclopedia.ExactRank28.Engine
import Conjectures.MathEncyclopedia.ExactRank28.Factors

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/

-- Elkies28.Rel.Arith
section
namespace Elkies28.Rel

set_option maxHeartbeats 400000 in
theorem blt_false {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  by_contra hc
  have h' : Nat.blt a b = true := by rw [Nat.blt_eq]; omega
  rw [h] at h'
  exact Bool.false_ne_true h'

set_option maxHeartbeats 400000 in
theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hc
  have h' : Nat.ble a b = true := by rw [Nat.ble_eq]; omega
  rw [h] at h'
  exact Bool.false_ne_true h'

set_option maxHeartbeats 400000 in
theorem beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro hab
  have h' : Nat.beq a b = true := by rw [Nat.beq_eq]; exact hab
  rw [h] at h'
  exact Bool.false_ne_true h'

set_option maxHeartbeats 400000 in
theorem allLt_spec {f : ℕ → Bool} : ∀ {n : ℕ}, allLt f n = true → ∀ i < n, f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    rw [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact allLt_spec h.2 i hlt
    · exact h.1

set_option maxHeartbeats 400000 in
theorem allLt_eq_false {f : ℕ → Bool} {n : ℕ} (h : allLt f n = false) : ∃ i < n, f i = false := by
  induction n with
  | zero => exact absurd h (by simp [allLt])
  | succ n ih =>
    rw [allLt, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · exact ⟨n, Nat.lt_succ_self n, h⟩
    · obtain ⟨i, hi, hf⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hf⟩

set_option maxHeartbeats 400000 in
theorem prime_of_trialOK {p : ℕ} (hp : p < 2116) (h : trialOK p = true) : p.Prime := by
  rw [trialOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hm46 : m < 46 := by
    by_contra hc
    have := Nat.mul_le_mul (not_lt.mp hc) (not_lt.mp hc)
    omega
  have h3 := allLt_spec h m hm46
  rw [Bool.or_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.blt_eq, Bool.not_eq_true'] at h3
  rcases h3 with h1 | h1 | h1
  · omega
  · exact absurd hmm (not_le.mpr h1)
  · exact beq_false h1 (Nat.mod_eq_zero_of_dvd hdvd)

set_option maxHeartbeats 400000 in
theorem smallMaskOK_true : smallMaskOK = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem QbigOK_true : QbigOK = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem dvd_Qbig {q : ℕ} (hq : q.Prime) (hlt : q < 1151) : q ∣ Qbig := by
  have h0 := QbigOK_true
  rw [QbigOK] at h0
  have h := allLt_spec h0 q hlt
  rw [Bool.or_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  rcases h with h | h | h
  · exact absurd hq.two_le (by omega)
  · exact Nat.dvd_of_mod_eq_zero h
  · exfalso
    rw [hasDiv, Bool.not_eq_true'] at h
    obtain ⟨d, _, hf⟩ := allLt_eq_false h
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false'] at hf
    obtain ⟨hd2, hdq, hdvd⟩ := hf
    have hd2' := blt_false hd2
    have hdq' := ble_false hdq
    rw [Nat.beq_eq] at hdvd
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hdvd) with h1 | h1 <;> omega

set_option maxHeartbeats 400000 in
theorem prime_of_primeOK {p : ℕ} (h : primeOK p = true) : p.Prime ∧ p < 1324801 := by
  rw [primeOK] at h
  cases hlt : Nat.blt p 2048
  · rw [hlt, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨hb, hg⟩ := h
    have hp2048 := blt_false hlt
    refine ⟨?_, hb⟩
    rw [Nat.prime_def_le_sqrt]
    refine ⟨by omega, fun m hm2 hms hdvd => ?_⟩
    have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
    have hm : m < 1151 := by
      by_contra hc
      have := Nat.mul_le_mul (not_lt.mp hc) (not_lt.mp hc)
      omega
    have hq : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
    have hqm : Nat.minFac m ≤ m := Nat.minFac_le (by omega)
    have hqQ : Nat.minFac m ∣ Qbig := dvd_Qbig hq (by omega)
    have hqp : Nat.minFac m ∣ p := (Nat.minFac_dvd m).trans hdvd
    have hq1 : Nat.minFac m ∣ 1 := by
      have := Nat.dvd_gcd hqp hqQ
      rwa [show Nat.gcd p Qbig = 1 from hg] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp hq1)
  · rw [hlt, Bool.cond_true] at h
    rw [Nat.blt_eq] at hlt
    have h0 := smallMaskOK_true
    rw [smallMaskOK] at h0
    have h1 := allLt_spec h0 p hlt
    rw [h, Bool.not_true, Bool.false_or] at h1
    exact ⟨prime_of_trialOK (by omega) h1, by omega⟩

set_option maxHeartbeats 400000 in
theorem prodPow_ne_zero {L : List (ℕ × ℕ)} (hp : ∀ x ∈ L, x.1.Prime) :
    (L.map fun x => x.1 ^ x.2).prod ≠ 0 := by
  apply List.prod_ne_zero
  intro h0
  obtain ⟨z, hz, hz0⟩ := List.mem_map.mp h0
  exact (pow_ne_zero _ (hp z hz).ne_zero) hz0

set_option maxHeartbeats 400000 in
theorem prime_dvd_prodPow {L : List (ℕ × ℕ)} (hp : ∀ x ∈ L, x.1.Prime) {q : ℕ} (hq : q.Prime)
    (h : q ∣ (L.map fun x => x.1 ^ x.2).prod) : q ∈ L.map (·.1) := by
  induction L with
  | nil =>
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at h
    exact absurd h hq.ne_one
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons] at h
    rw [List.map_cons]
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · have hx : x.1.Prime := hp x (List.mem_cons.mpr (Or.inl rfl))
      exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hx).mp (hq.dvd_of_dvd_pow h)))
    · exact List.mem_cons_of_mem _ (ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)) h)

set_option maxHeartbeats 400000 in
theorem padicValNat_prodPow {L : List (ℕ × ℕ)} (hp : ∀ x ∈ L, x.1.Prime)
    (hnd : (L.map (·.1)).Nodup) :
    ∀ x ∈ L, multiplicity x.1 (L.map fun x => x.1 ^ x.2).prod = x.2 := by
  induction L with
  | nil => intro x hx; exact absurd hx (List.not_mem_nil)
  | cons y L ih =>
    intro x hx
    have hy : y.1.Prime := hp y (List.mem_cons.mpr (Or.inl rfl))
    have hL : ∀ z ∈ L, z.1.Prime := fun z hz => hp z (List.mem_cons_of_mem _ hz)
    rw [List.map_cons, List.nodup_cons] at hnd
    have hpos := prodPow_ne_zero hL
    have hypow : y.1 ^ y.2 ≠ 0 := pow_ne_zero _ hy.ne_zero
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hx with hxy | hxL
    · subst hxy
      have := Fact.mk hy
      rw [Nat.multiplicity_mul hypow hpos, Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd, add_zero]
      intro hd
      exact hnd.1 (prime_dvd_prodPow hL hy hd)
    · have hxp := hL x hxL
      have := Fact.mk hxp
      have := Fact.mk hy
      have hne : x.1 ≠ y.1 := fun he => hnd.1 (he ▸ List.mem_map.mpr ⟨x, hxL, rfl⟩)
      rw [Nat.multiplicity_mul hypow hpos, multiplicity_prime_prime_pow _ hne, zero_add, ih hL hnd.2 x hxL]

set_option maxHeartbeats 400000 in
theorem prodPowZ_eq : ∀ ps fs : List ℕ, prodPowZ ps fs = ((ps.zip fs).map fun x => x.1 ^ x.2).prod
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, f :: fs => by
    rw [prodPowZ, prodPowZ_eq ps fs, List.zip_cons_cons, List.map_cons, List.prod_cons]
    rfl

set_option maxHeartbeats 400000 in
theorem facsOK_spec {a B : ℕ} : ∀ (l : List (ℕ × ℕ × ℕ)) {prev acc P Ng : ℕ},
    facsOK a B l prev acc P Ng = true →
    (∀ x ∈ l, prev < x.1 ∧ x.1.Prime ∧ x.1 < 1324801 ∧ x.2.1 < x.1 ∧
      (x.1 : ℤ) ∣ -(a : ℤ) + (B : ℤ) * (x.2.1 : ℤ) ∧ ¬ (x.1 : ℤ) ∣ (B : ℤ)) ∧
    (l.map (·.1)).Pairwise (· < ·) ∧
    ((P : ℤ) - (Ng : ℤ)).natAbs = acc * (l.map fun x => x.1 ^ x.2.2).prod
  | [], prev, acc, P, Ng, h => by
    rw [facsOK, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    refine ⟨fun x hx => absurd hx List.not_mem_nil, List.Pairwise.nil, ?_⟩
    rw [List.map_nil, List.prod_nil, mul_one]
    rcases h with h | h
    · have h' : Ng + acc = P := h
      omega
    · have h' : P + acc = Ng := h
      omega
  | (p, r, e) :: l, prev, acc, P, Ng, h => by
    rw [facsOK] at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨hp, hplt⟩ := prime_of_primeOK h2
    obtain ⟨ih1, ih2, ih3⟩ := facsOK_spec l h6
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with hxe | hx
      · subst hxe
        refine ⟨h1, hp, hplt, h3, ?_, ?_⟩
        · have hm : (B * r) ≡ a [MOD p] := h4
          have hd := Nat.modEq_iff_dvd.mp hm
          rw [← dvd_neg]
          convert hd using 1
          push_cast
          ring
        · intro hd
          have hd' : p ∣ B := Int.natCast_dvd_natCast.mp hd
          have h5' : 0 < B % p := h5
          rw [Nat.mod_eq_zero_of_dvd hd'] at h5'
          exact lt_irrefl _ h5'
      · obtain ⟨hx1, hx2⟩ := ih1 x hx
        exact ⟨lt_trans h1 hx1, hx2⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun y hy => ?_, ih2⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (ih1 x hx).1
    · rw [ih3, List.map_cons, List.prod_cons]
      show acc * p ^ e * _ = acc * (p ^ e * _)
      rw [mul_assoc]

def normInt (a B : ℕ) : ℤ :=
  (-(a : ℤ)) ^ 3 + 3 * (-(a : ℤ)) ^ 2 * (B : ℤ)
    - 321084198649208425360531331349416684014883684994863304024 * (-(a : ℤ)) * (B : ℤ) ^ 2
    - 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 * (B : ℤ) ^ 3

set_option maxHeartbeats 400000 in
theorem normInt_eq (a B : ℕ) : normInt a B = (posPart a B : ℤ) - (negPart a B : ℤ) := by
  have h1 : posPart a B = 3 * (a * a * B) + A4 * (a * (B * B)) := rfl
  have h2 : negPart a B = a * (a * a) + A6 * (B * (B * B)) := rfl
  rw [h1, h2, normInt, A4, A6]
  push_cast
  ring

set_option maxHeartbeats 400000 in
theorem prime_of_mem_badPrimes {p : ℕ} (h : p ∈ badPrimes) : p.Prime := by
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxHeartbeats 400000 in
theorem le_of_mem_badPrimes {p : ℕ} (h : p ∈ badPrimes) : p ≤ 19 := by
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

set_option maxHeartbeats 400000 in
theorem lin_arith {a B f0 f1 f2 f3 f4 f5 f6 f7 : ℕ} {l : List (ℕ × ℕ × ℕ)}
    (h : facsOK a B l 19 (prodPowZ badPrimes [f0, f1, f2, f3, f4, f5, f6, f7])
      (posPart a B) (negPart a B) = true) :
    normInt a B ≠ 0 ∧
    (∀ x ∈ l, 19 < x.1 ∧ x.1.Prime ∧ x.1 < 1324801 ∧ x.2.1 < x.1 ∧
      (x.1 : ℤ) ∣ -(a : ℤ) + (B : ℤ) * (x.2.1 : ℤ) ∧ ¬ (x.1 : ℤ) ∣ (B : ℤ) ∧
      padicValInt x.1 (normInt a B) = x.2.2) ∧
    (badPrimes ++ l.map (·.1)).Nodup ∧
    [f0, f1, f2, f3, f4, f5, f6, f7] = badPrimes.map (fun p => padicValInt p (normInt a B)) ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ normInt a B → q ∈ badPrimes ∨ q ∈ l.map (·.1)) := by
  obtain ⟨h1, h2, h3⟩ := facsOK_spec l h
  rw [← normInt_eq, prodPowZ_eq] at h3
  set L : List (ℕ × ℕ) := badPrimes.zip [f0, f1, f2, f3, f4, f5, f6, f7] ++ l.map (fun x => (x.1, x.2.2))
    with hL
  have hprod : (normInt a B).natAbs = (L.map fun x => x.1 ^ x.2).prod := by
    rw [h3, hL, List.map_append, List.prod_append, List.map_map]
    rfl
  have hfst : L.map (·.1) = badPrimes ++ l.map (·.1) := by
    rw [hL, List.map_append, List.map_map]
    rfl
  have hprime : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    have hx' : x.1 ∈ L.map (·.1) := List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [hfst] at hx'
    rcases List.mem_append.mp hx' with hb | hg
    · exact prime_of_mem_badPrimes hb
    · obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hg
      rw [← hyx]
      exact (h1 y hy).2.1
  have hsorted : (L.map (·.1)).Pairwise (· < ·) := by
    rw [hfst, List.pairwise_append]
    refine ⟨by decide, h2, fun p hp q hq => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    exact lt_of_le_of_lt (le_of_mem_badPrimes hp) (h1 y hy).1
  have hnd : (L.map (·.1)).Nodup := hsorted.imp (fun h => ne_of_lt h)
  have hval : ∀ x ∈ L, padicValInt x.1 (normInt a B) = x.2 := by
    intro x hx
    rw [padicValInt, hprod]
    exact padicValNat_prodPow hprime hnd x hx
  have hNat0 : (normInt a B).natAbs ≠ 0 := by
    rw [hprod]
    exact prodPow_ne_zero hprime
  refine ⟨fun h0 => hNat0 (by rw [h0]; rfl), ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := h1 x hx
    refine ⟨hx1, hx2, hx3, hx4, hx5, hx6, ?_⟩
    exact hval (x.1, x.2.2) (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  · rw [← hfst]; exact hnd
  · have hb : ∀ p f, (p, f) ∈ badPrimes.zip [f0, f1, f2, f3, f4, f5, f6, f7] →
        padicValInt p (normInt a B) = f :=
      fun p f hpf => hval (p, f) (List.mem_append_left _ hpf)
    simp only [badPrimes, List.map_cons, List.map_nil]
    rw [hb 2 f0 (by simp [badPrimes]), hb 3 f1 (by simp [badPrimes]), hb 5 f2 (by simp [badPrimes]),
      hb 7 f3 (by simp [badPrimes]), hb 11 f4 (by simp [badPrimes]), hb 13 f5 (by simp [badPrimes]),
      hb 17 f6 (by simp [badPrimes]), hb 19 f7 (by simp [badPrimes])]
  · intro q hq hd
    have hd' : q ∣ (normInt a B).natAbs := Int.natCast_dvd.mp hd
    rw [hprod] at hd'
    have := prime_dvd_prodPow hprime hq hd'
    rw [hfst] at this
    exact List.mem_append.mp this

set_option maxHeartbeats 400000 in
theorem rootOK_spec {p r : ℕ} (h : rootOK p r = true) :
    (p : ℤ) ∣ (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2
      - 321084198649208425360531331349416684014883684994863304024 * (r : ℤ)
      + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 := by
  rw [rootOK, Nat.beq_eq] at h
  have hm : (r * (r * r) + A6) ≡ (3 * (r * r) + A4 * r) [MOD p] := h
  have hd := Nat.modEq_iff_dvd.mp hm
  rw [← dvd_neg]
  convert hd using 1
  rw [A4, A6]
  push_cast
  ring

set_option maxHeartbeats 400000 in
theorem splitOK_spec {w : ℕ} (h : splitOK w = true) :
    19 < fldP w ∧ (fldP w).Prime ∧ fldP w < 1324801 ∧ fldR1 w < fldR2 w ∧ fldR2 w < fldR3 w ∧
      fldR3 w < fldP w ∧ rootOK (fldP w) (fldR1 w) = true ∧ rootOK (fldP w) (fldR2 w) = true ∧
      rootOK (fldP w) (fldR3 w) = true := by
  rw [splitOK] at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨hp, hplt⟩ := prime_of_primeOK h2
  exact ⟨h1, hp, hplt, h3, h4, h5, h6, h7, h8⟩

set_option maxHeartbeats 400000 in
theorem elemB_spec {c : ℕ} : ∀ {l : List ℕ}, elemB c l = true → c ∈ l
  | [], h => absurd h (by simp [elemB])
  | x :: xs, h => by
    rw [elemB, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (elemB_spec h)

set_option maxHeartbeats 400000 in
theorem getRow_mem_or_nil : ∀ (rs : List (List ℕ)) (n : ℕ), getRow rs n ∈ rs ∨ getRow rs n = []
  | [], _ => Or.inr rfl
  | r :: _, 0 => Or.inl (List.mem_cons.mpr (Or.inl rfl))
  | _ :: rs, n + 1 => by
    rcases getRow_mem_or_nil rs n with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · exact Or.inr h

end Elkies28.Rel
end

-- Elkies28.Rel.Sound
section
open scoped NumberField

namespace Elkies28.Rel

open Elkies28

noncomputable def relElt (a B : ℕ) : 𝓞 K := ((-(a : ℤ) : ℤ) : 𝓞 K) + (((B : ℕ) : ℤ) : 𝓞 K) * θ'

theorem norm_relElt (a B : ℕ) : Algebra.norm ℤ (relElt a B) = normInt a B :=
  (norm_θ' _ _).trans (by unfold normInt; ring)

theorem relElt_ne_zero {a B : ℕ} (h : normInt a B ≠ 0) : relElt a B ≠ 0 := by
  intro h0
  apply h
  rw [← norm_relElt, h0]
  exact Algebra.norm_zero

variable {V : Type*} [CommGroup V]

def BadSound (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V) (bs : BadSpec) : Prop :=
  (∀ r ∈ bs.rat, (r.map cls).prod = 1) ∧
  ∀ a B h : ℕ, relElt a B ≠ 0 →
    bs.ok a B (badPrimes.map fun p => padicValInt p (normInt a B)) h = true →
    ((bs.row a B (badPrimes.map fun p => padicValInt p (normInt a B)) h).map cls).prod =
      (badPrimes.map fun p => π (localClass p (Ideal.span {relElt a B}))).prod

theorem pow_eq_pow_mod_two {x : V} (hx : x ^ 2 = 1) (n : ℕ) : x ^ n = x ^ (n % 2) :=
  (pow_mod_two_of_sq_eq_one hx n).symm

theorem land_one (e : ℕ) : Nat.land e 1 = e % 2 := Nat.and_one_is_mod e

theorem rowFac_prod (hV : ∀ x : V, x ^ 2 = 1) (cls : ℕ → V) : ∀ (l : List (ℕ × ℕ × ℕ)) (t : List ℕ),
    ((rowFac l t).map cls).prod = (l.map fun x => cls (colId x.1 x.2.1) ^ x.2.2).prod * (t.map cls).prod
  | [], t => by rw [rowFac, List.map_nil, List.prod_nil, one_mul]
  | (p, r, e) :: l, t => by
    rw [rowFac, List.map_cons, List.prod_cons, land_one, pow_eq_pow_mod_two (hV _) e]
    rcases Nat.mod_two_eq_zero_or_one e with he | he
    · rw [he, show Nat.beq 0 1 = false from rfl, Bool.cond_false, rowFac_prod hV cls l t, pow_zero, one_mul]
    · rw [he, show Nat.beq 1 1 = true from rfl, Bool.cond_true, List.map_cons, List.prod_cons,
        rowFac_prod hV cls l t, pow_one, mul_assoc]

theorem lin_rowValid (hV : ∀ x : V, x ^ 2 = 1) (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V)
    (hexp : ∀ p : ℕ, p.Prime → 19 < p → ¬ p ∣ NumberField.RingOfIntegers.exponent θ')
    (hcls : ∀ p r : ℕ, 19 < p → p < 1324801 → r < p →
      cls (colId p r) = π (idealClass (primeAbove θ' p (r : ℤ))))
    (bs : BadSpec) (hbs : BadSound π cls bs)
    {a B f0 f1 f2 f3 f4 f5 f6 f7 h : ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hg : facsOK a B l 19 (prodPowZ badPrimes [f0, f1, f2, f3, f4, f5, f6, f7])
      (posPart a B) (negPart a B) = true)
    (hb : bs.ok a B [f0, f1, f2, f3, f4, f5, f6, f7] h = true) :
    ((List.append (bs.row a B [f0, f1, f2, f3, f4, f5, f6, f7] h) (rowFac l [])).map cls).prod = 1 := by
  classical
  obtain ⟨hN, hfac, hnd, hfs, hall⟩ := lin_arith hg
  have hβ : relElt a B ≠ 0 := relElt_ne_zero hN
  have hs : ∀ q ∈ (badPrimes ++ l.map (·.1)).toFinset, q.Prime := by
    intro q hq
    rcases List.mem_append.mp (List.mem_toFinset.mp hq) with hq | hq
    · exact prime_of_mem_badPrimes hq
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      exact (hfac x hx).2.1
  have hprod := prod_localClass_span_singleton hβ (badPrimes ++ l.map (·.1)).toFinset hs
    (fun q hq hd => List.mem_toFinset.mpr (List.mem_append.mpr (hall q hq (by rw [← norm_relElt]; exact hd))))
  rw [List.prod_toFinset _ hnd, List.map_append, List.prod_append] at hprod
  have h2 := congrArg π hprod
  rw [map_mul, map_one, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map] at h2
  have hgood : (List.map ((⇑π ∘ fun q => localClass q (Ideal.span {relElt a B})) ∘ fun x : ℕ × ℕ × ℕ => x.1) l).prod
      = (l.map fun x => cls (colId x.1 x.2.1) ^ x.2.2).prod := by
    congr 1
    apply List.map_congr_left
    intro x hx
    obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩ := hfac x hx
    have : Fact x.1.Prime := ⟨hx2⟩
    have hloc := localClass_span_linear (α := θ') (hexp x.1 hx2 hx1) hx6 hx5 hβ
    have hloc' : localClass x.1 (Ideal.span {relElt a B}) =
        idealClass (primeAbove θ' x.1 (x.2.1 : ℤ)) ^ padicValInt x.1 (Algebra.norm ℤ (relElt a B)) := hloc
    rw [norm_relElt, hx7] at hloc'
    show π (localClass x.1 (Ideal.span {relElt a B})) = _
    rw [hloc', map_pow, hcls x.1 x.2.1 hx1 hx3 hx4]
  rw [hgood] at h2
  rw [hfs] at hb ⊢
  show (List.map cls (bs.row a B (badPrimes.map fun p => padicValInt p (normInt a B)) h ++ rowFac l [])).prod = 1
  rw [List.map_append, List.prod_append, hbs.2 a B h hβ hb, rowFac_prod hV cls l [], List.map_nil, List.prod_nil,
    mul_one]
  exact h2

theorem not_dvd_sub_of_lt {p r s : ℕ} (hrs : r < s) (hs : s < p) : ¬ (p : ℤ) ∣ (r : ℤ) - (s : ℤ) := by
  intro hd
  have h1 : (s : ℤ) ≡ (r : ℤ) [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr hd
  have h2 : s ≡ r [MOD p] := Int.natCast_modEq_iff.mp h1
  have h3 := Nat.ModEq.eq_of_lt_of_lt h2 hs (lt_trans hrs hs)
  omega

theorem split_rowValid (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V)
    (hexp : ∀ p : ℕ, p.Prime → 19 < p → ¬ p ∣ NumberField.RingOfIntegers.exponent θ')
    (hcls : ∀ p r : ℕ, 19 < p → p < 1324801 → r < p →
      cls (colId p r) = π (idealClass (primeAbove θ' p (r : ℤ))))
    {w : ℕ} (h : splitOK w = true) :
    ([colId (fldP w) (fldR1 w), colId (fldP w) (fldR2 w), colId (fldP w) (fldR3 w)].map cls).prod = 1 := by
  obtain ⟨h19, hp, hplt, h12, h23, h3p, hr1, hr2, hr3⟩ := splitOK_spec h
  have : Fact (fldP w).Prime := ⟨hp⟩
  have hroot : ∀ r : ℕ, rootOK (fldP w) r = true → ((fldP w : ℕ) : ℤ) ∣ (minpoly ℤ θ').eval (r : ℤ) := by
    intro r hr
    rw [minpoly_θ'_eval]
    exact rootOK_spec hr
  have hspan := span_natCast_eq_prod_three (α := θ') (hexp _ hp h19) finrank_K (hroot _ hr1) (hroot _ hr2)
    (hroot _ hr3) (not_dvd_sub_of_lt h12 (lt_trans h23 h3p)) (not_dvd_sub_of_lt (lt_trans h12 h23) h3p)
    (not_dvd_sub_of_lt h23 h3p)
  have hp0 : fldP w ≠ 0 := hp.ne_zero
  have hb1 := primeAbove_ne_bot θ' hp0 (fldR1 w : ℤ)
  have hb2 := primeAbove_ne_bot θ' hp0 (fldR2 w : ℤ)
  have hb3 := primeAbove_ne_bot θ' hp0 (fldR3 w : ℤ)
  have hc := congrArg idealClass hspan
  rw [idealClass_span_singleton, idealClass_mul (mul_ne_zero hb1 hb2) hb3, idealClass_mul hb1 hb2] at hc
  have h' := congrArg π hc
  rw [map_one, map_mul, map_mul] at h'
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one, hcls _ _ h19 hplt (lt_trans h12 (lt_trans h23 h3p)), hcls _ _ h19 hplt (lt_trans h23 h3p),
    hcls _ _ h19 hplt h3p, ← mul_assoc]
  exact h'.symm

theorem rowValid_of_ok (hV : ∀ x : V, x ^ 2 = 1) (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V)
    (hexp : ∀ p : ℕ, p.Prime → 19 < p → ¬ p ∣ NumberField.RingOfIntegers.exponent θ')
    (hcls : ∀ p r : ℕ, 19 < p → p < 1324801 → r < p →
      cls (colId p r) = π (idealClass (primeAbove θ' p (r : ℤ))))
    (exc : List ℕ) (hexc : ∀ c ∈ exc, cls c = 1) (bs : BadSpec) (hbs : BadSound π cls bs)
    (w : ℕ) (hg : goodOK exc w = true) (hb : badOK bs w = true) : ((rowOf bs w).map cls).prod = 1 := by
  unfold goodOK at hg
  unfold badOK at hb
  unfold rowOf
  by_cases h0 : Nat.beq (Nat.land w 3) 0 = true
  · rw [h0, Bool.cond_true] at hg hb ⊢
    unfold linOK at hg
    unfold decBad at hg hb ⊢
    exact lin_rowValid hV π cls hexp hcls bs hbs hg hb
  · rw [Bool.not_eq_true] at h0
    rw [h0, Bool.cond_false] at hg ⊢
    by_cases h1 : Nat.beq (Nat.land w 3) 1 = true
    · rw [h1, Bool.cond_true] at hg ⊢
      exact split_rowValid π cls hexp hcls hg
    · rw [Bool.not_eq_true] at h1
      rw [h1, Bool.cond_false] at hg ⊢
      by_cases h2 : Nat.beq (Nat.land w 3) 2 = true
      · rw [h2, Bool.cond_true] at hg ⊢
        rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        exact hexc _ (elemB_spec hg)
      · rw [Bool.not_eq_true] at h2
        rw [h2, Bool.cond_false]
        rcases getRow_mem_or_nil bs.rat (Nat.shiftRight w 2) with hm | hm
        · exact hbs.1 _ hm
        · rw [hm, List.map_nil, List.prod_nil]

theorem chunk_rowValid (hV : ∀ x : V, x ^ 2 = 1) (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V)
    (hexp : ∀ p : ℕ, p.Prime → 19 < p → ¬ p ∣ NumberField.RingOfIntegers.exponent θ')
    (hcls : ∀ p r : ℕ, 19 < p → p < 1324801 → r < p →
      cls (colId p r) = π (idealClass (primeAbove θ' p (r : ℤ))))
    (exc : List ℕ) (hexc : ∀ c ∈ exc, cls c = 1) (bs : BadSpec) (hbs : BadSound π cls bs)
    (ws : List ℕ) (hg : chunkGoodOK exc ws = true) (hb : chunkBadOK bs ws = true) :
    ∀ r ∈ ws.map (rowOf bs), (r.map cls).prod = 1 := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
  unfold chunkGoodOK at hg
  unfold chunkBadOK at hb
  rw [List.all_eq_true] at hg hb
  exact rowValid_of_ok hV π cls hexp hcls exc hexc bs hbs w (hg w hw) (hb w hw)

end Elkies28.Rel
end

-- Elkies28.Rel.BadSound
section
open scoped NumberField
open UniqueFactorizationMonoid

namespace Elkies28.Rel

open Elkies28

theorem resid_dvd_iff {p R a B n d : ℕ} (hp : 0 < p) (hd : d ∣ p ^ (n + 1)) :
    d ∣ resid p R a B n ↔ (d : ℤ) ∣ -(a : ℤ) + (B : ℤ) * (R : ℤ) := by
  have hM : 0 < p ^ (n + 1) := pow_pos hp _
  have hlt : a % p ^ (n + 1) < p ^ (n + 1) := Nat.mod_lt _ hM
  have key : ∀ (M s t BR a : ℕ), t + s = a → s < M →
      ((BR + (M - s) : ℕ) : ℤ) = (-(a : ℤ) + (BR : ℤ)) + ((M : ℤ) + (t : ℤ)) := by
    intro M s t BR a h1 h2
    omega
  have hX := key (p ^ (n + 1)) (a % p ^ (n + 1)) (p ^ (n + 1) * (a / p ^ (n + 1))) (B * R) a
    (Nat.div_add_mod a _) hlt
  have hdz : (d : ℤ) ∣ ((p ^ (n + 1) : ℕ) : ℤ) + ((p ^ (n + 1) * (a / p ^ (n + 1)) : ℕ) : ℤ) :=
    dvd_add (Int.natCast_dvd_natCast.mpr hd) (Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_right hd _))
  have hres : resid p R a B n = (B * R + (p ^ (n + 1) - a % p ^ (n + 1))) % p ^ (n + 1) := rfl
  rw [hres, Nat.dvd_mod_iff hd, ← Int.natCast_dvd_natCast, hX, dvd_add_left hdz, Nat.cast_mul]

theorem valOK_spec {p R k a B n : ℕ} (hp : 0 < p) (h : valOK p R k a B n = true) :
    n < k ∧ (p : ℤ) ^ n ∣ -(a : ℤ) + (B : ℤ) * (R : ℤ) ∧
      ¬ (p : ℤ) ^ (n + 1) ∣ -(a : ℤ) + (B : ℤ) * (R : ℤ) := by
  unfold valOK at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h3' : p ^ n ∣ resid p R a B n := Nat.dvd_of_mod_eq_zero h3
  refine ⟨h1, ?_, ?_⟩
  · have h4 := (resid_dvd_iff (R := R) (a := a) (B := B) hp (pow_dvd_pow p (Nat.le_succ n))).mp h3'
    rwa [Nat.cast_pow] at h4
  · intro hd
    rw [← Nat.cast_pow] at hd
    have h4 := (resid_dvd_iff (R := R) (a := a) (B := B) hp (dvd_refl (p ^ (n + 1)))).mpr hd
    have h5 : resid p R a B n < p ^ (n + 1) := by
      show (B * R + (p ^ (n + 1) - a % p ^ (n + 1))) % p ^ (n + 1) < p ^ (n + 1)
      exact Nat.mod_lt _ (pow_pos hp _)
    exact absurd (Nat.le_of_dvd h2 h4) (not_le.mpr h5)

structure TwoP (p : ℕ) (R : ℤ) (k e2 f2 : ℕ) where
  Q1 : Ideal (𝓞 K)
  Q2 : Ideal (𝓞 K)
  ne : Q1 ≠ Q2
  span_eq : Ideal.span {((p : ℕ) : 𝓞 K)} = Q1 * Q2 ^ e2
  complete : ∀ P : Ideal (𝓞 K), P.IsPrime → ((p : ℕ) : 𝓞 K) ∈ P → P = Q1 ∨ P = Q2

  count1 : ∀ [DecidableEq (Ideal (𝓞 K))] (A B : ℤ) (n : ℕ), (A : 𝓞 K) + (B : 𝓞 K) * θ' ≠ 0 → n < k →
    (p : ℤ) ^ n ∣ A + B * R → ¬ (p : ℤ) ^ (n + 1) ∣ A + B * R →
    Multiset.count Q1 (normalizedFactors (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'})) = n

  count2 : ∀ [DecidableEq (Ideal (𝓞 K))] (A B : ℤ), (A : 𝓞 K) + (B : 𝓞 K) * θ' ≠ 0 →
    padicValInt p (Algebra.norm ℤ ((A : 𝓞 K) + (B : 𝓞 K) * θ')) =
      Multiset.count Q1 (normalizedFactors (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'})) +
        f2 * Multiset.count Q2 (normalizedFactors (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}))

structure ThreeP (p : ℕ) (R0 R1 R2 : ℤ) (k : ℕ) where
  Q0 : Ideal (𝓞 K)
  Q1 : Ideal (𝓞 K)
  Q2 : Ideal (𝓞 K)
  ne01 : Q0 ≠ Q1
  ne02 : Q0 ≠ Q2
  ne12 : Q1 ≠ Q2
  span_eq : Ideal.span {((p : ℕ) : 𝓞 K)} = Q0 * Q1 * Q2
  complete : ∀ P : Ideal (𝓞 K), P.IsPrime → ((p : ℕ) : 𝓞 K) ∈ P → P = Q0 ∨ P = Q1 ∨ P = Q2
  count0 : ∀ [DecidableEq (Ideal (𝓞 K))] (A B : ℤ) (n : ℕ), (A : 𝓞 K) + (B : 𝓞 K) * θ' ≠ 0 → n < k →
    (p : ℤ) ^ n ∣ A + B * R0 → ¬ (p : ℤ) ^ (n + 1) ∣ A + B * R0 →
    Multiset.count Q0 (normalizedFactors (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'})) = n
  count1 : ∀ [DecidableEq (Ideal (𝓞 K))] (A B : ℤ) (n : ℕ), (A : 𝓞 K) + (B : 𝓞 K) * θ' ≠ 0 → n < k →
    (p : ℤ) ^ n ∣ A + B * R1 → ¬ (p : ℤ) ^ (n + 1) ∣ A + B * R1 →
    Multiset.count Q1 (normalizedFactors (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'})) = n
  count2 : ∀ [DecidableEq (Ideal (𝓞 K))] (A B : ℤ) (n : ℕ), (A : 𝓞 K) + (B : 𝓞 K) * θ' ≠ 0 → n < k →
    (p : ℤ) ^ n ∣ A + B * R2 → ¬ (p : ℤ) ^ (n + 1) ∣ A + B * R2 →
    Multiset.count Q2 (normalizedFactors (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'})) = n

structure BadData where
  t2 : TwoP 2 (R2 : ℤ) 65 2 1
  t3 : ThreeP 3 (R30 : ℤ) (R31 : ℤ) (R32 : ℤ) 41
  t5 : ThreeP 5 (R50 : ℤ) (R51 : ℤ) (R52 : ℤ) 28
  t7 : TwoP 7 (R7 : ℤ) 23 1 2
  t11 : TwoP 11 (R11 : ℤ) 19 1 2
  t13 : TwoP 13 (R13 : ℤ) 18 1 2
  t17 : TwoP 17 (R17 : ℤ) 16 2 1
  t19 : TwoP 19 (R19 : ℤ) 16 2 1

  sq48463 : ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
    Ideal.span {((48463 : ℕ) : 𝓞 K)} = primeAbove θ' 48463 35737 * J ^ 2

variable {V : Type*} [CommGroup V]

structure ClsBad (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V) (bd : BadData) : Prop where
  c65 : cls 65 = π (idealClass bd.t2.Q1)
  c66 : cls 66 = π (idealClass bd.t2.Q2)
  c97 : cls 97 = π (idealClass bd.t3.Q0)
  c98 : cls 98 = π (idealClass bd.t3.Q1)
  c99 : cls 99 = π (idealClass bd.t3.Q2)
  c161 : cls 161 = π (idealClass bd.t5.Q0)
  c162 : cls 162 = π (idealClass bd.t5.Q1)
  c163 : cls 163 = π (idealClass bd.t5.Q2)
  c225 : cls 225 = π (idealClass bd.t7.Q1)
  c226 : cls 226 = π (idealClass bd.t7.Q2)
  c353 : cls 353 = π (idealClass bd.t11.Q1)
  c354 : cls 354 = π (idealClass bd.t11.Q2)
  c417 : cls 417 = π (idealClass bd.t13.Q1)
  c418 : cls 418 = π (idealClass bd.t13.Q2)
  c545 : cls 545 = π (idealClass bd.t17.Q1)
  c546 : cls 546 = π (idealClass bd.t17.Q2)
  c609 : cls 609 = π (idealClass bd.t19.Q1)
  c610 : cls 610 = π (idealClass bd.t19.Q2)
  c48463 : cls 101634313113 = π (idealClass (primeAbove θ' 48463 35737))

theorem TwoP.mem1 {p : ℕ} {R : ℤ} {k e2 f2 : ℕ} (t : TwoP p R k e2 f2) : ((p : ℕ) : 𝓞 K) ∈ t.Q1 := by
  have h : Ideal.span {((p : ℕ) : 𝓞 K)} ≤ t.Q1 := by
    rw [t.span_eq]
    exact Ideal.mul_le_left
  exact h (Ideal.subset_span (Set.mem_singleton _))

theorem TwoP.mem2 {p : ℕ} {R : ℤ} {k e2 f2 : ℕ} (t : TwoP p R k e2 f2) (he2 : e2 ≠ 0) :
    ((p : ℕ) : 𝓞 K) ∈ t.Q2 := by
  have h : Ideal.span {((p : ℕ) : 𝓞 K)} ≤ t.Q2 := by
    rw [t.span_eq]
    exact Ideal.mul_le_right.trans (Ideal.pow_le_self he2)
  exact h (Ideal.subset_span (Set.mem_singleton _))

theorem TwoP.rat {p : ℕ} {R : ℤ} {k e2 f2 : ℕ} (t : TwoP p R k e2 f2) (hp0 : p ≠ 0) (he2 : e2 ≠ 0)
    (π : ClassGroup (𝓞 K) →* V) : π (idealClass t.Q1) * π (idealClass t.Q2) ^ e2 = 1 := by
  have h1 : t.Q1 ≠ ⊥ := ne_bot_of_natCast_mem hp0 t.mem1
  have h2 : t.Q2 ≠ ⊥ := ne_bot_of_natCast_mem hp0 (t.mem2 he2)
  have hc := congrArg idealClass t.span_eq
  rw [idealClass_span_singleton, idealClass_mul h1 (pow_ne_zero e2 h2), idealClass_pow h2] at hc
  rw [← map_pow, ← map_mul, ← hc, map_one]

theorem TwoP.local {p R k e2 f2 : ℕ} (t : TwoP p (R : ℤ) k e2 f2) (hp : p.Prime) (he2 : e2 ≠ 0)
    (π : ClassGroup (𝓞 K) →* V) {a B n : ℕ} (hβ : relElt a B ≠ 0) (hv : valOK p R k a B n = true) :
    ∃ m : ℕ, padicValInt p (normInt a B) = n + f2 * m ∧
      π (localClass p (Ideal.span {relElt a B})) = π (idealClass t.Q1) ^ n * π (idealClass t.Q2) ^ m := by
  classical
  obtain ⟨hn, hd1, hd2⟩ := valOK_spec hp.pos hv
  have hc1 : Multiset.count t.Q1 (normalizedFactors (Ideal.span {relElt a B})) = n :=
    t.count1 (-(a : ℤ)) ((B : ℕ) : ℤ) n hβ hn hd1 hd2
  have hc2 : padicValInt p (Algebra.norm ℤ (relElt a B)) =
      Multiset.count t.Q1 (normalizedFactors (Ideal.span {relElt a B})) +
        f2 * Multiset.count t.Q2 (normalizedFactors (Ideal.span {relElt a B})) :=
    t.count2 (-(a : ℤ)) ((B : ℕ) : ℤ) hβ
  rw [norm_relElt, hc1] at hc2
  refine ⟨_, hc2, ?_⟩
  have h1 := localClass_eq_prod_pow_count (q := p) (Ideal.span {relElt a B}) {t.Q1, t.Q2}
    (fun P hP hpP => by
      have hPp : P.IsPrime := Ideal.isPrime_of_prime (prime_of_normalized_factor P hP)
      rcases t.complete P hPp hpP with h | h
      · rw [h]
        exact Finset.mem_insert_self _ _
      · rw [h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (fun P hP => by
      rcases Finset.mem_insert.mp hP with h | h
      · rw [h]
        exact t.mem1
      · rw [Finset.mem_singleton.mp h]
        exact t.mem2 he2)
  rw [h1, Finset.prod_pair t.ne, hc1, map_mul, map_pow, map_pow]

theorem ThreeP.mem0 {p : ℕ} {R0 R1 R2 : ℤ} {k : ℕ} (t : ThreeP p R0 R1 R2 k) : ((p : ℕ) : 𝓞 K) ∈ t.Q0 := by
  have h : Ideal.span {((p : ℕ) : 𝓞 K)} ≤ t.Q0 := by
    rw [t.span_eq]
    exact Ideal.mul_le_left.trans Ideal.mul_le_left
  exact h (Ideal.subset_span (Set.mem_singleton _))

theorem ThreeP.mem1 {p : ℕ} {R0 R1 R2 : ℤ} {k : ℕ} (t : ThreeP p R0 R1 R2 k) : ((p : ℕ) : 𝓞 K) ∈ t.Q1 := by
  have h : Ideal.span {((p : ℕ) : 𝓞 K)} ≤ t.Q1 := by
    rw [t.span_eq]
    exact Ideal.mul_le_left.trans Ideal.mul_le_right
  exact h (Ideal.subset_span (Set.mem_singleton _))

theorem ThreeP.mem2 {p : ℕ} {R0 R1 R2 : ℤ} {k : ℕ} (t : ThreeP p R0 R1 R2 k) : ((p : ℕ) : 𝓞 K) ∈ t.Q2 := by
  have h : Ideal.span {((p : ℕ) : 𝓞 K)} ≤ t.Q2 := by
    rw [t.span_eq]
    exact Ideal.mul_le_right
  exact h (Ideal.subset_span (Set.mem_singleton _))

theorem ThreeP.rat {p : ℕ} {R0 R1 R2 : ℤ} {k : ℕ} (t : ThreeP p R0 R1 R2 k) (hp0 : p ≠ 0)
    (π : ClassGroup (𝓞 K) →* V) :
    π (idealClass t.Q0) * π (idealClass t.Q1) * π (idealClass t.Q2) = 1 := by
  have h0 : t.Q0 ≠ ⊥ := ne_bot_of_natCast_mem hp0 t.mem0
  have h1 : t.Q1 ≠ ⊥ := ne_bot_of_natCast_mem hp0 t.mem1
  have h2 : t.Q2 ≠ ⊥ := ne_bot_of_natCast_mem hp0 t.mem2
  have hc := congrArg idealClass t.span_eq
  rw [idealClass_span_singleton, idealClass_mul (mul_ne_zero h0 h1) h2, idealClass_mul h0 h1] at hc
  rw [← map_mul, ← map_mul, ← hc, map_one]

theorem ThreeP.local {p R0 R1 R2 k : ℕ} (t : ThreeP p (R0 : ℤ) (R1 : ℤ) (R2 : ℤ) k) (hp : p.Prime)
    (π : ClassGroup (𝓞 K) →* V) {a B n0 n1 n2 : ℕ} (hβ : relElt a B ≠ 0)
    (hv0 : valOK p R0 k a B n0 = true) (hv1 : valOK p R1 k a B n1 = true)
    (hv2 : valOK p R2 k a B n2 = true) :
    π (localClass p (Ideal.span {relElt a B})) =
      π (idealClass t.Q0) ^ n0 * π (idealClass t.Q1) ^ n1 * π (idealClass t.Q2) ^ n2 := by
  classical
  obtain ⟨hn0, hd01, hd02⟩ := valOK_spec hp.pos hv0
  obtain ⟨hn1, hd11, hd12⟩ := valOK_spec hp.pos hv1
  obtain ⟨hn2, hd21, hd22⟩ := valOK_spec hp.pos hv2
  have hc0 : Multiset.count t.Q0 (normalizedFactors (Ideal.span {relElt a B})) = n0 :=
    t.count0 (-(a : ℤ)) ((B : ℕ) : ℤ) n0 hβ hn0 hd01 hd02
  have hc1 : Multiset.count t.Q1 (normalizedFactors (Ideal.span {relElt a B})) = n1 :=
    t.count1 (-(a : ℤ)) ((B : ℕ) : ℤ) n1 hβ hn1 hd11 hd12
  have hc2 : Multiset.count t.Q2 (normalizedFactors (Ideal.span {relElt a B})) = n2 :=
    t.count2 (-(a : ℤ)) ((B : ℕ) : ℤ) n2 hβ hn2 hd21 hd22
  have h1 := localClass_eq_prod_pow_count (q := p) (Ideal.span {relElt a B}) {t.Q0, t.Q1, t.Q2}
    (fun P hP hpP => by
      have hPp : P.IsPrime := Ideal.isPrime_of_prime (prime_of_normalized_factor P hP)
      rcases t.complete P hPp hpP with h | h | h
      · rw [h]
        exact Finset.mem_insert_self _ _
      · rw [h]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rw [h]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    (fun P hP => by
      rcases Finset.mem_insert.mp hP with h | hP
      · rw [h]
        exact t.mem0
      · rcases Finset.mem_insert.mp hP with h | h
        · rw [h]
          exact t.mem1
        · rw [Finset.mem_singleton.mp h]
          exact t.mem2)
  have hnot : t.Q0 ∉ ({t.Q1, t.Q2} : Finset (Ideal (𝓞 K))) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact t.ne01 h
    · exact t.ne02 (Finset.mem_singleton.mp h)
  rw [h1, Finset.prod_insert hnot, Finset.prod_pair t.ne12, hc0, hc1, hc2, map_mul, map_mul, map_pow, map_pow,
    map_pow, mul_assoc]

theorem consIf_prod (hV : ∀ x : V, x ^ 2 = 1) (cls : ℕ → V) (n c : ℕ) (t : List ℕ) :
    ((consIf (odd n) c t).map cls).prod = cls c ^ n * (t.map cls).prod := by
  unfold consIf odd
  rw [land_one, pow_eq_pow_mod_two (hV _) n]
  rcases Nat.mod_two_eq_zero_or_one n with he | he
  · rw [he, show Nat.beq 0 1 = false from rfl, Bool.cond_false, pow_zero, one_mul]
  · rw [he, show Nat.beq 1 1 = true from rfl, Bool.cond_true, List.map_cons, List.prod_cons, pow_one]

theorem rowTwo1_prod (hV : ∀ x : V, x ^ 2 = 1) (cls : ℕ → V) {n m f c1 c2 : ℕ} {t : List ℕ}
    (h : f = n + 1 * m) :
    ((rowTwo1 n f c1 c2 t).map cls).prod = cls c1 ^ n * cls c2 ^ m * (t.map cls).prod := by
  have hm : Nat.sub f n = m := by
    show f - n = m
    omega
  unfold rowTwo1
  rw [consIf_prod hV, consIf_prod hV, hm, mul_assoc]

theorem rowTwo2_prod (hV : ∀ x : V, x ^ 2 = 1) (cls : ℕ → V) {n m f c1 c2 : ℕ} {t : List ℕ}
    (h : f = n + 2 * m) :
    ((rowTwo2 n f c1 c2 t).map cls).prod = cls c1 ^ n * cls c2 ^ m * (t.map cls).prod := by
  have hm : Nat.div (Nat.sub f n) 2 = m := by
    show (f - n) / 2 = m
    omega
  unfold rowTwo2
  rw [consIf_prod hV, consIf_prod hV, hm, mul_assoc]

theorem rowThree_prod (hV : ∀ x : V, x ^ 2 = 1) (cls : ℕ → V) {n0 n1 n2 c0 c1 c2 : ℕ} {t : List ℕ} :
    ((rowThree n0 n1 n2 c0 c1 c2 t).map cls).prod =
      cls c0 ^ n0 * cls c1 ^ n1 * cls c2 ^ n2 * (t.map cls).prod := by
  unfold rowThree
  rw [consIf_prod hV, consIf_prod hV, consIf_prod hV]
  simp only [mul_assoc]

theorem badSound (hV : ∀ x : V, x ^ 2 = 1) (bd : BadData) (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V)
    (hc : ClsBad π cls bd) : BadSound π cls badSpec := by
  unfold BadSound
  refine ⟨?_, ?_⟩
  · intro r hr
    have hr' : r ∈ ratRows := hr
    unfold ratRows at hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := bd.t2.rat (by norm_num) (by norm_num) π
      rw [hV, mul_one] at h
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.c65]
      exact h
    · have h := bd.t3.rat (by norm_num) π
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
        List.prod_cons, List.prod_nil, mul_one, hc.c97, hc.c98, hc.c99, ← mul_assoc]
      exact h
    · have h := bd.t5.rat (by norm_num) π
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
        List.prod_cons, List.prod_nil, mul_one, hc.c161, hc.c162, hc.c163, ← mul_assoc]
      exact h
    · have h := bd.t7.rat (by norm_num) (by norm_num) π
      rw [pow_one] at h
      rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
        hc.c225, hc.c226]
      exact h
    · have h := bd.t11.rat (by norm_num) (by norm_num) π
      rw [pow_one] at h
      rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
        hc.c353, hc.c354]
      exact h
    · have h := bd.t13.rat (by norm_num) (by norm_num) π
      rw [pow_one] at h
      rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
        hc.c417, hc.c418]
      exact h
    · have h := bd.t17.rat (by norm_num) (by norm_num) π
      rw [hV, mul_one] at h
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.c545]
      exact h
    · have h := bd.t19.rat (by norm_num) (by norm_num) π
      rw [hV, mul_one] at h
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.c609]
      exact h
    · obtain ⟨J, hJ, hs⟩ := bd.sq48463
      have hcl := congrArg idealClass hs
      rw [idealClass_span_singleton, idealClass_mul (primeAbove_ne_bot θ' (by norm_num) _) (pow_ne_zero 2 hJ),
        idealClass_pow hJ] at hcl
      have h' := congrArg π hcl
      rw [map_one, map_mul, map_pow, hV, mul_one] at h'
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.c48463]
      exact h'.symm
  · intro a B h hβ hok
    have hok' : badOKc a B (badPrimes.map fun p => padicValInt p (normInt a B)) h = true := hok
    unfold badOKc at hok'
    simp only [Bool.and_eq_true] at hok'
    obtain ⟨h2, h30, h31, h32, h50, h51, h52, h7, h11, h13, h17, h19⟩ := hok'
    obtain ⟨m2, hf2, hl2⟩ := bd.t2.local Nat.prime_two (by norm_num) π hβ h2
    have hl3 := bd.t3.local Nat.prime_three π hβ h30 h31 h32
    have hl5 := bd.t5.local Nat.prime_five π hβ h50 h51 h52
    obtain ⟨m7, hf7, hl7⟩ := bd.t7.local (by norm_num) (by norm_num) π hβ h7
    obtain ⟨m11, hf11, hl11⟩ := bd.t11.local (by norm_num) (by norm_num) π hβ h11
    obtain ⟨m13, hf13, hl13⟩ := bd.t13.local (by norm_num) (by norm_num) π hβ h13
    obtain ⟨m17, hf17, hl17⟩ := bd.t17.local (by norm_num) (by norm_num) π hβ h17
    obtain ⟨m19, hf19, hl19⟩ := bd.t19.local (by norm_num) (by norm_num) π hβ h19
    show ((badRowAux (hf h 0) (hf h 8) (hf h 16) (hf h 24) (hf h 32) (hf h 40) (hf h 48) (hf h 56) (hf h 64)
        (hf h 72) (hf h 80) (hf h 88)
        [padicValInt 2 (normInt a B), padicValInt 3 (normInt a B), padicValInt 5 (normInt a B),
          padicValInt 7 (normInt a B), padicValInt 11 (normInt a B), padicValInt 13 (normInt a B),
          padicValInt 17 (normInt a B), padicValInt 19 (normInt a B)]).map cls).prod =
      [π (localClass 2 (Ideal.span {relElt a B})), π (localClass 3 (Ideal.span {relElt a B})),
        π (localClass 5 (Ideal.span {relElt a B})), π (localClass 7 (Ideal.span {relElt a B})),
        π (localClass 11 (Ideal.span {relElt a B})), π (localClass 13 (Ideal.span {relElt a B})),
        π (localClass 17 (Ideal.span {relElt a B})), π (localClass 19 (Ideal.span {relElt a B}))].prod
    simp only [badRowAux]
    rw [rowTwo1_prod hV cls hf2, rowThree_prod hV cls, rowThree_prod hV cls, rowTwo2_prod hV cls hf7,
      rowTwo2_prod hV cls hf11, rowTwo2_prod hV cls hf13, rowTwo1_prod hV cls hf17, rowTwo1_prod hV cls hf19,
      hc.c65, hc.c66, hc.c97, hc.c98, hc.c99, hc.c161, hc.c162, hc.c163, hc.c225, hc.c226, hc.c353, hc.c354,
      hc.c417, hc.c418, hc.c545, hc.c546, hc.c609, hc.c610, ← hl2, ← hl3, ← hl5, ← hl7, ← hl11, ← hl13, ← hl17,
      ← hl19]
    simp only [List.map_nil, List.prod_cons, List.prod_nil]

end Elkies28.Rel
end

-- Elkies28.Rel.BadAdapter
section
open scoped NumberField
open UniqueFactorizationMonoid

namespace Elkies28.Rel

open Elkies28

theorem padic_not_dvd_succ {p : ℕ} [Fact p.Prime] {N : ℤ} (hN : N ≠ 0) :
    ¬ (p : ℤ) ^ (padicValInt p N + 1) ∣ N := by
  rw [padicValInt_dvd_iff]
  rintro (h | h)
  · exact hN h
  · omega

theorem Nlin_ne_zero {A B : ℤ} (hβ : (A : 𝓞 K) + (B : 𝓞 K) * θ' ≠ 0) : BadKD.Nlin A B ≠ 0 := by
  rw [← BadKD.norm_linear]
  exact (Algebra.norm_ne_zero_iff (R := ℤ)).mpr hβ

noncomputable def twoP_of {p : ℕ} [Fact p.Prime] {Q1 Q2 : Ideal (𝓞 K)} {f2 e2 k : ℕ} {R : ℤ}
    (d : BadKD.TwoPrimes p Q1 Q2 1 f2 1 e2)
    (hm : ∀ (A B : ℤ) (j : ℕ), j < k → (p : ℤ) ^ j ∣ A + B * R → ¬ (p : ℤ) ^ (j + 1) ∣ A + B * R →
      multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j) : TwoP p R k e2 f2 where
  Q1 := Q1
  Q2 := Q2
  ne := d.ne
  span_eq := by
    have h := d.span_eq
    rw [pow_one] at h
    exact h
  complete := fun _ hP h => d.eq_of_mem hP h
  count1 := by
    intro inst A B n hβ hn h1 h2
    rw [BadKD.count_normalizedFactors_eq_multiplicity d.prime1 d.ne_bot1 (BadKD.span_singleton_ne_bot hβ)]
    exact hm A B n hn h1 h2
  count2 := by
    intro inst A B hβ
    have hN := Nlin_ne_zero hβ
    have hs := d.sum_linear A B (padicValInt_dvd (p := p) (BadKD.Nlin A B)) (padic_not_dvd_succ hN)
    rw [one_mul] at hs
    rw [BadKD.norm_linear,
      BadKD.count_normalizedFactors_eq_multiplicity d.prime1 d.ne_bot1 (BadKD.span_singleton_ne_bot hβ),
      BadKD.count_normalizedFactors_eq_multiplicity d.prime2 d.ne_bot2 (BadKD.span_singleton_ne_bot hβ)]
    exact hs.symm

noncomputable def threeP_of {p : ℕ} [Fact p.Prime] {Q1 Q2 Q3 : Ideal (𝓞 K)} {k : ℕ} {R1 R2 R3 : ℤ}
    (d : BadKD.ThreePrimes p Q1 Q2 Q3)
    (hm1 : ∀ (A B : ℤ) (j : ℕ), j < k → (p : ℤ) ^ j ∣ A + B * R1 → ¬ (p : ℤ) ^ (j + 1) ∣ A + B * R1 →
      multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j)
    (hm2 : ∀ (A B : ℤ) (j : ℕ), j < k → (p : ℤ) ^ j ∣ A + B * R2 → ¬ (p : ℤ) ^ (j + 1) ∣ A + B * R2 →
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j)
    (hm3 : ∀ (A B : ℤ) (j : ℕ), j < k → (p : ℤ) ^ j ∣ A + B * R3 → ¬ (p : ℤ) ^ (j + 1) ∣ A + B * R3 →
      multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j) : ThreeP p R1 R2 R3 k where
  Q0 := Q1
  Q1 := Q2
  Q2 := Q3
  ne01 := d.ne12
  ne02 := d.ne13
  ne12 := d.ne23
  span_eq := d.span_eq
  complete := fun _ hP h => d.eq_of_mem hP h
  count0 := by
    intro inst A B n hβ hn h1 h2
    rw [BadKD.count_normalizedFactors_eq_multiplicity d.prime1 d.ne_bot1 (BadKD.span_singleton_ne_bot hβ)]
    exact hm1 A B n hn h1 h2
  count1 := by
    intro inst A B n hβ hn h1 h2
    rw [BadKD.count_normalizedFactors_eq_multiplicity d.prime2 d.ne_bot2 (BadKD.span_singleton_ne_bot hβ)]
    exact hm2 A B n hn h1 h2
  count2 := by
    intro inst A B n hβ hn h1 h2
    rw [BadKD.count_normalizedFactors_eq_multiplicity d.prime3 d.ne_bot3 (BadKD.span_singleton_ne_bot hβ)]
    exact hm3 A B n hn h1 h2

noncomputable def badData : BadData where
  t2 := by
    haveI := BadKD.P2.fact
    refine twoP_of (R := (R2 : ℤ)) (k := 65) BadKD.P2.dec ?_
    intro A B j hj h1 h2
    have e : ((R2 : ℕ) : ℤ) = BadKD.P2.Rk := by norm_num [R2, BadKD.P2.Rk]
    rw [e] at h1 h2
    exact BadKD.P2.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t3 := by
    haveI := BadKD.P3.fact
    refine threeP_of (R1 := (R30 : ℤ)) (R2 := (R31 : ℤ)) (R3 := (R32 : ℤ)) (k := 41) BadKD.P3.dec ?_ ?_ ?_
    · intro A B j hj h1 h2
      have e : ((R30 : ℕ) : ℤ) = BadKD.P3.Rk1 := by norm_num [R30, BadKD.P3.Rk1]
      rw [e] at h1 h2
      exact BadKD.P3.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R31 : ℕ) : ℤ) = BadKD.P3.Rk2 := by norm_num [R31, BadKD.P3.Rk2]
      rw [e] at h1 h2
      exact BadKD.P3.mult_Q2 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R32 : ℕ) : ℤ) = BadKD.P3.Rk3 := by norm_num [R32, BadKD.P3.Rk3]
      rw [e] at h1 h2
      exact BadKD.P3.mult_Q3 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t5 := by
    haveI := BadKD.P5.fact
    refine threeP_of (R1 := (R50 : ℤ)) (R2 := (R51 : ℤ)) (R3 := (R52 : ℤ)) (k := 28) BadKD.P5.dec ?_ ?_ ?_
    · intro A B j hj h1 h2
      have e : ((R50 : ℕ) : ℤ) = BadKD.P5.Rk1 := by norm_num [R50, BadKD.P5.Rk1]
      rw [e] at h1 h2
      exact BadKD.P5.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R51 : ℕ) : ℤ) = BadKD.P5.Rk2 := by norm_num [R51, BadKD.P5.Rk2]
      rw [e] at h1 h2
      exact BadKD.P5.mult_Q2 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R52 : ℕ) : ℤ) = BadKD.P5.Rk3 := by norm_num [R52, BadKD.P5.Rk3]
      rw [e] at h1 h2
      exact BadKD.P5.mult_Q3 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t7 := by
    haveI := BadKD.P7.fact
    refine twoP_of (R := (R7 : ℤ)) (k := 23) BadKD.P7.dec ?_
    intro A B j hj h1 h2
    have e : ((R7 : ℕ) : ℤ) = BadKD.P7.Rk := by norm_num [R7, BadKD.P7.Rk]
    rw [e] at h1 h2
    exact BadKD.P7.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t11 := by
    haveI := BadKD.P11.fact
    refine twoP_of (R := (R11 : ℤ)) (k := 19) BadKD.P11.dec ?_
    intro A B j hj h1 h2
    have e : ((R11 : ℕ) : ℤ) = BadKD.P11.Rk := by norm_num [R11, BadKD.P11.Rk]
    rw [e] at h1 h2
    exact BadKD.P11.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t13 := by
    haveI := BadKD.P13.fact
    refine twoP_of (R := (R13 : ℤ)) (k := 18) BadKD.P13.dec ?_
    intro A B j hj h1 h2
    have e : ((R13 : ℕ) : ℤ) = BadKD.P13.Rk := by norm_num [R13, BadKD.P13.Rk]
    rw [e] at h1 h2
    exact BadKD.P13.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t17 := by
    haveI := BadKD.P17.fact
    refine twoP_of (R := (R17 : ℤ)) (k := 16) BadKD.P17.dec ?_
    intro A B j hj h1 h2
    have e : ((R17 : ℕ) : ℤ) = BadKD.P17.Rk := by norm_num [R17, BadKD.P17.Rk]
    rw [e] at h1 h2
    exact BadKD.P17.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t19 := by
    haveI := BadKD.P19.fact
    refine twoP_of (R := (R19 : ℤ)) (k := 16) BadKD.P19.dec ?_
    intro A B j hj h1 h2
    have e : ((R19 : ℕ) : ℤ) = BadKD.P19.Rk := by norm_num [R19, BadKD.P19.Rk]
    rw [e] at h1 h2
    exact BadKD.P19.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  sq48463 := by
    haveI := BadKD.P48463.fact
    exact ⟨BadKD.P48463.Q2, BadKD.P48463.dec.ne_bot2, BadKD.P48463.span_p⟩

end Elkies28.Rel
end

-- Cert.DenseSound
section
namespace Elkies28.Cert

theorem check_true {b p : Bool} (h : @Bool.rec (fun _ => Bool) false p b = true) :
    b = true ∧ p = true := by
  cases b
  · exact Bool.noConfusion h
  · exact ⟨rfl, h⟩

theorem mix_length (p : List Nat) (w m : Nat) : (mix p w m).length = w := by
  induction w generalizing m with
  | zero => rfl
  | succ w ih =>
    change (_ :: mix p w (Nat.shiftRight m 8)).length = _
    rw [List.length_cons, ih]

theorem valid_top {p : List Nat} {d i : Nat} (hv : valid p d i = true) (j : Nat)
    (hlo : i ≤ j) (hhi : j < i + p.length) :
    ∃ u ∈ p, u >>> d = 1 <<< j := by
  induction p generalizing i with
  | nil => simp at hhi; omega
  | cons u p ih =>
    have h : Nat.beq (Nat.shiftRight u d) (Nat.shiftLeft 1 i) = true ∧
        valid p d (Nat.succ i) = true := check_true hv
    rcases eq_or_lt_of_le hlo with he | he
    · subst j
      exact ⟨u, List.mem_cons_self, Nat.eq_of_beq_eq_true h.1⟩
    · rw [List.length_cons] at hhi
      obtain ⟨v, hm, hh⟩ := ih h.2 he (by omega)
      exact ⟨v, List.mem_cons_of_mem _ hm, hh⟩

theorem width_le (d : Nat) : width d ≤ d := by
  unfold width
  cases h : Nat.blt d 8
  · have hh : ¬ d < 8 := by rw [← Nat.blt_eq, h]; decide
    exact Nat.le_of_not_lt hh
  · exact le_rfl

variable {V : Type*} [CommGroup V] (v : Nat → V)
structure XorMap (v : Nat → V) : Prop where
  zero : v 0 = 1
  join : ∀ a b, v (Nat.xor a b) = v a * v b

variable {v}

lemma pick_one (hv : XorMap v) {p : List Nat} (hp : ∀ y ∈ p, v y = 1) (i : Nat) :
    v (pick p i) = 1 := by
  induction p generalizing i with
  | nil => exact hv.zero
  | cons y t ih =>
    have h := ih (fun z hz => hp z (List.mem_cons_of_mem y hz)) (Nat.shiftRight i 1)
    change v (@Bool.rec (fun _ => Nat)
      (Nat.xor y (pick t (Nat.shiftRight i 1))) (pick t (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)) = 1
    cases Nat.beq (Nat.land i 1) 0
    · change v (Nat.xor y (pick t (Nat.shiftRight i 1))) = 1
      rw [hv.join, hp y List.mem_cons_self, h, one_mul]
    · exact h

lemma step_preserves (hv : XorMap v) {p : List Nat} (hp : ∀ y ∈ p, v y = 1)
    {f : Nat → Nat} (hf : ∀ x, v (f x) = v x) (d x : Nat) :
    v (step p f d x) = v x := by
  have ht (i : Nat) : v (table p i) = 1 := by
    cases i with
    | zero => exact hv.zero
    | succ n => exact pick_one hv hp (n+1)
  rw [step, elim, hv.join, ht, mul_one, hf]

lemma fetch_one {f r : Nat → Nat} (hf : ∀ x, v (f x) = v x) (w i : Nat)
    (hr : ∀ j, i ≤ j → j < i+w → v (r j) = 1) :
    ∀ y ∈ fetch r f w i, v y = 1 := by
  induction w generalizing i with
  | zero => simp [show fetch r f 0 i = [] by rfl]
  | succ w ih =>
    change ∀ y ∈ f (r i) :: fetch r f w (i+1), v y = 1
    rw [List.forall_mem_cons]
    refine ⟨(hf _).trans (hr i le_rfl (by omega)), ih (i+1) ?_⟩
    exact fun j hj hj' => hr j (by omega) (by omega)

lemma mix_one (hv : XorMap v) {p : List Nat} (hp : ∀ y ∈ p, v y = 1) (w m : Nat) :
    ∀ y ∈ mix p w m, v y = 1 := by
  induction w generalizing m with
  | zero => simp [show mix p 0 m = [] by rfl]
  | succ w ih =>
    change ∀ y ∈ pick p (Nat.land m 255) :: mix p w (Nat.shiftRight m 8), v y = 1
    rw [List.forall_mem_cons]
    exact ⟨pick_one hv hp _, ih _⟩

theorem rank_sound (hv : XorMap v) (r : Nat → Nat) (last : Nat) {d : Nat}
    (hd : d ≤ last) {f : Nat → Nat} (hf : ∀ x, v (f x) = v x)
    (hr : ∀ j, last-d ≤ j → j < last → v (r j) = 1)
    (code : List Nat) (h : rankTest r last code d f = true) :
    ∀ j, j < d → ∃ u, u >>> j = 1 ∧ v u = 1 := by
  induction code generalizing d f with
  | nil =>
    have hd0 : d = 0 := Nat.eq_of_beq_eq_true h
    exact fun _ h => by omega
  | cons m t ih =>
    let p := segment r f last d m
    let k := d - width d
    have hw := width_le d
    have hh : valid p k 0 = true ∧ rankTest r last t k (step p f k) = true :=
      check_true h
    have hp : ∀ y ∈ p, v y = 1 := by
      apply mix_one hv
      refine fetch_one hf (width d) (last-d) ?_
      exact fun j hj hj' => hr j hj (by omega)
    have hk : k + width d = d := Nat.sub_add_cancel hw
    intro j hj
    rcases lt_or_ge j k with h1 | h1
    · exact ih (by omega) (step_preserves hv hp hf k)
        (fun a h₁ h₂ => hr a (by omega) h₂) hh.2 j h1
    · have hlen : p.length = width d := mix_length _ _ _
      obtain ⟨u, hu, hb⟩ := valid_top hh.1 (j-k) (by omega) (by omega)
      refine ⟨u, ?_, hp u hu⟩
      calc
        u >>> j = u >>> k >>> (j-k) := by rw [← Nat.shiftRight_add, Nat.add_sub_of_le h1]
        _ = 1 := by rw [hb, Nat.shiftLeft_shiftRight]

theorem zeros_sound {r : Nat → Nat} {n : Nat} (h : zeros r n = true) :
    ∀ j < n, r j = 0 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    have h' : Nat.beq (r n) 0 = true ∧ zeros r n = true := check_true h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h1 | h1
    · rw [h1]; exact Nat.eq_of_beq_eq_true h'.1
    · exact ih h'.2 j h1
end Elkies28.Cert
end

-- Cert.Slice
section
namespace Elkies28.Cert
open Elkies28.Rel

def full : Tree → Nat → Bool
  | .b _, n => Nat.beq n 0
  | .n _ _, 0 => false
  | .n a b, n+1 => full a n && full b n

theorem left_at (a b : Tree) {n lo i : Nat} (ha : 2^(n+1) ∣ lo)
    (hl : lo ≤ i) (hr : i < lo + 2^n) :
    get (.n a b) n i = get a (n-1) i := by
  obtain ⟨k, rfl⟩ := ha
  have eq : 2^(n+1) * k = (2*k) * 2^n := by rw [pow_succ]; ring
  rw [eq] at hl hr
  have hd : i / 2^n = 2*k := Nat.div_eq_of_lt_le hl (by rw [add_mul, one_mul]; exact hr)
  have hb : Nat.beq (Nat.land (Nat.shiftRight i n) 1) 0 = true := by
    rw [Nat.beq_eq, Nat.land_eq, Nat.and_one_is_mod, Nat.shiftRight_eq,
      Nat.shiftRight_eq_div_pow, hd]
    omega
  change @Bool.rec (fun _ => Nat) (get b (n-1) i) (get a (n-1) i)
    (Nat.beq (Nat.land (Nat.shiftRight i n) 1) 0) = _
  rw [hb]

theorem right_at (a b : Tree) {n lo i : Nat} (ha : 2^(n+1) ∣ lo)
    (hl : lo + 2^n ≤ i) (hr : i < lo + 2^(n+1)) :
    get (.n a b) n i = get b (n-1) i := by
  obtain ⟨k,rfl⟩ := ha
  have hd : i / 2^n = 2*k+1 := by
    apply Nat.div_eq_of_lt_le
    · rw [show (2*k+1) * 2^n = 2^(n+1)*k + 2^n by rw [pow_succ]; ring]
      exact hl
    · rw [show (2*k+1+1) * 2^n = 2^(n+1)*k + 2^(n+1) by rw [pow_succ]; ring]
      exact hr
  have hb : Nat.beq (Nat.land (Nat.shiftRight i n) 1) 0 = false := by
    rw [Nat.land_eq, Nat.and_one_is_mod, Nat.shiftRight_eq,
      Nat.shiftRight_eq_div_pow, hd, show (2*k+1) % 2 = 1 by omega]
    rfl
  change @Bool.rec (fun _ => Nat) (get b (n-1) i) (get a (n-1) i)
    (Nat.beq (Nat.land (Nat.shiftRight i n) 1) 0) = _
  rw [hb]

theorem splitAlign {n lo : Nat} (ha : 2^(n+1) ∣ lo) :
    2^n ∣ lo ∧ 2^n ∣ lo + 2^n := by
  have h := dvd_trans (pow_dvd_pow (2 : Nat) (Nat.le_succ n)) ha
  exact ⟨h,dvd_add h (dvd_refl _)⟩

theorem batch_node {c p a b : Tree} {d i : Nat}
    (hl : batch c p a (d-1) i = true)
    (hr : batch c p b (d-1) (i+2^d) = true) : batch c p (.n a b) d i = true := by
  change @Bool.rec (fun _ => Bool) false (batch c p b (d-1) (i + (1 <<< d)))
    (batch c p a (d-1) i) = true
  rw [hl, Nat.one_shiftLeft]
  exact hr

theorem batch_sound (c p s : Tree) (n lo : Nat) (ha : 2^n ∣ lo) (hf : full s n = true)
    (hb : batch c p s (n-1) lo = true) :
    ∀ i, lo ≤ i → i < lo + 2^n → i < 62295 → checked c p i (get s (n-1) i) = true := by
  induction s generalizing n lo with
  | b z =>
    have hn : n = 0 := Nat.eq_of_beq_eq_true hf
    subst n
    intro i hl hr hi
    rw [pow_zero] at hr
    have ei : i = lo := by omega
    subst i
    change @Bool.rec (fun _ => Bool) true (checked c p lo z) (Nat.blt lo 62295) = true at hb
    rw [(Nat.blt_eq).mpr hi] at hb
    exact hb
  | n a b l r =>
    cases n with
    | zero => exact Bool.noConfusion hf
    | succ n =>
      rw [full, Bool.and_eq_true] at hf
      change @Bool.rec (fun _ => Bool) false (batch c p b (n-1) (lo+(1 <<< n)))
        (batch c p a (n-1) lo) = true at hb
      rw [Nat.one_shiftLeft] at hb
      have he := check_true hb
      intro i hl hr hi
      rcases lt_or_ge i (lo+2^n) with h | h
      · rw [Nat.succ_sub_one, left_at a b ha hl h]
        exact l n lo (splitAlign ha).1 hf.1 he.1 i hl h hi
      · rw [Nat.succ_sub_one, right_at a b ha h hr]
        apply r n (lo+2^n) (splitAlign ha).2 hf.2 he.2 i h _ hi
        rw [pow_succ] at hr
        omega

theorem same_eq {xs ys : List Nat} (h : same xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => exact Bool.noConfusion h
  | cons x xs ih =>
    cases ys with
    | nil => exact Bool.noConfusion h
    | cons y ys =>
      rw [same, Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1, ih h.2]

variable {V : Type*} [CommGroup V]
def Law (cls : Nat → V) (i z : Nat) : Prop :=
  (∀ j ∈ seq z, j < bound i) ∧
  (i < 9265 → ((seq z).map cls).prod = 1) ∧
  (9265 ≤ i → cls i = ((seq z).map cls).prod)

lemma product_insert (cls : Nat → V) (z i : Nat) (xs : List Nat) :
    (((xs.take z) ++ i :: xs.drop z).map cls).prod = cls i * (xs.map cls).prod := by
  rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons,
    mul_left_comm, ← List.prod_append, ← List.map_append, List.take_append_drop]

theorem checked_sound {c p : Tree} (cls : Nat → V)
    (hv : ∀ x : V, x*x=1)
    (hw : ∀ w, goodOK Data.exc w = true → badOK badSpec w = true →
      ((rowOf badSpec w).map cls).prod = 1)
    {i z : Nat} (h : checked c p i z = true) :
    Law (fun j => cls (colAt c j)) i z := by
  unfold checked at h
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  have he := hw _ h.2.2.1 h.2.2.2
  rw [← same_eq h.2.1, List.map_map] at he
  let f (i : Nat) := cls (colAt c i)
  change ((slotList i z (seq z)).map f).prod = 1 at he
  refine ⟨h.1, fun hi => ?_, fun hi => ?_⟩
  · simp only [slotList, (Nat.blt_eq).mpr hi, Bool.cond_true] at he
    exact he
  · have hb : Nat.blt i 9265 = false := by
      cases hh : Nat.blt i 9265
      · rfl
      · rw [Nat.blt_eq] at hh
        omega
    simp only [slotList, hb, Bool.cond_false, product_insert] at he
    change f i = ((seq z).map f).prod
    calc
      f i = f i * (f i * ((seq z).map f).prod) := by rw [he, mul_one]
      _ = _ := by rw [← mul_assoc, hv, one_mul]
end Elkies28.Cert
end

-- Cert.Spread
section
namespace Elkies28.Cert

lemma sel_eval (f : Nat → Nat) (i : Nat) : sel f i = f i := by
  cases i <;> rfl

lemma extend_left (l : Tree) (d lo : Nat) (f : Nat → Nat) {v : Nat} (hv : v < lo) :
    extend l d lo f v = f v := by
  rw [extend, (Nat.blt_eq).mpr hv]
  rfl

lemma extend_right (l : Tree) (d lo : Nat) (f : Nat → Nat) {v : Nat} (hv : lo ≤ v) :
    extend l d lo f v = get l d v := by
  unfold extend
  cases h : Nat.blt v lo
  · rfl
  · rw [Nat.blt_eq] at h
    omega

variable {V : Type*} [CommGroup V] {v w : Nat → V}

theorem fold_prod (hv : XorMap v) (f : Nat → Nat) (n b : Nat) :
    v (foldBit f n b) = ((seqN n b).map (fun i => v (f i))).prod := by
  induction n generalizing b with
  | zero => exact hv.zero
  | succ n ih =>
    change v (@Bool.rec (fun _ => Nat)
      (Nat.xor (sel f (Nat.land b 65535)) (foldBit f n (Nat.shiftRight b 16))) 0
      (Nat.beq b 1)) =
      ((@Bool.rec (fun _ => List Nat) (Nat.land b 65535 :: seqN n (Nat.shiftRight b 16))
        [] (Nat.beq b 1)).map _).prod
    cases Nat.beq b 1
    · change v (Nat.xor (sel f (Nat.land b 65535)) (foldBit f n (Nat.shiftRight b 16))) =
        ((Nat.land b 65535 :: seqN n (Nat.shiftRight b 16)).map _).prod
      rw [hv.join, sel_eval, ih, List.map_cons, List.prod_cons]
    · exact hv.zero

lemma fold_pair (hv : XorMap v) (hw : XorMap w) (c : Nat → V) (f g : Nat → Nat) (z : Nat)
    (he : ∀ j ∈ seq z, v (f j) * w (g j) = c j) :
    v (foldBit f 30 (wires z)) * w (foldBit g 30 (wires z)) = ((seq z).map c).prod := by
  rw [fold_prod hv, fold_prod hw, ← List.prod_map_mul]
  exact congrArg List.prod (List.map_congr_left he)

lemma pred_lt {i z : Nat} {c : Nat → V} (h : Law c i z) (hi : 9265 ≤ i) :
    ∀ j ∈ seq z, j < i := by
  intro j hj
  have h1 := h.1 j hj
  unfold bound at h1
  cases e : Nat.blt i 9265
  · rw [e] at h1
    exact h1
  · rw [Nat.blt_eq] at e
    omega

theorem spread (hv : XorMap v) (hw : XorMap w) (c : Nat → V)
    (a b : Nat → Nat) (hs : ∀ j < 9265, v (a j) * w (b j) = c j)
    (s : Tree) (n lo : Nat) (ha : 2^n ∣ lo) (hf : full s n = true)
    (hdata : ∀ i, lo ≤ i → i < lo + 2^n → i < 48326 → Law c i (get s (n-1) i))
    (f g : Nat → Nat) (hfg : ∀ j < lo, v (f j) * w (g j) = c j) :
    ∀ i, lo ≤ i → i < lo + 2^n → i < 48326 →
      v (get (solve a s (n-1) lo f) (n-1) i) *
        w (get (solve b s (n-1) lo g) (n-1) i) = c i := by
  induction s generalizing n lo f g with
  | b z =>
    have hn : n = 0 := Nat.eq_of_beq_eq_true hf
    subst n
    intro i hl hr hi
    rw [pow_zero] at hr
    have ei : i = lo := by omega
    subst i
    have hrow : Law c lo z := hdata lo le_rfl (by omega) hi
    change v (@Bool.rec (fun _ => Nat) (foldBit f 30 (wires z)) (a lo) (Nat.blt lo 9265)) *
      w (@Bool.rec (fun _ => Nat) (foldBit g 30 (wires z)) (b lo) (Nat.blt lo 9265)) = _
    cases hbl : Nat.blt lo 9265
    · have hlo : 9265 ≤ lo := by
        have ht : ¬ lo < 9265 := by rw [← Nat.blt_eq, hbl]; decide
        omega
      exact (fold_pair hv hw c f g z (fun j hj => hfg j (pred_lt hrow hlo j hj))).trans
        (hrow.2.2 hlo).symm
    · exact hs lo ((Nat.blt_eq).mp hbl)
  | n l r il ir =>
    cases n with
    | zero => exact Bool.noConfusion hf
    | succ n =>
      rw [full, Bool.and_eq_true] at hf
      have hh := il n lo (splitAlign ha).1 hf.1
        (fun j hj hj' hmax => by
          rw [← left_at l r ha hj hj']
          exact hdata j hj (by rw [pow_succ]; omega) hmax) f g hfg
      intro i hl hr hi
      let u := solve a l (n-1) lo f
      let t := solve b l (n-1) lo g
      let F := extend u (n-1) lo f
      let G := extend t (n-1) lo g
      change v (get (.n u (solve a r (n-1) (lo + (1 <<< n)) F)) n i) *
        w (get (.n t (solve b r (n-1) (lo + (1 <<< n)) G)) n i) = _
      rw [Nat.one_shiftLeft]
      rcases lt_or_ge i (lo + 2^n) with h | h
      · rw [left_at _ _ ha hl h, left_at _ _ ha hl h]
        exact hh i hl h hi
      · rw [right_at _ _ ha h hr, right_at _ _ ha h hr]
        have hx (j : Nat) (hj : j < lo + 2^n) : v (F j) * w (G j) = c j := by
          dsimp only [F,G]
          rcases lt_or_ge j lo with h1 | h1
          · rw [extend_left _ _ _ _ h1, extend_left _ _ _ _ h1]
            exact hfg j h1
          · rw [extend_right _ _ _ _ h1, extend_right _ _ _ _ h1]
            exact hh j h1 hj (by omega)
        refine ir n (lo+2^n) (splitAlign ha).2 hf.2 ?_ F G hx i h ?_ hi
        · intro j hj hj' hmax
          have h2 : j < lo + 2^(n+1) := by rw [pow_succ]; omega
          rw [← right_at l r ha hj h2]
          exact hdata j (by omega) h2 hmax
        · rw [pow_succ] at hr
          omega

theorem core_equations (hv : XorMap v) (hw : XorMap w) (c : Nat → V)
    (a b : Nat → Nat) (hs : ∀ j < 9265, v (a j) * w (b j) = c j)
    (s : Tree) (hf : full s 16 = true)
    (hdata : ∀ i < 62295, Law c i (get s 15 i)) :
    ∀ i < 9265, v (raw s a i) * w (raw s b i) = 1 := by
  have hc := spread hv hw c a b hs s 16 0 (dvd_zero _) hf
    (fun i _ _ h => hdata i (by omega)) (fun _ => 0) (fun _ => 0) (by omega)
  intro i hi
  have he := hdata i (by omega)
  refine (fold_pair hv hw c (advance s a) (advance s b) _ ?_).trans (he.2.1 hi)
  intro j hj
  have h := he.1 j hj
  rw [bound, (Nat.blt_eq).mpr hi, Bool.cond_true] at h
  exact hc j (Nat.zero_le _) (by norm_num; omega) h

end Elkies28.Cert
end

-- Cert.CoreSound
section
namespace Elkies28.Cert
variable {V : Type*} [CommGroup V]

def val (cls : ℕ → V) (k w : ℕ) : V :=
  ∏ j ∈ Finset.range k, if w.testBit j = true then cls j else 1

theorem val_zero (cls : ℕ → V) (k : ℕ) : val cls k 0 = 1 := by
  unfold val
  exact Finset.prod_eq_one (fun j _ => by simp)

theorem val_xor (hV : ∀ x : V, x * x = 1) (cls : ℕ → V) (k a b : ℕ) :
    val cls k (Nat.xor a b) = val cls k a * val cls k b := by
  unfold val
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  have hx : (Nat.xor a b).testBit j = (a.testBit j ^^ b.testBit j) := Nat.testBit_xor a b j
  rw [hx]
  cases a.testBit j <;> cases b.testBit j <;> simp [hV]

theorem val_two_pow (cls : ℕ → V) (k t : ℕ) (ht : t < k) : val cls k (2 ^ t) = cls t := by
  unfold val
  rw [Finset.prod_eq_single t]
  · simp [Nat.testBit_two_pow_self]
  · intro j _ hj
    simp [hj.symm]
  · intro h
    exact absurd (Finset.mem_range.mpr ht) h

theorem val_of_top (cls : ℕ → V) (k j : ℕ) (hj : j < k) (u : ℕ) (hu : Nat.shiftRight u j = 1)
    (hlow : ∀ i, i < j → cls i = 1) : val cls k u = cls j := by
  have hu' : u >>> j = 1 := hu
  have hbit : ∀ i, u.testBit (j + i) = Nat.testBit 1 i := by
    intro i
    rw [← Nat.testBit_shiftRight, hu']
  unfold val
  rw [Finset.prod_eq_single j]
  · have h0 : u.testBit j = true := by
      have h1 := hbit 0
      rw [Nat.add_zero] at h1
      rw [h1]
      decide
    simp [h0]
  · intro i _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp [hlow i hlt]
    · have hf : u.testBit i = false := by
        have h1 := hbit (i - j)
        rw [show j + (i - j) = i from by omega] at h1
        rw [h1]
        exact Bool.eq_false_iff.mpr (fun ht => by
          have h2 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht
          omega)
      simp [hf]
  · intro h
    exact absurd (Finset.mem_range.mpr hj) h

theorem val_all (c : Nat → V) (k : Nat) (hc : ∀ i < k, c i = 1) (u : Nat) :
    val c k u = 1 := by
  unfold val
  exact Finset.prod_eq_one (fun j hj => by simp [hc j (Finset.mem_range.mp hj)])

theorem val_map (hV : ∀ x : V, x*x=1) (c : Nat → V) (k : Nat) : XorMap (val c k) :=
  ⟨val_zero _ _, val_xor hV _ _⟩

theorem isolate (hV : ∀ x : V, x*x=1) (c : Nat → V)
    {r : Nat → Nat} {last d : Nat} {code : List Nat} (hd : d ≤ last)
    (hv : ∀ j, last-d ≤ j → j < last → val c d (r j) = 1)
    (h : rankTest r last code d (fun j => j) = true) :
    ∀ i < d, c i = 1 := by
  have hp := rank_sound (val_map hV c d) r last hd (fun _ => rfl) hv code h
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨u,hu,hv⟩ := hp i hi
    exact (val_of_top c d i hi u hu (fun j hj => ih j hj (hj.trans hi))).symm.trans hv

theorem seed_pair (hV : ∀ x : V, x*x=1) (c : Nat → V) (x : Tree)
    (d : Nat → V) (hd : ∀ j, d j = c (j+4657) * val c 4657 (get x 12 j))
    (i : Nat) (hi : i < 9265) :
    val d 4608 (high i) * val c 4657 (low x i) = c i := by
  unfold high low
  cases h : Nat.blt i 4657
  · have hi' : 4657 ≤ i := by
      have : ¬ i < 4657 := by rw [← Nat.blt_eq, h]; decide
      omega
    change val d 4608 (1 <<< (i-4657)) * val c 4657 (get x 12 (i-4657)) = c i
    rw [Nat.one_shiftLeft, val_two_pow _ _ _ (by omega), hd, Nat.sub_add_cancel hi',
      mul_assoc, hV, mul_one]
  · change val d 4608 0 * val c 4657 (1 <<< i) = c i
    rw [val_zero, one_mul, Nat.one_shiftLeft, val_two_pow _ _ _ ((Nat.blt_eq).mp h)]

theorem matrix_sound (hV : ∀ x : V, x*x=1) (c : Nat → V) (s x : Tree)
    (hf : full s 16 = true) (hdata : ∀ i < 62295, Law c i (get s 15 i))
    (p q : List Nat) (ha : partA s p = true) (hb : partB s x q = true) :
    ∀ i < 62295, c i = 1 := by
  let d (j : Nat) := c (j+4657) * val c 4657 (get x 12 j)
  have he := core_equations (val_map hV d 4608) (val_map hV c 4657) c high (low x)
    (seed_pair hV c x d (fun _ => rfl)) s hf hdata
  have hq : zeros (raw s (low x)) 4608 = true ∧
      rankTest (raw s (low x)) 9265 q 4657 (fun i => i) = true := check_true hb
  have hd : ∀ i < 4608, d i = 1 := by
    refine isolate hV d (r := raw s high) (last := 4608) (code := p) le_rfl ?_ ha
    intro j _ hj
    have ht := he j (by omega)
    rw [zeros_sound hq.1 _ hj, val_zero, mul_one] at ht
    exact ht
  have hc : ∀ i < 4657, c i = 1 := by
    refine isolate hV c (by norm_num : 4657 ≤ 9265) ?_ hq.2
    intro j _ hj
    have ht := he j hj
    rw [val_all _ _ hd, one_mul] at ht
    exact ht
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_or_ge i 9265 with hj | hj
    · have ht := seed_pair hV c x d (fun _ => rfl) i hj
      rw [val_all _ _ hd, val_all _ _ hc, one_mul] at ht
      exact ht.symm
    · have ht := hdata i hi
      rw [ht.2.2 hj]
      apply List.prod_eq_one
      intro z hz
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
      have hk' := pred_lt ht hj k hk
      exact ih k hk' (hk'.trans hi)

theorem compact_sound (hV : ∀ x : V, x*x=1) (cls : Nat → V) (s c u x : Tree)
    (hf : full s 16 = true) (hbatch : batch c u s 15 0 = true)
    (hw : ∀ w, Rel.goodOK Rel.Data.exc w = true → Rel.badOK Rel.badSpec w = true →
      ((Rel.rowOf Rel.badSpec w).map cls).prod = 1)
    (p q : List Nat) (ha : partA s p = true) (hb : partB s x q = true) :
    ∀ i < 62295, cls (colAt c i) = 1 := by
  apply matrix_sound hV (fun j => cls (colAt c j)) s x hf _ p q ha hb
  intro i hi
  exact checked_sound cls hV hw (batch_sound c u s 16 0 (dvd_zero _) hf hbatch i
    (Nat.zero_le _) (by norm_num; omega) hi)
end Elkies28.Cert
end
