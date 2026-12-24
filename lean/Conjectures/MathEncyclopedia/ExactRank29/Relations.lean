import Mathlib
import Conjectures.MathEncyclopedia.ExactRank29.Defs
import Conjectures.MathEncyclopedia.ExactRank29.FieldDisc
import Conjectures.MathEncyclopedia.ExactRank29.BachMixedSignature
import Conjectures.MathEncyclopedia.ExactRank29.Engine
import Conjectures.MathEncyclopedia.ExactRank29.Primes
import Conjectures.MathEncyclopedia.ExactRank29.Factors

section
namespace Elkies29.Rel

theorem blt_false {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  by_contra hc
  have h' : Nat.blt a b = true := by rw [Nat.blt_eq]; omega
  rw [h] at h'
  exact Bool.false_ne_true h'

theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hc
  have h' : Nat.ble a b = true := by rw [Nat.ble_eq]; omega
  rw [h] at h'
  exact Bool.false_ne_true h'

theorem beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro hab
  have h' : Nat.beq a b = true := by rw [Nat.beq_eq]; exact hab
  rw [h] at h'
  exact Bool.false_ne_true h'

theorem allLt_spec {f : ℕ → Bool} : ∀ {n : ℕ}, allLt f n = true → ∀ i < n, f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    rw [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact allLt_spec h.2 i hlt
    · exact h.1

theorem allLt_eq_false {f : ℕ → Bool} {n : ℕ} (h : allLt f n = false) : ∃ i < n, f i = false := by
  induction n with
  | zero => exact absurd h (by simp [allLt])
  | succ n ih =>
    rw [allLt, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · exact ⟨n, Nat.lt_succ_self n, h⟩
    · obtain ⟨i, hi, hf⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hf⟩

theorem elemB_spec {c : ℕ} : ∀ {l : List ℕ}, elemB c l = true → c ∈ l
  | [], h => absurd h (by simp [elemB])
  | x :: xs, h => by
    rw [elemB, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (elemB_spec h)

theorem elemB_false {c : ℕ} : ∀ {l : List ℕ}, elemB c l = false → c ∉ l
  | [], _, hm => absurd hm List.not_mem_nil
  | x :: xs, h, hm => by
    rw [elemB, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact beq_false h.1 rfl
    · exact elemB_false h.2 hm'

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

theorem smallMaskOK_true : smallMaskOK = true := by decide +kernel

theorem QbigOK_true : QbigOK = true := by decide +kernel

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

theorem prime_of_primeOK {p : ℕ} (h : primeOK p = true) :
    p.Prime ∧ p < 1324801 ∧ p ∉ badPrimes := by
  rw [primeOK] at h
  cases hlt : Nat.blt p 2048
  · rw [hlt, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨hb, hg⟩ := h
    have hp2048 := blt_false hlt
    refine ⟨?_, hb, PTable.not_mem_badPrimes_of_gt (by omega)⟩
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
    rw [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h1
    exact ⟨prime_of_trialOK (by omega) h1.1, by omega, elemB_false h1.2⟩

theorem prodPow_ne_zero {L : List (ℕ × ℕ)} (hp : ∀ x ∈ L, x.1.Prime) :
    (L.map fun x => x.1 ^ x.2).prod ≠ 0 := by
  apply List.prod_ne_zero
  intro h0
  obtain ⟨z, hz, hz0⟩ := List.mem_map.mp h0
  exact (pow_ne_zero _ (hp z hz).ne_zero) hz0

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

theorem padicValNat_prodPow {L : List (ℕ × ℕ)} (hp : ∀ x ∈ L, x.1.Prime)
    (hnd : (L.map (·.1)).Nodup) :
    ∀ x ∈ L, multiplicity x.1 (L.map fun x => x.1 ^ x.2).prod = x.2 := by
  induction L with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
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

theorem prodPowZ_eq : ∀ ps fs : List ℕ, prodPowZ ps fs = ((ps.zip fs).map fun x => x.1 ^ x.2).prod
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, f :: fs => by
    rw [prodPowZ, prodPowZ_eq ps fs, List.zip_cons_cons, List.map_cons, List.prod_cons]
    rfl

def signedInt (sgn a : ℕ) : ℤ := if sgn = 0 then (a : ℤ) else -(a : ℤ)

theorem goodModOK_spec {sgn a B p r : ℕ} (h : goodModOK sgn a B p r = true) :
    (p : ℤ) ∣ signedInt sgn a + (B : ℤ) * (r : ℤ) := by
  unfold goodModOK at h
  unfold signedInt
  by_cases hs : sgn = 0
  · subst hs
    simp only [Nat.beq_refl, Bool.cond_true, Nat.beq_eq, ↓reduceIte] at h ⊢
    have hd : p ∣ a + B * r := Nat.dvd_of_mod_eq_zero h
    exact_mod_cast hd
  · have hb : Nat.beq sgn 0 = false := by
      cases hh : Nat.beq sgn 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) hs
    rw [hb, Bool.cond_false, Nat.beq_eq] at h
    simp only [hs, ↓reduceIte]
    have hm : (B * r) ≡ a [MOD p] := h
    have hd := Nat.modEq_iff_dvd.mp hm
    rw [← dvd_neg]
    convert hd using 1
    push_cast
    ring

theorem facsOK_spec {sgn a B : ℕ} : ∀ (l : List (ℕ × ℕ × ℕ)) {prev acc P Ng : ℕ},
    facsOK sgn a B l prev acc P Ng = true →
    (∀ x ∈ l, prev < x.1 ∧ x.1.Prime ∧ x.1 < 1324801 ∧ x.1 ∉ badPrimes ∧ x.2.1 < x.1 ∧
      (x.1 : ℤ) ∣ signedInt sgn a + (B : ℤ) * (x.2.1 : ℤ) ∧ ¬ (x.1 : ℤ) ∣ (B : ℤ)) ∧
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
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨hp, hplt, hpnb⟩ := prime_of_primeOK h2
    obtain ⟨ih1, ih2, ih3⟩ := facsOK_spec l h6
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with hxe | hx
      · subst hxe
        refine ⟨h1, hp, hplt, hpnb, h3, goodModOK_spec h4, ?_⟩
        intro hd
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

def normInt (sgn a B : ℕ) : ℤ :=
  (signedInt sgn a) ^ 3 - (signedInt sgn a) ^ 2 * (B : ℤ)
    - (A4 : ℤ) * (signedInt sgn a) * (B : ℤ) ^ 2 - (A6 : ℤ) * (B : ℤ) ^ 3

theorem normInt_eq (sgn a B : ℕ) : normInt sgn a B = (posPart sgn a B : ℤ) - (negPart sgn a B : ℤ) := by
  unfold normInt signedInt posPart negPart
  by_cases hs : sgn = 0
  · subst hs
    simp only [Nat.beq_refl, Bool.cond_true, ↓reduceIte]
    show (a : ℤ) ^ 3 - (a : ℤ) ^ 2 * (B : ℤ) - (A4 : ℤ) * (a : ℤ) * (B : ℤ) ^ 2 - (A6 : ℤ) * (B : ℤ) ^ 3 =
      ((a * (a * a) : ℕ) : ℤ) - ((a * a * B + (A4 * (a * (B * B)) + A6 * (B * (B * B))) : ℕ) : ℤ)
    push_cast
    ring
  · have hb : Nat.beq sgn 0 = false := by
      cases hh : Nat.beq sgn 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) hs
    rw [hb, Bool.cond_false]
    simp only [hs, ↓reduceIte]
    show (-(a : ℤ)) ^ 3 - (-(a : ℤ)) ^ 2 * (B : ℤ) - (A4 : ℤ) * (-(a : ℤ)) * (B : ℤ) ^ 2
        - (A6 : ℤ) * (B : ℤ) ^ 3 =
      ((A4 * (a * (B * B)) : ℕ) : ℤ) - ((a * (a * a) + (a * a * B + A6 * (B * (B * B))) : ℕ) : ℤ)
    push_cast
    ring

theorem lin_arith {sgn a B f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 : ℕ}
    {l : List (ℕ × ℕ × ℕ)}
    (h : facsOK sgn a B l 1
      (prodPowZ badPrimes [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11])
      (posPart sgn a B) (negPart sgn a B) = true) :
    normInt sgn a B ≠ 0 ∧
    (∀ x ∈ l, x.1.Prime ∧ x.1 < 1324801 ∧ x.1 ∉ badPrimes ∧ x.2.1 < x.1 ∧
      (x.1 : ℤ) ∣ signedInt sgn a + (B : ℤ) * (x.2.1 : ℤ) ∧ ¬ (x.1 : ℤ) ∣ (B : ℤ) ∧
      padicValInt x.1 (normInt sgn a B) = x.2.2) ∧
    (badPrimes ++ l.map (·.1)).Nodup ∧
    [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] =
      badPrimes.map (fun p => padicValInt p (normInt sgn a B)) ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ normInt sgn a B → q ∈ badPrimes ∨ q ∈ l.map (·.1)) := by
  obtain ⟨h1, h2, h3⟩ := facsOK_spec l h
  rw [← normInt_eq, prodPowZ_eq] at h3
  set L : List (ℕ × ℕ) :=
    badPrimes.zip [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] ++ l.map (fun x => (x.1, x.2.2))
    with hL
  have hprod : (normInt sgn a B).natAbs = (L.map fun x => x.1 ^ x.2).prod := by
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
    · exact PTable.badPrimes_prime x.1 hb
    · obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hg
      rw [← hyx]
      exact (h1 y hy).2.1
  have hnd : (L.map (·.1)).Nodup := by
    rw [hfst, List.nodup_append]
    refine ⟨by decide, h2.imp ne_of_lt, fun p hp q hq heq => ?_⟩
    subst heq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    exact (h1 y hy).2.2.2.1 hp
  have hval : ∀ x ∈ L, padicValInt x.1 (normInt sgn a B) = x.2 := by
    intro x hx
    rw [padicValInt, hprod]
    exact padicValNat_prodPow hprime hnd x hx
  have hNat0 : (normInt sgn a B).natAbs ≠ 0 := by
    rw [hprod]
    exact prodPow_ne_zero hprime
  refine ⟨fun h0 => hNat0 (by rw [h0]; rfl), ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, hx2, hx3, hx4, hx5, hx6, hx7⟩ := h1 x hx
    refine ⟨hx2, hx3, hx4, hx5, hx6, hx7, ?_⟩
    exact hval (x.1, x.2.2) (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  · rw [← hfst]; exact hnd
  · have hb : ∀ p f, (p, f) ∈ badPrimes.zip [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] →
        padicValInt p (normInt sgn a B) = f :=
      fun p f hpf => hval (p, f) (List.mem_append_left _ hpf)
    simp only [badPrimes, List.map_cons, List.map_nil]
    rw [hb 2 f0 (by simp [badPrimes]), hb 3 f1 (by simp [badPrimes]), hb 5 f2 (by simp [badPrimes]),
      hb 7 f3 (by simp [badPrimes]), hb 11 f4 (by simp [badPrimes]), hb 13 f5 (by simp [badPrimes]),
      hb 17 f6 (by simp [badPrimes]), hb 31 f7 (by simp [badPrimes]), hb 41 f8 (by simp [badPrimes]),
      hb 43 f9 (by simp [badPrimes]), hb 61 f10 (by simp [badPrimes]), hb 241 f11 (by simp [badPrimes])]
  · intro q hq hd
    have hd' : q ∣ (normInt sgn a B).natAbs := Int.natCast_dvd.mp hd
    rw [hprod] at hd'
    have := prime_dvd_prodPow hprime hq hd'
    rw [hfst] at this
    exact List.mem_append.mp this

theorem rootOK_spec {p r : ℕ} (h : rootOK p r = true) :
    (p : ℤ) ∣ (r : ℤ) ^ 3 + (r : ℤ) ^ 2 - (A4 : ℤ) * (r : ℤ) + (A6 : ℤ) := by
  rw [rootOK, Nat.beq_eq] at h
  have hm : (r * (r * r) + r * r + A6) ≡ (A4 * r) [MOD p] := h
  have hd := Nat.modEq_iff_dvd.mp hm
  rw [← dvd_neg]
  convert hd using 1
  push_cast
  ring

theorem splitOK_spec {p r1 r2 r3 : ℕ} (h : splitOK p r1 r2 r3 = true) :
    p.Prime ∧ p < 1324801 ∧ p ∉ badPrimes ∧ r1 < r2 ∧ r2 < r3 ∧ r3 < p ∧
      rootOK p r1 = true ∧ rootOK p r2 = true ∧ rootOK p r3 = true := by
  rw [splitOK] at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨hp, hplt, hpnb⟩ := prime_of_primeOK h1
  exact ⟨hp, hplt, hpnb, h2, h3, h4, h5, h6, h7⟩

theorem getRow_mem_or_nil : ∀ (rs : List (List ℕ)) (n : ℕ), getRow rs n ∈ rs ∨ getRow rs n = []
  | [], _ => Or.inr rfl
  | r :: _, 0 => Or.inl (List.mem_cons.mpr (Or.inl rfl))
  | _ :: rs, n + 1 => by
    rcases getRow_mem_or_nil rs n with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · exact Or.inr h

end Elkies29.Rel
end

section
open scoped NumberField

namespace Elkies29.Rel

open Conjectures.MathEncyclopedia.ExactRank29

noncomputable def relElt (sgn a B : ℕ) : 𝓞 K := (signedInt sgn a : 𝓞 K) + (((B : ℕ) : ℤ) : 𝓞 K) * θ'

theorem norm_relElt (sgn a B : ℕ) : Algebra.norm ℤ (relElt sgn a B) = normInt sgn a B :=
  (norm_θ' (signedInt sgn a) ((B : ℕ) : ℤ)).trans (by unfold normInt A4 A6; push_cast; ring)

theorem relElt_ne_zero {sgn a B : ℕ} (h : normInt sgn a B ≠ 0) : relElt sgn a B ≠ 0 := by
  intro h0
  apply h
  rw [← norm_relElt, h0]
  exact Algebra.norm_zero

variable {V : Type*} [CommGroup V]

def BadSound (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V) (bs : BadSpec) : Prop :=
  (∀ r ∈ bs.rat, (r.map cls).prod = 1) ∧
  ∀ sgn a B : ℕ, ∀ hs : List ℕ, relElt sgn a B ≠ 0 →
    bs.ok sgn a B (badPrimes.map fun p => padicValInt p (normInt sgn a B)) hs = true →
    ((bs.row sgn a B (badPrimes.map fun p => padicValInt p (normInt sgn a B)) hs).map cls).prod =
      (badPrimes.map fun p => π (localClass p (Ideal.span {relElt sgn a B}))).prod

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
    (hexp : ∀ p : ℕ, p.Prime → p ∉ badPrimes → ¬ p ∣ NumberField.RingOfIntegers.exponent θ')
    (hcls : ∀ p r : ℕ, p.Prime → p < 1324801 → p ∉ badPrimes → r < p →
      cls (colId p r) = π (idealClass (primeAbove θ' p (r : ℤ))))
    (bs : BadSpec) (hbs : BadSound π cls bs)
    {sgn a B f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 : ℕ} {hs : List ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hg : facsOK sgn a B l 1
      (prodPowZ badPrimes [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11])
      (posPart sgn a B) (negPart sgn a B) = true)
    (hb : bs.ok sgn a B [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] hs = true) :
    ((List.append (bs.row sgn a B [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] hs)
      (rowFac l [])).map cls).prod = 1 := by
  classical
  obtain ⟨hN, hfac, hnd, hfs, hall⟩ := lin_arith hg
  have hβ : relElt sgn a B ≠ 0 := relElt_ne_zero hN
  have hs' : ∀ q ∈ (badPrimes ++ l.map (·.1)).toFinset, q.Prime := by
    intro q hq
    rcases List.mem_append.mp (List.mem_toFinset.mp hq) with hq | hq
    · exact PTable.badPrimes_prime q hq
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      exact (hfac x hx).1
  have hprod := prod_localClass_span_singleton hβ (badPrimes ++ l.map (·.1)).toFinset hs'
    (fun q hq hd => List.mem_toFinset.mpr (List.mem_append.mpr (hall q hq (by rw [← norm_relElt]; exact hd))))
  rw [List.prod_toFinset _ hnd, List.map_append, List.prod_append] at hprod
  have h2 := congrArg π hprod
  rw [map_mul, map_one, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map] at h2
  have hgood : (List.map ((⇑π ∘ fun q => localClass q (Ideal.span {relElt sgn a B})) ∘
      fun x : ℕ × ℕ × ℕ => x.1) l).prod = (l.map fun x => cls (colId x.1 x.2.1) ^ x.2.2).prod := by
    congr 1
    apply List.map_congr_left
    intro x hx
    obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩ := hfac x hx
    have : Fact x.1.Prime := ⟨hx1⟩
    have hloc := localClass_span_linear (α := θ') (hexp x.1 hx1 hx3) hx6 hx5 hβ
    have hloc' : localClass x.1 (Ideal.span {relElt sgn a B}) =
        idealClass (primeAbove θ' x.1 (x.2.1 : ℤ)) ^ padicValInt x.1 (Algebra.norm ℤ (relElt sgn a B)) := hloc
    rw [norm_relElt, hx7] at hloc'
    show π (localClass x.1 (Ideal.span {relElt sgn a B})) = _
    rw [hloc', map_pow, hcls x.1 x.2.1 hx1 hx2 hx3 hx4]
  rw [hgood] at h2
  rw [hfs] at hb ⊢
  show (List.map cls (bs.row sgn a B (badPrimes.map fun p => padicValInt p (normInt sgn a B)) hs ++
    rowFac l [])).prod = 1
  rw [List.map_append, List.prod_append, hbs.2 sgn a B hs hβ hb, rowFac_prod hV cls l [],
    List.map_nil, List.prod_nil, mul_one]
  exact h2

theorem not_dvd_sub_of_lt {p r s : ℕ} (hrs : r < s) (hs : s < p) : ¬ (p : ℤ) ∣ (r : ℤ) - (s : ℤ) := by
  intro hd
  have h1 : (s : ℤ) ≡ (r : ℤ) [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr hd
  have h2 : s ≡ r [MOD p] := Int.natCast_modEq_iff.mp h1
  have h3 := Nat.ModEq.eq_of_lt_of_lt h2 hs (lt_trans hrs hs)
  omega

theorem split_rowValid (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V)
    (hexp : ∀ p : ℕ, p.Prime → p ∉ badPrimes → ¬ p ∣ NumberField.RingOfIntegers.exponent θ')
    (hcls : ∀ p r : ℕ, p.Prime → p < 1324801 → p ∉ badPrimes → r < p →
      cls (colId p r) = π (idealClass (primeAbove θ' p (r : ℤ))))
    {p r1 r2 r3 : ℕ} (h : splitOK p r1 r2 r3 = true) :
    ([colId p r1, colId p r2, colId p r3].map cls).prod = 1 := by
  obtain ⟨hp, hplt, hpnb, h12, h23, h3p, hr1, hr2, hr3⟩ := splitOK_spec h
  have : Fact p.Prime := ⟨hp⟩
  have hroot : ∀ r : ℕ, rootOK p r = true → ((p : ℕ) : ℤ) ∣ (minpoly ℤ θ').eval (r : ℤ) := by
    intro r hr
    rw [minpoly_θ'_eval]
    have h0 := rootOK_spec hr
    unfold A4 A6 at h0
    exact h0
  have hspan := span_natCast_eq_prod_three (α := θ') (hexp p hp hpnb) finrank_K (hroot r1 hr1) (hroot r2 hr2)
    (hroot r3 hr3) (not_dvd_sub_of_lt h12 (lt_trans h23 h3p)) (not_dvd_sub_of_lt (lt_trans h12 h23) h3p)
    (not_dvd_sub_of_lt h23 h3p)
  have hp0 : p ≠ 0 := hp.ne_zero
  have hb1 := primeAbove_ne_bot θ' hp0 (r1 : ℤ)
  have hb2 := primeAbove_ne_bot θ' hp0 (r2 : ℤ)
  have hb3 := primeAbove_ne_bot θ' hp0 (r3 : ℤ)
  have hc := congrArg idealClass hspan
  rw [idealClass_span_singleton, idealClass_mul (mul_ne_zero hb1 hb2) hb3, idealClass_mul hb1 hb2] at hc
  have h' := congrArg π hc
  rw [map_one, map_mul, map_mul] at h'
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one, hcls p r1 hp hplt hpnb (lt_trans h12 (lt_trans h23 h3p)),
    hcls p r2 hp hplt hpnb (lt_trans h23 h3p), hcls p r3 hp hplt hpnb h3p, ← mul_assoc]
  exact h'.symm

theorem rowValid_of_ok (hV : ∀ x : V, x ^ 2 = 1) (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V)
    (hexp : ∀ p : ℕ, p.Prime → p ∉ badPrimes → ¬ p ∣ NumberField.RingOfIntegers.exponent θ')
    (hcls : ∀ p r : ℕ, p.Prime → p < 1324801 → p ∉ badPrimes → r < p →
      cls (colId p r) = π (idealClass (primeAbove θ' p (r : ℤ))))
    (exc : List ℕ) (hexc : ∀ c ∈ exc, cls c = 1) (bs : BadSpec) (hbs : BadSound π cls bs)
    (w : Row) (hg : goodOK exc w = true) (hb : badOK bs w = true) : ((rowOf bs w).map cls).prod = 1 := by
  cases w with
  | lin sgn a B bf bh facs =>
    simp only [goodOK, badOK, rowOf, linOK] at hg hb ⊢
    match bf, hg, hb with
    | [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11], hg, hb =>
      exact lin_rowValid hV π cls hexp hcls bs hbs hg hb
  | split p r1 r2 r3 =>
    simp only [goodOK, rowOf] at hg ⊢
    exact split_rowValid π cls hexp hcls hg
  | exc cid =>
    simp only [goodOK, rowOf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hg ⊢
    exact hexc cid (elemB_spec hg)
  | rat idx =>
    simp only [rowOf]
    rcases getRow_mem_or_nil bs.rat idx with hm | hm
    · exact hbs.1 _ hm
    · rw [hm, List.map_nil, List.prod_nil]

theorem chunk_rowValid (hV : ∀ x : V, x ^ 2 = 1) (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V)
    (hexp : ∀ p : ℕ, p.Prime → p ∉ badPrimes → ¬ p ∣ NumberField.RingOfIntegers.exponent θ')
    (hcls : ∀ p r : ℕ, p.Prime → p < 1324801 → p ∉ badPrimes → r < p →
      cls (colId p r) = π (idealClass (primeAbove θ' p (r : ℤ))))
    (exc : List ℕ) (hexc : ∀ c ∈ exc, cls c = 1) (bs : BadSpec) (hbs : BadSound π cls bs)
    (ws : List Row) (hg : chunkGoodOK exc ws = true) (hb : chunkBadOK bs ws = true) :
    ∀ r ∈ ws.map (rowOf bs), (r.map cls).prod = 1 := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
  unfold chunkGoodOK at hg
  unfold chunkBadOK at hb
  rw [List.all_eq_true] at hg hb
  exact rowValid_of_ok hV π cls hexp hcls exc hexc bs hbs w (hg w hw) (hb w hw)

end Elkies29.Rel
end

section
open scoped NumberField
open UniqueFactorizationMonoid

namespace Elkies29.Rel

open Conjectures.MathEncyclopedia.ExactRank29

theorem resid_dvd_iff {sgn p R a B n d : ℕ} (hp : 0 < p) (hd : d ∣ p ^ (n + 1)) :
    d ∣ resid sgn p R a B n ↔ (d : ℤ) ∣ signedInt sgn a + (B : ℤ) * (R : ℤ) := by
  have hM : 0 < p ^ (n + 1) := pow_pos hp _
  unfold resid signedInt
  by_cases hs : sgn = 0
  · subst hs
    simp only [Nat.beq_refl, Bool.cond_true, ↓reduceIte]
    show d ∣ (a + B * R) % p ^ (n + 1) ↔ (d : ℤ) ∣ (a : ℤ) + (B : ℤ) * (R : ℤ)
    rw [Nat.dvd_mod_iff hd, ← Int.natCast_dvd_natCast]
    push_cast
    rfl
  · have hb : Nat.beq sgn 0 = false := by
      cases hh : Nat.beq sgn 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) hs
    rw [hb, Bool.cond_false]
    simp only [hs, ↓reduceIte]
    have hlt : a % p ^ (n + 1) < p ^ (n + 1) := Nat.mod_lt _ hM
    have key : ∀ (M s t BR a : ℕ), t + s = a → s < M →
        ((BR + (M - s) : ℕ) : ℤ) = (-(a : ℤ) + (BR : ℤ)) + ((M : ℤ) + (t : ℤ)) := by
      intro M s t BR a h1 h2
      omega
    have hX := key (p ^ (n + 1)) (a % p ^ (n + 1)) (p ^ (n + 1) * (a / p ^ (n + 1))) (B * R) a
      (Nat.div_add_mod a _) hlt
    have hdz : (d : ℤ) ∣ ((p ^ (n + 1) : ℕ) : ℤ) + ((p ^ (n + 1) * (a / p ^ (n + 1)) : ℕ) : ℤ) :=
      dvd_add (Int.natCast_dvd_natCast.mpr hd) (Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_right hd _))
    show d ∣ (B * R + (p ^ (n + 1) - a % p ^ (n + 1))) % p ^ (n + 1) ↔
      (d : ℤ) ∣ -(a : ℤ) + (B : ℤ) * (R : ℤ)
    rw [Nat.dvd_mod_iff hd, ← Int.natCast_dvd_natCast, hX, dvd_add_left hdz, Nat.cast_mul]

theorem resid_lt {sgn p R a B n : ℕ} (hp : 0 < p) : resid sgn p R a B n < p ^ (n + 1) := by
  unfold resid
  by_cases hs : sgn = 0
  · subst hs
    simp only [Nat.beq_refl, Bool.cond_true]
    exact Nat.mod_lt _ (pow_pos hp _)
  · have hb : Nat.beq sgn 0 = false := by
      cases hh : Nat.beq sgn 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) hs
    rw [hb, Bool.cond_false]
    exact Nat.mod_lt _ (pow_pos hp _)

theorem valOK_spec {sgn p R k a B n : ℕ} (hp : 0 < p) (h : valOK sgn p R k a B n = true) :
    n < k ∧ (p : ℤ) ^ n ∣ signedInt sgn a + (B : ℤ) * (R : ℤ) ∧
      ¬ (p : ℤ) ^ (n + 1) ∣ signedInt sgn a + (B : ℤ) * (R : ℤ) := by
  unfold valOK at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h3' : p ^ n ∣ resid sgn p R a B n := Nat.dvd_of_mod_eq_zero h3
  refine ⟨h1, ?_, ?_⟩
  · have h4 := (resid_dvd_iff (sgn := sgn) (R := R) (a := a) (B := B) hp (pow_dvd_pow p (Nat.le_succ n))).mp h3'
    rwa [Nat.cast_pow] at h4
  · intro hd
    rw [← Nat.cast_pow] at hd
    have h4 := (resid_dvd_iff (sgn := sgn) (R := R) (a := a) (B := B) hp (dvd_refl (p ^ (n + 1)))).mpr hd
    exact absurd (Nat.le_of_dvd h2 h4) (not_le.mpr (resid_lt hp))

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
  t2 : TwoP 2 (R2 : ℤ) 73 2 1
  t3 : TwoP 3 (R3 : ℤ) 47 2 1
  t5 : TwoP 5 (R5 : ℤ) 33 2 1
  t7 : ThreeP 7 (R70 : ℤ) (R71 : ℤ) (R72 : ℤ) 27
  t11 : TwoP 11 (R11 : ℤ) 23 2 1
  t13 : TwoP 13 (R13 : ℤ) 21 2 1
  t17 : ThreeP 17 (R170 : ℤ) (R171 : ℤ) (R172 : ℤ) 20
  t31 : TwoP 31 (R31 : ℤ) 17 2 1
  t41 : TwoP 41 (R41 : ℤ) 16 1 2
  t43 : ThreeP 43 (R430 : ℤ) (R431 : ℤ) (R432 : ℤ) 15
  t61 : ThreeP 61 (R610 : ℤ) (R611 : ℤ) (R612 : ℤ) 14
  t241 : ThreeP 241 (R2410 : ℤ) (R2411 : ℤ) (R2412 : ℤ) 11
  sq233 : ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
    Ideal.span {((233 : ℕ) : 𝓞 K)} = primeAbove θ' 233 115 * J ^ 2
  sq4139 : ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
    Ideal.span {((4139 : ℕ) : 𝓞 K)} = primeAbove θ' 4139 1224 * J ^ 2

variable {V : Type*} [CommGroup V]

structure ClsBad (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V) (bd : BadData) : Prop where
  c65 : cls 65 = π (idealClass bd.t2.Q1)
  c66 : cls 66 = π (idealClass bd.t2.Q2)
  c97 : cls 97 = π (idealClass bd.t3.Q1)
  c98 : cls 98 = π (idealClass bd.t3.Q2)
  c161 : cls 161 = π (idealClass bd.t5.Q1)
  c162 : cls 162 = π (idealClass bd.t5.Q2)
  c225 : cls 225 = π (idealClass bd.t7.Q0)
  c226 : cls 226 = π (idealClass bd.t7.Q1)
  c227 : cls 227 = π (idealClass bd.t7.Q2)
  c353 : cls 353 = π (idealClass bd.t11.Q1)
  c354 : cls 354 = π (idealClass bd.t11.Q2)
  c417 : cls 417 = π (idealClass bd.t13.Q1)
  c418 : cls 418 = π (idealClass bd.t13.Q2)
  c545 : cls 545 = π (idealClass bd.t17.Q0)
  c546 : cls 546 = π (idealClass bd.t17.Q1)
  c547 : cls 547 = π (idealClass bd.t17.Q2)
  c993 : cls 993 = π (idealClass bd.t31.Q1)
  c994 : cls 994 = π (idealClass bd.t31.Q2)
  c1313 : cls 1313 = π (idealClass bd.t41.Q1)
  c1314 : cls 1314 = π (idealClass bd.t41.Q2)
  c1377 : cls 1377 = π (idealClass bd.t43.Q0)
  c1378 : cls 1378 = π (idealClass bd.t43.Q1)
  c1379 : cls 1379 = π (idealClass bd.t43.Q2)
  c1953 : cls 1953 = π (idealClass bd.t61.Q0)
  c1954 : cls 1954 = π (idealClass bd.t61.Q1)
  c1955 : cls 1955 = π (idealClass bd.t61.Q2)
  c7713 : cls 7713 = π (idealClass bd.t241.Q0)
  c7714 : cls 7714 = π (idealClass bd.t241.Q1)
  c7715 : cls 7715 = π (idealClass bd.t241.Q2)
  c233 : cls 488636531 = π (idealClass (primeAbove θ' 233 115))
  c4139 : cls 8680113352 = π (idealClass (primeAbove θ' 4139 1224))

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
    (π : ClassGroup (𝓞 K) →* V) {sgn a B n : ℕ} (hβ : relElt sgn a B ≠ 0)
    (hv : valOK sgn p R k a B n = true) :
    ∃ m : ℕ, padicValInt p (normInt sgn a B) = n + f2 * m ∧
      π (localClass p (Ideal.span {relElt sgn a B})) = π (idealClass t.Q1) ^ n * π (idealClass t.Q2) ^ m := by
  classical
  obtain ⟨hn, hd1, hd2⟩ := valOK_spec hp.pos hv
  have hc1 : Multiset.count t.Q1 (normalizedFactors (Ideal.span {relElt sgn a B})) = n :=
    t.count1 (signedInt sgn a) ((B : ℕ) : ℤ) n hβ hn hd1 hd2
  have hc2 : padicValInt p (Algebra.norm ℤ (relElt sgn a B)) =
      Multiset.count t.Q1 (normalizedFactors (Ideal.span {relElt sgn a B})) +
        f2 * Multiset.count t.Q2 (normalizedFactors (Ideal.span {relElt sgn a B})) :=
    t.count2 (signedInt sgn a) ((B : ℕ) : ℤ) hβ
  rw [norm_relElt, hc1] at hc2
  refine ⟨_, hc2, ?_⟩
  have h1 := localClass_eq_prod_pow_count (q := p) (Ideal.span {relElt sgn a B}) {t.Q1, t.Q2}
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
    (π : ClassGroup (𝓞 K) →* V) {sgn a B n0 n1 n2 : ℕ} (hβ : relElt sgn a B ≠ 0)
    (hv0 : valOK sgn p R0 k a B n0 = true) (hv1 : valOK sgn p R1 k a B n1 = true)
    (hv2 : valOK sgn p R2 k a B n2 = true) :
    π (localClass p (Ideal.span {relElt sgn a B})) =
      π (idealClass t.Q0) ^ n0 * π (idealClass t.Q1) ^ n1 * π (idealClass t.Q2) ^ n2 := by
  classical
  obtain ⟨hn0, hd01, hd02⟩ := valOK_spec hp.pos hv0
  obtain ⟨hn1, hd11, hd12⟩ := valOK_spec hp.pos hv1
  obtain ⟨hn2, hd21, hd22⟩ := valOK_spec hp.pos hv2
  have hc0 : Multiset.count t.Q0 (normalizedFactors (Ideal.span {relElt sgn a B})) = n0 :=
    t.count0 (signedInt sgn a) ((B : ℕ) : ℤ) n0 hβ hn0 hd01 hd02
  have hc1 : Multiset.count t.Q1 (normalizedFactors (Ideal.span {relElt sgn a B})) = n1 :=
    t.count1 (signedInt sgn a) ((B : ℕ) : ℤ) n1 hβ hn1 hd11 hd12
  have hc2 : Multiset.count t.Q2 (normalizedFactors (Ideal.span {relElt sgn a B})) = n2 :=
    t.count2 (signedInt sgn a) ((B : ℕ) : ℤ) n2 hβ hn2 hd21 hd22
  have h1 := localClass_eq_prod_pow_count (q := p) (Ideal.span {relElt sgn a B}) {t.Q0, t.Q1, t.Q2}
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
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := bd.t2.rat (by norm_num) (by norm_num) π
      rw [hV, mul_one] at h
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.c65]
      exact h
    · have h := bd.t3.rat (by norm_num) (by norm_num) π
      rw [hV, mul_one] at h
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.c97]
      exact h
    · have h := bd.t5.rat (by norm_num) (by norm_num) π
      rw [hV, mul_one] at h
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.c161]
      exact h
    · have h := bd.t7.rat (by norm_num) π
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
        List.prod_cons, List.prod_nil, mul_one, hc.c225, hc.c226, hc.c227, ← mul_assoc]
      exact h
    · have h := bd.t11.rat (by norm_num) (by norm_num) π
      rw [hV, mul_one] at h
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.c353]
      exact h
    · have h := bd.t13.rat (by norm_num) (by norm_num) π
      rw [hV, mul_one] at h
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.c417]
      exact h
    · have h := bd.t17.rat (by norm_num) π
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
        List.prod_cons, List.prod_nil, mul_one, hc.c545, hc.c546, hc.c547, ← mul_assoc]
      exact h
    · have h := bd.t31.rat (by norm_num) (by norm_num) π
      rw [hV, mul_one] at h
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.c993]
      exact h
    · have h := bd.t41.rat (by norm_num) (by norm_num) π
      rw [pow_one] at h
      rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
        hc.c1313, hc.c1314]
      exact h
    · have h := bd.t43.rat (by norm_num) π
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
        List.prod_cons, List.prod_nil, mul_one, hc.c1377, hc.c1378, hc.c1379, ← mul_assoc]
      exact h
    · have h := bd.t61.rat (by norm_num) π
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
        List.prod_cons, List.prod_nil, mul_one, hc.c1953, hc.c1954, hc.c1955, ← mul_assoc]
      exact h
    · have h := bd.t241.rat (by norm_num) π
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
        List.prod_cons, List.prod_nil, mul_one, hc.c7713, hc.c7714, hc.c7715, ← mul_assoc]
      exact h
    · obtain ⟨J, hJ, hs⟩ := bd.sq233
      have hcl := congrArg idealClass hs
      rw [idealClass_span_singleton, idealClass_mul (primeAbove_ne_bot θ' (by norm_num) _) (pow_ne_zero 2 hJ),
        idealClass_pow hJ] at hcl
      have h' := congrArg π hcl
      rw [map_one, map_mul, map_pow, hV, mul_one] at h'
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.c233]
      exact h'.symm
    · obtain ⟨J, hJ, hs⟩ := bd.sq4139
      have hcl := congrArg idealClass hs
      rw [idealClass_span_singleton, idealClass_mul (primeAbove_ne_bot θ' (by norm_num) _) (pow_ne_zero 2 hJ),
        idealClass_pow hJ] at hcl
      have h' := congrArg π hcl
      rw [map_one, map_mul, map_pow, hV, mul_one] at h'
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.c4139]
      exact h'.symm
  · intro sgn a B hs hβ hok
    have hok' : badOKc sgn a B (badPrimes.map fun p => padicValInt p (normInt sgn a B)) hs = true := hok
    match hs, hok' with
    | [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21], hok' =>
      unfold badOKc at hok'
      simp only [Bool.and_eq_true] at hok'
      obtain ⟨v2, v3, v5, v70, v71, v72, v11, v13, v170, v171, v172, v31, v41,
        v430, v431, v432, v610, v611, v612, v2410, v2411, v2412⟩ := hok'
      obtain ⟨m2, hf2, hl2⟩ := bd.t2.local Nat.prime_two (by norm_num) π hβ v2
      obtain ⟨m3, hf3, hl3⟩ := bd.t3.local Nat.prime_three (by norm_num) π hβ v3
      obtain ⟨m5, hf5, hl5⟩ := bd.t5.local Nat.prime_five (by norm_num) π hβ v5
      have hl7 := bd.t7.local (by norm_num) π hβ v70 v71 v72
      obtain ⟨m11, hf11, hl11⟩ := bd.t11.local (by norm_num) (by norm_num) π hβ v11
      obtain ⟨m13, hf13, hl13⟩ := bd.t13.local (by norm_num) (by norm_num) π hβ v13
      have hl17 := bd.t17.local (by norm_num) π hβ v170 v171 v172
      obtain ⟨m31, hf31, hl31⟩ := bd.t31.local (by norm_num) (by norm_num) π hβ v31
      obtain ⟨m41, hf41, hl41⟩ := bd.t41.local (by norm_num) (by norm_num) π hβ v41
      have hl43 := bd.t43.local (by norm_num) π hβ v430 v431 v432
      have hl61 := bd.t61.local (by norm_num) π hβ v610 v611 v612
      have hl241 := bd.t241.local (by norm_num) π hβ v2410 v2411 v2412
      show ((badRowc sgn a B
          [padicValInt 2 (normInt sgn a B), padicValInt 3 (normInt sgn a B), padicValInt 5 (normInt sgn a B),
            padicValInt 7 (normInt sgn a B), padicValInt 11 (normInt sgn a B), padicValInt 13 (normInt sgn a B),
            padicValInt 17 (normInt sgn a B), padicValInt 31 (normInt sgn a B), padicValInt 41 (normInt sgn a B),
            padicValInt 43 (normInt sgn a B), padicValInt 61 (normInt sgn a B), padicValInt 241 (normInt sgn a B)]
          [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21]).map
            cls).prod =
        [π (localClass 2 (Ideal.span {relElt sgn a B})), π (localClass 3 (Ideal.span {relElt sgn a B})),
          π (localClass 5 (Ideal.span {relElt sgn a B})), π (localClass 7 (Ideal.span {relElt sgn a B})),
          π (localClass 11 (Ideal.span {relElt sgn a B})), π (localClass 13 (Ideal.span {relElt sgn a B})),
          π (localClass 17 (Ideal.span {relElt sgn a B})), π (localClass 31 (Ideal.span {relElt sgn a B})),
          π (localClass 41 (Ideal.span {relElt sgn a B})), π (localClass 43 (Ideal.span {relElt sgn a B})),
          π (localClass 61 (Ideal.span {relElt sgn a B})), π (localClass 241 (Ideal.span {relElt sgn a B}))].prod
      simp only [badRowc]
      rw [rowTwo1_prod hV cls hf2, rowTwo1_prod hV cls hf3, rowTwo1_prod hV cls hf5, rowThree_prod hV cls,
        rowTwo1_prod hV cls hf11, rowTwo1_prod hV cls hf13, rowThree_prod hV cls, rowTwo1_prod hV cls hf31,
        rowTwo2_prod hV cls hf41, rowThree_prod hV cls, rowThree_prod hV cls, rowThree_prod hV cls,
        hc.c65, hc.c66, hc.c97, hc.c98, hc.c161, hc.c162, hc.c225, hc.c226, hc.c227,
        hc.c353, hc.c354, hc.c417, hc.c418, hc.c545, hc.c546, hc.c547, hc.c993, hc.c994,
        hc.c1313, hc.c1314, hc.c1377, hc.c1378, hc.c1379, hc.c1953, hc.c1954, hc.c1955,
        hc.c7713, hc.c7714, hc.c7715,
        ← hl2, ← hl3, ← hl5, ← hl7, ← hl11, ← hl13, ← hl17, ← hl31, ← hl41, ← hl43, ← hl61, ← hl241]
      simp only [List.map_nil, List.prod_cons, List.prod_nil]

end Elkies29.Rel
end

section
open scoped NumberField
open UniqueFactorizationMonoid

namespace Elkies29.Rel

open Conjectures.MathEncyclopedia.ExactRank29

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
    refine twoP_of (R := (R2 : ℤ)) (k := 73) BadKD.P2.dec ?_
    intro A B j hj h1 h2
    have e : ((R2 : ℕ) : ℤ) = BadKD.P2.Rk := by norm_num [R2, BadKD.P2.Rk]
    rw [e] at h1 h2
    exact BadKD.P2.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t3 := by
    haveI := BadKD.P3.fact
    refine twoP_of (R := (R3 : ℤ)) (k := 47) BadKD.P3.dec ?_
    intro A B j hj h1 h2
    have e : ((R3 : ℕ) : ℤ) = BadKD.P3.Rk := by norm_num [R3, BadKD.P3.Rk]
    rw [e] at h1 h2
    exact BadKD.P3.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t5 := by
    haveI := BadKD.P5.fact
    refine twoP_of (R := (R5 : ℤ)) (k := 33) BadKD.P5.dec ?_
    intro A B j hj h1 h2
    have e : ((R5 : ℕ) : ℤ) = BadKD.P5.Rk := by norm_num [R5, BadKD.P5.Rk]
    rw [e] at h1 h2
    exact BadKD.P5.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t7 := by
    haveI := BadKD.P7.fact
    refine threeP_of (R1 := (R70 : ℤ)) (R2 := (R71 : ℤ)) (R3 := (R72 : ℤ)) (k := 27) BadKD.P7.dec ?_ ?_ ?_
    · intro A B j hj h1 h2
      have e : ((R70 : ℕ) : ℤ) = BadKD.P7.Rk1 := by norm_num [R70, BadKD.P7.Rk1]
      rw [e] at h1 h2
      exact BadKD.P7.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R71 : ℕ) : ℤ) = BadKD.P7.Rk2 := by norm_num [R71, BadKD.P7.Rk2]
      rw [e] at h1 h2
      exact BadKD.P7.mult_Q2 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R72 : ℕ) : ℤ) = BadKD.P7.Rk3 := by norm_num [R72, BadKD.P7.Rk3]
      rw [e] at h1 h2
      exact BadKD.P7.mult_Q3 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t11 := by
    haveI := BadKD.P11.fact
    refine twoP_of (R := (R11 : ℤ)) (k := 23) BadKD.P11.dec ?_
    intro A B j hj h1 h2
    have e : ((R11 : ℕ) : ℤ) = BadKD.P11.Rk := by norm_num [R11, BadKD.P11.Rk]
    rw [e] at h1 h2
    exact BadKD.P11.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t13 := by
    haveI := BadKD.P13.fact
    refine twoP_of (R := (R13 : ℤ)) (k := 21) BadKD.P13.dec ?_
    intro A B j hj h1 h2
    have e : ((R13 : ℕ) : ℤ) = BadKD.P13.Rk := by norm_num [R13, BadKD.P13.Rk]
    rw [e] at h1 h2
    exact BadKD.P13.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t17 := by
    haveI := BadKD.P17.fact
    refine threeP_of (R1 := (R170 : ℤ)) (R2 := (R171 : ℤ)) (R3 := (R172 : ℤ)) (k := 20) BadKD.P17.dec ?_ ?_ ?_
    · intro A B j hj h1 h2
      have e : ((R170 : ℕ) : ℤ) = BadKD.P17.Rk1 := by norm_num [R170, BadKD.P17.Rk1]
      rw [e] at h1 h2
      exact BadKD.P17.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R171 : ℕ) : ℤ) = BadKD.P17.Rk2 := by norm_num [R171, BadKD.P17.Rk2]
      rw [e] at h1 h2
      exact BadKD.P17.mult_Q2 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R172 : ℕ) : ℤ) = BadKD.P17.Rk3 := by norm_num [R172, BadKD.P17.Rk3]
      rw [e] at h1 h2
      exact BadKD.P17.mult_Q3 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t31 := by
    haveI := BadKD.P31.fact
    refine twoP_of (R := (R31 : ℤ)) (k := 17) BadKD.P31.dec ?_
    intro A B j hj h1 h2
    have e : ((R31 : ℕ) : ℤ) = BadKD.P31.Rk := by norm_num [R31, BadKD.P31.Rk]
    rw [e] at h1 h2
    exact BadKD.P31.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t41 := by
    haveI := BadKD.P41.fact
    refine twoP_of (R := (R41 : ℤ)) (k := 16) BadKD.P41.dec ?_
    intro A B j hj h1 h2
    have e : ((R41 : ℕ) : ℤ) = BadKD.P41.Rk := by norm_num [R41, BadKD.P41.Rk]
    rw [e] at h1 h2
    exact BadKD.P41.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t43 := by
    haveI := BadKD.P43.fact
    refine threeP_of (R1 := (R430 : ℤ)) (R2 := (R431 : ℤ)) (R3 := (R432 : ℤ)) (k := 15) BadKD.P43.dec ?_ ?_ ?_
    · intro A B j hj h1 h2
      have e : ((R430 : ℕ) : ℤ) = BadKD.P43.Rk1 := by norm_num [R430, BadKD.P43.Rk1]
      rw [e] at h1 h2
      exact BadKD.P43.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R431 : ℕ) : ℤ) = BadKD.P43.Rk2 := by norm_num [R431, BadKD.P43.Rk2]
      rw [e] at h1 h2
      exact BadKD.P43.mult_Q2 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R432 : ℕ) : ℤ) = BadKD.P43.Rk3 := by norm_num [R432, BadKD.P43.Rk3]
      rw [e] at h1 h2
      exact BadKD.P43.mult_Q3 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t61 := by
    haveI := BadKD.P61.fact
    refine threeP_of (R1 := (R610 : ℤ)) (R2 := (R611 : ℤ)) (R3 := (R612 : ℤ)) (k := 14) BadKD.P61.dec ?_ ?_ ?_
    · intro A B j hj h1 h2
      have e : ((R610 : ℕ) : ℤ) = BadKD.P61.Rk1 := by norm_num [R610, BadKD.P61.Rk1]
      rw [e] at h1 h2
      exact BadKD.P61.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R611 : ℕ) : ℤ) = BadKD.P61.Rk2 := by norm_num [R611, BadKD.P61.Rk2]
      rw [e] at h1 h2
      exact BadKD.P61.mult_Q2 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R612 : ℕ) : ℤ) = BadKD.P61.Rk3 := by norm_num [R612, BadKD.P61.Rk3]
      rw [e] at h1 h2
      exact BadKD.P61.mult_Q3 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t241 := by
    haveI := BadKD.P241.fact
    refine threeP_of (R1 := (R2410 : ℤ)) (R2 := (R2411 : ℤ)) (R3 := (R2412 : ℤ)) (k := 11) BadKD.P241.dec ?_ ?_ ?_
    · intro A B j hj h1 h2
      have e : ((R2410 : ℕ) : ℤ) = BadKD.P241.Rk1 := by norm_num [R2410, BadKD.P241.Rk1]
      rw [e] at h1 h2
      exact BadKD.P241.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R2411 : ℕ) : ℤ) = BadKD.P241.Rk2 := by norm_num [R2411, BadKD.P241.Rk2]
      rw [e] at h1 h2
      exact BadKD.P241.mult_Q2 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R2412 : ℕ) : ℤ) = BadKD.P241.Rk3 := by norm_num [R2412, BadKD.P241.Rk3]
      rw [e] at h1 h2
      exact BadKD.P241.mult_Q3 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  sq233 := BadKD.P233.sq_233
  sq4139 := BadKD.P4139.sq_4139

end Elkies29.Rel
end

section
namespace Elkies29.Cert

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
    | succ n => exact pick_one hv hp (n + 1)
  rw [step, elim, hv.join, ht, mul_one, hf]

lemma fetch_one {f r : Nat → Nat} (hf : ∀ x, v (f x) = v x) (w i : Nat)
    (hr : ∀ j, i ≤ j → j < i + w → v (r j) = 1) :
    ∀ y ∈ fetch r f w i, v y = 1 := by
  induction w generalizing i with
  | zero => simp [show fetch r f 0 i = [] by rfl]
  | succ w ih =>
    change ∀ y ∈ f (r i) :: fetch r f w (i + 1), v y = 1
    rw [List.forall_mem_cons]
    refine ⟨(hf _).trans (hr i le_rfl (by omega)), ih (i + 1) ?_⟩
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
    (hr : ∀ j, last - d ≤ j → j < last → v (r j) = 1)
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
      refine fetch_one hf (width d) (last - d) ?_
      exact fun j hj hj' => hr j hj (by omega)
    have hk : k + width d = d := Nat.sub_add_cancel hw
    intro j hj
    rcases lt_or_ge j k with h1 | h1
    · exact ih (by omega) (step_preserves hv hp hf k)
        (fun a h₁ h₂ => hr a (by omega) h₂) hh.2 j h1
    · have hlen : p.length = width d := mix_length _ _ _
      obtain ⟨u, hu, hb⟩ := valid_top hh.1 (j - k) (by omega) (by omega)
      refine ⟨u, ?_, hp u hu⟩
      calc
        u >>> j = u >>> k >>> (j - k) := by rw [← Nat.shiftRight_add, Nat.add_sub_of_le h1]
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

end Elkies29.Cert
end

section
namespace Elkies29.Cert
open Elkies29.Rel

structure CfgValid (cfg : Cfg) : Prop where
  d_eq : cfg.coreD1 + cfg.coreD2 = cfg.coreD
  d_le_m : cfg.coreD ≤ cfg.mBound
  m_le_n : cfg.mBound ≤ cfg.nCol
  n_le : cfg.nCol ≤ 65536

def full : Tree → Nat → Bool
  | .b _, n => Nat.beq n 0
  | .n _ _, 0 => false
  | .n a b, n + 1 => full a n && full b n

theorem left_at (a b : Tree) {n lo i : Nat} (ha : 2 ^ (n + 1) ∣ lo)
    (hl : lo ≤ i) (hr : i < lo + 2 ^ n) :
    get (.n a b) n i = get a (n - 1) i := by
  obtain ⟨k, rfl⟩ := ha
  have eq : 2 ^ (n + 1) * k = (2 * k) * 2 ^ n := by rw [pow_succ]; ring
  rw [eq] at hl hr
  have hd : i / 2 ^ n = 2 * k := Nat.div_eq_of_lt_le hl (by rw [add_mul, one_mul]; exact hr)
  have hb : Nat.beq (Nat.land (Nat.shiftRight i n) 1) 0 = true := by
    rw [Nat.beq_eq, Nat.land_eq, Nat.and_one_is_mod, Nat.shiftRight_eq,
      Nat.shiftRight_eq_div_pow, hd]
    omega
  change @Bool.rec (fun _ => Nat) (get b (n - 1) i) (get a (n - 1) i)
    (Nat.beq (Nat.land (Nat.shiftRight i n) 1) 0) = _
  rw [hb]

theorem right_at (a b : Tree) {n lo i : Nat} (ha : 2 ^ (n + 1) ∣ lo)
    (hl : lo + 2 ^ n ≤ i) (hr : i < lo + 2 ^ (n + 1)) :
    get (.n a b) n i = get b (n - 1) i := by
  obtain ⟨k, rfl⟩ := ha
  have hd : i / 2 ^ n = 2 * k + 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [show (2 * k + 1) * 2 ^ n = 2 ^ (n + 1) * k + 2 ^ n by rw [pow_succ]; ring]
      exact hl
    · rw [show (2 * k + 1 + 1) * 2 ^ n = 2 ^ (n + 1) * k + 2 ^ (n + 1) by rw [pow_succ]; ring]
      exact hr
  have hb : Nat.beq (Nat.land (Nat.shiftRight i n) 1) 0 = false := by
    rw [Nat.land_eq, Nat.and_one_is_mod, Nat.shiftRight_eq,
      Nat.shiftRight_eq_div_pow, hd, show (2 * k + 1) % 2 = 1 by omega]
    rfl
  change @Bool.rec (fun _ => Nat) (get b (n - 1) i) (get a (n - 1) i)
    (Nat.beq (Nat.land (Nat.shiftRight i n) 1) 0) = _
  rw [hb]

theorem splitAlign {n lo : Nat} (ha : 2 ^ (n + 1) ∣ lo) :
    2 ^ n ∣ lo ∧ 2 ^ n ∣ lo + 2 ^ n := by
  have h := dvd_trans (pow_dvd_pow (2 : Nat) (Nat.le_succ n)) ha
  exact ⟨h, dvd_add h (dvd_refl _)⟩

theorem batch_node {cfg : Cfg} {c p a b : Tree} {d i : Nat}
    (hl : batch cfg c p a (d - 1) i = true)
    (hr : batch cfg c p b (d - 1) (i + 2 ^ d) = true) : batch cfg c p (.n a b) d i = true := by
  change @Bool.rec (fun _ => Bool) false (batch cfg c p b (d - 1) (i + (1 <<< d)))
    (batch cfg c p a (d - 1) i) = true
  rw [hl, Nat.one_shiftLeft]
  exact hr

theorem batch_sound (cfg : Cfg) (c p s : Tree) (n lo : Nat) (ha : 2 ^ n ∣ lo) (hf : full s n = true)
    (hb : batch cfg c p s (n - 1) lo = true) :
    ∀ i, lo ≤ i → i < lo + 2 ^ n → i < cfg.nCol → checked cfg c p i (get s (n - 1) i) = true := by
  induction s generalizing n lo with
  | b z =>
    have hn : n = 0 := Nat.eq_of_beq_eq_true hf
    subst n
    intro i hl hr hi
    rw [pow_zero] at hr
    have ei : i = lo := by omega
    subst i
    change @Bool.rec (fun _ => Bool) true (checked cfg c p lo z) (Nat.blt lo cfg.nCol) = true at hb
    rw [(Nat.blt_eq).mpr hi] at hb
    exact hb
  | n a b l r =>
    cases n with
    | zero => exact Bool.noConfusion hf
    | succ n =>
      rw [full, Bool.and_eq_true] at hf
      change @Bool.rec (fun _ => Bool) false (batch cfg c p b (n - 1) (lo + (1 <<< n)))
        (batch cfg c p a (n - 1) lo) = true at hb
      rw [Nat.one_shiftLeft] at hb
      have he := check_true hb
      intro i hl hr hi
      rcases lt_or_ge i (lo + 2 ^ n) with h | h
      · rw [Nat.succ_sub_one, left_at a b ha hl h]
        exact l n lo (splitAlign ha).1 hf.1 he.1 i hl h hi
      · rw [Nat.succ_sub_one, right_at a b ha h hr]
        apply r n (lo + 2 ^ n) (splitAlign ha).2 hf.2 he.2 i h _ hi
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

def Law (cfg : Cfg) (cls : Nat → V) (i z : Nat) : Prop :=
  (∀ j ∈ seq z, j < bound cfg i) ∧
  (i < cfg.coreD → ((seq z).map cls).prod = 1) ∧
  (cfg.coreD ≤ i → cls i = ((seq z).map cls).prod)

lemma product_insert (cls : Nat → V) (z i : Nat) (xs : List Nat) :
    (((xs.take z) ++ i :: xs.drop z).map cls).prod = cls i * (xs.map cls).prod := by
  rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons,
    mul_left_comm, ← List.prod_append, ← List.map_append, List.take_append_drop]

theorem checked_sound {cfg : Cfg} {c p : Tree} (cls : Nat → V)
    (hv : ∀ x : V, x * x = 1)
    (hw : ∀ w : Row, goodOK cfg.exc w = true → badOK badSpec w = true →
      ((rowOf badSpec w).map cls).prod = 1)
    {i z : Nat} (h : checked cfg c p i z = true) :
    Law cfg (fun j => cls (colAt c j)) i z := by
  unfold checked at h
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  have he := hw _ h.2.2.1 h.2.2.2
  rw [← same_eq h.2.1, List.map_map] at he
  let f (i : Nat) := cls (colAt c i)
  change ((slotList cfg i z (seq z)).map f).prod = 1 at he
  refine ⟨h.1, fun hi => ?_, fun hi => ?_⟩
  · simp only [slotList, (Nat.blt_eq).mpr hi, Bool.cond_true] at he
    exact he
  · have hb : Nat.blt i cfg.coreD = false := by
      cases hh : Nat.blt i cfg.coreD
      · rfl
      · rw [Nat.blt_eq] at hh
        omega
    simp only [slotList, hb, Bool.cond_false, product_insert] at he
    change f i = ((seq z).map f).prod
    calc
      f i = f i * (f i * ((seq z).map f).prod) := by rw [he, mul_one]
      _ = _ := by rw [← mul_assoc, hv, one_mul]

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

theorem fold_prod {v : Nat → V} (hv : XorMap v) (f : Nat → Nat) (n b : Nat) :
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

lemma fold_pair {v w : Nat → V} (hv : XorMap v) (hw : XorMap w) (c : Nat → V)
    (f g : Nat → Nat) (z : Nat)
    (he : ∀ j ∈ seq z, v (f j) * w (g j) = c j) :
    v (foldBit f 64 (wires z)) * w (foldBit g 64 (wires z)) = ((seq z).map c).prod := by
  rw [fold_prod hv, fold_prod hw, ← List.prod_map_mul]
  exact congrArg List.prod (List.map_congr_left he)

lemma pred_lt {cfg : Cfg} {i z : Nat} {c : Nat → V} (h : Law cfg c i z) (hi : cfg.coreD ≤ i) :
    ∀ j ∈ seq z, j < i := by
  intro j hj
  have h1 := h.1 j hj
  unfold bound at h1
  cases e : Nat.blt i cfg.coreD
  · rw [e] at h1
    exact h1
  · rw [Nat.blt_eq] at e
    omega

theorem spread {cfg : Cfg} {v w : Nat → V} (hv : XorMap v) (hw : XorMap w) (c : Nat → V)
    (a b : Nat → Nat) (hs : ∀ j < cfg.coreD, v (a j) * w (b j) = c j)
    (s : Tree) (n lo : Nat) (ha : 2 ^ n ∣ lo) (hf : full s n = true)
    (hdata : ∀ i, lo ≤ i → i < lo + 2 ^ n → i < cfg.mBound → Law cfg c i (get s (n - 1) i))
    (f g : Nat → Nat) (hfg : ∀ j < lo, v (f j) * w (g j) = c j) :
    ∀ i, lo ≤ i → i < lo + 2 ^ n → i < cfg.mBound →
      v (get (solve cfg.coreD a s (n - 1) lo f) (n - 1) i) *
        w (get (solve cfg.coreD b s (n - 1) lo g) (n - 1) i) = c i := by
  induction s generalizing n lo f g with
  | b z =>
    have hn : n = 0 := Nat.eq_of_beq_eq_true hf
    subst n
    intro i hl hr hi
    rw [pow_zero] at hr
    have ei : i = lo := by omega
    subst i
    have hrow : Law cfg c lo z := hdata lo le_rfl (by omega) hi
    change v (@Bool.rec (fun _ => Nat) (foldBit f 64 (wires z)) (a lo) (Nat.blt lo cfg.coreD)) *
      w (@Bool.rec (fun _ => Nat) (foldBit g 64 (wires z)) (b lo) (Nat.blt lo cfg.coreD)) = _
    cases hbl : Nat.blt lo cfg.coreD
    · have hlo : cfg.coreD ≤ lo := by
        have ht : ¬ lo < cfg.coreD := by rw [← Nat.blt_eq, hbl]; decide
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
      let u := solve cfg.coreD a l (n - 1) lo f
      let t := solve cfg.coreD b l (n - 1) lo g
      let F := extend u (n - 1) lo f
      let G := extend t (n - 1) lo g
      change v (get (.n u (solve cfg.coreD a r (n - 1) (lo + (1 <<< n)) F)) n i) *
        w (get (.n t (solve cfg.coreD b r (n - 1) (lo + (1 <<< n)) G)) n i) = _
      rw [Nat.one_shiftLeft]
      rcases lt_or_ge i (lo + 2 ^ n) with h | h
      · rw [left_at _ _ ha hl h, left_at _ _ ha hl h]
        exact hh i hl h hi
      · rw [right_at _ _ ha h hr, right_at _ _ ha h hr]
        have hx (j : Nat) (hj : j < lo + 2 ^ n) : v (F j) * w (G j) = c j := by
          dsimp only [F, G]
          rcases lt_or_ge j lo with h1 | h1
          · rw [extend_left _ _ _ _ h1, extend_left _ _ _ _ h1]
            exact hfg j h1
          · rw [extend_right _ _ _ _ h1, extend_right _ _ _ _ h1]
            exact hh j h1 hj (by omega)
        refine ir n (lo + 2 ^ n) (splitAlign ha).2 hf.2 ?_ F G hx i h ?_ hi
        · intro j hj hj' hmax
          have h2 : j < lo + 2 ^ (n + 1) := by rw [pow_succ]; omega
          rw [← right_at l r ha hj h2]
          exact hdata j (by omega) h2 hmax
        · rw [pow_succ] at hr
          omega

theorem core_equations {cfg : Cfg} (hcfg : CfgValid cfg) {v w : Nat → V}
    (hv : XorMap v) (hw : XorMap w) (c : Nat → V)
    (a b : Nat → Nat) (hs : ∀ j < cfg.coreD, v (a j) * w (b j) = c j)
    (s : Tree) (hf : full s 16 = true)
    (hdata : ∀ i < cfg.nCol, Law cfg c i (get s 15 i)) :
    ∀ i < cfg.coreD, v (raw cfg.coreD s a i) * w (raw cfg.coreD s b i) = 1 := by
  have hmle := hcfg.m_le_n
  have hnle := hcfg.n_le
  have hdm := hcfg.d_le_m
  have hc := spread hv hw c a b hs s 16 0 (dvd_zero _) hf
    (fun i _ _ h => hdata i (by omega)) (fun _ => 0) (fun _ => 0) (by omega)
  intro i hi
  have he := hdata i (by omega)
  refine (fold_pair hv hw c (advance cfg.coreD s a) (advance cfg.coreD s b) _ ?_).trans (he.2.1 hi)
  intro j hj
  have h := he.1 j hj
  rw [bound, (Nat.blt_eq).mpr hi, Bool.cond_true] at h
  exact hc j (Nat.zero_le _) (by norm_num; omega) h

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

theorem val_map (hV : ∀ x : V, x * x = 1) (c : Nat → V) (k : Nat) : XorMap (val c k) :=
  ⟨val_zero _ _, val_xor hV _ _⟩

theorem isolate (hV : ∀ x : V, x * x = 1) (c : Nat → V)
    {r : Nat → Nat} {last d : Nat} {code : List Nat} (hd : d ≤ last)
    (hv : ∀ j, last - d ≤ j → j < last → val c d (r j) = 1)
    (h : rankTest r last code d (fun j => j) = true) :
    ∀ i < d, c i = 1 := by
  have hp := rank_sound (val_map hV c d) r last hd (fun _ => rfl) hv code h
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨u, hu, hv⟩ := hp i hi
    exact (val_of_top c d i hi u hu (fun j hj => ih j hj (hj.trans hi))).symm.trans hv

theorem seed_pair (cfg : Cfg) (hdeq : cfg.coreD1 + cfg.coreD2 = cfg.coreD)
    (hV : ∀ x : V, x * x = 1) (c : Nat → V) (x : Tree)
    (d : Nat → V) (hd : ∀ j, d j = c (j + cfg.coreD1) * val c cfg.coreD1 (get x cfg.chartDepth j))
    (i : Nat) (hi : i < cfg.coreD) :
    val d cfg.coreD2 (high cfg.coreD1 i) * val c cfg.coreD1 (low cfg.coreD1 cfg.chartDepth x i) = c i := by
  unfold high low
  cases h : Nat.blt i cfg.coreD1
  · have hi' : cfg.coreD1 ≤ i := by
      have : ¬ i < cfg.coreD1 := by rw [← Nat.blt_eq, h]; decide
      omega
    change val d cfg.coreD2 (1 <<< (i - cfg.coreD1)) *
      val c cfg.coreD1 (get x cfg.chartDepth (i - cfg.coreD1)) = c i
    rw [Nat.one_shiftLeft, val_two_pow _ _ _ (by omega), hd, Nat.sub_add_cancel hi',
      mul_assoc, hV, mul_one]
  · change val d cfg.coreD2 0 * val c cfg.coreD1 (1 <<< i) = c i
    rw [val_zero, one_mul, Nat.one_shiftLeft, val_two_pow _ _ _ ((Nat.blt_eq).mp h)]

theorem matrix_sound (cfg : Cfg) (hcfg : CfgValid cfg)
    (hV : ∀ x : V, x * x = 1) (c : Nat → V) (s x : Tree)
    (hf : full s 16 = true) (hdata : ∀ i < cfg.nCol, Law cfg c i (get s 15 i))
    (p q : List Nat) (ha : partA cfg s p = true) (hb : partB cfg s x q = true) :
    ∀ i < cfg.nCol, c i = 1 := by
  have hdeq := hcfg.d_eq
  let d (j : Nat) := c (j + cfg.coreD1) * val c cfg.coreD1 (get x cfg.chartDepth j)
  have he := core_equations hcfg (val_map hV d cfg.coreD2) (val_map hV c cfg.coreD1) c
    (high cfg.coreD1) (low cfg.coreD1 cfg.chartDepth x)
    (seed_pair cfg hdeq hV c x d (fun _ => rfl)) s hf hdata
  have hq : zeros (raw cfg.coreD s (low cfg.coreD1 cfg.chartDepth x)) cfg.coreD2 = true ∧
      rankTest (raw cfg.coreD s (low cfg.coreD1 cfg.chartDepth x)) cfg.coreD q cfg.coreD1 (fun i => i) = true :=
    check_true hb
  have hd : ∀ i < cfg.coreD2, d i = 1 := by
    refine isolate hV d (r := raw cfg.coreD s (high cfg.coreD1)) (last := cfg.coreD2) (code := p) le_rfl ?_ ha
    intro j _ hj
    have ht := he j (by omega)
    rw [zeros_sound hq.1 _ hj, val_zero, mul_one] at ht
    exact ht
  have hc : ∀ i < cfg.coreD1, c i = 1 := by
    refine isolate hV c (by omega : cfg.coreD1 ≤ cfg.coreD) ?_ hq.2
    intro j _ hj
    have ht := he j hj
    rw [val_all _ _ hd, one_mul] at ht
    exact ht
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_or_ge i cfg.coreD with hj | hj
    · have ht := seed_pair cfg hdeq hV c x d (fun _ => rfl) i hj
      rw [val_all _ _ hd, val_all _ _ hc, one_mul] at ht
      exact ht.symm
    · have ht := hdata i hi
      rw [ht.2.2 hj]
      apply List.prod_eq_one
      intro z hz
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
      have hk' := pred_lt ht hj k hk
      exact ih k hk' (hk'.trans hi)

theorem compact_sound (cfg : Cfg) (hcfg : CfgValid cfg)
    (hV : ∀ x : V, x * x = 1) (cls : Nat → V) (s c u x : Tree)
    (hf : full s 16 = true) (hbatch : batch cfg c u s 15 0 = true)
    (hw : ∀ w : Row, goodOK cfg.exc w = true → badOK badSpec w = true →
      ((rowOf badSpec w).map cls).prod = 1)
    (p q : List Nat) (ha : partA cfg s p = true) (hb : partB cfg s x q = true) :
    ∀ i < cfg.nCol, cls (colAt c i) = 1 := by
  have hnle := hcfg.n_le
  apply matrix_sound cfg hcfg hV (fun j => cls (colAt c j)) s x hf _ p q ha hb
  intro i hi
  exact checked_sound cls hV hw (batch_sound cfg c u s 16 0 (dvd_zero _) hf hbatch i
    (Nat.zero_le _) (by norm_num; omega) hi)

theorem hits_range {nCol : Nat} {c x : Tree} {entry : Nat → Nat × Nat} {lo n : Nat}
    (h : hits nCol c entry x lo n = true) :
    ∀ i, lo ≤ i → i < lo + n → hit nCol c entry x i = true := by
  induction n with
  | zero => intro i hi hj; omega
  | succ n ih =>
    have he : hit nCol c entry x (lo + n) = true ∧ hits nCol c entry x lo n = true := check_true h
    intro i hi hj
    rcases lt_or_ge i (lo + n) with h1 | h1
    · exact ih he.2 i hi h1
    · rw [show i = lo + n by omega]; exact he.1

theorem cover_good_of_hit {nCol : Nat} {c x : Tree} {entry : Nat → Nat × Nat} {i : Nat}
    (h : hit nCol c entry x i = true) :
    ∃ j < nCol, colAt c j = colId (entry i).1 (entry i).2 := by
  simp only [hit, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  exact ⟨keyAt x i, h⟩

theorem cover_bad_of_badHits {nCol : Nat} {c : Tree} {indices : List Nat}
    (h : badHits nCol c indices = true) (z : Nat) (hz : z ∈ badCols) :
    ∃ j < nCol, colAt c j = z := by
  have h1 := List.all_eq_true.mp h z hz
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h1
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hj
  exact ⟨j, hj⟩

end Elkies29.Cert
end

section
namespace Elkies29.Rel
open Elkies29.Cert

def F2Cert (cfg : Cfg) (entry : ℕ → ℕ × ℕ) (numEntries : ℕ) : Prop :=
  ∀ (V : Type) [CommGroup V] (cls : ℕ → V), (∀ x : V, x * x = 1) →
    (∀ w : Row, goodOK cfg.exc w = true → badOK badSpec w = true →
      ((rowOf badSpec w).map cls).prod = 1) →
    (∀ i < numEntries, cls (colId (entry i).1 (entry i).2) = 1) ∧
      ∀ c ∈ badCols, cls c = 1

theorem f2Cert_of_stored (cfg : Cfg) (hcfg : CfgValid cfg)
    (entry : ℕ → ℕ × ℕ) (numEntries : ℕ)
    (data cc pp chart : Tree) (first second : List Nat)
    (hsized : full data 16 = true)
    (hrows : batch cfg cc pp data 15 0 = true)
    (hpA : partA cfg data first = true)
    (hpB : partB cfg data chart second = true)
    (hcovGood : ∀ i < numEntries, ∃ j < cfg.nCol, colAt cc j = colId (entry i).1 (entry i).2)
    (hcovBad : ∀ c ∈ badCols, ∃ j < cfg.nCol, colAt cc j = c) :
    F2Cert cfg entry numEntries := by
  intro V _ cls hV hr
  have he := compact_sound cfg hcfg hV cls data cc pp chart hsized hrows hr first second hpA hpB
  constructor
  · intro i hi
    obtain ⟨j, hj, heq⟩ := hcovGood i hi
    rw [← heq]
    exact he j hj
  · intro c hc
    obtain ⟨j, hj, heq⟩ := hcovBad c hc
    rw [← heq]
    exact he j hj

end Elkies29.Rel
end

section
open scoped NumberField nonZeroDivisors

namespace Conjectures.MathEncyclopedia.ExactRank29

open Elkies29.Rel Elkies29.Cert

theorem classGroup_closure_primes_le_533000 :
    Subgroup.closure {c : ClassGroup (𝓞 K) | ∃ P : (Ideal (𝓞 K))⁰, (P : Ideal (𝓞 K)).IsPrime ∧
      Ideal.absNorm (P : Ideal (𝓞 K)) ≤ 532999 ∧ ClassGroup.mk0 P = c} = ⊤ := by
  have hgen := BachMixedSignature.classGroup_generators_510_of_large_discr K
    (by rw [finrank_K]; norm_num) three_hundred_le_log_abs_discr
  rw [eq_top_iff, ← hgen]
  apply Subgroup.closure_mono
  rintro c ⟨P, hP, hN, rfl⟩
  refine ⟨P, hP, ?_, rfl⟩
  have h1 : (Ideal.absNorm (P : Ideal (𝓞 K)) : ℝ) < 533000 := hN.trans_lt bach_bound_discr_lt
  have h2 : Ideal.absNorm (P : Ideal (𝓞 K)) < 533000 := by exact_mod_cast h1
  omega

noncomputable def badIdeal (bd : BadData) (c : ℕ) : Ideal (𝓞 K) :=
  if c = 65 then bd.t2.Q1 else
  if c = 66 then bd.t2.Q2 else
  if c = 97 then bd.t3.Q1 else
  if c = 98 then bd.t3.Q2 else
  if c = 161 then bd.t5.Q1 else
  if c = 162 then bd.t5.Q2 else
  if c = 225 then bd.t7.Q0 else
  if c = 226 then bd.t7.Q1 else
  if c = 227 then bd.t7.Q2 else
  if c = 353 then bd.t11.Q1 else
  if c = 354 then bd.t11.Q2 else
  if c = 417 then bd.t13.Q1 else
  if c = 418 then bd.t13.Q2 else
  if c = 545 then bd.t17.Q0 else
  if c = 546 then bd.t17.Q1 else
  if c = 547 then bd.t17.Q2 else
  if c = 993 then bd.t31.Q1 else
  if c = 994 then bd.t31.Q2 else
  if c = 1313 then bd.t41.Q1 else
  if c = 1314 then bd.t41.Q2 else
  if c = 1377 then bd.t43.Q0 else
  if c = 1378 then bd.t43.Q1 else
  if c = 1379 then bd.t43.Q2 else
  if c = 1953 then bd.t61.Q0 else
  if c = 1954 then bd.t61.Q1 else
  if c = 1955 then bd.t61.Q2 else
  if c = 7713 then bd.t241.Q0 else
  if c = 7714 then bd.t241.Q1 else
  if c = 7715 then bd.t241.Q2 else
  ⊥

noncomputable def colIdeal (bd : BadData) (c : ℕ) : Ideal (𝓞 K) :=
  if c < 2097152 then badIdeal bd c else primeAbove θ' (c / 2097152) ((c % 2097152 : ℕ) : ℤ)

theorem colIdeal_65 (bd : BadData) : colIdeal bd 65 = bd.t2.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_66 (bd : BadData) : colIdeal bd 66 = bd.t2.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_97 (bd : BadData) : colIdeal bd 97 = bd.t3.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_98 (bd : BadData) : colIdeal bd 98 = bd.t3.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_161 (bd : BadData) : colIdeal bd 161 = bd.t5.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_162 (bd : BadData) : colIdeal bd 162 = bd.t5.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_225 (bd : BadData) : colIdeal bd 225 = bd.t7.Q0 := by simp [colIdeal, badIdeal]
theorem colIdeal_226 (bd : BadData) : colIdeal bd 226 = bd.t7.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_227 (bd : BadData) : colIdeal bd 227 = bd.t7.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_353 (bd : BadData) : colIdeal bd 353 = bd.t11.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_354 (bd : BadData) : colIdeal bd 354 = bd.t11.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_417 (bd : BadData) : colIdeal bd 417 = bd.t13.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_418 (bd : BadData) : colIdeal bd 418 = bd.t13.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_545 (bd : BadData) : colIdeal bd 545 = bd.t17.Q0 := by simp [colIdeal, badIdeal]
theorem colIdeal_546 (bd : BadData) : colIdeal bd 546 = bd.t17.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_547 (bd : BadData) : colIdeal bd 547 = bd.t17.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_993 (bd : BadData) : colIdeal bd 993 = bd.t31.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_994 (bd : BadData) : colIdeal bd 994 = bd.t31.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_1313 (bd : BadData) : colIdeal bd 1313 = bd.t41.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_1314 (bd : BadData) : colIdeal bd 1314 = bd.t41.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_1377 (bd : BadData) : colIdeal bd 1377 = bd.t43.Q0 := by simp [colIdeal, badIdeal]
theorem colIdeal_1378 (bd : BadData) : colIdeal bd 1378 = bd.t43.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_1379 (bd : BadData) : colIdeal bd 1379 = bd.t43.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_1953 (bd : BadData) : colIdeal bd 1953 = bd.t61.Q0 := by simp [colIdeal, badIdeal]
theorem colIdeal_1954 (bd : BadData) : colIdeal bd 1954 = bd.t61.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_1955 (bd : BadData) : colIdeal bd 1955 = bd.t61.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_7713 (bd : BadData) : colIdeal bd 7713 = bd.t241.Q0 := by simp [colIdeal, badIdeal]
theorem colIdeal_7714 (bd : BadData) : colIdeal bd 7714 = bd.t241.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_7715 (bd : BadData) : colIdeal bd 7715 = bd.t241.Q2 := by simp [colIdeal, badIdeal]

theorem colIdeal_colId (bd : BadData) {p r : ℕ} (hp : 0 < p) (hr : r < p) (hp2 : p < 2097152) :
    colIdeal bd (colId p r) = primeAbove θ' p (r : ℤ) := by
  have e : colId p r = p * 2097152 + r := rfl
  have h1 : ¬ p * 2097152 + r < 2097152 := by omega
  have h2 : (p * 2097152 + r) / 2097152 = p := by omega
  have h3 : (p * 2097152 + r) % 2097152 = r := by omega
  rw [colIdeal, e, h2, h3]
  simp only [h1, ↓reduceIte]

theorem colIdeal_233 (bd : BadData) : colIdeal bd 488636531 = primeAbove θ' 233 115 := by
  have h := colIdeal_colId bd (p := 233) (r := 115) (by norm_num) (by norm_num) (by norm_num)
  have e : colId 233 115 = 488636531 := by decide
  rw [e] at h
  exact h.trans (by norm_num)

theorem colIdeal_4139 (bd : BadData) : colIdeal bd 8680113352 = primeAbove θ' 4139 1224 := by
  have h := colIdeal_colId bd (p := 4139) (r := 1224) (by norm_num) (by norm_num) (by norm_num)
  have e : colId 4139 1224 = 8680113352 := by decide
  rw [e] at h
  exact h.trans (by norm_num)

open Classical in
noncomputable def excClasses (bd : BadData) (exc : List ℕ) : Finset (ClassGroup (𝓞 K)) :=
  (exc.map fun c => idealClass (colIdeal bd c)).toFinset

open Classical in
theorem excClasses_card_le (bd : BadData) (exc : List ℕ) :
    (excClasses bd exc).card ≤ exc.length := by
  unfold excClasses
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]

noncomputable def subH (bd : BadData) (exc : List ℕ) : Subgroup (ClassGroup (𝓞 K)) :=
  Subgroup.closure ({c : ClassGroup (𝓞 K) | ∃ x, c = x ^ 2} ∪
    (excClasses bd exc : Set (ClassGroup (𝓞 K))))

noncomputable def clsOf (bd : BadData) (exc : List ℕ) (c : ℕ) : ClassGroup (𝓞 K) ⧸ subH bd exc :=
  QuotientGroup.mk' (subH bd exc) (idealClass (colIdeal bd c))

theorem mem_subH_of_clsOf {bd : BadData} {exc : List ℕ} {c : ℕ} (h : clsOf bd exc c = 1) :
    idealClass (colIdeal bd c) ∈ subH bd exc :=
  (QuotientGroup.eq_one_iff _).mp h

open Classical in
theorem card_classGroup_two_torsion_le_of (bd : BadData) (cfg : Cfg) (entry : ℕ → ℕ × ℕ)
    (numEntries : ℕ)
    (hcomp : ∀ p : ℕ, p.Prime → p ∉ badPrimes → p ≤ 532999 → ∀ r : ℕ, r < p →
      (p : ℤ) ∣ gZ.eval (r : ℤ) → ∃ i < numEntries, entry i = (p, r))
    (hF2 : F2Cert cfg entry numEntries) :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ cfg.exc.length := by
  have hsq : ∀ c : ClassGroup (𝓞 K), c ^ 2 ∈ subH bd cfg.exc :=
    fun c => Subgroup.subset_closure (Or.inl ⟨c, rfl⟩)
  have hV' : ∀ x : ClassGroup (𝓞 K) ⧸ subH bd cfg.exc, x * x = 1 :=
    quotient_sq_eq_one (subH bd cfg.exc) hsq
  have hV : ∀ x : ClassGroup (𝓞 K) ⧸ subH bd cfg.exc, x ^ 2 = 1 := fun x => by
    rw [pow_two]
    exact hV' x
  have hcls : ∀ p r : ℕ, p.Prime → p < 1324801 → p ∉ badPrimes → r < p →
      clsOf bd cfg.exc (colId p r) =
        QuotientGroup.mk' (subH bd cfg.exc) (idealClass (primeAbove θ' p (r : ℤ))) := by
    intro p r hp h2 _ h3
    unfold clsOf
    rw [colIdeal_colId bd hp.pos h3 (by omega)]
  have hexc : ∀ c ∈ cfg.exc, clsOf bd cfg.exc c = 1 := by
    intro c hc
    refine (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (Or.inr ?_))
    unfold excClasses
    exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩))
  have hcb : ClsBad (QuotientGroup.mk' (subH bd cfg.exc)) (clsOf bd cfg.exc) bd :=
    { c65 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 65)) = _; rw [colIdeal_65]
      c66 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 66)) = _; rw [colIdeal_66]
      c97 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 97)) = _; rw [colIdeal_97]
      c98 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 98)) = _; rw [colIdeal_98]
      c161 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 161)) = _; rw [colIdeal_161]
      c162 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 162)) = _; rw [colIdeal_162]
      c225 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 225)) = _; rw [colIdeal_225]
      c226 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 226)) = _; rw [colIdeal_226]
      c227 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 227)) = _; rw [colIdeal_227]
      c353 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 353)) = _; rw [colIdeal_353]
      c354 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 354)) = _; rw [colIdeal_354]
      c417 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 417)) = _; rw [colIdeal_417]
      c418 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 418)) = _; rw [colIdeal_418]
      c545 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 545)) = _; rw [colIdeal_545]
      c546 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 546)) = _; rw [colIdeal_546]
      c547 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 547)) = _; rw [colIdeal_547]
      c993 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 993)) = _; rw [colIdeal_993]
      c994 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 994)) = _; rw [colIdeal_994]
      c1313 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 1313)) = _; rw [colIdeal_1313]
      c1314 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 1314)) = _; rw [colIdeal_1314]
      c1377 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 1377)) = _; rw [colIdeal_1377]
      c1378 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 1378)) = _; rw [colIdeal_1378]
      c1379 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 1379)) = _; rw [colIdeal_1379]
      c1953 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 1953)) = _; rw [colIdeal_1953]
      c1954 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 1954)) = _; rw [colIdeal_1954]
      c1955 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 1955)) = _; rw [colIdeal_1955]
      c7713 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 7713)) = _; rw [colIdeal_7713]
      c7714 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 7714)) = _; rw [colIdeal_7714]
      c7715 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 7715)) = _; rw [colIdeal_7715]
      c233 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 488636531)) = _; rw [colIdeal_233]
      c4139 := by show QuotientGroup.mk' _ (idealClass (colIdeal bd 8680113352)) = _; rw [colIdeal_4139] }
  have hbs := badSound hV bd (QuotientGroup.mk' (subH bd cfg.exc)) (clsOf bd cfg.exc) hcb
  have hrows := rowValid_of_ok hV (QuotientGroup.mk' (subH bd cfg.exc)) (clsOf bd cfg.exc)
    not_dvd_exponent_of_good hcls cfg.exc hexc badSpec hbs
  obtain ⟨hgood, hbad⟩ := hF2 (ClassGroup (𝓞 K) ⧸ subH bd cfg.exc) (clsOf bd cfg.exc) hV' hrows
  have hm : ∀ c ∈ badCols, idealClass (colIdeal bd c) ∈ subH bd cfg.exc :=
    fun c hc => mem_subH_of_clsOf (hbad c hc)
  have hbadP : ∀ P : Ideal (𝓞 K), P.IsPrime → ∀ p : ℕ, p ∈ badPrimes → ((p : ℕ) : 𝓞 K) ∈ P →
      idealClass P ∈ subH bd cfg.exc := by
    intro P hP p hp hpP
    simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases bd.t2.complete P hP hpP with h | h
      · rw [h, ← colIdeal_65 bd]; exact hm 65 (by decide)
      · rw [h, ← colIdeal_66 bd]; exact hm 66 (by decide)
    · rcases bd.t3.complete P hP hpP with h | h
      · rw [h, ← colIdeal_97 bd]; exact hm 97 (by decide)
      · rw [h, ← colIdeal_98 bd]; exact hm 98 (by decide)
    · rcases bd.t5.complete P hP hpP with h | h
      · rw [h, ← colIdeal_161 bd]; exact hm 161 (by decide)
      · rw [h, ← colIdeal_162 bd]; exact hm 162 (by decide)
    · rcases bd.t7.complete P hP hpP with h | h | h
      · rw [h, ← colIdeal_225 bd]; exact hm 225 (by decide)
      · rw [h, ← colIdeal_226 bd]; exact hm 226 (by decide)
      · rw [h, ← colIdeal_227 bd]; exact hm 227 (by decide)
    · rcases bd.t11.complete P hP hpP with h | h
      · rw [h, ← colIdeal_353 bd]; exact hm 353 (by decide)
      · rw [h, ← colIdeal_354 bd]; exact hm 354 (by decide)
    · rcases bd.t13.complete P hP hpP with h | h
      · rw [h, ← colIdeal_417 bd]; exact hm 417 (by decide)
      · rw [h, ← colIdeal_418 bd]; exact hm 418 (by decide)
    · rcases bd.t17.complete P hP hpP with h | h | h
      · rw [h, ← colIdeal_545 bd]; exact hm 545 (by decide)
      · rw [h, ← colIdeal_546 bd]; exact hm 546 (by decide)
      · rw [h, ← colIdeal_547 bd]; exact hm 547 (by decide)
    · rcases bd.t31.complete P hP hpP with h | h
      · rw [h, ← colIdeal_993 bd]; exact hm 993 (by decide)
      · rw [h, ← colIdeal_994 bd]; exact hm 994 (by decide)
    · rcases bd.t41.complete P hP hpP with h | h
      · rw [h, ← colIdeal_1313 bd]; exact hm 1313 (by decide)
      · rw [h, ← colIdeal_1314 bd]; exact hm 1314 (by decide)
    · rcases bd.t43.complete P hP hpP with h | h | h
      · rw [h, ← colIdeal_1377 bd]; exact hm 1377 (by decide)
      · rw [h, ← colIdeal_1378 bd]; exact hm 1378 (by decide)
      · rw [h, ← colIdeal_1379 bd]; exact hm 1379 (by decide)
    · rcases bd.t61.complete P hP hpP with h | h | h
      · rw [h, ← colIdeal_1953 bd]; exact hm 1953 (by decide)
      · rw [h, ← colIdeal_1954 bd]; exact hm 1954 (by decide)
      · rw [h, ← colIdeal_1955 bd]; exact hm 1955 (by decide)
    · rcases bd.t241.complete P hP hpP with h | h | h
      · rw [h, ← colIdeal_7713 bd]; exact hm 7713 (by decide)
      · rw [h, ← colIdeal_7714 bd]; exact hm 7714 (by decide)
      · rw [h, ← colIdeal_7715 bd]; exact hm 7715 (by decide)
  have hgoodP : ∀ P : Ideal (𝓞 K), P.IsPrime → ∀ p : ℕ, p.Prime → p ∉ badPrimes → p ≤ 532999 →
      ((p : ℕ) : 𝓞 K) ∈ P → idealClass P ∈ subH bd cfg.exc := by
    intro P hP p hp hnb hle hpP
    have : Fact p.Prime := ⟨hp⟩
    refine idealClass_mem_of_forall_primeAbove_mem_θ' (not_dvd_exponent_of_good p hp hnb) (subH bd cfg.exc) ?_ P hpP
    intro r h0 hr hroot
    obtain ⟨r', rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hr' : r' < p := by exact_mod_cast hr
    obtain ⟨i, hi, he⟩ := hcomp p hp hnb hle r' hr' hroot
    have h1 : clsOf bd cfg.exc (colId p r') = 1 := by
      have h := hgood i hi
      rw [he] at h
      exact h
    have h2 := mem_subH_of_clsOf h1
    rw [colIdeal_colId bd hp.pos hr' (by omega)] at h2
    exact h2
  have key : ∀ c ∈ {c : ClassGroup (𝓞 K) | ∃ P : (Ideal (𝓞 K))⁰, (P : Ideal (𝓞 K)).IsPrime ∧
      Ideal.absNorm (P : Ideal (𝓞 K)) ≤ 532999 ∧ ClassGroup.mk0 P = c}, c ∈ subH bd cfg.exc := by
    rintro c ⟨P, hP, hN, rfl⟩
    rw [← idealClass_mk0]
    have hne : (P : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero P
    obtain ⟨p, hp, hpP, hdvd⟩ := exists_prime_natCast_mem (P : Ideal (𝓞 K)) hne
    have hpos : 0 < Ideal.absNorm (P : Ideal (𝓞 K)) :=
      Nat.pos_of_ne_zero (fun h => hne (Ideal.absNorm_eq_zero_iff.mp h))
    have hple : p ≤ 532999 := (Nat.le_of_dvd hpos hdvd).trans hN
    by_cases hb : p ∈ badPrimes
    · exact hbadP _ hP p hb hpP
    · exact hgoodP _ hP p hp hb hple hpP
  have hcard := card_two_torsion_le _ classGroup_closure_primes_le_533000
    (excClasses bd cfg.exc) (fun c hc => key c hc)
  exact hcard.trans (Nat.pow_le_pow_right (by norm_num) (excClasses_card_le bd cfg.exc))

theorem card_classGroup_two_torsion_le_of_F2 (cfg : Cfg) (entry : ℕ → ℕ × ℕ) (numEntries : ℕ)
    (hcomp : ∀ p : ℕ, p.Prime → p ∉ badPrimes → p ≤ 532999 → ∀ r : ℕ, r < p →
      (p : ℤ) ∣ gZ.eval (r : ℤ) → ∃ i < numEntries, entry i = (p, r))
    (hF2 : F2Cert cfg entry numEntries) :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ cfg.exc.length :=
  card_classGroup_two_torsion_le_of badData cfg entry numEntries hcomp hF2

theorem card_classGroup_two_torsion_le_22 (cfg : Cfg) (entry : ℕ → ℕ × ℕ) (numEntries : ℕ)
    (hexc : cfg.exc.length ≤ 22)
    (hcomp : ∀ p : ℕ, p.Prime → p ∉ badPrimes → p ≤ 532999 → ∀ r : ℕ, r < p →
      (p : ℤ) ∣ gZ.eval (r : ℤ) → ∃ i < numEntries, entry i = (p, r))
    (hF2 : F2Cert cfg entry numEntries) :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 22 :=
  (card_classGroup_two_torsion_le_of_F2 cfg entry numEntries hcomp hF2).trans
    (Nat.pow_le_pow_right (by norm_num) hexc)

end Conjectures.MathEncyclopedia.ExactRank29
end
