import Mathlib
import Conjectures.MathEncyclopedia.ExactRank28.Primes
import Conjectures.MathEncyclopedia.ExactRank28.Lower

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

-- Elkies28.GoodPrimes
section
open UniqueFactorizationMonoid
open scoped NumberField Polynomial nonZeroDivisors

namespace Elkies28

theorem prod_filter_map_prod_eq {β ι M : Type*} [CommMonoid M] [DecidableEq ι] (s : Finset ι)
    (R : ι → β → Prop) [∀ i, DecidablePred (R i)] (f : β → M) (T : Multiset β)
    (h : ∀ a ∈ T, ∃ i ∈ s, R i a ∧ ∀ j ∈ s, R j a → j = i) :
    ∏ i ∈ s, ((T.filter (R i)).map f).prod = (T.map f).prod := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    obtain ⟨i0, hi0, hRi0, huniq⟩ := h a (Multiset.mem_cons_self a T)
    have ih' := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have hstep : ∀ i ∈ s, (((a ::ₘ T).filter (R i)).map f).prod =
        (if i = i0 then f a else 1) * ((T.filter (R i)).map f).prod := by
      intro i hi
      by_cases hR : R i a
      · rw [Multiset.filter_cons_of_pos T hR, Multiset.map_cons, Multiset.prod_cons,
          if_pos (huniq i hi hR)]
      · have hne : i ≠ i0 := fun e => hR (by rw [e]; exact hRi0)
        rw [Multiset.filter_cons_of_neg T hR, if_neg hne, one_mul]
    rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, ih', Finset.prod_ite_eq' s i0,
      if_pos hi0, Multiset.map_cons, Multiset.prod_cons]

section Generic

variable {F : Type*} [Field F] [NumberField F]

theorem intCast_mem_iff_of_natCast_mem {R : Type*} [CommRing R] {p : ℕ} [hpp : Fact p.Prime]
    {P : Ideal R} (hP : P ≠ ⊤) (hpP : (p : R) ∈ P) (m : ℤ) : (m : R) ∈ P ↔ (p : ℤ) ∣ m := by
  constructor
  · intro hm
    by_contra h
    obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hpp.out).coprime_iff_not_dvd.mpr h
    apply hP
    rw [Ideal.eq_top_iff_one]
    have h1 : ((a * (p : ℤ) + b * m : ℤ) : R) ∈ P := by
      push_cast
      exact P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hm)
    rw [hab] at h1
    simpa using h1
  · rintro ⟨k, rfl⟩
    push_cast
    exact P.mul_mem_right _ hpP

theorem ne_bot_of_natCast_mem {p : ℕ} (hp0 : p ≠ 0) {P : Ideal (𝓞 F)} (hP : (p : 𝓞 F) ∈ P) :
    P ≠ ⊥ := by
  rintro rfl
  exact hp0 (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp hP))

theorem liesOver_of_natCast_mem {p : ℕ} [hpp : Fact p.Prime] (P : Ideal (𝓞 F)) [hPprime : P.IsPrime]
    (hP : (p : 𝓞 F) ∈ P) : P.LiesOver (Ideal.span {(p : ℤ)}) := by
  constructor
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hprime : (Ideal.under ℤ P).IsPrime := inferInstance
  refine hmax.eq_of_le hprime.ne_top ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  have h1 : algebraMap ℤ (𝓞 F) (p : ℤ) ∈ P := by simpa using hP
  exact h1

theorem natCast_mem_of_under_eq {p : ℕ} {Q : Ideal (𝓞 F)}
    (h : Ideal.under ℤ Q = Ideal.span {(p : ℤ)}) : (p : 𝓞 F) ∈ Q := by
  have h1 : (p : ℤ) ∈ Ideal.under ℤ Q := by rw [h]; exact Ideal.mem_span_singleton_self _
  have h2 : algebraMap ℤ (𝓞 F) (p : ℤ) ∈ Q := h1
  simpa using h2

theorem exists_prime_natCast_mem (P : Ideal (𝓞 F)) [P.IsPrime] (hP : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ P ∧ p ∣ Ideal.absNorm P := by
  have : NeZero P := ⟨hP⟩
  exact ⟨_, Nat.absNorm_under_prime P, Int.absNorm_under_mem P, Int.absNorm_under_dvd_absNorm P⟩

theorem dvd_absNorm_of_natCast_mem {q : ℕ} (hq : q.Prime) {P : Ideal (𝓞 F)} [P.IsPrime]
    (hP0 : P ≠ ⊥) (h : (q : 𝓞 F) ∈ P) : q ∣ Ideal.absNorm P := by
  have : NeZero P := ⟨hP0⟩
  have h1 : ((q : ℤ) : 𝓞 F) ∈ P := by simpa using h
  rw [Int.cast_mem_ideal_iff, Int.natCast_dvd_natCast] at h1
  have h2 : Ideal.absNorm (Ideal.under ℤ P) = q :=
    (Nat.prime_dvd_prime_iff_eq (Nat.absNorm_under_prime P) hq).mp h1
  rw [← h2]
  exact Int.absNorm_under_dvd_absNorm P

theorem absNorm_span_natCast_of_finrank {n : ℕ} (hn : Module.finrank ℚ F = n) (m : ℕ) :
    Ideal.absNorm (Ideal.span {(m : 𝓞 F)}) = m ^ n := by
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hn]

def primeAbove (α : 𝓞 F) (p : ℕ) (r : ℤ) : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F), α - (r : 𝓞 F)}

theorem natCast_mem_primeAbove (α : 𝓞 F) (p : ℕ) (r : ℤ) : (p : 𝓞 F) ∈ primeAbove α p r :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem sub_mem_primeAbove (α : 𝓞 F) (p : ℕ) (r : ℤ) : α - (r : 𝓞 F) ∈ primeAbove α p r :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

theorem primeAbove_ne_bot (α : 𝓞 F) {p : ℕ} (hp0 : p ≠ 0) (r : ℤ) : primeAbove α p r ≠ ⊥ :=
  ne_bot_of_natCast_mem hp0 (natCast_mem_primeAbove α p r)

theorem primeAbove_le_iff {α : 𝓞 F} {p : ℕ} {r : ℤ} {I : Ideal (𝓞 F)} :
    primeAbove α p r ≤ I ↔ (p : 𝓞 F) ∈ I ∧ α - (r : 𝓞 F) ∈ I := by
  constructor
  · intro h
    exact ⟨h (natCast_mem_primeAbove α p r), h (sub_mem_primeAbove α p r)⟩
  · rintro ⟨h1, h2⟩
    refine Ideal.span_le.mpr ?_
    intro x hx
    rcases hx with rfl | hx
    · exact h1
    · rw [Set.mem_singleton_iff.mp hx]
      exact h2

theorem primeAbove_le_of_dvd (α : 𝓞 F) {p : ℕ} {r r' : ℤ} (h : (p : ℤ) ∣ r - r') :
    primeAbove α p r ≤ primeAbove α p r' := by
  rw [primeAbove_le_iff]
  refine ⟨natCast_mem_primeAbove α p r', ?_⟩
  obtain ⟨k, hk⟩ := h
  have hr : r = r' + p * k := by linarith
  have e : α - (r : 𝓞 F) = (α - (r' : 𝓞 F)) - (p : 𝓞 F) * (k : 𝓞 F) := by
    rw [hr]
    push_cast
    ring
  rw [e]
  exact (primeAbove α p r').sub_mem (sub_mem_primeAbove α p r')
    (Ideal.mul_mem_right _ _ (natCast_mem_primeAbove α p r'))

theorem primeAbove_congr (α : 𝓞 F) {p : ℕ} {r r' : ℤ} (h : (p : ℤ) ∣ r - r') :
    primeAbove α p r = primeAbove α p r' :=
  le_antisymm (primeAbove_le_of_dvd α h)
    (primeAbove_le_of_dvd α (by rw [← neg_sub]; exact (dvd_neg).mpr h))

variable {α : 𝓞 F} {p : ℕ} [hpp : Fact p.Prime]

theorem map_X_sub_C_intCast (p : ℕ) (r : ℤ) :
    (Polynomial.X - Polynomial.C r : ℤ[X]).map (Int.castRingHom (ZMod p)) =
      Polynomial.X - Polynomial.C (r : ZMod p) := by
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eq_intCast]

theorem map_X_sub_C_dvd_map_iff (p : ℕ) (g : ℤ[X]) (r : ℤ) :
    (Polynomial.X - Polynomial.C r : ℤ[X]).map (Int.castRingHom (ZMod p)) ∣
      g.map (Int.castRingHom (ZMod p)) ↔ (p : ℤ) ∣ g.eval r := by
  rw [map_X_sub_C_intCast, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
    Polynomial.eval_intCast_map, eq_intCast, Int.cast_id, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem map_X_sub_C_mem_monicFactorsMod {r : ℤ} (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) :
    (Polynomial.X - Polynomial.C r : ℤ[X]).map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod α p := by
  rw [NumberField.RingOfIntegers.mem_monicFactorsMod_iff]
  refine ⟨?_, ?_, (map_X_sub_C_dvd_map_iff p _ r).mpr hr⟩
  · rw [map_X_sub_C_intCast]
    exact Polynomial.irreducible_X_sub_C _
  · rw [map_X_sub_C_intCast]
    exact Polynomial.monic_X_sub_C _

theorem primeAbove_eq_symm_apply (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) :
    primeAbove α p r = ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
      ⟨_, map_X_sub_C_mem_monicFactorsMod hr⟩ : Ideal (𝓞 F)) := by
  rw [NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hp
    (map_X_sub_C_mem_monicFactorsMod hr)]
  simp [primeAbove]

theorem primeAbove_mem_primesOver (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) :
    primeAbove α p r ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F) := by
  rw [primeAbove_eq_symm_apply hp hr]
  exact ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
    ⟨_, map_X_sub_C_mem_monicFactorsMod hr⟩).2

theorem primeAbove_isPrime (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) : (primeAbove α p r).IsPrime :=
  (primeAbove_mem_primesOver hp hr).1

theorem primeAbove_liesOver (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) : (primeAbove α p r).LiesOver (Ideal.span {(p : ℤ)}) :=
  (primeAbove_mem_primesOver hp hr).2

theorem primeAbove_isMaximal (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) : (primeAbove α p r).IsMaximal :=
  (primeAbove_isPrime hp hr).isMaximal (primeAbove_ne_bot α hpp.out.ne_zero r)

theorem absNorm_primeAbove (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) : Ideal.absNorm (primeAbove α p r) = p := by
  have := primeAbove_isPrime hp hr
  have := primeAbove_liesOver hp hr
  have h3 : p ^ (primeAbove α p r).inertiaDeg ℤ = Ideal.absNorm (primeAbove α p r) :=
    Ideal.pow_inertiaDeg p _
  have h4 : (primeAbove α p r).inertiaDeg ℤ = 1 := by
    rw [primeAbove_eq_symm_apply hp hr,
      NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply hp
        (map_X_sub_C_mem_monicFactorsMod hr),
      map_X_sub_C_intCast, Polynomial.natDegree_X_sub_C]
  rw [← h3, h4, pow_one]

theorem intCast_mem_primeAbove_iff (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) (m : ℤ) :
    (m : 𝓞 F) ∈ primeAbove α p r ↔ (p : ℤ) ∣ m :=
  intCast_mem_iff_of_natCast_mem (primeAbove_isPrime hp hr).ne_top (natCast_mem_primeAbove α p r) m

theorem primeAbove_inj (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r r' : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) (h : primeAbove α p r = primeAbove α p r') :
    (p : ℤ) ∣ r - r' := by
  refine (intCast_mem_primeAbove_iff hp hr _).mp ?_
  have h1 : α - (r' : 𝓞 F) ∈ primeAbove α p r := by
    rw [h]
    exact sub_mem_primeAbove α p r'
  have h2 := (primeAbove α p r).sub_mem h1 (sub_mem_primeAbove α p r)
  have e : ((r - r' : ℤ) : 𝓞 F) = (α - (r' : 𝓞 F)) - (α - (r : 𝓞 F)) := by
    push_cast
    ring
  rw [e]
  exact h2

theorem primeAbove_eq_iff (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r r' : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) :
    primeAbove α p r = primeAbove α p r' ↔ (p : ℤ) ∣ r - r' :=
  ⟨primeAbove_inj hp hr, primeAbove_congr α⟩

theorem eq_primeAbove_or_sq_dvd_absNorm (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α)
    (P : Ideal (𝓞 F)) [hPprime : P.IsPrime] (hP : (p : 𝓞 F) ∈ P) :
    (∃ r : ℤ, 0 ≤ r ∧ r < p ∧ (p : ℤ) ∣ (minpoly ℤ α).eval r ∧ P = primeAbove α p r) ∨
      p ^ 2 ∣ Ideal.absNorm P := by
  have hlies := liesOver_of_natCast_mem P hP
  obtain ⟨P', hP'⟩ : ∃ P' : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F), (P' : Ideal (𝓞 F)) = P :=
    ⟨⟨P, hPprime, hlies⟩, rfl⟩
  obtain ⟨Q, hQe⟩ : ∃ Q, Q = NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp P' :=
    ⟨_, rfl⟩
  have hdeg : (P' : Ideal (𝓞 F)).inertiaDeg ℤ = (Q : (ZMod p)[X]).natDegree := by
    rw [hQe]
    exact NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hp P'
  have hnorm : p ^ (Q : (ZMod p)[X]).natDegree = Ideal.absNorm P := by
    rw [← hdeg, ← hP']
    exact Ideal.pow_inertiaDeg p (P' : Ideal (𝓞 F))
  have hirr := NumberField.RingOfIntegers.irreducible_monicFactorsMod Q
  have hmonic := NumberField.RingOfIntegers.monic_monicFactorsMod Q
  have hdvd := NumberField.RingOfIntegers.monicFactorsMod_dvd_map_minpoly Q
  by_cases h1 : (Q : (ZMod p)[X]).natDegree = 1
  · obtain ⟨a, ha⟩ : ∃ a : ZMod p, (Q : (ZMod p)[X]) = Polynomial.X - Polynomial.C a :=
      ⟨-(Q : (ZMod p)[X]).coeff 0, by
        rw [Polynomial.C_neg, sub_neg_eq_add]
        exact hmonic.eq_X_add_C h1⟩
    have hQ' : (Q : (ZMod p)[X]) =
        (Polynomial.X - Polynomial.C ((a.val : ℕ) : ℤ) : ℤ[X]).map (Int.castRingHom (ZMod p)) := by
      rw [map_X_sub_C_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact ha
    have hroot : (p : ℤ) ∣ (minpoly ℤ α).eval ((a.val : ℕ) : ℤ) :=
      (map_X_sub_C_dvd_map_iff p _ _).mp (by rw [← hQ']; exact hdvd)
    refine Or.inl ⟨((a.val : ℕ) : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt a,
      hroot, ?_⟩
    have key : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
        ⟨_, map_X_sub_C_mem_monicFactorsMod hroot⟩ = P' := by
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext (hQ'.symm.trans (congrArg Subtype.val hQe))
    rw [primeAbove_eq_symm_apply hp hroot, key, hP']
  · right
    have hpos : 0 < (Q : (ZMod p)[X]).natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hirr)
    rw [← hnorm]
    exact pow_dvd_pow p (by omega)

theorem prime_over_classification (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α)
    (h3 : Module.finrank ℚ F = 3) (P : Ideal (𝓞 F)) [P.IsPrime] (hP : (p : 𝓞 F) ∈ P) :
    (∃ r : ℤ, 0 ≤ r ∧ r < p ∧ (p : ℤ) ∣ (minpoly ℤ α).eval r ∧ P = primeAbove α p r) ∨
    (Ideal.absNorm P = p ^ 2 ∧ ∃ r : ℤ, 0 ≤ r ∧ r < p ∧ (p : ℤ) ∣ (minpoly ℤ α).eval r ∧
      P * primeAbove α p r = Ideal.span {(p : 𝓞 F)}) ∨
    (Ideal.absNorm P = p ^ 3 ∧ P = Ideal.span {(p : 𝓞 F)}) := by
  rcases eq_primeAbove_or_sq_dvd_absNorm hp P hP with h | h2
  · exact Or.inl h
  right
  have hpp' := hpp.out
  have hNp : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ 3 := absNorm_span_natCast_of_finrank h3 p
  have hle : Ideal.span {(p : 𝓞 F)} ≤ P := (Ideal.span_singleton_le_iff_mem (I := P)).mpr hP
  have hdvdN : Ideal.absNorm P ∣ p ^ 3 := by
    rw [← hNp]
    exact Ideal.absNorm_dvd_absNorm_of_le hle
  obtain ⟨k, hk3, hk⟩ := (Nat.dvd_prime_pow hpp').mp hdvdN
  have hk2 : 2 ≤ k := by
    rw [hk] at h2
    exact (Nat.pow_dvd_pow_iff_le_right hpp'.one_lt).mp h2
  obtain ⟨J, hJ⟩ : P ∣ Ideal.span {(p : 𝓞 F)} := Ideal.dvd_iff_le.mpr hle
  have hmul : Ideal.absNorm P * Ideal.absNorm J = p ^ 3 := by
    have := congrArg Ideal.absNorm hJ
    rw [hNp, map_mul] at this
    exact this.symm
  have hk' : k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl
  · left
    refine ⟨hk, ?_⟩
    have hJn : Ideal.absNorm J = p := by
      rw [hk] at hmul
      have h4 : p ^ 2 * Ideal.absNorm J = p ^ 2 * p := by
        rw [hmul]
        ring
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hpp'.pos 2) h4
    have hJprime : J.IsPrime :=
      Ideal.isPrime_of_irreducible_absNorm (by rw [hJn]; exact (Nat.prime_iff.mp hpp').irreducible)
    have hpJ : (p : 𝓞 F) ∈ J :=
      (Ideal.span_singleton_le_iff_mem (I := J)).mp
        (Ideal.dvd_iff_le.mp ⟨P, hJ.trans (mul_comm _ _)⟩)
    rcases eq_primeAbove_or_sq_dvd_absNorm hp J hpJ with ⟨r, hr0, hrp, hroot, hJr⟩ | hJ2
    · exact ⟨r, hr0, hrp, hroot, by rw [← hJr, ← hJ]⟩
    · exfalso
      rw [hJn] at hJ2
      have h5 : p ^ 2 ∣ p ^ 1 := by rwa [pow_one]
      have h6 := (Nat.pow_dvd_pow_iff_le_right hpp'.one_lt).mp h5
      omega
  · right
    refine ⟨hk, ?_⟩
    have hJn : Ideal.absNorm J = 1 := by
      rw [hk] at hmul
      have h4 : p ^ 3 * Ideal.absNorm J = p ^ 3 * 1 := by rw [hmul, mul_one]
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hpp'.pos 3) h4
    rw [Ideal.absNorm_eq_one_iff] at hJn
    rw [hJ, hJn, Ideal.mul_top]

theorem idealClass_mem_of_forall_primeAbove_mem (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α)
    (h3 : Module.finrank ℚ F = 3) (H : Subgroup (ClassGroup (𝓞 F)))
    (hH : ∀ r : ℤ, 0 ≤ r → r < p → (p : ℤ) ∣ (minpoly ℤ α).eval r →
      idealClass (primeAbove α p r) ∈ H)
    (P : Ideal (𝓞 F)) [P.IsPrime] (hP : (p : 𝓞 F) ∈ P) : idealClass P ∈ H := by
  have hp0 : p ≠ 0 := hpp.out.ne_zero
  have hPbot : P ≠ ⊥ := ne_bot_of_natCast_mem hp0 hP
  rcases prime_over_classification hp h3 P hP with
    ⟨r, hr0, hrp, hroot, hPr⟩ | ⟨-, r, hr0, hrp, hroot, hmul⟩ | ⟨-, hPp⟩
  · rw [hPr]
    exact hH r hr0 hrp hroot
  · have h1 : idealClass P * idealClass (primeAbove α p r) = 1 := by
      rw [← idealClass_mul hPbot (primeAbove_ne_bot α hp0 r), hmul, idealClass_span_singleton]
    rw [eq_inv_of_mul_eq_one_left h1]
    exact H.inv_mem (hH r hr0 hrp hroot)
  · rw [hPp, idealClass_span_singleton]
    exact H.one_mem

theorem eq_primeAbove_of_mem (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {A B r : ℤ}
    (hB : ¬ (p : ℤ) ∣ B) (hr : (p : ℤ) ∣ A + B * r) (P : Ideal (𝓞 F)) [hPprime : P.IsPrime]
    (hpP : (p : 𝓞 F) ∈ P) (hβ : (A : 𝓞 F) + B * α ∈ P) :
    P = primeAbove α p r ∧ (p : ℤ) ∣ (minpoly ℤ α).eval r := by
  have hne : P ≠ ⊤ := hPprime.ne_top
  have h1 : (B : 𝓞 F) * (α - (r : 𝓞 F)) ∈ P := by
    have h2 : ((A + B * r : ℤ) : 𝓞 F) ∈ P := (intCast_mem_iff_of_natCast_mem hne hpP _).mpr hr
    have e : (B : 𝓞 F) * (α - (r : 𝓞 F)) = ((A : 𝓞 F) + B * α) - ((A + B * r : ℤ) : 𝓞 F) := by
      push_cast
      ring
    rw [e]
    exact P.sub_mem hβ h2
  have hBP : (B : 𝓞 F) ∉ P := fun h => hB ((intCast_mem_iff_of_natCast_mem hne hpP B).mp h)
  have h3 : α - (r : 𝓞 F) ∈ P := (hPprime.mem_or_mem h1).resolve_left hBP
  have hroot : (p : ℤ) ∣ (minpoly ℤ α).eval r := by
    refine (intCast_mem_iff_of_natCast_mem hne hpP _).mp ?_
    have hd : α - (r : 𝓞 F) ∣ ((minpoly ℤ α).map (algebraMap ℤ (𝓞 F))).eval α -
        ((minpoly ℤ α).map (algebraMap ℤ (𝓞 F))).eval (r : 𝓞 F) :=
      Polynomial.sub_dvd_eval_sub _ _ _
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval, zero_sub,
      Polynomial.eval_intCast_map, eq_intCast, Int.cast_id, dvd_neg] at hd
    obtain ⟨c, hc⟩ := hd
    rw [hc]
    exact P.mul_mem_right _ h3
  exact ⟨((primeAbove_isMaximal hp hroot).eq_of_le hne (primeAbove_le_iff.mpr ⟨hpP, h3⟩)).symm, hroot⟩

theorem count_eq_multiplicity_absNorm_of_unique [DecidableEq (Ideal (𝓞 F))] {I 𝔭 : Ideal (𝓞 F)}
    (hI : I ≠ ⊥) (h𝔭 : Ideal.absNorm 𝔭 = p)
    (huniq : ∀ P : Ideal (𝓞 F), P.IsPrime → (p : 𝓞 F) ∈ P → I ≤ P → P = 𝔭) :
    (normalizedFactors I).count 𝔭 = multiplicity p (Ideal.absNorm I) := by
  have hpp' := hpp.out
  have h𝔭bot : 𝔭 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.absNorm_bot] at h𝔭
    exact hpp'.ne_zero h𝔭.symm
  have h𝔭top : 𝔭 ≠ ⊤ := by
    rintro rfl
    rw [Ideal.absNorm_top] at h𝔭
    exact hpp'.one_lt.ne h𝔭
  have hprod : 𝔭 ^ (normalizedFactors I).count 𝔭 *
      ((normalizedFactors I).filter (fun P => ¬ P = 𝔭)).prod = I := by
    rw [← Multiset.prod_replicate, ← Multiset.filter_eq', ← Multiset.prod_add,
      Multiset.filter_add_not (p := fun P => P = 𝔭), Ideal.prod_normalizedFactors_eq_self hI]
  have hJ : ¬ p ∣ Ideal.absNorm ((normalizedFactors I).filter (fun P => ¬ P = 𝔭)).prod := by
    intro hdvd
    obtain ⟨Q, hQmax, hQunder, hQdvd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hpp' _ hdvd
    have hQprime : Q.IsPrime := hQmax.isPrime
    have hpQ : (p : 𝓞 F) ∈ Q := natCast_mem_of_under_eq hQunder
    have hIQ : I ≤ Q := Ideal.le_of_dvd (hQdvd.trans (Dvd.intro_left _ hprod))
    have hQ𝔭 : Q = 𝔭 := huniq Q hQprime hpQ hIQ
    rw [hQ𝔭] at hQdvd hQprime
    obtain ⟨P', hP'mem, hP'dvd⟩ :=
      (Ideal.prime_of_isPrime h𝔭bot hQprime).exists_mem_multiset_dvd hQdvd
    rw [Multiset.mem_filter] at hP'mem
    obtain ⟨hP'nf, hP'ne⟩ := hP'mem
    have hP'prime := prime_of_normalized_factor P' hP'nf
    have hP'max : P'.IsMaximal := (Ideal.isPrime_of_prime hP'prime).isMaximal hP'prime.ne_zero
    exact hP'ne (hP'max.eq_of_le h𝔭top (Ideal.le_of_dvd hP'dvd))
  have hnorm := congrArg Ideal.absNorm hprod
  rw [map_mul, map_pow, h𝔭] at hnorm
  have hJ0 : Ideal.absNorm ((normalizedFactors I).filter (fun P => ¬ P = 𝔭)).prod ≠ 0 :=
    fun h0 => hJ (by rw [h0]; exact dvd_zero p)
  rw [← hnorm, Nat.multiplicity_mul (pow_ne_zero _ hpp'.ne_zero) hJ0, Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd hJ, add_zero]

theorem count_primeAbove_span_linear [DecidableEq (Ideal (𝓞 F))]
    (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {A B r : ℤ} (hB : ¬ (p : ℤ) ∣ B)
    (hr : (p : ℤ) ∣ A + B * r) (hβ : (A : 𝓞 F) + B * α ≠ 0) :
    (normalizedFactors (Ideal.span {(A : 𝓞 F) + B * α})).count (primeAbove α p r) =
      padicValInt p (Algebra.norm ℤ ((A : 𝓞 F) + B * α)) := by
  have hI : Ideal.span {(A : 𝓞 F) + B * α} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hβ
  have hval : padicValInt p (Algebra.norm ℤ ((A : 𝓞 F) + B * α)) =
      multiplicity p (Ideal.absNorm (Ideal.span {(A : 𝓞 F) + B * α})) := by
    rw [Ideal.absNorm_span_singleton]
    rfl
  rw [hval]
  by_cases hroot : (p : ℤ) ∣ (minpoly ℤ α).eval r
  · refine count_eq_multiplicity_absNorm_of_unique hI (absNorm_primeAbove hp hroot) ?_
    intro P hP hpP hle
    have := hP
    exact (eq_primeAbove_of_mem hp hB hr P hpP
      ((Ideal.span_singleton_le_iff_mem (I := P)).mp hle)).1
  · have h0 : ¬ p ∣ Ideal.absNorm (Ideal.span {(A : 𝓞 F) + B * α}) := by
      intro hdvd
      obtain ⟨Q, hQmax, hQunder, hQdvd⟩ :=
        Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hpp.out _ hdvd
      have := hQmax.isPrime
      exact hroot (eq_primeAbove_of_mem hp hB hr Q (natCast_mem_of_under_eq hQunder)
        ((Ideal.span_singleton_le_iff_mem (I := Q)).mp (Ideal.le_of_dvd hQdvd))).2
    rw [multiplicity_eq_zero_of_not_dvd h0, Multiset.count_eq_zero]
    intro hmem
    have := Ideal.isPrime_of_prime (prime_of_normalized_factor _ hmem)
    exact hroot (eq_primeAbove_of_mem hp hB hr _ (natCast_mem_primeAbove α p r)
      ((Ideal.span_singleton_le_iff_mem (I := primeAbove α p r)).mp
        (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hmem)))).2

theorem count_primeAbove_span_linear_eq_zero [DecidableEq (Ideal (𝓞 F))]
    (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {A B r : ℤ}
    (hroot : (p : ℤ) ∣ (minpoly ℤ α).eval r) (hr : ¬ (p : ℤ) ∣ A + B * r) :
    (normalizedFactors (Ideal.span {(A : 𝓞 F) + B * α})).count (primeAbove α p r) = 0 := by
  rw [Multiset.count_eq_zero]
  intro hmem
  have hβ : (A : 𝓞 F) + B * α ∈ primeAbove α p r :=
    (Ideal.span_singleton_le_iff_mem (I := primeAbove α p r)).mp
      (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hmem))
  apply hr
  refine (intCast_mem_primeAbove_iff hp hroot _).mp ?_
  have e : ((A + B * r : ℤ) : 𝓞 F) = ((A : 𝓞 F) + B * α) - B * (α - (r : 𝓞 F)) := by
    push_cast
    ring
  rw [e]
  exact (primeAbove α p r).sub_mem hβ (Ideal.mul_mem_left _ _ (sub_mem_primeAbove α p r))

theorem span_natCast_eq_prod_three (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α)
    (h3 : Module.finrank ℚ F = 3) {r₁ r₂ r₃ : ℤ}
    (h₁ : (p : ℤ) ∣ (minpoly ℤ α).eval r₁) (h₂ : (p : ℤ) ∣ (minpoly ℤ α).eval r₂)
    (h₃ : (p : ℤ) ∣ (minpoly ℤ α).eval r₃)
    (h₁₂ : ¬ (p : ℤ) ∣ r₁ - r₂) (h₁₃ : ¬ (p : ℤ) ∣ r₁ - r₃) (h₂₃ : ¬ (p : ℤ) ∣ r₂ - r₃) :
    Ideal.span {(p : 𝓞 F)} = primeAbove α p r₁ * primeAbove α p r₂ * primeAbove α p r₃ := by
  have hpos := hpp.out.pos
  have m1 := primeAbove_isMaximal hp h₁
  have m2 := primeAbove_isMaximal hp h₂
  have m3 := primeAbove_isMaximal hp h₃
  have c12 : IsCoprime (primeAbove α p r₁) (primeAbove α p r₂) :=
    Ideal.isCoprime_iff_sup_eq.mpr (m1.coprime_of_ne m2 fun h => h₁₂ (primeAbove_inj hp h₁ h))
  have c13 : IsCoprime (primeAbove α p r₁) (primeAbove α p r₃) :=
    Ideal.isCoprime_iff_sup_eq.mpr (m1.coprime_of_ne m3 fun h => h₁₃ (primeAbove_inj hp h₁ h))
  have c23 : IsCoprime (primeAbove α p r₂) (primeAbove α p r₃) :=
    Ideal.isCoprime_iff_sup_eq.mpr (m2.coprime_of_ne m3 fun h => h₂₃ (primeAbove_inj hp h₂ h))
  have c : IsCoprime (primeAbove α p r₁ * primeAbove α p r₂) (primeAbove α p r₃) :=
    c13.mul_left c23
  have hle : Ideal.span {(p : 𝓞 F)} ≤
      primeAbove α p r₁ * primeAbove α p r₂ * primeAbove α p r₃ := by
    rw [Ideal.mul_eq_inf_of_isCoprime c, Ideal.mul_eq_inf_of_isCoprime c12]
    refine le_inf (le_inf ?_ ?_) ?_
    · exact (Ideal.span_singleton_le_iff_mem (I := primeAbove α p r₁)).mpr
        (natCast_mem_primeAbove α p r₁)
    · exact (Ideal.span_singleton_le_iff_mem (I := primeAbove α p r₂)).mpr
        (natCast_mem_primeAbove α p r₂)
    · exact (Ideal.span_singleton_le_iff_mem (I := primeAbove α p r₃)).mpr
        (natCast_mem_primeAbove α p r₃)
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hn := congrArg Ideal.absNorm hJ
  rw [absNorm_span_natCast_of_finrank h3, map_mul, map_mul, map_mul, absNorm_primeAbove hp h₁,
    absNorm_primeAbove hp h₂, absNorm_primeAbove hp h₃] at hn
  have hJ1 : Ideal.absNorm J = 1 := by
    have h4 : p * p * p * Ideal.absNorm J = p * p * p * 1 := by
      rw [← hn]
      ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hpos hpos) hpos) h4
  rw [Ideal.absNorm_eq_one_iff] at hJ1
  rw [hJ, hJ1, Ideal.mul_top]

end Generic

section LocalClass

variable {F : Type*} [Field F] [NumberField F]

open Classical in

noncomputable def factorsOver (p : ℕ) (I : Ideal (𝓞 F)) : Multiset (Ideal (𝓞 F)) :=
  (normalizedFactors I).filter fun P => (p : 𝓞 F) ∈ P

noncomputable def localClass (p : ℕ) (I : Ideal (𝓞 F)) : ClassGroup (𝓞 F) :=
  ((factorsOver p I).map idealClass).prod

theorem mem_factorsOver {q : ℕ} {I P : Ideal (𝓞 F)} :
    P ∈ factorsOver q I ↔ P ∈ normalizedFactors I ∧ (q : 𝓞 F) ∈ P := by
  classical
  rw [factorsOver, Multiset.mem_filter]

theorem count_factorsOver [DecidableEq (Ideal (𝓞 F))] {q : ℕ} {I P : Ideal (𝓞 F)}
    (hP : (q : 𝓞 F) ∈ P) : (factorsOver q I).count P = (normalizedFactors I).count P := by
  classical
  unfold factorsOver
  exact Multiset.count_filter_of_pos (p := fun P : Ideal (𝓞 F) => (q : 𝓞 F) ∈ P) hP

theorem localClass_eq_prod_pow_count [DecidableEq (Ideal (𝓞 F))] {q : ℕ} (I : Ideal (𝓞 F))
    (t : Finset (Ideal (𝓞 F))) (ht : ∀ P ∈ normalizedFactors I, (q : 𝓞 F) ∈ P → P ∈ t)
    (ht' : ∀ P ∈ t, (q : 𝓞 F) ∈ P) :
    localClass q I = ∏ P ∈ t, idealClass P ^ (normalizedFactors I).count P := by
  rw [localClass, Finset.prod_multiset_map_count]
  have hsub : (factorsOver q I).toFinset ⊆ t := fun P hP => by
    obtain ⟨h1, h2⟩ := mem_factorsOver.mp (Multiset.mem_toFinset.mp hP)
    exact ht P h1 h2
  rw [Finset.prod_subset hsub (fun P _ hP => by
    rw [Multiset.count_eq_zero_of_notMem (fun h => hP (Multiset.mem_toFinset.mpr h)), pow_zero])]
  exact Finset.prod_congr rfl fun P hP => by rw [count_factorsOver (ht' P hP)]

theorem localClass_eq_one_of_not_dvd {q : ℕ} (hq : q.Prime) {I : Ideal (𝓞 F)}
    (h : ¬ q ∣ Ideal.absNorm I) : localClass q I = 1 := by
  have h0 : factorsOver q I = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun P hP => ?_
    obtain ⟨h1, h2⟩ := mem_factorsOver.mp hP
    have hprime := prime_of_normalized_factor P h1
    have : P.IsPrime := Ideal.isPrime_of_prime hprime
    exact h ((dvd_absNorm_of_natCast_mem hq hprime.ne_zero h2).trans
      (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors h1))))
  rw [localClass, h0, Multiset.map_zero, Multiset.prod_zero]

theorem prod_localClass {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime)
    (hs' : ∀ q : ℕ, q.Prime → q ∣ Ideal.absNorm I → q ∈ s) :
    ∏ q ∈ s, localClass q I = idealClass I := by
  classical
  rw [← prod_idealClass_normalizedFactors hI]
  unfold localClass factorsOver
  refine prod_filter_map_prod_eq s (fun q P => (q : 𝓞 F) ∈ P) idealClass _ ?_
  intro P hP
  have hPprime : Prime P := prime_of_normalized_factor P hP
  have : P.IsPrime := Ideal.isPrime_of_prime hPprime
  have : NeZero P := ⟨hPprime.ne_zero⟩
  have hq := Nat.absNorm_under_prime P
  have hIP : I ≤ P := Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hP)
  refine ⟨Ideal.absNorm (Ideal.under ℤ P), hs' _ hq ?_, Int.absNorm_under_mem P, ?_⟩
  · exact (Int.absNorm_under_dvd_absNorm P).trans (Ideal.absNorm_dvd_absNorm_of_le hIP)
  · intro j hj hjP
    have h1 : ((j : ℤ) : 𝓞 F) ∈ P := by simpa using hjP
    rw [Int.cast_mem_ideal_iff, Int.natCast_dvd_natCast] at h1
    exact ((Nat.prime_dvd_prime_iff_eq hq (hs j hj)).mp h1).symm

theorem prod_localClass_span_singleton {β : 𝓞 F} (hβ : β ≠ 0) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime)
    (hs' : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ Algebra.norm ℤ β → q ∈ s) :
    ∏ q ∈ s, localClass q (Ideal.span {β}) = 1 := by
  rw [prod_localClass (mt Ideal.span_singleton_eq_bot.mp hβ) s hs, idealClass_span_singleton]
  intro q hq hdvd
  rw [Ideal.absNorm_span_singleton] at hdvd
  exact hs' q hq (Int.natCast_dvd.mpr hdvd)

theorem localClass_span_linear {α : 𝓞 F} {p : ℕ} [hpp : Fact p.Prime]
    (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {A B r : ℤ} (hB : ¬ (p : ℤ) ∣ B)
    (hr : (p : ℤ) ∣ A + B * r) (hβ : (A : 𝓞 F) + B * α ≠ 0) :
    localClass p (Ideal.span {(A : 𝓞 F) + B * α}) =
      idealClass (primeAbove α p r) ^ padicValInt p (Algebra.norm ℤ ((A : 𝓞 F) + B * α)) := by
  classical
  have h1 := localClass_eq_prod_pow_count (q := p) (Ideal.span {(A : 𝓞 F) + B * α})
    {primeAbove α p r}
    (fun P hP hpP => by
      have := Ideal.isPrime_of_prime (prime_of_normalized_factor P hP)
      rw [Finset.mem_singleton]
      exact (eq_primeAbove_of_mem hp hB hr P hpP
        ((Ideal.span_singleton_le_iff_mem (I := P)).mp
          (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hP)))).1)
    (fun P hP => by
      rw [Finset.mem_singleton.mp hP]
      exact natCast_mem_primeAbove α p r)
  rw [h1, Finset.prod_singleton, count_primeAbove_span_linear hp hB hr hβ]

end LocalClass

section Exponent

variable {F : Type*} [Field F] [NumberField F]

theorem intCast_mem_conductor_of_discr_eq (α : 𝓞 F) (B : PowerBasis ℚ F) (hB : B.gen = (α : F))
    (d : ℤ) (hd : Algebra.discr ℚ B.basis = (d : ℚ)) : (d : 𝓞 F) ∈ conductor ℤ α := by
  rw [mem_conductor_iff]
  intro b
  have hint : IsIntegral ℤ B.gen := by
    rw [hB]
    exact α.isIntegral_coe
  have hz : IsIntegral ℤ (algebraMap (𝓞 F) F b) := b.isIntegral_coe
  have h1 := Algebra.discr_mul_isIntegral_mem_adjoin (K := ℚ) hint hz
  rw [hd, hB] at h1
  have h2 : Algebra.adjoin ℤ {(α : F)} =
      (Algebra.adjoin ℤ {α}).map (IsScalarTower.toAlgHom ℤ (𝓞 F) F) :=
    (AlgHom.map_adjoin_singleton (IsScalarTower.toAlgHom ℤ (𝓞 F) F) α).symm
  rw [h2, Subalgebra.mem_map] at h1
  obtain ⟨y, hy, hy'⟩ := h1
  have hy'' : algebraMap (𝓞 F) F y = (d : ℚ) • algebraMap (𝓞 F) F b := hy'
  have hyb : y = (d : 𝓞 F) * b := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [hy'']
    simp [Algebra.smul_def]
  rw [← hyb]
  exact hy

omit [NumberField F] in
theorem not_dvd_exponent_of_intCast_mem_conductor {α : 𝓞 F} {p : ℕ} [hpp : Fact p.Prime] {d : ℤ}
    (hd : (d : 𝓞 F) ∈ conductor ℤ α) (hpd : ¬ (p : ℤ) ∣ d) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent α := by
  rw [NumberField.RingOfIntegers.not_dvd_exponent_iff, codisjoint_iff, Ideal.eq_top_iff_one]
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hpp.out).coprime_iff_not_dvd.mpr hpd
  have h1 : a * (p : ℤ) + b * d ∈
      Ideal.comap (algebraMap ℤ (𝓞 F)) (conductor ℤ α) ⊔ Ideal.span {(p : ℤ)} := by
    refine Submodule.mem_sup.mpr ⟨b * d, ?_, a * (p : ℤ), ?_, by ring⟩
    · have e : algebraMap ℤ (𝓞 F) (b * d) = (b : 𝓞 F) * (d : 𝓞 F) := by simp
      rw [Ideal.mem_comap, e]
      exact Ideal.mul_mem_left _ _ hd
    · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  rwa [hab] at h1

theorem not_dvd_exponent_of_not_dvd_discr (α : 𝓞 F) {p : ℕ} [Fact p.Prime] (B : PowerBasis ℚ F)
    (hB : B.gen = (α : F)) (d : ℤ) (hd : Algebra.discr ℚ B.basis = (d : ℚ))
    (hpd : ¬ (p : ℤ) ∣ d) : ¬ p ∣ NumberField.RingOfIntegers.exponent α :=
  not_dvd_exponent_of_intCast_mem_conductor (intCast_mem_conductor_of_discr_eq α B hB d hd) hpd

theorem exists_intCast_mem_conductor_sq_mul (α : 𝓞 F) (B : PowerBasis ℚ F) (hB : B.gen = (α : F))
    (d : ℤ) (hd : Algebra.discr ℚ B.basis = (d : ℚ)) :
    ∃ t : ℤ, (t : 𝓞 F) ∈ conductor ℤ α ∧ d = t ^ 2 * NumberField.discr F := by
  classical
  let σ := (NumberField.integralBasis F).indexEquiv B.basis
  let e := (NumberField.integralBasis F).reindex σ
  let e' := (NumberField.RingOfIntegers.basis F).reindex σ
  let T : Matrix (Fin B.dim) (Fin B.dim) ℤ := e'.toMatrix (fun j => α ^ (j : ℕ))
  have hT : e.toMatrix B.basis = T.map (Int.castRingHom ℚ) := by
    ext i j
    have h1 : B.basis j = algebraMap (𝓞 F) F (α ^ (j : ℕ)) := by
      rw [PowerBasis.basis_eq_pow, hB]
      exact (map_pow (algebraMap (𝓞 F) F) α _).symm
    rw [Module.Basis.toMatrix_apply, Matrix.map_apply, h1]
    show ((NumberField.integralBasis F).reindex σ).repr _ i =
      Int.castRingHom ℚ (((NumberField.RingOfIntegers.basis F).reindex σ).repr _ i)
    rw [Module.Basis.repr_reindex_apply, Module.Basis.repr_reindex_apply,
      NumberField.integralBasis_repr_apply]
    rfl
  have hsum : ∀ j : Fin B.dim, α ^ (j : ℕ) = ∑ i, T i j • e' i := fun j =>
    (e'.sum_repr (α ^ (j : ℕ))).symm
  have hdet : ∀ k, T.det • e' k = ∑ j, T.adjugate j k • α ^ (j : ℕ) := fun k => by
    have h1 : ∀ i, ∑ j, T.adjugate j k * T i j = if i = k then T.det else 0 := fun i => by
      have h := congrFun (congrFun (Matrix.mul_adjugate T) i) k
      rw [Matrix.mul_apply] at h
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero] at h
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    calc T.det • e' k = ∑ i, (if i = k then T.det else 0) • e' i := by
          simp [ite_smul]
      _ = ∑ i, ∑ j, (T.adjugate j k * T i j) • e' i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← h1 i, Finset.sum_smul]
      _ = ∑ j, ∑ i, (T.adjugate j k * T i j) • e' i := Finset.sum_comm
      _ = ∑ j, T.adjugate j k • α ^ (j : ℕ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hsum j, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
  refine ⟨T.det, ?_, ?_⟩
  · rw [mem_conductor_iff]
    intro x
    have hx : (T.det : 𝓞 F) * x = ∑ k, e'.repr x k • (T.det • e' k) := by
      have h := congrArg (fun y => (T.det : 𝓞 F) * y) (e'.sum_repr x)
      simp only [Finset.mul_sum] at h
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [zsmul_eq_mul]
      ring
    rw [hx]
    refine Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ ?_ _
    rw [hdet k]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ α) _) _
  · have h1 : Algebra.discr ℚ B.basis = (e.toMatrix B.basis).det ^ 2 * Algebra.discr ℚ e := by
      conv_lhs => rw [← e.toMatrix_map_vecMul B.basis]
      rw [Algebra.discr_of_matrix_vecMul]
    have h2 : Algebra.discr ℚ e = (NumberField.discr F : ℚ) := by
      show Algebra.discr ℚ ⇑((NumberField.integralBasis F).reindex σ) = _
      rw [Module.Basis.coe_reindex, Algebra.discr_reindex, NumberField.coe_discr]
    have h3 : (e.toMatrix B.basis).det = ((T.det : ℤ) : ℚ) := by
      rw [hT, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    have h4 : (d : ℚ) = ((T.det ^ 2 * NumberField.discr F : ℤ) : ℚ) := by
      rw [← hd, h1, h2, h3]
      push_cast
      ring
    exact_mod_cast h4

theorem not_dvd_exponent_of_not_sq_dvd_discr (α : 𝓞 F) {p : ℕ} [Fact p.Prime] (B : PowerBasis ℚ F)
    (hB : B.gen = (α : F)) (d : ℤ) (hd : Algebra.discr ℚ B.basis = (d : ℚ))
    (hpd : ¬ (p : ℤ) ^ 2 ∣ d) : ¬ p ∣ NumberField.RingOfIntegers.exponent α := by
  obtain ⟨t, ht, hdt⟩ := exists_intCast_mem_conductor_sq_mul α B hB d hd
  refine not_dvd_exponent_of_intCast_mem_conductor ht fun hpt => hpd ?_
  rw [hdt]
  exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hpt 2) _

end Exponent

section Elkies

theorem gZ_eval (r : ℤ) : gZ.eval r = r ^ 3 - 3 * r ^ 2
    - 321084198649208425360531331349416684014883684994863304024 * r
    + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 := by
  unfold gZ
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]

theorem minpoly_θ'_eval (r : ℤ) : (minpoly ℤ θ').eval r = r ^ 3 - 3 * r ^ 2
    - 321084198649208425360531331349416684014883684994863304024 * r
    + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 := by
  rw [minpoly_θ', gZ_eval]

theorem not_dvd_exponent_of_not_dvd_disc {p : ℕ} [Fact p.Prime] (h : ¬ (p : ℤ) ∣ discG) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent θ' :=
  not_dvd_exponent_of_not_dvd_discr θ' (AdjoinRoot.powerBasis E.f_ne_zero)
    (AdjoinRoot.powerBasis_gen E.f_ne_zero) discG discr_powerBasis h

theorem not_dvd_exponent_of_not_sq_dvd_disc {p : ℕ} [Fact p.Prime] (h : ¬ (p : ℤ) ^ 2 ∣ discG) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent θ' :=
  not_dvd_exponent_of_not_sq_dvd_discr θ' (AdjoinRoot.powerBasis E.f_ne_zero)
    (AdjoinRoot.powerBasis_gen E.f_ne_zero) discG discr_powerBasis h

theorem not_dvd_exponent_48463 : ¬ 48463 ∣ NumberField.RingOfIntegers.exponent θ' := by
  have : Fact (Nat.Prime 48463) := ⟨by norm_num⟩
  refine not_dvd_exponent_of_not_sq_dvd_disc (p := 48463) ?_
  rw [discG_factorisation]
  norm_num

theorem idealClass_mem_of_forall_primeAbove_mem_θ' {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ') (H : Subgroup (ClassGroup (𝓞 K)))
    (hH : ∀ r : ℤ, 0 ≤ r → r < p → (p : ℤ) ∣ gZ.eval r → idealClass (primeAbove θ' p r) ∈ H)
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP : (p : 𝓞 K) ∈ P) : idealClass P ∈ H :=
  idealClass_mem_of_forall_primeAbove_mem hp finrank_K H
    (fun r h0 h1 h2 => hH r h0 h1 (by rwa [minpoly_θ'] at h2)) P hP

end Elkies

end Elkies28
end

-- Elkies28.BadKD.Hook
section
open NumberField UniqueFactorizationMonoid

namespace Elkies28.BadKD

section

variable {F : Type*} [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime]

theorem TwoPrimes.localClass_eq {Q1 Q2 : Ideal (𝓞 F)} {f1 f2 e1 e2 : ℕ}
    (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    localClass p I = idealClass Q1 ^ multiplicity Q1 I * idealClass Q2 ^ multiplicity Q2 I := by
  classical
  have ht : ∀ P ∈ normalizedFactors I, (p : 𝓞 F) ∈ P → P ∈ ({Q1, Q2} : Finset (Ideal (𝓞 F))) := by
    intro P hP hpP
    have hprime := prime_of_normalized_factor P hP
    rcases h.eq_of_mem (Ideal.isPrime_of_prime hprime) hpP with rfl | rfl <;> simp
  have ht' : ∀ P ∈ ({Q1, Q2} : Finset (Ideal (𝓞 F))), (p : 𝓞 F) ∈ P := by
    intro P hP
    rw [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · exact h.natCast_mem1
    · exact h.natCast_mem2
  rw [localClass_eq_prod_pow_count I {Q1, Q2} ht ht', Finset.prod_pair h.ne,
    count_normalizedFactors_eq_multiplicity h.prime1 h.ne_bot1 hI,
    count_normalizedFactors_eq_multiplicity h.prime2 h.ne_bot2 hI]

theorem ThreePrimes.localClass_eq {Q1 Q2 Q3 : Ideal (𝓞 F)} (h : ThreePrimes p Q1 Q2 Q3)
    {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    localClass p I = idealClass Q1 ^ multiplicity Q1 I *
      (idealClass Q2 ^ multiplicity Q2 I * idealClass Q3 ^ multiplicity Q3 I) := by
  classical
  have ht : ∀ P ∈ normalizedFactors I, (p : 𝓞 F) ∈ P →
      P ∈ ({Q1, Q2, Q3} : Finset (Ideal (𝓞 F))) := by
    intro P hP hpP
    have hprime := prime_of_normalized_factor P hP
    rcases h.eq_of_mem (Ideal.isPrime_of_prime hprime) hpP with rfl | rfl | rfl <;> simp
  have ht' : ∀ P ∈ ({Q1, Q2, Q3} : Finset (Ideal (𝓞 F))), (p : 𝓞 F) ∈ P := by
    intro P hP
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact natCast_mem_of_absNorm h.norm1
    · exact natCast_mem_of_absNorm h.norm2
    · exact natCast_mem_of_absNorm h.norm3
  have hnot : Q1 ∉ ({Q2, Q3} : Finset (Ideal (𝓞 F))) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h1 | h1)
    · exact h.ne12 h1
    · exact h.ne13 h1
  rw [localClass_eq_prod_pow_count I {Q1, Q2, Q3} ht ht', Finset.prod_insert hnot,
    Finset.prod_pair h.ne23,
    count_normalizedFactors_eq_multiplicity h.prime1 h.ne_bot1 hI,
    count_normalizedFactors_eq_multiplicity h.prime2 h.ne_bot2 hI,
    count_normalizedFactors_eq_multiplicity h.prime3 h.ne_bot3 hI]

end

theorem linear_ne_zero {A B : ℤ} (h : Nlin A B ≠ 0) : (A : 𝓞 K) + (B : 𝓞 K) * θ' ≠ 0 := by
  intro h0
  apply h
  rw [← norm_linear, h0, Algebra.norm_zero]

theorem span_linear_ne_bot {A B : ℤ} (h : Nlin A B ≠ 0) :
    Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'} ≠ ⊥ :=
  span_singleton_ne_bot (linear_ne_zero h)

end Elkies28.BadKD
end

-- Elkies28.BadKD.P2
section
open NumberField

namespace Elkies28.BadKD.P2

noncomputable section

theorem fact : Fact (Nat.Prime 2) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 2) := fact

def Rk : ℤ := 15649476776909805755

def Q1 : Ideal (𝓞 K) := Ideal.span {((2 : ℕ) : 𝓞 K), θ' - ((1 : ℤ) : 𝓞 K)}

def Q2 : Ideal (𝓞 K) := Ideal.span {((2 : ℕ) : 𝓞 K), el (-142097158853) 252478706889 562703266125}

theorem g_R0 : ((2 : ℕ) : ℤ) ∣ gI 1 := by norm_num [gI]

theorem g_R0' : ¬ ((2 : ℕ) : ℤ) ^ 2 ∣ gI 1 := by norm_num [gI]

theorem gd_R0 : ¬ ((2 : ℕ) : ℤ) ∣ gI' 1 := by norm_num [gI']

theorem Rk_cong : ((2 : ℕ) : ℤ) ∣ Rk - 1 := by norm_num [Rk]

theorem g_Rk : ((2 : ℕ) : ℤ) ^ 65 ∣ gI Rk := by norm_num [gI, Rk]

theorem pi_mul : ((1024 : ℤ) : 𝓞 K) * (el (-142097158853) 252478706889 562703266125) = (θ' - ((932 : ℤ) : 𝓞 K)) * (θ' - ((1211 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast
  ring

theorem ident : (θ' - ((1 : ℤ) : 𝓞 K)) * (el (-142097158853) 252478706889 562703266125) ^ 2 = ((2 : ℕ) : 𝓞 K) * (el (-337875387308974594301022688192928638594823235968901466517718702115824763316497628696149532795034767567600462879042943027112966441848939) 147478670056635113843303728283985049228283080993776480973390167488725744463754603906630214024763509176581532 (-606341111822438067755491063173919755171825281206702464737056672291990748965867598407224217500)) := by
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast
  linear_combination ((321084198649208425360531331349416684014883684994870145211/1048576 : K) + (-1071/262144 : K) * θ + (1/1048576 : K) * θ ^ 2) * θ_rel

theorem norm_pi : ¬ ((2 : ℕ) : ℤ) ^ 2 ∣ Algebra.norm ℤ (el (-142097158853) 252478706889 562703266125) :=
  not_sq_dvd_norm_of_mul 30 pi_mul (by norm_num) (by norm_num [gI])

theorem dec : TwoPrimes 2 Q1 Q2 1 1 1 2 := twoPrimes_R g_R0' gd_R0 norm_pi ident

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem absNorm_Q1 : Ideal.absNorm Q1 = 2 := by
  have h := dec.norm1
  rwa [pow_one] at h

theorem absNorm_Q2 : Ideal.absNorm Q2 = 2 := by
  have h := dec.norm2
  rwa [pow_one] at h

theorem Q1_ne_Q2 : Q1 ≠ Q2 := dec.ne

theorem span_p : Ideal.span {((2 : ℕ) : 𝓞 K)} = Q1 * Q2 ^ 2 := by
  have h := dec.span_eq
  rwa [pow_one] at h

theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((2 : ℕ) : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 :=
  dec.eq_of_mem hP h

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 65) (h1 : (2 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (2 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 2) (R0 := 1) absNorm_Q1 gd_R0 g_R0' Rk_cong g_Rk A B hj h1 h2

theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (2 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (2 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n := by
  have h := dec.sum_linear A B h1 h2
  rwa [one_mul, one_mul] at h

theorem mult_Q2 (A B : ℤ) {j n : ℕ} (hj : j < 65) (h1 : (2 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (2 : ℤ) ^ (j + 1) ∣ A + B * Rk) (h3 : (2 : ℤ) ^ n ∣ Nlin A B)
    (h4 : ¬ (2 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
  have a := mult_Q1 A B hj h1 h2
  have b := mult_sum A B h3 h4
  omega

theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (2 : ℤ) ^ v ∣ n) (h2 : ¬ (2 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast1 h1 h2
  rwa [one_mul] at h

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (2 : ℤ) ^ v ∣ n) (h2 : ¬ (2 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = 2 * v := dec.multiplicity_intCast2 h1 h2

end

end Elkies28.BadKD.P2
end

-- Elkies28.BadKD.P3
section
open NumberField

namespace Elkies28.BadKD.P3

noncomputable section

theorem fact : Fact (Nat.Prime 3) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 3) := fact

def Rk1 : ℤ := 3 * 4435539870885260490 + 1

def Rk2 : ℤ := 3 * 11866029849100044550 + 1

def Rk3 : ℤ := 3 * 8013761198128552562 + 1

theorem Rk1_eq : Rk1 = 13306619612655781471 := by norm_num [Rk1]

theorem Rk2_eq : Rk2 = 35598089547300133651 := by norm_num [Rk2]

theorem Rk3_eq : Rk3 = 24041283594385657687 := by norm_num [Rk3]

def Q1 : Ideal (𝓞 K) := Ideal.span {((3 : ℕ) : 𝓞 K), ω₂' - ((3 : ℤ) : 𝓞 K)}

def Q2 : Ideal (𝓞 K) := Ideal.span {((3 : ℕ) : 𝓞 K), ω₂' - ((4 : ℤ) : 𝓞 K)}

def Q3 : Ideal (𝓞 K) := Ideal.span {((3 : ℕ) : 𝓞 K), ω₂' - ((2 : ℤ) : 𝓞 K)}

theorem mem1 : ω₂' - ((3 : ℤ) : 𝓞 K) ∈ Q1 := right_mem_span_pair _ _

theorem mem2 : ω₂' - ((4 : ℤ) : 𝓞 K) ∈ Q2 := right_mem_span_pair _ _

theorem mem3 : ω₂' - ((2 : ℤ) : 𝓞 K) ∈ Q3 := right_mem_span_pair _ _

theorem three_mul_sub (r : ℤ) :
    ((3 : ℤ) : 𝓞 K) * (ω₂' - (r : 𝓞 K)) = θ' - ((3 * r + 1 : ℤ) : 𝓞 K) := by
  rw [mul_sub, three_mul_ω₂']
  push_cast
  ring

theorem norm_pi (r : ℤ) (h : ¬ ((3 : ℕ) : ℤ) ^ (3 + 2) ∣ gI (3 * r + 1)) :
    ¬ ((3 : ℕ) : ℤ) ^ 2 ∣ Algebra.norm ℤ (ω₂' - (r : 𝓞 K)) := by
  have h' := norm_of_mul_eq (three_mul_sub r)
  rw [norm_sub] at h'
  exact not_dvd_of_mul_eq (m := 3) h' (by norm_num) (by rw [dvd_neg]; exact h)

theorem ident : (ω₂' - ((3 : ℤ) : 𝓞 K)) * (ω₂' - ((4 : ℤ) : 𝓞 K)) * (ω₂' - ((2 : ℤ) : 𝓞 K)) = ((3 : ℕ) : 𝓞 K) * (el (-27244730307184637208519889924245949448661382884393780392242072184540697666934838180) 11892007357378089828167827087015432741291902153744465090 (-192069381504000)) := by
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast
  linear_combination ((1/27 : K)) * θ_rel

theorem dec : ThreePrimes 3 Q1 Q2 Q3 := by
  obtain ⟨e1, e2, e3, hs⟩ := shapeT finrank_K (norm_pi 3 (by norm_num [gI]))
    (norm_pi 4 (by norm_num [gI])) (norm_pi 2 (by norm_num [gI])) ident
  have e1' : Ideal.absNorm Q1 = 3 := e1
  have e2' : Ideal.absNorm Q2 = 3 := e2
  have e3' : Ideal.absNorm Q3 = 3 := e3
  exact
    { norm1 := e1'
      norm2 := e2'
      norm3 := e3'
      ne12 := ne_of_sub_eq_intCast (natCast_mem_of_absNorm e1') (ne_top_of_absNorm e1') mem1 mem2
        (c := 1) (by push_cast; ring) (by norm_num)
      ne13 := ne_of_sub_eq_intCast (natCast_mem_of_absNorm e1') (ne_top_of_absNorm e1') mem1 mem3
        (c := -1) (by push_cast; ring) (by norm_num)
      ne23 := ne_of_sub_eq_intCast (natCast_mem_of_absNorm e2') (ne_top_of_absNorm e2') mem2 mem3
        (c := -2) (by push_cast; ring) (by norm_num)
      span_eq := hs }

theorem sub_notMem_sq {Q Q' Q'' : Ideal (𝓞 K)} (h : ThreePrimes 3 Q Q' Q'') {rj r : ℤ}
    (hmem : ω₂' - (rj : 𝓞 K) ∈ Q) (hr : ¬ ((3 : ℕ) : ℤ) ∣ r - rj) :
    θ' - ((3 * r + 1 : ℤ) : 𝓞 K) ∉ Q ^ (1 + 1) := by
  intro hx
  have hprime : Prime Q := Ideal.prime_of_isPrime h.ne_bot1 h.prime1
  have h3 : ((3 : ℕ) : 𝓞 K) ∈ Q := natCast_mem_of_absNorm h.norm1
  have hnot : ω₂' - (r : 𝓞 K) ∉ Q := by
    intro hm
    have hm' : ((r - rj : ℤ) : 𝓞 K) ∈ Q := by
      have e2 : ((r - rj : ℤ) : 𝓞 K) = (ω₂' - (rj : 𝓞 K)) - (ω₂' - (r : 𝓞 K)) := by
        push_cast; ring
      rw [e2]
      exact Q.sub_mem hmem hm
    exact hr ((intCast_mem_iff h3 h.prime1.ne_top _).mp hm')
  rw [← three_mul_sub r] at hx
  have h3' : ((3 : ℤ) : 𝓞 K) ∈ Q ^ (1 + 1) := mem_pow_of_mul_mem hprime hx hnot
  have e : ((3 : ℤ) : 𝓞 K) = ((3 : ℕ) : 𝓞 K) := by norm_num
  rw [e] at h3'
  exact h.natCast_notMem_sq1 h3'

theorem sub_mem_pow {Qa Qb Qc : Ideal (𝓞 K)} (h : ThreePrimes 3 Qa Qb Qc) {rb rc r : ℤ} {k : ℕ}
    (hb : ω₂' - (rb : 𝓞 K) ∈ Qb) (hc : ω₂' - (rc : 𝓞 K) ∈ Qc)
    (hrb : ¬ ((3 : ℕ) : ℤ) ∣ r - rb) (hrc : ¬ ((3 : ℕ) : ℤ) ∣ r - rc)
    (hk : ((3 : ℕ) : ℤ) ^ (k + 2) ∣ gI (3 * r + 1)) :
    θ' - ((3 * r + 1 : ℤ) : 𝓞 K) ∈ Qa ^ k := by
  have hx2 := sub_notMem_sq h.rot hb hrb
  have hx3 := sub_notMem_sq h.rot.rot hc hrc
  have hx0 : θ' - ((3 * r + 1 : ℤ) : 𝓞 K) ≠ 0 := fun h0 => hx2 (by rw [h0]; exact zero_mem _)
  exact h.mem_pow1 (n := k + 2) (c2 := 1) (c3 := 1) hx0
    (by rw [norm_sub, dvd_neg]; exact hk) hx2 hx3 (by omega)

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 41) (h1 : (3 : ℤ) ^ j ∣ A + B * Rk1)
    (h2 : ¬ (3 : ℤ) ^ (j + 1) ∣ A + B * Rk1) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm1 dec.natCast_notMem_sq1
    (sub_mem_pow dec (r := 4435539870885260490) (k := 41) mem2 mem3 (by norm_num) (by norm_num)
      (by norm_num [gI])) A B hj h1 h2

theorem mult_Q2 (A B : ℤ) {j : ℕ} (hj : j < 41) (h1 : (3 : ℤ) ^ j ∣ A + B * Rk2)
    (h2 : ¬ (3 : ℤ) ^ (j + 1) ∣ A + B * Rk2) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm2 dec.rot.natCast_notMem_sq1
    (sub_mem_pow dec.rot (r := 11866029849100044550) (k := 41) mem3 mem1 (by norm_num) (by norm_num)
      (by norm_num [gI])) A B hj h1 h2

theorem mult_Q3 (A B : ℤ) {j : ℕ} (hj : j < 41) (h1 : (3 : ℤ) ^ j ∣ A + B * Rk3)
    (h2 : ¬ (3 : ℤ) ^ (j + 1) ∣ A + B * Rk3) :
    multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm3 dec.rot.rot.natCast_notMem_sq1
    (sub_mem_pow dec.rot.rot (r := 8013761198128552562) (k := 41) mem1 mem2 (by norm_num) (by norm_num)
      (by norm_num [gI])) A B hj h1 h2

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem Q3_isPrime : Q3.IsPrime := dec.prime3

theorem absNorm_Q1 : Ideal.absNorm Q1 = 3 := dec.norm1

theorem absNorm_Q2 : Ideal.absNorm Q2 = 3 := dec.norm2

theorem absNorm_Q3 : Ideal.absNorm Q3 = 3 := dec.norm3

theorem span_p : Ideal.span {((3 : ℕ) : 𝓞 K)} = Q1 * Q2 * Q3 := dec.span_eq

theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((3 : ℕ) : 𝓞 K) ∈ P) :
    P = Q1 ∨ P = Q2 ∨ P = Q3 :=
  dec.eq_of_mem hP h

theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (3 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (3 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n :=
  dec.sum_linear A B h1 h2

theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (3 : ℤ) ^ v ∣ n) (h2 : ¬ (3 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v :=
  dec.multiplicity_intCast1 h1 h2

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (3 : ℤ) ^ v ∣ n) (h2 : ¬ (3 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = v :=
  dec.rot.multiplicity_intCast1 h1 h2

theorem mult_int_Q3 {n : ℤ} {v : ℕ} (h1 : (3 : ℤ) ^ v ∣ n) (h2 : ¬ (3 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q3 (Ideal.span {(n : 𝓞 K)}) = v :=
  dec.rot.rot.multiplicity_intCast1 h1 h2

end

end Elkies28.BadKD.P3
end

-- Elkies28.BadKD.P5
section
open NumberField

namespace Elkies28.BadKD.P5

noncomputable section

theorem fact : Fact (Nat.Prime 5) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 5) := fact

def Rk1 : ℤ := 8941145729883271632

def Rk2 : ℤ := 6485751300080262248

def Rk3 : ℤ := 21826005954655606748

def Q1 : Ideal (𝓞 K) := Ideal.span {((5 : ℕ) : 𝓞 K), θ' - ((2 : ℤ) : 𝓞 K)}

def Q2 : Ideal (𝓞 K) := Ideal.span {((5 : ℕ) : 𝓞 K), el (-1164059934318) 2068305566877 4609665156096}

def Q3 : Ideal (𝓞 K) := Ideal.span {((5 : ℕ) : 𝓞 K), el (-1164059934282) 2068305566859 4609665156096}

theorem pi2_mem : el (-1164059934318) 2068305566877 4609665156096 ∈ Q2 := right_mem_span_pair _ _

theorem pi3_mem : el (-1164059934282) 2068305566859 4609665156096 ∈ Q3 := right_mem_span_pair _ _

theorem g_R0' : ¬ ((5 : ℕ) : ℤ) ^ 2 ∣ gI 2 := by norm_num [gI]

theorem gd_R0 : ¬ ((5 : ℕ) : ℤ) ∣ gI' 2 := by norm_num [gI']

theorem pi2_mul : ((125 : ℤ) : 𝓞 K) * (el (-1164059934318) 2068305566877 4609665156096) = (θ' - ((7 : ℤ) : 𝓞 K)) * (θ' - ((373 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast
  ring

theorem pi3_mul : ((125 : ℤ) : 𝓞 K) * (el (-1164059934282) 2068305566859 4609665156096) = (θ' - ((7 : ℤ) : 𝓞 K)) * (θ' - ((1123 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast
  ring

theorem pi_sub : el (-1164059934318) 2068305566877 4609665156096 - (el (-1164059934282) 2068305566859 4609665156096) = ((6 : ℤ) : 𝓞 K) * (θ' - ((7 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast
  ring

theorem ident : (θ' - ((2 : ℤ) : 𝓞 K)) * (el (-1164059934318) 2068305566877 4609665156096) * (el (-1164059934282) 2068305566859 4609665156096) = ((5 : ℕ) : 𝓞 K) * (el (-9069773366346120811361002657141461507666057458670585914094782448439743640434640068217028877592078848792938836727640182579220940361939004) 3958850404692639261013914649682087034459420083280259858109713883785097362275837683798291615539558957184479650 (-16276345284360315374970407433099142151690545513724351403556019543665446765269593924043778051072)) := by
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast
  linear_combination ((321084198649208425360531331349416684014883684994863742389/15625 : K) + (-1509/15625 : K) * θ + (1/15625 : K) * θ ^ 2) * θ_rel

theorem span_pair_le {a b : 𝓞 K} {I : Ideal (𝓞 K)} (ha : a ∈ I) (hb : b ∈ I) :
    Ideal.span {a, b} ≤ I := by
  rw [Ideal.span_le]
  rintro x (rfl | rfl)
  · exact ha
  · exact hb

theorem Q1_le {Q : Ideal (𝓞 K)} (h5 : ((5 : ℕ) : 𝓞 K) ∈ Q) (h7 : θ' - ((7 : ℤ) : 𝓞 K) ∈ Q) : Q1 ≤ Q := by
  have e : θ' - ((2 : ℤ) : 𝓞 K) = (θ' - ((7 : ℤ) : 𝓞 K)) + ((5 : ℕ) : 𝓞 K) := by
    push_cast; ring
  exact span_pair_le h5 (by rw [e]; exact Q.add_mem h7 h5)

theorem dec : ThreePrimes 5 Q1 Q2 Q3 := by
  obtain ⟨e1, e2, e3, hs⟩ := shapeT finrank_K
    (show ¬ ((5 : ℕ) : ℤ) ^ 2 ∣ Algebra.norm ℤ (θ' - ((2 : ℤ) : 𝓞 K)) by
      rw [norm_sub, dvd_neg]; exact g_R0')
    (not_sq_dvd_norm_of_mul 9 pi2_mul (by norm_num) (by norm_num [gI]))
    (not_sq_dvd_norm_of_mul 9 pi3_mul (by norm_num) (by norm_num [gI])) ident
  have e1' : Ideal.absNorm Q1 = 5 := e1
  have e2' : Ideal.absNorm Q2 = 5 := e2
  have e3' : Ideal.absNorm Q3 = 5 := e3
  have hs' : Ideal.span {((5 : ℕ) : 𝓞 K)} = Q1 * Q2 * Q3 := hs
  have hsq : ((5 : ℕ) : 𝓞 K) ∉ Q1 ^ 2 := natCast_notMem_P1_sq (p := 5) (R0 := 2) e1' gd_R0 g_R0'
  have h12 : Q1 ≠ Q2 := by
    intro heq
    apply hsq
    have hle : Ideal.span {((5 : ℕ) : 𝓞 K)} ≤ Q1 ^ 2 := by
      rw [hs', ← heq, sq]
      exact Ideal.mul_le_left
    exact hle (Ideal.mem_span_singleton_self _)
  have h13 : Q1 ≠ Q3 := by
    intro heq
    apply hsq
    have hle : Ideal.span {((5 : ℕ) : 𝓞 K)} ≤ Q1 ^ 2 := by
      rw [hs', ← heq, mul_right_comm Q1 Q2 Q1, sq]
      exact Ideal.mul_le_left
    exact hle (Ideal.mem_span_singleton_self _)
  have h23 : Q2 ≠ Q3 := by
    intro heq
    have hQ2 : Q2.IsPrime := isPrime_of_absNorm e2'
    have h5 : ((5 : ℕ) : 𝓞 K) ∈ Q2 := natCast_mem_of_absNorm e2'
    have hd : el (-1164059934318) 2068305566877 4609665156096 - (el (-1164059934282) 2068305566859 4609665156096) ∈ Q2 :=
      Q2.sub_mem pi2_mem (by rw [heq]; exact pi3_mem)
    rw [pi_sub] at hd
    rcases hQ2.mem_or_mem hd with h6 | h7
    · exact absurd ((intCast_mem_iff h5 hQ2.ne_top _).mp h6) (by norm_num)
    · exact h12 (eq_of_le_of_absNorm_dvd (ne_bot_of_absNorm e2') (Q1_le h5 h7)
        (by simp only [e1', e2', dvd_refl]))
  exact
    { norm1 := e1'
      norm2 := e2'
      norm3 := e3'
      ne12 := h12
      ne13 := h13
      ne23 := h23
      span_eq := hs' }

theorem sub_mem_pow {Qa Qb : Ideal (𝓞 K)} (h : ThreePrimes 5 Qa Qb Q1) {πb : 𝓞 K} {Rb : ℤ}
    (hπb : πb ∈ Qb) (eb : ((125 : ℤ) : 𝓞 K) * πb = (θ' - ((7 : ℤ) : 𝓞 K)) * (θ' - (Rb : 𝓞 K)))
    {R : ℤ} {k : ℕ} (hR1 : ¬ ((5 : ℕ) : ℤ) ∣ R - 2) (hRb : ¬ ((5 : ℕ) : ℤ) ^ (3 + 1) ∣ Rb - R)
    (hk : ((5 : ℕ) : ℤ) ^ (k + 3) ∣ gI R) : θ' - (R : 𝓞 K) ∈ Qa ^ k := by
  have h5b : ((5 : ℕ) : 𝓞 K) ∈ Qb := natCast_mem_of_absNorm h.norm2
  have hPb : Prime Qb := Ideal.prime_of_isPrime h.ne_bot2 h.prime2
  have h7 : θ' - ((7 : ℤ) : 𝓞 K) ∉ Qb := by
    intro hm
    exact h.ne23 (eq_of_le_of_absNorm_dvd h.ne_bot2 (Q1_le h5b hm)
      (by simp only [h.norm3, h.norm2, dvd_refl])).symm
  have hRb4 : θ' - (Rb : 𝓞 K) ∈ Qb ^ (3 + 1) := by
    refine mem_pow_of_mul_mem hPb (b := θ' - ((7 : ℤ) : 𝓞 K)) ?_ h7
    rw [mul_comm (θ' - (Rb : 𝓞 K)), ← eb, pow_succ]
    refine Ideal.mul_mem_mul ?_ hπb
    have e : ((125 : ℤ) : 𝓞 K) = ((5 : ℕ) : 𝓞 K) ^ 3 := by norm_num
    rw [e]
    exact Ideal.pow_mem_pow h5b 3
  have hb4 : θ' - (R : 𝓞 K) ∉ Qb ^ (3 + 1) := by
    intro hm
    have hm' : ((Rb - R : ℤ) : 𝓞 K) ∈ Qb ^ (3 + 1) := by
      have e : ((Rb - R : ℤ) : 𝓞 K) = (θ' - (R : 𝓞 K)) - (θ' - (Rb : 𝓞 K)) := by
        push_cast; ring
      rw [e]
      exact (Qb ^ (3 + 1)).sub_mem hm hRb4
    exact hRb ((intCast_mem_pow_iff h.norm2 h.rot.natCast_notMem_sq1 (3 + 1) _).mp hm')
  have h1 : θ' - (R : 𝓞 K) ∉ Q1 ^ (0 + 1) := by
    rw [zero_add, pow_one]
    intro hm
    have hm' : ((R - 2 : ℤ) : 𝓞 K) ∈ Q1 := by
      have e : ((R - 2 : ℤ) : 𝓞 K) = (θ' - ((2 : ℤ) : 𝓞 K)) - (θ' - (R : 𝓞 K)) := by
        push_cast; ring
      rw [e]
      exact Q1.sub_mem (right_mem_span_pair _ _) hm
    exact hR1 ((intCast_mem_iff (natCast_mem_of_absNorm h.norm3) h.prime3.ne_top _).mp hm')
  have hx0 : θ' - (R : 𝓞 K) ≠ 0 := fun h0 => h1 (by rw [h0]; exact zero_mem _)
  exact h.mem_pow1 (n := k + 3) (c2 := 3) (c3 := 0) hx0
    (by rw [norm_sub, dvd_neg]; exact hk) hb4 h1 (by omega)

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 28) (h1 : (5 : ℤ) ^ j ∣ A + B * Rk1)
    (h2 : ¬ (5 : ℤ) ^ (j + 1) ∣ A + B * Rk1) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 5) (R0 := 2) dec.norm1 gd_R0 g_R0' (R := Rk1) (k := 28)
    (by norm_num [Rk1]) (by norm_num [gI, Rk1]) A B hj h1 h2

theorem mult_Q2 (A B : ℤ) {j : ℕ} (hj : j < 28) (h1 : (5 : ℤ) ^ j ∣ A + B * Rk2)
    (h2 : ¬ (5 : ℤ) ^ (j + 1) ∣ A + B * Rk2) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm2 dec.rot.natCast_notMem_sq1
    (sub_mem_pow dec.rot pi3_mem pi3_mul (R := Rk2) (k := 28) (by norm_num [Rk2]) (by norm_num [Rk2])
      (by norm_num [gI, Rk2])) A B hj h1 h2

theorem mult_Q3 (A B : ℤ) {j : ℕ} (hj : j < 28) (h1 : (5 : ℤ) ^ j ∣ A + B * Rk3)
    (h2 : ¬ (5 : ℤ) ^ (j + 1) ∣ A + B * Rk3) :
    multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm3 dec.rot.rot.natCast_notMem_sq1
    (sub_mem_pow dec.rot.rot.swap23 pi2_mem pi2_mul (R := Rk3) (k := 28) (by norm_num [Rk3])
      (by norm_num [Rk3]) (by norm_num [gI, Rk3])) A B hj h1 h2

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem Q3_isPrime : Q3.IsPrime := dec.prime3

theorem absNorm_Q1 : Ideal.absNorm Q1 = 5 := dec.norm1

theorem absNorm_Q2 : Ideal.absNorm Q2 = 5 := dec.norm2

theorem absNorm_Q3 : Ideal.absNorm Q3 = 5 := dec.norm3

theorem span_p : Ideal.span {((5 : ℕ) : 𝓞 K)} = Q1 * Q2 * Q3 := dec.span_eq

theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((5 : ℕ) : 𝓞 K) ∈ P) :
    P = Q1 ∨ P = Q2 ∨ P = Q3 :=
  dec.eq_of_mem hP h

theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (5 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (5 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n :=
  dec.sum_linear A B h1 h2

theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (5 : ℤ) ^ v ∣ n) (h2 : ¬ (5 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v :=
  dec.multiplicity_intCast1 h1 h2

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (5 : ℤ) ^ v ∣ n) (h2 : ¬ (5 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = v :=
  dec.rot.multiplicity_intCast1 h1 h2

theorem mult_int_Q3 {n : ℤ} {v : ℕ} (h1 : (5 : ℤ) ^ v ∣ n) (h2 : ¬ (5 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q3 (Ideal.span {(n : 𝓞 K)}) = v :=
  dec.rot.rot.multiplicity_intCast1 h1 h2

end

end Elkies28.BadKD.P5
end

-- Elkies28.BadKD.P7
section
open NumberField

namespace Elkies28.BadKD.P7

noncomputable section

theorem fact : Fact (Nat.Prime 7) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 7) := fact

def Rk : ℤ := 23524941289186963216

def Q1 : Ideal (𝓞 K) := Ideal.span {((7 : ℕ) : 𝓞 K), θ' - ((10 : ℤ) : 𝓞 K)}

def Q2 : Ideal (𝓞 K) := Ideal.span {((7 : ℕ) : 𝓞 K), hθ 10}

theorem g_R0 : ((7 : ℕ) : ℤ) ∣ gI 10 := by norm_num [gI]

theorem g_R0' : ¬ ((7 : ℕ) : ℤ) ^ 2 ∣ gI 10 := by norm_num [gI]

theorem gd_R0 : ¬ ((7 : ℕ) : ℤ) ∣ gI' 10 := by norm_num [gI']

theorem Rk_cong : ((7 : ℕ) : ℤ) ∣ Rk - 10 := by norm_num [Rk]

theorem g_Rk : ((7 : ℕ) : ℤ) ^ 23 ∣ gI Rk := by norm_num [gI, Rk]

theorem cert : (el 0 0 1) ^ 2 + ((3 : ℤ) : 𝓞 K) * (el 0 0 1) + ((1 : ℤ) : 𝓞 K) =
    ((7 : ℕ) : 𝓞 K) * (el 163660608552375132005552446794981941198181648207992944349536852730599 (-2848603224884860127358540647540190071252947455250795182) 79605211541132496235376376551970263616437) + hθ 10 * (el 4 0 0) := by
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast
  linear_combination ((-172358797240507/332015825801961875718144000000 : K) + (1/332015825801961875718144000000 : K) * θ) * θ_rel

theorem irr : ∀ n : ZMod 7, n ^ 2 + ((3 : ℤ) : ZMod 7) * n + ((1 : ℤ) : ZMod 7) ≠ 0 := by
  decide

theorem dec : TwoPrimes 7 Q1 Q2 1 2 1 1 := twoPrimes_A g_R0 g_R0' cert irr

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem absNorm_Q1 : Ideal.absNorm Q1 = 7 := by
  have h := dec.norm1
  rwa [pow_one] at h

theorem absNorm_Q2 : Ideal.absNorm Q2 = 7 ^ 2 := dec.norm2

theorem Q1_ne_Q2 : Q1 ≠ Q2 := dec.ne

theorem span_p : Ideal.span {((7 : ℕ) : 𝓞 K)} = Q1 * Q2 := by
  have h := dec.span_eq
  rwa [pow_one, pow_one] at h

theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((7 : ℕ) : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 :=
  dec.eq_of_mem hP h

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 23) (h1 : (7 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (7 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 7) (R0 := 10) absNorm_Q1 gd_R0 g_R0' Rk_cong g_Rk A B hj h1 h2

theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (7 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (7 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      2 * multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n := by
  have h := dec.sum_linear A B h1 h2
  rwa [one_mul] at h

theorem mult_Q2 (A B : ℤ) {j n : ℕ} (hj : j < 23) (h1 : (7 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (7 : ℤ) ^ (j + 1) ∣ A + B * Rk) (h3 : (7 : ℤ) ^ n ∣ Nlin A B)
    (h4 : ¬ (7 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    2 * multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
  have a := mult_Q1 A B hj h1 h2
  have b := mult_sum A B h3 h4
  omega

theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (7 : ℤ) ^ v ∣ n) (h2 : ¬ (7 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast1 h1 h2
  rwa [one_mul] at h

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (7 : ℤ) ^ v ∣ n) (h2 : ¬ (7 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast2 h1 h2
  rwa [one_mul] at h

end

end Elkies28.BadKD.P7
end

-- Elkies28.BadKD.P11
section
open NumberField

namespace Elkies28.BadKD.P11

noncomputable section

theorem fact : Fact (Nat.Prime 11) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 11) := fact

def Rk : ℤ := 4655775633160384797

def Q1 : Ideal (𝓞 K) := Ideal.span {((11 : ℕ) : 𝓞 K), θ' - ((20 : ℤ) : 𝓞 K)}

def Q2 : Ideal (𝓞 K) := Ideal.span {((11 : ℕ) : 𝓞 K), hθ 20}

theorem g_R0 : ((11 : ℕ) : ℤ) ∣ gI 20 := by norm_num [gI]

theorem g_R0' : ¬ ((11 : ℕ) : ℤ) ^ 2 ∣ gI 20 := by norm_num [gI]

theorem gd_R0 : ¬ ((11 : ℕ) : ℤ) ∣ gI' 20 := by norm_num [gI']

theorem Rk_cong : ((11 : ℕ) : ℤ) ∣ Rk - 20 := by norm_num [Rk]

theorem g_Rk : ((11 : ℕ) : ℤ) ^ 19 ∣ gI Rk := by norm_num [gI, Rk]

theorem cert : (el 0 0 1) ^ 2 + ((7 : ℤ) : 𝓞 K) * (el 0 0 1) + ((5 : ℤ) : 𝓞 K) =
    ((11 : ℕ) : 𝓞 K) * (el 334367144679084288070404091578398164580367230031667521297497022991660661715964388351 (-1812747506744910990137253139343757318070872258564734062) 50657861889811588513421328717143288081733) + hθ 20 * (el 7 5 0) := by
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast
  linear_combination ((-553359709669936631889037240507/332015825801961875718144000000 : K) + (1/332015825801961875718144000000 : K) * θ) * θ_rel

theorem irr : ∀ n : ZMod 11, n ^ 2 + ((7 : ℤ) : ZMod 11) * n + ((5 : ℤ) : ZMod 11) ≠ 0 := by
  decide

theorem dec : TwoPrimes 11 Q1 Q2 1 2 1 1 := twoPrimes_A g_R0 g_R0' cert irr

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem absNorm_Q1 : Ideal.absNorm Q1 = 11 := by
  have h := dec.norm1
  rwa [pow_one] at h

theorem absNorm_Q2 : Ideal.absNorm Q2 = 11 ^ 2 := dec.norm2

theorem Q1_ne_Q2 : Q1 ≠ Q2 := dec.ne

theorem span_p : Ideal.span {((11 : ℕ) : 𝓞 K)} = Q1 * Q2 := by
  have h := dec.span_eq
  rwa [pow_one, pow_one] at h

theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((11 : ℕ) : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 :=
  dec.eq_of_mem hP h

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 19) (h1 : (11 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (11 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 11) (R0 := 20) absNorm_Q1 gd_R0 g_R0' Rk_cong g_Rk A B hj h1 h2

theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (11 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (11 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      2 * multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n := by
  have h := dec.sum_linear A B h1 h2
  rwa [one_mul] at h

theorem mult_Q2 (A B : ℤ) {j n : ℕ} (hj : j < 19) (h1 : (11 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (11 : ℤ) ^ (j + 1) ∣ A + B * Rk) (h3 : (11 : ℤ) ^ n ∣ Nlin A B)
    (h4 : ¬ (11 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    2 * multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
  have a := mult_Q1 A B hj h1 h2
  have b := mult_sum A B h3 h4
  omega

theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (11 : ℤ) ^ v ∣ n) (h2 : ¬ (11 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast1 h1 h2
  rwa [one_mul] at h

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (11 : ℤ) ^ v ∣ n) (h2 : ¬ (11 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast2 h1 h2
  rwa [one_mul] at h

end

end Elkies28.BadKD.P11
end

-- Elkies28.BadKD.P13
section
open NumberField

namespace Elkies28.BadKD.P13

noncomputable section

theorem fact : Fact (Nat.Prime 13) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 13) := fact

def Rk : ℤ := 83837371153057441511

def Q1 : Ideal (𝓞 K) := Ideal.span {((13 : ℕ) : 𝓞 K), θ' - ((7 : ℤ) : 𝓞 K)}

def Q2 : Ideal (𝓞 K) := Ideal.span {((13 : ℕ) : 𝓞 K), hθ 7}

theorem g_R0 : ((13 : ℕ) : ℤ) ∣ gI 7 := by norm_num [gI]

theorem g_R0' : ¬ ((13 : ℕ) : ℤ) ^ 2 ∣ gI 7 := by norm_num [gI]

theorem gd_R0 : ¬ ((13 : ℕ) : ℤ) ∣ gI' 7 := by norm_num [gI']

theorem Rk_cong : ((13 : ℕ) : ℤ) ∣ Rk - 7 := by norm_num [Rk]

theorem g_Rk : ((13 : ℕ) : ℤ) ^ 18 ∣ gI Rk := by norm_num [gI, Rk]

theorem cert : (el 0 0 1) ^ 2 + ((3 : ℤ) : 𝓞 K) * (el 0 0 1) + ((1 : ℤ) : 𝓞 K) =
    ((13 : ℕ) : 𝓞 K) * (el 88124943066614135049351439285704040440351746468301603291211789147879 (-1533863274938001607039214194829333115290008854643372668) 42864344675994421049818049001246779564543) + hθ 7 * (el 2 0 0) := by
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast
  linear_combination ((-172358797240507/332015825801961875718144000000 : K) + (1/332015825801961875718144000000 : K) * θ) * θ_rel

theorem irr : ∀ n : ZMod 13, n ^ 2 + ((3 : ℤ) : ZMod 13) * n + ((1 : ℤ) : ZMod 13) ≠ 0 := by
  decide

theorem dec : TwoPrimes 13 Q1 Q2 1 2 1 1 := twoPrimes_A g_R0 g_R0' cert irr

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem absNorm_Q1 : Ideal.absNorm Q1 = 13 := by
  have h := dec.norm1
  rwa [pow_one] at h

theorem absNorm_Q2 : Ideal.absNorm Q2 = 13 ^ 2 := dec.norm2

theorem Q1_ne_Q2 : Q1 ≠ Q2 := dec.ne

theorem span_p : Ideal.span {((13 : ℕ) : 𝓞 K)} = Q1 * Q2 := by
  have h := dec.span_eq
  rwa [pow_one, pow_one] at h

theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((13 : ℕ) : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 :=
  dec.eq_of_mem hP h

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 18) (h1 : (13 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (13 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 13) (R0 := 7) absNorm_Q1 gd_R0 g_R0' Rk_cong g_Rk A B hj h1 h2

theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (13 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (13 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      2 * multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n := by
  have h := dec.sum_linear A B h1 h2
  rwa [one_mul] at h

theorem mult_Q2 (A B : ℤ) {j n : ℕ} (hj : j < 18) (h1 : (13 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (13 : ℤ) ^ (j + 1) ∣ A + B * Rk) (h3 : (13 : ℤ) ^ n ∣ Nlin A B)
    (h4 : ¬ (13 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    2 * multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
  have a := mult_Q1 A B hj h1 h2
  have b := mult_sum A B h3 h4
  omega

theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (13 : ℤ) ^ v ∣ n) (h2 : ¬ (13 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast1 h1 h2
  rwa [one_mul] at h

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (13 : ℤ) ^ v ∣ n) (h2 : ¬ (13 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast2 h1 h2
  rwa [one_mul] at h

end

end Elkies28.BadKD.P13
end

-- Elkies28.BadKD.P17
section
open NumberField

namespace Elkies28.BadKD.P17

noncomputable section

theorem fact : Fact (Nat.Prime 17) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 17) := fact

def Rk : ℤ := 24937201059539394084

def Q1 : Ideal (𝓞 K) := Ideal.span {((17 : ℕ) : 𝓞 K), θ' - ((6 : ℤ) : 𝓞 K)}

def Q2 : Ideal (𝓞 K) := Ideal.span {((17 : ℕ) : 𝓞 K), el (-503486129322) 894595833396 1993799808000}

theorem g_R0 : ((17 : ℕ) : ℤ) ∣ gI 6 := by norm_num [gI]

theorem g_R0' : ¬ ((17 : ℕ) : ℤ) ^ 2 ∣ gI 6 := by norm_num [gI]

theorem gd_R0 : ¬ ((17 : ℕ) : ℤ) ∣ gI' 6 := by norm_num [gI']

theorem Rk_cong : ((17 : ℕ) : ℤ) ∣ Rk - 6 := by norm_num [Rk]

theorem g_Rk : ((17 : ℕ) : ℤ) ^ 16 ∣ gI Rk := by norm_num [gI, Rk]

theorem pi_mul : ((289 : ℤ) : 𝓞 K) * (el (-503486129322) 894595833396 1993799808000) = (θ' - ((142 : ℤ) : 𝓞 K)) * (θ' - ((2965 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast
  ring

theorem ident : (θ' - ((6 : ℤ) : 𝓞 K)) * (el (-503486129322) 894595833396 1993799808000) ^ 2 = ((17 : ℕ) : 𝓞 K) * (el (-499047470446524324905661860729056996786585366666264102375745228319455718484164770941245776097997730064197438219086607653484494648987284) 217828406569543582393658032587495282355541763432242877458370006651606053360210938872833678842386652573308492 (-895575734275106323150545408265912483768621067527519624765600580707064537876954402979664896000)) := by
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast
  linear_combination ((321084198649208425360531331349416684014883684994873818166/83521 : K) + (-6217/83521 : K) * θ + (1/83521 : K) * θ ^ 2) * θ_rel

theorem norm_pi : ¬ ((17 : ℕ) : ℤ) ^ 2 ∣ Algebra.norm ℤ (el (-503486129322) 894595833396 1993799808000) :=
  not_sq_dvd_norm_of_mul 6 pi_mul (by norm_num) (by norm_num [gI])

theorem dec : TwoPrimes 17 Q1 Q2 1 1 1 2 := twoPrimes_R g_R0' gd_R0 norm_pi ident

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem absNorm_Q1 : Ideal.absNorm Q1 = 17 := by
  have h := dec.norm1
  rwa [pow_one] at h

theorem absNorm_Q2 : Ideal.absNorm Q2 = 17 := by
  have h := dec.norm2
  rwa [pow_one] at h

theorem Q1_ne_Q2 : Q1 ≠ Q2 := dec.ne

theorem span_p : Ideal.span {((17 : ℕ) : 𝓞 K)} = Q1 * Q2 ^ 2 := by
  have h := dec.span_eq
  rwa [pow_one] at h

theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((17 : ℕ) : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 :=
  dec.eq_of_mem hP h

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 16) (h1 : (17 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (17 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 17) (R0 := 6) absNorm_Q1 gd_R0 g_R0' Rk_cong g_Rk A B hj h1 h2

theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (17 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (17 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n := by
  have h := dec.sum_linear A B h1 h2
  rwa [one_mul, one_mul] at h

theorem mult_Q2 (A B : ℤ) {j n : ℕ} (hj : j < 16) (h1 : (17 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (17 : ℤ) ^ (j + 1) ∣ A + B * Rk) (h3 : (17 : ℤ) ^ n ∣ Nlin A B)
    (h4 : ¬ (17 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
  have a := mult_Q1 A B hj h1 h2
  have b := mult_sum A B h3 h4
  omega

theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (17 : ℤ) ^ v ∣ n) (h2 : ¬ (17 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast1 h1 h2
  rwa [one_mul] at h

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (17 : ℤ) ^ v ∣ n) (h2 : ¬ (17 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = 2 * v := dec.multiplicity_intCast2 h1 h2

end

end Elkies28.BadKD.P17
end

-- Elkies28.BadKD.P19
section
open NumberField

namespace Elkies28.BadKD.P19

noncomputable section

theorem fact : Fact (Nat.Prime 19) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 19) := fact

def Rk : ℤ := 157150132915535378396

def Q1 : Ideal (𝓞 K) := Ideal.span {((19 : ℕ) : 𝓞 K), θ' - ((4 : ℤ) : 𝓞 K)}

def Q2 : Ideal (𝓞 K) := Ideal.span {((19 : ℕ) : 𝓞 K), el (-7658289041658) 13607273466330 30326744448000}

theorem g_R0 : ((19 : ℕ) : ℤ) ∣ gI 4 := by norm_num [gI]

theorem g_R0' : ¬ ((19 : ℕ) : ℤ) ^ 2 ∣ gI 4 := by norm_num [gI]

theorem gd_R0 : ¬ ((19 : ℕ) : ℤ) ∣ gI' 4 := by norm_num [gI']

theorem Rk_cong : ((19 : ℕ) : ℤ) ∣ Rk - 4 := by norm_num [Rk]

theorem g_Rk : ((19 : ℕ) : ℤ) ^ 16 ∣ gI Rk := by norm_num [gI, Rk]

theorem pi_mul : ((19 : ℤ) : 𝓞 K) * (el (-7658289041658) 13607273466330 30326744448000) = (θ' - ((4 : ℤ) : 𝓞 K)) * (θ' - ((161 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast
  ring

theorem ident : (θ' - ((4 : ℤ) : 𝓞 K)) * (el (-7658289041658) 13607273466330 30326744448000) ^ 2 = ((19 : ℕ) : 𝓞 K) * (el (-103306027736665795070356951828134812696662886566356411049575747514576606366526328307065548376337912463432281149154032456239603056557421188) 45091877513721015055651271935777813123546995666758345935342285858064991325716603332613246204023004790801720068 (-185389922049956209165995460383076737869759626913688486763817794576626215710709341372456355328000)) := by
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast
  linear_combination ((321084198649208425360531331349416684014883684994863332864/361 : K) + (-331/361 : K) * θ + (1/361 : K) * θ ^ 2) * θ_rel

theorem norm_pi : ¬ ((19 : ℕ) : ℤ) ^ 2 ∣ Algebra.norm ℤ (el (-7658289041658) 13607273466330 30326744448000) :=
  not_sq_dvd_norm_of_mul 3 pi_mul (by norm_num) (by norm_num [gI])

theorem dec : TwoPrimes 19 Q1 Q2 1 1 1 2 := twoPrimes_R g_R0' gd_R0 norm_pi ident

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem absNorm_Q1 : Ideal.absNorm Q1 = 19 := by
  have h := dec.norm1
  rwa [pow_one] at h

theorem absNorm_Q2 : Ideal.absNorm Q2 = 19 := by
  have h := dec.norm2
  rwa [pow_one] at h

theorem Q1_ne_Q2 : Q1 ≠ Q2 := dec.ne

theorem span_p : Ideal.span {((19 : ℕ) : 𝓞 K)} = Q1 * Q2 ^ 2 := by
  have h := dec.span_eq
  rwa [pow_one] at h

theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((19 : ℕ) : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 :=
  dec.eq_of_mem hP h

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 16) (h1 : (19 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (19 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 19) (R0 := 4) absNorm_Q1 gd_R0 g_R0' Rk_cong g_Rk A B hj h1 h2

theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (19 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (19 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n := by
  have h := dec.sum_linear A B h1 h2
  rwa [one_mul, one_mul] at h

theorem mult_Q2 (A B : ℤ) {j n : ℕ} (hj : j < 16) (h1 : (19 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (19 : ℤ) ^ (j + 1) ∣ A + B * Rk) (h3 : (19 : ℤ) ^ n ∣ Nlin A B)
    (h4 : ¬ (19 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
  have a := mult_Q1 A B hj h1 h2
  have b := mult_sum A B h3 h4
  omega

theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (19 : ℤ) ^ v ∣ n) (h2 : ¬ (19 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast1 h1 h2
  rwa [one_mul] at h

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (19 : ℤ) ^ v ∣ n) (h2 : ¬ (19 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = 2 * v := dec.multiplicity_intCast2 h1 h2

end

end Elkies28.BadKD.P19
end

-- Elkies28.BadKD.P48463
section
open NumberField

namespace Elkies28.BadKD.P48463

noncomputable section

theorem fact : Fact (Nat.Prime 48463) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 48463) := fact

def Rk : ℤ := 4794069230073979969371

def Q1 : Ideal (𝓞 K) := Ideal.span {((48463 : ℕ) : 𝓞 K), θ' - ((35737 : ℤ) : 𝓞 K)}

def Q2 : Ideal (𝓞 K) := Ideal.span {((48463 : ℕ) : 𝓞 K), θ' - ((30596 : ℤ) : 𝓞 K)}

theorem g_R0 : ((48463 : ℕ) : ℤ) ∣ gI 35737 := by norm_num [gI]

theorem g_R0' : ¬ ((48463 : ℕ) : ℤ) ^ 2 ∣ gI 35737 := by norm_num [gI]

theorem gd_R0 : ¬ ((48463 : ℕ) : ℤ) ∣ gI' 35737 := by norm_num [gI']

theorem Rk_cong : ((48463 : ℕ) : ℤ) ∣ Rk - 35737 := by norm_num [Rk]

theorem g_Rk : ((48463 : ℕ) : ℤ) ^ 5 ∣ gI Rk := by norm_num [gI, Rk]

theorem ident : (θ' - ((35737 : ℤ) : 𝓞 K)) * (θ' - ((30596 : ℤ) : 𝓞 K)) ^ 2 = ((48463 : ℕ) : 𝓞 K) * (el (-45536247340898326845018077375810864068290696276249844453946471471714442234805878) 19876041432590332337692548832062605534523079087591734 (-1152416289024000)) := by
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast
  linear_combination ((1 : K)) * θ_rel

theorem norm_pi : ¬ ((48463 : ℕ) : ℤ) ^ 2 ∣ Algebra.norm ℤ (θ' - ((30596 : ℤ) : 𝓞 K)) := by
  rw [norm_sub, dvd_neg]
  norm_num [gI]

theorem dec : TwoPrimes 48463 Q1 Q2 1 1 1 2 := twoPrimes_R g_R0' gd_R0 norm_pi ident

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem absNorm_Q1 : Ideal.absNorm Q1 = 48463 := by
  have h := dec.norm1
  rwa [pow_one] at h

theorem absNorm_Q2 : Ideal.absNorm Q2 = 48463 := by
  have h := dec.norm2
  rwa [pow_one] at h

theorem Q1_ne_Q2 : Q1 ≠ Q2 := dec.ne

theorem span_p : Ideal.span {((48463 : ℕ) : 𝓞 K)} = Q1 * Q2 ^ 2 := by
  have h := dec.span_eq
  rwa [pow_one] at h

theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((48463 : ℕ) : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 :=
  dec.eq_of_mem hP h

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 5) (h1 : (48463 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (48463 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 48463) (R0 := 35737) absNorm_Q1 gd_R0 g_R0' Rk_cong g_Rk A B hj h1 h2

theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (48463 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (48463 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n := by
  have h := dec.sum_linear A B h1 h2
  rwa [one_mul, one_mul] at h

theorem mult_Q2 (A B : ℤ) {j n : ℕ} (hj : j < 5) (h1 : (48463 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (48463 : ℤ) ^ (j + 1) ∣ A + B * Rk) (h3 : (48463 : ℤ) ^ n ∣ Nlin A B)
    (h4 : ¬ (48463 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
  have a := mult_Q1 A B hj h1 h2
  have b := mult_sum A B h3 h4
  omega

theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (48463 : ℤ) ^ v ∣ n) (h2 : ¬ (48463 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast1 h1 h2
  rwa [one_mul] at h

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (48463 : ℤ) ^ v ∣ n) (h2 : ¬ (48463 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = 2 * v := dec.multiplicity_intCast2 h1 h2

end

end Elkies28.BadKD.P48463
end

-- Elkies28.BadKD.LocalClass
section
open NumberField

namespace Elkies28.BadKD

local instance : Fact (Nat.Prime 2) := P2.fact
local instance : Fact (Nat.Prime 3) := P3.fact
local instance : Fact (Nat.Prime 5) := P5.fact
local instance : Fact (Nat.Prime 7) := P7.fact
local instance : Fact (Nat.Prime 11) := P11.fact
local instance : Fact (Nat.Prime 13) := P13.fact
local instance : Fact (Nat.Prime 17) := P17.fact
local instance : Fact (Nat.Prime 19) := P19.fact
local instance : Fact (Nat.Prime 48463) := P48463.fact

theorem el_one : el 1 0 0 = 1 := by simp [el]

theorem Nlin_int (A : ℤ) : Nlin A 0 = A ^ 3 := by simp [Nlin]

theorem Nlin_neg_one (R : ℤ) : Nlin (-R) 1 = -gI R := by
  simp only [Nlin, gI]
  ring

theorem precision : 2 ^ 64 < 2 ^ 65 ∧ 2 ^ 64 < 3 ^ 41 ∧ 2 ^ 64 < 5 ^ 28 ∧ 2 ^ 64 < 7 ^ 23 ∧
    2 ^ 64 < 11 ^ 19 ∧ 2 ^ 64 < 13 ^ 18 ∧ 2 ^ 64 < 17 ^ 16 ∧ 2 ^ 64 < 19 ^ 16 ∧
    2 ^ 64 < 48463 ^ 5 := by
  norm_num

theorem P2.localClass_linear (A B : ℤ) {j n : ℕ} (hj : j < 65)
    (h1 : (2 : ℤ) ^ j ∣ A + B * P2.Rk) (h2 : ¬ (2 : ℤ) ^ (j + 1) ∣ A + B * P2.Rk)
    (h3 : (2 : ℤ) ^ n ∣ Nlin A B) (h4 : ¬ (2 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    localClass 2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P2.Q1 ^ j * idealClass P2.Q2 ^ (n - j) := by
  have h0 : Nlin A B ≠ 0 := fun h => h4 (by rw [h]; exact dvd_zero _)
  have a := P2.mult_Q1 A B hj h1 h2
  have b := P2.mult_Q2 A B hj h1 h2 h3 h4
  have b' : multiplicity P2.Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
    omega
  rw [P2.dec.localClass_eq (span_linear_ne_bot h0), a, b']

theorem P2.localClass_int {m : ℤ} {v : ℕ} (h1 : (2 : ℤ) ^ v ∣ m)
    (h2 : ¬ (2 : ℤ) ^ (v + 1) ∣ m) :
    localClass 2 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P2.Q1 ^ v * idealClass P2.Q2 ^ (2 * v) := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P2.dec.localClass_eq (span_singleton_ne_bot h0), P2.mult_int_Q1 h1 h2,
    P2.mult_int_Q2 h1 h2]

theorem P3.localClass_linear (A B : ℤ) {j1 j2 j3 : ℕ} (hj1 : j1 < 41) (hj2 : j2 < 41)
    (hj3 : j3 < 41) (hN : Nlin A B ≠ 0)
    (a1 : (3 : ℤ) ^ j1 ∣ A + B * P3.Rk1) (a2 : ¬ (3 : ℤ) ^ (j1 + 1) ∣ A + B * P3.Rk1)
    (b1 : (3 : ℤ) ^ j2 ∣ A + B * P3.Rk2) (b2 : ¬ (3 : ℤ) ^ (j2 + 1) ∣ A + B * P3.Rk2)
    (c1 : (3 : ℤ) ^ j3 ∣ A + B * P3.Rk3) (c2 : ¬ (3 : ℤ) ^ (j3 + 1) ∣ A + B * P3.Rk3) :
    localClass 3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P3.Q1 ^ j1 * (idealClass P3.Q2 ^ j2 * idealClass P3.Q3 ^ j3) := by
  rw [P3.dec.localClass_eq (span_linear_ne_bot hN), P3.mult_Q1 A B hj1 a1 a2,
    P3.mult_Q2 A B hj2 b1 b2, P3.mult_Q3 A B hj3 c1 c2]

theorem P3.localClass_int {m : ℤ} {v : ℕ} (h1 : (3 : ℤ) ^ v ∣ m)
    (h2 : ¬ (3 : ℤ) ^ (v + 1) ∣ m) :
    localClass 3 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P3.Q1 ^ v * (idealClass P3.Q2 ^ v * idealClass P3.Q3 ^ v) := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P3.dec.localClass_eq (span_singleton_ne_bot h0), P3.mult_int_Q1 h1 h2,
    P3.mult_int_Q2 h1 h2, P3.mult_int_Q3 h1 h2]

theorem P5.localClass_linear (A B : ℤ) {j1 j2 j3 : ℕ} (hj1 : j1 < 28) (hj2 : j2 < 28)
    (hj3 : j3 < 28) (hN : Nlin A B ≠ 0)
    (a1 : (5 : ℤ) ^ j1 ∣ A + B * P5.Rk1) (a2 : ¬ (5 : ℤ) ^ (j1 + 1) ∣ A + B * P5.Rk1)
    (b1 : (5 : ℤ) ^ j2 ∣ A + B * P5.Rk2) (b2 : ¬ (5 : ℤ) ^ (j2 + 1) ∣ A + B * P5.Rk2)
    (c1 : (5 : ℤ) ^ j3 ∣ A + B * P5.Rk3) (c2 : ¬ (5 : ℤ) ^ (j3 + 1) ∣ A + B * P5.Rk3) :
    localClass 5 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P5.Q1 ^ j1 * (idealClass P5.Q2 ^ j2 * idealClass P5.Q3 ^ j3) := by
  rw [P5.dec.localClass_eq (span_linear_ne_bot hN), P5.mult_Q1 A B hj1 a1 a2,
    P5.mult_Q2 A B hj2 b1 b2, P5.mult_Q3 A B hj3 c1 c2]

theorem P5.localClass_int {m : ℤ} {v : ℕ} (h1 : (5 : ℤ) ^ v ∣ m)
    (h2 : ¬ (5 : ℤ) ^ (v + 1) ∣ m) :
    localClass 5 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P5.Q1 ^ v * (idealClass P5.Q2 ^ v * idealClass P5.Q3 ^ v) := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P5.dec.localClass_eq (span_singleton_ne_bot h0), P5.mult_int_Q1 h1 h2,
    P5.mult_int_Q2 h1 h2, P5.mult_int_Q3 h1 h2]

theorem P7.localClass_linear (A B : ℤ) {j n : ℕ} (hj : j < 23)
    (h1 : (7 : ℤ) ^ j ∣ A + B * P7.Rk) (h2 : ¬ (7 : ℤ) ^ (j + 1) ∣ A + B * P7.Rk)
    (h3 : (7 : ℤ) ^ n ∣ Nlin A B) (h4 : ¬ (7 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    localClass 7 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P7.Q1 ^ j * idealClass P7.Q2 ^ ((n - j) / 2) := by
  have h0 : Nlin A B ≠ 0 := fun h => h4 (by rw [h]; exact dvd_zero _)
  have a := P7.mult_Q1 A B hj h1 h2
  have b := P7.mult_Q2 A B hj h1 h2 h3 h4
  have b' : multiplicity P7.Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = (n - j) / 2 := by
    omega
  rw [P7.dec.localClass_eq (span_linear_ne_bot h0), a, b']

theorem P7.localClass_int {m : ℤ} {v : ℕ} (h1 : (7 : ℤ) ^ v ∣ m)
    (h2 : ¬ (7 : ℤ) ^ (v + 1) ∣ m) :
    localClass 7 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P7.Q1 ^ v * idealClass P7.Q2 ^ v := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P7.dec.localClass_eq (span_singleton_ne_bot h0), P7.mult_int_Q1 h1 h2,
    P7.mult_int_Q2 h1 h2]

theorem P11.localClass_linear (A B : ℤ) {j n : ℕ} (hj : j < 19)
    (h1 : (11 : ℤ) ^ j ∣ A + B * P11.Rk) (h2 : ¬ (11 : ℤ) ^ (j + 1) ∣ A + B * P11.Rk)
    (h3 : (11 : ℤ) ^ n ∣ Nlin A B) (h4 : ¬ (11 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    localClass 11 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P11.Q1 ^ j * idealClass P11.Q2 ^ ((n - j) / 2) := by
  have h0 : Nlin A B ≠ 0 := fun h => h4 (by rw [h]; exact dvd_zero _)
  have a := P11.mult_Q1 A B hj h1 h2
  have b := P11.mult_Q2 A B hj h1 h2 h3 h4
  have b' : multiplicity P11.Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = (n - j) / 2 := by
    omega
  rw [P11.dec.localClass_eq (span_linear_ne_bot h0), a, b']

theorem P11.localClass_int {m : ℤ} {v : ℕ} (h1 : (11 : ℤ) ^ v ∣ m)
    (h2 : ¬ (11 : ℤ) ^ (v + 1) ∣ m) :
    localClass 11 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P11.Q1 ^ v * idealClass P11.Q2 ^ v := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P11.dec.localClass_eq (span_singleton_ne_bot h0), P11.mult_int_Q1 h1 h2,
    P11.mult_int_Q2 h1 h2]

theorem P13.localClass_linear (A B : ℤ) {j n : ℕ} (hj : j < 18)
    (h1 : (13 : ℤ) ^ j ∣ A + B * P13.Rk) (h2 : ¬ (13 : ℤ) ^ (j + 1) ∣ A + B * P13.Rk)
    (h3 : (13 : ℤ) ^ n ∣ Nlin A B) (h4 : ¬ (13 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    localClass 13 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P13.Q1 ^ j * idealClass P13.Q2 ^ ((n - j) / 2) := by
  have h0 : Nlin A B ≠ 0 := fun h => h4 (by rw [h]; exact dvd_zero _)
  have a := P13.mult_Q1 A B hj h1 h2
  have b := P13.mult_Q2 A B hj h1 h2 h3 h4
  have b' : multiplicity P13.Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = (n - j) / 2 := by
    omega
  rw [P13.dec.localClass_eq (span_linear_ne_bot h0), a, b']

theorem P13.localClass_int {m : ℤ} {v : ℕ} (h1 : (13 : ℤ) ^ v ∣ m)
    (h2 : ¬ (13 : ℤ) ^ (v + 1) ∣ m) :
    localClass 13 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P13.Q1 ^ v * idealClass P13.Q2 ^ v := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P13.dec.localClass_eq (span_singleton_ne_bot h0), P13.mult_int_Q1 h1 h2,
    P13.mult_int_Q2 h1 h2]

theorem P17.localClass_linear (A B : ℤ) {j n : ℕ} (hj : j < 16)
    (h1 : (17 : ℤ) ^ j ∣ A + B * P17.Rk) (h2 : ¬ (17 : ℤ) ^ (j + 1) ∣ A + B * P17.Rk)
    (h3 : (17 : ℤ) ^ n ∣ Nlin A B) (h4 : ¬ (17 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    localClass 17 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P17.Q1 ^ j * idealClass P17.Q2 ^ (n - j) := by
  have h0 : Nlin A B ≠ 0 := fun h => h4 (by rw [h]; exact dvd_zero _)
  have a := P17.mult_Q1 A B hj h1 h2
  have b := P17.mult_Q2 A B hj h1 h2 h3 h4
  have b' : multiplicity P17.Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
    omega
  rw [P17.dec.localClass_eq (span_linear_ne_bot h0), a, b']

theorem P17.localClass_int {m : ℤ} {v : ℕ} (h1 : (17 : ℤ) ^ v ∣ m)
    (h2 : ¬ (17 : ℤ) ^ (v + 1) ∣ m) :
    localClass 17 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P17.Q1 ^ v * idealClass P17.Q2 ^ (2 * v) := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P17.dec.localClass_eq (span_singleton_ne_bot h0), P17.mult_int_Q1 h1 h2,
    P17.mult_int_Q2 h1 h2]

theorem P19.localClass_linear (A B : ℤ) {j n : ℕ} (hj : j < 16)
    (h1 : (19 : ℤ) ^ j ∣ A + B * P19.Rk) (h2 : ¬ (19 : ℤ) ^ (j + 1) ∣ A + B * P19.Rk)
    (h3 : (19 : ℤ) ^ n ∣ Nlin A B) (h4 : ¬ (19 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    localClass 19 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P19.Q1 ^ j * idealClass P19.Q2 ^ (n - j) := by
  have h0 : Nlin A B ≠ 0 := fun h => h4 (by rw [h]; exact dvd_zero _)
  have a := P19.mult_Q1 A B hj h1 h2
  have b := P19.mult_Q2 A B hj h1 h2 h3 h4
  have b' : multiplicity P19.Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
    omega
  rw [P19.dec.localClass_eq (span_linear_ne_bot h0), a, b']

theorem P19.localClass_int {m : ℤ} {v : ℕ} (h1 : (19 : ℤ) ^ v ∣ m)
    (h2 : ¬ (19 : ℤ) ^ (v + 1) ∣ m) :
    localClass 19 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P19.Q1 ^ v * idealClass P19.Q2 ^ (2 * v) := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P19.dec.localClass_eq (span_singleton_ne_bot h0), P19.mult_int_Q1 h1 h2,
    P19.mult_int_Q2 h1 h2]

theorem P48463.localClass_linear (A B : ℤ) {j n : ℕ} (hj : j < 5)
    (h1 : (48463 : ℤ) ^ j ∣ A + B * P48463.Rk) (h2 : ¬ (48463 : ℤ) ^ (j + 1) ∣ A + B * P48463.Rk)
    (h3 : (48463 : ℤ) ^ n ∣ Nlin A B) (h4 : ¬ (48463 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    localClass 48463 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P48463.Q1 ^ j * idealClass P48463.Q2 ^ (n - j) := by
  have h0 : Nlin A B ≠ 0 := fun h => h4 (by rw [h]; exact dvd_zero _)
  have a := P48463.mult_Q1 A B hj h1 h2
  have b := P48463.mult_Q2 A B hj h1 h2 h3 h4
  have b' : multiplicity P48463.Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
    omega
  rw [P48463.dec.localClass_eq (span_linear_ne_bot h0), a, b']

theorem P48463.localClass_int {m : ℤ} {v : ℕ} (h1 : (48463 : ℤ) ^ v ∣ m)
    (h2 : ¬ (48463 : ℤ) ^ (v + 1) ∣ m) :
    localClass 48463 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P48463.Q1 ^ v * idealClass P48463.Q2 ^ (2 * v) := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P48463.dec.localClass_eq (span_singleton_ne_bot h0), P48463.mult_int_Q1 h1 h2,
    P48463.mult_int_Q2 h1 h2]

end Elkies28.BadKD
end

-- Elkies28.BadKD
section
namespace Elkies28.BadKD

theorem bad_primes_decomposition :
    TwoPrimes 2 P2.Q1 P2.Q2 1 1 1 2 ∧ ThreePrimes 3 P3.Q1 P3.Q2 P3.Q3 ∧
    ThreePrimes 5 P5.Q1 P5.Q2 P5.Q3 ∧ TwoPrimes 7 P7.Q1 P7.Q2 1 2 1 1 ∧
    TwoPrimes 11 P11.Q1 P11.Q2 1 2 1 1 ∧ TwoPrimes 13 P13.Q1 P13.Q2 1 2 1 1 ∧
    TwoPrimes 17 P17.Q1 P17.Q2 1 1 1 2 ∧ TwoPrimes 19 P19.Q1 P19.Q2 1 1 1 2 ∧
    TwoPrimes 48463 P48463.Q1 P48463.Q2 1 1 1 2 :=
  ⟨P2.dec, P3.dec, P5.dec, P7.dec, P11.dec, P13.dec, P17.dec, P19.dec, P48463.dec⟩

end Elkies28.BadKD
end
