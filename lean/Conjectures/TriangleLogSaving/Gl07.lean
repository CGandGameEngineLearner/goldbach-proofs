import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Conjectures.TriangleLogSaving.Gl08

namespace GL07Proof
open Finset
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337

private noncomputable def boost (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹)⁻¹

private lemma boost_one_le (p : ℕ) (hp : p.Prime) : 1 ≤ boost p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  unfold boost
  rw [one_le_inv₀ (by linarith : 0 < 1 - (p : ℝ)⁻¹)]
  linarith [inv_pos.mpr (by linarith : (0 : ℝ) < p)]

private lemma boost_pos (p : ℕ) (hp : p.Prime) : 0 < boost p :=
  zero_lt_one.trans_le (boost_one_le p hp)

private lemma one_le_prod_ge1 (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have h1 := hf a (mem_cons_self _ _)
    have h2 := ih fun x hx => hf x (mem_cons_of_mem hx)
    nlinarith

private lemma prod_subset_ge1 {s t : Finset ℕ} (hst : s ⊆ t) (f : ℕ → ℝ)
    (hf : ∀ x ∈ t, 1 ≤ f x) : (∏ x ∈ s, f x) ≤ ∏ x ∈ t, f x := by
  rw [← prod_sdiff hst]
  have h1 : 1 ≤ ∏ x ∈ t \ s, f x := one_le_prod_ge1 _ _ fun x hx => hf x (mem_sdiff.mp hx).1
  have h2 : 0 ≤ ∏ x ∈ s, f x := prod_nonneg fun x hx => zero_le_one.trans (hf x (hst hx))
  calc ∏ x ∈ s, f x = 1 * ∏ x ∈ s, f x := (one_mul _).symm
    _ ≤ (∏ x ∈ t \ s, f x) * ∏ x ∈ s, f x := mul_le_mul_of_nonneg_right h1 h2

private lemma cost_one_le (m : ℕ) : 1 ≤ SiftGL.cost m := by
  unfold SiftGL.cost
  exact one_le_prod_ge1 _ _ fun p hp => boost_one_le p (Nat.prime_of_mem_primeFactors hp)

private lemma cost_eq_div_totient {m : ℕ} (hm : 0 < m) :
    SiftGL.cost m = (m : ℝ) / (Nat.totient m : ℝ) := by
  have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hq : (Nat.totient m : ℚ) = (m : ℚ) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors m
  have hr : (Nat.totient m : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using congrArg (Rat.cast : ℚ → ℝ) hq
  unfold SiftGL.cost
  rw [prod_inv_distrib]
  have hprod_pos : 0 < ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
    refine prod_pos fun p hp => ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    linarith [inv_lt_one_of_one_lt₀ hp1]
  rw [eq_div_iff hphi_pos.ne', hr]
  rw [show (∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ *
      ((m : ℝ) * ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹)) =
      (m : ℝ) * ((∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ *
        ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹)) by ring,
    inv_mul_cancel₀ hprod_pos.ne', mul_one]

private lemma cost_120_le : SiftGL.cost (5 : ℕ).factorial ≤ 4 := by
  have hpf : ((5 : ℕ).factorial).primeFactors = {2, 3, 5} := by
    ext p
    simp only [Nat.mem_primeFactors, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hp, hdv, _⟩
      have hle : p ≤ 5 := by
        by_contra hgt; push Not at hgt
        have h120 : (5 : ℕ).factorial = 2 ^ 3 * 3 * 5 := by decide
        rw [h120] at hdv
        rcases hp.dvd_mul.mp hdv with h1 | h5
        · rcases hp.dvd_mul.mp h1 with h2 | h3
          · have := hp.dvd_of_dvd_pow h2
            have := Nat.le_of_dvd (by decide) this; omega
          · have := Nat.le_of_dvd (by decide) h3; omega
        · have := Nat.le_of_dvd (by decide) h5; omega
      have hp2 : 2 ≤ p := hp.two_le
      interval_cases p
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hp (by decide)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) <;> decide
  unfold SiftGL.cost
  rw [hpf]
  norm_num

private lemma factor_le_div (k p : ℕ) (hp : p.Prime) (hk : k < p) :
    boost p ^ k ≤ (1 - (k : ℝ) / p)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos : (0 : ℝ) < p := by linarith
  have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hrho : 0 < 1 - (k : ℝ) / p := sub_pos.mpr ((div_lt_one hpos).mpr (by exact_mod_cast hk))
  have hB : 1 - (k : ℝ) / p ≤ (1 - (p : ℝ)⁻¹) ^ k := by
    simpa only [div_eq_mul_inv, mul_neg, sub_eq_add_neg] using
      one_add_mul_le_pow (show (-2 : ℝ) ≤ -(p : ℝ)⁻¹ by linarith) k
  rw [boost, inv_pow]
  exact inv_anti₀ hrho hB

private lemma euler_lower (y d : ℕ) (hd : 0 < d) :
    Real.log ((y : ℝ) + 1) ≤
      SiftGL.cost (5 : ℕ).factorial * SiftGL.cost d * ∏ p ∈ SiftGL.good y d, boost p := by
  have hfull : Real.log ((y : ℝ) + 1) ≤ ∏ p ∈ y.primesLE, boost p := by
    simpa only [boost] using CentralSelberg.harmonic_product y
  have hsub : y.primesLE ⊆ SiftGL.good y d ∪ ((5 : ℕ).factorial).primeFactors ∪ d.primeFactors := by
    intro p hp
    have hpr := Nat.prime_of_mem_primesLE hp
    by_cases h5 : 5 < p
    · by_cases hpd : p ∣ d
      · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, hpd, hd.ne'⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp, h5, hpd⟩))
    · have hle : p ≤ 5 := by omega
      exact mem_union_left _ (mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨hpr, Nat.dvd_factorial hpr.pos hle, Nat.factorial_ne_zero 5⟩))
  have hprod_le : (∏ p ∈ y.primesLE, boost p) ≤
      (∏ p ∈ SiftGL.good y d, boost p) * (∏ p ∈ ((5 : ℕ).factorial).primeFactors, boost p) *
      (∏ p ∈ d.primeFactors, boost p) := by
    have hge1 : ∀ p ∈ SiftGL.good y d ∪ ((5 : ℕ).factorial).primeFactors ∪ d.primeFactors,
        1 ≤ boost p := by
      intro p hp
      rcases mem_union.mp hp with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · exact boost_one_le p (SiftGL.goodPrime h1)
        · exact boost_one_le p (Nat.prime_of_mem_primeFactors h2)
      · exact boost_one_le p (Nat.prime_of_mem_primeFactors h3)
    have h1 : (∏ p ∈ y.primesLE, boost p) ≤
        ∏ p ∈ SiftGL.good y d ∪ ((5 : ℕ).factorial).primeFactors ∪ d.primeFactors, boost p :=
      prod_subset_ge1 hsub boost hge1
    have h2 : ∀ (A B : Finset ℕ), (∀ p ∈ A ∪ B, 1 ≤ boost p) →
        (∏ p ∈ A ∪ B, boost p) ≤ (∏ p ∈ A, boost p) * (∏ p ∈ B, boost p) := by
      intro A B hAB
      have hinter : 1 ≤ ∏ p ∈ A ∩ B, boost p :=
        one_le_prod_ge1 _ _ fun p hp => hAB p (mem_union_left _ (mem_inter.mp hp).1)
      have hunion : 0 ≤ ∏ p ∈ A ∪ B, boost p :=
        prod_nonneg fun p hp => zero_le_one.trans (hAB p hp)
      calc ∏ p ∈ A ∪ B, boost p
          ≤ (∏ p ∈ A ∪ B, boost p) * (∏ p ∈ A ∩ B, boost p) := le_mul_of_one_le_right hunion hinter
        _ = (∏ p ∈ A, boost p) * (∏ p ∈ B, boost p) := prod_union_inter
    have h3 := h2 (SiftGL.good y d ∪ ((5 : ℕ).factorial).primeFactors) d.primeFactors hge1
    have h4 := h2 (SiftGL.good y d) ((5 : ℕ).factorial).primeFactors
      (fun p hp => hge1 p (mem_union_left _ hp))
    have hd_nn : 0 ≤ ∏ p ∈ d.primeFactors, boost p :=
      prod_nonneg fun p hp => (boost_pos p (Nat.prime_of_mem_primeFactors hp)).le
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right h4 hd_nn))
  calc Real.log ((y : ℝ) + 1)
      ≤ (∏ p ∈ SiftGL.good y d, boost p) * SiftGL.cost (5 : ℕ).factorial * SiftGL.cost d :=
        hfull.trans hprod_le
    _ = SiftGL.cost (5 : ℕ).factorial * SiftGL.cost d * ∏ p ∈ SiftGL.good y d, boost p := by ring

private noncomputable def polyD {R : Type} [CommRing R] (n : ℕ) (s : ℤ) (d r k : ℕ) (x : R) : R :=
  let u : R := (d : R) * x + (r : R)
  u * (k * (u - (n : R)) + (1 - (k : R))) * (k * (u + ((s - (n : ℤ) : ℤ) : R)) + (1 - (k : R)))

private noncomputable def valueD (n : ℕ) (s : ℤ) (d r k x : ℕ) : ℕ := (polyD n s d r k (x : ℤ)).natAbs

private lemma valueD_dvd (n : ℕ) (s : ℤ) (d r k j x : ℕ) :
    j ∣ valueD n s d r k x ↔ polyD n s d r k (x : ZMod j) = 0 := by
  unfold valueD
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [polyD]

private noncomputable def countD (n : ℕ) (s : ℤ) (d r k j : ℕ) : ℕ :=
  Nat.card {x : ZMod j // polyD n s d r k x = 0}

private lemma countD_one (n : ℕ) (s : ℤ) (d r k : ℕ) : countD n s d r k 1 = 1 := by
  let e : {x : ZMod 1 // polyD n s d r k x = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _
  unfold countD
  rw [Nat.card_congr e, Nat.card_zmod]

private lemma countD_mul (n : ℕ) (s : ℤ) (d r k a b : ℕ) (hab : a.Coprime b) :
    countD n s d r k (a * b) = countD n s d r k a * countD n s d r k b := by
  unfold countD
  rw [← Nat.card_prod]
  apply Nat.card_congr
  let e := ZMod.chineseRemainder hab
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change polyD n s d r k x = 0 ↔ polyD n s d r k (e x).1 = 0 ∧ polyD n s d r k (e x).2 = 0
  have hx := e.injective.eq_iff (a := polyD n s d r k x) (b := 0)
  simpa only [polyD, map_mul, map_add, map_sub, map_natCast, map_intCast, map_one, map_zero,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast, Prod.snd_natCast, Prod.fst_intCast,
    Prod.snd_intCast, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] using hx.symm

private noncomputable def densityD (n : ℕ) (s : ℤ) (d r k : ℕ) : ArithmeticFunction ℝ where
  toFun j := (countD n s d r k j : ℝ) / (j : ℝ)
  map_zero' := by simp

private lemma densityD_mult (n : ℕ) (s : ℤ) (d r k : ℕ) :
    (densityD n s d r k).IsMultiplicative := by
  constructor
  · change (countD n s d r k 1 : ℝ) / (1 : ℝ) = 1
    rw [countD_one]; norm_num
  · intro a b hab
    change (countD n s d r k (a * b) : ℝ) / ((a * b : ℕ) : ℝ) =
      ((countD n s d r k a : ℝ) / (a : ℝ)) * ((countD n s d r k b : ℝ) / (b : ℝ))
    rw [countD_mul n s d r k a b hab, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

private def rootSet (n : ℕ) (s : ℤ) (p : ℕ) : Finset (ZMod p) :=
  {(0 : ZMod p), (n : ZMod p), ((n : ℤ) - s : ZMod p)}

private noncomputable def localRho (n : ℕ) (s : ℤ) (t p : ℕ) : ℝ :=
  (if p ≤ t then ((rootSet n s p).card : ℝ) else 1) / (p : ℝ)

private lemma localRho_bounds {n : ℕ} {s : ℤ} {t p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    0 < localRho n s t p ∧ localRho n s t p < 1 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hc_pos : 0 < (rootSet n s p).card := card_pos.mpr ⟨0, by simp [rootSet]⟩
  have hc_le : (rootSet n s p).card ≤ 3 := by
    unfold rootSet
    have h1 := card_insert_le (0 : ZMod p) {(n : ZMod p), ((n : ℤ) - s : ZMod p)}
    have h2 := card_insert_le (n : ZMod p) {((n : ℤ) - s : ZMod p)}
    simp only [card_singleton] at h2; omega
  unfold localRho
  by_cases h : p ≤ t
  · rw [ite_eq_left h]
    exact ⟨div_pos (by exact_mod_cast hc_pos) hp_pos,
      (div_lt_one hp_pos).mpr (by exact_mod_cast (show (rootSet n s p).card < p by omega))⟩
  · rw [ite_eq_right h]
    exact ⟨div_pos zero_lt_one hp_pos,
      (div_lt_one hp_pos).mpr (by exact_mod_cast (show 1 < p by omega))⟩

private lemma densityD_prime {n : ℕ} {s : ℤ} {d r k t p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ d)
    (hk : (k : ZMod p) = if p ≤ t then 1 else 0) :
    densityD n s d r k p = localRho n s t p := by
  have : Fact p.Prime := ⟨hp⟩
  change (countD n s d r k p : ℝ) / (p : ℝ) = localRho n s t p
  have hd_ne : (d : ZMod p) ≠ 0 := fun h => hnd ((ZMod.natCast_eq_zero_iff d p).mp h)
  let aff : ZMod p ≃ ZMod p :=
    { toFun := fun x => (d : ZMod p) * x + (r : ZMod p)
      invFun := fun u => (d : ZMod p)⁻¹ * (u - (r : ZMod p))
      left_inv := fun x => by field_simp [hd_ne]; ring
      right_inv := fun u => by field_simp [hd_ne]; ring }
  have hroot : ∀ u : ZMod p,
      u * ((k : ZMod p) * (u - (n : ZMod p)) + (1 - (k : ZMod p))) *
          ((k : ZMod p) * (u + ((s - (n : ℤ) : ℤ) : ZMod p)) + (1 - (k : ZMod p))) = 0 ↔
      (if p ≤ t then u ∈ rootSet n s p else u = 0) := by
    intro u
    rw [hk]
    by_cases h : p ≤ t
    · rw [ite_eq_left h, ite_eq_left h]
      simp only [rootSet, mem_insert, mem_singleton, mul_eq_zero, one_mul, sub_self, add_zero]
      constructor
      · rintro ((h0 | h1) | h2)
        · exact Or.inl h0
        · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
        · refine Or.inr (Or.inr ?_)
          push_cast at h2 ⊢; linear_combination h2
      · rintro (rfl | rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (sub_self _))
        · refine Or.inr ?_; push_cast; ring
    · rw [ite_eq_right h, ite_eq_right h]; simp
  let e : {x : ZMod p // polyD n s d r k x = 0} ≃
      {u : ZMod p // if p ≤ t then u ∈ rootSet n s p else u = 0} :=
    Equiv.subtypeEquiv aff fun x => hroot (aff x)
  have hcnt : countD n s d r k p = if p ≤ t then (rootSet n s p).card else 1 := by
    unfold countD
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    by_cases h : p ≤ t
    · simp only [ite_eq_left h]
      congr 1; ext u; simp
    · simp only [ite_eq_right h]
      rw [show (univ.filter fun u : ZMod p => u = 0) = {0} by ext u; simp]; simp
  rw [hcnt]; unfold localRho; split_ifs <;> simp

private lemma local_discrepancyD (n : ℕ) (s : ℤ) (d r k m j : ℕ) [NeZero j] :
    |(((Ico 0 m).filter fun x => j ∣ valueD n s d r k x).card : ℝ) -
      densityD n s d r k j * ((Ico 0 m).card : ℝ)| ≤ (j : ℝ) := by
  let F := fun x : ZMod j => polyD n s d r k x = 0
  have e : ((Ico 0 m).filter fun x => j ∣ valueD n s d r k x) =
      ((Ico 0 m).filter fun x : ℕ => F (x : ZMod j)) :=
    filter_congr fun x _ => valueD_dvd n s d r k j x
  have c : countD n s d r k j = (univ.filter F).card := by
    rw [countD, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have B : (univ.filter F).card ≤ j := by
    simpa only [card_univ, ZMod.card] using card_filter_le univ F
  rw [e, show densityD n s d r k j = (countD n s d r k j : ℝ) / (j : ℝ) from rfl,
    c, Nat.card_Ico, Nat.sub_zero]
  refine le_trans ?_ (Nat.cast_le.mpr B)
  simpa only [zero_add, div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using
    zmod_predicate_Ico_discrepancy j F 0 m

private lemma sieve_slice {n : ℕ} {s : ℤ} {d r y t m : ℕ}
    (hy : 2 ≤ y) (T : Finset ℕ)
    (hT : ∀ x ∈ T, x < m ∧
      (∀ p ∈ y.primesLE, ¬ p ∣ d * x + r) ∧
      (∀ p ∈ t.primesLE, ¬ (p : ℤ) ∣ ((d * x + r : ℕ) : ℤ) - (n : ℤ)) ∧
      (∀ p ∈ t.primesLE, ¬ (p : ℤ) ∣ ((d * x + r : ℕ) : ℤ) + (s - (n : ℤ)))) :
    let M := ∏ p ∈ SiftGL.good y d, (1 + localRho n s t p / (1 - localRho n s t p))
    (T.card : ℝ) ≤ 2 * (m : ℝ) / M + (y : ℝ) ^ 80 := by
  intro M
  let P := ∏ p ∈ SiftGL.good y d, p
  have hP : Squarefree P := SiftGL.goodSquarefree y d
  obtain ⟨k, hk⟩ := SiftGL.chooseK y t d
  have loc : ∀ p ∈ SiftGL.good y d, densityD n s d r k p = localRho n s t p := fun p hp =>
    densityD_prime (SiftGL.goodPrime hp) (mem_filter.mp hp).2.2 (hk p hp)
  have hpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < densityD n s d r k p := fun p h hp => by
    have hm := SiftGL.goodMem h hp
    rw [loc p hm]; exact (localRho_bounds h (mem_filter.mp hm).2.1).1
  have hlt : ∀ p : ℕ, p.Prime → p ∣ P → densityD n s d r k p < 1 := fun p h hp => by
    have hm := SiftGL.goodMem h hp
    rw [loc p hm]; exact (localRho_bounds h (mem_filter.mp hm).2.1).2
  let S : BoundingSieve :=
    PrimePairSieve.imageSieve (Ico 0 m) (valueD n s d r k) P hP
      (densityD n s d r k) (densityD_mult n s d r k) hpos hlt
  have hS_prod : S.prodPrimes = P := rfl
  have hS_nu : ∀ p ∈ SiftGL.good y d, S.nu p = localRho n s t p := loc
  have hS_rem : ∀ j : ℕ, j ∣ S.prodPrimes → |S.rem j| ≤ (j : ℝ) := fun j hj => by
    have : NeZero j := ⟨ne_zero_of_dvd_ne_zero hP.ne_zero hj⟩
    rw [PrimePairSieve.imageSieve_rem]
    exact local_discrepancyD n s d r k m j
  have hS_tot : S.totalMass = (m : ℝ) := by
    change ((Ico 0 m).card : ℝ) = (m : ℝ); rw [Nat.card_Ico, Nat.sub_zero]
  have hT_le : (T.card : ℝ) ≤ S.siftedSum := by
    rw [PrimePairSieve.imageSieve_siftedSum, Nat.cast_le]
    refine card_le_card fun x hx => mem_filter.mpr ?_
    obtain ⟨hxm, h1, h2, h3⟩ := hT x hx
    refine ⟨mem_Ico.mpr ⟨Nat.zero_le _, hxm⟩, ?_⟩
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hpr := SiftGL.goodPrime hp
    rw [hpr.coprime_iff_not_dvd, valueD_dvd]
    unfold polyD
    rw [hk p hp]
    intro h0
    have : Fact p.Prime := ⟨hpr⟩
    have hpy : p ∈ y.primesLE := (mem_filter.mp hp).1
    by_cases hpt : p ≤ t
    · rw [ite_eq_left hpt] at h0
      have hpt' : p ∈ t.primesLE := Nat.mem_primesLE.mpr ⟨hpt, hpr⟩
      simp only [mul_eq_zero, one_mul, sub_self, add_zero] at h0
      rcases h0 with (hu | hsub) | hadd
      · apply h1 p hpy
        have : ((d * x + r : ℕ) : ZMod p) = 0 := by simpa using hu
        exact (ZMod.natCast_eq_zero_iff _ _).mp this
      · apply h2 p hpt'
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using hsub
      · apply h3 p hpt'
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using hadd
    · rw [ite_eq_right hpt] at h0
      simp only [zero_mul, sub_zero, zero_add, mul_one] at h0
      apply h1 p hpy
      have : ((d * x + r : ℕ) : ZMod p) = 0 := by simpa using h0
      exact (ZMod.natCast_eq_zero_iff _ _).mp this
  open SelbergOptimal in
  have hM_pos : 0 < M := prod_pos fun p hp => by
    obtain ⟨a, b⟩ := localRho_bounds (SiftGL.goodPrime hp) (mem_filter.mp hp).2.1
    exact add_pos zero_lt_one (div_pos a (sub_pos.mpr b))
  have hnorm : normalizer S (y ^ 20) = ∑ u ∈ (SiftGL.good y d).powerset,
      if (∏ p ∈ u, p) ≤ y ^ 20 then
        ∏ p ∈ u, localRho n s t p / (1 - localRho n s t p) else 0 := by
    let idx := fun u : Finset ℕ => ∏ p ∈ u, p
    have fac : ∀ u ∈ (SiftGL.good y d).powerset, (idx u).primeFactors = u := fun u hu =>
      Nat.primeFactors_prod fun p hp => SiftGL.goodPrime (mem_powerset.mp hu hp)
    have all : S.prodPrimes.primeFactors = SiftGL.good y d := by
      rw [hS_prod]; exact Nat.primeFactors_prod fun p hp => SiftGL.goodPrime hp
    have keys : S.prodPrimes.divisors = (SiftGL.good y d).powerset.image idx := by
      ext j
      constructor
      · intro hj
        have dv := Nat.dvd_of_mem_divisors hj
        have sub := Nat.primeFactors_mono dv S.prodPrimes_ne_zero
        rw [all] at sub
        exact mem_image.mpr ⟨j.primeFactors, mem_powerset.mpr sub,
          Nat.prod_primeFactors_of_squarefree (S.prodPrimes_squarefree.squarefree_of_dvd dv)⟩
      · intro hj
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hj
        refine Nat.mem_divisors.mpr ⟨?_, S.prodPrimes_ne_zero⟩
        rw [hS_prod]; exact prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hu)
    unfold normalizer
    rw [keys, sum_image (fun a ha b hb e =>
      (fac a ha).symm.trans ((congrArg Nat.primeFactors e).trans (fac b hb)))]
    refine sum_congr rfl fun u hu => ?_
    have primes : ∀ p ∈ u, Nat.Prime p := fun p hp => SiftGL.goodPrime (mem_powerset.mp hu hp)
    have id : S.selbergTerms (idx u) = ∏ p ∈ u, localRho n s t p / (1 - localRho n s t p) := by
      rw [BoundingSieve.selbergTerms_apply, fac u hu]
      change (S.nu (∏ p ∈ u, p)) * ∏ p ∈ u, (1 - S.nu p)⁻¹ = _
      rw [S.nu_mult.map_prod_of_prime u primes, ← prod_mul_distrib]
      exact prod_congr rfl fun p hp => by
        rw [hS_nu p (mem_powerset.mp hu hp), div_eq_mul_inv]
    rw [id]
  have hret : M ≤ 2 * normalizer S (y ^ 20) := by
    let Tset := (SiftGL.good y d).powerset
    let W := fun p => localRho n s t p / (1 - localRho n s t p)
    let V := fun u : Finset ℕ => ∏ p ∈ u, W p
    let idx := fun u : Finset ℕ => ∏ p ∈ u, p
    have ppos : ∀ p ∈ SiftGL.good y d, 0 < W p := fun p hp => by
      obtain ⟨a, b⟩ := localRho_bounds (SiftGL.goodPrime hp) (mem_filter.mp hp).2.1
      exact div_pos a (sub_pos.mpr b)
    have nonneg : ∀ u ∈ Tset, 0 ≤ V u := fun u hu =>
      prod_nonneg fun p hp => (ppos p (mem_powerset.mp hu hp)).le
    have total : (∑ u ∈ Tset, V u) = M := (prod_one_add _).symm
    have heavy : ∀ u ∈ Tset,
        (if y ^ 20 < idx u then V u else 0) * (20 * Real.log y) ≤ V u * Real.log (idx u) := by
      intro u hu
      have pr : ∀ p ∈ u, p.Prime := fun p hp => SiftGL.goodPrime (mem_powerset.mp hu hp)
      have pos : 0 < idx u := prod_pos fun p hp => (pr p hp).pos
      split_ifs with gt
      · apply mul_le_mul_of_nonneg_left _ (nonneg u hu)
        have l := Real.log_le_log (show (0 : ℝ) < ((y ^ 20 : ℕ) : ℝ) by positivity)
          (show ((y ^ 20 : ℕ) : ℝ) ≤ idx u by exact_mod_cast gt.le)
        simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using l
      · rw [zero_mul]
        exact mul_nonneg (nonneg u hu) (Real.log_nonneg (by exact_mod_cast pos))
    have moment := CentralSelberg.powerset_moment (SiftGL.good y d) W (fun p => Real.log (p : ℝ))
      (fun p hp => (ppos p hp).le)
    have logIdx : ∀ u ∈ Tset, Real.log (idx u) = ∑ p ∈ u, Real.log (p : ℝ) := fun u hu => by
      unfold idx
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (SiftGL.goodPrime (mem_powerset.mp hu hp)).ne_zero
    have bound : (∑ p ∈ SiftGL.good y d, W p / (1 + W p) * Real.log p) ≤ 10 * Real.log y := by
      calc _ ≤ ∑ p ∈ SiftGL.good y d, 5 * (Real.log p / p) := by
            refine sum_le_sum fun p hp => ?_
            have b := ppos p hp
            have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (SiftGL.goodPrime hp).one_le
            have ratio : W p / (1 + W p) = localRho n s t p := by
              have hne : 1 - localRho n s t p ≠ 0 := ne_of_gt (sub_pos.mpr (localRho_bounds (SiftGL.goodPrime hp) (mem_filter.mp hp).2.1).2)
              dsimp [W]; field_simp [hne]; ring
            rw [ratio, div_eq_mul_inv (Real.log p)]
            unfold localRho
            rw [div_eq_mul_inv, mul_assoc, mul_comm (p : ℝ)⁻¹]
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.log_nonneg h1) (by positivity))
            have hcard : ((rootSet n s p).card : ℝ) ≤ 3 := by
              have : (rootSet n s p).card ≤ 3 := by
                unfold rootSet
                have ha := card_insert_le (0 : ZMod p) {(n : ZMod p), ((n : ℤ) - s : ZMod p)}
                have hb := card_insert_le (n : ZMod p) {((n : ℤ) - s : ZMod p)}
                simp only [card_singleton] at hb; omega
              exact_mod_cast this
            split_ifs <;> linarith
        _ ≤ ∑ p ∈ y.primesLE, 5 * (Real.log p / p) := by
            refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ => ?_
            have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
            exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _))
        _ ≤ 10 * Real.log y := by
            rw [← mul_sum]
            linarith only [CentralSelberg.weighted_harmonic y (by omega)]
    have upper : (∑ u ∈ Tset, V u * Real.log (idx u)) ≤ M * (10 * Real.log y) := by
      calc _ = ∑ u ∈ (SiftGL.good y d).powerset, (∏ p ∈ u, W p) * (∑ p ∈ u, Real.log p) :=
            sum_congr rfl fun u hu => by rw [logIdx u hu]
        _ = _ := moment
        _ ≤ _ := mul_le_mul_of_nonneg_left bound hM_pos.le
    have tail : (∑ u ∈ Tset, if y ^ 20 < idx u then V u else 0) = M - normalizer S (y ^ 20) := by
      rw [← total, hnorm, ← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      by_cases h : idx u ≤ y ^ 20
      · rw [ite_eq_right (not_lt.mpr h), ite_eq_left h, sub_self]
      · rw [ite_eq_left (lt_of_not_ge h), ite_eq_right h, sub_zero]
    have res := (sum_le_sum heavy).trans upper
    rw [← sum_mul, tail] at res
    have ly : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
    apply le_of_mul_le_mul_right (a := Real.log y) _ ly
    linarith only [res]
  let z := y ^ 20
  have hz : 1 ≤ z := Nat.one_le_pow _ _ (by omega)
  have env : ∀ a ∈ S.prodPrimes.divisors, ∀ b ∈ S.prodPrimes.divisors,
      |S.rem (Nat.lcm a b)| ≤ (a : ℝ) * b := fun a ha b hb => by
    have ab := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
    refine (hS_rem _ ab).trans ?_
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors ha)
      (Nat.pos_of_mem_divisors hb)) (Nat.lcm_dvd_mul a b)
  have herr : (∑ j ∈ S.prodPrimes.divisors, |optimalWeight S z j| * (j : ℝ)) ≤ (z : ℝ) ^ 2 := by
    let U := S.prodPrimes.divisors.filter fun j => j ≤ z
    have sub : U ⊆ Icc 1 z := fun j hj => by
      obtain ⟨dv, le⟩ := mem_filter.mp hj
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors dv, le⟩
    calc _ ≤ ∑ j ∈ S.prodPrimes.divisors, if j ≤ z then (z : ℝ) else 0 := by
          refine sum_le_sum fun j hj => ?_
          by_cases le : j ≤ z
          · rw [ite_eq_left le]
            have dv := Nat.dvd_of_mem_divisors hj
            have bd : |optimalWeight S z j| ≤ 1 := by
              rw [optimalWeight_formula S z j dv]
              convert abs_normalized_complement_le_one S hz dv using 1
              unfold complementNormalizer; congr 1; ring
            exact (mul_le_of_le_one_left (Nat.cast_nonneg _) bd).trans (by exact_mod_cast le)
          · rw [ite_eq_right le, optimalWeight_eq_zero_of_lt S (lt_of_not_ge le), abs_zero, zero_mul]
      _ = ∑ _j ∈ U, (z : ℝ) := (sum_filter _ _).symm
      _ ≤ ∑ _j ∈ Icc 1 z, (z : ℝ) :=
          sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)
      _ = (z : ℝ) ^ 2 := by simp [sq]
  have h1 : S.totalMass / normalizer S z ≤ 2 * (m : ℝ) / M := by
    rw [hS_tot, div_le_div_iff₀ (normalizer_pos S hz) hM_pos]
    calc (m : ℝ) * M ≤ (m : ℝ) * (2 * normalizer S z) :=
          mul_le_mul_of_nonneg_left hret (Nat.cast_nonneg m)
      _ = 2 * (m : ℝ) * normalizer S z := by ring
  have h2 : S.errSum (BoundingSieve.lambdaSquared (optimalWeight S z)) ≤ (y : ℝ) ^ 80 := by
    calc S.errSum (BoundingSieve.lambdaSquared (optimalWeight S z))
        ≤ (∑ j ∈ S.prodPrimes.divisors, |optimalWeight S z j| * (j : ℝ)) ^ 2 :=
          SelbergError.errSum_lambdaSquared_le_sq S (optimalWeight S z) (fun j => (j : ℝ)) env
      _ ≤ ((z : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) herr 2
      _ = (y : ℝ) ^ 80 := by unfold z; rw [Nat.cast_pow, ← pow_mul, ← pow_mul]
  have hsif := siftedSum_le S hz
  exact hT_le.trans (hsif.trans (by linarith only [h1, h2]))

private lemma mass_lower {n : ℕ} {s : ℤ} {d y t : ℕ} (ht : t ≤ y) (hd : 0 < d)
    (hn : 0 < n) (hs : s ≠ 0) (hns : (n : ℤ) - s ≠ 0) :
    let K := s.natAbs * ((n : ℤ) - s).natAbs
    let M := ∏ p ∈ SiftGL.good y d, (1 + localRho n s t p / (1 - localRho n s t p))
    0 < M ∧
    Real.log ((y : ℝ) + 1) * Real.log ((t : ℝ) + 1) ^ 2 ≤
      64 * SiftGL.cost d ^ 3 * SiftGL.cost n * SiftGL.cost K * M := by
  intro K M
  have hK_pos : 0 < K := Nat.mul_pos (Int.natAbs_pos.mpr hs) (Int.natAbs_pos.mpr hns)
  have hM_pos : 0 < M := prod_pos fun p hp => by
    obtain ⟨a, b⟩ := localRho_bounds (SiftGL.goodPrime hp) (mem_filter.mp hp).2.1
    exact add_pos zero_lt_one (div_pos a (sub_pos.mpr b))
  have hterm : ∀ p ∈ SiftGL.good y d,
      boost p * (if p ≤ t then boost p ^ 2 else 1) ≤
      (if p ∣ n then boost p else 1) * (if p ∣ K then boost p else 1) *
        (1 + localRho n s t p / (1 - localRho n s t p)) := by
    intro p hp
    have hpr := SiftGL.goodPrime hp
    have h5 : 5 < p := (mem_filter.mp hp).2.1
    have hbp := boost_pos p hpr
    have hb1 := boost_one_le p hpr
    obtain ⟨hlp, hltp⟩ := localRho_bounds (n := n) (s := s) (t := t) hpr h5
    have hsimp : 1 + localRho n s t p / (1 - localRho n s t p) = (1 - localRho n s t p)⁻¹ := by
      field_simp [ne_of_gt (sub_pos.mpr hltp)]; ring
    rw [hsimp]
    by_cases hpt : p ≤ t
    · rw [ite_eq_left hpt]
      have hcard_pos : 0 < (rootSet n s p).card := card_pos.mpr ⟨0, by simp [rootSet]⟩
      have hcard_le : (rootSet n s p).card ≤ 3 := by
        unfold rootSet
        have ha := card_insert_le (0 : ZMod p) {(n : ZMod p), ((n : ℤ) - s : ZMod p)}
        have hb := card_insert_le (n : ZMod p) {((n : ℤ) - s : ZMod p)}
        simp only [card_singleton] at hb; omega
      have hlr : localRho n s t p = ((rootSet n s p).card : ℝ) / p := by
        unfold localRho; rw [ite_eq_left hpt]
      rw [hlr]
      have hfac := factor_le_div (rootSet n s p).card p hpr (by omega)
      have hpow : boost p * boost p ^ 2 = boost p ^ 3 := by ring
      rw [hpow]
      interval_cases hcv : (rootSet n s p).card
      · have h0n : (n : ZMod p) = 0 := by
          by_contra hne
          have : 2 ≤ (rootSet n s p).card := by
            have : ({(0 : ZMod p), (n : ZMod p)} : Finset (ZMod p)) ⊆ rootSet n s p := by
              intro x hx; simp only [rootSet, mem_insert, mem_singleton] at hx ⊢; tauto
            have := card_le_card this
            rw [card_pair (Ne.symm hne)] at this; exact this
          omega
        have h0ns : (((n : ℤ) - s : ℤ) : ZMod p) = 0 := by
          by_contra hne
          have : 2 ≤ (rootSet n s p).card := by
            have : ({(0 : ZMod p), ((n : ℤ) - s : ZMod p)} : Finset (ZMod p)) ⊆ rootSet n s p := by
              intro x hx; simp only [rootSet, mem_insert, mem_singleton] at hx ⊢; tauto
            have := card_le_card this
            rw [card_pair (fun h => hne (by simpa using h.symm))] at this; exact this
          omega
        have hpn : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h0n
        have hpns : p ∣ ((n : ℤ) - s).natAbs := by
          rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact h0ns
        have hpK : p ∣ K := dvd_mul_of_dvd_right hpns _
        rw [ite_eq_left hpn, ite_eq_left hpK]
        rw [Nat.cast_one] at hfac
        calc boost p ^ 3 = boost p * boost p * boost p ^ 1 := by ring
          _ ≤ boost p * boost p * (1 - 1 / (p : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
      · have hor : p ∣ n ∨ p ∣ K := by
          by_contra hno; push Not at hno
          have h1 : (n : ZMod p) ≠ 0 := fun h => hno.1 ((ZMod.natCast_eq_zero_iff n p).mp h)
          have h2 : (((n : ℤ) - s : ℤ) : ZMod p) ≠ 0 := fun h => hno.2 (dvd_mul_of_dvd_right
            ((Int.natCast_dvd_natCast.symm.trans (by rw [Int.dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd])).mpr h) _)
          have h3 : (n : ZMod p) ≠ (((n : ℤ) - s : ℤ) : ZMod p) := fun h => hno.2 (dvd_mul_of_dvd_left
            ((Int.natCast_dvd_natCast.symm.trans (by rw [Int.dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd])).mpr
              (by push_cast at h ⊢; linear_combination h)) _)
          have : (rootSet n s p).card = 3 := by
            unfold rootSet
            rw [card_insert_of_notMem (by simp [h1.symm]; exact fun h => h2 (by simpa using h.symm)),
                card_pair (by simpa using h3)]
          omega
        have hboost : boost p ≤ (if p ∣ n then boost p else 1) * (if p ∣ K then boost p else 1) := by
          rcases hor with h1 | h2
          · rw [ite_eq_left h1]; split_ifs <;> nlinarith
          · rw [ite_eq_left h2]; split_ifs <;> nlinarith
        rw [Nat.cast_ofNat] at hfac
        calc boost p ^ 3 = boost p * boost p ^ 2 := by ring
          _ ≤ ((if p ∣ n then boost p else 1) * (if p ∣ K then boost p else 1)) * (1 - 2 / (p : ℝ))⁻¹ :=
              mul_le_mul hboost hfac (by positivity) (by split_ifs <;> positivity)
      · have hboost : 1 ≤ (if p ∣ n then boost p else 1) * (if p ∣ K then boost p else 1) := by
          split_ifs <;> nlinarith
        rw [Nat.cast_ofNat] at hfac
        calc boost p ^ 3 ≤ 1 * (1 - 3 / (p : ℝ))⁻¹ := by simpa using hfac
          _ ≤ ((if p ∣ n then boost p else 1) * (if p ∣ K then boost p else 1)) * (1 - 3 / (p : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hboost (by
                exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (by exact_mod_cast hpr.pos)).mpr (by exact_mod_cast (show 3 ≤ p by omega)))))
    · rw [ite_eq_right hpt, mul_one]
      have hlr : localRho n s t p = 1 / (p : ℝ) := by unfold localRho; rw [ite_eq_right hpt]
      rw [hlr, one_div]
      have hboost : 1 ≤ (if p ∣ n then boost p else 1) * (if p ∣ K then boost p else 1) := by
        split_ifs <;> nlinarith
      exact le_mul_of_one_le_left (by exact hbp.le) hboost
  have hgt_eq : SiftGL.good t d = (SiftGL.good y d).filter (fun p => p ≤ t) := by
    ext p; simp only [SiftGL.good, mem_filter, Nat.mem_primesLE]
    exact ⟨fun h => ⟨⟨⟨h.1.1.trans ht, h.1.2⟩, h.2⟩, h.1.1⟩,
           fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩⟩
  have hprod_bound : (∏ p ∈ SiftGL.good y d, boost p) * (∏ p ∈ SiftGL.good t d, boost p) ^ 2 ≤
      SiftGL.cost n * SiftGL.cost K * M := by
    have h1 := prod_le_prod₀
      (fun p hp => by
        have := boost_pos p (SiftGL.goodPrime hp)
        by_cases h : p ≤ t <;> simp [h] <;> positivity) hterm
    rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib] at h1
    have ht_eq : (∏ p ∈ SiftGL.good y d, if p ≤ t then boost p ^ 2 else 1) =
        (∏ p ∈ SiftGL.good t d, boost p) ^ 2 := by
      rw [hgt_eq, ← prod_pow, prod_filter]
    have hsub_le : ∀ (m : ℕ), 0 < m →
        (∏ p ∈ SiftGL.good y d, if p ∣ m then boost p else 1) ≤ SiftGL.cost m := fun m hm => by
      rw [← prod_filter]; unfold SiftGL.cost
      refine prod_subset_ge1 ?_ boost (fun p hp => boost_one_le p (Nat.prime_of_mem_primeFactors hp))
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨SiftGL.goodPrime (mem_filter.mp hp).1, (mem_filter.mp hp).2, hm.ne'⟩
    rw [ht_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (hsub_le n hn) (hsub_le K hK_pos)
        (prod_nonneg fun p hp => by
          have := boost_pos p (SiftGL.goodPrime hp); split_ifs <;> positivity)
        (zero_le_one.trans (cost_one_le n)))
      hM_pos.le)
  have hy_low := euler_lower y d hd
  have ht_low := euler_lower t d hd
  have hc5 := cost_120_le
  have hcd := cost_one_le d
  have hcn := cost_one_le n
  have hcK := cost_one_le K
  have h5d_pos : 0 ≤ SiftGL.cost (5 : ℕ).factorial * SiftGL.cost d := by linarith [mul_nonneg (zero_le_one.trans (cost_one_le (5 : ℕ).factorial)) (zero_le_one.trans hcd)]
  refine ⟨hM_pos, ?_⟩
  calc Real.log ((y : ℝ) + 1) * Real.log ((t : ℝ) + 1) ^ 2
      ≤ (SiftGL.cost (5 : ℕ).factorial * SiftGL.cost d * ∏ p ∈ SiftGL.good y d, boost p) *
        (SiftGL.cost (5 : ℕ).factorial * SiftGL.cost d * ∏ p ∈ SiftGL.good t d, boost p) ^ 2 :=
        mul_le_mul hy_low
          (pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])) ht_low 2)
          (sq_nonneg _)
          (mul_nonneg h5d_pos (prod_nonneg fun p hp => (boost_pos p (SiftGL.goodPrime hp)).le))
    _ = SiftGL.cost (5 : ℕ).factorial ^ 3 * SiftGL.cost d ^ 3 *
        ((∏ p ∈ SiftGL.good y d, boost p) * (∏ p ∈ SiftGL.good t d, boost p) ^ 2) := by ring
    _ ≤ 64 * SiftGL.cost d ^ 3 * (SiftGL.cost n * SiftGL.cost K * M) := by
        refine mul_le_mul ?_ hprod_bound
          (mul_nonneg (prod_nonneg fun p hp => (boost_pos p (SiftGL.goodPrime hp)).le) (sq_nonneg _))
          (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hcd) 3))
        have : SiftGL.cost (5 : ℕ).factorial ^ 3 ≤ 64 := by
          have := pow_le_pow_left₀ (zero_le_one.trans (cost_one_le (5 : ℕ).factorial)) hc5 3
          norm_num at this; exact this
        exact mul_le_mul_of_nonneg_right this (pow_nonneg (zero_le_one.trans hcd) 3)
    _ = 64 * SiftGL.cost d ^ 3 * SiftGL.cost n * SiftGL.cost K * M := by ring

end GL07Proof

theorem Conjectures.TriangleLogSaving.Gl07 : (open scoped Classical in
∀ c ε : ℝ, 0 < c → 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let Y := (n:ℝ)^2 / (L^2 * (Nat.totient n : ℝ))
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P ∪ Q ⊆ U → Disjoint P Q → Disjoint Q A →
 (∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
 c*Y ≤ ((P ∩ A).card:ℝ) →
∀ d : ℕ, 0 < d → d^2 ≤ n →
  (d:ℝ) ≤ (((P ∩ A).image fun x => x % d).card:ℝ) * ((d:ℝ) / (Nat.totient d:ℝ))^3 * (Real.log L)^((1:ℝ)+ε)) := by
  classical
  intro c ε hc he
  obtain ⟨Cc, hCc, nc, hcb⟩ := SiftGL.costBound
  let Cbig : ℝ := max 1 (65537 * Cc / c)
  let L0 : ℝ := max (256 ^ 2) (Real.exp (Real.exp (Real.log Cbig / ε)))
  let n0 : ℕ := max (max 1024 nc) ⌈Real.exp L0⌉₊
  refine ⟨n0, ?_⟩
  intro n hn hn1024 _ L Y I A U P Q hPQU _ _ hs hPA d hd hd2
  have hnc : nc ≤ n := (le_max_right 1024 nc).trans ((le_max_left _ _).trans hn)
  have hL_ge : L0 ≤ L := by
    have hexp : Real.exp L0 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    have := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  have hL_big : (256 : ℝ) ^ 2 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hlogL_ge : Real.exp (Real.log Cbig / ε) ≤ Real.log L := by
    have h1 := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hL_ge)
    rwa [Real.log_exp] at h1
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have hC1 : 0 ≤ Real.log Cbig := Real.log_nonneg (le_max_left _ _)
    have : 1 ≤ Real.exp (Real.log Cbig / ε) := Real.one_le_exp (div_nonneg hC1 he.le)
    linarith
  have hlogL_pos : 0 < Real.log L := by linarith
  have hCbig_le : Cbig ≤ (Real.log L) ^ ε := by
    rw [Real.rpow_def_of_pos hlogL_pos]
    have h1 := Real.log_le_log (Real.exp_pos _) hlogL_ge
    rw [Real.log_exp] at h1
    have h2 : Real.log Cbig ≤ Real.log (Real.log L) * ε := (div_le_iff₀ he).mp h1
    have h3 := Real.exp_le_exp.mpr h2
    rwa [Real.exp_log (by positivity : 0 < Cbig)] at h3
  have hn_pos : 0 < n := by omega
  have hphi_pos : 0 < Nat.totient n := Nat.totient_pos.mpr hn_pos
  have hY_pos : 0 < Y := by unfold Y; positivity
  obtain ⟨s, hs_ne, hs_tr⟩ := hs
  have hPA_ne : (P ∩ A).Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < ((P ∩ A).card : ℝ) := (mul_pos hc hY_pos).trans_le hPA
    exact_mod_cast this)
  obtain ⟨p0, hp0⟩ := hPA_ne
  have hp0P : p0 ∈ P := (Finset.mem_inter.mp hp0).1
  have hp0I := (Finset.mem_filter.mp (hPQU (Finset.mem_union_left Q hp0P))).1
  have hp0B := (Finset.mem_filter.mp hp0I).2
  obtain ⟨q0, hq0Q, hq0eq⟩ := (hs_tr ((p0 : ℤ) + s)).mp ⟨p0, hp0P, rfl⟩
  have hq0I := (Finset.mem_filter.mp (hPQU (Finset.mem_union_right P hq0Q))).1
  have hq0B := (Finset.mem_filter.mp hq0I).2
  have hns_ne : (n : ℤ) - s ≠ 0 := by omega
  let K : ℕ := s.natAbs * ((n : ℤ) - s).natAbs
  have hK_pos : 0 < K := Nat.mul_pos (Int.natAbs_pos.mpr hs_ne) (Int.natAbs_pos.mpr hns_ne)
  have hK_le : K ≤ 2 * n ^ 2 := by
    have h1 : s.natAbs ≤ n := by omega
    have h2 : ((n : ℤ) - s).natAbs ≤ 2 * n := by omega
    calc K = s.natAbs * ((n : ℤ) - s).natAbs := rfl
      _ ≤ n * (2 * n) := Nat.mul_le_mul h1 h2
      _ = 2 * n ^ 2 := by ring
  have hcostK : SiftGL.cost K ≤ Cc * Real.log L := by
    apply hcb n hnc K hK_pos
    have h1 := Real.log_le_log (by exact_mod_cast hK_pos) (by exact_mod_cast hK_le : (K : ℝ) ≤ 2 * (n : ℝ) ^ 2)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Nat.cast_ofNat] at h1
    have h3 : L ^ 2 ≤ L ^ 3 := by
      have : L ≤ L ^ 2 := by nlinarith
      nlinarith
    nlinarith
  let y : ℕ := ⌊Real.exp (L / 256)⌋₊
  let t : ℕ := ⌊Real.exp (Real.sqrt L)⌋₊
  have hy_ge2 : 2 ≤ y := (Nat.le_floor_iff (Real.exp_pos _).le).mpr (by
    have : Real.exp 1 ≤ Real.exp (L / 256) := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_one_gt_d9])
  have ht_le_y : t ≤ y := Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith [Real.sq_sqrt hL_pos.le, Real.sqrt_nonneg L]))
  have hlog_y : L / 256 ≤ Real.log ((y : ℝ) + 1) := by
    have h1 : Real.exp (L / 256) ≤ (y : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlog_t : Real.sqrt L ≤ Real.log ((t : ℝ) + 1) := by
    have h1 : Real.exp (Real.sqrt L) ≤ (t : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hy_lt_q : y < n / 4 := by
    have h1 : (y : ℝ) ≤ Real.exp (L / 256) := Nat.floor_le (Real.exp_pos _).le
    have h2 : Real.exp (L / 256) < (n : ℝ) / 8 := by
      have : Real.exp L = (n : ℝ) := Real.exp_log (by exact_mod_cast hn_pos)
      have h8 : Real.exp (Real.log 8) = 8 := Real.exp_log (by norm_num)
      have hl8 : Real.log 8 ≤ 3 := by
        have : (8 : ℝ) ≤ Real.exp 3 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h2 : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
          have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
          linarith
        have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 8), ← h8, ← Real.exp_add, ← this]
      exact Real.exp_lt_exp.mpr (by linarith)
    have : (y : ℝ) < (n : ℝ) / 8 := h1.trans_lt h2
    have hcast : 8 * y < n := by exact_mod_cast (by linarith : (8 * y : ℝ) < (n : ℝ))
    omega
  have ht_lt_h : t < n / 2 := by omega
  have hd_pos_r : (0 : ℝ) < d := by exact_mod_cast hd
  have hy80_le : (y : ℝ) ^ 80 ≤ (n : ℝ) / ((d : ℝ) * L ^ 2) := by
    have hy_exp : (y : ℝ) ^ 80 ≤ Real.exp (5 * L / 16) := by
      calc (y : ℝ) ^ 80 ≤ Real.exp (L / 256) ^ 80 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos _).le) 80
        _ = Real.exp (80 * (L / 256)) := (Real.exp_nat_mul _ 80).symm
        _ = Real.exp (5 * L / 16) := by congr 1; ring
    have hd_le_sqrt : (d : ℝ) ≤ Real.exp (L / 2) := by
      have h1 : (d : ℝ) ^ 2 ≤ Real.exp L := by
        rw [Real.exp_log (by exact_mod_cast hn_pos)]; exact_mod_cast hd2
      have h2 : Real.exp (L / 2) ^ 2 = Real.exp L := by rw [← Real.exp_nat_mul]; congr 1; ring
      by_contra hgt; push Not at hgt
      have hlt : Real.exp (L / 2) ^ 2 < (d : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hgt (Real.exp_pos _).le (by decide)
      linarith
    have hL2_le : L ^ 2 ≤ Real.exp (3 * L / 16) := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 3 * L / 16 by linarith) 4
      have hs : ∑ i ∈ Finset.range 4, (3 * L / 16) ^ i / i.factorial =
          1 + 3 * L / 16 + (3 * L / 16) ^ 2 / 2 + (3 * L / 16) ^ 3 / 6 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rw [hs] at hsum
      have hcub : L ^ 2 ≤ (3 * L / 16) ^ 3 / 6 := by
        have hstep : 27 * L ^ 3 ≥ 24576 * L ^ 2 := by
          have : 27 * L ≥ 24576 := by linarith
          have := mul_le_mul_of_nonneg_right this (sq_nonneg L)
          linarith
        linarith
      have ht1 : 0 ≤ 1 + 3 * L / 16 + (3 * L / 16) ^ 2 / 2 := by positivity
      linarith
    have hprod : (d : ℝ) * L ^ 2 * Real.exp (5 * L / 16) ≤ (n : ℝ) := by
      calc (d : ℝ) * L ^ 2 * Real.exp (5 * L / 16)
          ≤ Real.exp (L / 2) * Real.exp (3 * L / 16) * Real.exp (5 * L / 16) := by
            have h1 := mul_le_mul hd_le_sqrt hL2_le (sq_nonneg L) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp L := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ = (n : ℝ) := Real.exp_log (by exact_mod_cast hn_pos)
    exact hy_exp.trans ((le_div_iff₀ (mul_pos hd_pos_r (sq_pos_of_pos hL_pos))).mpr (by linarith))
  have hY_eq : Y = (n : ℝ) / L ^ 2 * SiftGL.cost n := by
    rw [GL07Proof.cost_eq_div_totient hn_pos]; unfold Y; field_simp
  have hslice_all : ∀ r : ℕ, (((P ∩ A).filter fun x => x % d = r).card : ℝ) ≤
      65537 * Cc * (Y / (d : ℝ)) * SiftGL.cost d ^ 3 * Real.log L := by
    intro r
    let T := ((P ∩ A).filter fun x => x % d = r).image fun x => x / d
    have hcard_eq : ((P ∩ A).filter fun x => x % d = r).card = T.card := by
      symm
      refine Finset.card_image_of_injOn fun x hx y hy heq => ?_
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have h1 := Nat.div_add_mod x d
      have h2 := Nat.div_add_mod y d
      calc x = d * (x / d) + x % d := h1.symm
        _ = d * (y / d) + y % d := by rw [heq, hx', hy']
        _ = y := h2
    rw [hcard_eq]
    let m : ℕ := n / d + 1
    have hT_ok : ∀ k ∈ T, k < m ∧
        (∀ p ∈ y.primesLE, ¬ p ∣ d * k + r) ∧
        (∀ p ∈ t.primesLE, ¬ (p : ℤ) ∣ ((d * k + r : ℕ) : ℤ) - (n : ℤ)) ∧
        (∀ p ∈ t.primesLE, ¬ (p : ℤ) ∣ ((d * k + r : ℕ) : ℤ) + (s - (n : ℤ))) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have hxPA := (Finset.mem_filter.mp hx).1
      have hxr := (Finset.mem_filter.mp hx).2
      have hxP := (Finset.mem_inter.mp hxPA).1
      have hxA := (Finset.mem_inter.mp hxPA).2
      have hxI := (Finset.mem_filter.mp hxA).1
      have hxp := (Finset.mem_filter.mp hxA).2
      have hxB := (Finset.mem_filter.mp hxI).2
      have hxeq : d * (x / d) + r = x := by rw [← hxr]; exact Nat.div_add_mod x d
      have hxU := hPQU (Finset.mem_union_left Q hxP)
      obtain ⟨q, hqQ, hqeq⟩ := (hs_tr ((x : ℤ) + s)).mp ⟨x, hxP, rfl⟩
      have hqU := hPQU (Finset.mem_union_right P hqQ)
      have hqB := (Finset.mem_filter.mp (Finset.mem_filter.mp hqU).1).2
      refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), ?_, ?_, ?_⟩
      · intro p hp hdv
        rw [hxeq] at hdv
        have hpr := Nat.prime_of_mem_primesLE hp
        have hple := (Nat.mem_primesLE.mp hp).1
        rcases hxp.eq_one_or_self_of_dvd p hdv with h1 | h2
        · exact hpr.ne_one h1
        · omega
      · intro p hp hdv
        rw [hxeq] at hdv
        have hpr := Nat.prime_of_mem_primesLE hp
        have hple := (Nat.mem_primesLE.mp hp).1
        have hpd : p ∣ n - x := by
          have : (p : ℤ) ∣ -(((n - x : ℕ) : ℤ)) := by
            have heq : (x : ℤ) - (n : ℤ) = -((n - x : ℕ) : ℤ) := by omega
            rwa [← heq]
          exact Int.natCast_dvd_natCast.mp (dvd_neg.mp this)
        have hml := Nat.minFac_le_of_dvd hpr.two_le hpd
        have hlog1 : Real.log ((n - x).minFac : ℝ) ≤ Real.log (p : ℝ) :=
          Real.log_le_log (by exact_mod_cast Nat.minFac_pos (n - x)) (by exact_mod_cast hml)
        have hlog2 : Real.log (p : ℝ) ≤ Real.sqrt L := by
          have h1 : (p : ℝ) ≤ Real.exp (Real.sqrt L) :=
            (by exact_mod_cast hple : (p : ℝ) ≤ t).trans (Nat.floor_le (Real.exp_pos _).le)
          have h2 := Real.log_le_log (by exact_mod_cast hpr.pos) h1
          rwa [Real.log_exp] at h2
        linarith [(Finset.mem_filter.mp hxU).2]
      · intro p hp hdv
        rw [hxeq] at hdv
        have hpr := Nat.prime_of_mem_primesLE hp
        have hple := (Nat.mem_primesLE.mp hp).1
        have hpd : p ∣ n - q := by
          have : (p : ℤ) ∣ -(((n - q : ℕ) : ℤ)) := by
            have heq : (x : ℤ) + (s - (n : ℤ)) = -((n - q : ℕ) : ℤ) := by omega
            rwa [← heq]
          exact Int.natCast_dvd_natCast.mp (dvd_neg.mp this)
        have hml := Nat.minFac_le_of_dvd hpr.two_le hpd
        have hlog1 : Real.log ((n - q).minFac : ℝ) ≤ Real.log (p : ℝ) :=
          Real.log_le_log (by exact_mod_cast Nat.minFac_pos (n - q)) (by exact_mod_cast hml)
        have hlog2 : Real.log (p : ℝ) ≤ Real.sqrt L := by
          have h1 : (p : ℝ) ≤ Real.exp (Real.sqrt L) :=
            (by exact_mod_cast hple : (p : ℝ) ≤ t).trans (Nat.floor_le (Real.exp_pos _).le)
          have h2 := Real.log_le_log (by exact_mod_cast hpr.pos) h1
          rwa [Real.log_exp] at h2
        linarith [(Finset.mem_filter.mp hqU).2]
    have hsiv := GL07Proof.sieve_slice (n := n) (s := s) (d := d) (r := r) (y := y) (t := t) (m := m)
      hy_ge2 T hT_ok
    obtain ⟨hM_pos, hM_low⟩ := GL07Proof.mass_lower (n := n) (s := s) (d := d) (y := y) (t := t)
      ht_le_y hd hn_pos hs_ne hns_ne
    have hL2_low : L ^ 2 / 256 ≤ Real.log ((y : ℝ) + 1) * Real.log ((t : ℝ) + 1) ^ 2 := by
      calc L ^ 2 / 256 = (L / 256) * (Real.sqrt L) ^ 2 := by rw [Real.sq_sqrt hL_pos.le]; ring
        _ ≤ Real.log ((y : ℝ) + 1) * Real.log ((t : ℝ) + 1) ^ 2 :=
            mul_le_mul hlog_y (pow_le_pow_left₀ (Real.sqrt_nonneg L) hlog_t 2)
              (sq_nonneg _) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) y]))
    have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) / (d : ℝ) := by
      have h1 : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos_r]; exact_mod_cast Nat.div_mul_le_self n d
      have h2 : (1 : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
        rw [one_le_div hd_pos_r]
        have hdn : d ≤ n := by
          calc d = d * 1 := (Nat.mul_one d).symm
            _ ≤ d * d := Nat.mul_le_mul_left d hd
            _ = d ^ 2 := (sq d).symm
            _ ≤ n := hd2
        exact_mod_cast hdn
      have hm_eq : (m : ℝ) = ((n / d : ℕ) : ℝ) + 1 := by simp [m]
      have h2eq : (n : ℝ) / (d : ℝ) + (n : ℝ) / (d : ℝ) = 2 * (n : ℝ) / (d : ℝ) := by ring
      linarith
    have hmain : 2 * (m : ℝ) / (∏ p ∈ SiftGL.good y d, (1 + GL07Proof.localRho n s t p / (1 - GL07Proof.localRho n s t p))) ≤
        65536 * (Y / (d : ℝ)) * SiftGL.cost d ^ 3 * SiftGL.cost K := by
      have hbd : L ^ 2 ≤ 16384 * SiftGL.cost d ^ 3 * SiftGL.cost n * SiftGL.cost K *
          (∏ p ∈ SiftGL.good y d, (1 + GL07Proof.localRho n s t p / (1 - GL07Proof.localRho n s t p))) := by
        linarith only [hL2_low, hM_low]
      rw [div_le_iff₀ hM_pos]
      have hcn_pos := GL07Proof.cost_one_le n
      have hcd_pos := GL07Proof.cost_one_le d
      have hcK_pos := GL07Proof.cost_one_le K
      calc 2 * (m : ℝ)
          ≤ 2 * (2 * (n : ℝ) / (d : ℝ)) := mul_le_mul_of_nonneg_left hm_le (by norm_num)
        _ = 4 * ((n : ℝ) / ((d : ℝ) * L ^ 2)) * L ^ 2 := by field_simp; norm_num
        _ ≤ 4 * ((n : ℝ) / ((d : ℝ) * L ^ 2)) *
            (16384 * SiftGL.cost d ^ 3 * SiftGL.cost n * SiftGL.cost K *
              (∏ p ∈ SiftGL.good y d, (1 + GL07Proof.localRho n s t p / (1 - GL07Proof.localRho n s t p)))) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = 65536 * (Y / (d : ℝ)) * SiftGL.cost d ^ 3 * SiftGL.cost K *
            (∏ p ∈ SiftGL.good y d, (1 + GL07Proof.localRho n s t p / (1 - GL07Proof.localRho n s t p))) := by
            rw [hY_eq]; field_simp; ring
    have herr : (y : ℝ) ^ 80 ≤ (Y / (d : ℝ)) * SiftGL.cost d ^ 3 * SiftGL.cost K := by
      have h1 : (n : ℝ) / ((d : ℝ) * L ^ 2) ≤ Y / (d : ℝ) := by
        rw [hY_eq]
        have : 1 ≤ SiftGL.cost n := GL07Proof.cost_one_le n
        calc (n : ℝ) / ((d : ℝ) * L ^ 2) = (n : ℝ) / L ^ 2 / (d : ℝ) * 1 := by ring
          _ ≤ (n : ℝ) / L ^ 2 / (d : ℝ) * SiftGL.cost n :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = (n : ℝ) / L ^ 2 * SiftGL.cost n / (d : ℝ) := by ring
      have h2 : 1 ≤ SiftGL.cost d ^ 3 * SiftGL.cost K := by
        have hcd := GL07Proof.cost_one_le d
        have hcK := GL07Proof.cost_one_le K
        have hcd3 : 1 ≤ SiftGL.cost d ^ 3 := one_le_pow₀ hcd
        have : 0 ≤ SiftGL.cost d ^ 3 := zero_le_one.trans hcd3
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ SiftGL.cost d ^ 3 * SiftGL.cost K := mul_le_mul hcd3 hcK zero_le_one this
      exact hy80_le.trans (h1.trans (by
        calc Y / (d : ℝ) = (Y / (d : ℝ)) * 1 := (mul_one _).symm
          _ ≤ (Y / (d : ℝ)) * (SiftGL.cost d ^ 3 * SiftGL.cost K) :=
              mul_le_mul_of_nonneg_left h2 (div_nonneg hY_pos.le hd_pos_r.le)
          _ = (Y / (d : ℝ)) * SiftGL.cost d ^ 3 * SiftGL.cost K := by ring))
    have hcd3 : 0 ≤ SiftGL.cost d ^ 3 := by
      have := GL07Proof.cost_one_le d; positivity
    calc (T.card : ℝ)
        ≤ 65537 * (Y / (d : ℝ)) * SiftGL.cost d ^ 3 * SiftGL.cost K := by linarith only [hsiv, hmain, herr]
      _ ≤ 65537 * (Y / (d : ℝ)) * SiftGL.cost d ^ 3 * (Cc * Real.log L) :=
          mul_le_mul_of_nonneg_left hcostK (by positivity)
      _ = 65537 * Cc * (Y / (d : ℝ)) * SiftGL.cost d ^ 3 * Real.log L := by ring
  let S := (P ∩ A).image fun x => x % d
  have hsum_eq : (P ∩ A).card = ∑ r ∈ S, ((P ∩ A).filter fun x => x % d = r).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, S, Finset.mem_image]
      exact ⟨fun hx => ⟨x % d, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    · intro a _ b _ hab
      exact Finset.disjoint_left.mpr fun x h1 h2 =>
        hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have htot : c * Y ≤ (S.card : ℝ) * (65537 * Cc * (Y / (d : ℝ)) * SiftGL.cost d ^ 3 * Real.log L) := by
    calc c * Y ≤ ((P ∩ A).card : ℝ) := hPA
      _ = ∑ r ∈ S, (((P ∩ A).filter fun x => x % d = r).card : ℝ) := by exact_mod_cast hsum_eq
      _ ≤ ∑ _ ∈ S, (65537 * Cc * (Y / (d : ℝ)) * SiftGL.cost d ^ 3 * Real.log L) :=
          Finset.sum_le_sum fun r _ => hslice_all r
      _ = (S.card : ℝ) * (65537 * Cc * (Y / (d : ℝ)) * SiftGL.cost d ^ 3 * Real.log L) := by simp
  have hd_le : (d : ℝ) ≤ (S.card : ℝ) * SiftGL.cost d ^ 3 * (65537 * Cc / c) * Real.log L := by
    have h1 : c * (d : ℝ) ≤ (S.card : ℝ) * (65537 * Cc * SiftGL.cost d ^ 3 * Real.log L) := by
      apply le_of_mul_le_mul_right (a := Y) _ hY_pos
      have := mul_le_mul_of_nonneg_right htot hd_pos_r.le
      calc c * (d : ℝ) * Y = c * Y * (d : ℝ) := by ring
        _ ≤ (S.card : ℝ) * (65537 * Cc * (Y / (d : ℝ)) * SiftGL.cost d ^ 3 * Real.log L) * (d : ℝ) := this
        _ = (S.card : ℝ) * (65537 * Cc * SiftGL.cost d ^ 3 * Real.log L) * Y := by field_simp
    have := (le_div_iff₀ hc).mpr (by linarith only [h1] : (d : ℝ) * c ≤ (S.card : ℝ) * SiftGL.cost d ^ 3 * (65537 * Cc) * Real.log L)
    calc (d : ℝ) ≤ (S.card : ℝ) * SiftGL.cost d ^ 3 * (65537 * Cc) * Real.log L / c := this
      _ = (S.card : ℝ) * SiftGL.cost d ^ 3 * (65537 * Cc / c) * Real.log L := by ring
  have hlog_pow : Real.log L * (Real.log L) ^ ε = (Real.log L) ^ ((1 : ℝ) + ε) := by
    rw [Real.rpow_add hlogL_pos, Real.rpow_one]
  rw [← GL07Proof.cost_eq_div_totient hd, ← hlog_pow]
  have hC_le : 65537 * Cc / c ≤ (Real.log L) ^ ε := (le_max_right _ _).trans hCbig_le
  have hcd_nn : 0 ≤ SiftGL.cost d ^ 3 := by
    have := GL07Proof.cost_one_le d; positivity
  calc (d : ℝ)
      ≤ (S.card : ℝ) * SiftGL.cost d ^ 3 * (65537 * Cc / c) * Real.log L := hd_le
    _ ≤ (S.card : ℝ) * SiftGL.cost d ^ 3 * (Real.log L) ^ ε * Real.log L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le (by positivity)) hlogL_pos.le
    _ = (S.card : ℝ) * SiftGL.cost d ^ 3 * (Real.log L * (Real.log L) ^ ε) := by ring
