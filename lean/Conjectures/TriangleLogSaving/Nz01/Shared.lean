import Conjectures.TriangleLogSaving.Nf01.Aux1

/- Based on NF01 by rainbowxxx, CGandGameEngineLearner/goldbach-proofs, Apache-2.0. Modified for NZ01. -/

noncomputable section

namespace Nz01Proof

open Finset Nf01Proof
open scoped Classical

private def shared (M X : ℕ) : Finset ℕ :=
  goodSet M X ∩ goodSet M (X + 2)

/-- At most three residues are lost at p. At 2 and 3 one residue survives. -/
private def survivors (p : ℕ) : ℕ :=
  if p ≤ 3 then 1 else p - 3

/-- Taking every integer from 2 to D telescopes. Deleting nonprimes can
only decrease the loss relative to the reduced residue system. -/
private lemma shared_all_factors {D : ℕ} (hD : 3 ≤ D) :
    (∏ j ∈ Icc 2 D, (j - 1)) =
    (D - 2) * (D - 1) * ∏ j ∈ Icc 2 D, survivors j := by
  induction D, hD using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h : 2 ≤ n + 1 := by omega
    rw [prod_Icc_succ_top h, prod_Icc_succ_top h, ih]
    have hsu : survivors (n + 1) = n - 2 := by
      unfold survivors
      split <;> omega
    rw [hsu, show n + 1 - 2 = n - 1 by omega, show n + 1 - 1 = n by omega]
    ring

private lemma shared_factor_bound {D : ℕ} {S : Finset ℕ} (hD : 3 ≤ D)
    (hS : S ⊆ Icc 2 D) :
    (∏ p ∈ S, (p - 1)) ≤ (D - 2) * (D - 1) * ∏ p ∈ S, survivors p := by
  have hpos : 0 < ∏ p ∈ Icc 2 D \ S, survivors p := by
    refine prod_pos fun p _ => ?_
    unfold survivors
    split <;> omega
  have hle : (∏ p ∈ Icc 2 D \ S, survivors p) ≤ ∏ p ∈ Icc 2 D \ S, (p - 1) := by
    refine prod_le_prod fun p hp => ?_
    have hp2 := (mem_Icc.mp (mem_sdiff.mp hp).1).1
    unfold survivors
    split <;> omega
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc
    _ ≤ (∏ p ∈ Icc 2 D \ S, (p - 1)) * ∏ p ∈ S, (p - 1) :=
      Nat.mul_le_mul_right _ hle
    _ = (D - 2) * (D - 1) * ∏ p ∈ Icc 2 D, survivors p := by
      rw [prod_sdiff hS, shared_all_factors hD]
    _ = _ := by
      rw [← prod_sdiff (f := survivors) hS]
      ring

/-- Two single-target counts share the same ambient reduced residue system. -/
private lemma shared_pp {p e X : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (h2 : 2 ∣ X) (h3 : X % 3 = 1) :
    p ^ (e - 1) * survivors p ≤ (shared (p ^ e) X).card := by
  let M := p ^ e
  have hu : (goodSet M X ∪ goodSet M (X + 2)).card ≤ M.totient := by
    rw [Nat.totient_eq_card_coprime]
    refine card_le_card fun a ha => ?_
    rcases mem_union.mp ha with ha | ha
    · rw [goodSet, mem_filter] at ha
      exact mem_filter.mpr ⟨ha.1, ha.2.1.symm⟩
    · rw [goodSet, mem_filter] at ha
      exact mem_filter.mpr ⟨ha.1, ha.2.1.symm⟩
  have hsingle (c : ℕ) :
      p ^ (e - 1) * (if p ∣ c then p - 1 else p - 2) ≤ (goodSet M c).card := by
    rw [mul_ite]
    exact card_goodSet_prime_pow hp he
  have hsum : p ^ (e - 1) * (survivors p + (p - 1)) ≤
      (goodSet M X).card + (goodSet M (X + 2)).card := by
    refine le_trans ?_ (add_le_add (hsingle X) (hsingle (X + 2)))
    rw [← Nat.mul_add]
    refine Nat.mul_le_mul_left _ ?_
    unfold survivors
    have hp2 := hp.two_le
    by_cases h : p = 2
    · subst p
      have hx : 2 ∣ X + 2 := by omega
      simp [h2, hx]
    by_cases hh : p = 3
    · subst p
      have hx : 3 ∣ X + 2 := by omega
      rw [ite_eq_left hx]
      split_ifs <;> omega
    split_ifs <;> omega
  have hcard := card_union_add_card_inter (goodSet M X) (goodSet M (X + 2))
  have hphi : M.totient = p ^ (e - 1) * (p - 1) := Nat.totient_prime_pow hp he
  rw [Nat.mul_add, ← hphi] at hsum
  change p ^ (e - 1) * survivors p ≤ (goodSet M X ∩ goodSet M (X + 2)).card
  omega

private lemma mem_shared {M X a : ℕ} :
    a ∈ shared M X ↔ a < M ∧ a.Coprime M ∧
      IsUnit ((X : ZMod M) - (a : ZMod M)) ∧
      IsUnit (((X + 2 : ℕ) : ZMod M) - (a : ZMod M)) := by
  simp only [shared, mem_inter, goodSet, mem_filter, mem_range]
  tauto

private def sharedZ (M X : ℕ) [NeZero M] : Finset (ZMod M) :=
  univ.filter fun z => IsUnit z ∧ IsUnit ((X : ZMod M) - z) ∧
    IsUnit (((X + 2 : ℕ) : ZMod M) - z)

private lemma shared_eq_zmod (M X : ℕ) [NeZero M] :
    (shared M X).card = (sharedZ M X).card := by
  symm
  refine card_bij (fun z _ => z.val) ?_ ?_ ?_
  · intro z hz
    simp only [sharedZ, mem_filter, mem_univ, true_and] at hz
    rw [mem_shared, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact ⟨ZMod.val_lt z, hz⟩
  · exact fun x _ y _ h => ZMod.val_injective M h
  · intro a ha
    rw [mem_shared] at ha
    refine ⟨(a : ZMod M), ?_, ZMod.val_natCast_of_lt ha.1⟩
    simp only [sharedZ, mem_filter, mem_univ, true_and]
    exact ⟨(ZMod.isUnit_iff_coprime a M).mpr ha.2.1, ha.2.2⟩

private lemma shared_mul {m n X : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    (shared (m * n) X).card = (shared m X).card * (shared n X).card := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  rw [shared_eq_zmod (m * n) X, shared_eq_zmod m X, shared_eq_zmod n X,
    ← card_product]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hc
  have hunit (w : ZMod (m * n)) : IsUnit w ↔ IsUnit (e w) := by
    refine ⟨fun h => e.toRingHom.isUnit_map h, fun h => ?_⟩
    have h' : IsUnit (e.symm (e w)) := e.symm.toRingHom.isUnit_map h
    rwa [e.symm_apply_apply] at h'
  have hmem (z : ZMod (m * n)) :
      z ∈ sharedZ (m * n) X ↔ e z ∈ sharedZ m X ×ˢ sharedZ n X := by
    rw [mem_product]
    simp only [sharedZ, mem_filter, mem_univ, true_and, hunit, map_sub, map_natCast,
      Prod.isUnit_iff]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩, f, g⟩
      exact ⟨⟨a, c, f⟩, b, d, g⟩
    · rintro ⟨⟨a, c, f⟩, b, d, g⟩
      exact ⟨⟨a, b⟩, ⟨c, d⟩, f, g⟩
  refine card_bij (fun z _ => e z) (fun z hz => (hmem z).mp hz)
    (fun z _ w _ h => e.injective h) ?_
  intro y hy
  refine ⟨e.symm y, (hmem _).mpr ?_, e.apply_symm_apply y⟩
  rwa [e.apply_symm_apply]

private lemma shared_prod (M X : ℕ) (hM : 0 < M) :
    (shared M X).card = ∏ p ∈ M.primeFactors, (shared (p ^ (M.factorization p)) X).card := by
  have hm : M = ∏ p ∈ M.primeFactors, p ^ (M.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hM.ne').symm
  suffices ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (shared (∏ p ∈ S, p ^ (M.factorization p)) X).card =
      ∏ p ∈ S, (shared (p ^ (M.factorization p)) X).card by
    conv_lhs => rw [hm]
    exact this M.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    rw [prod_empty, prod_empty]
    have h : shared 1 X = {0} := by
      ext a
      rw [mem_shared, mem_singleton]
      constructor
      · intro ha
        omega
      · rintro rfl
        exact ⟨by decide, Nat.coprime_one_right 0,
          isUnit_of_subsingleton _, isUnit_of_subsingleton _⟩
    rw [h, card_singleton]
  | insert p s hp ih =>
    intro hpr
    rw [prod_insert hp, prod_insert hp]
    have hpp := hpr p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hpr q (mem_insert_of_mem hq)
    have h1 : 0 < p ^ (M.factorization p) := pow_pos hpp.pos _
    have h2 : 0 < ∏ q ∈ s, q ^ (M.factorization q) :=
      prod_pos fun q hq => pow_pos (hs q hq).pos _
    have hc : (p ^ (M.factorization p)).Coprime (∏ q ∈ s, q ^ (M.factorization q)) := by
      refine Nat.Coprime.prod_right fun q hq => Nat.Coprime.pow _ _ ?_
      exact (Nat.coprime_primes hpp (hs q hq)).mpr (fun h => hp (h ▸ hq))
    rw [shared_mul h1 h2 hc, ih hs]

private lemma shared_totient_bound {D X : ℕ} (hD : 3 ≤ D)
    (h2 : 2 ∣ X) (h3 : X % 3 = 1) :
    (Nat.lcmUpto D).totient ≤ (D - 2) * (D - 1) * (shared (Nat.lcmUpto D) X).card := by
  set M := Nat.lcmUpto D
  have hM : 0 < M := Nat.lcmUpto_pos D
  have hsub : M.primeFactors ⊆ Icc 2 D := by
    rw [Nat.primeFactors_lcmUpto]
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le, Nat.le_of_mem_primesLE hp⟩
  have hphi : M.totient = ∏ p ∈ M.primeFactors, (p ^ (M.factorization p - 1) * (p - 1)) :=
    Nat.totient_eq_prod_factorization hM.ne'
  have hbound : (∏ p ∈ M.primeFactors, (p ^ (M.factorization p - 1) * survivors p)) ≤
      (shared M X).card := by
    rw [shared_prod M X hM]
    refine prod_le_prod fun p hp => shared_pp (Nat.prime_of_mem_primeFactors hp) ?_ h2 h3
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization M ▸ hp))
  rw [prod_mul_distrib] at hbound
  rw [hphi, prod_mul_distrib]
  calc
    _ ≤ (∏ p ∈ M.primeFactors, p ^ (M.factorization p - 1)) *
        ((D - 2) * (D - 1) * ∏ p ∈ M.primeFactors, survivors p) :=
      Nat.mul_le_mul_left _ (shared_factor_bound hD hsub)
    _ = (D - 2) * (D - 1) * ((∏ p ∈ M.primeFactors, p ^ (M.factorization p - 1)) *
        (∏ p ∈ M.primeFactors, survivors p)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hbound

/-- For each compatible target pair, the common classes constitute at least
a fraction D⁻³ of the reduced residue system. -/
lemma shared_lower {D X : ℕ} (hD : 5 ≤ D) (h2 : 2 ∣ X) (h3 : X % 3 = 1) :
    ((Nat.lcmUpto D).totient : ℝ) / (D : ℝ)^3 ≤
      (((goodSet (Nat.lcmUpto D) X ∩ goodSet (Nat.lcmUpto D) (X+2)).card : ℕ) : ℝ) := by
  have hD0 : 0 < D := by omega
  have hle : (D - 2) * (D - 1) ≤ D ^ 3 := by
    calc
      _ ≤ D * D := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ D * D * D := Nat.le_mul_of_pos_right _ hD0
      _ = D ^ 3 := by ring
  have hnat : (Nat.lcmUpto D).totient ≤ D ^ 3 * (shared (Nat.lcmUpto D) X).card :=
    (shared_totient_bound (by omega : 3 ≤ D) h2 h3).trans (Nat.mul_le_mul_right _ hle)
  rw [div_le_iff₀ (by positivity), mul_comm]
  unfold shared at hnat
  exact_mod_cast hnat

end Nz01Proof

end
