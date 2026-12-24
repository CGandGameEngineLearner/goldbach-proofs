import Conjectures.ArxivProblems.HoweOrderTwo.Part004
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Group.Pi.Units

/-
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- Adapted from BPSW.NegFifteenFullNeighbours in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.NegFifteenFullNeighbours

def SelfridgeStatement : Prop :=
  ∀ p : ℕ, Odd p → (Nat.ModEq 5 p 2 ∨ Nat.ModEq 5 p 3) →
    Nat.ModEq p (2 ^ (p - 1)) 1 → Nat.ModEq p (p + 1).fib 0 → p.Prime

def Residues (n : ℕ) : Prop :=
  n % 8 = 5 ∧ n % 3 = 1 ∧ n % 5 = 3 ∧ n % 7 = 1 ∧ n % 11 = 1 ∧ n % 13 = 1

private theorem odd_of_five_mod_eight {n : ℕ} (h8 : n % 8 = 5) : Odd n :=
  Nat.odd_iff.mpr (by omega)

private theorem jacobi_five_neg_one {p : ℕ} (hp4 : p % 4 = 1) (hp5 : p % 5 = 3) :
    jacobiSym (5 : ℤ) p = -1 := by
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  have hrec := jacobiSym.quadratic_reciprocity_one_mod_four
    (a := 5) (b := p) (by decide : 5 % 4 = 1) hpOdd
  change jacobiSym ((5 : ℕ) : ℤ) p = -1
  rw [hrec]
  have hmod : jacobiSym (p : ℤ) 5 = jacobiSym ((3 : ℕ) : ℤ) 5 := by
    rw [jacobiSym.mod_left (p : ℤ) 5]
    congr 1
    exact_mod_cast hp5
  rw [hmod]
  norm_num

private theorem fib_succ_dvd_of_residues {p : ℕ} (hp : p.Prime) (h : Residues p) :
    p ∣ Nat.fib (p + 1) := by
  have hp4 : p % 4 = 1 := by have := h.1; omega
  have hhalf := BPSW.InertPrimeResidual.inert_prime_fibonacci_half_successor
    hp hp4 (jacobi_five_neg_one hp4 h.2.2.1)
  have h2dvd : (p + 1) / 2 ∣ p + 1 := ⟨2, by omega⟩
  exact hhalf.trans (Nat.fib_dvd _ _ h2dvd)

private theorem dvd_of_distinct_primes {N a : ℕ} (hSq : Squarefree N)
    (hAll : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ a) : N ∣ a := by
  rw [← Nat.prod_primeFactors_of_squarefree hSq]
  have hPrimes : ∀ p ∈ N.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hAux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∀ p ∈ s, p ∣ a) → (∏ p ∈ s, p) ∣ a := by
    intro s
    induction s using Finset.induction_on with
    | empty => intros; simp
    | @insert p s hp ih =>
      intro hs ha
      rw [Finset.prod_insert hp]
      have hpP := hs p (Finset.mem_insert_self p s)
      have hcop : p.Coprime (∏ q ∈ s, q) :=
        Nat.coprime_prod_right_iff.mpr fun q hq =>
          (Nat.coprime_primes hpP (hs q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hp (heq ▸ hq))
      exact hcop.mul_dvd_of_dvd_of_dvd (ha p (Finset.mem_insert_self p s))
        (ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
            (fun q hq => ha q (Finset.mem_insert_of_mem hq)))
  exact hAux N.primeFactors hPrimes (fun p hp =>
    hAll p (hPrimes p hp) (Nat.dvd_of_mem_primeFactors hp))

private theorem modEq_pow_two_of_full_neighbours {N : ℕ}
    (hSq : Squarefree N) (_hN : Residues N)
    (hPrime : ∀ p : ℕ, p.Prime → p ∣ N → Residues p)
    (hPred : ∀ p : ℕ, p.Prime → p ∣ N → p - 1 ∣ N - 1) :
    Nat.ModEq N (2 ^ (N - 1)) 1 := by
  have h1 : 1 ≤ 2 ^ (N - 1) := Nat.one_le_pow _ _ (by decide)
  refine ((Nat.modEq_iff_dvd' h1).mpr ?_).symm
  apply dvd_of_distinct_primes hSq
  intro p hp hpN
  have hpRes := hPrime p hp hpN
  have hp2 : p ≠ 2 := by have := hpRes.1; omega
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
  have hflt : Nat.ModEq p (2 ^ (p - 1)) 1 := Nat.ModEq.pow_card_sub_one_eq_one hp (by
    exact hcop.coprime_dvd_left dvd_rfl)
  obtain ⟨k, hk⟩ := hPred p hp hpN
  have hpow : Nat.ModEq p (2 ^ (N - 1)) 1 := by
    rw [hk, pow_mul]
    simpa only [one_pow] using hflt.pow k
  exact (Nat.modEq_iff_dvd' h1).mp hpow.symm

private theorem modEq_fib_of_full_neighbours {N : ℕ}
    (hSq : Squarefree N)
    (hPrime : ∀ p : ℕ, p.Prime → p ∣ N → Residues p)
    (hSucc : ∀ p : ℕ, p.Prime → p ∣ N → p + 1 ∣ N + 1) :
    Nat.ModEq N (N + 1).fib 0 := by
  apply Nat.modEq_zero_iff_dvd.mpr
  apply dvd_of_distinct_primes hSq
  intro p hp hpN
  exact (fib_succ_dvd_of_residues hp (hPrime p hp hpN)).trans
    (Nat.fib_dvd _ _ (hSucc p hp hpN))

structure FullNeighbourWitness (N : ℕ) : Prop where
  not_prime : ¬ N.Prime
  squarefree : Squarefree N
  residues : Residues N
  prime_residues : ∀ p : ℕ, p.Prime → p ∣ N → Residues p
  predecessors : ∀ p : ℕ, p.Prime → p ∣ N → p - 1 ∣ N - 1
  successors : ∀ p : ℕ, p.Prime → p ∣ N → p + 1 ∣ N + 1

theorem selfridge_counterexample_of_full_neighbours {N : ℕ} (hN : FullNeighbourWitness N) :
    Odd N ∧ (Nat.ModEq 5 N 2 ∨ Nat.ModEq 5 N 3) ∧
      Nat.ModEq N (2 ^ (N - 1)) 1 ∧ Nat.ModEq N (N + 1).fib 0 ∧ ¬ N.Prime := by
  refine ⟨odd_of_five_mod_eight hN.residues.1, Or.inr hN.residues.2.2.1,
    modEq_pow_two_of_full_neighbours hN.squarefree hN.residues hN.prime_residues hN.predecessors,
    modEq_fib_of_full_neighbours hN.squarefree hN.prime_residues hN.successors,
    hN.not_prime⟩

theorem not_correct_ss_ww_of_exists_full_neighbours (hExists : ∃ N, FullNeighbourWitness N) :
    ¬ SelfridgeStatement ∧ ¬ SelfridgeStatement := by
  obtain ⟨N, hN⟩ := hExists
  obtain ⟨hOdd, h5, h2, hF, hNP⟩ := selfridge_counterexample_of_full_neighbours hN
  exact ⟨fun h => hNP (h N hOdd h5 h2 hF), fun h => hNP (h N hOdd h5 h2 hF)⟩

end BPSW.NegFifteenFullNeighbours
end

/- Adapted from BPSW.NegFifteenProduct in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.NegFifteenProduct

open scoped BigOperators
open BPSW.NegFifteenFullNeighbours

def candidate (A B : Finset ℕ) : ℕ := ∏ p ∈ A ∪ B, p

structure OldConditions (p t d Q : ℕ) : Prop where
  pred_dvd : p - 1 ∣ d
  pred_mod : t ≡ 1 [MOD p - 1]
  succ_split : ∃ M R : ℕ, p + 1 = M * R ∧ M ∣ d ∧ R ∣ Q ∧
    M.Coprime R ∧ M ∣ t + 1

def AuxiliaryConditions (S : Finset ℕ) (p t d : ℕ) : Prop :=
  ∃ M R : ℕ, p ^ 2 - 1 = M * R ∧ M.Coprime R ∧ M ∣ d ∧
    t ≡ p [MOD M] ∧ (∏ r ∈ S.erase p, r) ≡ 1 [MOD R]

structure ProductWitness (A B : Finset ℕ) (t d Q : ℕ) : Prop where
  disjoint : Disjoint A B
  two_le_card : 2 ≤ (A ∪ B).card
  primes : ∀ p ∈ A ∪ B, p.Prime ∧ 13 < p ∧ Residues p
  modulus_dvd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d
  target_residues : Residues t
  target_mod : candidate A B ≡ t [MOD d]
  residual_dvd : Q ∣ candidate A B + 1
  old : ∀ p ∈ A, OldConditions p t d Q
  auxiliary : ∀ p ∈ B, AuxiliaryConditions (A ∪ B) p t d

private theorem residues_of_target {N t d : ℕ}
    (hMod : N ≡ t [MOD d]) (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d)
    (ht : Residues t) : Residues N := by
  have hResidue (r : ℕ) (hr : r ∣ 8 * 3 * 5 * 7 * 11 * 13) :
      N % r = t % r := hMod.of_dvd (hr.trans hd)
  exact ⟨(hResidue 8 (by decide)).trans ht.1,
    (hResidue 3 (by decide)).trans ht.2.1,
    (hResidue 5 (by decide)).trans ht.2.2.1,
    (hResidue 7 (by decide)).trans ht.2.2.2.1,
    (hResidue 11 (by decide)).trans ht.2.2.2.2.1,
    (hResidue 13 (by decide)).trans ht.2.2.2.2.2⟩

theorem old_neighbours {N p t d Q : ℕ}
    (hN : 1 ≤ N) (hMod : N ≡ t [MOD d]) (hQ : Q ∣ N + 1)
    (hOld : OldConditions p t d Q) : p - 1 ∣ N - 1 ∧ p + 1 ∣ N + 1 := by
  have hPred := (hMod.of_dvd hOld.pred_dvd).trans hOld.pred_mod
  obtain ⟨M, R, hSplit, hMd, hRQ, hCop, hMt⟩ := hOld.succ_split
  have hAdd := (hMod.of_dvd hMd).add_right 1
  have hMN : M ∣ N + 1 :=
    Nat.modEq_zero_iff_dvd.mp (hAdd.trans (Nat.modEq_zero_iff_dvd.mpr hMt))
  refine ⟨(Nat.modEq_iff_dvd' hN).mp hPred.symm, ?_⟩
  rw [hSplit]
  exact hCop.mul_dvd_of_dvd_of_dvd hMN (hRQ.trans hQ)

theorem auxiliary_product_modEq_square_sub_one {S : Finset ℕ} {p t d : ℕ}
    (hp : p ∈ S) (hMod : (∏ r ∈ S, r) ≡ t [MOD d])
    (hAux : AuxiliaryConditions S p t d) :
    (∏ r ∈ S, r) ≡ p [MOD p ^ 2 - 1] := by
  obtain ⟨M, R, hSplit, hCop, hMd, ht, hRest⟩ := hAux
  have hModM := (hMod.of_dvd hMd).trans ht
  have hProduct : (∏ r ∈ S.erase p, r) * p = ∏ r ∈ S, r :=
    Finset.prod_erase_mul S (fun r => r) hp
  have hModR : (∏ r ∈ S, r) ≡ p [MOD R] := by
    simpa only [hProduct, one_mul] using hRest.mul_right p
  simpa only [hCop.lcm_eq_mul, ← hSplit] using Nat.mod_lcm hModM hModR

private theorem neighbours_of_square_modEq {N p : ℕ}
    (hN : 1 ≤ N) (hp : 1 ≤ p) (hMod : N ≡ p [MOD p ^ 2 - 1]) :
    p - 1 ∣ N - 1 ∧ p + 1 ∣ N + 1 := by
  have hFactor : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    apply Nat.sub_eq_of_eq_add
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_sub_cancel_left]
    ring
  have hPred : p - 1 ∣ p ^ 2 - 1 := hFactor ▸ dvd_mul_right (p - 1) (p + 1)
  have hSucc : p + 1 ∣ p ^ 2 - 1 := hFactor ▸ dvd_mul_left (p + 1) (p - 1)
  have hpPred : 1 ≡ p [MOD p - 1] := (Nat.modEq_iff_dvd' hp).mpr dvd_rfl
  have hpSucc : p + 1 ≡ 0 [MOD p + 1] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  exact ⟨(Nat.modEq_iff_dvd' hN).mp (hpPred.trans (hMod.of_dvd hPred).symm),
    Nat.modEq_zero_iff_dvd.mp (((hMod.of_dvd hSucc).add_right 1).trans hpSucc)⟩

private theorem prime_dvd_product_iff {S : Finset ℕ}
    (hPrime : ∀ r ∈ S, Nat.Prime r) {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ r ∈ S, r) ↔ p ∈ S := by
  constructor
  · intro hd
    obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp hd
    exact (Nat.prime_dvd_prime_iff_eq hp (hPrime r hr)).mp hpr ▸ hr
  · exact fun h => Finset.dvd_prod_of_mem (fun r : ℕ => r) h

private theorem squarefree_product {S : Finset ℕ} (hPrime : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hpPrime := hPrime p (Finset.mem_insert_self p S)
    have hSPrime (q : ℕ) (hq : q ∈ S) := hPrime q (Finset.mem_insert_of_mem hq)
    have hCoprime : p.Coprime (∏ q ∈ S, q) :=
      hpPrime.coprime_iff_not_dvd.mpr (fun hd =>
        hp ((prime_dvd_product_iff hSPrime hpPrime).mp hd))
    rw [Finset.prod_insert hp]
    exact (Nat.squarefree_mul hCoprime).mpr ⟨hpPrime.squarefree, ih hSPrime⟩

theorem fullNeighbourWitness_of_product {A B : Finset ℕ} {t d Q : ℕ}
    (h : ProductWitness A B t d Q) : FullNeighbourWitness (candidate A B) := by
  have hPrime (p : ℕ) (hp : p ∈ A ∪ B) := (h.primes p hp).1
  have hPrimeDvd {p : ℕ} (hp : p.Prime) :
      p ∣ candidate A B ↔ p ∈ A ∪ B := prime_dvd_product_iff hPrime hp
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp
    (lt_of_lt_of_le (by decide : 1 < 2) h.two_le_card)
  have hNpos : 1 ≤ candidate A B := Nat.one_le_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr (fun r hr => (hPrime r hr).ne_zero))
  have hNeighbours (r : ℕ) (hr : r ∈ A ∪ B) :
      r - 1 ∣ candidate A B - 1 ∧ r + 1 ∣ candidate A B + 1 := by
    rcases Finset.mem_union.mp hr with hrA | hrB
    · exact old_neighbours hNpos h.target_mod h.residual_dvd (h.old r hrA)
    · exact neighbours_of_square_modEq hNpos (hPrime r hr).one_le
        (auxiliary_product_modEq_square_sub_one hr h.target_mod (h.auxiliary r hrB))
  refine ⟨?_, squarefree_product hPrime,
    residues_of_target h.target_mod h.modulus_dvd h.target_residues,
    fun r hr hd => (h.primes r ((hPrimeDvd hr).mp hd)).2.2,
    fun r hr hd => (hNeighbours r ((hPrimeDvd hr).mp hd)).1,
    fun r hr hd => (hNeighbours r ((hPrimeDvd hr).mp hd)).2⟩
  intro hNPrime
  have hEqp := (Nat.prime_dvd_prime_iff_eq (hPrime p hp) hNPrime).mp
    ((hPrimeDvd (hPrime p hp)).mpr hp)
  have hEqq := (Nat.prime_dvd_prime_iff_eq (hPrime q hq) hNPrime).mp
    ((hPrimeDvd (hPrime q hq)).mpr hq)
  exact hpq (hEqp.trans hEqq.symm)

theorem not_correct_ss_of_exists_product
    (hExists : ∃ A B : Finset ℕ, ∃ t d Q : ℕ, ProductWitness A B t d Q) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement := by
  obtain ⟨A, B, t, d, Q, h⟩ := hExists
  exact (not_correct_ss_ww_of_exists_full_neighbours
    ⟨candidate A B, fullNeighbourWitness_of_product h⟩).1

end BPSW.NegFifteenProduct
end

/- Adapted from BPSW.NegFifteenSingle in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.NegFifteenSingle

open NegFifteenProduct NegFifteenFullNeighbours

theorem paid_one {a P t d M e : ℕ} (ht : a * P ≡ t [MOD d])
    (ht2 : ∀ M : ℕ, M ∣ d → Nat.Coprime 5 M → t ^ 2 ≡ 1 [MOD M])
    (hM5 : Nat.Coprime 5 M) (he : Odd e) (hP : P ^ e ≡ 1 [MOD d])
    (hM : M ∣ d) (ha : a ^ 2 ≡ 1 [MOD M]) : P ≡ 1 [MOD M] := by
  have hh : (a * P) ^ 2 ≡ 1 [MOD M] := ((ht.of_dvd hM).pow 2).trans (ht2 M hM hM5)
  rw [mul_pow] at hh
  have h2 : P ^ 2 ≡ 1 [MOD M] := by
    simpa only [one_mul] using (ha.mul_right (P ^ 2)).symm.trans hh
  obtain ⟨i, rfl⟩ := he
  rw [pow_succ, pow_mul] at hP
  simpa only [one_pow, one_mul] using
    ((h2.pow i).mul_right P).symm.trans (hP.of_dvd hM)

theorem shared_one {a P J Q : ℕ} (hQ : Q ∣ a * P + 1)
    (hJ : J ∣ Q) (ha : J ∣ a + 1) : P ≡ 1 [MOD J] := by
  have h₁ : a * P + P ≡ 0 [MOD J] := by
    simpa only [add_mul, one_mul, zero_mul] using
      (Nat.modEq_zero_iff_dvd.mpr ha).mul_right P
  have h₂ : a * P + 1 ≡ 0 [MOD J] := Nat.modEq_zero_iff_dvd.mpr (hJ.trans hQ)
  exact Nat.ModEq.add_left_cancel' _ (h₁.trans h₂.symm)

theorem rest_one {a P t d Q M J R e : ℕ} (ha : 1 ≤ a) (ha5 : a % 5 = 3)
    (ht : a * P ≡ t [MOD d])
    (ht2 : ∀ M : ℕ, M ∣ d → Nat.Coprime 5 M → t ^ 2 ≡ 1 [MOD M])
    (he : Odd e) (hP : P ^ e ≡ 1 [MOD d]) (hQ : Q ∣ a * P + 1)
    (hs : a ^ 2 - 1 = M * J * R) (hc : M.Coprime J) (hc' : (M * J).Coprime R)
    (hM : M ∣ d) (hJ : J ∣ Q) (hj : J ∣ a + 1) (hr : P ≡ 1 [MOD R]) :
    P ≡ 1 [MOD a ^ 2 - 1] := by
  have hM5 : Nat.Coprime 5 M := by
    refine (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun h5 => ?_
    have hdiv : 5 ∣ a ^ 2 - 1 := h5.trans (hs ▸ (dvd_mul_right M J).trans (dvd_mul_right _ _))
    have hmod : (a ^ 2 - 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd hdiv
    have hsq : a ^ 2 % 5 = 4 := by
      rw [Nat.pow_mod, ha5]
    have hge : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha
    omega
  have ha2 : a ^ 2 ≡ 1 [MOD M] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 a ha)).mpr
    rw [hs]
    exact (dvd_mul_right M J).trans (dvd_mul_right _ _)
  have hpaid := paid_one ht ht2 hM5 he hP hM ha2
  have hshared := shared_one hQ hJ hj
  have hb := Nat.mod_lcm hpaid hshared
  rw [hc.lcm_eq_mul] at hb
  simpa only [hc'.lcm_eq_mul, ← hs] using Nat.mod_lcm hb hr

theorem witness {A : Finset ℕ} {a t d Q M J R e : ℕ} (hA : A.Nonempty)
    (hout : a ∉ A) (ha : a.Prime ∧ 13 < a ∧ Residues a)
    (hp : ∀ p ∈ A, p.Prime ∧ 13 < p ∧ Residues p)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (htarget : Residues t)
    (ht : a * (∏ p ∈ A, p) ≡ t [MOD d]) (ht2 : ∀ M : ℕ, M ∣ d → Nat.Coprime 5 M → t ^ 2 ≡ 1 [MOD M])
    (he : Odd e) (hP : (∏ p ∈ A, p) ^ e ≡ 1 [MOD d])
    (hQ : Q ∣ a * (∏ p ∈ A, p) + 1)
    (hOld : ∀ p ∈ A, OldConditions p t d Q)
    (hs : a ^ 2 - 1 = M * J * R) (hc : M.Coprime J) (hc' : (M * J).Coprime R)
    (hM : M ∣ d) (hJ : J ∣ Q) (hj : J ∣ a + 1) (hr : (∏ p ∈ A, p) ≡ 1 [MOD R]) :
    ProductWitness A {a} t d Q := by
  have hset : A ∪ {a} = insert a A := by ext; simp
  have hprod : candidate A {a} = a * (∏ p ∈ A, p) := by
    rw [candidate, hset, Finset.prod_insert hout]
  refine ⟨by simpa using hout, ?_, ?_, hd, htarget, hprod.symm ▸ ht, ?_, hOld, ?_⟩
  · rw [hset, Finset.card_insert_of_notMem hout]
    exact Nat.succ_le_succ (Finset.card_pos.mpr hA)
  · intro p h
    rcases Finset.mem_union.mp h with h | h
    · exact hp p h
    · exact (Finset.mem_singleton.mp h).symm ▸ ha
  · rwa [hprod]
  · intro p h
    obtain rfl := Finset.mem_singleton.mp h
    refine ⟨1, p ^ 2 - 1, (one_mul _).symm, Nat.coprime_one_left _, one_dvd _,
      by rw [Nat.ModEq, Nat.mod_one, Nat.mod_one], ?_⟩
    rw [hset, Finset.erase_insert hout]
    exact rest_one ha.1.one_le ha.2.2.2.2.1 ht ht2 he hP hQ hs hc hc' hM hJ hj hr

end BPSW.NegFifteenSingle
end

/- Adapted from BPSW.NegFifteenPhysical in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.NegFifteenPhysical

open NegFifteenProduct NegFifteenFullNeighbours

abbrev V (d Q R : ℕ) := (ZMod d)ˣ × (ZMod Q)ˣ × (ZMod R)ˣ

private theorem projected_product {K : Type*} [CommMonoid K] {m : ℕ}
    (A : Finset ℕ) (u : ℕ → K) (y : K) (f : K →* ZMod m)
    (hu : ∀ p ∈ A, f (u p) = (p : ZMod m))
    (hHit : ∏ p ∈ A, u p = y) :
    f y = (((∏ p ∈ A, p) : ℕ) : ZMod m) := by
  rw [← hHit, map_prod, Nat.cast_prod]
  exact Finset.prod_congr rfl hu

theorem projections_of_hit {A : Finset ℕ} {d Q R : ℕ}
    (u : ℕ → V d Q R) (y : V d Q R)
    (hu : ∀ p ∈ A, (↑((u p).1) : ZMod d) = (p : ZMod d) ∧
      (↑((u p).2.1) : ZMod Q) = (p : ZMod Q) ∧
      (↑((u p).2.2) : ZMod R) = (p : ZMod R))
    (hHit : ∏ p ∈ A, u p = y) :
    (↑y.1 : ZMod d) = (((∏ p ∈ A, p) : ℕ) : ZMod d) ∧
    (↑y.2.1 : ZMod Q) = (((∏ p ∈ A, p) : ℕ) : ZMod Q) ∧
    (↑y.2.2 : ZMod R) = (((∏ p ∈ A, p) : ℕ) : ZMod R) := by
  let fd : V d Q R →* ZMod d :=
    (Units.coeHom (ZMod d)).comp (MonoidHom.fst _ _)
  let fQ : V d Q R →* ZMod Q :=
    ((Units.coeHom (ZMod Q)).comp (MonoidHom.fst _ _)).comp (MonoidHom.snd _ _)
  let fR : V d Q R →* ZMod R :=
    ((Units.coeHom (ZMod R)).comp (MonoidHom.snd _ _)).comp (MonoidHom.snd _ _)
  exact ⟨projected_product A u y fd (fun p hp => (hu p hp).1) hHit,
    projected_product A u y fQ (fun p hp => (hu p hp).2.1) hHit,
    projected_product A u y fR (fun p hp => (hu p hp).2.2) hHit⟩

theorem integer_conditions_of_hit {A : Finset ℕ} {a t d Q R e : ℕ}
    (u : ℕ → V d Q R) (y : V d Q R)
    (hu : ∀ p ∈ A, (↑((u p).1) : ZMod d) = (p : ZMod d) ∧
      (↑((u p).2.1) : ZMod Q) = (p : ZMod Q) ∧
      (↑((u p).2.2) : ZMod R) = (p : ZMod R))
    (hHit : ∏ p ∈ A, u p = y)
    (hOrder : (↑y.1 : ZMod d) ^ e = 1)
    (hPaid : (a : ZMod d) * (↑y.1 : ZMod d) = (t : ZMod d))
    (hSuccessor : (a : ZMod Q) * (↑y.2.1 : ZMod Q) + 1 = 0)
    (hRough : y.2.2 = 1) :
    (a * (∏ p ∈ A, p) ≡ t [MOD d]) ∧
    ((∏ p ∈ A, p) ^ e ≡ 1 [MOD d]) ∧
    Q ∣ a * (∏ p ∈ A, p) + 1 ∧
    ((∏ p ∈ A, p) ≡ 1 [MOD R]) := by
  obtain ⟨hd, hQ, hR⟩ := projections_of_hit u y hu hHit
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_mul, ← hd] using hPaid
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow, Nat.cast_one, ← hd] using hOrder
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ← hQ] using hSuccessor
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [Nat.cast_one, ← hR, hRough, Units.val_one]

theorem witness_of_hit {A : Finset ℕ} {a t d Q M J R e : ℕ}
    (u : ℕ → V d Q R) (y : V d Q R)
    (hu : ∀ p ∈ A, (↑((u p).1) : ZMod d) = (p : ZMod d) ∧
      (↑((u p).2.1) : ZMod Q) = (p : ZMod Q) ∧
      (↑((u p).2.2) : ZMod R) = (p : ZMod R))
    (hHit : ∏ p ∈ A, u p = y)
    (hOrder : (↑y.1 : ZMod d) ^ e = 1)
    (hPaid : (a : ZMod d) * (↑y.1 : ZMod d) = (t : ZMod d))
    (hSuccessor : (a : ZMod Q) * (↑y.2.1 : ZMod Q) + 1 = 0)
    (hRough : y.2.2 = 1)
    (hA : A.Nonempty) (hout : a ∉ A) (ha : a.Prime ∧ 13 < a ∧ Residues a)
    (hp : ∀ p ∈ A, p.Prime ∧ 13 < p ∧ Residues p)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (htarget : Residues t)
    (ht2 : ∀ M : ℕ, M ∣ d → Nat.Coprime 5 M → t ^ 2 ≡ 1 [MOD M]) (he : Odd e)
    (hOld : ∀ p ∈ A, OldConditions p t d Q)
    (hs : a ^ 2 - 1 = M * J * R) (hc : M.Coprime J) (hc' : (M * J).Coprime R)
    (hM : M ∣ d) (hJ : J ∣ Q) (hj : J ∣ a + 1) :
    ProductWitness A {a} t d Q := by
  obtain ⟨ht, hP, hQ, hr⟩ :=
    integer_conditions_of_hit u y hu hHit hOrder hPaid hSuccessor hRough
  exact NegFifteenSingle.witness hA hout ha hp hd htarget ht ht2 he hP hQ hOld
    hs hc hc' hM hJ hj hr

end BPSW.NegFifteenPhysical
end

/- Adapted from BPSW.NegFifteenTrial in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.NegFifteenTrial

open NegFifteenPhysical NegFifteenProduct NegFifteenFullNeighbours OldHit OldPower OldQuotient

def rough (d Q R : ℕ) : (ZMod R)ˣ →* V d Q R where
  toFun x := (1, 1, x)
  map_one' := rfl
  map_mul' x y := by simp

def paidIn (d Q R : ℕ) : (ZMod d)ˣ →* V d Q R where
  toFun x := (x, 1, 1)
  map_one' := rfl
  map_mul' x y := by simp

def labelIn (d Q R : ℕ) : (ZMod Q)ˣ →* V d Q R where
  toFun x := (1, x, 1)
  map_one' := rfl
  map_mul' x y := by simp

theorem decompose {d Q R : ℕ} (χ : AddChar (Additive (V d Q R)) ℂ) (x : V d Q R) :
    χ (Additive.ofMul x) =
      pull (paidIn d Q R) χ (Additive.ofMul x.1) *
      pull (labelIn d Q R) χ (Additive.ofMul x.2.1) *
      pull (rough d Q R) χ (Additive.ofMul x.2.2) := by
  have he : x = paidIn d Q R x.1 * labelIn d Q R x.2.1 * rough d Q R x.2.2 := by
    ext <;> simp [paidIn, labelIn, rough]
  calc
    _ = χ (Additive.ofMul (paidIn d Q R x.1) + Additive.ofMul (labelIn d Q R x.2.1) +
        Additive.ofMul (rough d Q R x.2.2)) :=
      congrArg (fun z => χ (Additive.ofMul z)) he
    _ = _ := by rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; rfl

variable {G : Type} [CommGroup G] [Fintype G]

structure Trial (B : Finset ℕ) (b : ℕ → G) (C : G)
    (t d Q a R : ℕ) (H : Type) [CommGroup H] where
  π : V d Q R →* G × H
  onto : Function.Surjective π
  u : ℕ → V d Q R
  y : V d Q R
  agree : ∀ i ∈ B, (π (u i)).1 = b i
  target : π y = (C, 1)
  lift : ∀ i ∈ B, ((u i).1 : ZMod d) = i ∧
    ((u i).2.1 : ZMod Q) = i ∧ ((u i).2.2 : ZMod R) = i
  order : ∃ e : ℕ, Odd e ∧ (y.1 : ZMod d) ^ e = 1
  paid : (a : ZMod d) * (y.1 : ZMod d) = t
  successor : (a : ZMod Q) * (y.2.1 : ZMod Q) + 1 = 0
  last : y.2.2 = 1
  outside : a ∉ B
  prime : a.Prime ∧ 13 < a ∧ Residues a
  split : ∃ M J : ℕ, a ^ 2 - 1 = M * J * R ∧ M.Coprime J ∧ (M * J).Coprime R ∧
    M ∣ d ∧ J ∣ Q ∧ J ∣ a + 1

theorem witness_or_rough (B : Finset ℕ) (b : ℕ → G) (t d Q : ℕ)
    [NeZero d] [NeZero Q]
    (hB : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ Residues i)
    (hOld : ∀ i ∈ B, OldConditions i t d Q)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (ht : Residues t) (ht2 : ∀ M : ℕ, M ∣ d → Nat.Coprime 5 M → t ^ 2 ≡ 1 [MOD M])
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ)
    {q : ℝ} (heq : q = 1 - (1-p)^L) (hq : 0 < q) (hq1 : q < 1) :
    ∃ (g : G) (t₀ : ℕ), (∃ J ⊆ B, (∏ i ∈ J, b i) = g) ∧ 2 ^ t₀ ≤ Fintype.card G ∧
      ∀ (a R : ℕ) [NeZero R] (H : Type) [CommGroup H] [Fintype H]
        (w : Trial B b (g^L) t d Q a R H) (D e : ℝ) (E M : ℕ) (K : Set (V d Q R)),
        0 < D → (B.card : ℝ) * (2*p*Fintype.card H) ≤ D / 4 →
        (L : ℝ) * D * (2*p*Fintype.card H) ≤ 1 / 4 → (∀ h : H, h ^ L = 1) →
        (Fintype.card (V d Q R) : ℝ) *
          ((1-q)^B.card + Real.exp (-(q*(1-q)*e)/2)) <
        (Fintype.card (G × H) : ℝ) * ((1-q)^t₀ *
          (1 / (Fintype.card G : ℝ) / (Fintype.card H : ℝ) / 2) ^ L) →
        (∀ j : ℕ, 0 < j → j ≤ M → j ∣ E) →
        (∀ x : V d Q R, w.π x = 1 → ∃ z ∈ K, z ^ E = x) →
        (∀ ψ : AddChar (Additive (V d Q R)) ℂ, pull (rough d Q R) ψ = 1 →
          (∑ i ∈ B, ‖1 - ψ (Additive.ofMul (w.u i))‖ ^ 2) ≤ (E : ℝ)^2 * e →
          ∀ z ∈ K, ψ (Additive.ofMul z) = 1) →
        (∃ A ⊆ B, ProductWitness A {a} t d Q) ∨
          ∃ χ : AddChar (Additive (V d Q R)) ℂ,
            (∑ i ∈ B, ‖1 - χ (Additive.ofMul (w.u i))‖ ^ 2) < e ∧
            M < orderOf (pull (rough d Q R) χ) := by
  obtain ⟨g, t₀, hg, ht₀, h⟩ := hit_or_near B p b hp hp1 L heq hq hq1
  refine ⟨g, t₀, hg, ht₀, ?_⟩
  intro a R _ H _ _ w D e E M K hD hs hx he hgap hm hpre hpure
  rcases h H D hD hs hx he (V d Q R) w.π w.onto w.u w.y e w.agree w.target hgap with
    ⟨A, hA, hne, hprod⟩ | ⟨χ, hχ, hker⟩
  · obtain ⟨n, hn, ho⟩ := w.order
    obtain ⟨m, j, hsplit, hc, hc', hmd, hjQ, hja⟩ := w.split
    exact Or.inl ⟨A, hA, witness_of_hit w.u w.y (fun i hi => w.lift i (hA hi))
      hprod ho w.paid w.successor w.last hne (fun ha => w.outside (hA ha)) w.prime
      (fun i hi => hB i (hA hi)) hd ht ht2 hn (fun i hi => hOld i (hA hi))
      hsplit hc hc' hmd hjQ hja⟩
  · exact Or.inr ⟨χ, hχ, rough_order B w.u w.π (rough d Q R) K E M e hm hpre hpure χ hχ hker⟩

end BPSW.NegFifteenTrial
end

/- Adapted from BPSW.NegFifteenClass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.NegFifteenClass

open NegFifteenPhysical NegFifteenProduct NegFifteenFullNeighbours NegFifteenTrial
open OldPowerImage OldProjection OldQuotient

abbrev Char (n : ℕ) := AddChar (Additive (ZMod n)ˣ) ℂ

variable {d Q R : ℕ}

def labels (K : Subgroup (ZMod Q)ˣ) (E : ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (i : ℕ) : oldGroup (ZMod d)ˣ K E :=
  (u i, QuotientGroup.mk' (powerImage K E) (v i))

def pure (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (K : Subgroup (ZMod Q)ˣ) (e : ℝ) : Prop :=
  ∀ (ψ : Char d) (ν : Char Q),
    (∑ i ∈ B, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (v i))‖ ^ 2) ≤ e →
    ∀ z ∈ K, ν (Additive.ofMul z) = 1

def mixed (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (r : ℕ → (ZMod R)ˣ) (e : ℝ) (M : ℕ) : Prop :=
  ∃ (ψ : Char d) (ν : Char Q) (χ : Char R),
    (∑ i ∈ B, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (v i)) *
      χ (Additive.ofMul (r i))‖ ^ 2) < e ∧ M < orderOf χ

theorem pure_lift (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (r : ℕ → (ZMod R)ˣ) (K : Subgroup (ZMod Q)ˣ) (e : ℝ) (hp : pure B u v K e)
    (χ : AddChar (Additive (V d Q R)) ℂ) (hχ : pull (rough d Q R) χ = 1)
    (he : (∑ i ∈ B, ‖1 - χ (Additive.ofMul (u i, v i, r i))‖ ^ 2) ≤ e) :
    ∀ z ∈ {y : V d Q R | y.1 = 1 ∧ y.2.1 ∈ K}, χ (Additive.ofMul z) = 1 := by
  have hn := hp (pull (paidIn d Q R) χ) (pull (labelIn d Q R) χ) (by
    simp only [decompose χ, hχ, AddChar.one_apply, mul_one] at he
    exact he)
  intro z hz
  rw [decompose χ z, hχ, hn _ hz.2, hz.1]
  simp

structure Eligible (B : Finset ℕ) (t a R : ℕ) (K : Subgroup (ZMod Q)ˣ) (E : ℕ)
    (C : oldGroup (ZMod d)ˣ K E) : Prop where
  outside : a ∉ B
  prime : a.Prime ∧ 13 < a ∧ Residues a
  paid : (a : ZMod d) * (C.1 : ZMod d) = t
  lift : ∃ z : (ZMod Q)ˣ, (a : ZMod Q) * (z : ZMod Q) + 1 = 0 ∧
    QuotientGroup.mk' (powerImage K E) z = C.2
  split : ∃ m j : ℕ, a ^ 2 - 1 = m * j * R ∧ m.Coprime j ∧ (m * j).Coprime R ∧
    m ∣ d ∧ j ∣ Q ∧ j ∣ a + 1

variable [NeZero d] [NeZero Q]

def Gap (B : Finset ℕ) (p q e : ℝ) (L t₀ E R : ℕ) [NeZero R]
    (K : Subgroup (ZMod Q)ˣ) (d : ℕ) [NeZero d] : Prop :=
  let G := oldGroup (ZMod d)ˣ K E
  let H := lateGroup (ZMod R)ˣ E
  (∃ D : ℝ, 0 < D ∧ (B.card : ℝ) * (2*p*Fintype.card H) ≤ D / 4 ∧
    (L : ℝ) * D * (2*p*Fintype.card H) ≤ 1 / 4) ∧
  (Fintype.card (V d Q R) : ℝ) *
    ((1-q)^B.card + Real.exp (-(q*(1-q)*e)/2)) <
  (Fintype.card (G × H) : ℝ) * ((1-q)^t₀ *
    (1 / (Fintype.card G : ℝ) / (Fintype.card H : ℝ) / 2) ^ L)

theorem class_or_mixed (B : Finset ℕ) (t : ℕ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ) (K : Subgroup (ZMod Q)ˣ)
    (hu : ∀ i ∈ B, (u i : ZMod d) = i) (hv : ∀ i ∈ B, (v i : ZMod Q) = i)
    (hB : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ Residues i)
    (hOld : ∀ i ∈ B, OldConditions i t d Q)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (ht : Residues t) (ht2 : ∀ M : ℕ, M ∣ d → Nat.Coprime 5 M → t ^ 2 ≡ 1 [MOD M])
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ)
    {q : ℝ} (heq : q = 1 - (1-p)^L) (hq : 0 < q) (hq1 : q < 1)
    (E M : ℕ) (hm : ∀ j : ℕ, 0 < j → j ≤ M → j ∣ E) (hL : E ∣ L)
    (ho : ∀ x : (ZMod d)ˣ, ∃ n : ℕ, Odd n ∧ (x ^ L) ^ n = 1)
    (e : ℝ) (hpure : pure B u v K ((E : ℝ)^2 * e)) :
    ∃ (g : oldGroup (ZMod d)ˣ K E) (t₀ : ℕ),
      (∃ J ⊆ B, (∏ i ∈ J, labels K E u v i) = g) ∧
      2 ^ t₀ ≤ Fintype.card (oldGroup (ZMod d)ˣ K E) ∧
      ∀ (a R : ℕ) [NeZero R] (r : ℕ → (ZMod R)ˣ),
        (∀ i ∈ B, (r i : ZMod R) = i) → Eligible B t a R K E (g^L) →
        Gap B p q e L t₀ E R K d →
        (∃ A ⊆ B, ProductWitness A {a} t d Q) ∨ mixed B u v r e M := by
  obtain ⟨g, t₀, hg, ht₀, h⟩ :=
    witness_or_rough B (labels K E u v) t d Q hB hOld hd ht ht2 p hp hp1 L heq hq hq1
  refine ⟨g, t₀, hg, ht₀, ?_⟩
  intro a R _ r hr ha hgap
  obtain ⟨z, hz, hclass⟩ := ha.lift
  obtain ⟨n, hn, hpow⟩ := ho g.1
  let H := lateGroup (ZMod R)ˣ E
  let w : Trial B (labels K E u v) (g^L) t d Q a R H := {
    π := project K E
    onto := project_onto K E
    u := fun i => (u i, v i, r i)
    y := ((g^L).1, z, 1)
    agree := fun _ _ => rfl
    target := by
      change (((g^L).1, QuotientGroup.mk' (powerImage K E) z),
        QuotientGroup.mk' (powerImage (⊤ : Subgroup (ZMod R)ˣ) E) 1) = _
      rw [hclass, map_one]
    lift := fun i hi => ⟨hu i hi, hv i hi, hr i hi⟩
    order := ⟨n, hn, by
      change (↑(g.1 ^ L) : ZMod d) ^ n = 1
      rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]⟩
    paid := ha.paid
    successor := hz
    last := rfl
    outside := ha.outside
    prime := ha.prime
    split := ha.split }
  obtain ⟨⟨D, hD, hs, hx⟩, hgap'⟩ := hgap
  have he (x : H) : x ^ L = 1 := by
    obtain ⟨j, hj⟩ := hL
    rw [hj, pow_mul, late_pow, one_pow]
  rcases h a R H w D e E M _ hD hs hx he hgap' hm (project_root K E)
      (pure_lift B u v r K _ hpure) with hhit | ⟨χ, hχ, hlarge⟩
  · exact Or.inl hhit
  · refine Or.inr ⟨pull (paidIn d Q R) χ, pull (labelIn d Q R) χ,
      pull (rough d Q R) χ, ?_, hlarge⟩
    simp only [decompose χ] at hχ
    exact hχ

end BPSW.NegFifteenClass
end

/- Adapted from BPSW.LocalPrescription in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.LocalPrescription

open NegFifteenClass LocalImage LocalPure OldQuotient LocalJoin OldPowerImage

variable {ι : Type} {G : ι → Type} [∀ i, CommGroup (G i)] {d Q : ℕ}

set_option maxHeartbeats 260000 in
noncomputable def axis (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (i : ι) : G i →* (ZMod Q)ˣ :=
  ρ.toMonoidHom.comp (MonoidHom.mulSingle G i)

set_option maxHeartbeats 260000 in
noncomputable def localChar (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (i : ι) :
    NegFifteenClass.Char Q →* AddChar (Additive (G i)) ℂ where
  toFun ν := pull (axis ρ i) ν
  map_one' := by apply DFunLike.ext; intro z; rfl
  map_mul' _ _ := by apply DFunLike.ext; intro z; rfl

set_option maxHeartbeats 260000 in
noncomputable def readPair (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (j : ℕ) : NegFifteenClass.Char d × NegFifteenClass.Char Q →* ℂ where
  toFun z := z.1 (Additive.ofMul (u j)) * z.2 (Additive.ofMul (v j))
  map_one' := by change (1 : ℂ) * 1 = 1; simp
  map_mul' x y := by
    exact mul_mul_mul_comm _ _ _ _

variable [Fintype ι]

set_option maxHeartbeats 260000 in
theorem trivial_on_powers (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (m : ι → ℕ)
    (ν : NegFifteenClass.Char Q) (hν : ∀ i, orderOf (localChar ρ i ν) ∣ m i)
    (x : ∀ i, G i) : ν (Additive.ofMul (ρ (fun i => (x i)^m i))) = 1 := by
  let g : (ZMod Q)ˣ →* ℂ := ν.toMonoidHom
  change g (ρ (fun i => (x i)^m i)) = 1
  rw [← Finset.univ_prod_mulSingle (fun i => (x i)^m i), map_prod, map_prod]
  apply Finset.prod_eq_one
  intro i _
  change g (axis ρ i ((x i)^m i)) = 1
  rw [map_pow, map_pow]
  have hh := DFunLike.congr_fun (orderOf_dvd_iff_pow_eq_one.mp (hν i)) (Additive.ofMul (x i))
  rw [AddChar.pow_apply, AddChar.one_apply] at hh
  exact hh

set_option maxHeartbeats 260000 in
private theorem find_orders {P : Type} [CommGroup P] [Fintype P]
    {C : ι → Type} [∀ i, CommGroup (C i)] [∀ i, Finite (C i)]
    (π : ∀ i, P →* C i) (B : Finset ℕ) (f : ℕ → P →* ℂ)
    (hf : ∀ i ∈ B, ∀ z, ‖f i z‖ = 1) (e : ℝ) (he : 0 ≤ e)
    (N W : ℕ) (hN : (∏ i, Nat.card (C i)) ≤ 2 ^ N)
    (hW : ∀ z, err B f z ≤ (N : ℝ)^2 * e → (∏ i, orderOf (π i z)) ≤ W) :
    ∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ (∏ i, m i) ≤ W^2 ∧
      ∀ z, err B f z ≤ e → ∀ i, orderOf (π i z) ∣ m i := by
  let S := Finset.univ.filter fun z => err B f z ≤ e
  let m := fun i => S.lcm fun z => orderOf (π i z)
  have hm (i : ι) : 0 < m i :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ _ => (orderOf_pos _).ne')
  have hbound : (∏ i, m i) ≤ W^2 :=
    capacity_le Finset.univ π B f hf S he (fun _ hz => (Finset.mem_filter.mp hz).2)
      N W hN hW
  refine ⟨m, hm, hbound, ?_⟩
  intro z hz i
  exact Finset.dvd_lcm (f := fun z => orderOf (π i z)) (show z ∈ S from
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)

variable [∀ i, Fintype (G i)] [∀ i, IsCyclic (G i)]

set_option maxHeartbeats 260000 in
theorem prescribe (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (e : ℝ) (he : 0 ≤ e) (N W E : ℕ)
    (hN : (∏ i, Nat.card (AddChar (Additive (G i)) ℂ)) ≤ 2 ^ N)
    (hsmall : ∀ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q),
      (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j))‖ ^ 2)
        ≤ (N : ℝ)^2 * e → (∏ i, orderOf (localChar ρ i ν)) ≤ W) :
    ∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ (∏ i, m i) ≤ W^2 ∧
      NegFifteenClass.pure B u v (localImage ρ m) e ∧
      (powerImage (localImage ρ m) E).index ≤ W^2 * Nat.card {z : (ZMod Q)ˣ // z ^ E = 1} := by
  let f := readPair u v
  let π := fun i => (localChar ρ i).comp (MonoidHom.snd (NegFifteenClass.Char d) (NegFifteenClass.Char Q))
  have hf : ∀ j ∈ B, ∀ z, ‖f j z‖ = 1 := by
    intro j _ z
    change ‖z.1 (Additive.ofMul (u j)) * z.2 (Additive.ofMul (v j))‖ = 1
    rw [norm_mul, z.1.norm_apply, z.2.norm_apply, one_mul]
  obtain ⟨m, hm, hbound, hdiv⟩ :=
    find_orders (C := fun i => AddChar (Additive (G i)) ℂ)
      (P := NegFifteenClass.Char d × NegFifteenClass.Char Q) π B f hf e he N W hN
        (by
          intro z hz
          simp only [π, MonoidHom.comp_apply]
          exact hsmall z.1 z.2 hz)
  refine ⟨m, hm, hbound, ?_, ?_⟩
  · intro ψ ν hψ z hz
    obtain ⟨x, rfl⟩ := (mem_localImage_iff ρ m z).mp hz
    have hh := hdiv (ψ, ν) hψ
    simp only [π, MonoidHom.comp_apply] at hh
    exact trivial_on_powers ρ m ν hh x
  · exact (index_powerImage_le (localImage ρ m) E).trans (Nat.mul_le_mul_right _
      ((index_le ρ m hm).trans hbound))

end BPSW.LocalPrescription
end

/- Adapted from BPSW.MasterRestriction in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MasterRestriction

open NegFifteenClass OldQuotient LocalPrescription

noncomputable def restrictChar {W p : ℕ} (a : (ZMod p)ˣ →* (ZMod W)ˣ) :
    Char W →* Char p where
  toFun ν := pull a ν
  map_one' := by
    apply DFunLike.ext
    intro z
    rfl
  map_mul' _ _ := by
    apply DFunLike.ext
    intro z
    rfl

theorem restrict_eq {ι : Type} {W Q : ℕ} (j : ι → ℕ)
    (ρ : (∀ i, (ZMod (j i))ˣ) ≃* (ZMod Q)ˣ)
    (left : (ZMod W)ˣ →* (ZMod Q)ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ) (ν : Char Q) (i : ι)
    (h : left.comp (α (j i)) = axis ρ i) :
    restrictChar (α (j i)) (pull left ν) = localChar ρ i ν := by
  apply DFunLike.ext
  intro z
  change ν (Additive.ofMul ((left.comp (α (j i))) z.toMul)) =
    ν (Additive.ofMul (axis ρ i z.toMul))
  rw [h]

theorem restrict_one {W Q p : ℕ} (left : (ZMod W)ˣ →* (ZMod Q)ˣ)
    (a : (ZMod p)ˣ →* (ZMod W)ˣ) (ν : Char Q) (h : left.comp a = 1) :
    restrictChar a (pull left ν) = 1 := by
  apply DFunLike.ext
  intro z
  change ν (Additive.ofMul ((left.comp a) z.toMul)) = 1
  rw [h]
  exact ν.map_zero_eq_one

theorem split_eval {W P Q : ℕ} (left : (ZMod W)ˣ →* (ZMod Q)ˣ)
    (right : (ZMod P)ˣ →* (ZMod Q)ˣ) (ν : Char Q) (x : (ZMod W)ˣ) (y : (ZMod P)ˣ) :
    ν (Additive.ofMul (left x * right y)) =
      pull left ν (Additive.ofMul x) * pull right ν (Additive.ofMul y) :=
  ν.map_add_eq_mul (Additive.ofMul (left x)) (Additive.ofMul (right y))

end BPSW.MasterRestriction
end

/- Adapted from BPSW.MasterRecord in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterRecord

open NegFifteenClass LocalPrescription MasterRestriction MasterSupport MasterEnergy
open MasterShortage MasterThinning

set_option maxHeartbeats 440000 in
abbrev Ch := NegFifteenClass.Char

set_option maxHeartbeats 440000 in
structure Word (W d P : ℕ) (R : ℕ → ℕ) where
  high : Finset ℕ
  full : Finset ℕ
  tag : ℕ
  main : Ch W
  common : Ch d × Ch P
  extra : Ch (R tag)

variable {W d P : ℕ} {R : ℕ → ℕ}

set_option maxHeartbeats 440000 in
noncomputable def readLast {m : ℕ} (x : (ZMod m)ˣ) : Ch m →* ℂ where
  toFun χ := χ (Additive.ofMul x)
  map_one' := rfl
  map_mul' _ _ := rfl

set_option maxHeartbeats 440000 in
def valid (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ) (t : ℕ) (e : ℝ)
    (w : Word W d P R) : Prop :=
  (∀ p ∈ w.high, t ≤ orderOf (restrictChar (α p) w.main)) ∧
  (∀ p ∉ w.full, restrictChar (α p) w.main = 1) ∧
  (∑ j ∈ F, ‖w.main (Additive.ofMul (b j)) *
    (readPair u v j w.common * readLast (r w.tag j) w.extra) - 1‖) ≤ e

set_option maxHeartbeats 440000 in
def tags (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ) (t : ℕ) (e : ℝ)
    (X : Finset ℕ) (D l : ℕ) (selected : Finset ℕ) (a : ℕ) : Prop :=
  ∃ w : Word W d P R, MasterSupport.Eligible Word.high Word.full Word.tag
    (valid F b u v r α t e) X D l a w ∧ w.high ⊆ selected

variable {Ω : Type*} [NeZero W]

set_option maxHeartbeats 440000 in
theorem scarce_records (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    {B D m h s t A : ℕ} {e : ℝ} (hR : 0 < A) (hF : ∀ a, Fintype.card (Ch (R a)) ≤ A)
    (hB : 0 < B) (hD : D ≤ B)
    (hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m)
    (hsmall : 4 * (t : ℝ) * (((h*s : ℕ) : ℝ) * e) ≤ Fintype.card ↥F)
    (M : Finset ℕ) (Ω₀ : Finset Ω) (T : Finset ℕ)
    (selected : Ω → Finset ℕ) (p : ℕ → ℝ) (w : Ω → ℝ)
    {l N k : ℕ} {ρ q₀ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq : 0 ≤ q₀)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (hw : DominatedThinning M Ω₀ selected p w)
    (hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      ((∑ ω ∈ Ω₀, w ω) - ((h*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)) * q₀)
    (hNeed : B ^ h * m ≤ (B - D) ^ h * N)
    (hscarce : (Fintype.card (Ch d × Ch P) * A ^ s) *
      (Finset.univ.filter fun ψ : Ch W =>
        (Fintype.card ↥F : ℝ) ≤ 2 * ‖characterSum (fun j : ↥F => b j) ψ‖).card < t ^ (h * s)) :
    ∃ ω ∈ Ω₀, ∃ X : Finset ℕ, X.card < h*s ∧ (X ∩ selected ω).card ≤ k ∧
      ((T.filter (tags F b u v r α t e X D l (selected ω))).card : ℝ) < q₀ := by
  have hi : (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat :=
    Subsingleton.elim (α := DecidableEq ℕ) _ _
  rw [← hi]
  unfold tags
  refine exists_shortage (G := (ZMod W)ˣ) (ι := ↥F) (α := Word W d P R)
    (F := fun a => Ch (R a)) (H := Ch d × Ch P) (K := fun p => Ch p)
    (fun j => b j) Word.high Word.full Word.tag (valid F b u v r α t e)
    Word.main (fun _ => 1) (fun j => readPair u v j)
    (fun j a => readLast (r a j)) Word.common Word.extra (fun p => restrictChar (α p))
    hR hF hB hD hbin (fun _ hx => hx.1) (fun _ hx => hx.2.1)
    (fun _ _ => norm_one) ?_ ?_ hsmall M Ω₀ T selected p w hρ hρ1 hq hp hw
    hLower hNeed hscarce
  · intro x _ j
    change ‖x.common.1 (Additive.ofMul (u j)) * x.common.2 (Additive.ofMul (v j)) *
      x.extra (Additive.ofMul (r x.tag j))‖ = 1
    rw [norm_mul, norm_mul, x.common.1.norm_apply, x.common.2.norm_apply, x.extra.norm_apply,
      one_mul, one_mul]
  · intro x hx
    simp only [one_mul]
    change (∑ j ∈ F.attach, ‖x.main (Additive.ofMul (b j)) *
        (readPair u v j x.common * readLast (r x.tag j) x.extra) - 1‖) ≤ e
    rw [Finset.sum_attach F (fun j => ‖x.main (Additive.ofMul (b j)) *
        (readPair u v j x.common * readLast (r x.tag j) x.extra) - 1‖)]
    exact hx.2.2

end BPSW.MasterRecord
end

/- Adapted from BPSW.OldOddPower in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.OldOddPower

open OldPowerImage OldProjection

theorem exists_odd_power_of_exponent {U : Type*} [CommGroup U] [Finite U] {L : ℕ}
    (hL : 2 ^ (Monoid.exponent U).factorization 2 ∣ L) :
    ∀ x : U, ∃ n : ℕ, Odd n ∧ (x ^ L) ^ n = 1 := by
  intro x
  let n := ordCompl[2] (Monoid.exponent U)
  have hn : Odd n :=
    Nat.not_even_iff_odd.mp fun hEven =>
      Nat.not_dvd_ordCompl Nat.prime_two Monoid.exponent_ne_zero_of_finite
        (even_iff_two_dvd.mp hEven)
  have hDvd : Monoid.exponent U ∣ L * n := by
    calc
      Monoid.exponent U = 2 ^ (Monoid.exponent U).factorization 2 * n :=
        (Nat.ordProj_mul_ordCompl_eq_self _ 2).symm
      _ ∣ L * n := mul_dvd_mul hL dvd_rfl
  refine ⟨n, hn, ?_⟩
  rw [← pow_mul]
  exact orderOf_dvd_iff_pow_eq_one.mp ((Monoid.order_dvd_exponent x).trans hDvd)

theorem exists_odd_power_oldGroup {A U : Type*} [CommGroup A] [CommGroup U]
    (K : Subgroup U) (E : ℕ) {L : ℕ}
    (hA : ∀ a : A, ∃ m : ℕ, Odd m ∧ (a ^ L) ^ m = 1)
    (hU : ∀ u : U, ∃ n : ℕ, Odd n ∧ (u ^ L) ^ n = 1) :
    ∀ g : oldGroup A K E, ∃ n : ℕ, Odd n ∧ (g ^ L) ^ n = 1 := by
  rintro ⟨a, y⟩
  let f := QuotientGroup.mk' (powerImage K E)
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (powerImage K E) y
  obtain ⟨m, hm, ha⟩ := hA a
  obtain ⟨n, hn, hu⟩ := hU u
  refine ⟨m * n, hm.mul hn, ?_⟩
  apply Prod.ext
  · change (a ^ L) ^ (m * n) = 1
    rw [pow_mul, ha, one_pow]
  · change (f u ^ L) ^ (m * n) = 1
    rw [← map_pow, ← map_pow, Nat.mul_comm m n, pow_mul, hu, one_pow, map_one]

open NegFifteenClass NegFifteenProduct NegFifteenFullNeighbours

theorem class_or_mixed_of_exponents {d Q : ℕ} [NeZero d] [NeZero Q]
    (B : Finset ℕ) (t : ℕ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ) (K : Subgroup (ZMod Q)ˣ)
    (hu : ∀ i ∈ B, (u i : ZMod d) = i) (hv : ∀ i ∈ B, (v i : ZMod Q) = i)
    (hB : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ Residues i)
    (hOld : ∀ i ∈ B, OldConditions i t d Q)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (ht : Residues t) (ht2 : ∀ M : ℕ, M ∣ d → Nat.Coprime 5 M → t ^ 2 ≡ 1 [MOD M])
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ)
    {q : ℝ} (heq : q = 1 - (1 - p) ^ L) (hq : 0 < q) (hq1 : q < 1)
    (E M : ℕ) (hm : ∀ j : ℕ, 0 < j → j ≤ M → j ∣ E) (hL : E ∣ L)
    (hPaid : 2 ^ (Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ L)
    (hLabel : 2 ^ (Monoid.exponent (ZMod Q)ˣ).factorization 2 ∣ L)
    (e : ℝ) (hpure : pure B u v K ((E : ℝ) ^ 2 * e)) :
    ∃ (g : oldGroup (ZMod d)ˣ K E) (t₀ : ℕ),
      Odd (orderOf (g ^ L)) ∧
      (∃ J ⊆ B, (∏ i ∈ J, labels K E u v i) = g) ∧
      2 ^ t₀ ≤ Fintype.card (oldGroup (ZMod d)ˣ K E) ∧
      ∀ (a R : ℕ) [NeZero R] (r : ℕ → (ZMod R)ˣ),
        (∀ i ∈ B, (r i : ZMod R) = i) → Eligible B t a R K E (g ^ L) →
        Gap B p q e L t₀ E R K d →
        (∃ A ⊆ B, ProductWitness A {a} t d Q) ∨ mixed B u v r e M := by
  have hPaidOdd := exists_odd_power_of_exponent hPaid
  obtain ⟨g, t₀, hg, ht₀, hTrial⟩ :=
    class_or_mixed B t u v K hu hv hB hOld hd ht ht2 p hp hp1 L heq hq hq1 E M hm hL
      hPaidOdd e hpure
  obtain ⟨n, hn, hPow⟩ :=
    exists_odd_power_oldGroup K E hPaidOdd (exists_odd_power_of_exponent hLabel) g
  exact ⟨g, t₀, hn.of_dvd_nat (orderOf_dvd_of_pow_eq_one hPow), hg, ht₀, hTrial⟩

end BPSW.OldOddPower
end

/- Adapted from BPSW.NegFifteenSupport in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.NegFifteenSupport

open NegFifteenClass NegFifteenProduct NegFifteenFullNeighbours OldOddPower
open LocalImage LocalPrescription OldPowerImage OldProjection

variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, CommGroup (G i)] {d Q : ℕ}

set_option maxHeartbeats 420000 in
noncomputable def mass (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (ν : NegFifteenClass.Char Q) : ℕ :=
  ∏ i, orderOf (localChar ρ i ν)

set_option maxHeartbeats 420000 in
def pureLarge (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ) (b : ℝ) (H : ℕ) : Prop :=
  ∃ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q),
    (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j))‖ ^ 2)
      ≤ b ∧ H < mass ρ ν

set_option maxHeartbeats 420000 in
def supported (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    {R : ℕ} (r : ℕ → (ZMod R)ˣ) (b : ℝ) (H : ℕ) : Prop :=
  ∃ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q) (χ : NegFifteenClass.Char R),
    (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j)) *
       χ (Additive.ofMul (r j))‖ ^ 2) ≤ b ∧ H < mass ρ ν

variable [∀ i, Fintype (G i)] [∀ i, IsCyclic (G i)] [NeZero d] [NeZero Q]

set_option maxHeartbeats 420000 in
def primeLists (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B T : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (R : ℕ → ℕ) [∀ a, NeZero (R a)] (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (t E L W total : ℕ) (p q e : ℝ) : Prop :=
  ∀ (m : ι → ℕ), (∀ i, 0 < m i) → (∏ i, m i) ≤ W^2 →
    let K := localImage ρ m
    (powerImage K E).index ≤ W^2 * Nat.card {z : (ZMod Q)ˣ // z ^ E = 1} →
    ∀ (g : oldGroup (ZMod d)ˣ K E) (t₀ : ℕ),
      Odd (orderOf (g ^ L)) → (∃ J ⊆ B, (∏ i ∈ J, labels K E u v i) = g) →
      2 ^ t₀ ≤ Fintype.card (oldGroup (ZMod d)ˣ K E) →
      ∃ U ⊆ T, total ≤ U.card ∧ ∀ a ∈ U,
        (∀ i ∈ B, (r a i : ZMod (R a)) = i) ∧ Eligible B t a (R a) K E (g ^ L) ∧
        Gap B p q e L t₀ E (R a) K d

set_option maxHeartbeats 420000 in
theorem witness_or_support (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B T : Finset ℕ) (t : ℕ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (R : ℕ → ℕ) [∀ a, NeZero (R a)] (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (hu : ∀ i ∈ B, (u i : ZMod d) = i) (hv : ∀ i ∈ B, (v i : ZMod Q) = i)
    (hB : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ Residues i)
    (hOld : ∀ i ∈ B, OldConditions i t d Q)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (ht : Residues t) (ht2 : ∀ M : ℕ, M ∣ d → Nat.Coprime 5 M → t ^ 2 ≡ 1 [MOD M])
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ)
    {q : ℝ} (heq : q = 1 - (1-p)^L) (hq : 0 < q) (hq1 : q < 1)
    (E M : ℕ) (hm : ∀ j : ℕ, 0 < j → j ≤ M → j ∣ E) (hL : E ∣ L)
    (hPaid : 2 ^ (Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ L)
    (hLabel : 2 ^ (Monoid.exponent (ZMod Q)ˣ).factorization 2 ∣ L)
    (e b : ℝ) (he : 0 ≤ e) (heb : e ≤ b) (N W H n z : ℕ)
    (hN : (∏ i, Nat.card (AddChar (Additive (G i)) ℂ)) ≤ 2 ^ N)
    (hscale : (N : ℝ)^2 * ((E : ℝ)^2 * e) ≤ b)
    (hn : n ≤ T.card)
    (hgap : ∀ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q),
      (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j))‖ ^ 2)
        ≤ b → mass ρ ν ≤ W ∨ H < mass ρ ν)
    (htest : ¬ pureLarge ρ B u v b H →
      ∃ Z : Finset ℕ, Z.card ≤ z ∧ ∀ a ∈ T, a ∉ Z →
        ∀ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q)
          (χ : NegFifteenClass.Char (R a)),
        (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j)) *
          χ (Additive.ofMul (r a j))‖ ^ 2) < e → M < orderOf χ → H < mass ρ ν)
    (hsieve : primeLists ρ B T u v R r t E L W (n+z) p q e) :
    (∃ a ∈ T, ∃ A ⊆ B, ProductWitness A {a} t d Q) ∨
      ∃ U ⊆ T, n ≤ U.card ∧ ∀ a ∈ U, supported ρ B u v (r a) b H := by
  by_cases hpure : pureLarge ρ B u v b H
  · obtain ⟨ψ, ν, hnear, hbig⟩ := hpure
    refine Or.inr ⟨T, Finset.Subset.rfl, hn, fun a _ => ⟨ψ, ν, 1, ?_, hbig⟩⟩
    simpa only [AddChar.one_apply, mul_one] using hnear
  obtain ⟨Z, hz, hmix⟩ := htest hpure
  obtain ⟨m, hmpos, hprod, hpureK, hindex⟩ :=
    prescribe ρ B u v _ (mul_nonneg (sq_nonneg (E : ℝ)) he) N W E hN (by
      intro ψ ν hψ
      have hh := hψ.trans hscale
      exact (hgap ψ ν hh).resolve_right (fun h => hpure ⟨ψ, ν, hh, h⟩))
  obtain ⟨g, t₀, hodd, hrep, hloss, htrial⟩ :=
    class_or_mixed_of_exponents B t u v (localImage ρ m) hu hv hB hOld hd ht ht2
      p hp hp1 L heq hq hq1 E M hm hL hPaid hLabel e hpureK
  obtain ⟨U, hU, hsize, hall⟩ := hsieve m hmpos hprod hindex g t₀ hodd hrep hloss
  refine or_iff_not_imp_left.mpr fun hno => ⟨U \ Z, (Finset.sdiff_subset.trans hU), ?_, ?_⟩
  · have hh := Finset.le_card_sdiff Z U
    omega
  · intro a ha
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hr, hel, hnum⟩ := hall a hin
    rcases htrial a (R a) (r a) hr hel hnum with hw | ⟨ψ, ν, χ, hnear, ho⟩
    · exact (hno ⟨a, hU hin, hw⟩).elim
    · exact ⟨ψ, ν, χ, hnear.le.trans heb, hmix a (hU hin) hout ψ ν χ hnear ho⟩

end BPSW.NegFifteenSupport
end

/- Adapted from BPSW.NegFifteenPositions in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.NegFifteenPositions

open NegFifteenSupport LocalPrescription
variable {ι : Type}

theorem many_positions (I : Finset ι) (f : ι → ℕ) {x d l : ℕ}
    (hx : 0 < x) (hd : 0 < d) (hf : ∀ i ∈ I, f i ≤ x)
    (hbig : d ^ I.card * x ^ (l - 1) < ∏ i ∈ I, f i) :
    l ≤ (I.filter fun i => d ≤ f i).card := by
  by_contra! h
  apply hbig.not_ge
  calc
    _ ≤ ∏ i ∈ I, d * (if d ≤ f i then x else 1) := by
      refine Finset.prod_le_prod' fun i hi => ?_
      split
      · exact (hf i hi).trans (Nat.le_mul_of_pos_left _ hd)
      · rw [mul_one]; omega
    _ = d ^ I.card * x ^ (I.filter fun i => d ≤ f i).card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_filter, Finset.prod_const]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by omega))

theorem restrict_error (B F : Finset ℕ) (hF : F ⊆ B) (w : ℕ → ℂ) {b e : ℝ}
    (he : 0 ≤ e) (hscale : (F.card : ℝ) * b ≤ e^2)
    (h : (∑ j ∈ B, ‖1 - w j‖^2) ≤ b) :
    (∑ j ∈ F, ‖w j - 1‖) ≤ e := by
  have hsub : (∑ j ∈ F, ‖1 - w j‖^2) ≤ b :=
    (Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => sq_nonneg _)).trans h
  have hs : (∑ j ∈ F, ‖w j - 1‖)^2 ≤ e^2 := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg F.card)).trans hscale)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, norm_sub_rev (1 : ℂ)]
      using Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) (fun j => ‖1 - w j‖)
  exact le_of_sq_le_sq hs he

variable [Fintype ι] {G : ι → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)] {d Q R : ℕ}

theorem prefix_positions (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B F : Finset ℕ) (hF : F ⊆ B) (P : Finset ι)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ) (r : ℕ → (ZMod R)ˣ)
    {b e : ℝ} {x t l H : ℕ} (he : 0 ≤ e) (hscale : (F.card : ℝ) * b ≤ e^2)
    (hx : 0 < x) (ht : 0 < t)
    (hcard : ∀ i, Nat.card (G i) ≤ x)
    (hH : t ^ Fintype.card ι * x ^ (l + P.card - 1) ≤ H)
    (hs : supported ρ B u v r b H) :
    ∃ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q) (χ : NegFifteenClass.Char R),
      (∑ j ∈ F, ‖ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j)) *
        χ (Additive.ofMul (r j)) - 1‖) ≤ e ∧
      l ≤ ((Finset.univ.filter fun i => t ≤ orderOf (localChar ρ i ν)) \ P).card := by
  obtain ⟨ψ, ν, χ, hnear, hbig⟩ := hs
  refine ⟨ψ, ν, χ, restrict_error B F hF (fun j =>
    ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j)) *
      χ (Additive.ofMul (r j))) he hscale hnear, ?_⟩
  let f := fun i => orderOf (localChar ρ i ν)
  have hf (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) : f i ≤ x := by
    exact (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard (localChar ρ i ν))).trans (by
      rw [Nat.card_eq_fintype_card, AddChar.card_eq, Fintype.card_congr (Additive.ofMul : G i ≃ Additive (G i)).symm,
        ← Nat.card_eq_fintype_card]
      exact hcard i)
  have h := many_positions Finset.univ f (l := l + P.card) hx ht hf
    (by rw [Finset.card_univ]; exact hH.trans_lt hbig)
  exact (Nat.le_sub_of_add_le h).trans (Finset.le_card_sdiff P _)

end BPSW.NegFifteenPositions
end

/- Adapted from BPSW.MasterTag in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterTag

open MasterRestriction MasterRecord NegFifteenPositions NegFifteenSupport
open OldQuotient LocalPrescription

variable {W d P Q : ℕ} {R : ℕ → ℕ} {ι : Type} [Fintype ι]

set_option maxHeartbeats 440000 in
structure Placement (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (v : ℕ → (ZMod P)ˣ) (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    (j : ι → ℕ) (ρ : (∀ i, (ZMod (j i))ˣ) ≃* (ZMod Q)ˣ)
    (y : ℕ → (ZMod Q)ˣ) (X sel : Finset ℕ) (D : ℕ) (I : Finset ι) where
  left : (ZMod W)ˣ →* (ZMod Q)ˣ
  right : (ZMod P)ˣ →* (ZMod Q)ˣ
  full : Finset ℕ
  inj : Function.Injective j
  size : full.card ≤ D
  sub : full ⊆ sel
  avoid : ∀ p ∈ X, p ∉ full
  keep : ∀ i ∉ I, j i ∈ full
  axis_eq : ∀ i ∉ I, left.comp (α (j i)) = axis ρ i
  off : ∀ p ∉ full, left.comp (α p) = 1
  points : ∀ k ∈ F, y k = left (b k) * right (v k)

set_option maxHeartbeats 440000 in
theorem tag_of_support (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    (j : ι → ℕ) (ρ : (∀ i, (ZMod (j i))ˣ) ≃* (ZMod Q)ˣ)
    (y : ℕ → (ZMod Q)ˣ) (X sel : Finset ℕ) (D : ℕ) (I : Finset ι)
    [∀ i, NeZero (j i)]
    (pl : Placement F b v α j ρ y X sel D I)
    (B : Finset ℕ) (hF : F ⊆ B)
    {δ e : ℝ} {x t l H a : ℕ} (he : 0 ≤ e) (hscale : (F.card : ℝ) * δ ≤ e^2)
    (hx : 0 < x) (ht : 0 < t)
    (hcard : ∀ i, Nat.card (ZMod (j i))ˣ ≤ x)
    (hH : t ^ Fintype.card ι * x ^ (l + I.card - 1) ≤ H)
    (hs : supported ρ B u y (r a) δ H) :
    tags F b u v r α t e X D l sel a := by
  obtain ⟨ψ, ν, χ, hnear, hbig⟩ :=
    prefix_positions ρ B F hF I u y (r a) he hscale hx ht hcard hH hs
  let S := (Finset.univ.filter fun i => t ≤ orderOf (localChar ρ i ν)) \ I
  let w : Word W d P R := ⟨S.image j, pl.full, a, pull pl.left ν, (ψ, pull pl.right ν), χ⟩
  have hsub : w.high ⊆ pl.full := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact pl.keep i (Finset.mem_sdiff.mp hi).2
  have hsize : l ≤ w.high.card := by
    change l ≤ (S.image j).card
    rw [Finset.card_image_of_injective S pl.inj]
    exact hbig
  refine ⟨w, ⟨⟨?_, ?_, ?_⟩, rfl, hsub, pl.size, pl.avoid, hsize⟩, hsub.trans pl.sub⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hh, hn⟩ := Finset.mem_sdiff.mp hi
    change t ≤ orderOf (restrictChar (α (j i)) (pull pl.left ν))
    rw [restrict_eq j ρ pl.left α ν i (pl.axis_eq i hn)]
    exact (Finset.mem_filter.mp hh).2
  · intro p hp
    exact restrict_one pl.left (α p) ν (pl.off p hp)
  · refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hnear
    intro k hk
    change ‖pull pl.left ν (Additive.ofMul (b k)) *
      (ψ (Additive.ofMul (u k)) * pull pl.right ν (Additive.ofMul (v k)) *
        χ (Additive.ofMul (r a k))) - 1‖ = _
    rw [pl.points k hk, split_eval]
    congr 2
    ac_rfl

end BPSW.MasterTag
end

/- Adapted from BPSW.MasterCrt in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterCrt

open LocalPrescription MasterTag

abbrev modulus (S : Finset ℕ) := ∏ p ∈ S, p
abbrev Factors (S : Finset ℕ) := ∀ p : ↥S, (ZMod p.val)ˣ
abbrev Primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p
variable {S : Finset ℕ}

private noncomputable def ringSplit (h : Primes S) :
    ZMod (modulus S) ≃+* ∀ p : ↥S, ZMod p.val := by
  let f := fun p : ↥S => p.val
  have he : modulus S = ∏ p : ↥S, f p := (Finset.prod_attach S id).symm
  have hc : Pairwise fun i j => (f i).Coprime (f j) := by
    intro i j hij
    exact (Nat.coprime_primes (h _ i.property) (h _ j.property)).mpr
      (fun heq => hij (Subtype.ext heq))
  exact (ZMod.ringEquivCongr he).trans (ZMod.prodEquivPi f hc)

noncomputable def split (h : Primes S) :
    (ZMod (modulus S))ˣ ≃* Factors S :=
  (Units.mapEquiv (ringSplit h).toMulEquiv).trans MulEquiv.piUnits

theorem split_nat (h : Primes S) (x : (ZMod (modulus S))ˣ) (n : ℕ)
    (hx : (x : ZMod (modulus S)) = n) (p : ↥S) :
    (split h x p : ZMod p.val) = n := by
  change ringSplit h (x : ZMod (modulus S)) p = _
  rw [hx, map_natCast]
  rfl

noncomputable def includeAt (h : Primes S) (p : ℕ) :
    (ZMod p)ˣ →* (ZMod (modulus S))ˣ :=
  if hp : p ∈ S then axis (split h).symm ⟨p, hp⟩ else 1

theorem same (h : Primes S) (p : ↥S) (x : (ZMod p.val)ˣ) :
    split h (includeAt h p.val x) p = x := by
  simp [includeAt, p.property, axis]

theorem other (h : Primes S) (p : ℕ) (x : (ZMod p)ˣ) (q : ↥S)
    (hne : q.val ≠ p) :
    split h (includeAt h p x) q = 1 := by
  by_cases hp : p ∈ S
  · have hh : q ≠ (⟨p, hp⟩ : ↥S) := fun he => hne (congrArg Subtype.val he)
    simp [includeAt, hp, axis, hh]
  · simp [includeAt, hp]

end BPSW.MasterCrt
end

/- Adapted from BPSW.ShortJoin in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.ShortJoin

set_option maxHeartbeats 420000 in
abbrev Family := Finset (Finset ℕ)

set_option maxHeartbeats 420000 in
def inside (A : Family) (S : Finset ℕ) := ∀ U ∈ A, U ⊆ S
set_option maxHeartbeats 420000 in
def level (A : Family) (M : ℕ) := ∀ U ∈ A, modulus U ≤ M
set_option maxHeartbeats 420000 in
def pair (x : Finset ℕ × Finset ℕ) := x.1 ∪ x.2
set_option maxHeartbeats 420000 in
def join (A B : Family) := (A ×ˢ B).image pair
set_option maxHeartbeats 420000 in
noncomputable def eval (A : Family) (g : ℕ → ℝ) := ∑ U ∈ A, ∏ i ∈ U, -g i

variable {S T : Finset ℕ} {A B C D : Family} {M N : ℕ}

set_option maxHeartbeats 420000 in
theorem maps (ha : inside A S) (hb : inside B T) : inside (join A B) (S ∪ T) := by
  intro u hu
  obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
  exact Finset.union_subset_union (ha x hx) (hb y hy)

set_option maxHeartbeats 420000 in
private theorem recover (h : Disjoint S T) {x y : Finset ℕ} (hx : x ⊆ S) (hy : y ⊆ T) :
    (x ∪ y) ∩ S = x := by
  ext i
  simp only [Finset.mem_inter,Finset.mem_union]
  exact ⟨fun ⟨hh,hi⟩ => hh.resolve_right (fun hj => Finset.disjoint_left.mp h hi (hy hj)),
    fun hi => ⟨Or.inl hi,hx hi⟩⟩

set_option maxHeartbeats 420000 in
private theorem unique (h : Disjoint S T) {x y u v : Finset ℕ}
    (hx : x ⊆ S) (hy : y ⊆ T) (hu : u ⊆ S) (hv : v ⊆ T) (he : x ∪ y = u ∪ v) :
    x = u ∧ y = v := by
  constructor
  · rw [← recover h hx hy,he,recover h hu hv]
  · rw [← recover h.symm hy hx,Finset.union_comm y x,he,Finset.union_comm u v,
      recover h.symm hv hu]

set_option maxHeartbeats 420000 in
theorem disjoint (h : Disjoint S T)
    (ha : inside A S) (hb : inside B T) (hc : inside C S) (hd : inside D T)
    (he : Disjoint A C ∨ Disjoint B D) : Disjoint (join A B) (join C D) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨⟨u,v⟩,huv,hh⟩ := Finset.mem_image.mp hj
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
  obtain ⟨rfl,rfl⟩ := unique h (hc u hu) (hd v hv) (ha x hx) (hb y hy) hh
  exact he.elim (fun e => Finset.disjoint_left.mp e hx hu)
    (fun e => Finset.disjoint_left.mp e hy hv)

set_option maxHeartbeats 420000 in
theorem bound (h : Disjoint S T) (ha : inside A S) (hb : inside B T)
    (hu : level A M) (hv : level B N) : level (join A B) (M*N) := by
  intro i hi
  obtain ⟨⟨x,y⟩,hh,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hh
  have hd := h.mono (ha x hx) (hb y hy)
  change modulus (x ∪ y) ≤ _
  rw [modulus,Finset.prod_union hd]
  exact Nat.mul_le_mul (hu x hx) (hv y hy)

set_option maxHeartbeats 420000 in
theorem product (h : Disjoint S T) (ha : inside A S) (hb : inside B T) (g : ℕ → ℝ) :
    eval (join A B) g = eval A g * eval B g := by
  have hi : Set.InjOn pair ↑(A ×ˢ B) := by
    rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv hh
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
    obtain ⟨rfl,rfl⟩ := unique h (ha x hx) (hb y hy) (ha u hu) (hb v hv) hh
    rfl
  unfold eval join
  rw [Finset.sum_image hi, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy => Finset.prod_union (h.mono (ha x hx) (hb y hy))

set_option maxHeartbeats 420000 in
theorem add (h : Disjoint A B) (g : ℕ → ℝ) :
    eval (A ∪ B) g = eval A g + eval B g := Finset.sum_union h

end BPSW.ShortJoin
end

/- Adapted from BPSW.ShortPair in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.ShortJoin

namespace BPSW.ShortPair

set_option maxHeartbeats 450000 in
structure Pack (S : Finset ℕ) (M z : ℕ) where
  U : Family
  B : Family
  iu : inside U S
  ib : inside B S
  dis : Disjoint U B
  lu : level U M
  lb : level B (M*z)

variable {S T : Finset ℕ} {M N z : ℕ} (a : Pack S M z) (b : Pack T N z)

set_option maxHeartbeats 450000 in
def lower := a.U ∪ a.B

set_option maxHeartbeats 450000 in
theorem lower_level (hz : 1 ≤ z) : level (lower a) (M*z) := by
  intro u hu
  rcases Finset.mem_union.mp hu with h | h
  · exact (a.lu u h).trans (Nat.le_mul_of_pos_right _ hz)
  · exact a.lb u h

set_option maxHeartbeats 450000 in
def merge (h : Disjoint S T) : Pack (S ∪ T) (M*N) z where
  U := join a.U b.U
  B := join a.B b.U ∪ join a.U b.B
  iu := maps a.iu b.iu
  ib := by
    intro u hu
    exact (Finset.mem_union.mp hu).elim (maps a.ib b.iu u) (maps a.iu b.ib u)
  dis := Finset.disjoint_union_right.mpr
    ⟨ShortJoin.disjoint h a.iu b.iu a.ib b.iu (.inl a.dis),
     ShortJoin.disjoint h a.iu b.iu a.iu b.ib (.inr b.dis)⟩
  lu := bound h a.iu b.iu a.lu b.lu
  lb := by
    intro u hu
    rcases Finset.mem_union.mp hu with h' | h'
    · simpa only [mul_right_comm M z N] using bound h a.ib b.iu a.lb b.lu u h'
    · simpa only [mul_assoc] using bound h a.iu b.ib a.lu b.lb u h'

set_option maxHeartbeats 450000 in
noncomputable def model (S : Finset ℕ) (g : ℕ → ℝ) := ∏ i ∈ S, (1-g i)

set_option maxHeartbeats 450000 in
structure Sandwich (a : Pack S M z) (g : ℕ → ℝ) : Prop where
  pos : 0 ≤ model S g
  hi : model S g ≤ eval a.U g
  lo : eval a.U g - model S g ≤ -eval a.B g

set_option maxHeartbeats 450000 in
def Error (a : Pack S M z) (g : ℕ → ℝ) (e : ℝ) :=
  -eval a.B g ≤ e * eval a.U g

variable {g : ℕ → ℝ} {e f : ℝ}

set_option maxHeartbeats 450000 in
theorem values (h : Disjoint S T) (g : ℕ → ℝ) :
    eval (merge a b h).U g = eval a.U g * eval b.U g ∧
    eval (merge a b h).B g = eval a.B g * eval b.U g + eval a.U g * eval b.B g := by
  refine ⟨product h a.iu b.iu g,?_⟩
  change eval (join a.B b.U ∪ join a.U b.B) g = _
  rw [ShortJoin.add (ShortJoin.disjoint h a.ib b.iu a.iu b.ib (.inl a.dis.symm)),
    product h a.ib b.iu, product h a.iu b.ib]

set_option maxHeartbeats 450000 in
theorem combine (h : Disjoint S T) (ha : Sandwich a g) (hb : Sandwich b g) :
    Sandwich (merge a b h) g := by
  have he : model (S ∪ T) g = model S g * model T g := Finset.prod_union h
  obtain ⟨hu,hv⟩ := values a b h g
  have hA := ha.pos.trans ha.hi
  have hB := hb.pos.trans hb.hi
  refine ⟨he.symm ▸ mul_nonneg ha.pos hb.pos,?_,?_⟩
  · rw [he,hu]
    exact mul_le_mul ha.hi hb.hi hb.pos hA
  · rw [he,hu,hv]
    have h1 := mul_le_mul_of_nonneg_right ha.lo hB
    have h2 := mul_le_mul_of_nonneg_left hb.lo hA
    have h3 := mul_nonneg (sub_nonneg.mpr ha.hi) (sub_nonneg.mpr hb.hi)
    linarith only [h1,h2,h3]

set_option maxHeartbeats 450000 in
theorem errors (h : Disjoint S T) (ha : Sandwich a g) (hb : Sandwich b g)
    (hu : Error a g e) (hv : Error b g f) : Error (merge a b h) g (e+f) := by
  obtain ⟨hU,hB⟩ := values a b h g
  unfold Error at *
  rw [hU,hB]
  linarith only [mul_le_mul_of_nonneg_right hu (hb.pos.trans hb.hi),
    mul_le_mul_of_nonneg_left hv (ha.pos.trans ha.hi)]

set_option maxHeartbeats 450000 in
theorem controls (ha : Sandwich a g) (hu : Error a g e) (he : e < 1) :
    (1-e) * model S g ≤ eval (lower a) g ∧ eval (lower a) g ≤ model S g ∧
    model S g ≤ eval a.U g ∧ eval a.U g ≤ model S g / (1-e) := by
  rw [lower,ShortJoin.add a.dis]
  unfold Error at hu
  refine ⟨?_,by linarith only [ha.lo],ha.hi,(le_div_iff₀ (sub_pos.mpr he)).mpr ?_⟩
  · linarith only [hu,mul_le_mul_of_nonneg_left ha.hi (sub_nonneg.mpr he.le)]
  · linarith only [hu,ha.lo]

end BPSW.ShortPair
end

/- Adapted from BPSW.ShortTail in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Real BPSW.ShortBlock BPSW.ShortPair

namespace BPSW.ShortTail

variable {S : Finset ℕ} {g : ℕ → ℝ}

set_option maxHeartbeats 480000 in
theorem coefficient (r : ℕ) (hg : ∀ i ∈ S, 0 ≤ g i) :
    4^(r+1) * extra S g r ≤ ∏ i ∈ S, (1 + 4*g i) := by
  rw [extra,Finset.mul_sum,Finset.prod_one_add]
  have hsub : S.powersetCard (r+1) ⊆ S.powerset := fun _ h =>
    Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · refine le_of_eq (Finset.sum_congr rfl fun s hs => ?_)
    rw [Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp hs).2]
  · intro s hs _
    exact Finset.prod_nonneg fun i hi => mul_nonneg (by norm_num)
      (hg i (Finset.mem_powerset.mp hs hi))

set_option maxHeartbeats 480000 in
theorem single {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1/2) :
    1+4*x ≤ exp (6*x) * (1-x) := by
  rw [show 6*x = 4*x + 2*x by ring,Real.exp_add,mul_assoc]
  have hh : 1 ≤ exp (2*x) * (1-x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*x)) (by linarith))
    nlinarith
  exact le_trans (by linarith only [Real.add_one_le_exp (4*x)] : 1+4*x ≤ exp (4*x))
    (le_mul_of_one_le_right (Real.exp_pos _).le hh)

set_option maxHeartbeats 480000 in
noncomputable def fee (r : ℕ) := exp 216 / 4^r

set_option maxHeartbeats 480000 in
theorem error (r : ℕ) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1/2)
    (hs : (∑ i ∈ S, g i) ≤ 36) :
    extra S g r ≤ fee (r+1) * model S g := by
  rw [fee,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  refine (coefficient r (fun i hi => (hg i hi).1)).trans ?_
  calc
    _ ≤ ∏ i ∈ S, (exp (6*g i) * (1-g i)) :=
      Finset.prod_le_prod₀ (fun i hi => by have h := (hg i hi).1; positivity)
        (fun i hi => single (hg i hi).1 (hg i hi).2)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
        (Finset.prod_nonneg fun i hi => by have h := (hg i hi).2; linarith)

end BPSW.ShortTail
end

/- Adapted from BPSW.ShortLocal in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Real BPSW.ShortBlock BPSW.ShortPair BPSW.ShortTail BPSW.ShortJoin BPSW.MasterCrt

namespace BPSW.ShortLocal

variable {S : Finset ℕ} {z r : ℕ} {g : ℕ → ℝ}

set_option maxHeartbeats 500000 in
private theorem cap (hz : 1 ≤ z) (hs : ∀ i ∈ S, i ≤ z)
    {A : Finset ℕ} (ht : A ⊆ S) (hr : A.card ≤ r) : modulus A ≤ z ^ r := by
  calc
    _ ≤ ∏ _i ∈ A, z := Finset.prod_le_prod' fun i hi => hs i (ht hi)
    _ = z^A.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hz hr

set_option maxHeartbeats 500000 in
def block (hz : 1 ≤ z) (hs : ∀ i ∈ S, i ≤ z) (r : ℕ) : Pack S (z^r) z where
  U := terms S r
  B := S.powersetCard (r+1)
  iu := fun _ h => Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  ib := fun _ h => (Finset.mem_powersetCard.mp h).1
  dis := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have h := (Finset.mem_filter.mp hi).2
    have hh := (Finset.mem_powersetCard.mp hj).2
    omega
  lu := fun _ h => cap hz hs (Finset.mem_powerset.mp (Finset.mem_filter.mp h).1)
    (Finset.mem_filter.mp h).2
  lb := by
    rw [← pow_succ]
    exact fun _ h => cap hz hs (Finset.mem_powersetCard.mp h).1
      (Finset.mem_powersetCard.mp h).2.le

variable (hz : 1 ≤ z) (hs : ∀ i ∈ S, i ≤ z)

set_option maxHeartbeats 500000 in
theorem tail (hr : Even r) (g : ℕ → ℝ) :
    -eval (block hz hs r).B g = extra S g r := by
  have ho : Odd (r+1) := Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hr)
  change -(∑ W ∈ S.powersetCard (r+1), ∏ i ∈ W, -g i) = _
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hW).2, ho.neg_one_pow,neg_one_mul,neg_neg]

set_option maxHeartbeats 500000 in
theorem sandwich (hr : Even r) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) :
    Sandwich (block hz hs r) g := by
  have hh := ShortBlock.bounds S g r hg hr
  refine ⟨Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hg i hi).2),hh.1,?_⟩
  rw [tail hz hs hr,sub_le_iff_le_add,add_comm]
  exact hh.2

set_option maxHeartbeats 500000 in
theorem error (hr : Even r) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1/2)
    (hu : (∑ i ∈ S, g i) ≤ 36) :
    Error (block hz hs r) g (fee (r+1)) := by
  unfold Error
  rw [tail hz hs hr]
  have hb := sandwich hz hs hr (fun i hi => ⟨(hg i hi).1,(hg i hi).2.trans (by norm_num)⟩)
  exact (ShortTail.error r hg hu).trans (mul_le_mul_of_nonneg_left hb.hi (by unfold fee; positivity))

end BPSW.ShortLocal
end

