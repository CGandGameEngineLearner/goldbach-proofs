import Conjectures.ArxivProblems.HoweRigidTwo.PaidLift

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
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


/- Upstream section SieveSplit. -/
section
open scoped BigOperators Classical

namespace RigidTwo.SieveSplit

def rough (n z : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => z < p), p

private theorem factorization_one {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) (hSquare : ¬p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hlo := hp.factorization_pos_of_dvd hn.ne' hpn
  have hhi : ¬2 ≤ n.factorization p := fun h =>
    hSquare ((hp.pow_dvd_iff_le_factorization hn.ne').mpr h)
  omega

private theorem prime_products_coprime (M R : Finset ℕ) (e f : ℕ → ℕ)
    (hM : ∀ p ∈ M, p.Prime) (hR : ∀ p ∈ R, p.Prime) (hDis : Disjoint M R) :
    (∏ p ∈ M, p ^ e p).Coprime (∏ p ∈ R, p ^ f p) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact Nat.coprime_pow_primes (e p) (f q) (hM p hp) (hR q hq)
    (fun he => Finset.disjoint_left.mp hDis hp (he.symm ▸ hq))

private theorem prime_product_dvd (T : Finset ℕ) {n : ℕ}
    (h : T ⊆ n.primeFactors) : (∏ p ∈ T, p) ∣ n :=
  (Finset.prod_dvd_prod_of_subset _ _ _ h).trans (Nat.prod_primeFactors_dvd n)

theorem split (n d Q z : ℕ) (hn : 0 < n) (hd : 0 < d) (hq : 0 < Q) (hc : d.Coprime Q)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ z →
      (p ∣ d ∧ n.factorization p ≤ d.factorization p) ∨ (p ∣ Q ∧ ¬p ^ 2 ∣ n))
    (hl : ∀ p : ℕ, p.Prime → p ∣ n → z < p → ¬p ^ 2 ∣ n) :
    ∃ m j : ℕ, n = m * j * rough n z ∧ m.Coprime j ∧ (m * j).Coprime (rough n z) ∧
      m ∣ d ∧ j ∣ Q := by
  let T := n.primeFactors.filter fun p => p ≤ z
  let M := T.filter fun p => p ∣ d
  let J := T.filter fun p => ¬p ∣ d
  let R := n.primeFactors.filter fun p => z < p
  let m := ∏ p ∈ M, p ^ n.factorization p
  let j := ∏ p ∈ J, p
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ∣ n ∧ p ≤ z := by
    obtain ⟨hp', hcut⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp', Nat.dvd_of_mem_primeFactors hp', hcut⟩
  have hM (p : ℕ) (hp : p ∈ M) : p.Prime ∧ p ∣ d ∧ n.factorization p ≤ d.factorization p := by
    obtain ⟨hsmall, hpd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hPrime, hpn, hcut⟩ := hT p hsmall
    rcases hs p hPrime hpn hcut with hp1 | hp2
    · exact ⟨hPrime, hp1.1, hp1.2⟩
    · exact (Nat.not_coprime_of_dvd_of_dvd hPrime.one_lt hpd hp2.1 hc).elim
  have hJ (p : ℕ) (hp : p ∈ J) : p.Prime ∧ p ∣ Q ∧ n.factorization p = 1 := by
    obtain ⟨hsmall, hpd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hPrime, hpn, hcut⟩ := hT p hsmall
    obtain ⟨hpq, hSquare⟩ := (hs p hPrime hpn hcut).resolve_left (fun h => hpd h.1)
    exact ⟨hPrime, hpq, factorization_one hn hPrime hpn hSquare⟩
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ n.factorization p = 1 := by
    obtain ⟨hp', hcut⟩ := Finset.mem_filter.mp hp
    have hPrime := Nat.prime_of_mem_primeFactors hp'
    have hpn := Nat.dvd_of_mem_primeFactors hp'
    exact ⟨hPrime, factorization_one hn hPrime hpn (hl p hPrime hpn hcut)⟩
  have hJPower : (∏ p ∈ J, p ^ n.factorization p) = j :=
    Finset.prod_congr rfl fun p hp => by rw [(hJ p hp).2.2, pow_one]
  have hRPower : (∏ p ∈ R, p ^ n.factorization p) = rough n z :=
    Finset.prod_congr rfl fun p hp => by rw [(hR p hp).2, pow_one]
  have hTProd : (∏ p ∈ T, p ^ n.factorization p) = m * j := by
    rw [← hJPower]
    exact (Finset.prod_filter_mul_prod_filter_not T (fun p => p ∣ d)
      (fun p => p ^ n.factorization p)).symm
  have hProd : n = m * j * rough n z := by
    calc
      _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn.ne'
      _ = (∏ p ∈ T, p ^ n.factorization p) * ∏ p ∈ R, p ^ n.factorization p := by
        simpa only [T, R, not_le] using
          (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ z)
            (fun p => p ^ n.factorization p)).symm
      _ = _ := by rw [hTProd, hRPower]
  have hmd : m ∣ d := by
    have hMd : M ⊆ d.primeFactors := fun p hp =>
      (hM p hp).1.mem_primeFactors (hM p hp).2.1 hd.ne'
    calc
      _ ∣ ∏ p ∈ M, p ^ d.factorization p :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (hM p hp).2.2
      _ ∣ ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ hMd
      _ = _ := (Nat.prod_primeFactors_pow_factorization hd.ne').symm
  have hjQ : j ∣ Q := prime_product_dvd J fun p hp =>
    (hJ p hp).1.mem_primeFactors (hJ p hp).2.1 hq.ne'
  have hTR : Disjoint T R := Finset.disjoint_left.mpr fun p hp hpr =>
    (not_lt_of_ge ((hT p hp).2.2)) (Finset.mem_filter.mp hpr).2
  have hmR : m.Coprime (rough n z) := by
    simpa only [m, R, rough, pow_one] using prime_products_coprime M R n.factorization (fun _ => 1)
      (fun p hp => (hM p hp).1) (fun p hp => (hR p hp).1)
      (hTR.mono_left (Finset.filter_subset _ _))
  have hjR : j.Coprime (rough n z) := by
    simpa only [j, R, rough, pow_one] using prime_products_coprime J R (fun _ => 1) (fun _ => 1)
      (fun p hp => (hJ p hp).1) (fun p hp => (hR p hp).1)
      (hTR.mono_left (Finset.filter_subset _ _))
  exact ⟨m, j, hProd, hc.of_dvd hmd hjQ, Nat.coprime_mul_iff_left.mpr ⟨hmR, hjR⟩, hmd, hjQ⟩

end RigidTwo.SieveSplit
end

/- Upstream section SieveClass. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.SieveCoset RigidTwo.SievePaid RigidTwo.SieveLift
open RigidTwo.NeighbourClass RigidTwo.NeighbourFullNeighbours RigidTwo.OldProjection
open RigidTwo.OldPowerImage

namespace RigidTwo.SieveClass

variable {S : Finset ℕ} {a b d Q A E z t : ℕ} {W : Finset ℕ}

set_option maxHeartbeats 550000 in
structure Allowed (a b d z A : ℕ) (H : Subgroup (ZMod Q)ˣ) (x : (ZMod Q)ˣ) : Prop where
  prime : a.Prime
  paid : a ≡ b [MOD d^2]
  high : meets a H x A
  lift : ∀ p : ℕ, p.Prime → p ∣ Q → ¬ p^2 ∣ a^2-1
  sieve : ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ d → p ∣ a^2-1 → p ∣ Q

set_option maxHeartbeats 550000 in
theorem factors (hS : Primes S) (hd : 0 < d) (hc : d.Coprime (modulus S))
    {H : Subgroup (ZMod (modulus S))ˣ} {x : (ZMod (modulus S))ˣ}
    (hb : safe d b) (ha : Allowed a b d z A H x)
    (hl : ∀ p : ℕ, p.Prime → z < p → ¬ p^2 ∣ a^2-1) :
    ∃ m j : ℕ, a^2-1 = m * j * SieveSplit.rough (a^2-1) z ∧ m.Coprime j ∧
      (m*j).Coprime (SieveSplit.rough (a^2-1) z) ∧ m ∣ d ∧ j ∣ modulus S := by
  have hq : 0 < modulus S := Finset.prod_pos fun p hp => (hS p hp).pos
  have hpos : 0 < a^2-1 := Nat.sub_pos_of_lt (one_lt_pow₀ ha.prime.one_lt (by decide : 2 ≠ 0))
  refine SieveSplit.split _ _ _ _ hpos hd hq hc ?_ (fun p hp _ hz => hl p hp hz)
  intro p hp hpn hsmall
  by_cases h : p ∣ d
  · exact Or.inl ⟨h,valuation hb ha.paid hp h⟩
  · have hq' := ha.sieve p hp hsmall h hpn
    exact Or.inr ⟨hq',ha.lift p hp hq'⟩

set_option maxHeartbeats 550000 in
theorem eligible (hS : Primes S) (hd : 0 < d) (hd' : small ∣ d) (hc : d.Coprime (modulus S))
    {K : Subgroup (ZMod (modulus S))ˣ} (g : oldGroup (ZMod d)ˣ K E)
    {x : (ZMod (modulus S))ˣ} (hx : QuotientGroup.mk' (powerImage K E) x = g.2)
    (hb : safe d b) (hres : Residues b)
    (he : (b : ZMod d) * (g.1 : ZMod d) = 1)
    (ha : Allowed a b d z 1 (powerImage K E) (-x)) (hout : a ∉ W) (h13 : 13 < a)
    (hl : ∀ p : ℕ, p.Prime → z < p → ¬ p^2 ∣ a^2-1) :
    Eligible W t a (SieveSplit.rough (a^2-1) z) K E g := by
  have h : a ≡ b [MOD d] := ha.paid.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
  refine ⟨hout,⟨ha.prime,h13,residues hres (h.of_dvd hd')⟩,?_,?_,factors hS hd hc hb ha hl⟩
  · rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
    exact he
  · obtain ⟨y,hy,hxy⟩ := ha.high
    have hh : QuotientGroup.mk' (powerImage K E) y = 1 :=
      (QuotientGroup.eq_one_iff y).mpr hy
    refine ⟨x*y,?_,by rw [map_mul,hx,hh,mul_one]⟩
    rw [pow_one,neg_mul,Units.val_neg,mul_neg,neg_add_eq_zero] at hxy
    exact hxy

end RigidTwo.SieveClass
end

/- Upstream section SieveSquares. -/
section
open scoped BigOperators Classical

namespace RigidTwo.SieveSquares

noncomputable def bad (T : Finset ℕ) (z : ℕ) : Finset ℕ :=
  T.filter fun a => ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ a ^ 2 - 1

private theorem dvd_neighbor {a p : ℕ} (ha : 1 < a) (hp : p.Prime) (hp₂ : 2 < p)
    (h : p ^ 2 ∣ a ^ 2 - 1) : p ^ 2 ∣ a - 1 ∨ p ^ 2 ∣ a + 1 := by
  have he : a - 1 + 1 = a := by omega
  have hFact : a ^ 2 - 1 = (a - 1) * (a + 1) := by
    calc
      _ = ((a - 1) + 1) ^ 2 - 1 := by rw [he]
      _ = (a - 1) * ((a - 1) + 1 + 1) := by
        have hPoly : ((a - 1) + 1) ^ 2 = (a - 1) * ((a - 1) + 1 + 1) + 1 := by ring
        rw [hPoly, Nat.add_sub_cancel]
      _ = _ := by rw [he]
  rw [hFact] at h
  by_cases hLeft : p ∣ a - 1
  · have hRight : ¬p ∣ a + 1 := by
      intro hd
      have hTwo := Nat.dvd_sub hd hLeft
      rw [show a + 1 - (a - 1) = 2 by omega] at hTwo
      exact (not_le_of_gt hp₂) (Nat.le_of_dvd (by decide) hTwo)
    exact Or.inl ((hp.coprime_pow_of_not_dvd hRight).symm.dvd_of_dvd_mul_right h)
  · exact Or.inr ((hp.coprime_pow_of_not_dvd hLeft).symm.dvd_of_dvd_mul_left h)

private theorem card_multiples (T : Finset ℕ) (f : ℕ → ℕ) (N d : ℕ) (hd : 0 < d)
    (hInj : Set.InjOn f (↑T : Set ℕ)) (h : ∀ a ∈ T, 0 < f a ∧ f a ≤ N) :
    (T.filter fun a => d ∣ f a).card ≤ N / d := by
  have hCount : (T.filter fun a => d ∣ f a).card ≤ (Finset.range (N / d)).card := by
    apply Finset.card_le_card_of_injOn (fun a => f a / d - 1)
    · intro a ha
      obtain ⟨haT, haDvd⟩ := Finset.mem_filter.mp ha
      have hPos : 0 < f a / d := Nat.div_pos (Nat.le_of_dvd (h a haT).1 haDvd) hd
      have hLe : f a / d ≤ N / d := Nat.div_le_div_right (h a haT).2
      exact Finset.mem_range.mpr (by change f a / d - 1 < N / d; omega)
    · intro a ha b hb heq
      obtain ⟨haT, haDvd⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbT, hbDvd⟩ := Finset.mem_filter.mp hb
      have haPos : 0 < f a / d := Nat.div_pos (Nat.le_of_dvd (h a haT).1 haDvd) hd
      have hbPos : 0 < f b / d := Nat.div_pos (Nat.le_of_dvd (h b hbT).1 hbDvd) hd
      have hDiv : f a / d = f b / d := by
        change f a / d - 1 = f b / d - 1 at heq
        omega
      apply hInj haT hbT
      have hMul := congrArg (fun t => t * d) hDiv
      simpa only [Nat.div_mul_cancel haDvd, Nat.div_mul_cancel hbDvd] using hMul
  simpa only [Finset.card_range] using hCount

private theorem reciprocal_step {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
  have hxp : 0 < x + 1 := by positivity
  have he : 1 / x - 1 / (x + 1) = 1 / (x * (x + 1)) := by
    field_simp
    ring
  rw [he]
  apply one_div_le_one_div_of_le (mul_pos hx hxp)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by linarith) hxp.le

private theorem reciprocal_tail (z k : ℕ) (hz : 0 < z) :
    (∑ i ∈ Finset.range k, (1 : ℝ) / ((z : ℝ) + i + 1) ^ 2) ≤
      1 / (z : ℝ) - 1 / ((z : ℝ) + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    have hPos : 0 < (z : ℝ) + k := by
      exact add_pos_of_pos_of_nonneg (by exact_mod_cast hz) (Nat.cast_nonneg _)
    linarith only [ih, reciprocal_step hPos]

theorem bound (T : Finset ℕ) (z Y : ℕ) (hz : 2 ≤ z)
    (hT : ∀ a ∈ T, 1 < a ∧ a ≤ Y) :
    ((bad T z).card : ℝ) ≤ 2 * ((Y : ℝ) + 1) / z := by
  let k := Y + 1 - z
  let q (i : ℕ) := z + i + 1
  let band (i : ℕ) :=
    (T.filter fun a => q i ^ 2 ∣ a - 1) ∪ (T.filter fun a => q i ^ 2 ∣ a + 1)
  have hCover : bad T z ⊆ (Finset.range k).biUnion band := by
    intro a ha
    obtain ⟨haT, p, hPrime, hpz, hpDvd⟩ := Finset.mem_filter.mp ha
    obtain ⟨haOne, haY⟩ := hT a haT
    have hSide := dvd_neighbor haOne hPrime (lt_of_le_of_lt hz hpz) hpDvd
    have hP : p ≤ Y + 1 := by
      apply (le_self_pow₀ hPrime.one_lt.le (by decide : (2 : ℕ) ≠ 0)).trans
      rcases hSide with hMinus | hPlus
      · exact (Nat.le_of_dvd (by omega : 0 < a - 1) hMinus).trans (by omega)
      · exact (Nat.le_of_dvd (Nat.succ_pos a) hPlus).trans (by omega)
    let i := p - z - 1
    have hi : i ∈ Finset.range k := Finset.mem_range.mpr (by unfold i k; omega)
    have hq : q i = p := by unfold q i; omega
    refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union.mpr ?_⟩
    rw [hq]
    exact hSide.imp (fun h => Finset.mem_filter.mpr ⟨haT, h⟩)
      (fun h => Finset.mem_filter.mpr ⟨haT, h⟩)
  have hBand (i : ℕ) : (band i).card ≤ 2 * ((Y + 1) / q i ^ 2) := by
    have hq : 0 < q i ^ 2 := pow_pos (by unfold q; omega) _
    have hMinus := card_multiples T (fun a => a - 1) (Y + 1) (q i ^ 2) hq
      (by
        intro a ha b hb he
        have ha' := (hT a ha).1
        have hb' := (hT b hb).1
        change a - 1 = b - 1 at he
        omega)
      (fun a ha => by obtain ⟨h1, hY⟩ := hT a ha; omega)
    have hPlus := card_multiples T (fun a => a + 1) (Y + 1) (q i ^ 2) hq
      (fun _ _ _ _ he => Nat.add_right_cancel he)
      (fun a ha => ⟨Nat.succ_pos _, Nat.add_le_add_right (hT a ha).2 1⟩)
    simpa only [two_mul] using (Finset.card_union_le _ _).trans (Nat.add_le_add hMinus hPlus)
  have hCard : (bad T z).card ≤ ∑ i ∈ Finset.range k, 2 * ((Y + 1) / q i ^ 2) :=
    ((Finset.card_le_card hCover).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun i _ => hBand i)
  have hz' : 0 < z := by omega
  calc
    _ ≤ ∑ i ∈ Finset.range k, (2 : ℝ) * (((Y + 1) / q i ^ 2 : ℕ) : ℝ) := by exact_mod_cast hCard
    _ ≤ ∑ i ∈ Finset.range k, (2 * ((Y : ℝ) + 1)) * (1 / ((z : ℝ) + i + 1) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hq : (0 : ℝ) < (q i : ℝ) ^ 2 := by
        have hp : (0 : ℝ) < q i := by exact_mod_cast (show 0 < q i by unfold q; omega)
        positivity
      have hd : (((Y + 1) / q i ^ 2 : ℕ) : ℝ) ≤ ((Y + 1 : ℕ) : ℝ) / (q i : ℝ) ^ 2 :=
        (le_div_iff₀ hq).mpr (by exact_mod_cast Nat.div_mul_le_self (Y + 1) (q i ^ 2))
      have hh := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [q, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_assoc, one_mul] using hh
    _ = (2 * ((Y : ℝ) + 1)) * ∑ i ∈ Finset.range k, 1 / ((z : ℝ) + i + 1) ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← one_div]
      have hTail := (reciprocal_tail z k hz').trans
        (sub_le_self _ (by positivity : 0 ≤ (1 : ℝ) / ((z : ℝ) + k)))
      exact mul_le_mul_of_nonneg_left hTail (by positivity)

end RigidTwo.SieveSquares
end
