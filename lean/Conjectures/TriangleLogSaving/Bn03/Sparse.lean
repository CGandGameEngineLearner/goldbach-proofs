import Conjectures.TriangleLogSaving.Bn03.Prelude

/-!
A fixed set of residues covering *all* prime powers. For a prime in the
wheel we keep the first fifteen powers and all multiples of the sixteenth
power. The remaining primes are covered by the units. No bound on the
location of primes in short intervals is used.
-/
namespace WindowBN
open Finset

private def wheel : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}

private def modulus (S : Finset ℕ) := ∏ p ∈ S, p^16
private def phiBound (S : Finset ℕ) := ∏ p ∈ S, p^15 * (p - 1)
private def extras (Q p : ℕ) :=
  ((range 16).image (fun k => p^k % Q)) ∪
  ((range (Q / 65536 + 1)).image (fun j => (p^16 * j) % Q))

private theorem wheel_phi {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    (modulus S).totient = phiBound S := by
  unfold modulus phiBound
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    have hp := hs p (mem_insert_self _ _)
    have hS : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hc : Nat.Coprime (p^16) (∏ q ∈ S, q^16) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      have hne : p ≠ q := fun he => h (he ▸ hq)
      exact (((Nat.coprime_primes hp (hS q hq)).mpr hne).pow_left 16).pow_right 16
    rw [prod_insert h, prod_insert h, Nat.totient_mul hc, ih hS,
      Nat.totient_prime_pow hp (by decide : 0 < 16)]

private theorem extra_card (Q p : ℕ) : (extras Q p).card ≤ 16 + (Q / 65536 + 1) := by
  exact (card_union_le _ _).trans (add_le_add
    (card_image_le.trans (card_range _).le) (card_image_le.trans (card_range _).le))

private theorem count_residues (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    (let Q := modulus S
     (((range Q).filter (fun r => Q.Coprime r)) ∪ S.biUnion (extras Q)).card ≤
       phiBound S + S.card * (16 + (Q / 65536 + 1))) := by
  intro Q
  refine (card_union_le _ _).trans (add_le_add ?_ (card_biUnion_le.trans ?_))
  · exact (wheel_phi hs).le
  · simpa only [smul_eq_mul] using sum_le_card_nsmul S (fun p => (extras Q p).card)
      (16 + (Q / 65536 + 1)) (fun p _ => extra_card Q p)

private theorem hit_extra {Q p : ℕ} (hp : Nat.Prime p) (hQ : 0 < Q)
    (hd : p^16 ∣ Q) (k : ℕ) : p^k % Q ∈ extras Q p := by
  rcases lt_or_ge k 16 with hk|hk
  · exact mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hk))
  apply mem_union_right
  have h : p^16 ∣ p^k % Q := (Nat.dvd_mod_iff hd).mpr (Nat.pow_dvd_pow p hk)
  have hle : 65536 ≤ p^16 := Nat.pow_le_pow_left hp.two_le 16
  have hl : (p^k % Q) / p^16 ≤ Q / 65536 :=
    (Nat.div_le_div_right (Nat.mod_lt _ hQ).le).trans (Nat.div_le_div_left hle (by decide))
  exact mem_image.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le hl),
    by rw [Nat.mul_div_cancel' h, Nat.mod_mod]⟩

private theorem cover_residues (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (hQ : 0 < modulus S) :
    (let Q := modulus S
     ∀ m : ℕ, IsPrimePow m →
       m % Q ∈ ((range Q).filter (fun r => Q.Coprime r)) ∪ S.biUnion (extras Q)) := by
  intro Q m hm
  obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff _).mp hm
  by_cases hx : p ∈ S
  · exact mem_union_right _ (mem_biUnion.mpr
      ⟨p, hx, hit_extra hp hQ (dvd_prod_of_mem (fun a => a^16) hx) k⟩)
  apply mem_union_left
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hQ), ?_⟩
  have hc : Q.Coprime (p^k) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    have hne : q ≠ p := fun he => hx (he ▸ hq)
    exact (((Nat.coprime_primes (hs _ hq) hp).mpr hne).pow_left 16).pow_right k
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec]
  exact hc

private theorem size_ok :
    (12 + 2 * (phiBound wheel + wheel.card * (16 + (modulus wheel / 65536 + 1)))) * 315 ≤
      90 * modulus wheel := by decide +kernel

theorem sparse : ∃ (Q : ℕ) (A : Finset ℕ), 0 < Q ∧ A ⊆ Finset.range Q ∧
    (12+2*(A.card : ℝ))*(Real.pi/(Q:ℝ)) ≤ 9/10 ∧
    ∀ m : ℕ, IsPrimePow m → m % Q ∈ A := by
  have hp : ∀ p ∈ wheel, Nat.Prime p := by decide +kernel
  let Q := modulus wheel
  have hQ : 0 < Q := by unfold Q; decide +kernel
  let A := ((range Q).filter (fun r => Q.Coprime r)) ∪ wheel.biUnion (extras Q)
  refine ⟨Q, A, hQ, ?_, ?_, cover_residues wheel hp hQ⟩
  · intro r hr
    rcases mem_union.mp hr with h | h
    · exact (mem_filter.mp h).1
    obtain ⟨p,_,h⟩ := mem_biUnion.mp h
    rcases mem_union.mp h with h|h <;>
      obtain ⟨i,_,rfl⟩ := mem_image.mp h <;>
      exact mem_range.mpr (Nat.mod_lt _ hQ)
  · have hl : (12 + 2 * A.card) * 315 ≤ 90 * Q :=
      (Nat.mul_le_mul_right 315 (Nat.add_le_add (Nat.le_refl 12)
        (Nat.mul_le_mul_left 2 (count_residues wheel hp)))).trans size_ok
    have hh : (12 + 2 * (A.card : ℝ)) * 315 ≤ 90 * (Q : ℝ) := by exact_mod_cast hl
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (Q : ℝ))]
    refine (mul_le_mul_of_nonneg_left Real.pi_lt_d2.le (by positivity : 0 ≤ 12 + 2*(A.card : ℝ))).trans ?_
    linarith only [hh]

end WindowBN
