import Conjectures.TriangleLogSaving.Mv04.Base

open Finset Filter
open scoped Classical
noncomputable section
namespace MVFour.Sieve
open MvPairEight.Distribution
open ErdosStraus.PrimeEstimates.Mertens

def primes (n z : ℕ) := (oddPrimes z).filter (fun p => ¬p ∣ n)
def a (p : ℕ) : ℝ := 1 / ((p:ℝ) - 1)
def g (n p q : ℕ) : ℝ :=
  (if q % p = n % p then 1 else 0) + (if q % p = 0 then a p else 0)
def mass (n : ℕ) (S : Finset ℕ) (q : ℕ) : ℝ := ∏ p ∈ S, (1 - g n p q)
def main (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - a p)
def Valid (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬p ∣ n

variable {n z p m D : ℕ} {S : Finset ℕ}

lemma primes_valid (n z : ℕ) : Valid n (primes n z) := by
  intro p hp
  obtain ⟨ho,hn⟩ := mem_filter.mp hp
  have hh := oddPrimes_prime z p ho
  exact ⟨hh,lt_of_le_of_ne hh.two_le (mem_erase.mp ho).1.symm,hn⟩

lemma primes_sub (n z : ℕ) : primes n z ⊆ primesUpTo z :=
  (filter_subset _ _).trans (oddPrimes_sub _)

lemma Valid.sub {T : Finset ℕ} (h : Valid n S) (ht : T ⊆ S) : Valid n T :=
  fun p hp => h p (ht hp)

lemma Valid.pos (h : Valid n S) : 0 < base S :=
  base_pos fun p hp => (h p hp).1

lemma a_pos (hp : 2 < p) : 0 < a p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  exact one_div_pos.mpr (by linarith)

lemma a_lt (hp : 2 < p) : a p < 1 := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  rw [a,div_lt_iff₀ (by linarith : 0 < (p:ℝ)-1)]
  linarith

lemma a_le (hp : 2 < p) : a p ≤ 2 * (1/(p:ℝ)) := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  rw [a,← mul_div_assoc, div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-1) (by linarith : 0 < (p:ℝ))]
  linarith

lemma g_bounds (hp : 2 < p) (hn : ¬p ∣ n) (q : ℕ) : 0 ≤ g n p q ∧ g n p q ≤ 1 := by
  have hx := a_pos hp
  have hy := a_lt hp
  have hn' : n % p ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  unfold g
  split_ifs <;> constructor <;> first | linarith | omega

lemma mass_nn (h : Valid n S) (q : ℕ) : 0 ≤ mass n S q :=
  prod_nonneg fun _ hp => sub_nonneg.mpr (g_bounds (h _ hp).2.1 (h _ hp).2.2 q).2

lemma main_pos (h : Valid n S) : 0 < main S :=
  prod_pos fun _ hp => sub_pos.mpr (a_lt (h _ hp).2.1)

lemma split_range (D N : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (D*N), f i = ∑ j ∈ range N, ∑ i ∈ range D, f (i+D*j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    simp only [add_comm (D*N)]

lemma permute {m D p : ℕ} (hp : p.Prime) (hm : ¬p ∣ m) (hd : ¬p ∣ D)
    (i : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range p, f ((m * (i + D*j)) % p) = ∑ j ∈ range p, f j := by
  let F := fun j => (m * (i + D*j)) % p
  have hi : Set.InjOn F (↑(range p) : Set ℕ) := by
    intro b hb c hc he
    have hs : m * (i + D*b) ≡ m * (i + D*c) [MOD p] := he
    have ht := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hm).gcd_eq_one hs
    have hu := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hd).gcd_eq_one
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl i) ht)
    exact hu.eq_of_lt_of_lt (mem_range.mp hb) (mem_range.mp hc)
  have he : (range p).image F = range p := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.mod_lt _ hp.pos)
    · rw [card_image_of_injOn hi]
  exact (sum_image (f := f) hi).symm.trans (congrArg (fun t => ∑ j ∈ t, f j) he)

lemma g_period (hp : p.Prime) (hp2 : 2 < p) (hn : ¬p ∣ n) (hd : ¬p ∣ D) (i m : ℕ) :
    ∑ j ∈ range p, g n p (m * (i+D*j)) = p * a p := by
  by_cases hm : p ∣ m
  · have hz (j : ℕ) : g n p (m * (i+D*j)) = a p := by
      have h1 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hm (i+D*j))
      have h2 : 0 ≠ n % p := fun h => hn (Nat.dvd_of_mod_eq_zero h.symm)
      simp [g,h1,h2]
    simp [hz]
  let f := fun j : ℕ => (if j = n % p then (1:ℝ) else 0) + if j = 0 then a p else 0
  have he := permute hp hm hd i f
  rw [show (∑ j ∈ range p, g n p (m*(i+D*j))) = _ from he]
  unfold f
  rw [sum_add_distrib,sum_ite_eq', sum_ite_eq',ite_eq_left (mem_range.mpr (Nat.mod_lt n hp.pos)),
    ite_eq_left (mem_range.mpr hp.pos)]
  have h : (2:ℝ) < p := by exact_mod_cast hp2
  unfold a
  field_simp [show (p:ℝ)-1 ≠ 0 by linarith]
  ring

end MVFour.Sieve
