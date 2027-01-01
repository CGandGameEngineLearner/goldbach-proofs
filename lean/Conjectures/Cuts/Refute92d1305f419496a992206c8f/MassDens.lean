import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Sift

-- Uses our GR05 Euler weights and the two-shift local factors of Sift.
open Finset Filter Real
open scoped Classical
noncomputable section
namespace AsymG
open Crown
namespace MassAux

private def factor (D p : ℕ) : ℝ :=
  ((p:ℝ)/(p-1))^2 * (1-((({0,(D:ℤ)} : Finset ℤ).image fun (a : ℤ) => (a : ZMod p)).card:ℝ)/p)

private lemma factorTwo {D : ℕ} (hd : Even D) : 1 ≤ factor D 2 := by
  have he : ((D:ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast even_iff_two_dvd.mp hd)
  unfold factor
  rw [image_insert, image_singleton, he, Int.cast_zero, insert_eq_of_mem (mem_singleton_self _)]
  norm_num

private lemma factorStep (D p : ℕ) (hp : 3 ≤ p) :
    (p:ℝ)/(2*(p-1)) ≤ factor D p * (((p:ℝ)-1)/(2*(p-2))) := by
  have hr : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  have h : ((({0,(D:ℤ)} : Finset ℤ).image fun (a : ℤ) => (a : ZMod p)).card:ℝ) ≤ 2 := by
    exact_mod_cast (card_image_le.trans card_le_two :
      (({0,(D:ℤ)} : Finset ℤ).image fun (a : ℤ) => (a : ZMod p)).card ≤ 2)
  unfold factor
  calc
    _ = ((p:ℝ)/(p-1))^2 * (1-2/(p:ℝ))*(((p:ℝ)-1)/(2*(p-2))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)) _) (sq_nonneg _))
      (by positivity)

private lemma lower (D : ℕ) (hd : Even D) (m : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, 2 ≤ p ∧ p ≤ m+2) :
    ((m:ℝ)+2)/(2*(m+1)) ≤ ∏ p ∈ P, factor D p := by
  induction m generalizing P with
  | zero =>
    norm_num
    exact one_le_prod₀ (fun p h => by
      have := hp p h
      have : p = 2 := by omega
      subst p
      exact factorTwo hd)
  | succ m ih =>
    have hh := ih (P.erase (m+3)) (fun p h => by
      obtain ⟨hn,hi⟩ := mem_erase.mp h
      have := hp p hi
      omega)
    push_cast
    have h1 : 0 < (m:ℝ)+1 := by positivity
    by_cases h : m+3 ∈ P
    · rw [← mul_prod_erase P _ h]
      have hs := factorStep D (m+3) (by omega)
      push_cast at hs
      rw [show (m:ℝ)+3-2 = m+1 by ring, show (m:ℝ)+3-1 = m+2 by ring] at hs
      have hn : 0 ≤ factor D (m+3) := by
        by_contra! hh'
        exact (not_lt_of_ge hs) ((mul_neg_of_neg_of_pos hh' (by positivity)).trans (by positivity))
      rw [show (m:ℝ)+1+2 = m+3 by ring, show (m:ℝ)+1+1 = m+2 by ring]
      exact hs.trans (mul_le_mul_of_nonneg_left hh hn)
    · rw [erase_eq_of_notMem h] at hh
      apply le_trans _ hh
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

theorem doubleDens (n D : ℕ) (hd : Even D) :
    1/2 ≤ cash n ^ 2 * dens n {0,(D:ℤ)} := by
  unfold cash dens
  rw [← prod_pow, ← prod_mul_distrib]
  apply le_trans _ (lower D hd (Y n) (Y n).primesLE (fun p hp => by
    obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp hp
    exact ⟨hb.two_le,by omega⟩))
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

theorem oneDens (n : ℕ) : cash n * dens n {0,((0:ℕ):ℤ)} = 1 := by
  unfold cash dens
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have hp' : (0:ℝ) < p := by linarith
  simp only [Nat.cast_zero, insert_eq_of_mem (mem_singleton_self _), image_singleton,
    card_singleton, Nat.cast_one]
  field_simp

end MassAux
end AsymG
